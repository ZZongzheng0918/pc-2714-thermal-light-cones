"""Integrated checks of Fourier recovery, leakage, and the point selection."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify import np, norm, dag, argparse, store, f

def integrate():
    yield "n width t omega_count signal response recovery lhs_flux lhs_leak rhs_leak leakage_error ratio ratio_error".split()
    rng=np.random.default_rng(3902714)
    d=.0078125
    m=4096
    index=np.arange(-m//2,m//2)
    grid=d*index
    dw=d/(2*np.pi)
    times=2*np.pi*index/(m*d)
    du=times[1]-times[0]
    for n in (5,9,12):
        for case in range(6):
            U=np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
            # A grid spectrum makes the Fourier side an independent discrete sum.
            spec=np.sort(rng.integers(-240,241,size=n))
            if case%2==0:
                spec[1]=spec[0]
            lam=d*spec
            z=U[:,0]
            q=U[:,n//2:]@dag(U[:,n//2:])
            delta=lam[None,:]-grid[:,None]
            for width in (1.,2.):
                mask=f(delta/width)
                envelope=np.fft.fftshift(np.fft.fft(np.fft.ifftshift(f(grid/width))))*dw
                for t in (3.,6.,10.):
                    b=q@(z*np.exp(1j*t*lam))
                    value=norm(b)
                    b/=value
                    R=mask/(1/t-1j*delta)
                    Y=R*z
                    W=R.conj()*b
                    # Reconstruct using a direct quadrature and a shifted scalar integral.
                    left=np.exp(1j*grid*t)*np.sum(Y*(mask*b).conj(),axis=1)
                    h=np.sum(f(grid/width)**2*np.exp(-1j*grid*t)/(1/t-1j*grid))*dw
                    rec=abs(left.sum()*dw-h*value)
                    # Projected source in the two Fourier coordinates.
                    lhs=np.sum(abs((mask*z)@q.T)**2)*dw
                    rhs=np.sum(abs((np.exp(1j*np.outer(times,lam))*z)@q.T)**2*
                               abs(envelope[:,None])**2)*du
                    denom=1+np.sum(abs(Y)**2+abs(W)**2,axis=1)+np.sum(abs((mask*z)@q.T)**2,axis=1)
                    score=left.real/denom
                    avg=left.real.sum()/denom.sum()
                    bad=max(0.,avg-max(score))
                    assert rec<1e-11 and abs(lhs-rhs)<1e-11 and bad<1e-14
                    yield n,width,t,m,value,h.real,rec,left.real.sum()*dw,lhs,rhs,abs(lhs-rhs),max(score),bad

def low():
    yield "n radius time width phases quadrature direct_lo direct_hi diag_error vanish".split()
    rng=np.random.default_rng(7794)
    nstep=512
    p=np.arange(-nstep//2,nstep//2)
    symbol=f(p/32.)
    kernel=np.fft.fft(np.fft.ifftshift(symbol))/nstep
    for n in (9,20,32):
        for j in range(24):
            s=rng.integers(-110,111,size=n)
            s[0]=s[1]
            U=np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
            Q=U[:,:n//2]@dag(U[:,:n//2])
            v=rng.normal(size=n)+1j*rng.normal(size=n)
            r=float(2**(6+j%8))
            v/=norm(v)
            gap=(s[None,:]-s[:,None])
            J=1j*Q*gap/(32*r)
            bil=np.outer(v.conj(),v)*J
            z=bil*f(gap/32.)
            val=z.sum()
            phases=np.exp(2j*np.pi*np.outer(np.arange(nstep),s)/nstep)
            curve=phases*v
            answer=np.sum(kernel*np.einsum("ki,ki->k",curve.conj(),curve@J.T))
            err=abs(val-answer)*r
            zero=abs(bil[gap==0]).max()
            vanish=abs(z[abs(gap)>=32]).max(initial=0.)
            assert err<1e-11 and zero==0 and vanish==0
            yield n,r,32*r,1/r,nstep,err,r*abs(val),r*abs(bil.sum()-val),zero,vanish

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    a=p.parse_args()
    store("recovery",integrate(),a.save)
    store("mismatch",low(),a.save)
