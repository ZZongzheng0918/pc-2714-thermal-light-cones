"""Window averaging and the two-line control."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,store,argparse

def simplex(v):
    w=np.sort(v)[::-1]
    t=(np.cumsum(w)-1.)/np.arange(1,len(w)+1)
    return np.maximum(v-t[np.flatnonzero(w>t)[-1]],0.)

def pooling():
    yield "case size exponent scale step uniform low high gap min_diag estimate bounds".split()
    t=np.exp2(np.linspace(-42,9,32769))
    weight=np.log(t[1]/t[0])*2*t
    weight[[0,-1]]*=.5
    for k in range(100):
        size=7+(k%18)
        expo=1+.01*(k%13)
        scale=.7+.07*(k//10)
        v=np.minimum(1,(t*scale)**expo)
        d=2.**-np.arange(1,size+1,dtype=float)
        F=(np.sinc(t/d[:,None]/np.pi)**4)*(1.5/np.pi)/d[:,None]
        assert abs(F@weight-1).max()<5.e-6
        Q=(F*(weight*v))@F.T
        assert norm(Q-Q.T)<1.e-10
        ref=np.ones(size)/size
        uniform=ref@Q@ref
        idx=np.abs(np.subtract.outer(np.arange(size),np.arange(size)))
        bound=(Q*2.**idx).max()
        assert bound<4
        lip=2*np.linalg.eigvalsh(Q)[-1]
        x=ref.copy()
        y=x.copy()
        lo=0.
        hi=uniform
        for step in range(1,101):
            z=simplex(y-2*(Q@y)/lip)
            y=z+(step-1)/(step+2)*(z-x)
            x=z
            assert abs(x.sum()-1)<1.e-10 and x.min()>=0
            obj=x@Q@x
            lo=max(lo,float(2*(Q@x).min()-obj))
            hi=min(hi,float(obj))
            assert lo<=hi+1.e-11
            yield k,size,expo,scale,step,uniform,lo,hi,hi-lo,Q.diagonal().min(),size*uniform,bound

def sidebands():
    yield "case degree width shape step delta early source_error mass_out tailscaled phase signed relative max_identity".split()
    t=2*np.pi*np.fft.fftfreq(4096)
    for k in range(100):
        degree=36+k%25
        width=1.14+.08*(k//25)
        shape=1.+.03*(k%20)
        f=np.exp(-shape/np.maximum(1.e-6,np.cos(width)-np.cos(t)))
        c=np.fft.fft(f/f.mean()).real/len(t)
        l=np.arange(-degree,degree+1)
        c=c[l].copy()
        c[degree]-=c.sum()
        C=abs(c).sum()
        ts=np.linspace(-1,1,121)
        osc=np.exp(1j*np.outer(ts,l))
        early=abs(osc@c).max()/(np.sqrt(2)*C)
        src=np.sqrt(abs(c)/C)
        det=src*np.sign(c)
        e=abs(det@src)
        assert e<2.e-13
        for step in range(1,101):
            delta=.2*(.005**((step-1)/99))
            A=np.array([0.,1.])[:,None]+l/delta
            Z=src/(np.sqrt(2)*(1-1j*A))
            P=Z@det
            ex=np.exp(1j*np.outer(ts*delta,[0,1]))
            clock=(osc@(Z*det).T)*ex
            resid=abs(clock-np.exp(ts*delta)[:,None]*P).max()
            tail=norm(Z[abs(A)>1])
            signed=np.real(P[1].conjugate()*1j*P[0])
            exact=(c[degree]/C)**2*.25
            assert tail<=2*delta and resid<=delta*np.exp(delta)*early*1.02+2.e-6
            assert signed>0
            yield k,degree,width,shape,step,delta,early,e,tail,tail/delta,exact,signed,abs(signed-exact)/exact,resid

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--record",action="store_true")
    save=ap.parse_args().record
    store("pool",pooling(),save)
    store("sidebands",sidebands(),save)
