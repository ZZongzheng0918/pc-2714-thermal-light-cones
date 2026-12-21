"""Examples in Section 9. Finite frequency samples do not bound the continuum."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, norm, store, argparse

def signs(j,gamma):
    p=q=np.ones(1)
    for _ in range(j-1):
        p,q=np.r_[p,q],np.r_[p,-q]
    s=np.stack([p,-p],axis=1)
    step=int(np.ceil((1+j)**gamma))
    s[::step]=1
    return s.ravel(),step

def shell():
    yield "gamma j q fft_ratio aligned scaled_aligned uniform".split()
    for gamma in (.55,.7,.875,1.):
        values=np.ones(2**17)
        for j in range(1,17):
            values[2**j:2**(j+1)]=signs(j,gamma)[0]
        distances=np.arange(1.,len(values))
        pos=distances**(-2.5)
        K=values[1:]*pos
        assert np.all(abs(K)==pos)
        for j in range(3,14):
            d=2**j
            s,q=signs(j,gamma)
            height=max(abs(np.fft.rfft(s*np.arange(d,2*d,dtype=float)**(-2.5),8*d)))
            ratio=height*d**2.5/(d**.5+d/q)
            def signal(w):
                tail=np.cumsum(w[::-1])[::-1]
                return d*norm(tail[d:2*d]-tail[9*d:10*d])
            aligned,uniform=signal(K),signal(pos)
            scaled=aligned*(1+j)**gamma
            assert ratio<4. and 0<aligned<=uniform and .01<scaled<2.
            yield gamma,j,q,ratio,aligned,scaled,uniform

def diagonal():
    yield "m J eta D phase_square displacement derivative_error scaled_motion".split()
    nodes,weights=np.polynomial.legendre.leggauss(12)
    for m in [2**j for j in range(1,16)]:
        x=np.arange(1,m+1,dtype=float)
        tail=np.r_[np.cumsum((np.arange(1.,2*m)**(-2.5))[::-1])[::-1],0.]
        for J,eta in ((.05,.1),(.03,.16)):
            b=J*(tail[:m]-tail[m:])
            D=norm(x*b)
            theta=eta*x*b/D
            phases=norm(theta+2*b)**2
            assert phases<.1 and abs(norm(theta)-eta)<1e-13
            def measure(s):
                u=theta+2*s*b
                logs=np.cumsum(np.log(np.cos(u)**2)[::-1])
                delta=-np.expm1(logs).sum()
                rate=np.exp(logs)@np.cumsum((4*b*np.tan(u))[::-1])
                return delta,rate
            motion=measure(1)[0]-measure(0)[0]
            error=abs(motion-sum(w*measure((v+1)/2)[1]/2 for w,v in zip(weights,nodes)))
            assert error<3e-7 and motion>3*eta*D
            yield m,J,eta,D,phases,motion,error,motion/(eta*D)

def blocks():
    from scipy.ndimage import maximum_filter1d
    yield "largest_block_scale active_scales worst_sum local_sum min_witness".split()
    for top in range(10):
        n=36*(2**top)
        strengths=np.zeros((top+3,n+1))
        witness=[]
        for j in range(top+1):
            L=2**j
            length=4*L
            offsets=np.arange(length)
            profile=np.where(offsets>=L,np.maximum(offsets,1.)**(-2.5),0.)
            cumulative=np.cumsum(profile)
            # For positive coefficients the all-ones sender realizes the cube norm.
            for a in range(1,length):
                y=np.arange(a+1,length+1)
                col=cumulative[y-1]-cumulative[y-a-1]
                rev=np.r_[np.cumsum((col**2)[::-1])[::-1],0.]**.5
                for k in range(j+2):
                    d=2**k
                    if d<len(rev): strengths[k,32*L+a]=d*rev[d]
            witness.append(strengths[j,34*L])
        local=np.zeros(n+1)
        for k,values in enumerate(strengths):
            local+=maximum_filter1d(values,2*(2**k)+1,mode='constant')**2
        worst=sum(row.max()**2 for row in strengths)
        assert min(witness)>=3**(-2.5)-1e-13 and local.max()<=worst+1e-12
        assert local.max()<2.
        yield 2**top,top+1,worst,local.max(),min(witness)

if __name__=="__main__":
    q=argparse.ArgumentParser()
    q.add_argument("--save",action="store_true")
    a=q.parse_args()
    store("shells",shell(),a.save)
    store("diagonal",diagonal(),a.save)
    store("blocks",blocks(),a.save)
