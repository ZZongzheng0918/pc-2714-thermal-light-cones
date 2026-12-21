"""Direct end-group enumeration and Fourier checks with independent grids."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify import np, store, argparse, f

def odd(x):
    return 2*np.sin(.7*x)*np.exp(-.14*x**2)*(f(x/7)-f(7*x))

def check():
    yield "n K L choices clipping sine harmonic".split()
    rng=np.random.default_rng(45139)
    for n in (73,131,177,233):
        for K in (2,4,8):
            x=np.array([-1.,-.4,-.02,.009,.024,.1,.3,.61,1.2])
            p=(rng.normal(size=(n,len(x)))+1j*rng.normal(size=(n,len(x))))/np.sqrt(n)
            z=np.zeros_like(p[0])
            for L in range(1,11):
                G=K*L
                m=1j*odd(L*x)
                left=0.
                for first in range(L):
                    seq=p[first::L]
                    w=np.diff(np.vstack((z,seq,z)),axis=0)
                    for a in range(K):
                        grouped=np.add.reduceat(w,np.r_[0,np.arange(K-a,len(w),K)],axis=0)
                        left+=np.vdot(grouped[1:],grouped[:-1]*m).real
                u=np.pad(p,((2*G,2*G),(0,0)))
                d=u[G:]-u[:-G]
                direct=np.vdot(d[G:],d[:-G]*m).real
                t=2*np.pi*np.arange(len(u))/len(u)
                powers=abs(np.fft.fft(u,axis=0))**2/len(u)
                symbol=2*np.sin(G*t)-np.sin(2*G*t)
                spatial=symbol@powers@m.imag
                assert abs(left-direct)<1e-10 and abs(spatial-direct)<1e-10
                h=np.arange(1,1601)
                angles=np.array([0.,.0002,.012,1.55,3.1415]+list(rng.uniform(0,2*np.pi,5)))
                wave=np.outer(K*angles,h)
                weights=(2*np.sin(wave)-np.sin(2*wave))/h
                arg=np.outer(h,x)
                harmonic=np.max(abs(weights@(odd(arg)/arg)))
                assert harmonic<30
                yield n,K,L,L*K,abs(left-direct),abs(spatial-direct),harmonic

if __name__=="__main__":
    a=argparse.ArgumentParser()
    a.add_argument("--save",action="store_true")
    store("space",check(),a.parse_args().save)
