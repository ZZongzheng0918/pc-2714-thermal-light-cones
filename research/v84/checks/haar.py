"""Adversarial discrete tests of translations vs dyadic averages on a circle."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, norm, store, argparse

def study():
    yield ("case step length pairing improved adjoint_error energy_gap "
           "energy_square block_max mean_norm").split()
    rng=np.random.default_rng(8408)
    for case in range(100):
        n=2**(5+case%4)
        scales=2**np.arange(int(np.log2(n)))
        clocks=np.arange(n)
        inds=[(clocks[None,:]-np.arange(-s,s+1)[:,None])%n for s in scales]
        def proj(x,s):
            return np.repeat(x.reshape(-1,s).mean(axis=1),s)
        def unit(x):
            return x/max(norm(x),1.e-15)
        a=unit(rng.normal(size=n))
        b=unit(rng.normal(size=n))
        last=0.
        for step in range(100):
            # Optimize over an independent translation and sign at each scale.
            # Then solve each of the two unit-ball subproblems exactly.
            choices=[]
            z=np.zeros_like(a)
            old=0.
            for s,ix in zip(scales,inds):
                diff=b[ix]-b
                samples=diff@proj(a,s)
                i=abs(samples).argmax()
                sign=1 if samples[i]>=0 else -1
                choices.append((s,int(i)-s,sign))
                z+=sign*proj(diff[i],s)
                old+=abs(samples[i])
            assert old>=last-1.e-10
            a=unit(z)
            y=np.zeros_like(b)
            for s,k,sign in choices:
                u=proj(a,s)
                y+=sign*(np.roll(u,-k)-u)
            error=abs(a@z-y@b)
            b=unit(y)
            val=y@b
            assert val>=old-1.e-9 and error<1.e-10
            gap=sq=mx=mass=0.
            for s,ix in zip(scales,inds):
                p=proj(b,s)
                box=b[ix[s:2*s]].mean(axis=0)
                gap+=abs(box@box-p@p)
                sq+=norm(box-p)**2
                mass+=p@p
                if s>=4:
                    rows=b.reshape(-1,s)
                    c=np.cumsum(np.column_stack((np.zeros(len(rows)),rows)),axis=1)
                    short=(c[:,s//4:]-c[:,:-s//4])/(s//4)
                    mx+=s*(abs(short-rows.mean(axis=1,keepdims=True)).max(axis=1)**2).sum()
            yield [case,step,n,val,val-last,error,gap,sq,mx,mass]
            last=val

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    store("haar",study(),p.parse_args().record)
