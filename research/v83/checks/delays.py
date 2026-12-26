"""Adversarial mixtures in a finite analogue of the within-cell product."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,store,argparse,norm

def battle():
    yield "case step cells widths neighbors horizon cost first full deleted maxcharge witness minimum lower gap stepsize tangent primal certificate certgap".split()
    for c in range(100):
        rng=np.random.default_rng(838300+c)
        b,m,l=2,18+c%11,c%3
        k=np.linspace(0.,.08+(c%20)*.075,17)
        weights=rng.uniform(.25,1,size=(b,m))
        weights/=norm(weights)
        axes=np.arange(m)
        far=(abs(axes[:,None]-axes)>l)
        ang=rng.uniform(-.45,.45,(b,m,3))
        freq=rng.uniform(-2.,2.,(b,m,3))
        vec=np.exp(1j*(ang[:,:,None,:]+freq[:,:,None,:]*k[None,None,:,None]))
        vec*=np.array([.80,.48,.36])
        vec*=weights[:,:,None,None]
        test=np.array([1.,0.,0.])/np.sqrt(b)
        minpair=np.sum(np.min((vec@test).real,axis=2))
        maxcharge=float(2*l+1)
        lower=max(0.,minpair)**2-maxcharge
        # Use the exact linear minimizer on the product of simplices, then a line search.
        x=vec[:,:,0,:].copy()
        def signed(x,y):
            return np.einsum('bir,ij,bjr->',x.conj(),far,y).real
        old=first=signed(x,x)
        v=x.sum(axis=1)
        cert=max(0.,minpair)**2
        for step in range(1,101):
            a=np.einsum('ij,bjr->bir',far,x)
            best=np.einsum('bir,bikr->bik',a.conj(),vec).real.argmin(axis=2)
            y=vec[np.arange(b)[:,None],np.arange(m)[None,:],best]
            d=y-x
            grad=2*signed(x,d)
            curve=signed(d,d)
            assert grad<1.e-10
            z=min(1.,max(0.,-.5*grad/curve)) if curve>1.e-15 else float(grad+curve<0)
            x+=z*d
            new=signed(x,x)
            full=norm(x.sum(axis=1))**2
            witness=np.sum(x@test).real
            assert abs(new-(old+z*grad+z*z*curve))<1.e-10 and new<=old+1.e-10
            assert full+1.e-10>=witness**2 and witness>=minpair-1.e-10
            assert abs(full-new)<=maxcharge+1.e-9 and new>=lower-1.e-9
            # Independent quadratic optimization on the same delay polytope.
            lin=np.einsum('br,bikr->bik',v.conj(),vec).real
            i=lin.argmin(axis=2)
            a=vec[np.arange(b)[:,None],np.arange(m)[None,:],i].sum(axis=1)
            dv=a-v
            base=norm(v)**2
            support=lin.min(axis=2).sum()
            cert=max(cert,2*support-base)
            v+=dv*np.clip((base-support)/max(norm(dv)**2,1.e-18),0.,1.)
            primal=norm(v)**2
            assert cert<=min(primal,full)+1.e-9 and primal<=base+1.e-9
            yield [c,step,b,m,l,k[-1],new,first,full,full-new,maxcharge,witness,minpair,lower,new-lower,z,grad,primal,cert,primal-cert]
            old=new

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--record',action='store_true')
    store('delays',battle(),p.parse_args().record)
