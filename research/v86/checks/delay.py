"""Discrete analogue of the joint delay and high-frequency removal.

Reflecting cosine modes on finite intervals have sine primitives that
vanish at both endpoints. This test uses no continuum extrapolation.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,store,norm,argparse
def study():
    yield ("case step m S b d cutoff omega optimum value ratio cap "
           "short high high_cap split_error primitive_error schur_row "
           "schur_column boundary_removed").split()
    for c in range(100):
        m=80+(c*23)%61
        S=2.+(29*c)%139
        b=1+(3*c)%7
        d=b+1+(13*c)%20
        cutoff=1+(17*c)%18
        omega=2*np.sin(np.pi*cutoff/(2*m))
        t=np.arange(m)
        basis=np.sqrt(2/m)*np.cos((t[:,None]+.5)*t[None,:]*np.pi/m)
        basis[:,0]/=np.sqrt(2)
        assert norm(basis.T@basis-np.eye(m))<1.e-11
        high=basis[:,cutoff:]@basis[:,cutoff:].T
        low=np.eye(m)-high
        def response(delay):
            return (t[None,:]>=t[:,None]+delay)*(S+t[:,None])/(S+t[None,:])
        B=response(b); D=response(d)
        row=t[:,None]+d
        col=t[None,:]
        edge=(row==col)*(S+t[:,None])/(S+col)
        kernel=(col>row)*(S+t[:,None])/((S+col-1)*(S+col))
        assert kernel.sum(axis=0).max()<=1+1.e-11
        assert kernel.sum(axis=1).max()<=1+1.e-11
        prim=np.vstack((np.zeros((1,m)),np.cumsum(high,axis=0)[:-1]))
        check=norm(D@high-(kernel-edge)@prim)
        assert check<1.e-10
        err=B-D@low
        split=norm(err-(B-D)-D@high)
        assert split<1.e-10
        bound=d-b+2/omega
        exact=norm(err,2)
        assert exact<=bound+1.e-10
        assert norm(prim,2)<=1/omega+1.e-10
        rng=np.random.default_rng(86100+c)
        x=rng.standard_normal(m)
        x/=norm(x)
        for k in range(100):
            y=err@x
            x=err.T@y
            x/=norm(x)
            value=norm(err@x)
            z=prim@x
            assert norm((B-D)@x)<=d-b+1.e-10
            assert norm(D@high@x)<=2/omega+1.e-10
            yield [c,k,m,S,b,d,cutoff,omega,exact,value,value/exact,bound,
                   norm((B-D)@x),norm(D@high@x),2/omega,split,check,
                   kernel.sum(axis=1).max(),kernel.sum(axis=0).max(),
                   norm(D@high@x-kernel@z)]
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    store("delay",study(),p.parse_args().record)
