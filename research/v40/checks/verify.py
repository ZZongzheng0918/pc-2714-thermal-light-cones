"""Finite checks of the signed tilt and nonnested defect identities."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, norm, dag, cases, argparse, store

def defects(P,h,x,q):
    n=len(P)
    eye=np.eye(len(h))
    Q=[eye-p for p in P]
    a=1j*(np.array(h)[None,:]-np.array(h)[:,None])
    J=[a*p for p in Q]
    jx=sum(J)@x
    z=np.exp(1j*q*np.arange(n+1))
    d=np.diff(z)
    S=eye+sum(k*p for k,p in zip(d,Q))
    A=[0*eye]+P+[eye]
    D=[v-u for u,v in zip(A[:-1],A[1:])]
    S0=sum(k*b for k,b in zip(z,D))
    bi=np.zeros_like(x)
    quad=np.zeros_like(x)
    for l in range(n):
        for j in range(n):
            bi+=d[l]*((Q[l]-(l<j)*eye)@(J[j]@x))
            quad+=d[l].conjugate()*d[j]*(Q[l]@(Q[j]@x)-Q[max(l,j)]@x)
    linear=(q+1j*np.expm1(1j*q))*sum(k*(b@x) for k,b in zip(z,J))+q*bi
    direct=h*(S@x)-S@(h*x)+q*(S@jx)
    errors=[norm((S-S0)@x),norm(dag(S)@(S@x)-x-quad),norm(linear-direct)]
    assert max(errors)<3e-10
    return *errors,norm(quad),norm(direct),norm(jx)

names="telescope gram linear gram_size raw_size current".split()

def physical():
    yield "n mix h beta q".split()+names
    for key,H,th,cuts,Z in cases():
        eig,u=np.linalg.eigh(H)
        T=np.kron(u,u.conjugate())
        h=(eig[:,None]-eig[None,:]).ravel()
        P=[v@dag(v) for v in (dag(T)@c for c in cuts)]
        x=(dag(T)@Z.ravel())*np.exp(.718j*h)
        for q in (.019,-.04,.16,-.43,.72,1.28):
            yield *key,q,*defects(P,h,x,q)

def randomflags():
    yield "n count scale q".split()+names
    rng=np.random.default_rng(402714)
    for n in (7,12,18,25):
        for _ in range(30):
            rate=rng.uniform(.01,.42)
            q=rng.uniform(-1.,1.)
            def normal(shape):
                return rng.normal(size=shape)+1j*rng.normal(size=shape)
            h=np.sort(rng.normal(size=n))
            x=normal(n)
            x/=norm(x)
            U=np.linalg.qr(normal((n,n)))[0]
            P=[]
            for k in range(1,n,2):
                v=np.linalg.qr(U[:,:k]+rate*normal((n,k))/np.sqrt(n))[0]
                P.append(v@dag(v))
            yield n,len(P),rate,q,*defects(P,h,x,q)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    a=p.parse_args()
    store("physics",physical(),a.save)
    store("flags",randomflags(),a.save)
