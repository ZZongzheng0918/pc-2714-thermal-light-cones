"""Pure senders with exactly thermal terminal marginals before an energy measurement.
Check the true domination factor afterwards and compute reversed work in two ways.
The receiver operation is a unitary pulse. No lowering or asymptotics are inferred.
"""
from pathlib import Path
import importlib.util
root=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location("sp",root/"checks/spectrum.py")
sp=importlib.util.module_from_spec(spec)
spec.loader.exec_module(sp)
import numpy as np
from scipy.linalg import eigh, eigvalsh,expm
from itertools import product
rng=np.random.default_rng(1719)
def gibbs(H,b):
    h,U=eigh(H)
    p=np.exp(-b*(h-h[0]))
    p/=p.sum()
    return (U*p)@U.T
def rootH(S):
    d,X=eigh(S)
    return (X*np.sqrt(d.clip(0)))@X.conj().T
def marg(X):
    return np.trace(X.reshape(4,4,4,4),axis1=0,axis2=2)
def half(H,b):
    return expm(.5*b*H)*np.sqrt(np.trace(expm(-b*H)))
def go(h,beta,zeta):
    L=sp.ising(4,h)
    bath=sp.ising(3,h)
    R=gibbs(bath,beta)
    M=sp.ising(2,h)
    G=gibbs(M,beta-zeta)
    U,_=np.linalg.qr(rng.normal(size=(4,4))+1j*rng.normal(size=(4,4)))
    v=(U@rootH(G).T).reshape(-1)
    tau=np.outer(v,v.conj())
    assert np.max(abs(marg(tau)-G))<1.e-9
    el,P=eigh(L)
    pinched=(P*abs(P.T@v)**2)@P.T
    check=half(M,beta-zeta)
    k=eigvalsh(check@marg(pinched)@check)[-1]
    assert k>=1-1.e-9
    H=sp.ising(7,h)
    f=expm(.81j*H)
    Z=np.kron(np.diag([1,-1]),np.eye(4))
    V=f.conj().T@np.kron(np.eye(16),Z)@f
    V0=np.kron(P.T,np.eye(8))@V@np.kron(P,np.eye(8))
    prob=np.zeros((16,16))
    for i in range(16):
        for j in range(16):
            v0=V0[8*i:8*i+8,8*j:8*j+8]
            prob[i,j]=np.trace(v0@R@v0.conj().T).real*abs(P[:,j]@v)**2
    assert abs(np.sum(prob)-1)<1.e-8
    err=[]
    for s in (-.03,.03):
        X=np.kron(rootH(pinched),rootH(R))
        Y=np.kron(expm(s*L),np.eye(8))@V@np.kron(expm(-s*L),np.eye(8))@X
        val=np.vdot(Y,Y).real
        ref=np.sum(prob*np.exp(2*s*(el[:,None]-el[None,:])))
        err.append(abs(val-ref))
    return k,max(err)
rows=np.array([go(*a) for a in product((.25,.63,1.),(.71,1.,2.),(-.14,.14)) for _ in range(4)])
print("Cases",len(rows),"post-pinch domination",rows[:,0].min(),rows[:,0].max(),"max two-measurement error",rows[:,1].max())
assert rows[:,1].max()<1.e-8
