from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse,chain,unitary,gibbs,I,X,Y,Z,tensor

"""Small-chain checks use the physical Gibbs transport at every cut."""
from scipy.integrate import solve_ivp
from numpy.polynomial.legendre import leggauss
from functools import lru_cache

def setup(n,h,beta):
    ops,bonds,field=chain(n,2.5,h)
    H=sum(bonds.values())+sum(field)
    w=gibbs(H,beta)
    E,U=np.linalg.eigh(H)
    def tau(s,v):
        t=(U*np.exp(1j*s*E))@dag(U)
        return t@v@dag(t)
    V=ops[0][1]@w
    @lru_cache(None)
    def frame(k):
        K=sum(A for (i,j),A in bonds.items() if i<k<=j)
        F=H-K
        def rhs(z,S):
            energies,W=np.linalg.eigh(F+z*K)
            x=beta*(energies[:,None]-energies)/4
            g=np.ones_like(x)
            np.divide(np.tanh(x),x,out=g,where=x!=0)
            A=W@(g*(dag(W)@K@W))@dag(W)
            return (-beta/4*A@S.reshape(H.shape)).ravel()
        y=solve_ivp(rhs,(0,1),np.eye(len(E),dtype=complex).ravel(),
                    rtol=1e-10,atol=1e-12,method="DOP853")
        assert y.success
        S=y.y[:,-1].reshape(H.shape)
        oo,bb,ff=chain(n-k,2.5,h)
        right=gibbs(sum(ff)+sum(bb.values()),beta)
        m=2**k
        rows=[(S@np.kron(a.reshape(m,m),right)@dag(S)).ravel() for a in np.eye(m*m)]
        Q=np.linalg.qr(np.array(rows).T)[0]
        assert norm(Q@dag(Q)@w.ravel()-w.ravel())<1e-8
        return Q
    def proj(k,v):
        if k==0: return np.zeros_like(v)
        Q=frame(k)
        return (Q@(dag(Q)@v.ravel())).reshape(H.shape)
    return V,w,tau,proj,frame,ops


def spinmaps(n,h,beta):
    ops,bonds,field=chain(n,2.5,h)
    H=sum(bonds.values())+sum(field)
    w=gibbs(H,beta)
    E,U=np.linalg.eigh(H)
    def tau(s,v):
        t=(U*np.exp(1j*s*E))@dag(U)
        return t@v@dag(t)
    V=ops[0][1]@w
    @lru_cache(None)
    def factors(k):
        K=sum(A for (i,j),A in bonds.items() if i<k<=j)
        F=H-K
        def rhs(z,S):
            energies,W=np.linalg.eigh(F+z*K)
            x=beta*(energies[:,None]-energies)/4
            g=np.ones_like(x)
            np.divide(np.tanh(x),x,out=g,where=x!=0)
            A=W@(g*(dag(W)@K@W))@dag(W)
            return (-beta/4*A@S.reshape(H.shape)).ravel()
        y=solve_ivp(rhs,(0,1),np.eye(len(E),dtype=complex).ravel(),
                    rtol=1e-10,atol=1e-12,method="DOP853")
        assert y.success
        S=y.y[:,-1].reshape(H.shape)
        oo,bb,ff=chain(n-k,2.5,h)
        right=gibbs(sum(ff)+sum(bb.values()),beta)
        m=2**k
        return S,right,m

    def proj(k,v):
        if k<1: return np.zeros_like(v)
        if k>=n: return v
        S,B,m=factors(k)
        def syn(X): return S@np.kron(X,B)@dag(S)
        def ana(Y):
            z=(dag(S)@Y@S).reshape(m,len(B),m,len(B))
            return np.einsum('abcd,bd->ac',z,B.conj())
        r=ana(v)
        x=np.zeros_like(r)
        p=r.copy()
        rr=np.vdot(r,r).real
        threshold=1e-25*norm(v)**2
        for _ in range(120):
            if rr<=threshold: break
            q=ana(syn(p))
            alpha=rr/np.vdot(p,q).real
            x+=alpha*p
            r-=alpha*q
            s=np.vdot(r,r).real
            p=r+(s/rr)*p
            rr=s
        assert rr<=threshold
        return syn(x)
    return V,w,tau,proj,ops
