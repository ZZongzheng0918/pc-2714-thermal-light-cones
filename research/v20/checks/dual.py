"""Bound the signed short-piece optimization from both sides on four sites.

A feasible positive input gives a lower bound. A shifted positive witness
gives an upper bound. The floating point residuals are diagnostics only.
"""
from pathlib import Path
import importlib.util
spec=importlib.util.spec_from_file_location("spectrum",Path(__file__).with_name("spectrum.py"))
sp=importlib.util.module_from_spec(spec)
spec.loader.exec_module(sp)
import numpy as np
from scipy.sparse.linalg import expm_multiply
from scipy.optimize import minimize

def power(X,t):
    w,V=np.linalg.eigh((X+X.conj().T)*.5)
    return (V*(np.maximum(0.,w)**t))@V.conj().T

def pn(X,t):
    return np.linalg.norm(np.linalg.eigvalsh(X),ord=t)

def gibbs(n,h,beta):
    W=sp.parts(n,h,beta)[0]
    return W@W.T

def solve(A,d,B,p):
    r=len(B)
    N=r*d
    fac=np.linalg.inv(B)
    def rho(X): return np.einsum('axay->xy',X.reshape(d,r,d,r))
    def matrix(x):
        return (x[:N*N]+1j*x[N*N:]).reshape(N,N)
    def pair(x):
        X=matrix(x)
        S=X@X.conj().T
        Y=B@rho(S)@B
        W=B@power(Y,p-1.)@B
        G=np.kron(np.eye(d),W)-A
        return X,S,Y,W,G
    def fun(x):
        X,S,Y,W,G=pair(x)
        value=pn(Y,p)**p/p-np.vdot(A,S).real
        grad=2*(G@X)
        return value,np.r_[grad.real.ravel(),grad.imag.ravel()]
    scale=np.linalg.norm(A,ord=2)
    A=A/scale
    x0=np.r_[(.1*np.eye(N)).ravel(),np.zeros(N*N)]
    sol=minimize(fun,x0,jac=True,method='L-BFGS-B',
                 options={"maxiter":3000,"maxcor":25,"ftol":1.e-15,"gtol":2.e-12})
    X,S,Y,W,G=pair(sol.x)
    lower=max(0.,np.vdot(A,S).real/pn(Y,p))
    # The shift makes both feasibility conditions hold, independently of
    # convergence of the optimizer. Check them again by diagonalization.
    W=W+np.eye(r)*(max(0.,-np.linalg.eigvalsh(G)[0],-np.linalg.eigvalsh(W)[0])+1.e-12)
    assert np.linalg.eigvalsh(np.kron(np.eye(d),W)-A)[0]>=-1.e-13
    assert np.linalg.eigvalsh(W)[0]>=-1.e-13
    upper=pn(fac@W@fac,p/(p-1.))
    assert lower<=upper+2.e-12
    return scale*lower,scale*upper

def case(h,beta,s,sign,advance,extra):
    n=4
    N=1<<n
    q=.125
    p=1/(1-2*q)
    d=r=4
    H=sp.ising(n,h)
    H0=H.copy()
    for i in (2,3):
        index=np.arange(N)
        H0[index,index^(1<<i)]=0
    Z=1.-2.*((np.arange(N)[:,None]>>np.arange(3,-1,-1))%2)
    parity=Z[:,0]*Z[:,1]
    # A finite exterior of two sites. The toy range is 2. We test the
    # retained maps, without using the asymptotic range estimate.
    extra_terms=np.zeros((N,N))
    if extra:
        for i in range(-2,2):
            for j in range(i+3,4):
                v=Z[:,j] if i<0 else Z[:,i]*Z[:,j]
                extra_terms+=2*(j-i)**(-2.5)*np.outer(v,v)
    def generator(K):
        return (-sign*1j*(np.kron(K,np.eye(N))-np.kron(np.eye(N),K.T))
                +np.diag(extra_terms.ravel()))
    dim=r>>advance
    D=np.zeros((dim,dim))
    D[0,0]=1.
    C=power(gibbs(2-advance,h,beta),q)
    D/=pn(C@D@C,1/(2*q))
    vec=np.kron(np.eye(N//dim),D).ravel()
    def effect(K):
        return expm_multiply(s*generator(K),vec).reshape(N,N)
    A=effect(H)-effect(H0)
    A=.5*(A+parity[:,None]*A*parity[None,:])
    assert np.linalg.norm(A-A.conj().T)<1.e-10
    B=np.linalg.inv(power(gibbs(2,h,beta),q))
    lower,upper=solve(A,d,B,p)
    print("h=%.2f beta=%.2f t=%+.2f advance=%d extra=%s [%.10f, %.10f] width=%.3g"%
          (h,beta,s*sign,advance,extra,lower,upper,upper-lower))
    assert upper-lower<2.e-5

if __name__=="__main__":
    for b in (False,True):
        for a in (0,1):
            for args in ((.63,.71,.8,1),(.25,2.,1.1,-1)):
                case(*args,a,b)
