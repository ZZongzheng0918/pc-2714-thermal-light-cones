"""Check a retarded double commutator and the positive order of a parity pinch."""
from pathlib import Path
import importlib.util
spec=importlib.util.spec_from_file_location("spectrum",Path(__file__).with_name("spectrum.py"))
sp=importlib.util.module_from_spec(spec)
spec.loader.exec_module(sp)
import numpy as np
from scipy.linalg import expm
from numpy.polynomial.legendre import leggauss
def pauliX(n,i):
    return np.eye(1<<n)[np.arange(1<<n)^(1<<(n-1-i))]
def rtrace(A,d):
    r=len(A)//d
    return np.einsum("ixiy->xy",A.reshape(d,r,d,r))
def turn(U,A):
    return U@A@U.conj().T
def deriv(X,A):
    return 1j*(X@A-A@X)
def timeflow(H):
    w,V=np.linalg.eigh(H)
    return lambda t,A: turn((V*np.exp(1j*t*w))@V.T,A)
def check():
    n=5
    l=3
    h=.77
    d=1<<n
    dim=1<<l
    H=sp.ising(n,h)
    X=sum(pauliX(n,k) for k in range(l))
    H0=H-h*X
    z=np.arange(d)>>(n-l)
    P=np.diag([(-1)**int(k).bit_count() for k in z])
    assert np.allclose(P@H0@P,H0) and np.allclose(P@X@P,-X)
    T,T0=timeflow(H),timeflow(H0)
    rng=np.random.default_rng(202712)
    B=rng.normal(size=(d,7))+1j*rng.normal(size=(d,7))
    sig=B@B.conj().T
    sig/=np.trace(sig)
    pinch=lambda A:(A+P@A@P)/2
    A=pinch(sig)
    assert np.linalg.eigvalsh(2*A-sig)[0]>-1.e-11
    assert np.allclose(rtrace(sig,dim),rtrace(A,dim))
    # Exact static sector formula on arbitrary correlated input.
    for t in (.12,.71,1.6,-1.25):
        r=d//dim
        target=rtrace(T0(t,A),dim)
        approx=np.zeros_like(target)
        for m in range(dim):
            k=slice(m*r,(m+1)*r)
            approx+=turn(expm(1j*t*H0[k,k]),A[k,k])
        assert np.max(abs(target-approx))<2.e-11
        points,weights=leggauss(24)
        D=np.zeros_like(A)
        for a,wa in zip(points,weights):
            u=(1+a)*t*.5
            S=np.zeros_like(A)
            for b,wb in zip(points,weights):
                v=(1+b)*u*.5
                S+=wb*T0(u-v,deriv(X,pinch(T(v,A))))
            D+=wa*T0(t-u,deriv(X,S))*u*.5
        measured=target+h*h*t*.5*rtrace(D,dim)
        assert np.linalg.norm(measured-rtrace(T(t,A),dim))<5.e-11
    print("Four retarded identities and static sector sums checked to 5e-11")
def profile():
    rng=np.random.default_rng(271420)
    # Summed fields for a random word. Group only the left distances.
    L=1500
    Z=rng.choice([-1.,1.],size=L)
    y=np.arange(1.,161.)
    t=np.arange(L)
    exact=Z@(t[:,None]+y[None,:])**(-2.5)
    for m in (5,11,19):
        f=Z[0]*y**(-2.5)
        c=1
        bound=0.
        while c<L:
            a=1.5*c
            vec=t[c:2*c]-a
            v=Z[c:2*c]
            coeff=1.
            for r in range(m):
                f+=coeff*(v@((vec/c)**r))*(c/(a+y))**r*(a+y)**(-2.5)
                coeff*=-(2.5+r)/(r+1.)
            bound+=8.*(m+2)**2*3.**(-m)*c**(-.5)
            c*=2
        assert abs(f-exact).sum()<bound
        print("order",m,"l1 error %.4e"%abs(f-exact).sum())
if __name__=="__main__":
    check()
    profile()
