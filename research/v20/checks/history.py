"""Stress-test two inequalities used for correlated inputs and parity windows."""
from pathlib import Path
import importlib.util
spec=importlib.util.spec_from_file_location("spectrum",Path(__file__).with_name("spectrum.py"))
sp=importlib.util.module_from_spec(spec)
spec.loader.exec_module(sp)
import numpy as np
from scipy.linalg import expm
rng=np.random.default_rng(271420)
def draw(m,n):
    return rng.normal(size=(m,n))+1j*rng.normal(size=(m,n))
def tail(X,d):
    r=len(X)//d
    return np.einsum('axay->xy',X.reshape(d,r,d,r))
def z(n,i):
    return np.diag(1.-2.*((np.arange(1<<n)>>(n-1-i))%2))
def gibbs(n,h,beta):
    W=sp.parts(n,h,beta)[0]
    return W@W.T
def average():
    # B depends on the past. Use the same random coordinates in S and B.
    worst=0.
    for _ in range(80):
        n=5
        left=2
        mark=int(rng.integers(left,n))
        r=int(rng.integers(left,n))
        actual=before=0
        for i in range(6):
            X=draw(1<<n,4)
            S=X@X.conj().T/800.
            A=X[:4]
            A=A+A.conj().T
            A/=np.linalg.norm(A,ord=2)
            M=np.kron(A,np.eye(8))@z(n,r)
            before=before+tail(S,1<<mark)
            actual=actual+tail(S+M@S@M,1<<mark)
        Z=np.eye(len(before)) if r<mark else z(n-mark,r-mark)
        smallest=np.linalg.eigvalsh(before+Z@before@Z-actual)[0]
        worst=min(worst,smallest)
        assert smallest>=-1.e-10
    print("Correlated history majorants",80,"worst negative part",abs(worst))

def reset_observable(A,y,h,beta,n):
    d=1<<y
    r=len(A)//d
    rho=gibbs(n-y,h,beta)
    return np.kron(np.einsum("ixjy,yx->ij",A.reshape(d,r,d,r),rho),np.eye(r))
def controlled():
    n,p=6,3
    theta=.04
    X=np.ones(1<<n)
    X[1::4]=0
    X[2::4]=0
    obs=np.diag(X)
    for j in range(36):
        h=float(rng.choice([.25,.63,1.]))
        beta=float(rng.choice([.71,2.]))
        HL=sp.ising(p,h)
        B=expm(theta*HL)
        D=expm(-theta*HL)
        R=np.kron(B,np.eye(1<<(n-p)))
        L=np.kron(D,np.eye(1<<(n-p)))
        # A schedule with attenuation, reversal, a suffix reset and two pulses.
        A=obs
        cap=1.
        for i in range(2):
            t=float(rng.uniform(.1,2.))*(-1)**i
            y=int(rng.integers(p,n))
            H=sp.ising(n,h)
            u=rng.random()
            for x in range(y):
                for l in range(y,n):
                    H-=(1.-u)*(l-x)**(-2.5)*(z(n,x)@z(n,l))
            K=R@H@L-H
            cap*=np.exp(2*abs(t)*np.linalg.norm(K,ord=2))
            U=expm(1j*t*H)
            A=U.conj().T@A@U
            P=z(n,int(rng.integers(n)))
            A=P@A@P
            cap*=np.linalg.norm(R@P@L,ord=2)**2
            if i==0:
                y=int(rng.integers(p,n))
                C=reset_observable(R@A@L,y,h,beta,n)
                A=reset_observable(A,y,h,beta,n)
                assert np.linalg.norm(R@A@L-C)<1.e-10
        G=reset_observable(A,p,h,beta,n)[::8,::8]
        assert np.linalg.norm(G-G[::-1,::-1])<1.e-10
        assert np.linalg.norm(B@G@D,ord=2)<=cap+1.e-10
        assert np.linalg.eigvalsh(G)[0]>-1.e-9
    print("Attenuated signed schedules including pulses and reset",36)
if __name__=="__main__":average();controlled()
