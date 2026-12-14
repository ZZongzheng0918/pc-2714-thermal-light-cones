"""Diagnostics for one-sided smooth clipping and the adaptive recurrence."""
import numpy as np
from scipy.linalg import eigh, expm
from pathlib import Path
import runpy

L=runpy.run_path(str(Path(__file__).with_name("finite.py")))
X,Y,Z,I,kron,bp,coord=[L[k] for k in ("X","Y","Z","I","kron","bp","coordinates")]

def smooth(x,M):
    a=abs(x)/M
    fac=np.ones_like(x,dtype=float)
    fac[a>=2]=0
    mask=(a>1)&(a<2)
    t=a[mask]-1
    fac[mask]=1/(1+np.exp(np.clip(1/(1-t)-1/t,-600,600)))
    return x*fac

def apply(S,M):
    s,U=eigh(S)
    return (U*smooth(s,M))@U.conj().T

def model(seed):
    rng=np.random.default_rng(seed)
    n=5
    def site(i,h):
        B=[I]*n
        B[i]=h
        return kron(B)
    xs=[site(i,X) for i in range(n)]
    zs=[site(i,Z) for i in range(n)]
    F=sum(.34*x+.2*z for x,z in zip(xs,zs))+.21*zs[3]@zs[4]+.18*xs[1]@xs[2]
    # A is site 0, B sites 1 and 2, C sites 3 and 4. The sending cell straddles A and B.
    beta=(.25,1.,2.,4.,6.)[seed]
    b=beta/2
    B=.34*(kron([X,I])+kron([I,X]))+.2*(kron([Z,I])+kron([I,Z]))+.18*kron([X,X])
    C=.34*(kron([X,I])+kron([I,X]))+.2*(kron([Z,I])+kron([I,Z]))+.21*kron([Z,Z])
    wB=coord(B,b)[0]
    wC=coord(C,b)[0]
    pieces=[]
    U=[]
    for k in range(3):
        angle=rng.uniform(.2,1.1)
        U.append(np.cos(angle)*zs[k]+np.sin(angle)*xs[k])
    a=rng.uniform(.62,1,(3,2))
    M=1.59
    V=[]
    for j in range(2):
        bare=zs[3+j]
        v=kron([Z,I] if j==0 else [I,Z])
        center=np.trace(wC@wC@v).real
        V.append(v-center*np.eye(4))
        S=sum(a[i,j]*U[i] for i in range(3))
        g=apply(S,M)
        assert np.linalg.norm(S-g)>.001
        pieces.append(g@(bare-center*np.eye(32)))
        assert np.linalg.norm(g@bare-bare@g)<1e-10
    K=sum(pieces)*3**(-2.21)
    assert np.linalg.norm(K@F-F@K)>.01
    A=rng.normal(size=(2,2))+1j*rng.normal(size=(2,2))
    A/=np.linalg.norm(A)
    init=kron([A,wB,wC])
    # Resolve the simultaneous eigenspaces in the sending cell explicitly.
    rightprob=[]
    for pattern in range(8):
        sg=np.array([1-2*((pattern>>i)&1) for i in range(3)])
        co=smooth(sg@a,M)
        phi=sum(co[j]*V[j] for j in range(2))
        rightprob.append(np.linalg.norm(phi@wC))
    upper=max(rightprob)*3**(-2.21)
    val=max(np.linalg.norm(K@init),np.linalg.norm(init@K))
    assert val<=upper+1e-11
    G=bp(F,K,b)
    resid=np.linalg.norm(G@expm(-b*F)@G.conj().T-expm(-b*(F+K)))/np.linalg.norm(expm(-b*(F+K)))
    assert resid<1e-10
    print(f"beta={beta:4g} action={val:.6g} sector_bound={upper:.6g} bp_residual={resid:.2e}")

def adaptive():
    # Test in units of z to avoid underflow for the tiny threshold in Lemma 10.
    count=0
    for alpha in [2.001,2.05,2.22,2.499,2.5]:
        s=alpha-1.5
        for j in (0,1,2,8,32,80):
            A=3-2*2.**(-j)
            for k in (12,13,16,20,32,48):
                theta=2.**(-k)
                z=theta**8
                # D'/D, where D' is the available distance and D the crossover.
                for ratio in np.geomspace(1e-8,1e12,121):
                    h=lambda x:min(x**(-s),x**(-s-.5))
                    H=lambda c:h(c*ratio)/h(ratio)
                    f=lambda r:A*r*(1+128*(z*r)**.125)
                    lhs=2*f(H(1-theta))+z*f(H(theta))**2+2.**(-j)*H(1-2*theta)
                    rhs=2*(A+2.**(-j))*(1+128*(2*z)**.125)
                    assert lhs<=rhs+1e-13
                    count+=1
    print(f"PASS {count} adaptive steps, including crossovers and the critical exponent")

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    for seed in range(5):model(seed)
    adaptive()
