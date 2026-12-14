"""Independent finite checks for Section 14. Use python -I -B checks/moments.py."""
from pathlib import Path
import math
import sys
import numpy as np
from scipy.linalg import eigh, svdvals, expm
from scipy.special import gammaln, logsumexp
sys.path.insert(0,str(Path(__file__).resolve().parent))
from finite import X,Y,Z,I,kron,bp,coordinates,left_projection,n2

def sample(beta,seed):
    rng=np.random.default_rng(seed)
    def local():
        v=rng.normal(size=3)
        return sum(a*b for a,b in zip(v/np.linalg.norm(v),[X,Y,Z]))
    m=3
    alpha=2.17
    A,B=kron([X,I,I]),kron([I,I,Y])
    terms=[]
    for i in range(m):
        for j in range(i,m):
            v=[I]*m
            v[i]=local()
            if j>i: v[j]=local()
            terms.append((i,j,kron(v)*rng.uniform(.35,.95)*max(1,j-i)**(-alpha)))
    H=sum(z for i,j,z in terms)
    e,U=eigh(H)
    omega,quarter=coordinates(H,beta/2)
    rho=np.exp(-beta*e)
    rho/=rho.sum()
    q=.035
    p=1/(.5-q)
    w=(U*rho**(-q))@U.conj().T
    def moment(V):
        return max(np.linalg.norm(svdvals(J),ord=p) for J in [w@V,V@w])
    rot=expm(.72j*H)
    evolve=lambda V:rot@V@rot.conj().T
    assert abs(moment(evolve(A@omega))-moment(A@omega))<1e-9
    # Explicit Gram inverse versus direct thin QR. Row-major vectorization.
    F=sum(t for i,j,t in terms if j<1 or i>=1)
    g=bp(F,H-F,beta/2)
    G=np.kron(g,g.conj())
    r=coordinates(sum(t for i,j,t in terms if i>=1)[:4,:4],beta/2)[0]
    V=np.stack([np.kron(a,r).ravel() for a in np.eye(4).reshape(4,2,2)],1)
    E=V@V.conj().T
    T=E@G.conj().T@G@E+np.eye(64)-E
    P=G@E@np.linalg.solve(T,E@G.conj().T)
    qr=left_projection(terms,3,H,1,beta/2)[0]
    gram=n2(P-qr)
    assert gram<2e-9 and n2(P@omega.ravel()-omega.ravel())<1e-9
    # Verify the two right paths only agree on the Gibbs line after normalization.
    F0=sum(t for i,j,t in terms if i==j)
    Y0=sum(t for i,j,t in terms if (i,j)==(1,2))
    ZR=.28*kron([I,I,Z])
    g1=bp(F0,Y0,beta/2)
    g2=bp(F0+Y0,ZR,beta/2)
    g3=bp(F0,Y0+ZR,beta/2)
    o=coordinates(F0,beta/2)[0]
    a1=g2@g1@o@g1.conj().T@g2.conj().T
    a2=g3@o@g3.conj().T
    paths=n2(a1-a2)
    assert paths<1e-9 and n2(g2@g1-g3)>1e-10
    # Decompose the physical commutator and test both directions in energy space.
    de=e[:,None]-e[None,:]
    def bands(X):
        def bump(u):
            d=np.maximum(1e-15,1-u*u)
            return np.exp(-1/d)
        R=int(de.max())+2
        weights={i:bump(de-i) for i in range(-R,R+1)}
        norm=sum(weights.values())
        return {i:v/norm*(U.conj().T@X@U) for i,v in weights.items()}
    sym=(rho[:,None]*rho[None,:])**.25
    om=np.sqrt(rho)
    recon=np.zeros_like(A,dtype=complex)
    pairs=0
    for i,J in bands(A).items():
        for j,K in bands(B).items():
            D=J*np.exp(.72j*de)
            C=K@D-D@K
            recon+=C
            if n2(C)<1e-13:continue
            pairs+=1
            assert n2((K@(D*om)-(D*om)@(K*np.exp(beta*de/2)))-C*om)<1e-9
            assert n2(C*(np.abs(de-i-j)>2+1e-12))<1e-10
            # After adjoint and swap, the smaller shifted center is the output.
            sign=1 if i+j>=0 else -1
            a,b=sorted([i*sign,j*sign],reverse=True)
            W=C if sign==1 else C.conj().T
            assert 2*max(0,b)<=a+b and abs(b)<=a
            assert n2(sym*W)<=math.exp(beta*(2-a-b)/4)*n2(W*om)+1e-12
    phys=quarter@(B@evolve(A)-evolve(A)@B)@quarter
    res=n2(U@(sym*recon)@U.conj().T-phys)
    assert res<1e-9
    print(f'beta={beta:.2f} gram={gram:.3g} path={paths:.3g} map_difference={n2(g2@g1-g3):.3g} frequency_pairs={pairs} reconstruction={res:.3g}')

def bands():
    # Compare exact sector averages to the predicted scaling.
    q=.04
    count=0
    ratios=[]
    for m in [256,1024,4096,16384,65536,262144]:
        for u in [1.,1.25,2.,m**.25/2,math.sqrt(m)/8]:
            k=np.arange(2*math.ceil(u*math.sqrt(m)/2), (u+1)*math.sqrt(m)+1e-8, 2)
            logw=gammaln(m+1)-gammaln(1+(m+k)/2)-gammaln(1+(m-k)/2)-m*math.log(2)
            logprob=logsumexp(logw)
            assert logprob<=-u*u/2+1e-7
            assert .01< (1-q*logprob)/(1+u*u) < 3
            for alpha in [2.01,2.25,2.5,2.9]:
                arg=2*(3*m)**(-alpha)*k
                leak=np.sqrt(np.exp(logw-logprob)@(-np.expm1(m*np.log1p(-np.sin(arg)**2))))
                ratio=leak/(2*3**(-alpha)*u*m**(1-alpha))
                assert .999<ratio<2.001
                count+=1
                ratios.append(ratio)
    print(f'PASS {count} magnetization bands, scaled leakage {min(ratios):.6f} to {max(ratios):.6f}')

def additive():
    # Check error transport at random splitting coefficients, including saturation.
    rng=np.random.default_rng(2714)
    for _ in range(20000):
        K0=10**rng.uniform(0,3)
        K=K0**2+2*K0+2
        j=int(rng.integers(0,16))
        M=rng.uniform(1,250)
        eps=K**j*math.exp(-M)
        fq=float(rng.uniform(0,1))
        total=K0*eps+eps+fq*eps+K0**2*eps+K0*math.exp(-M)
        assert total<=K*eps*(1+1e-12)
    print('PASS 20000 additive-error budgets')

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    for k,b in enumerate([.25,1.,2.,4.]):sample(b,2714+k)
    bands()
    additive()
