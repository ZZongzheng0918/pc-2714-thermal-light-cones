"""Finite checks for Sections 12-13. No finite sweep proves the uniform estimates."""
import itertools
import numpy as np
from scipy.linalg import eigh
from scipy.special import logsumexp

def thermal():
    rng=np.random.default_rng(2714)
    I=np.eye(2)
    Z=np.diag([1.,-1.])
    X=np.array([[0.,1.],[1.,0.]])
    n=6
    def site(i,o):
        A=np.eye(1)
        for j in range(n):
            A=np.kron(A,o if j==i else I)
        return A
    z=np.array([site(i,Z) for i in range(n)])
    H=sum(.53*site(i,X) + .1*(i%2)*z[i] for i in range(n))
    H+=sum((j-i)**-2.25*(z[i]@z[j]) for i in range(n) for j in range(i+1,n))
    e,U=eigh(H)
    zs=np.array([np.diag(w) for w in z])
    Probes=[U.conj().T@w@U for w in (site(0,X),site(n-1,Z))]
    for beta in [.2,1.,2.,5.]:
        a=-beta*e
        q=np.exp(a-logsumexp(a))
        p=(abs(U)**2)@q
        centered=zs-(zs@p)[:,None]
        cov=(centered*p)@centered.T
        largest=np.linalg.eigvalsh(cov)[-1]
        scores=[]
        for _ in range(50):
            v=rng.normal(size=n)
            v/=np.linalg.norm(v)
            y=v@centered
            assert abs(y@p)<1e-10
            assert (y*y)@p<=largest+1e-10
            for lam in (.2,1.,-3.,10.,-20.):
                s=logsumexp(np.log(p)+lam*y)/(lam*lam)
                assert 0<=s<=n/2+1e-8
                scores.append(s)
        A,B=Probes
        def size(C):
            return np.linalg.norm(q[:,None]**.25*C*q[None,:]**.25)
        defects=[]
        for t in (-3.,-.15,.7,2.):
            V=np.exp(1j*t*(e[:,None]-e[None,:]))
            At=A*V
            Bt=B*V.conj()
            defects.append(abs(size(At@B-B@At)-size(Bt@A-A@Bt)))
        assert max(defects)<1e-11
        print(f"beta={beta:.2f} top_cov={largest:.5f} max_sampled_log_mgf_ratio={max(scores):.5f} reversal_residual={max(defects):.3g}")

def unequal():
    # Same-sign rectangles. The infinity-to-two norm equals the all-ones test.
    a=9/4
    gamma=2/3
    print("L    scaled_forward   scaled_reverse  scaled_spectral_lower_bound")
    for k in range(4,13):
        L=2**k
        n=L//4
        delta=int(np.ceil(L**(1-gamma)-1.e-10))
        A=np.arange(n)
        C=3*L//2+np.arange(n)
        active=A%delta==0
        r=C[None,:]-A[:,None]
        assert np.min(r)>=L and np.max(r)<2*L
        M=np.power(r.astype(float),np.where(active[:,None],-a,-3.))
        fw=np.linalg.norm(M.sum(0))*L**(13/12)
        rv=np.linalg.norm(M.sum(1))*L**(11/12)
        sp=np.linalg.norm(M[active].sum(0))/np.sqrt(active.sum())*L**(17/12)
        assert min(fw,rv,sp)>.01 and max(fw,rv,sp)<4
        print(f"{L:4d} {fw:14.6f} {rv:16.6f} {sp:17.6f}")

def sector():
    rng=np.random.default_rng(172714)
    for m in range(1,8):
        signs=np.array(list(itertools.product([-1.,1.],repeat=m)))
        raw=rng.normal(size=(m,m))
        allrows=signs@raw
        u=signs[np.linalg.norm(allrows,axis=1).argmax()]
        ratios=[]
        for scale in [.1,.01,.001]:
            M=scale*raw/np.linalg.norm(u@raw)
            coeff=u@M
            z=np.exp(2j*(signs@coeff))
            norm=np.linalg.norm(z-z.mean())/np.sqrt(len(z))
            pred=np.sqrt(-np.expm1(2*np.log(np.cos(2*coeff)).sum()))
            assert abs(norm-pred)<1.e-11
            ratios.append(norm/(2*scale))
        assert abs(1-ratios[-1])<2.e-6
    print("PASS exact polarized-sector calculation for 21 signed matrices")

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    thermal()
    unequal()
    sector()
