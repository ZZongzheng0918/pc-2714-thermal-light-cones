"""Diagnostics for the matrix test in Section 6. All sizes are finite."""
import numpy as np
import sys
from pathlib import Path
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parent))
from thermal import X,Y,Z,on
from scipy.linalg import eigh

def comm(a,b):return a@b-b@a

def check(seed,alpha,beta):
    n=4
    D=1<<n
    rng=np.random.default_rng(seed)
    iden=np.eye(D)
    obs=[X,Y,Z]
    E=np.stack([[on(n,i,U) for U in obs] for i in range(n)])
    H=sum(rng.uniform(-.4,.4)*E[i,i%3] for i in range(n))
    c=np.zeros((n,n,3,3))
    for i in range(n):
        for j in range(i+1,n):
            c[i,j]=rng.uniform(-.12,.12,size=(3,3))*(j-i)**(-alpha)
            for a,b in product(range(3),repeat=2):H+=c[i,j,a,b]*(E[i,a]@E[j,b])
    e,V=eigh(H)
    p=np.exp(-beta*e)
    p/=sum(p)
    root=(V*np.sqrt(p))@V.conj().T
    # Use an independent orthonormal basis in the vectorized representation.
    P=[]
    for k in range(n):
        l=2**(k+1)
        B=np.stack([(np.kron(M,np.eye(D//l))@root).ravel() for M in np.eye(l*l).reshape(l*l,l,l)],axis=1)
        q,_=np.linalg.qr(B)
        P.append(q@q.conj().T)
    constant=np.outer(root.ravel(),root.ravel().conj())
    levels=[P[0]-constant]+[P[k]-P[k-1] for k in range(1,n)]
    F=sum((k+1)*L for k,L in enumerate(levels))
    gen=1j*(np.kron(H,iden)-np.kron(iden,H.T))
    velocity=comm(F,gen)
    assert np.linalg.norm(velocity-velocity.conj().T)<1e-10
    vmax=max(abs(np.linalg.eigvalsh(velocity)))
    best=0.
    ratios=[]
    errors=[]
    for m in range(n-1):
        for a,b in product(range(3),repeat=2):
            M=c[:m+1,m+1:,a,b]*np.arange(1,n-m)
            best=max(best,max(np.linalg.norm(np.array(u)@M) for u in product([-1.,1.],repeat=m+1)))
        B={}
        for j in range(m+1,n):
            for b in range(3):
                B[j,b]=sum(c[i,j,a,b]*E[i,a] for i in range(m+1) for a in range(3))
        l=2**(m+1)
        zend=np.zeros(l)
        zend[0]=1
        for a in range(3):
            _,basis=eigh(obs[a])
            u=rng.choice([-1,1],size=m)
            def vals(sign):
                v=np.array([1.])
                for s in u:v=np.kron(v,basis[:,int((sign*s+1)/2)])
                v=np.kron(v,[0.,1.])
                T=np.kron(np.outer(v,zend),np.eye(D//l))
                z=(T@root).ravel()
                w=[(j-m)*comm(B[j,b],T)@root for j in range(m+1,n) for b in range(3)]
                read=np.linalg.norm(w)
                output=np.sqrt(sum((j-m)**2*np.linalg.norm(levels[j]@gen@z)**2 for j in range(m+1,n)))
                ratios.append(output/read)
                return np.array([np.vdot(z,term.ravel())/np.vdot(z,z) for term in w])
            recovered=(vals(1)-vals(-1))/2
            target=np.array([(j-m)*sum(c[i,j,a,b]*u[i] for i in range(m)) for j in range(m+1,n) for b in range(3)])
            errors.append(np.linalg.norm(recovered-target))
    assert max(errors)<1e-10 and .4<min(ratios)<=max(ratios)<1.6
    if beta==0:assert max(abs(np.array(ratios)-1))<1e-10
    print(f'alpha={alpha:g} beta={beta:g} coefficient_error={max(errors):.3g} readout=[{min(ratios):.5f},{max(ratios):.5f}] D={best:.4f} speed_norm={vmax:.4f}')

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    for i,a in enumerate([2.05,2.5,2.87]):
        for b in [0.,.04,.3]:check(3141+i,a,b)
    print('PASS 81 signed coefficient tests and 162 readout comparisons')
