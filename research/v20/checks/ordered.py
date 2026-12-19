"""Finite checks of the ordered first-appearance expansion and pinching."""
from pathlib import Path
import importlib.util,itertools
spec=importlib.util.spec_from_file_location("spectrum",Path(__file__).with_name("spectrum.py"))
sp=importlib.util.module_from_spec(spec)
spec.loader.exec_module(sp)
import numpy as np
from scipy.sparse import csr_matrix, bmat, eye, kron
from scipy.sparse.linalg import expm_multiply
from scipy.linalg import expm
def groups(blocks,k):
    L=[]
    for i,b in enumerate(blocks):
        for m in range(k):
            L.extend((i,frozenset(d)) for d in itertools.combinations(b,m))
    return L+[(len(blocks),frozenset())]
def classical(blocks,k,w):
    j=0
    F=set()
    for i in w:
        if j<len(blocks) and i in blocks[j]:
            F.add(i)
            if len(F)==k:
                j+=1
                F.clear()
    return j,F
def masked(blocks,k,w):
    i,S=0,frozenset()
    for x in w:
        if i==len(blocks) or x not in blocks[i] or x in S:continue
        S=S|{x}
        if len(S)==k:i,S=i+1,frozenset()
    return i,S
def check_words():
    blocks=[(0,1,2),(3,4)]
    m=0
    for k in (1,2):
        for s in range(7):
            for w in itertools.product(range(6),repeat=s):
                assert classical(blocks,k,w)==masked(blocks,k,w)
                m+=1
    print("Ordered word tests",m)
def op(n,i):
    return np.eye(1<<n)[np.arange(1<<n)^(1<<(n-i-1))]
def build(H,blocks,k,h):
    d=len(H)
    n=int(np.log2(d))
    L=lambda A:1j*(kron(csr_matrix(A),eye(d),format="csr")-kron(eye(d),csr_matrix(A.T),format="csr"))
    full=L(H)
    gen={i:L(h*op(n,i)) for i in sum(blocks,())}
    masks=groups(blocks,k)
    s=len(masks)
    A=[[None for _ in masks] for _ in masks]
    for p,(m,S) in enumerate(masks):
        A[p][p]=full.copy()
        if p==s-1:continue
        for i in set(blocks[m])-S:
            T=S|{i}
            q=masks.index((m,T) if len(T)<k else (m+1,frozenset()))
            A[p][p]=A[p][p]-gen[i]
            A[q][p]=gen[i] if A[q][p] is None else A[q][p]+gen[i]
    G=bmat(A,format="csr")
    # Sum over the automaton labels intertwines the full generator.
    S=kron(csr_matrix(np.ones((1,s))),eye(d*d),format='csr')
    diff=S@G-full@S
    assert np.max(np.abs(diff.data),initial=0)<1.e-13
    return G,s
def adj_reset(A,r):
    m=len(r)
    d=len(A)//m
    return np.kron(np.einsum("ixjy,yx->ij",A.reshape(d,m,d,m),r),np.eye(m))
def pull(A,r):
    m=len(r)
    d=len(A)//m
    return np.einsum("ixjy,yx->ij",A.reshape(d,m,d,m),r)
def density(n,h,beta):
    W=sp.parts(n,h,beta)[0]
    return W@W.T
def ordered_case(k):
    n,h,beta=7,.63,.71
    d=1<<n
    H=sp.ising(n,h)
    B=[(1,2),(3,4)]
    A,s=build(H,B,k,h)
    E=np.diag(np.isin(np.arange(d)%4,[0,3]).astype(complex))
    thermal=density(n-1,h,beta)
    fresh=density(3,h,beta)
    Z=1.-2.*((np.arange(d)>>3)%2)
    goal=np.zeros((2,s,d,d),complex)
    goal[0,-1]=E
    goal[1,:-1]=E
    F=E.copy()
    for j,t in enumerate([-.45,.86]):
        goal=expm_multiply(A.getH()*t,goal.reshape(2,-1).T,traceA=0.).T.reshape(goal.shape)
        U=expm(1j*t*H)
        F=U.conj().T@F@U
        if j==0:
            allops=list(goal.reshape(-1,d,d))+[F]
            allops=[adj_reset(Z[:,None]*X*Z[None,:],fresh) for X in allops]
            goal=np.stack(allops[:-1]).reshape(goal.shape)
            F=allops[-1]
    complete,failed=[pull(X,thermal) for X in goal[:,0]]
    G=pull(F,thermal)
    assert np.linalg.norm(complete+failed-G)<1.e-10
    for T in (G,complete,failed):assert np.max(abs(T-T.conj().T))<1.e-10
    print("k=%d full_max %.10f complete_norm %.4e failed_norm %.10f"%
          (k,np.linalg.eigvalsh(G)[-1],np.linalg.norm(complete,2),np.linalg.norm(failed,2)))
def barrier():
    import math
    rng=np.random.default_rng(271420)
    worst=0.
    # Finite sample of the sparse-cut comparison. The proof uses a covering argument.
    for N in [60,120,240,480,960]:
        for k in [3,7,14,27]:
            for _ in range(5):
                active=np.sort(rng.choice(N,k,replace=False))
                best=1.e40
                for c in range(N//3,2*N//3):
                    v=active[active<=c]
                    w=active[active>c]
                    g=np.sum((w[:,None]-v[None,:]).astype(float)**-2.5)
                    best=min(g,best)
                worst=max(worst,best/(k/N)**2.5)
    assert worst<1.e3
    print("100 sparse finite cuts, largest normalized inner strength %.7f"%worst)
if __name__=="__main__":
    check_words()
    ordered_case(1)
    ordered_case(2)
    barrier()
