"""Finite diagnostics for thermal path currents. No long-time inference from small sizes."""
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
import numpy as np
from math import sqrt,cos,sin,tanh,pi
from fractions import Fraction as Q
from functools import reduce
from scipy.integrate import solve_ivp
from scipy.linalg import expm
rng=np.random.default_rng(271419)
I=np.eye(2,dtype=complex)
X=np.array([[0.,1.],[1.,0.]],complex)
Y=np.array([[0.,-1j],[1j,0.]])
Z=np.diag([1.,-1.]).astype(complex)
tensor=lambda *v:reduce(np.kron,v)
norm=np.linalg.norm
dag=lambda a:a.conj().T
def spectral(H,f):
    w,U=np.linalg.eigh(H)
    return (U*f(w))@dag(U)
def power(G,a):
    return spectral(G,lambda w:np.maximum(0,w)**a)
def density(H,beta):
    e=spectral(H,lambda x:np.exp(-beta*x))
    return e/e.trace()
def unitary(H,t):
    return spectral(H,lambda x:np.exp(1j*x*t))
def action(H,t,M):
    U=unitary(H,t)
    return U@M@dag(U)
def turn(U,M):
    return U@M@dag(U)
def omega(H,beta):
    return power(density(H,beta),.5)
def lifted(n):
    return [tuple(tensor(*[P if i==j else I for i in range(n)]) for P in [X,Y,Z]) for j in range(n)]
def chain(n, h=.63, cut=None, u=1.):
    ops=lifted(n)
    H=sum(h*v[0] for v in ops)
    for i in range(n):
        for k in range(i+1,n):
            c=u if cut is not None and i<cut<=k else 1.
            H+=c*(k-i)**(-2.5)*(ops[i][2]@ops[k][2])
    return H
def trR(S,L):
    R=len(S)//L
    return np.einsum('abcb->ac',S.reshape(L,R,L,R))
def trL(S,L):
    R=len(S)//L
    return np.einsum('abad->bd',S.reshape(L,R,L,R))
def pull(E,r):
    L=len(E)//len(r)
    return trR(tensor(np.eye(L),r)@E,L)
def top(S):
    return np.linalg.eigvalsh(S)[-1]
def main():
    beta=.71
    a=3
    N=6
    rho=lambda j:density(chain(j),beta)
    F=chain(N)
    B=chain(N,cut=4,u=.34)
    op=lifted(N)
    r= rho(3)
    s= rho(2)
    kick=op[0][2]@op[5][2]
    M=sum(v[2] for v in op[4:])
    E=(M@M)/4
    errs=[]
    scores=[]
    # A is the first qubit, B the next two. The reference on B is isolated.
    ent=tensor(np.array([1.,0.]),np.array([1.,0.,0.,0.]))+tensor(np.array([0.,1.]),np.array([0.,1.,0.,0.]))
    vec=tensor(I,power(s,.5))@ent
    sig=np.outer(vec,vec.conj())
    assert top(trL(sig,2)-s)<2e-11
    effects=[]
    witnesses=[]
    for t in (.12,.51,1.1,1.6):
        U=unitary(F,t)
        V=unitary(B,-t*.53)@kick
        inp=tensor(sig,r)
        mid=turn(U,inp)
        fin=turn(V,tensor(trR(mid,16),s))
        G=pull(turn(dag(U),tensor(pull(turn(dag(V),E),s),np.eye(4))),r)
        assert top(-G)<1e-11 and top(G)<1+1e-11
        errs.append(abs(np.trace(G@sig)-np.trace(E@fin)))
        errs.append(abs(np.trace(M@M@fin)/4-np.trace(G@sig)))
        # A simple feasible witness, not the optimum.
        H=2*trL(G,2)
        assert top(G-tensor(I,H))<1e-10
        assert np.trace(sig@G).real<=np.trace(s@H).real+1.e-10
        effects.append(G)
        witnesses.append(H)
        scores.append([np.trace(r@G).real,top(G)])
    w,U=np.linalg.eigh(sum(witnesses))
    b=(w[1]+w[2])*.5
    Q0=U[:,2:]@dag(U[:,2:])
    Q=tensor(I,Q0)
    D=np.eye(8)-Q
    assert b*np.trace(s@Q0).real<=np.trace(s@sum(witnesses)).real+1e-10
    assert all(top(D@g@D)<=b+1.e-10 for g in effects)
    assert max(errs)<1.e-10
    print("Forward, dual and pair checks passed on six sites (tolerance 1e-10)")
    print("Gibbs mean and top eigenvalue, four schedules")
    for x,y in scores: print("%.7f %.7f"%(x,y))
    print("Feasible witness and joint compression inequalities passed")
    # Product Y vector. Its diagonal in the Z basis is uniform.
    v=np.array([1.,1j])/sqrt(2)
    for l in range(1,8):
        w0=tensor(*([v]*l))
        assert np.allclose(abs(w0)**2,2.**(-l),atol=1.e-14,rtol=0)
        R=np.outer(w0,w0.conj())
        assert abs(top(R)-1)<1.e-10
    print("Rare projection diagnostic passed, ranks one on 1 through 7 sites")
    # Direct positive expansion check on a near cut. Reset copies are handled above.
    # A single long bond is removed from a three-spin propagator.
    A=chain(3)
    Zpair=tensor(Z,I,Z)
    strength=2**(-2.5)
    tilted=A-strength*Zpair
    M0=tensor(I,I,(I+Z)/2)
    id8=np.eye(8)
    L=1j*(tensor(tilted,id8)-tensor(id8,tilted.T))
    K=tensor(Zpair,Zpair.conj())
    for t in (.25,.6,1.4,-.9):
        g=strength*abs(t)
        # Unnormalised positive map on row-major flattened densities.
        U=expm(t*L+g*K)
        major=np.exp(g)*(dag(U)@M0.ravel()).reshape(8,8)
        exact=action(A,-t,M0)
        assert top(exact-major)<2.e-10
        for _ in range(3):
            q=rng.normal(size=8)+1j*rng.normal(size=8)
            R0=np.outer(q,q.conj())/np.vdot(q,q)
            assert abs(np.trace((U@R0.ravel()).reshape(8,8))-np.exp(g))<1.e-10
        # Restoring the deleted pair after taking absolute values makes
        # the second colour an additional copy of the same insertion.
        Lfull=1j*(tensor(A,id8)-tensor(id8,A.T))
        twice=expm(t*Lfull+2*g*K)
        two_major=np.exp(2*g)*(dag(twice)@M0.ravel()).reshape(8,8)
        assert top(major-two_major)<2.e-10
        assert top(exact-two_major)<2.e-10
    print("Positive single and double Dyson comparisons checked for four signed times")
    # Arbitrary site deletions, including a disconnected set.
    target=rho(4)
    import itertools
    ncase=0
    for m0 in (1,2):
        for subset in itertools.combinations(range(4),m0):
            perm=list(subset)+[i for i in range(4) if i not in subset]
            perm+= [i+4 for i in perm]
            thermal=target.reshape((2,)*8).transpose(perm).reshape(16,16)
            d0=2**m0
            w0=trL(thermal,d0)
            g0=power(thermal,.12)
            gi=power(thermal,-.12)
            for _ in range(4):
                W0=rng.normal(size=(16,2))+1j*rng.normal(size=(16,2))
                W1=np.linalg.qr(W0)[0]
                Q1=W1@dag(W1)
                S=trL(Q1,d0)/d0
                assert top(Q1-d0**2*tensor(np.eye(d0),S))<1.e-10
                xi=.09
                Q2=spectral(S,lambda t:(t>xi).astype(float))
                Q3=tensor(np.eye(d0),np.eye(len(Q2))-Q2)
                assert top(Q3@Q1@Q3)<=d0**2*xi+1.e-10
                twirl=np.zeros_like(thermal)
                for word in itertools.product([I,X,Y,Z],repeat=m0):
                    P=tensor(*word,np.eye(len(w0)))
                    twirl+=turn(P,thermal)/(d0*d0)
                    cost=norm(gi@P@g0,2)
                    assert np.trace(Q1@turn(P,thermal)).real <= cost**2*np.trace(Q1@thermal).real**.24+1.e-10
                assert norm(twirl-tensor(np.eye(d0)/d0,w0))<1.e-10
                assert xi*np.trace(Q2@w0).real<=np.trace(Q1@twirl).real+1.e-10
                ncase+=1
    print("Erasure, twirling and compressed spectral tests passed:",ncase)
    # Isolated boundaries cancel at all times when the buffer splits.
    n=6
    ops=lifted(n)
    H=sum(.41*x[0] for x in ops)
    C=[ops[i][2]@ops[i+1][2] for i in (0,1,3,4)]
    E=ops[-1][0]
    for t in (.2,1.6,-.72):
        A1=action(H+sum(C),t,E)
        A2=action(H+sum(C[1:]),t,E)
        assert norm(A1-A2)<1e-10
    print("Disjoint boundary cancellation checked by exact diagonalization")
    for j in (80,150,205,230):
        T=2**j
        n=j+1
        g=n*(1+np.log(n))**2
        m=T/g**3
        assert abs((T**2/m)/(T*g**3)-1)<1e-12
        assert m>T/n**12
        for k in (n,m):
            ell=float(T)**2
            R0=k*ell
            assert abs(T*(R0*ell**(-1.5) + 1/np.sqrt(ell))/(k+1)-1)<1e-12
    print("Window and buffer identities passed")
if __name__=="__main__":
    main()
