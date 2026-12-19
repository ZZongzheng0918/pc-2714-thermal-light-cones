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
rng=np.random.default_rng(271418)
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
def row(M,L):
    R=len(M)//L
    return M.reshape(L,R,L,R).transpose(1,0,2,3).reshape(R,-1)
def transport(F,K,beta):
    n = F.shape[0]
    def rhs(u,mat):
        vals,U = np.linalg.eigh(F+u*K)
        x = (beta/4.)*(vals[:,None]-vals[None,:])
        kernel = np.ones_like(x)
        np.divide(np.tanh(x),x,out=kernel,where=(x!=0))
        G = U.dot(kernel*dag(U).dot(K).dot(U)).dot(dag(U))
        return (-beta/4.*G.dot(mat.reshape(n,n))).ravel()
    sol = solve_ivp(rhs,(0.,1.),np.eye(n,dtype=complex).ravel(),
                    rtol=1e-11,atol=1e-13)
    assert sol.success
    return sol.y[:,-1].reshape(n,n)


def tests():
    n=5
    ops=lifted(n)
    q=.093
    beta=.77
    h=.65
    alpha=2.25
    F=sum(h*o[0] for o in ops)
    J={(i,j):ops[i][2]@ops[j][2]/(j-i)**alpha for i in range(n) for j in range(i+1,n)}
    H=F+sum(J.values())
    a,c=1,3
    cutoff=lambda m:sum(B for (i,j),B in J.items() if i<m<=j)
    def basis(m):
        l=2**m
        r=2**(n-m)
        G=(sum(h*o[0] for o in ops[m:])+sum(B for (i,j),B in J.items() if i>=m))[:r,:r]
        S=transport(H-cutoff(m),cutoff(m),beta)
        U=np.column_stack([(S@np.kron(A,omega(G,beta))@dag(S)).ravel()
                          for A in np.eye(l*l).reshape(-1,l,l)])
        return np.linalg.qr(U)[0],density(G,beta)
    P0,_=basis(a)
    P,R=basis(c)
    def project(B,M):
        return (B@(dag(B)@M.ravel())).reshape(M.shape)

    Y0=ops[0][1]@omega(H,beta)
    init=project(P0,Y0)
    init=init/norm(init)
    def p(V):
        return project(P,V)
    def r(V):
        return project(P0,V)
    # Two terminal projections at different positions and a reverse step.
    intervals=[(i,j) for i in range(n) for j in range(i+1,n+1)]
    mag={(i,j):sum(o[2] for o in ops[i:j]) for i,j in intervals}
    cell=mag[1,5]
    out=0
    max_ch=0
    pairs=0
    for trial in range(24):
        x,t1,t2=rng.uniform(-.7,.7,3)
        direct=action(H,t2,r(action(H,t1,p(action(H,x,init)))))
        def conjugated(Pf,t,V):
            return action(H,t,Pf(action(H,-t,V)))
        cond=conjugated(r,t2,conjugated(p,t1+t2,action(H,x+t1+t2,init)))
        out=max(out,norm(direct-cond))
        for W in (direct,dag(direct)):
            W=W/norm(W)
            v=norm(cell@W)**2
            v2=sum(np.vdot(o[2]@W,k[2]@W).real for o in ops[1:] for k in ops[1:])
            max_ch=max(max_ch,abs(v-v2))
            pairs+=1
    print("terminal product, 24 signed schedules, largest HS defect %.3e"%out)
    print("%d row and adjoint two-point identities, largest defect %.3e"%(pairs,max_ch))
    assert max_ch<2e-10 and out<1e-10
    # Projection transported to a later time versus its transported Gibbs range.
    G=H-cutoff(c)
    S=transport(G,cutoff(c),beta)
    t=.63
    U=unitary(H,t)
    V=unitary(G,t)
    E=U@S@dag(V)
    l=2**c
    B=np.column_stack([(E@np.kron(A,power(R,.5))@dag(E)).ravel()
                      for A in np.eye(l*l).reshape(-1,l,l)])
    Qr=np.linalg.qr(B)[0]
    w=conjugated(p,t,init)
    dif=norm(w-project(Qr,init))
    print("transported range projection defect %.3e"%dif)
    assert dif<2.e-10


    # Order after a bare reset, both row orientations.
    rdim=len(R)
    ldim=len(H)//rdim
    root=power(R,.5)
    def reset(A):
        return np.kron(np.einsum("abcb->ac",A.reshape(ldim,rdim,ldim,rdim)),R)
    def bare(A):
        W=np.einsum("abcd,bd->ac",A.reshape(ldim,rdim,ldim,rdim),root.conj())
        return np.kron(W,root)
    lo=1.
    for k in range(20):
        A=rng.normal(size=H.shape)+1j*rng.normal(size=H.shape)
        for B in (A/norm(A),dag(A)/norm(A)):
            C=bare(B)
            gap=reset(B@dag(B))-C@dag(C)
            lo=min(lo,np.linalg.eigvalsh(gap)[0])
    print("40 bare reset comparisons, smallest slack %.5g"%lo)
    assert lo>=-1e-11
    # Worst sender over the full left unit sphere by a channel adjoint.
    def adj_reset(A):
        W=np.einsum("abcd,db->ac",A.reshape(ldim,rdim,ldim,rdim),R)
        return np.kron(W,np.eye(rdim))
    F=np.diag((np.abs(np.diag(mag[3,5]))>1.5).astype(float))
    pulse=ops[0][2]@ops[4][2]
    w1=unitary(H,.68)
    w2=unitary(H,-.51)
    G=turn(dag(w1),adj_reset(turn(dag(pulse),turn(dag(w2),F))))
    effect=np.einsum("abcd,db->ac",G.reshape(ldim,rdim,ldim,rdim),R)
    vals,V=np.linalg.eigh(effect)
    pre=np.kron(np.outer(V[:,-1],V[:,-1].conj()),R)
    final=turn(w2,turn(pulse,reset(turn(w1,pre))))
    actual=np.trace(F@final).real
    print("controlled event, worst sender %.8g, attaining-state defect %.3e" %
          (vals[-1],abs(actual-vals[-1])))
    assert abs(actual-vals[-1])<1e-11 and -.00001<=vals[0]<=vals[-1]<=1.00001

def scaling():
    for j in (80,160,320,640):
        n=j+1
        T=2**j
        D=T/(n**4)
        h=D/(n**4)
        # Unrounded leading scale ratios.
        strip=sqrt(T)/(n**7)
        cost=strip**2*(n**5)
        print("height",j,"strip support / threshold %.6g"%(cost/h),
              "radius quotient %.6g"%(n**(-4/3)))
        assert abs(cost/h-1/n)<1.e-12
    peak=0.
    for r in [1,2,5,67,800,3100]:
        for length in (1,7,80,1201,6400):
            a=np.arange(length)+r
            b=a.astype(float)**(-2.5)
            ratio=((b-np.r_[b[1:],0])@np.sqrt(np.arange(1,length+1)))/norm(b)
            peak=max(peak,ratio)
            assert ratio<3.1
    print("30 inverse power columns, largest Abel ratio %.6g"%peak)
    # A late rotation can create high Z magnetization without any
    # incoming two-point excess. This is an arbitrary state, not a projected path.
    n=7
    ops=lifted(n)
    M=sum(o[2] for o in ops)
    y=np.array([1,1j])/np.sqrt(2)
    h=.65
    V=tensor(*([y]*n))
    H=h*sum(o[0] for o in ops)+sum(ops[i][2]@ops[j][2]/(j-i)**2.5
        for i in range(n) for j in range(i+1,n))
    f=lambda t:norm(M@unitary(H,t)@V)**2/n**2
    vals=[f(t) for t in np.linspace(0.,1.,21)]
    print("arbitrary product state, initial %.6g peak %.6g"%(vals[0],max(vals)))
    assert abs(vals[0]-1/n)<1e-8 and max(vals)>vals[0]+.01

if __name__=="__main__":
    tests()
    scaling()
