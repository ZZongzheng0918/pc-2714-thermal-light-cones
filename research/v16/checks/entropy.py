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
rng=np.random.default_rng(271416)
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
    def formula(M,q,K):
        k=1/(.5-q)
        A=power(R,-q)@row(M,2**c)
        V=A@dag(A)
        T=power(V,k/2)
        r=np.trace(T).real
        sig=T/r
        ev=np.maximum(0,np.linalg.eigvalsh(sig))
        ent=ev@np.log(np.maximum(ev,1e-250))-np.trace(sig@spectral(R,np.log)).real
        dM=1j*(K@M-M@K)
        deriv=np.trace(power(V,k/2-1)@power(R,-q)@row(dM,2**c)@dag(A)).real/r
        return np.log(r)/k,ent,deriv
    near=J[c-1,c]
    far=cutoff(c)-near
    eps=2.e-6
    errors=[]
    maxfar=0
    for i in range(10):
        M=rng.normal(size=H.shape)+1j*rng.normal(size=H.shape)
        M=project(P0,M)
        M=action(H,(-1)**i*(.35+.18*i),M)
        if i%3==1:
            M=project(P,M)
        if i%3==2:
            M=M-project(P,M)
        M=action(H,-.57,M/norm(M))
        for V in [M,dag(M)]:
            f,d,r=formula(V,q,H)
            near_r=formula(V,q,near)[2]
            far_r=formula(V,q,far)[2]
            maxfar=max(maxfar,abs(far_r))
            qdiff=(formula(V,q+eps,H)[0]-formula(V,q-eps,H)[0])/(2*eps)
            curve=lambda t:formula(action(H,t,V),q-.01*t,H)[0]
            cdiff=(curve(eps)-curve(-eps))/(2*eps)
            assert d>=-1e-10
            errors.append([abs(d-qdiff),abs(r-near_r-far_r),abs(cdiff-r+.01*d)])
    out=np.max(errors,axis=0)
    print("uniform transverse field, 20 row tests, entropy %.3e split %.3e tilted slope %.3e"%tuple(out))
    print("largest absolute far current %.6g"%maxfar)
    assert max(out)<1.e-7 and maxfar>1.e-6

    # Same full Hamiltonian on both arcs. Use physical site labels starting at 1.
    radius=2**.85
    sq=sum(W for (i,j),W in J.items() if c-radius<i+1<=c<j+1<=c+radius)
    fo=cutoff(c)-sq
    U0=transport(H-cutoff(a),cutoff(a),beta)
    HR=(sum(h*o[0] for o in ops[a:])+sum(B for (i,j),B in J.items() if i>=a))[:16,:16]
    initial=U0@np.kron(np.diag([1.,0.]),omega(HR,beta))@dag(U0)
    initial/=norm(initial)
    assert norm(initial-project(P0,initial))<1e-9
    a1=.84
    qclock=lambda s:.10-.012*s
    knots,wts=np.polynomial.legendre.leggauss(48)
    for branch in ("P","Q"):
        total=np.zeros(4)
        jump=0.
        now=initial
        start=formula(now,qclock(0),H)[0]
        for t0,t1,sg in ((0.,a1,1),(a1,2.,-1)):
            for n0,w in zip(knots,wts):
                t=(t0+t1)/2+n0*(t1-t0)/2
                M=action(H,sg*(t-t0),now)
                _,D,local=formula(M,qclock(t),sq)
                tail=formula(M,qclock(t),fo)[2]
                total+=(t1-t0)/2*w*np.array([sg*local,sg*tail,-.012*D,abs(local)])
            now=action(H,sg*(t1-t0),now)
            if t1==a1:
                nxt=project(P,now) if branch=="P" else now-project(P,now)
                jump=formula(nxt,qclock(t1),H)[0]-formula(now,qclock(t1),H)[0]
                now=nxt
        diff=formula(now,qclock(2),H)[0]-start
        res=abs(diff-jump-sum(total[:3]))
        print("branch %s signed square %.7f  far %.7f  entropy %.7f  absolute square %.7f  jump %.7f  balance error %.3e"%
              (branch,*total,jump,res))
        assert res<2e-7

def exact(m):
    # Suppress the decoupled middle tensor in the first construction of Section 6.
    h=.71
    alpha=2.2
    beta=.9
    n=2*m
    ops=lifted(n)
    F=sum(h*o[0] for o in ops)
    g=np.array([[(2*m+j-i)**(-alpha) for j in range(m)] for i in range(m)])
    K=sum(g[i,j]*ops[i][2]@ops[j+m][2] for i in range(m) for j in range(m))
    S=transport(F,K,beta)
    left=tensor(*([np.diag([1.,0.])]*m))
    right=tensor(*([omega(h*X,beta)]*m))
    base=np.kron(left,right)
    actual=S@base@dag(S)
    actual/=norm(actual)
    cols=np.column_stack([(S@np.kron(z,right)@dag(S)).ravel()
                for z in np.eye(4**m).reshape(-1,2**m,2**m)])
    P=np.linalg.qr(cols)[0]
    defect=norm(P@(dag(P)@actual.ravel())-actual.ravel())
    assert defect<2e-10
    T=m/2
    state=np.stack([np.diag([1,0])]*m+[omega(h*X,beta)]*m).astype(complex)
    def ode(t,W):
        U=W.reshape(n,2,2)
        z=np.trace(U@U@Z,axis1=1,axis2=2).real
        f=np.r_[g@z[m:],g.T@z[:m]]
        A=h*X+f[:,None,None]*Z
        return (1j*(A@U-U@A)).ravel()
    sol=solve_ivp(ode,(0,T),state.ravel(),rtol=1e-11,atol=1e-13)
    assert sol.success
    B=sol.y[:,-1].reshape(n,2,2)
    mf=tensor(*B)
    err=norm(action(F+K,T,base)-mf)
    bound=2*T*norm(g)
    assert err<=bound+1e-9
    U=action(F+K,T,actual)
    out=action(h*X,T,Y)
    z=np.trace(U@U@sum(tensor(*[out if i==j else I for i in range(n)])
                       for j in range(m,n))).real/m
    print("dressed m=%d projection %.2e  MF error %.4g <= %.4g  exact rotated Y %.7f"%
          (m,defect,err,bound,z))
def secular():
    # Constant rectangular couplings (3n)^(-alpha) give two mean-field spins.
    # Work entirely in the rotating frame.
    u=.2
    h=pi/4
    beta=.9
    for n in (16,64,256,1024):
        T=n/2
        a=n/(3*n)**(2+u)
        rho0=np.array([np.diag([1.,0.]),density(h*X,beta)],complex)
        def rhs(t,M):
            G=Z*cos(2*h*t)-Y*sin(2*h*t)
            W=M.reshape(2,2,2)
            z=np.trace(W@G,axis1=1,axis2=2).real
            H=a*z[::-1,None,None]*G
            return (1j*(H@W-W@H)).ravel()
        sol=solve_ivp(rhs,(0,T),rho0.ravel(),method="DOP853",rtol=5.e-10,atol=1.e-12)
        assert sol.success
        y=np.trace(sol.y[:,-1].reshape(2,2,2)[1]@Y).real
        target=2*tanh(beta*h)*a*(T/2+sin(4*h*T)/(8*h))
        print("product dynamics only n=%4d response / linear term %.8f"%(n,y/target))
        assert .98<y/target<1.02

def sparse():
    u=Q(2,5)
    g=Q(7,10)
    s=Q(1,2)+u
    assert 2-2*g*s==Q(37,50)<2*u and g*(1+u)<1
    for k in (8,12,16,20):
        # An upper envelope at a cut divisible by 2**k, summing infinite right depths.
        # For each row, sum_{d>=m} d^{-2 alpha} <= m^{-2 alpha}+m^{1-2 alpha}/(2 alpha-1).
        a=2+float(u)
        R=2**k
        L=int(np.ceil(R**float(g)))
        d=np.arange(1,32*L+1,dtype=float)
        m=np.maximum(d,L)
        row=np.sqrt(m**(-2*a)+m**(1-2*a)/(2*a-1))
        sup=row.sum()+sqrt(1+1/(2*a-1))*(32*L)**(1.5-a)/(a-1.5)
        sup+=R**(-2)*sqrt(1+1/(2*a-1))*(1+1/(a-1.5))
        print("cut scale %7d scaled row envelope %.6f"%(R,sup*R**float(g*s)))
        assert sup*R**float(g*s)<6
if __name__=="__main__":
    tests()
    for m in (1,2,3):
        exact(m)
    secular()
    sparse()
