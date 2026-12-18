"""Finite checks of Note 15. The analytical operator estimates are not assumed proved."""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
from scipy.integrate import solve_ivp
from fractions import Fraction as Q
from math import sqrt, pi, log, sin
from functools import reduce
import numpy as np
rng=np.random.default_rng(271415)
dag=lambda v:v.conj().T
kron=np.kron
tensor=lambda *v:reduce(kron,v)
I=np.eye(2,dtype=complex)
Z=np.diag([1.,-1.]).astype(complex)
X=I[::-1]
Y=np.array([[0,-1j],[1j,0]])
norm=np.linalg.norm
def spectral(A,f):
    w,U=np.linalg.eigh(A)
    return (U*f(w))@dag(U)
def pos(A,k):
    return spectral(A,lambda w:np.maximum(w,0)**k)
def uni(H,t):
    return spectral(H,lambda w:np.exp(1j*t*w))
def d(A,rho,q):
    G=pos(rho,q)
    return norm(np.linalg.svd(G@A@G,compute_uv=False),ord=1/(2*q))
def logmoment(M,left,q):
    n=len(M)//left
    def plus(A):
        R=A.reshape(left,n,left,n).transpose(1,0,2,3).reshape(n,-1)
        return log(norm(np.linalg.svd(R,compute_uv=False),ord=1/(.5-q)))+q*log(n)
    return max(plus(M),plus(dag(M)))
def density(H,beta):
    e=spectral(H,lambda w:np.exp(-beta*w))
    return e/np.trace(e)
def order():
    # Test a signed Hermitian observable on spin 3. The suffix at the old cut is spins 2,3.
    H23=kron(X,I)+0.4*kron(I,X)+kron(Z,Z)
    F=kron(I,H23)+0.6*tensor(Y,I,I)
    H=F+tensor(Z,Z,I)+2**(-2.25)*tensor(X,I,Y)
    q=.125
    smallest=1e10
    ratios=[]
    for beta in [.1,.8,2.]:
        rho=density(H,beta)
        R=density(H23,beta)
        b=density(.4*X,beta)
        for t in [.015,-.05,.12]:
            W=uni(H,t)@uni(F,-t)
            W0=uni(H-tensor(I,I,.4*X)-tensor(I,Z,Z)-2**(-2.25)*tensor(X,I,Y),t)
            W0=W0@uni(F-tensor(I,I,.4*X)-tensor(I,Z,Z),-t)
            E=(W-W0).reshape(2,4,2,4)
            pieces=[E[i,:,j,:] for i in range(2) for j in range(2)]
            coeff=[norm(pos(R,-q)@D@pos(R,q),ord=2) for D in pieces]
            e=sum(coeff)
            for _ in range(7):
                a=rng.normal(size=(2,2))+1j*rng.normal(size=(2,2))
                a=(a+dag(a))/2
                a-=I*np.trace(a)/2
                g=pos(b,-q)@spectral(pos(b,q)@a@pos(b,q),np.abs)@pos(b,-q)
                G=kron(I,g)
                A=tensor(I,I,a)
                assert abs(d(a,b,q)-d(g,b,q))<1e-10
                B1=e*sum(dag(D)@G@D/c for D,c in zip(pieces,coeff))
                assert d(B1,R,q)<=e*e*d(G,R,q)+1e-11
                B=kron(I,e*G+(1+1/e)*B1)
                Ef=dag(W)@A@W-A
                assert d(Ef,rho,q)<=d(B,rho,q)+1e-11
                for sign in (1,-1):
                    smallest=min(smallest,np.linalg.eigvalsh(B+sign*Ef).min())
                ratios.append(d(Ef,rho,q)/d(B,rho,q))
    assert smallest>=-1e-11
    print("signed order tests",len(ratios),"min eigenvalue %.3e, max norm ratio %.6f"%(smallest,max(ratios)))

def groups(L,N,mixed,q=.11,u=.25):
    # Full spin space for the two outer regions. Independent middle identity cancels.
    r=L*N
    dim=2**L
    states=[1-2*((np.arange(dim)[:,None]>>np.arange(L))&1)]
    mags=states[0].sum(axis=1)
    ds=dim**N
    labels=np.array(np.unravel_index(np.arange(ds),(dim,)*N)).T
    rates=mags[labels]@mags[labels].T/(3*r)**(2+u)
    T=(3*r)**(2+u)/(4*L**1.5) if mixed else pi*(3*r)**(2+u)/(4*L**2)
    M=np.zeros((ds*ds,ds*ds),complex)
    unit=np.eye(dim)
    for i,codes in enumerate(labels):
        if any(z not in (0,dim-1) for z in codes):
            continue
        factors=[]
        for code in codes:
            sg=1 if code==0 else -1
            row=np.zeros((dim,dim),complex)
            for z in range(dim//2 if mixed else 1):
                a,b=z,dim-1-z
                if mags[a]<0:
                    a,b=b,a
                psi=(unit[a]+(1j*sg if mixed else np.exp(1j*sg*pi/2))*unit[b])/sqrt(2)
                row+=np.outer(psi,psi.conj())/sqrt(dim if mixed else 2)
            factors.append(row)
        M[i*ds:(i+1)*ds,i*ds:(i+1)*ds]=tensor(*factors)
    assert abs(norm(M)-1)<1e-11
    w=np.exp(1j*T*rates.ravel())
    V=(w[:,None]*M)*w.conj()[None,:]
    x=logmoment(M,ds,q)
    y=logmoment(V,ds,q)
    if mixed:
        h=1/(1-2*q)
        a=np.sin(abs(mags)/(2*sqrt(L)))
        target=N/(2*h)*log(np.mean(((1+a)**h+(1-a)**h)/2))
        assert abs(x)<1e-11 and target>0
    else:
        target=q*N*log(2)
    assert abs(y-x-target)<1e-10
    print("L=%d N=%d mixed=%d log growth %.9f error %.2e"%(L,N,mixed,y-x,abs(y-x-target)))

def scales():
    for u in [Q(1,16),Q(1,8),Q(1,4),Q(1,3),Q(49,100),Q(1,2)]:
        p=1+u
        k=u/(1-u)
        b=(Q(1,2)-u)*(1-u)
        assert (p+u*k)*b==Q(1,2)-u and k==(1+k)*u
        assert (1-2*u)/3-2*u==(1-8*u)/3
        values=[]
        for n in (8,32,128,256):
            cap=2.**n
            v=cap**float(b) if b else (1+log(cap))**.75
            total=0.
            for j in range(1,1400):
                log_m=min(n,np.logaddexp2(np.log2(1+j),j-float(k)*np.log2(v)))
                total+=2**((.5*log_m-j*float(u))/float(p))
            values.append(total/v)
        print("u=%s dimensionless radius sums (unit constants)"%u,*(round(w,4) for w in values))
    for i in range(14,100):
        t=Q(1,2**i)
        assert (1+4*t)*(1+256*Q(94,100)*t)<=1+246*t
        assert 2*t**4*(1+68*t)+4*(2*t**3)*(t**4*(1+68*t))+(2*t**3)**2<=2*t**4*(1+70*t)
    print("exact rational balances and 86 dyadic slack tests passed")
def sqrt_gibbs(H,beta):
    vals,U = np.linalg.eigh(H)
    ex = np.exp(-beta*(vals-min(vals))*.5)
    return (U*ex).dot(dag(U))/norm(ex)
def unitary(H,t):
    vals,U = np.linalg.eigh(H)
    return (U*np.exp(1j*t*vals)).dot(dag(U))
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

def chain(n,alpha,h):
    ops=[[tensor(*[P if i==j else I for j in range(n)]) for P in (X,Y,Z)] for i in range(n)]
    bonds={(i,j):(ops[i][2]@ops[j][2])/(j-i)**alpha for i in range(n) for j in range(i+1,n)}
    return ops,bonds,[h*a for a,_,_ in ops]
def cut_basis(bonds,fields,beta,k):
    n=len(fields)
    da,dr=2**k,2**(n-k)
    F=sum(fields)+sum(g for (i,j),g in bonds.items() if not i<k<=j)
    V=sum(g for (i,j),g in bonds.items() if i<k<=j)
    S=transport(F,V,beta)
    right=sum(fields[k:])+sum(g for (i,j),g in bonds.items() if i>=k)
    R=sqrt_gibbs(right[:dr,:dr],beta)
    q=np.column_stack([(S@np.kron(a,R)@dag(S)).ravel() for a in np.eye(da**2).reshape(-1,da,da)])
    return np.linalg.qr(q)[0]



def row(z,left):
    n=len(z)//left
    return z.reshape(left,n,left,n).transpose(1,0,2,3).reshape(n,-1)
def weight(h,beta,a):
    d,V=np.linalg.eigh(h)
    r=np.exp(-beta*(d-d.min()))
    return (V*((r/r.sum())**a))@dag(V)
def snorm(v,p):
    return norm(np.linalg.svd(v,compute_uv=False),ord=p)
def mixnorm(Z,L,H,beta,q):
    return max(snorm(weight(H,beta,-q)@row(M,L),1/(.5-q)) for M in [Z,dag(Z)])

def paths(h,beta=.83,alpha=2.25):
    # A finite experiment with the actual dressed P and Q, separate from the two lower bounds.
    n=5
    q=.083
    ops,bonds,fields=chain(n,alpha,h)
    H=sum(fields)+sum(bonds.values())
    bases=[None]+[cut_basis(bonds,fields,beta,k) for k in (1,2,3)]
    def proj(M,k):
        b=bases[k]
        return (b@(dag(b)@M.ravel())).reshape(M.shape)
    R=(sum(fields[1:])+sum(g for (i,j),g in bonds.items() if i>=1))[:16,:16]
    A=ops[0][0]@sqrt_gibbs(H,beta)
    M=proj(A,1)
    worst=0.
    unit=unitary(H,.375)
    Q=proj(M,1)
    assert norm(Q-M)<1e-10
    trials=[M]
    for step in range(3):
        pool=[]
        for F in trials:
            G=unit@F@dag(unit)
            err=abs(mixnorm(G,2,R,beta,q)-mixnorm(F,2,R,beta,q))
            worst=max(worst,err)
            P=proj(G,2 if step==0 else 3)
            assert abs(norm(P)**2+norm(G-P)**2-norm(F)**2)<1e-10
            pool.extend([P,G-P,G])
        trials=pool
    if h==0:
        assert worst<1e-10
    else:
        assert worst>1e-11
    print("dressed paths field %.2f, branches %d, largest stationary-moment change in a rotation %.3e"%
          (h,len(trials),worst))

if __name__=="__main__":
    order()
    for m in (False,True):
        for L,N in [(1,1),(1,3),(2,1),(2,2),(3,1),(4,1)]:
            groups(L,N,m)
    scales()
    paths(0.)
    paths(.65)
