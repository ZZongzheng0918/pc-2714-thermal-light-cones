"""Small, independent checks of identities in research note 13. No asymptotic claims."""
from __future__ import print_function
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
from math import cos, cosh, sin, sqrt
from functools import reduce
from scipy.integrate import solve_ivp

norm = np.linalg.norm
dag = lambda a: a.conj().T
I = np.eye(2, dtype=complex)
X = np.array([[0.,1.],[1.,0.]], complex)
Y = np.array([[0.,-1j],[1j,0.]])
Z = np.diag([1.,-1.]).astype(complex)
def tensor(seq):
    return reduce(np.kron, seq)
def gibbs(H,beta):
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

def tangent(K,Xb,beta):
    vals,U=np.linalg.eigh(K)
    x=(beta/4)*(vals[:,None]-vals[None,:])
    kernel=np.ones_like(x)
    np.divide(np.tanh(x),x,out=kernel,where=(x!=0))
    return (-beta/4)*U@(kernel*(dag(U)@Xb@U))@dag(U)
def br(H,V):
    return H@V-V@H
def sym(H,V):
    return H@V+V@H
def action(H,t,V):
    U=unitary(H,t)
    return U@V@dag(U)
def chain(n,alpha,h):
    ops=[[tensor([P if i==j else I for j in range(n)]) for P in (X,Y,Z)] for i in range(n)]
    bonds={(i,j):(ops[i][2]@ops[j][2])/(j-i)**alpha for i in range(n) for j in range(i+1,n)}
    return ops,bonds,[h*a for a,_,_ in ops]
def cut_basis(bonds,fields,beta,k):
    n=len(fields)
    da,dr=2**k,2**(n-k)
    F=sum(fields)+sum(g for (i,j),g in bonds.items() if not i<k<=j)
    V=sum(g for (i,j),g in bonds.items() if i<k<=j)
    S=transport(F,V,beta)
    right=sum(fields[k:])+sum(g for (i,j),g in bonds.items() if i>=k)
    R=gibbs(right[:dr,:dr],beta)
    q=np.column_stack([(S@np.kron(a,R)@dag(S)).ravel() for a in np.eye(da**2).reshape(-1,da,da)])
    return np.linalg.qr(q)[0]


def check_fixed(beta,alpha,h,t):
    n=5
    k=3
    ops,bonds,unit=chain(n,alpha,1.)
    def H(u,v):
        return sum(bonds.values())+sum([h*unit[0],u*unit[1],v*unit[2],h*unit[3],h*unit[4]])
    T=H(h,h)
    om=gibbs(T,beta)
    P=cut_basis(bonds,[h*f for f in unit],beta,k)
    A=ops[0][0]
    def Q(a):
        v=(a@om).ravel()
        return v-P@(dag(P)@v)
    def F(u,v):
        return Q(action(H(u,v),t,A))
    mixed=F(h,h)-F(0.,h)-F(h,0.)+F(0.,0.)
    nodes,weights=np.polynomial.legendre.leggauss(13)
    total=np.zeros_like(mixed)
    # Both time orders on the unit triangle. No equilibrium derivatives.
    for u,wu in zip((nodes[:]+1)*h/2,weights*h/2):
        for v,wv in zip((nodes+1)*h/2,weights*h/2):
            D=H(u,v)
            vals,U=np.linalg.eigh(D)
            gap=vals[:,None]-vals[None,:]
            A0=dag(U)@A@U
            X1=dag(U)@unit[1]@U
            X2=dag(U)@unit[2]@U
            R=np.zeros_like(A0)
            for a,wa in zip((nodes+1)/2,weights/2):
                for b,wb in zip((nodes+1)*a/2,weights*a/2):
                    Y0=A0*np.exp(1j*t*b*gap)
                    lift=np.exp(1j*t*(a-b)*gap)
                    zz=br(X1,lift*br(X2,Y0))+br(X2,lift*br(X1,Y0))
                    R-=t*t*wa*wb*np.exp(1j*t*(1-a)*gap)*zz
            total+=wu*wv*Q(U@R@dag(U))
    err=norm(total-mixed)
    assert err<2.e-9,err
    print("fixed reference  beta %.2f  alpha %.2f  t %.2f  mixed_norm %.9g  double_Duhamel_error %.3g" %
         (beta,alpha,t,norm(mixed),err))
    vals,V=np.linalg.eigh(T)
    rho=om@om
    f=unit[1]-.4*unit[2]
    S=0*T
    for i,w in [(1,1.),(2,-.4)]:
        # |+x><-x| jump, filtered by a short real Gaussian.
        jump=tensor([np.array([[1.,-1.],[1.,-1.]])*.5 if j==i else I for j in range(n)])
        B=V@((dag(V)@jump@V)*np.exp(-.5*(.04*(vals[:,None]-vals[None,:]))**2))@dag(V)
        S+=w*(B@rho@dag(B)-sym(dag(B)@B,rho)/2)
    F0=f-np.trace(rho@f)*np.eye(2**n)
    R=S@np.linalg.inv(rho)
    err=abs(np.trace(S@f)-np.trace(rho@dag(R)@F0))
    lower=(abs(np.trace(S@f))**2/np.trace(rho@dag(R)@R).real)
    variance=np.trace(rho@F0@F0).real
    assert lower<=variance+1.e-8 and err<1.e-8
    print("filtered score  lower %.8g  variance %.8g  identity_error %.3g"%(lower,variance,err))

def schedules(beta,alpha,h,t):
    from itertools import product
    n=6
    ops,bonds,ws=chain(n,alpha,h)
    edges=[1,3,5]
    keep={k:v for k,v in bonds.items() if k[1]-k[0]<=2}
    groups=[sum(v for (a,b),v in keep.items() if a<i<=b) for i in edges]
    base=sum(ws)+sum(keep.values())-sum(groups)
    full=sum(ws)+sum(bonds.values())
    om=gibbs(full,beta)
    P=cut_basis(bonds,ws,beta,4)
    M=5
    dt=t/M
    def proj(X0):
        z=(X0@om).ravel()
        return z-P@(dag(P)@z)
    A=ops[0][0]
    Qs={m: unitary(base+sum(x for s,x in zip(m,groups) if s),dt)
         for m in product(range(2),repeat=3)}
    def step(y,mask):
        p=Qs[mask]
        return p@y@dag(p)
    D={}
    for r in product(range(M+1),repeat=3):
        x=A
        for a in range(M):
            x=step(x,tuple(int(b<=a) for b in r))
        D[r]=proj(x)
    def mask(l):
        return tuple(int(i<l) for i in range(3))
    err=[]
    total=0*D[0,0,0]
    for r in product(range(M),repeat=3):
        diff=sum((-1)**sum(b)*D[tuple(f+g for f,g in zip(r,b))]
                 for b in product(range(2),repeat=3))
        total+=diff
        if any(x>y for x,y in zip(r,r[1:])):
            err.append(norm(diff))
        if all(x<y for x,y in zip(r,r[1:])):
            x=A
            for a in range(M):
                k=sum(b<a for b in r)
                x=step(x,mask(k+1))-step(x,mask(k)) if a in r else step(x,mask(k))
            err.append(norm(diff-proj(x)))
    corners=sum((-1)**sum(b)*D[tuple(f*M for f in b)] for b in product(range(2),repeat=3))
    err.append(norm(total-corners))
    assert max(err)<2.e-9,max(err)
    print("3 cuts  216 schedules  125 cells  sum_norm %.8g  max_identity_error %.3g"%
          (norm(total),max(err)))

def masks():
    from itertools import product
    k=9
    a=.017
    x=np.random.RandomState(519).uniform(0,a,2**k)
    x[-1]=.49
    w=np.array([m.bit_count() for m in range(2**k)])
    worst=0.
    for q in np.linspace(.005,.995,151):
        mass=q**w*(1-q)**(k-w)
        P=mass@x
        D=(mass*x)@(w/q-(k-w)/(1-q))
        ratio=abs(D/k-q**(k-1)*x[-1])
        assert -1.e-12<=P-q**k*x[-1]<=a*(1-q**k)+1.e-12 and ratio<=a+1.e-12
        worst=max(worst,ratio)
    print("activation array  512 masks  normalized_error %.6f  cap %.6f"%(worst,a))

def relay(beta,alpha,h,t):
    # Staggered swaps on four live registers and an empty fifth output.
    n=5
    ops,bonds,ws=chain(n,alpha,h)
    H=sum(ws)+sum(bonds.values())
    zz=ops[0][0]@gibbs(H,beta)
    m=4
    s=2
    M=19
    u=unitary(H,t/M)
    bases=[cut_basis(bonds,ws,beta,k) for k in range(1,m+1)]
    def evolve(x):
        return u@x@dag(u)
    def step(xs,n,plain=False):
        zero=0*zz
        tmp=xs+[zero]
        new=tmp.copy()
        for l in range(1+(n-1)%2,m+1,2):
            if l==m and n<=M-2*m:
                continue
            u1,u2=tmp[l-1],tmp[l]
            if plain:
                dv=zero
            else:
                B=bases[l-1]
                dv=(B@(dag(B)@(u1-u2).ravel())).reshape(zz.shape)
            new[l-1],new[l]=u2+dv,u1-dv
        return new[:m],new[m]
    def run(start):
        ys=[a*zz for a in start]
        outs=[]
        p=0.
        exit_sum=0*zz
        z=zz
        worst=0.
        shifted=[0*zz for _ in range(m)]
        for k in range(1,M+1):
            z=evolve(z)
            inp=list(map(evolve,ys))
            ys,exit_k=step(inp,k)
            if k<=M-2*m or (k-m)%2:
                worst=max(worst,norm(exit_k))
            outs.append(exit_k.ravel())
            p+=norm(exit_k)**2
            exit_sum=evolve(exit_sum)+exit_k
            if k>M-2*m:
                # Keep P corrections and shift the rest by plain swaps.
                orig=step(inp,k,True)[0]
                temp=step(list(map(evolve,shifted)),k,True)[0]
                shifted=[c+a-b for a,b,c in zip(ys,orig,temp)]
            worst=max(worst,abs(p+sum(norm(x)**2 for x in ys)-1),
                      norm(sum(ys)+exit_sum-sum(start)*z))
        worst=max(worst,max(norm(a-b) for a,b in zip(ys,shifted)))
        assert norm(exit_sum)**2<=m*p+1.e-10
        return p,np.concatenate(outs),worst
    ins=np.eye(m,dtype=complex)[:s]
    vals=[run(x) for x in ins]
    E=np.column_stack([v[1] for v in vals])
    start=ins.sum(0)/sqrt(s)
    p,bs,w=run(start)
    err=max(w,norm(E@start[:s]-bs),abs(norm(bs)**2-p),max(v[-1] for v in vals))
    # The exactly flat input is unchanged in all registers before opening.
    flat=np.ones(m)/sqrt(m)
    p0,b0,w0=run(flat)
    err=max(err,w0)
    assert norm(bs-b0)<=norm(start-flat)+1.e-10
    assert err<1.e-9,err
    print("terminal relay  4 levels  19 slots  time %.2f  exit_probability %.8g  max_error %.3g"%(t,p,err))

if __name__=="__main__":
    check_fixed(.45,2.05,.62,.84)
    check_fixed(1.2,2.45,.77,-1.15)
    schedules(.7,2.25,.65,1.6)
    masks()
    relay(.6,2.25,.71,6.2)
    relay(1.1,2.18,.53,-4.7)
    print("All finite identities passed. No inference about the limiting speed.")
