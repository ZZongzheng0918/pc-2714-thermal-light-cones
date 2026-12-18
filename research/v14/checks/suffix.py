"""Small, independent checks of identities in research note 14. No asymptotic claims."""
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
def unit(n,g):
    return np.linalg.qr(g.randn(n,n)+1j*g.randn(n,n))[0]
def suffix(beta,alpha,h):
    g=np.random.RandomState(508)
    n=5
    ops,bonds,ws=chain(n,alpha,h)
    H=sum(ws)+sum(bonds.values())
    l=2
    L=2**l
    nh=2**(n-l)
    HR=(sum(ws[l:])+sum(a for (i,j),a in bonds.items() if i>=l))[:nh,:nh]
    q=.073
    errs=[]
    for it in range(9):
        A=unit(L,g)
        B=unit(nh,g)
        Z=g.randn(2**n,2**n)+1j*g.randn(2**n,2**n)
        Z/=norm(Z)
        z=mixnorm(Z,L,HR,beta,q)
        assert z>=1-1.e-12
        T=np.kron(A,unitary(HR,float(it)/7))
        errs.append(abs(mixnorm(T@Z@dag(T),L,HR,beta,q)-z))
        D=np.kron(A,gibbs(HR,beta))
        errs.append(abs(mixnorm(D,L,HR,beta,q)-norm(A)))
        errs.append(abs(mixnorm(Z,L,HR,beta,0)-norm(Z)))
        proj=B[:,:1]@dag(B[:,:1])
        prob=np.trace(weight(HR,beta,1)@proj).real
        S=np.kron(np.eye(L),proj)
        assert max(norm(S@Z),norm(Z@S))<=prob**q*z+1.e-12
    # Test the three-way separation of a column by its marked sending interval.
    col=sum(ops[i][2]/(4-i)**alpha for i in range(4))
    pieces=[sum(ops[i][2]/(4-i)**alpha for i in group) for group in [[0],[1,2],[3]]]
    errs.append(norm(col-sum(pieces)))
    print("suffix  beta %.3g  maximal_error %.3g"%(beta,max(errs)))
    assert max(errs)<2.e-11

def halfslot(beta,alpha,h,m,t):
    n=5
    ops,bonds,ws=chain(n,alpha,h)
    H=sum(ws)+sum(bonds.values())
    z=ops[0][0]@gibbs(H,beta)
    M=4*m+1
    a=m-1
    levels=list(range(1,m+1))
    bases=[cut_basis(bonds,ws,beta,k) for k in levels]
    def Q(k,z):
        B=bases[k-1]
        return (z.ravel()-B@(dag(B)@z.ravel())).reshape(z.shape)
    def U(n,y):
        return action(H,n*t/M,y)
    x=[z/sqrt(a) if i<a else 0*z for i in range(m)]
    out=[]
    cost=0.
    for k in range(1,M+1):
        x=[U(1,y) for y in x]
        for l in range(1+(k-1)%2,m+1,2):
            if l==m and k<=M-2*m:
                continue
            r=x[l] if l<m else 0*z
            diff=Q(l,x[l-1]-r)
            x[l-1]=x[l-1]-diff
            if l==m:
                out.append(U(M-k,diff))
            else:
                x[l]+=diff
            if l==a:
                cost+=sqrt(2./a)*norm(Q(l,U(k,z)))
    assert len(out)==m
    v=Q(m,U(M,z))
    b=m//2
    E=[y-v/sqrt(m) for y in out]
    inner=lambda x,y:np.vdot(x,y).real
    D=sum(norm(y)**2 for y in E)
    R=m/(m-b)*sum(inner(x,y) for x,y in zip(out,out[b:]))
    p=sum(norm(y)**2 for y in out)
    live=sum(x)
    defects=[abs(1-p-sum(norm(y)**2 for y in x)),norm(live+sum(out)-sqrt(a)*U(M,z))]
    extra=E[b] if m%2 else 0*v
    linear=inner(v,(sqrt(a)-sqrt(m))*v-Q(m,live)+extra)
    corr=sum(inner(x,y) for x,y in zip(E,E[b:]))
    calc=norm(v)**2+sqrt(m)/(m-b)*linear+m/(m-b)*corr
    defects.append(abs(calc-R))
    defects.append(abs(D-(p+(1-2*sqrt(a/m))*norm(v)**2+2*inner(v,live)/sqrt(m))))
    assert sqrt(p)<=cost+1.e-10
    assert abs(R)<=m*p/(m-b)+1.e-10
    assert max(defects)<1.e-10
    print("registers %d  t %.3g  half_lag %.7g  exit %.7g  max_identity_error %.3g"%(m,t,R,p,max(defects)))


def move(beta,alpha,h):
    n=5
    ops,bonds,fields=chain(n,alpha,h)
    H=sum(bonds.values())+sum(fields)
    a,b=1,3
    H0=sum(fields)+sum(C for (i,j),C in bonds.items() if not i<a<=j)
    cutoff=sum(fields[:b])+sum(C for (i,j),C in bonds.items() if j<b)
    cut0=cutoff-sum(C for (i,j),C in bonds.items() if i<a<=j<b)
    D=2**a
    R=2**(n-a)
    HR=(sum(fields[a:])+sum(C for (i,j),C in bonds.items() if a<=i))[:R,:R]
    q=.067
    rng=np.random.RandomState(614)
    z=unit(2**n,rng)/sqrt(2**n)
    X=row(z,D)
    w=weight(HR,beta,-q)
    u,s,v=np.linalg.svd(w@X,full_matrices=False)
    Y=(u*s**(2/(1-2*q)-2))@dag(u)
    Y/=snorm(Y,1/(2*q))
    Aopt=w@Y@w
    errs=[abs(np.trace(X@dag(X)@Aopt).real-snorm(w@X,2/(1-2*q))**2)]
    for t in [.035,-.1,.26]:
        F=unitary(H,t)
        G=unitary(H0,t)
        W=F@dag(G)
        W0=unitary(cutoff,t)@dag(unitary(cut0,t))
        B=unit(2**(n-b),rng)
        A=np.kron(np.eye(2**b),B[:,:1]@dag(B[:,:1]))
        dH=weight(H,beta,q)
        measure=lambda v:snorm(dH@v@dH,1/(2*q))
        errs.extend([norm(W0@A-A@W0),norm(dag(F)@A@F-dag(G)@dag(W)@A@W@G),
                     abs(measure(A)-measure(dag(F)@A@F))])
    assert max(errs)<1.e-10
    print("moving cut  beta %.3g  dual and rotation error %.3g"%(beta,max(errs)))

def exponents():
    from fractions import Fraction as F
    for p in [F(11,10),F(5,4),F(4,3),F(7,5),F(149,100)]:
        x=F(3,2)-p
        bound=x/(p+(p-1)**2)
        seq=[float(x)]
        for _ in range(14):
            theta=1/(2*(p-1+(p+(p-1)**2)*x))
            duration=theta*(1+(p-1)*x)
            y=x*theta
            assert bound<y<x
            assert p*(duration+y)==duration+F(1,2)
            assert duration-(p-1)*y==theta and duration<1+(p-1)*y
            assert y-bound==2*(p-1)*(x-bound)*theta
            seq.append(float(y))
            x=y
        print("alpha %.6f  old %.7f  steps 1,2,14 %.7f %.7f %.7f  limit %.7f"%
             (float(p+1),seq[0],seq[1],seq[2],seq[14],float(bound)))
if __name__=="__main__":
    exponents()
    for beta in [.45,1.6]:
        suffix(beta,2.25,.67)
        move(beta,2.25,.67)
        for m,t in [(3,3.15),(4,-4.25)]:
            halfslot(beta,2.25,.67,m,t)
    print("All finite identities passed. No uniform bound inferred from finite size.")
