"""Small, independent checks of identities in research note 12. No asymptotic claims."""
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

def projected(H,t,A,bonds,fields,beta,k):
    S=cut_basis(bonds,fields,beta,k)
    z=(action(H,t,A)@gibbs(H,beta)).ravel()
    return z-S@(dag(S)@z)
def resonance(beta,alpha,t):
    n=5
    k=2
    b=1
    ops,bonds,ws=chain(n,alpha,1.)
    K=sum(bonds.values())
    om=gibbs(K,beta)
    P=cut_basis(bonds,[0*w for w in ws],beta,k)
    spins=np.stack([a[2].diagonal().real for a in ops],axis=1)
    E=K.diagonal().real
    gaps=E[:,None]-E[None,:]
    U=t*np.exp(.5j*t*gaps)*np.sinc(.5*t*gaps/np.pi)
    delta=1j*br(U*ws[b],action(K,t,ops[0][0]))
    z=(delta@om).ravel()
    exact=norm(z-P@(dag(P)@z))**2
    z0=spins[:,0]
    zb=spins[:,b]
    d0=sum(spins[:,l]/l**alpha for l in range(1,n))
    db=sum(spins[:,l]/abs(l-b)**alpha for l in range(n) if l!=b)
    w=4*z0*zb/b**alpha
    integ=lambda u:t*np.exp(.5j*t*u)*np.sinc(.5*t*u/np.pi)
    coef=1j*np.exp(-2j*t*z0*d0)*(integ(-2*zb*db+w)-np.exp(1j*t*w)*integ(-2*zb*db))
    flip=np.arange(2**n)^((1<<(n-1))+(1<<(n-b-1)))
    errors=[norm(delta[flip,np.arange(2**n)]-coef)]
    D=sum(v for (i,j),v in bonds.items() if i<k<=j).diagonal().real
    ratio=np.exp(-beta/4*(D[flip]-D))
    f=(coef/ratio).reshape(2**k,-1)
    weight=(abs(om.diagonal()*ratio)**2).reshape(f.shape)
    mean=((weight*f).sum(axis=1)/weight.sum(axis=1))[:,None]
    residual=np.sum(weight*np.abs(f-mean)**2)
    errors.append(abs(exact-residual))
    # Conditional centering on the isolated right segment.
    right=sum(v for (i,j),v in bonds.items() if i>=k).diagonal().real[:2**(n-k)]
    rho=np.exp(-beta*right)
    rho/=rho.sum()
    scores=[]
    for i in range(k,n):
        mask=np.arange(len(rho))^(1<<(n-1-i))
        s=spins[:len(rho),i]
        score=s-((rho*s+rho[mask]*s[mask])/(rho+rho[mask]))
        errors.append(abs(rho@score))
        scores.append(score)
    S=sum(scores)
    for y in f:
        centered=y-y@rho
        assert abs((y*S)@rho)**2<=(abs(centered)**2@rho)*((S*S)@rho)+1.e-11
    assert max(errors)<1.e-10,errors
    print("projection beta %.2f  alpha %.2f  t %.2f  residual_sq %.8f  error %.3g" %
          (beta,alpha,t,exact,max(errors)))
def empty_gap(beta,alpha,t):
    n=5
    frozen=[1,2]
    ops,bonds,fields=chain(n,alpha,.7)
    fields=[w if i not in frozen else 0*w for i,w in enumerate(fields)]
    H=sum(fields)+sum(bonds.values())
    omega=gibbs(H,beta)
    A=ops[0][0]
    z=action(H,t,A)@omega
    spins=np.stack([a[2].diagonal().real for a in ops],axis=1)
    errors=[]
    total=0.
    for q in range(4):
        sig=[1-2*((q>>k)&1) for k in range(2)]
        ii=np.flatnonzero((spins[:,frozen]==sig).all(axis=1))
        K=H[np.ix_(ii,ii)]
        w=norm(omega[np.ix_(ii,ii)])
        total+=w*w
        errors.append(norm(w*action(K,t,A[np.ix_(ii,ii)])@gibbs(K,beta)-z[np.ix_(ii,ii)]))
        ff=[v.copy() for v in fields]
        bb={(i,j):v for (i,j),v in bonds.items() if i not in frozen and j not in frozen}
        for i in [0,3,4]:
            ff[i]+=sum(sig[k]*ops[i][2]/abs(i-b)**alpha for k,b in enumerate(frozen))
        Kfull=sum(ff)+sum(bb.values())
        zfull=(action(Kfull,t,A)@gibbs(Kfull,beta)).ravel()
        cols=[cut_basis(bb,ff,beta,k) for k in (1,2,3)]
        ys=[B@(dag(B)@zfull) for B in cols]
        errors.extend(norm(ys[i]-ys[0]) for i in (1,2))
        U=cut_basis(bb,ff,beta,1)
        v=action(Kfull,-t,(U@(dag(U)@zfull)).reshape(32,32)).ravel()
        errors.append(abs(norm(v-cols[-1]@(dag(cols[-1])@v))-norm(v-U@(dag(U)@v))))
    errors.append(abs(total-1))
    assert max(errors)<2.e-9,errors
    print("sector lift and padded cuts  beta %.2f  error %.3g"%(beta,max(errors)))

def derivatives(beta,alpha,t,h):
    n=4
    k=2
    ops,bonds,ws=chain(n,alpha,1.)
    K=sum(bonds.values())
    A=ops[0][0]
    def Y(a,b):
        fields=[v*(a if i<2 else b) for i,v in enumerate(ws)]
        return projected(K+sum(fields),t,A,bonds,fields,beta,k)
    step=2.e-4
    x=Y(0.,0.)
    y=Y(h,h)
    f,g=Y(h,0.),Y(0.,h)
    d=(Y(step,step)-Y(-step,-step))/(2*step)
    df=(Y(step,0.)-Y(-step,0.))/(2*step)
    dg=(Y(0.,step)-Y(0.,-step))/(2*step)
    R=y-x-h*d
    assert abs(norm(R)-abs(h)*norm(d))<=norm(x)+norm(y)+1.e-10
    nodes,weights=np.polynomial.legendre.leggauss(12)
    integral=np.zeros_like(y)
    for v,w in zip((nodes+1)/2,weights/2):
        a=h*v
        integral+=w*(1-v)*(Y(a+step,a+step)-2*Y(a,a)+Y(a-step,a-step))/step**2
    e1=norm(h*h*integral-R)
    e2=norm(R-(f-x-h*df)-(g-x-h*dg)-(y-f-g+x))
    assert max(e1,e2)<2.e-6,(e1,e2)
    print("signed integral  t %.2f  h %.2f  norm %.7f  quadrature_error %.3g  mixed_error %.3g" %
          (t,h,norm(R),e1,e2))
def switches():
    from math import comb
    k=10
    rng=np.random.RandomState(171)
    x=rng.uniform(size=1<<k)
    p=.84
    z=np.array([m.bit_count() for m in range(1<<k)])
    mass=p**z*(1-p)**(k-z)
    deriv=(mass*x)@(z/p-(k-z)/(1-p))
    diff=0.
    for i in range(k):
        m=np.array([a for a in range(1<<k) if (a>>i)&1==0])
        diff+=(mass[m]/(1-p))@(x[m+(1<<i)]-x[m])
    assert abs(deriv-diff)<1.e-10
    observed=0.
    for n in range(k+1):
        observed+=comb(k,n)*(1-p)**n*p**(k-n)*(n<=k*(1-p)/2)
    assert observed<=np.exp(-k*(1-p)/8)
    print("Bernoulli derivative over 1024 masks  error %.3g"%abs(deriv-diff))
if __name__=="__main__":
    for beta,alpha,t in [(.4,2.05,.8),(1.2,2.25,-1.41),(2.3,2.5,1.61)]:
        resonance(beta,alpha,t)
        empty_gap(beta,alpha,t)
    derivatives(.7,2.15,.93,.43)
    derivatives(1.1,2.45,-.73,.61)
    switches()
    print("Finite diagnostics passed. These do not establish asymptotic scaling.")
