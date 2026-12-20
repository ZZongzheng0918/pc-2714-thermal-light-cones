"""Small, independent checks of identities in research note 33. No asymptotic claims."""
from __future__ import print_function
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
from pathlib import Path
import argparse, csv
root=Path(__file__).resolve().parents[1]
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




from fractions import Fraction as F
def windows():
    yield ("step","epsilon","time","label","R","gain","limit","slack")
    for row in range(2,4):
        for e in ((F(0),) if row==2 else tuple(F(1,10**k) for k in (4,6,10,15,24,40))):
            if row==2:
                a,B,m,d,H=F('.52'),F('1.32'),F('.63'),F('.95'),F('.24')
            else:
                a,B,m,d,H=F('.33'),F(14,11)+e,F(6,11),F(10,11),F(2,11)-e/8
            eta=e/100 if e else F(1,10000)
            assert 2*d-B<m and (2+eta)*(d-m)<B and d+a*(d-m)<B
            assert 1+m/2<B and 1+H-m/2<d and F('1.12')-m/2<F('.86')
            assert H<B-1 and H+m/2+1+B-F('1.25')<F('1.875')
            for t,h in ((F(1),H),(F('.86'),F('.12'))):
                assert h>max(0,t/2-B/4,t-(B-m)/(1+a)-m/2)
                for x in [m*i/100 for i in range(101)]+[t-B/2,m/B,m,1,B,F(2)]:
                    y=min(x,m)
                    r=min((B-y)/(1+a),(t+B-y)/3)
                    gain=min(x,max(0,t-r,(2+eta)*r+x-B,t+r*a+x-B))
                    target=h+max(x/2,x-m/2)
                    assert gain < target
                    yield tuple(map(float,(row,e,t,x,r,gain,target,target-gain)))

def traced(A,n,k):
    return np.trace(A.reshape(2**k,2**(n-k),2**k,2**(n-k)),axis1=0,axis2=2)
def logs(A):
    d,U=np.linalg.eigh((A+dag(A))*.5)
    return (U*np.log(np.maximum(d,1e-300)))@dag(U)
def D(A,g):
    return np.trace(A@(logs(A)-logs(g))).real

def currents():
    yield ("n","beta","k","step","time","exact","finite","error","svd","singular_bound","extra")
    rng=np.random.default_rng(33081)
    for n in (4,5,6):
        ops,_,_=chain(n,2.5,.7)
        for beta in (.17,1.,2.3):
            fields=[.5*a[0]-.22*a[1]+rng.normal()*.32*a[2] for a in ops]
            left=[o[2] for o in ops]
            right=[o[0] for o in ops]
            J=np.array([[rng.uniform(-1,1)/(j-i)**2.5 if i<j else 0 for j in range(n)] for i in range(n)])
            H=sum(fields)+sum(J[i,j]*left[i]@right[j] for i,j in zip(*np.nonzero(J)))
            g=gibbs(H,beta); g=g@g
            cen=lambda A:A-np.trace(g@A).real*np.eye(2**n)
            aa=list(map(cen,left));bb=list(map(cen,right))
            M=rng.standard_normal(g.shape)+1j*rng.standard_normal(g.shape)
            rho=M@dag(M)+.1*np.eye(2**n);rho/=np.trace(rho)
            for k in range(1,n):
                mat=J[:k,k:]
                P,s,V=np.linalg.svd(mat,full_matrices=False)
                K=sum(J[i,j]*aa[i]@bb[j] for i in range(k) for j in range(k,n))
                HR=traced(H-K,n,k)/2**k
                G=gibbs(HR,beta);G=G@G
                singular_bound=norm(mat)*np.sqrt(min(k,n-k))
                assert sum(s)<=singular_bound+1e-12
                for t in (-.93,0.,.74):
                    R=action(H,t,rho)
                    L=logs(traced(R,n,k))+beta*HR
                    ZR=np.kron(np.eye(2**k),L)
                    j0=(1j*np.trace(R@br(ZR,K))).real
                    z=0.
                    for u,val in enumerate(s):
                        A=sum(P[i,u]*aa[i] for i in range(k))
                        B=sum(V[u,j-k]*bb[j] for j in range(k,n))
                        z+=(1j*val*np.trace(R@A@br(ZR,B))).real
                    extra=abs((1j*beta*np.trace(R@br(np.kron(np.eye(2**k),HR),K))).real)
                    for dt in (1e-4,3e-5):
                        f=lambda u:D(traced(action(H,u,R),n,k),G)
                        fd=(f(dt)-f(-dt))/(2*dt)
                        assert abs(fd-j0)<1e-6 and abs(z-j0)<2e-11
                        yield n,beta,k,dt,t,j0,fd,abs(fd-j0),abs(z-j0),singular_bound,extra

def branches():
    yield ("n","h","beta","shot","choice","probability","initial","retained","rejected","average_gain","signed","slack","log_cost")
    rng=np.random.default_rng(91713)
    for n in (4,5):
        for h in (.26,1.3):
            ops,bonds,field=chain(n,2.5,h)
            H=sum(field)+sum(bonds.values())
            for beta in (.25,1.,2.15):
                Q=cut_basis(bonds,field,beta,2)
                cut=cut_basis(bonds,field,beta,1)
                G=gibbs((sum(field[1:])+sum(A for (i,j),A in bonds.items() if i>=1))[:2**(n-1),:2**(n-1)],beta)
                G=G@G
                div=lambda V:D(traced(V@dag(V)/norm(V)**2,n,1),G)
                for shot in range(8):
                    c=rng.standard_normal(4)+1j*rng.standard_normal(4)
                    V=action(H,(-1)**shot*10**(-shot/2),(cut@(c/norm(c))).reshape(H.shape))
                    P=(Q@(dag(Q)@V.ravel())).reshape(H.shape)
                    for ix,(X,Y) in enumerate(((P,V-P),(V-P,P))):
                        dx,dy,di=div(X),div(Y),div(V)
                        mass=norm(X)**2
                        assert 0<mass<1 and abs(mass+norm(Y)**2-1)<1e-12
                        gain=mass*dx+(1-mass)*dy-di
                        signed=(1-mass)*(dx-dy)
                        err=abs(dx-di-gain-signed)
                        logcost=-np.log(mass)*dx
                        assert signed<=logcost+1e-12 and err<1e-11
                        yield n,h,beta,shot,ix,mass,di,dx,dy,gain,signed,err,logcost

def boxes():
    yield ("D","r","i","size","norm","bound","ratio","max_cell","mean")
    rng=np.random.default_rng(1177)
    for k in (2,5,12,30):
        for d in (4,11,52,113):
            T=d*k
            signs=rng.choice([-1.,1.],size=(T,16))
            signs[:d]=1
            # Paired opposite sites in all but one cell. The odd residuals remain.
            for j in range(1,k):
                a=j*d
                signs[a+1:a+2*(d//2):2]=-signs[a:a+2*(d//2):2]
            groups=(signs.reshape(k,d,-1).sum(1)**2).mean(1)/d**2
            c=(groups.sum())**.5
            for shot in range(50):
                i=rng.integers(T)
                r=rng.integers(1,T-i+1)
                val=norm(signs[i:i+r].sum(0))/4
                cap=(2+c)*np.sqrt(r*d)
                assert val<=cap
                yield d,k,i,r,val,cap,val/cap,max(groups),groups.mean()

def report(name, data, save):
    path = root/"records"/(name+".csv")
    data = iter(data)
    columns = next(data)
    rows = np.array(list(data))
    assert np.isfinite(rows).all()
    if save:
        with path.open("w", newline="", encoding="ascii") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(columns)
            w.writerows([[format(x, ".13g") for x in row] for row in rows])
    assert path.read_text().splitlines()[0] == ",".join(columns)
    expected = np.loadtxt(path, delimiter=",", skiprows=1)
    np.testing.assert_allclose(rows, expected, atol=2e-7, rtol=1e-7)
    print(name, len(rows), "rows", flush=True)
    for label, vals in zip(columns, rows.T):
        print("  %-16s %.7g .. %.7g" % (label, vals.min(), vals.max()))


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--save", action="store_true")
    a = args.parse_args()
    for label, check in (("windows",windows),("currents",currents),("boxes",boxes),("branches",branches)):
        report(label, check(), a.save)
