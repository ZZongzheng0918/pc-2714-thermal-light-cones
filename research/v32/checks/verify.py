"""Small, independent checks of identities in research note 32. No asymptotic claims."""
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



def projections():
    yield ("n","mixed","field","beta","t","gram","mass","incompatibility",
           "cross","tail_slack","angular_slack","four_slack","defect")
    rng=np.random.default_rng(312714)
    for n in (4,5):
        for mixed in (0,1):
            for h in (.42,1.3):
                ops,bonds,field=chain(n,2.5,h)
                if mixed:
                    bonds={(i,j): .67*op+(-1)**i*.29*ops[i][0]@ops[j][1]/(j-i)**2.5 for (i,j),op in bonds.items()}
                H=sum(field)+sum(bonds.values())
                for beta in (.3,1.35,2.45):
                    def proj(k):
                        L=cut_basis(bonds,field,beta,k)
                        return lambda a: (L@(dag(L)@a.ravel())).reshape(a.shape)
                    first=proj(1)
                    P=proj(2)
                    S=proj(3)
                    out=S if n==4 else proj(4)
                    for t in (-2.,-.2,.07,.8,1.45,3.1):
                        A=first(rng.normal(size=H.shape)+1j*rng.normal(size=H.shape))
                        A/=norm(A)
                        U=unitary(H,.5*t)
                        V=U@A@dag(U)
                        def D(W):
                            R=U@W@dag(U)
                            return R-out(R)
                        def comp(W):
                            return out(U@W@dag(U))
                        pv=P(V)
                        sv=S(V)
                        rv=V-sv
                        second=S(V-pv)
                        last=V-pv-second
                        mass=abs(norm(pv)**2+norm(second)**2+norm(last)**2-1)
                        cross=np.vdot(D(sv),D(rv))
                        gram=abs(cross+np.vdot(comp(sv),comp(rv)))
                        static=norm(pv-S(pv))
                        tail=norm(rv)+static-norm(last)
                        f=min(1.,norm(rv))
                        g=min(1.,norm(D(sv))/norm(sv))
                        angle=np.sin(min(.5*np.pi,np.arcsin(f)+np.arcsin(g)))
                        one=angle-norm(D(V))
                        four=norm(D(pv))+norm(D(second))+norm(rv)+static-norm(D(V))
                        defect=norm(last-(rv-(pv-S(pv))))
                        assert max(mass,gram,defect,-tail,-one,-four)<3e-11
                        yield (n,mixed,h,beta,t,gram,mass,static,cross.real,tail,one,four,defect)


def angles():
    yield "a","b","sign","squared_error","cross","naive_gap","angular_gap"
    for a in (.0001,.01,.07,.2,.43,.84):
        for b in (.00025,.025,.08,.19,.37,.63):
            for sign in (1,-1):
                # Orthogonal inputs passed into a rank-one output channel.
                v=np.array([np.cos(a),sign*np.sin(a)])
                z=np.array([np.sin(b),np.cos(b)])
                val=abs(v@z)
                cross=np.prod(v*z)
                naive=np.linalg.norm(v*z)
                err=abs(val**2-naive**2-2*cross)
                gap=np.sin(a+b)-val
                assert min(gap,1.e-12-err)>-1e-13
                if sign==1:
                    assert val>naive and abs(gap)<1.e-14
                yield a,b,sign,err,cross,val-naive,gap


def transfer():
    yield "q","log2_w","cap_height","transition","intermediate","radius_ratio","power","old_power","fresh_scale"
    from fractions import Fraction as F
    for q in (F(1),F(2),F(50,17),F(299,100),F(3)):
        new=2/(3+q)
        assert 1-(1+q)*new/2==new and new<3/(3+q)
        for m in (1,2,6,11):
            w=2**m
            j0=40*m
            eta=w**(-.5*(1+float(q)))
            for end in (1,j0-2,j0-1,j0,j0+1,2*j0,8*j0,4000):
                # Dimensionless increments with D_0 factored out.
                total=0.
                for j in range(1,max(end,j0)+100):
                    if j<j0-1:
                        dv=1.
                    elif j==j0-1:
                        dv=w
                    elif j<=end:
                        dv=eta
                    else:
                        dv=2.**((end-j)/3)
                    total+=dv
                bound=j0-2+w+eta*max(0,end-j0+1)+1/(2**(1/3)-1)
                assert total<=bound+1.e-8
                yield float(q),m,end,j0,max(0,end-j0+1),total/bound,float(new),float(3/(3+q)),eta


def branches():
    import mpmath as mp
    mp.mp.dps=170
    M=mp.mpf
    eps=M(2)**-160
    d=eps**2
    p=M(3)/2
    R=M(1)/4
    def phi(x):
        return x*(1+4096*x**(R/2))
    yield ("log2_rho","log2_X","remote","source","small","first_ratio","second_ratio",
           "sum_ratio","margin","static_factor")
    for log_r in (-400,-96,-32,-8,-2,-1,-.01,0):
        r=M(2)**log_r
        for exp in (-600,-330,-280,-200,-162,-160,-159,-125,-40,-2):
            for re in (0,1,3):
                for bg in (M('0.0625'),M('0.5'),M(1)):
                    a=M(2)**exp
                    e=re*d
                    y=bg*d
                    G=y/(2-r**R)
                    z=a+e+y
                    def child(u):
                        c=M(2)**(-R)*u**(-3*R)
                        H=G*(2-(2*u*r)**R)/(2*u)
                        return (c*a+H+e/2,
                            c*G*r**R/1000+H+e/2+2*d/1000*r**(3*R)*a)
                    if z<=eps:
                        t=z**(R/2)
                        l,b=child(1-t)
                        m,n=child(t)
                        assert (l+b)<=(1+4*t)*z and max(l,b)<=M('.9')*z
                        assert max(m,n)<=t**6
                        assert phi(l)+phi(b)+20*t*z<=phi(z)
                        assert 4*phi(m)*phi(n)<=t*z
                        margin=(phi(z)-phi(l)-phi(b)-4*phi(m)*phi(n))/(t*z)
                        assert margin>=19
                    else:
                        l=child(M(31)/32)[0]
                        b=child(M(1)/32)[1]
                        assert l+b<=M('.90')*z
                        margin=(phi(z)-phi(l)-phi(b))/phi(z)
                        assert margin>=M('.1')
                    assert e/2+2*d/1000*r**(3*R)*a<=2*d
                    yield tuple(map(float,(log_r,exp,re,bg,int(z<=eps),l/z,b/z,(l+b)/z,margin,r**(-3*R))))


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
    for label, check in (("projections",projections),("angles",angles),("transfer",transfer),("branches",branches)):
        report(label, check(), a.save)
