"""Finite delay and trajectory tests for research note 31. Python, NumPy and SciPy."""
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import argparse
import csv
from pathlib import Path
import numpy as np
from scipy.special import logsumexp

root = Path(__file__).resolve().parents[1]


def adj(x):
    return x.conj().T


def norm(x):
    return np.linalg.norm(x, 2)


def tr(x):
    return np.trace(x).real


def chain(n, h, ring=False):
    v = np.arange(1 << n)
    z = [1.-2*((v >> i) & 1) for i in range(n)]
    g = np.zeros(len(v))
    for j in range(n):
        for i in range(j):
            ell = min(j-i, n-j+i) if ring else j-i
            g += z[i]*z[j]/ell**2.5
    H = np.diag(g)
    for i in range(n):
        H[v, v ^ (1 << i)] = h
    return H


def rot(H, t):
    e, U = np.linalg.eigh(H)
    return (U*np.exp(1j*t*e))@adj(U)


def keep(H, n, L):
    v = np.arange(1 << n)
    z = [1.-2*((v >> (n-i-1)) & 1) for i in range(n)]
    D = np.zeros(len(v))
    for j in range(n):
        for i in range(j):
            if j//L-i//L >= 2:
                D += z[i]*z[j]/(j-i)**2.5
    return H-np.diag(D)


def seedvec(n, seed):
    rng = np.random.default_rng(seed)
    a = rng.normal(size=2**(n+2))+1j*rng.normal(size=2**(n+2))
    return a/np.linalg.norm(a)


def data(n, seed, h, beta):
    psi = seedvec(n, seed)
    I = np.eye(2)
    d = 2**n
    k = lambda A: np.kron(np.kron(A, I), I)
    H = chain(n, h)
    H0 = keep(H, n, 1)
    z = np.diag([1., -1.])
    x = np.array([[0., 1.], [1., 0.]])
    V = k(H-H0)
    # Exterior spin F followed by the column spin C.
    Ht = k(H)+np.kron(np.eye(d//2), np.kron(z, np.kron(z, I)))
    Ht += .63*np.kron(z, np.kron(np.eye(d), x))
    sigmaF = .38*z+.27*x
    sigmaC = .41*x-.57*z
    X = k(beta*H0)+(logsumexp(-beta*np.linalg.eigvalsh(H0))
                   +logsumexp(-np.linalg.eigvalsh(sigmaF))
                   -logsumexp(-np.linalg.eigvalsh(sigmaC)))*np.eye(d*4)
    X += np.kron(np.eye(d), np.kron(sigmaF, I)-np.kron(I, sigmaC))
    return psi, k(H0), V, Ht, X



def entropy_diff(a, z, beta, HR):
    # First n-z right spins and the memory are rows, left spins and purifier are columns.
    Z = a.reshape(2**z, -1, 2)
    W = Z.transpose(1,0,2).reshape(2*len(HR),-1)
    eta = np.linalg.eigvalsh(W@adj(W))
    val = eta[eta > 1.e-14]
    return np.dot(val,np.log(val))+beta*tr(np.kron(HR,np.eye(2))@W@adj(W))


def vector_log(a, z, beta, HR):
    Z = a.reshape(2**z, -1, 2)
    W = Z.transpose(1,0,2).reshape(2*len(HR),-1)
    eta, U = np.linalg.eigh(W@adj(W))
    K = (U*np.log(np.maximum(eta,1.e-14)))@adj(U)+beta*np.kron(HR,np.eye(2))
    return (K@W).reshape(2*len(HR),2**z,2).transpose(1,0,2).reshape(-1)


def zlist(n):
    return np.array([1.-2*((np.arange(1 << n) >> (n-i-1)) & 1) for i in range(n)])


from fractions import Fraction as F


def powers():
    yield "step","old","new","min_slack","clock_slack","mesh_slack","tilt_slack","kappa"
    e=F(1,15)
    for j in range(50):
        a=F(1,3)+e
        v=F(1,3)+e/2
        m=F(2,3)+19*e/20
        r=F(1,2)-4*e/5
        p=1-r
        d=2+e/10
        sig=F(1,4)-17*e/20
        u=d+(1+a)/2+e/10
        lam=F(4,3)+e/4
        h=F(11,12)
        nu=F(1,3)+3*e/4
        T=F(93,100)
        N=F(79,100)
        R=F(37,100)
        P=F(56,100)
        checks=[e, a-nu, nu-v, v-m/2, p-a*r-m+v,1+a*r-9*r/4,
                h-1-(p-m)/2, T-h,m-h+sig,m-sig*u,
                d-a-1-3*d+2*u,d-a-1,sig,u-d,4*d-u,
                m-sig*(d-a-1),1+v-sig*d,1+v-h-sig*a,
                1+v-lam,3*lam/2-2,v-1+(1+v)/2,
                1+v-T-N/2,P-(T+a*R+N-1-v),T-9*R/4,
                2*N-1-P,v-P/2,2*N-F(3,2),3*N/2-1,
                N+F(1,4)-1,N+F(3,8)-1,F(3,8)+v-F(9,16),v-a/4,
                m+(1+v)/2-1,F(1,2)-(1-v)/(1+a)]
        assert min(checks)>0,(j,checks)
        yield (j,*map(float,(a,nu,min(checks),checks[6],checks[8],checks[9],3*nu/(1+3*nu))))
        e*=F(3,4)


def arcs():
    yield "n","sample","x","y","gain","variance","small_error","large_error","scaling_residual"
    for n in (3,4,5):
        for i in range(16):
            h=.35+.08*(i%7)
            beta=.25+.07*(i%5)
            t=(-1)**i*(.2+.04*i)
            H=chain(n,h)
            U=rot(H,t)
            x=i%2
            y=x+1+i%2
            size=2**n
            rng=np.random.default_rng(8500+n*99+i)
            A=rng.normal(size=(size,size))+1j*rng.normal(size=(size,size))
            A/=np.linalg.norm(A)
            def reshape(B,z):
                return B.reshape(2**z,-1,size).transpose(1,0,2).reshape(2**(n-z),-1)
            def undo(B,z):
                return B.reshape(2**(n-z),2**z,size).transpose(1,0,2).reshape(size,size)
            def ref(z):
                K=beta*chain(n-z,h)
                return -K-np.eye(len(K))*logsumexp(-np.linalg.eigvalsh(K))
            def expk(K,q):
                w,R=np.linalg.eigh(K)
                return (R*np.exp(w*q))@adj(R)
            def grad(Y,z):
                B=reshape(Y,z)
                w,R=np.linalg.eigh(B@adj(B))
                K=(R*np.log(w))@adj(R)-ref(z)
                return undo(K@B,z)
            DA=adj(U)@grad(U@A,y)-grad(A,x)
            gain=np.vdot(A,DA).real
            var=np.linalg.norm(DA-gain*A)**2
            def ratio(q):
                # Invert the escort at the input so the frame A stays fixed.
                p=1/(.5-q)
                B=reshape(A,x)
                L,w,R=np.linalg.svd(B,full_matrices=False)
                inp=expk(ref(x),q)@((L*w**(1-2*q))@R)
                out=expk(ref(y),-q)@reshape(U@undo(inp,x),y)
                vals=np.linalg.svd(out,compute_uv=False)
                return logsumexp(p*np.log(vals))/(p*q)
            q=.001
            e1=abs(ratio(q)-gain-q*var)
            e2=abs(ratio(2*q)-gain-2*q*var)
            err=abs(e2-4*e1)
            assert e1<.0003 and err<.0001
            yield n,i,x,y,gain,var,e1,e2,err


def delayed():
    yield "n","sample","clamped","entry","exit","bulk","endpoint_rate","fd_error","hilbert_error","coherence"
    nodes,weights=np.polynomial.legendre.leggauss(16)
    for n in (3,4):
        for i in range(20):
            beta=.25+.11*(i%5)
            h=.55+.09*(i%8)
            D=1.8+.3*(i%6)
            psi,K,V,H,X=data(n,240*n+i,h,beta)
            lam,E=np.linalg.eigh(H)
            x,S=np.linalg.eigh(X)
            # Smooth even test multiplier, with the same label at entry and in the reference.
            Fm=(S*np.exp(-.5*(x/D)**2))@adj(S)
            def evolve(v,t):
                return E@(np.exp(1j*t*lam)*(adj(E)@v))
            def A(t,r):
                return evolve(Fm@evolve(psi,r),t-r)
            z=(n+1)//2
            HR=keep(chain(n-z,h),n-z,1)
            U=rot(K,.26+.018*i)
            def gain(v):
                return entropy_diff(U@v,z,beta,HR)-entropy_diff(v,z,beta,HR)
            def bulk(v):
                g=adj(U)@vector_log(U@v,z,beta,HR)-vector_log(v,z,beta,HR)
                return 2*np.vdot(g,1j*H@v).real
            delay=.28
            t=.14+.01*i if i%2==0 and i<12 else .5+.01*i
            def avg(t,func):
                a=max(0,t-delay)
                f=sum(w*func(A(t,a+.5*(t-a)*(1+z))) for w,z in zip(weights,nodes))
                return (.5*(t-a)*f+max(0,delay-t)*func(A(t,0)))/delay
            eps=.00001
            fd=(avg(t+eps,gain)-avg(t-eps,gain))/(2*eps)
            a=max(0,t-delay)
            entry=gain(A(t,t))
            v=A(t,a)
            exit_=gain(v)
            body=avg(t,bulk)
            edge=(entry-exit_)/delay
            err=abs(fd-body-edge)
            Y=evolve(psi,t)
            rem=Y-v
            herr=abs(np.linalg.norm(rem)-np.linalg.norm((np.eye(len(v))-Fm)@evolve(psi,a)))
            coh=gain(Y)-gain(v)-gain(rem)
            assert err<1e-7 and herr<1e-12
            yield n,i,int(t<delay),entry,exit_,body,edge,err,herr,coh


def paths():
    yield "n","h","duration","size","ratio","lower","variance","signed_current"
    for n in [4,6,8]:
        for h in (.55,1.,1.8):
            H=chain(n,h)
            e,R=np.linalg.eigh(H)
            Z=zlist(n)
            for u in (.25,.5,.75,1.):
                t=u/(4*h)
                v=R@(np.exp(1j*t*e)*R[0].conj())
                for d in [1,2,4]+([8] if n==8 else []):
                    M=Z[:d].mean(axis=0)
                    ratio=np.linalg.norm(M*v)**2
                    mean=np.vdot(v,M*v).real
                    current=2*np.vdot(M**2*v,1j*H@v).real
                    assert ratio+1.e-12>=(1-2*h*t)**2
                    yield n,h,t,d,ratio,(1-2*h*t)**2,ratio-mean**2,current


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
    for label, check in (("arcs", arcs),("delayed",delayed),("paths",paths),("powers",powers)):
        report(label, check(), a.save)
