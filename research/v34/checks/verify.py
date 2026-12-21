"""Small, independent checks of identities in research note 34. No asymptotic claims."""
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
def gaps():
    yield ("i","a","v","m","d","h","delay","moving","clipping","short_gain","kappa")
    a=F(273,1000)
    for i in range(1,33):
        f=(1+3*a)/(5+7*a)
        v=(a+f)/2
        # Keep a uniform distance from equality on each side.
        eps=(a-f)/100
        m=2*v-eps
        b=1+v
        h=1-(b-m)/(1+a)-m/2+eps
        d=(1+h-m/2+(b+m)/2)/2
        assert 0<h<F(19,100) and h-F(14,100)<F(6,100)
        assert F(52,100)<m<F(55,100)
        assert F(261,1000)<f<v<a and f>0
        assert d<1 and d>m and F(201,100)*(d-m)<b and d+a*(d-m)<b
        assert 1+F(6,100)-m/2<F(86,100)
        assert 1+b-F(25,8)+h+m/2<0
        assert b/2+m>1 and 1+b-F(25,8)+F(52,100)<0
        margins=[d-1-h+m/2,b+m-2*d,v-m/2,F(52,100)-(F(166,100)+F(35,100)*a-b)]
        assert min(margins)>0
        yield [float(x) for x in [i,a,v,m,d,h,*margins,2*v/(1+3*v)]]
        # A rounded-up value can serve as input for the next iteration.
        a=(a+v)/2
        a=F(-(-a*10**18//1),10**18)

def grids():
    yield ("k","D","H","T","pattern","old_sum","new_rms","eta","largest_ratio","limit")
    rng=np.random.default_rng(345)
    for k in (2,4,6,8,12,16):
        D=4
        H=k*D
        T=k**4*D
        eta=k**(-2)
        for mode in range(4):
            A=np.empty(T)
            A[::2]=1
            A[1::2]=-1
            if mode==0: A[:D]=1
            if mode==1:
                A[:]=np.tile(np.repeat([1,-1],H//2),T//H)
            if mode==2: A[:]=rng.choice([-1,1],size=T)
            if mode==3: A[:]=1
            old=np.sum((A.reshape(-1,D).sum(axis=1)/D)**2)
            rms=norm(A.reshape(-1,H).sum(axis=1))/np.sqrt(H*T)
            assert rms**2<=old*eta**2+1e-12
            if mode==1: assert rms==0 and abs(old-k**4)<1e-8
            cum=np.r_[0.,np.cumsum(A)]
            ends=rng.integers(1,T+1,512)
            starts=(rng.random(len(ends))*ends).astype(int)
            lengths=ends-starts
            ratio=abs(cum[ends]-cum[starts])/(T**(2/3)*lengths**(1/3)*max(rms,eta))
            assert np.max(ratio)<=3.0000001
            yield k,D,H,T,mode,old,rms,eta,np.max(ratio),3

def swap():
    yield ("n","h","beta","step","branch","mass","score","thermal","exchange","swap_err","direct","replaced","rot","test","total_err","l1")
    rng=np.random.default_rng(34013)
    for n in (3,4):
        d=2**n
        for h in (.4,1.15):
            ops,bonds,field=chain(n,2.5,h)
            H=sum(field)+sum(bonds.values())
            # Each system is vectorized in row-major order.
            for beta in (.6,1.8):
                pre=cut_basis(bonds,field,beta,1)
                B=cut_basis(bonds,field,beta,2)
                projector=B@dag(B)
                R=gibbs(H,beta)
                M=sum(a[2] for a in ops[1:])
                mag=np.diag(M).real/(n-1)
                thermal=norm(mag[:,None]*R)**2
                assert abs(mag@np.diag(R@R).real)<1e-11
                # Swap the first row site of both copies.
                def exchange(V):
                    return V.reshape(2,d*d//2,2,d*d//2).transpose(2,1,0,3).reshape(d*d,d*d)
                # Input and target Hilbert coordinates are (row, column) on each chain.
                for j in range(4):
                    t=(-1)**j*(.02+.14*j)
                    c=rng.standard_normal(4)+1j*rng.standard_normal(4)
                    V=pre@(c/norm(c))
                    for ix in (0,1):
                        def turn(u):
                            e=unitary(H,u)
                            return np.kron(e,e.conj())
                        U=turn(t)
                        J=turn(-.31*t)
                        Q=projector if ix==0 else np.eye(d*d)-projector
                        left=[U,Q,J]
                        right=[U,np.eye(d*d),J]
                        A=J@Q@U@V
                        mass=norm(A)**2
                        assert mass>1e-13
                        prob=norm((A.reshape(d,d)*mag[:,None]))**2
                        score=prob/mass
                        # Apply the full row swap on the observed suffix as a permutation.
                        tensor2=np.outer(A,R.ravel()).reshape(2,d//2,d,2,d//2,d)/np.sqrt(mass)
                        perm=lambda z:z.transpose(0,4,2,3,1,5)
                        multiply=lambda z:mag.reshape(2,d//2,1,1,1,1)*z
                        sw=norm(multiply(perm(tensor2))-perm(multiply(tensor2)))**2
                        err=abs(sw-score-thermal)
                        assert err<2e-12
                        # Response of a bounded terminal effect to the prefix swap.
                        obs=np.repeat(np.where(mag**2>.24,mag**2,0),d)
                        def evaluate(T):
                            return np.vdot(T,obs[:,None]*T).real
                        pair=np.outer(V,R.ravel())
                        before=[]
                        for k in range(4):
                            trial=exchange(pair)
                            for l in range(k,3):
                                trial=left[l]@trial@right[l].T
                            before.append(evaluate(trial))
                            if k<3: pair=left[k]@pair@right[k].T
                        direct=evaluate(pair)
                        assert abs(direct-before[-1])<1e-12
                        rot=0.
                        # Derivative of the prefix-swapped splice, integrated on both rotations.
                        K=1j*(np.kron(H,np.eye(d))-np.kron(np.eye(d),H.T))
                        pair=np.outer(V,R.ravel())
                        for l in range(3):
                            if l!=1:
                                time=(t if l==0 else -.31*t)
                                nodes,weights=np.polynomial.legendre.leggauss(10)
                                for node,weight in zip(nodes,weights):
                                    s=(node+1)*time/2
                                    r=turn(s)
                                    a=r@pair@r.T
                                    b=exchange(a)
                                    c1=exchange(K@a+a@K.T)-K@b-b@K.T
                                    r=turn(time-s)
                                    b=r@b@r.T
                                    c1=r@c1@r.T
                                    for k in range(l+1,3):
                                        b=left[k]@b@right[k].T
                                        c1=left[k]@c1@right[k].T
                                    rot+=weight*time*np.vdot(b,obs[:,None]*c1).real
                            pair=left[l]@pair@right[l].T
                        test=before[2]-before[1]
                        diff=abs(direct-before[0]-rot-test)
                        assert diff<2e-11
                        yield n,h,beta,j,ix,mass,score,thermal,sw,err,direct,before[0],rot,test,diff,np.abs(np.diff(before)).sum()

def smoothing():
    yield ("A","N","max","sum","over_A","ratio_err","envelope","width")
    for N in (256,1024,4096,16384):
        n=np.arange(1.,N+1)
        eta=1/(n*(1+np.log(n))**1.25)
        for A in (1,2,4,8,16,64,256,1024,4096,16384):
            signal=np.minimum(1.,A*eta)
            # Remove alternating samples to test a nonmonotone signal.
            signal[1::2]*=.25
            raw=np.maximum(eta,signal)
            major=np.maximum.accumulate(raw[::-1])[::-1]
            smoothed=2*np.cumsum(n*major)/(n*(n+1))
            err=max(smoothed[:-1]/smoothed[1:]-(n[1:]+1)/(n[1:]-1))
            assert err<1e-12 and all(smoothed>=major-1e-12)
            assert sum(smoothed)<=2*sum(major)+1e-10
            yield A,N,max(smoothed),sum(smoothed),sum(smoothed)/A,err,sum(major),A*eta[-1]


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
    for label, check in (("gaps",gaps),("grids",grids),("swap",swap),("smoothing",smoothing)):
        report(label, check(), a.save)
