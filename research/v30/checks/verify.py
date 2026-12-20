"""Finite magnetic and joint differential tests for research note 30. Python, NumPy and SciPy."""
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


def groups(n,L,cut):
    ell = 1
    while ell<L:
        for ia in range(0,n,ell):
            for ib in (ia+2*ell,ia+3*ell):
                if ib>=n or ib//(2*ell)-ia//(2*ell)>1:
                    continue
                def pieces(k):
                    t = np.arange(k,min(n,k+ell))
                    return [a for a in (t[t<cut],t[t>=cut]) if len(a)>0]
                for A in pieces(ia):
                    for B in pieces(ib):
                        yield ell,A,B
        ell*=2


def pieces(n,L,cut,threshold):
    z = zlist(n)
    for ell,A,B in groups(n,L,cut):
        exact = sum(z[i]*z[j]/(j-i)**2.5 for i in A for j in B)
        cap = threshold*ell**(-1.5)
        clipped = np.clip(exact,-cap,cap)
        yield ell,A,B,exact,clipped


def rectangles():
    yield ("n","L","cut","patterns","parts","clipped_fraction","ratio","velocity_ratio","rebuild")
    for n in (5,7,8,10,12,14,16):
        z = zlist(n)
        for L in (2,4,8,16):
            ref = sum(z[i]*z[j]/(j-i)**2.5 for i in range(n)
                      for j in range(i+2,n) if j//L-i//L<=1)
            for cut in (1,n//2,n-1):
                seen = np.zeros((n,n),int)
                changed = np.zeros(1<<n,bool)
                total = np.zeros(1<<n)
                ratio = speed = count = 0
                M = .28
                for ell,A,B,H,Hc in pieces(n,L,cut,M):
                    count += 1
                    seen[np.ix_(A,B)] += 1
                    total += H
                    def peak(Y):
                        return np.maximum(abs(np.cumsum(Y,axis=0)).max(0),
                                          abs(np.cumsum(Y[::-1],axis=0)).max(0))
                    m1,m2 = peak(z[A]),peak(z[B])
                    ratio = max(ratio,(abs(H)*ell**2.5/(m1*m2)).max())
                    assert np.all((H==Hc)|(m1**2>=M*ell)|(m2**2>=M*ell))
                    speed = max(speed,ell*max(abs(Hc))/np.sqrt(M))
                    changed |= H!=Hc
                for i in range(n):
                    for j in range(n):
                        assert seen[i,j]==int(j-i>=2 and j//L-i//L<=1)
                err = np.max(abs(total-ref))
                assert err<1.e-12 and max(ratio,speed)<1+1.e-12
                yield n,L,cut,1<<n,count,changed.mean(),ratio,speed,err


def generators(n,h,cut,M):
    H = chain(n,h)
    z = zlist(n)
    S = H-np.diag(sum(z[i]*z[j]/(j-i)**2.5 for i in range(cut) for j in range(cut,n)))
    Hc,Sc = H.copy(),S.copy()
    for ell,A,B,V,Vc in pieces(n,8,cut,M):
        Hc += np.diag(Vc-V)
        if A[-1]>=cut or B[0]<cut:
            Sc += np.diag(Vc-V)
    return H,S,Hc,Sc


def boundary():
    yield ("n","h","t","cap","duhamel_error","duhamel_bound","pullback","gain_rate",
           "fd_error","residual_part","energy_part","split_error")
    for n in (4,5,6,7):
        z = n//2
        # One extra copy per index provides full row rank and an exact thermal weight.
        for h in (.47,1.16):
            for cap in (.037,.12,.33):
                H,S,Hc,Sc = generators(n,h,z,cap)
                val,U = np.linalg.eigh(H)
                beta = .82
                amp = np.exp(-beta*val/2)
                A = (U*(amp/np.linalg.norm(amp)))@adj(U)
                signs = zlist(n)
                Q = np.diag(signs[-2]*signs[-1])
                HR = chain(n-z,h)
                def row(B):
                    return B.reshape(2**z,2**(n-z),-1).transpose(1,0,2).reshape(len(HR),-1)
                def K(B):
                    Y = row(B)
                    eig,P = np.linalg.eigh(Y@adj(Y))
                    assert eig.min()>1.e-13
                    return (P*np.log(eig))@adj(P)+beta*HR
                def obj(B):
                    Y = row(B)
                    return np.vdot(Y,K(B)@Y).real
                def pairing(B,dB):
                    return 2*np.vdot(K(B)@row(B),row(dB)).real
                for t in (.23,.76,1.54):
                    R = adj(rot(S,t))@rot(H,t)
                    Rc = adj(rot(Sc,t))@rot(Hc,t)
                    error = np.linalg.norm((R-Rc)@A)
                    bound = t*(norm(Hc-H)+norm(Sc-S))
                    pull = R@Q@A-Q@R@A
                    ep = 2*beta*(np.vdot(HR@row(R@A),row(1j*Q@R@A))
                                 -np.vdot(HR@row(A),row(1j*Q@A))).real
                    res = pairing(R@A,1j*pull)
                    full = pairing(R@A,1j*R@Q@A)-pairing(A,1j*Q@A)
                    split_err = abs(full-ep-res)
                    step = 4.e-6
                    def fun(w):
                        C = np.exp(1j*w*np.diag(Q))[:,None]*A
                        return obj(R@C)-obj(C)
                    fd = abs((fun(step)-fun(-step))/(2*step)-full)
                    assert split_err<1.e-11 and fd<2.e-8 and error<=bound+1.e-11
                    yield n,h,t,cap,error,bound,np.linalg.norm(pull),full,fd,res,ep,split_err


def joint():
    yield ("n","h","seed","time","D","ordering","taylor_ratio","cross_error",
           "exact","deleted","filter","interference","fd_error")
    for n in (3,4):
        for h in (.38,1.28):
            for seed in (2,13,91):
                p,H0,V,H,X = data(n,seed,h,.7)
                # Include one exterior Ising term. Leave other terms in H-V.
                zz = np.diag([1.,-1.])
                V += np.kron(np.eye(2**(n-1)),np.kron(zz,np.kron(zz,np.eye(2))))
                C = X@H-H@X
                C2 = X@C-C@X
                eig,U = np.linalg.eigh(X)
                for time in (-.66,.27):
                    state = rot(H,time)@p
                    W = rot(H0,.81)
                    for D in (1.7,4.,13.,41.):
                        f = np.exp(-.5*(eig/D)**2)
                        F = (U*f)@adj(U)
                        Fp = (U*(-eig/D*f))@adj(U)
                        x,b = F@state,Fp@state
                        d = 1j*V@x
                        delta = 1j*(F@H-H@F)@state
                        combined = d+delta
                        alt = 1j*(F@V+F@(H-V)-(H-V)@F)@state
                        err = np.linalg.norm(combined-alt)
                        ratio = np.linalg.norm(delta-1j*C@b/D)/(norm(C2)/(2*D**2))
                        # Common discrete autocorrelation, on two different vectors.
                        m = 32
                        u = np.arange(m)
                        label = np.rint(eig/.43).astype(int)
                        g = np.exp(-.5*(np.minimum(u,m-u)/3)**2)
                        g /= np.linalg.norm(g)
                        def pair(T):
                            a = U@((adj(U)@x)[:,None]*T)
                            c = U@((adj(U)@b)[:,None]*T)
                            return np.vstack([a,1j*V@a+1j*C@c/D])
                        windows = pair(g[(u[None,:]-label[:,None])%m])
                        phases = pair(np.exp(-2j*np.pi*label[:,None]*u[None,:]/m)*
                                      np.fft.fft(g)[None,:]/np.sqrt(m))
                        cross = norm(windows@adj(windows)-phases@adj(phases))
                        cuts = [(i,keep(chain(n-i,h),n-i,1)) for i in (1,2)]
                        Y = sum(adj(W)@vector_log(W@x,i,.7,G)-vector_log(x,i,.7,G)
                                for i,G in cuts)/2
                        rate = lambda y: 2*np.vdot(Y,y).real
                        def gain(t):
                            a = x+t*combined
                            return sum(entropy_diff(W@a,i,.7,G)-entropy_diff(a,i,.7,G)
                                       for i,G in cuts)/2
                        eps = 3.e-6
                        fd = abs((gain(eps)-gain(-eps))/(2*eps)-rate(combined))
                        assert err<1.e-12 and cross<1.e-12 and ratio<1+1.e-11 and fd<1.e-7
                        yield (n,h,seed,time,D,err,ratio,cross,rate(combined),rate(d),
                               rate(delta),2*np.vdot(d,delta).real,fd)


def powers():
    from fractions import Fraction as Q
    from math import comb
    # Integer Lagrange weights for nodes (500+j)/500 at zero.
    nodes = list(range(500,1001))
    coeff = [(-1)**j*comb(1000,500+j)*comb(499+j,j) for j in range(501)]
    w = coeff[:]
    for t in range(501):
        assert sum(w)==int(t==0)
        w = [u*v for u,v in zip(w,nodes)]
    print("Exact interpolation orders 0 through 500 verified")
    yield ("iteration","a","lower","nu","v","eps","m","r","physical",
           "local_margin","joint_margin","gain_margin","far_margin","step_ratio")
    a = Q(51,100)
    root = (np.sqrt(17)-1)/8
    for iteration in range(26):
        F = (1+2*a)/(3+4*a)
        nu = (F+a)/2
        v = (F+min(nu,Q(41,100)))/2
        e = min(v-Q(39,100),(3+4*a)*v-(1+2*a))/200
        m = 2*v-e
        r = 2-4*v+3*e
        P = 1-r
        assert 0<e and Q(39,100)<F<v<nu<a and v<Q(41,100)
        assert Q(78,100)<m<Q(82,100) and Q(36,100)<r<Q(45,100)
        assert 4*F**2+F>1 and (a-F)>0 and Q(9,4)*r < 1+a*r
        gaps = (v-m/2,2*m-1-P,P-a*r-m+v,v-P/2)
        assert min(gaps)>0 and gaps[0]==e/2 and gaps[1]==e
        assert min(2*m-Q(3,2),Q(3,2)*m-1,v-Q(3,16),m+Q(1,4)-1,
                   v-a/4,v+Q(3,8)-Q(9,16),Q(8,10)-P)>0
        ratio = (float(nu)-root)/(float(a)-root)
        assert .49<ratio<.551
        yield tuple(map(float,(iteration,a,F,nu,v,e,m,r,3*nu/(1+3*nu),*gaps,ratio)))
        a = Q(-(-nu*10**25//1),10**25)



def signed_derivatives():
    """Compare (53) with the two-cut entropy derivatives at the two spectral ends."""
    from scipy.integrate import quad
    def bump(t):
        return np.exp(-1/(1-16*t*t)) if abs(t)<.25 else 0.
    def corr(t):
        return quad(lambda x: bump(x+t)*bump(x),-.25,.25,
                    epsabs=1.e-14,epsrel=1.e-12)[0]
    scale = corr(0.)
    residuals,signs = [],[]
    for h in (2.2,3.1,4.7):
        H = chain(3,h)
        S = keep(H,3,1)
        V = H-S
        e,U = np.linalg.eigh(S)
        assert min(np.diff(e))>1.e-8
        X = chain(1,1.)
        X1 = np.kron(X,np.eye(4))
        X3 = np.kron(np.eye(4),X)
        H23 = np.kron(np.eye(2),chain(2,h))
        for beta in (.065,.17):
            labels = beta*e+logsumexp(-beta*e)
            D = 24*max(labels)
            f = np.array([corr(t/D)/scale for t in labels])
            assert min(f)>0 and max(np.diff(f))<0
            F = (U*f)@U.T
            for i in (0,7):
                psi = U[:,i]
                m = psi@X3@psi
                K = (np.arctanh(m)*(X1+X3)+beta*(H23+h*X3))/2
                a = (psi@K@U)*(U.T@V@psi)
                limit = 2*f[i]**3*((f-f[i])@a**2)
                assert limit<0 if i==0 else limit>0
                signs.append(limit)
                A = F@psi
                d = 1j*V@A
                b = 1j*(F@H-H@F)@psi
                def mean(x):
                    w = np.vdot(x,x).real
                    cost = 0.
                    for z in (1,2):
                        P = x.reshape(2**z,-1).T
                        rho = P@adj(P)
                        weights = np.linalg.eigvalsh(rho)
                        good = weights[weights>1.e-13]
                        cost += good@np.log(good/w)+beta*tr(chain(3-z,h)@rho)
                    return cost/2
                for t in (.13,.42,1.23,3.71):
                    W = rot(S,t)
                    def gain(x): return mean(W@x)-mean(x)
                    kernel = a*np.sin((e-e[i])*t)
                    paired = [(d,-2*f[i]**2*kernel.sum()),(b,-2*f[i]*((f-f[i])@kernel))]
                    for y,target in paired:
                        eps = 2.e-5
                        fd = (gain(A+eps*y)-gain(A-eps*y))/(2*eps)
                        residuals.append(abs(fd-target))
    print("Two-cut spectral limits",len(signs),min(signs),max(signs))
    print("Two-cut directional checks",len(residuals),"max residual",max(residuals))
    assert max(residuals)<2.e-8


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
    for label, check in (("rectangles", rectangles),("boundary", boundary),
                         ("joint", joint),("powers", powers)):
        report(label, check(), a.save)
    signed_derivatives()
