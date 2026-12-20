"""Finite spectral tests for research note 29. Python, NumPy and SciPy."""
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


def action(x, H, t):
    return rot(H, t)@x


def modular():
    yield ("n", "h", "seed", "M", "mass", "weighted_label", "defect",
           "taylor_ratio", "defect_fd", "loss_ratio")
    # Gaussian here tests the even-filter Taylor estimate independently of compact support.
    for n in (3, 4):
        for h in (.41, 1.23):
            for seed in (2, 13, 31):
                p, H0, V, H, X = data(n, seed, h, .7)
                t, U = np.linalg.eigh(X)
                P = abs(adj(U)@p)**2
                cost = P@abs(t)
                C = X@H-H@X
                C2 = X@C-C@X
                eps = 1.e-6
                for M in (2., 8., 32., 128.):
                    f = np.exp(-.5*(t/M)**2)
                    F = (U*f)@adj(U)
                    mass = P@f**2
                    Fp = (U*(-t/M*f))@adj(U)
                    defect = 1j*(F@H-H@F)@p
                    lin = 1j*C@Fp@p/M
                    rat = np.linalg.norm(defect-lin)/(norm(C2)/(2*M**2))
                    bound = norm(C)*np.sqrt(cost/M)/M+norm(C2)/(2*M**2)
                    fd = (F@(action(p,H,eps)-action(p,H,-eps))
                          -action(F@p,H,eps)+action(F@p,H,-eps))/(2*eps)
                    err = np.linalg.norm(fd-defect)
                    loss = (1-mass)*M/cost
                    assert rat <= 1+1.e-8 and err < 1.e-8
                    assert np.linalg.norm(defect) <= bound+1.e-10 and loss <= 1+1.e-9
                    yield n,h,seed,M,mass,cost,np.linalg.norm(defect),rat,err,loss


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


def windows():
    yield ("n", "h", "seed", "width", "time", "ensemble_error", "mass_error",
           "phase_derivative", "slice_derivative", "change", "frozen_error", "fd_error",
           "cross_error","cross_frozen","cross_moving")
    # A periodic discrete translation register gives exact finite ensemble identities.
    d = 32
    beta = .61
    for n in (3, 4):
        for h in (.36, 1.15):
            for seed in (4, 18):
                p, H0, V, H, X = data(n,seed,h,beta)
                e, U = np.linalg.eigh(X)
                idx = np.rint(e/.5).astype(int)
                amp = adj(U)@p
                t = np.arange(d)
                for width in (1, 3, 6):
                    g = np.exp(-.5*(np.minimum(t,d-t)/width)**2)
                    g[np.minimum(t,d-t)>2*width] = 0
                    g /= np.linalg.norm(g)
                    slices = U@(amp[:,None]*g[(t[None,:]-idx[:,None])%d])
                    phases = U@(amp[:,None]*np.exp(-2j*np.pi*idx[:,None]*t[None,:]/d)
                                *np.fft.fft(g)[None,:]/np.sqrt(d))
                    ens = norm(slices@adj(slices)-phases@adj(phases))
                    mass = abs(np.linalg.norm(slices)**2-1)
                    assert ens < 1.e-12 and mass < 1.e-12
                    for u in (.21,1.2):
                        W = rot(H0,u)
                        zlist = (1,2)
                        Hr = [keep(chain(n-z,h),n-z,1) for z in zlist]

                        def paired(A):
                            def one(a):
                                y = sum(adj(W)@vector_log(W@a,z,beta,r)
                                        -vector_log(a,z,beta,r) for z,r in zip(zlist,Hr))/2
                                return 2*np.vdot(y,1j*V@a).real
                            return sum(one(a) for a in A.T)

                        def fixed(A):
                            # Same linearized endpoint fields on both ensembles.
                            total = 0.
                            for z,r in zip(zlist,Hr):
                                for B,T,s in [(slices,A,-1),(W@slices,W@A,1)]:
                                    x = B.reshape(2**z,-1,2,d).transpose(1,0,2,3)
                                    x = x.reshape(2*len(r),-1)
                                    eig,P = np.linalg.eigh(x@adj(x))
                                    K = (P*np.log(np.maximum(eig,1.e-14)))@adj(P)
                                    K += beta*np.kron(r,np.eye(2))
                                    K = np.kron(np.eye(2**z),np.kron(K,np.eye(2)))
                                    tangent = 1j*V@A if s==-1 else W@(1j*V@A)
                                    total += s*np.vdot(K@T,tangent).real
                            return total

                        def gain(t):
                            B = rot(V,t)@phases
                            return sum(entropy_diff(W@a,z,beta,r)-entropy_diff(a,z,beta,r)
                                       for z,r in zip(zlist,Hr) for a in B.T)/2

                        eps = 3.e-6
                        dp, ds = paired(phases), paired(slices)
                        fro = abs(fixed(phases)-fixed(slices))
                        err = abs((gain(eps)-gain(-eps))/(2*eps)-dp)
                        assert fro < 2.e-10 and err < 8.e-8, (fro,err)
                        # Paired ensembles for the leading commutator of the moving filter.
                        f = np.exp(-.5*(e/3)**2)
                        F = (U*f)@adj(U)
                        Fp = (U*(-e/3*f))@adj(U)
                        Z = 1j*(X@H-H@X)
                        A, B = F@slices, Fp@slices
                        C, D = F@phases, Fp@phases
                        cross = norm(B@adj(A)-D@adj(C))
                        K0 = np.zeros_like(W, dtype=complex)
                        for z,r in zip(zlist,Hr):
                            for P,L,sign in ((A,np.eye(len(W)),-1),(W@A,W,1)):
                                mom = P.reshape(2**z,-1,2,d).transpose(1,0,2,3)
                                mom = mom.reshape(2*len(r),-1)
                                ev,S = np.linalg.eigh(mom@adj(mom))
                                K = (S*np.log(np.maximum(ev,1.e-14)))@adj(S)
                                K += beta*np.kron(r,np.eye(2))
                                op = np.kron(np.eye(2**z),np.kron(K,np.eye(2)))
                                K0 += sign*adj(L)@op@L/2
                        frozen = abs(np.vdot(K0@A,Z@B)-np.vdot(K0@C,Z@D))

                        def mixed_pair(a, b):
                            y = sum(adj(W)@vector_log(W@a,z,beta,r)
                                    -vector_log(a,z,beta,r) for z,r in zip(zlist,Hr))/2
                            return np.vdot(y,Z@b)
                        moving = abs(sum(mixed_pair(a,b) for a,b in zip(A.T,B.T))
                                     -sum(mixed_pair(c,d0) for c,d0 in zip(C.T,D.T)))
                        assert max(frozen,cross) < 1.e-12
                        yield (n,h,seed,width,u,ens,mass,dp,ds,abs(dp-ds),fro,err,
                               cross,frozen,moving)


def compact():
    yield ("n","h","time","chi","a","signed_current","integral_error",
           "peak","support","lower_ratio","order_ratio")
    for n in (3,4,5):
        for h in (.51,1.17):
            H = chain(n,h)
            e,U = np.linalg.eigh(H)
            rng = np.random.default_rng(489+n)
            X = rng.normal(size=(len(e),3))+1j*rng.normal(size=(len(e),3))
            rho = X@adj(X)/tr(X@adj(X))
            op = adj(U)@np.diag(1.-2*(np.arange(len(e))%2))@U
            step = .10
            b = np.rint(e/step).astype(int)
            for t in (.0,.67):
                Z = np.exp(1j*e*t)
                R = rho*Z[:,None]*Z.conj()[None,:]
                parts = R.T*op
                r = np.arange(b.min(),b.max())
                C = np.array([parts[np.ix_(b<=k,b>k)].sum().imag for k in r])
                true = tr(1j*R@(op@np.diag(b*step)-np.diag(b*step)@op))
                for chi in (.55,.78):
                    for a in (1.,3.,7.):
                        # Finite convolution of centered uniforms, on the frequency grid.
                        lengths = np.arange(1,10)**(-(1+1/chi)/2)
                        widths = np.rint(a*lengths/(lengths.sum()*step)).astype(int)
                        out = C
                        for w in widths:
                            out = np.convolve(out, np.ones(2*w+1)/(2*w+1))
                        error = abs(-2*out.sum()*step-true)
                        peak = abs(out).max()
                        width = len(out)*step
                        ratio = abs(true)/(2*width*peak)
                        x = np.linspace(-40,40,553)
                        y = np.geomspace(1.e-4,31,44)[:,None]
                        order = abs((1+(x+y)**2)**(chi/2)-(1+x**2)**(chi/2))/y**chi
                        assert order.max() < 1+1.e-10 and ratio <= 1+1.e-10 and error < 1.e-11
                        yield n,h,t,chi,a,true,error,peak,width,ratio,order.max()


def powers():
    from fractions import Fraction as Q
    from math import prod
    nodes = [1+Q(i,60) for i in range(61)]
    weights = [prod(y/(y-x) for y in nodes if y!=x) for x in nodes]
    assert all(sum(w*x**r for w,x in zip(weights,nodes))==int(r==0)
               for r in range(61))
    print("Verified all 61 extrapolation moments exactly")
    yield ("iteration","a","theta","next_lower","v","epsilon","lambda",
           "low_slack","phase_slack","gain_slack","power","ratio")
    # The strengthened iteration is independent of the first 28 real powers.
    a2 = Q(67,100)
    for i in range(28):
        om = 1/(1+2*a2)
        lo = (2-om)/3
        assert lo-Q(1,2)==(a2-Q(1,2))/(3*(1+2*a2))
        nu = (lo+a2)/2
        v2 = (lo+min(nu,Q(55,100)))/2
        e0 = min(v2-Q(1,2),3*v2+om-2)/200
        m = 1-om/2+e0
        assert Q(1,2)<lo<v2<nu<a2 and (nu-Q(1,2))*12 <= 7*(a2-Q(1,2))
        assert Q(9,4)*om<1+a2*om and 1+a2*om+m-(1+v2)<1-om
        margins = (e0/2, 2*v2-1-3*e0/2, v2-Q(1,2),
                   3*v2-Q(3,2)-2*e0, 4*v2-2-7*e0/2, 3*v2+om-2-3*e0/2,
                   2*m-2+om, 2*m-Q(3,2), 3*m/2-1, m+Q(1,4)-1,
                   v2+Q(3,8)-Q(9,16), v2-a2/4)
        assert min(margins)>0
        # Round the next upper exponent upwards to avoid rapid denominator growth.
        a2 = Q(-(-nu*10**28//1),10**28)
        assert nu<=a2 and a2>Q(1,2)
    print("Verified 28 sharpened steps and twelve margins per step exactly")
    rootp = (np.sqrt(7)-1)/3
    a = .668
    for i in range(28):
        theta = 1/(1+a)
        low = 2/(3+theta)
        v = (low+min(a,.569))/2
        eps = ((3+theta)*v-2)/10
        lam = 2*v-eps
        mu = 1+eps
        slack1 = 1.5*lam-1-(1+v-lam+1/20)
        slack2 = 1.5*lam-1-mu/2
        slack3 = 1.5*lam-2+(1+v-mu)*theta
        ratio = (v-rootp)/(a-rootp)
        assert min(slack1,slack2,slack3,2*v-lam,1.5*lam-1-v)>0
        assert 0<ratio<=9/16 and 3*(v-eps)*theta < 1+a*(v-eps)*theta
        yield i,a,theta,low,v,eps,lam,slack1,slack2,slack3,3*v/(1+3*v),ratio
        a = v


def two_times():
    """Check the decomposition of (51) on a separate finite path by quadrature."""
    beta = .57
    seed = 7
    n = 3
    p,H0,_,H,X = data(n,seed,.83,beta)
    x,Q = np.linalg.eigh(X)
    filt = lambda m: (Q*np.exp(-.5*(x/m)**2))@adj(Q)
    F, D = filt(4.1), filt(1.9)
    # Use an arbitrary fixed entropy/energy baseline on the rows. It contributes
    # its true current on both sides. The test isolates the time decomposition.
    cuts = [(z,keep(chain(n-z,.83),n-z,1)) for z in (1,2)]
    value = lambda a: sum(entropy_diff(a,z,beta,r) for z,r in cuts)/2
    grad = lambda a: sum(vector_log(a,z,beta,r) for z,r in cuts)/2
    T,S = 1.29,1.73
    times = (1.,T,S)
    for sign in (-1,1):
        full = 1j*sign*H
        short = 1j*sign*H0
        p0 = rot(H,sign*.23)@p
        q0 = F@p0
        r0 = D@p0
        eps = 2.e-6
        nodes,w = np.polynomial.legendre.leggauss(160)
        powers = {u:[(b/2,rot(H0,sign*u*(a+1)/2)) for a,b in zip(nodes,w)]
                  for u in times}
        def avg(a,u):
            return sum(b*value(A@a) for b,A in powers[u])-value(a)
        def potential(a):
            return value(a)+avg(a,1.)+avg(F@a,T)-avg(F@a,1.)+avg(D@a,S)-avg(D@a,T)
        def end(a,u):
            return (value(rot(H0,sign*u)@a)-value(a))/u
        def extra(a,da,u):
            y = sum(b*(adj(A)@grad(A@a)) for b,A in powers[u])-grad(a)
            return 2*np.vdot(y,da).real
        def residual(a,da,db):
            return (extra(p0,a,1.)+extra(q0,da,T)-extra(q0,da,1.)
                    +extra(r0,db,S)-extra(r0,db,T))
        jdiff = 2*np.vdot(grad(p0),(full-short)@p0).real
        endpoints = end(p0,1.)-end(q0,1.)+end(q0,T)-end(r0,T)+end(r0,S)
        outside = residual((full-short)@p0,(full-short)@q0,(full-short)@r0)
        defects = residual(np.zeros_like(p0),F@full@p0-full@q0,D@full@p0-full@r0)
        combined = jdiff+endpoints+outside+defects
        plus = potential(rot(H,sign*eps)@p0)
        minus = potential(rot(H,-sign*eps)@p0)
        error = abs((plus-minus)/(2*eps)-combined)
        print("Two intervals",sign,"error",error,"filter part",defects)
        assert error < 1.e-7 and abs(defects)>1.e-5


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
    for label, check in (("modular", modular), ("windows", windows),
                         ("compact", compact), ("powers", powers)):
        report(label, check(), a.save)
    two_times()
