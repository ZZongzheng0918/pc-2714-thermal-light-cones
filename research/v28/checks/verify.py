"""Finite spectral tests for research note 28. Python, NumPy and SciPy."""
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import argparse
import csv
from pathlib import Path
import numpy as np
from scipy.special import logsumexp, ndtr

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


def logm(A):
    e, U = np.linalg.eigh(A)
    assert e.min() > 0
    return (U*np.log(e))@adj(U)


def sample(n, h, seed, flat):
    rng = np.random.default_rng(seed)
    N = 2**(n+1)
    psi = rng.normal(size=(N, 3))+1j*rng.normal(size=(N, 3))
    R = psi@adj(psi)
    return (1-flat)*R/tr(R)+flat*np.eye(N)/N


def row(A, z):
    return A.reshape(2**z, -1, 2**z, A.shape[1]//2**z).trace(axis1=0, axis2=2)


def keep(H, n, L):
    v = np.arange(1 << n)
    z = [1.-2*((v >> (n-i-1)) & 1) for i in range(n)]
    D = np.zeros(len(v))
    for j in range(n):
        for i in range(j):
            if j//L-i//L >= 2:
                D += z[i]*z[j]/(j-i)**2.5
    return H-np.diag(D)


def field(A, z, HR, beta):
    # Here and below the final two-dimensional register is passive.
    S = row(A, z)
    d = len(HR)
    re = S.reshape(d, 2, d, 2).trace(axis1=0, axis2=2)
    D = logm(S)-np.kron(np.eye(d), logm(re))+beta*np.kron(HR, np.eye(2))
    Z = logsumexp(-beta*np.linalg.eigvalsh(HR))
    return np.kron(np.eye(2**z), D), tr(S@D)+Z


def comm(rho, K, H):
    return tr(1j*rho@(K@H-H@K))


def correction():
    yield ("n", "cut", "h", "flat", "s", "drift", "arc_error", "fd_error",
           "integral_error", "gradient_ratio", "phase_residual", "left_error", "right_error")
    nodes, weights = np.polynomial.legendre.leggauss(36)
    for n, z, L in [(4, 2, 1), (5, 2, 2), (5, 3, 1)]:
        for h in (.35, 1.2):
            beta = .73
            H = chain(n, h)
            H0 = np.kron(keep(H, n, L), np.eye(2))
            H = np.kron(H, np.eye(2))
            T = chain(n-z, h)
            T0 = keep(T, n-z, L)
            for flat in (1.e-4, .13):
                R = sample(n, h, n*70+z, flat)
                K, _ = field(R, z, T, beta)
                K0, D = field(R, z, T0, beta)
                j, j0 = comm(R, K, H), comm(R, K0, H0)

                def at(u):
                    U = rot(H0, u)
                    Rt = U@R@adj(U)
                    Kt, Dt = field(Rt, z, T0, beta)
                    dK = adj(U)@Kt@U-K0
                    err = comm(R, dK, H0)-comm(Rt, Kt, H0)+j0
                    ratio = np.sqrt(tr(R@dK@dK)/((1+abs(u))*(1+D+Dt)))
                    return Dt-D, dK, abs(err), ratio

                for s in (.31, 1.37, 2.15):
                    G, B, err, rat = at(s)
                    U = rot(H0, s)

                    def gain(x):
                        W = rot(H, x)
                        X = W@R@adj(W)
                        return field(U@X@adj(U), z, T0, beta)[1]-field(X, z, T0, beta)[1]

                    eps = 2.e-6
                    ed = abs((gain(eps)-gain(-eps))/(2*eps)-comm(R, B, H))
                    avg = sum(w*at((x+1)*s/2)[1]/2 for w, x in zip(weights, nodes))
                    drift = j+comm(R, avg, H)
                    ei = abs(drift-G/s-(j-j0)-comm(R, avg, H-H0))
                    assert err < 1.e-10 and ed < 2.e-7 and ei < 5.e-6, (err, ed, ei)
                    # The inverse strip bracket at imaginary parameter i*w.
                    # All left indices are column indices in the rectangular frame.
                    Bstate = U@R@adj(U)
                    re = row(R, n)
                    lg = -beta*np.kron(T0, np.eye(2))+np.kron(np.eye(len(T0)), logm(re))
                    def lift(X):
                        return np.kron(np.eye(2**z), X)
                    def wave(w):
                        X = lift(rot(lg, w)@rot(logm(row(Bstate, z)), -w))
                        Y = lift(rot(lg, -w))@adj(U)@X@U
                        return X, Y, lift(rot(logm(row(R, z)), -w))
                    w = 1.17
                    X, Y, Z = wave(w)
                    Bfirst = X@Bstate@adj(X)
                    Bback = adj(U)@Bfirst@U
                    Bend = Y@R@adj(Y)
                    left = keep(chain(z, h), z, L)
                    split = np.kron(left, np.eye(2**(n-z+1)))+lift(np.kron(T0, np.eye(2)))
                    lgE = np.kron(np.eye(2**n), logm(re))
                    cross = H0-split
                    res = abs(tr((beta*H0-lgE)@(Bend-R))
                              -beta*tr(cross@(Bfirst-Bstate+Bend-Bback)))
                    # Check the pulled-back derivative with independent row and column weights.
                    _, yp, zp = wave(eps)
                    _, ym, zm = wave(-eps)
                    diff = (yp-zp-ym+zm)/(2j*eps)+B
                    mask = np.arange(2**n)
                    spin = [1.-2*((mask >> (n-i-1)) & 1) for i in range(n)]
                    eleft, eright = [np.sqrt(abs(tr(R@adj(diff)@np.diag(
                        np.repeat(sum(group)**2/len(group), 2))@diff)))
                                     for group in (spin[:z], spin[z:])]
                    assert res < 2.e-10 and max(eleft, eright) < 2.e-7
                    yield n, z, h, flat, s, drift, err, ed, ei, rat, res, eleft, eright


def thresholds():
    yield ("n", "h", "time", "a", "x", "integral_error", "cdf_error",
           "hard_imag", "smooth_imag", "gap", "mass", "error_ratio", "q_norm", "laplace_ratio")
    for n in (4, 5):
        for h in (.51, 1.11):
            H = chain(n, h)
            e, U = np.linalg.eigh(H)
            e = np.repeat(e, 2)
            U = np.kron(U, np.eye(2))
            R = adj(U)@sample(n, h, n, .09)@U
            step = .07
            bins = np.floor(e/step)
            b = bins*step
            labels = np.unique(b)
            for t in (.0, .73, 2.9):
                W = np.exp(1j*e*t)
                rho = R*W[:, None]*W.conj()[None, :]
                tau = (U@(rho*(bins[:, None] == bins[None, :]))@adj(U)
                       +np.kron(np.eye(2**n)/2**n, row(U@rho@adj(U), n)))/2
                K = sum(field(tau, z, chain(n-z, h), .52)[0] for z in (1, 2, 3))/3
                A = adj(U)@K@U
                L = norm(A)
                M = rho.T*A
                basis = (labels[:, None] == b).astype(float)
                p = basis@rho.diagonal().real
                bank = basis@M@basis.T
                op = bank/np.sqrt(np.outer(p, p))
                Q = 1j*(labels[None, :]-labels[:, None])*op
                speed = norm(Q)
                assert np.allclose(Q, adj(Q))

                def hard(x):
                    return M[np.ix_(b < x, b >= x)].sum()

                C = np.array([hard(u) for u in labels[1:]])
                err = abs(-2*C.imag@np.diff(labels)-comm(rho, A, np.diag(b)))
                assert err < 2.e-10
                for a in (.05, .48):
                    for x in (labels[3], -.05, .18, 1.32):
                        F = ndtr((b-x)/a)
                        soft = C.imag@np.diff(ndtr((labels-x)/a))
                        err2 = abs(-2*soft-comm(rho, A, np.diag(F)))
                        test = ((1-F[:, None])*(F[None, :]-F[:, None])*M).sum()
                        gap = abs(test-hard(x))
                        mass = rho.diagonal().real[abs(b-x) <= 2*a].sum()
                        ratio = gap/(3*L*(np.sqrt(mass)+np.exp(-2)))
                        assert ratio <= 1.000001 and err2 < 2.e-10
                        j = labels.searchsorted(x)
                        mid = (labels[j-1]+labels[j])/2
                        d = abs(labels-mid)
                        minus = (labels < mid) & (d <= 2*a)
                        plus = (labels > mid) & (d <= 2*a)
                        bound = .5*speed*np.sqrt((p[minus]/d[minus]).sum()*(p[plus]/d[plus]).sum())
                        close = abs(bank[np.ix_(minus, plus)].sum())
                        assert close <= bound+1.e-11
                        yield (n, h, t, a, x, err, err2, hard(x).imag, soft, gap, mass,
                               ratio, speed, close/bound if bound > 0 else 0)


def rectangles():
    yield ("sites", "L", "blocks", "patterns", "max_ratio", "max_omitted", "max_Q")
    for L in (1, 2, 3, 4):
        for k in range(3, min(8, 16//L)+1):
            n = k*L
            Z = 1.-2*((np.arange(2**n)[:, None] >> np.arange(n)) & 1)
            S = Z.reshape(-1, k, L)
            M = np.maximum(abs(S.cumsum(2)).max(2), abs(S[:, :, ::-1].cumsum(2)).max(2))
            Q = (M**2).sum(1)/L
            V = sum(Z[:, i]*Z[:, j]/(j-i)**2.5
                    for j in range(n) for i in range(j) if j//L-i//L >= 2)
            ratio = (abs(V)*L**1.5/Q).max()
            assert ratio < 2
            yield n, L, k, len(V), ratio, abs(V).max(), Q.max()


def spatial():
    yield ("seed", "W", "l", "max_translate_ratio", "max_gradient_ratio")
    for seed in (41, 57, 61):
        rng = np.random.default_rng(seed)
        x = np.arange(-40, 41)[:, None]
        y = rng.integers(-240, 241, 60)
        w = rng.uniform(.02, 1, 60)
        for W in (8, 21, 50):
            def phi(t):
                return np.exp(-abs(t)/W)/(2*W)
            def cdf(t):
                return .5+.5*np.sign(t)*(-np.expm1(-abs(t)/W))
            M = phi(x-y)@w
            for l in (1, W//2, W, 3*W):
                e = rng.integers(-l, l+1, 60)
                diff = (cdf(x+l-y)-cdf(x-l-y))@w
                ratio = (diff/(2*l*np.exp(l/W)*M)).max()
                grad = (abs(phi(x-y-e)@w-M)/(np.expm1(l/W)*M)).max()
                assert max(ratio, grad) <= 1+1.e-10
                yield seed, W, l, ratio, grad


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
    for label, check in (("correction", correction), ("thresholds", thresholds),
                         ("rectangles", rectangles), ("spatial", spatial)):
        report(label, check(), a.save)
