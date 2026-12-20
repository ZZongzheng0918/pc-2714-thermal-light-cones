"""Finite spectral tests for research note 27. Python, NumPy and SciPy."""
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import argparse
import csv
from pathlib import Path
import numpy as np
from scipy.special import logsumexp, gammaln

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


def periodic(n, h):
    size = 1 << n
    H = chain(n, h, True)
    v = np.arange(size)
    perm = (2*v) % size + (v >> (n-1))
    T = np.eye(size)[perm]
    assert norm(H@T-T@H) < 1e-11
    powers = [np.eye(size)]
    for j in range(1, n):
        powers.append(powers[-1][perm])
    blocks = []
    for k in range(n):
        P = sum(np.exp(-2j*np.pi*k*j/n)*x for j, x in enumerate(powers))/n
        b, U = np.linalg.eigh(P)
        L = U[:, b > .5]
        e, V = np.linalg.eigh(adj(L)@H@L)
        Q = L@V
        assert norm(T@Q-Q*np.exp(2j*np.pi*k/n)) < 1e-10
        blocks.append((e, Q))
    return H, perm, blocks


def operators(a, h, r, t):
    F = rot(chain(2*a, h), t)
    B = np.kron(rot(chain(a+r, h), t), np.eye(1 << (a-r)))
    H0 = np.kron(np.eye(1 << a), chain(a, h))
    HA = np.kron(chain(a, h), np.eye(1 << a))
    C = (np.kron(np.eye(1 << a), rot(chain(a, h), -t))
         @np.kron(np.eye(1 << a), np.kron(rot(chain(r, h), t), np.eye(1 << (a-r))))
         @adj(B)@F)
    return (F@HA@adj(F)-B@HA@adj(B))/r, C, adj(C)@H0@C-H0


def shell():
    yield ("n", "field", "r", "time", "beta", "width", "lambda", "momentum_error",
           "ring_pressure", "shell_pressure", "weighted_log_dimension_error", "double_comm",
           "max_tail_fraction", "order", "power_error", "power_bound", "markov_slack",
           "energy_mixing", "slope")
    for n, a in ((5, 2), (6, 2), (7, 3), (8, 3)):
        for h in (.25, .8, 1.):
            H, perm, blocks = periodic(n, h)
            for r in range(1, a):
                for t in (r/8, -r/2):
                    X = np.kron(operators(a, h, r, t)[0], np.eye(1 << (n-2*a)))
                    K = np.zeros_like(X)
                    term = X
                    for _ in range(n):
                        K += term
                        term = term[np.ix_(perm, perm)]
                    c = H@K-K@H
                    double = norm(H@c-c@H)
                    vals = np.concatenate([e for e, _ in blocks])
                    data = [(e, adj(Q)@X@Q) for e, Q in blocks]
                    err = max(norm(adj(Q)@K@Q-n*x) for (_, Q), (_, x) in zip(blocks, data))
                    assert err < 1e-10
                    for b in (.56, 1.35):
                        logZ = logsumexp(-b*vals)
                        slope = sum(np.exp(-b*e-logZ)@np.diag(x).real for e, x in data)*n
                        for w in (.13, 1.1):
                            J = int(np.ceil(abs(vals).max()/w))+3
                            star = J*w
                            eig, weights = [], []
                            for e, x in data:
                                counts = np.zeros(len(e))
                                for j in range(-J, J+1):
                                    mask = (e >= (j-2)*w) & (e < (j+2)*w)
                                    counts += mask
                                    if mask.any():
                                        d = np.ceil(np.exp(b*(star-j*w)))
                                        eig.extend(np.linalg.eigvalsh(x[np.ix_(mask, mask)]))
                                        weights.extend([np.log(d)]*int(mask.sum()))
                                assert (counts == 4).all()
                            eig = np.array(eig)
                            ld = logsumexp(weights)
                            wh = np.array(weights)-ld
                            cost = ld-b*star-logZ
                            assert np.log(4)-2*b*w-1e-9 <= cost <= np.log(8)+2*b*w+1e-9
                            for lam in (.12, .38):
                                result = logsumexp(np.linalg.eigvalsh(-b*H+lam*K))-logZ
                                y = lam*n*eig
                                psi = logsumexp(wh+y)
                                assert psi <= result+4*b*w+np.log(2*n*(2*J+1))+1e-9
                                k = int(np.ceil(8*n+2*abs(y).max()))
                                delta = psi-logsumexp(wh+k*np.log1p(y/k))
                                bound = abs(y).max()**2/k
                                assert -1e-9 <= delta <= bound+1e-9
                                sel = eig >= .5*eig.max()
                                tail = np.exp(logsumexp(wh[sel]))
                                slack = psi-np.log(tail)-lam*n*.5*eig.max()
                                assert slack >= -1e-10
                                yield (n, h, r, t, b, w, lam, err, result, psi, cost,
                                       double, tail, k, delta, bound, slack, norm(c), slope)


def logmat(A):
    x, Q = np.linalg.eigh(A)
    assert x.min() > 0
    return (Q*np.log(x))@adj(Q)


def density(A):
    x, Q = np.linalg.eigh(A)
    return (Q*np.exp(x-logsumexp(x)))@adj(Q), logsumexp(x)


def entropy(A):
    return -tr(A@logmat(A))


def marginal(A, z):
    k = 1 << z
    d = len(A)//k
    return A.reshape(k, d, k, d).trace(axis1=0, axis2=2)


def saddle():
    yield ("field", "time", "beta", "memory", "lambda", "iterations", "residual",
           "variational_error", "saddle_value", "memory_pinch", "block_error")
    rng = np.random.default_rng(272727)
    # Two overlapping cuts of four spins each in a five-site interval.
    for h in (.25, .8):
        for t in (.125, -.5):
            for b in (.31, .9):
                for d in (2, 3):
                    H = np.kron(chain(5, h), np.eye(d))
                    logref = -b*H-logsumexp(-b*np.linalg.eigvalsh(H))*np.eye(len(H))
                    _, c, w = operators(2, h, 1, t)
                    def emb(Y, i):
                        return np.kron(np.eye(1 << i), np.kron(Y, np.eye((2 >> i)*d)))
                    C = [emb(c, i) for i in range(2)]
                    W = emb(w, 0)+emb(w, 1)
                    # Positive output fields, not optimized over the outer supremum.
                    Y = []
                    for i in range(2):
                        dim = (8 >> i)*d
                        R = rng.normal(size=(dim, dim))+1j*rng.normal(size=(dim, dim))
                        Y.append(logmat((R@adj(R)+dim*np.eye(dim))/(tr(R@adj(R))+dim**2)))
                    for lam in (.013, .041):
                        fixed = logref+lam*(b*W+sum(adj(c0)@np.kron(np.eye(4 << i), Y[i])@c0
                                                      for i, c0 in enumerate(C)))
                        state = np.eye(len(H))/len(H)
                        for j in range(80):
                            field = fixed-lam*sum(np.kron(np.eye(4 << i), logmat(marginal(state, 2+i)))
                                                  for i in range(2))
                            nxt, value = density(field)
                            residual = np.linalg.norm(nxt-state)
                            state = nxt
                            if residual < 1e-12:
                                break
                        primal = entropy(state)+tr(state@fixed)+lam*sum(entropy(marginal(state, 2+i))
                                                                       for i in range(2))
                        error = abs(primal-value)
                        assert error < 1e-9 and residual < 1e-10
                        def reward(A, gates):
                            return sum(entropy(marginal(A, 2+i))-entropy(marginal(B@A@adj(B), 2+i))
                                       for i, B in enumerate(gates))
                        _, U = np.linalg.eigh(marginal(state, 5))
                        V = np.kron(np.eye(32), U)
                        rotated = adj(V)@state@V
                        pinched = np.zeros_like(rotated)
                        avg = 0.
                        for k in range(d):
                            part = rotated[k::d, k::d]
                            pinched[k::d, k::d] = part
                            avg += tr(part)*reward(part/tr(part), [B[::d, ::d] for B in C])
                        defect = abs(reward(pinched, C)-avg)
                        assert defect < 1e-9
                        yield (h, t, b, d, lam, j+1, residual, error, value,
                               entropy(pinched)-entropy(state), defect)


def exchanges():
    yield ("r", "sites", "beta", "sign", "max_wrong", "single_log_bound",
           "log_event_lower", "lambda", "pressure_per_site_lower",
           "pressure_per_site_upper", "order", "log_derivative_bound")
    for r in (8, 12, 16, 24, 32, 48, 64, 96, 128, 256, 512):
        n = 8*r*r
        residues = np.arange(n) % r
        for b in (.8, 1.35):
            q = 1/(1+np.exp(b))
            eps = n*r*q**r
            assert eps < .5
            rho = -np.log(q)*r/(2*n)
            der = np.log(n*r)+2*r*np.log(q)+np.logaddexp(0, rho*n)
            assert der < np.log(.5)
            k = max(1, int(.2*r/np.log(r)))
            dbound = np.log(2/n)+der+gammaln(k+1)-k*np.log(rho)
            lp = (3*np.log(q)+np.log(1-q))*n/r+np.log1p(-eps)
            for sign in (1, -1):
                # Explicit forced strings. Fill all unforced spins with zero.
                pattern = np.zeros(r, dtype=int)
                pattern[[0, 1, 3 if sign == 1 else 4]] = 1
                bits = pattern[residues] if r <= 32 else None
                miss = 0
                for z in range(r):
                    row = pattern[(np.arange(r)+z) % r]
                    if bits is not None:
                        assert (bits[(z+np.arange(-2*r*r, -r*r)) % n].reshape(r, r) == row).all()
                    marked = np.where(np.roll(row, 3)*np.roll(row, 2))[0]
                    assert len(marked) == 1
                    j = marked[0]
                    miss = max(miss, abs(sign-row[j]+row[(j+1) % r]))
                assert miss == 0
                for lam in (.17, .43):
                    yield (r, n, b, sign, miss, np.log(r)+2*r*np.log(q),
                           lp, sign*lam, lam+lp/n, lam, k, dbound)



def packing():
    """Exact integer masses, exhaustive choices of radii, then greedy disjoint intervals."""
    yield ("r", "ring", "profile", "sites", "total", "active", "kept", "kept_cost",
           "square_sum", "square_over_total", "worst_column_ratio", "min_local_ratio")
    for r in (12, 20, 32, 48, 64):
        n = 8*r*r+1
        z = np.arange(n)
        for ring in (0, 1):
            for profile in range(4):
                if profile == 0:
                    mass = np.where(z == n//2, r//2, 0)
                elif profile == 1:
                    mass = (z % (3*r) == 0).astype(int)
                elif profile == 2:
                    mass = np.zeros(n, dtype=int)
                    for j in range(1, 14):
                        if 2**j < n:
                            mass[2**j] = 1+j*j//10
                else:
                    mass = ((z % (5*r) < r//3) | (z < r//2)).astype(int)
                base = np.pad(mass, r*r, mode="wrap" if ring else "constant")
                c = np.r_[0, base.cumsum()]
                y = z+r*r
                h = np.ones(n)
                for b in range(r, r*r+1):
                    val = (1+c[y+b+1]-c[y-b])/r+r/b
                    np.minimum(h, val, out=h)
                active = np.where(h > 4/r+1e-12)[0]
                radius = np.ceil(4*r/h-1e-11).astype(int)
                order = active[np.argsort(radius[active], kind="stable")]
                owner = np.full(n, -1, dtype=int)
                cohorts = {}
                def sites(i, b):
                    if ring:
                        return np.arange(i-b, i+b+1) % n
                    return np.arange(max(0, i-b), min(n, i+b+1))
                for i in order:
                    b = radius[i]
                    assert r <= b <= r*r
                    span = sites(i, b)
                    used = owner[span]
                    marks = used[used >= 0]
                    if not len(marks):
                        owner[span] = i
                        cohorts[i] = [i]
                    else:
                        cohorts[int(marks[0])].append(i)
                assert sum(map(len, cohorts.values())) == len(active)
                worst, low, paid = 0., np.inf, 0
                for i, group in cohorts.items():
                    b = radius[i]
                    paid_i = mass[sites(i, b)].sum()
                    paid += paid_i
                    low = min(low, paid_i/(r*h[i]))
                    dist = abs(np.array(group)-i)
                    if ring:
                        dist = np.minimum(dist, n-dist)
                    assert (radius[group] >= b).all() and (dist <= 2*radius[group]).all()
                    assert (h[group]*(b+dist) <= 15*r+1e-8).all()
                    worst = max(worst, (h[group]**2).sum()*b/(r*r))
                assert worst <= 900 and low >= .5-1e-9 and paid <= mass.sum()
                ss = (h[active]**2).sum()
                assert ss <= 450*mass.sum()+1e-8
                yield (r, ring, profile, n, mass.sum(), len(active), len(cohorts), paid, ss,
                       ss/mass.sum(), worst, low)



def derivative():
    """Projection orbit, inertia integral and a frozen logarithm on a narrow band."""
    yield ("p", "memory", "noise", "phase", "slack", "rate", "cost", "secant_error",
           "tail_slack", "D0", "frozen_error", "frozen_scale", "interference")
    rng = np.random.default_rng(270010)
    for p in (3, 4):
        for mem in (1, 3):
            d = (1 << p)*mem
            H = np.kron(chain(p, .8), np.eye(mem))
            en, Q = np.linalg.eigh(H)
            # Shift and rescale the active Hamiltonian for the narrow-band test.
            en = (en-en[0])/(en[-1]-en[0])*.003
            H = (Q*en)@adj(Q)
            P = (Q*(en >= .0015))@adj(Q)
            v = rng.normal(size=d)+1j*rng.normal(size=d)
            v /= np.linalg.norm(v)
            pure = np.outer(v, v.conj())
            ident = np.eye(d)
            project = lambda a: marginal(a, 1)
            R = ident/d
            for noise in (1e-2, 1e-5, 1e-8):
                raw = noise*R+(1-noise)*pure
                cost = np.log(d)-entropy(raw)
                A = project(P@raw@P+(ident-P)@raw@(ident-P))
                logref = logmat(project(R))
                delta = 1e-6
                levels = np.floor(en/delta)
                pinched = Q@((adj(Q)@raw@Q)*(levels[:, None] == levels[None, :]))@adj(Q)
                tau = (pinched + np.kron(np.eye(1 << p)/(1 << p), marginal(raw, p)))/2
                logtau = logmat(project(tau))
                for phase in (0., .8, 2., 3.5):
                    def orbit(x):
                        u = ident+np.expm1(1j*x)*P
                        return u@raw@adj(u)
                    state = orbit(phase)
                    now = project(state)
                    X = now-A
                    Z = project(1j*(P@state-state@P))
                    rate = tr(Z@(logmat(now)-logref))
                    def obj(x):
                        out = project(orbit(x))
                        return tr(out@(logmat(out)-logref))
                    step = 1.e-5
                    err = abs((obj(phase+step)-obj(phase-step))/(2*step)-rate)
                    slack = 1024*cost-abs(rate)
                    assert err < 2e-7 and slack >= 0
                    def tail(a):
                        return np.maximum(0, np.linalg.eigvalsh(-X/a-A)).sum()
                    t0 = tail(.5)
                    ts = np.inf
                    for a in (.55, .66, .79, .93, .99, .999999):
                        ts = min(ts, (1/a-1)*t0-tail(a))
                        for u0 in (1.e-5, .001, .02):
                            eig, basis = np.linalg.eigh(A+u0*np.eye(len(A)))
                            inv = (basis*eig**(-.5))@adj(basis)
                            left = np.count_nonzero(np.linalg.eigvalsh(inv@X@inv) < -a)
                            right = np.count_nonzero(np.linalg.eigvalsh(-X/a-A) > u0)
                            assert left == right
                    assert ts >= -1.e-10
                    U = (Q*np.exp(1j*phase*en))@adj(Q)
                    current = U@raw@adj(U)
                    dot = project(1j*(H@current-current@H))
                    D0 = tr(current@(logmat(current)-logmat(tau)))
                    approx = abs(tr(dot@(logmat(project(current))-logtau)))
                    scale = (.003+delta)*(np.log(2*(2+np.ceil(.003/delta)))+4*delta*(p+1))+delta*(p+1)
                    assert approx <= 1024*scale
                    coh = norm(project(current)@logtau-logtau@project(current))
                    yield (p, mem, noise, phase, slack, rate, cost, err, ts,
                           D0, approx, scale, coh)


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
    for label, check in (("shell", shell), ("saddle", saddle), ("exchange", exchanges),
                         ("packing", packing), ("derivative", derivative)):
        report(label, check(), a.save)
