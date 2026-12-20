"""Finite tests for the fixed-width and detection arguments. Python 3, NumPy."""
import argparse
import csv
import os
from pathlib import Path

for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
fields = (.25, .55, .8, 1.)
betas = (.31, .56, .8, 1.1, 1.35)


def chain(n, h):
    idx = np.arange(1 << n)
    flips = [idx ^ (1 << i) for i in range(n)]
    z = [1. - 2*((idx >> i) & 1) for i in range(n)]
    H = np.diag(sum((z[i]*z[j]/(j-i)**2.5 for j in range(n) for i in range(j)),
                    np.zeros(len(idx))))
    for flip in flips:
        H[idx, flip] = h
    return (*np.linalg.eigh(H), z, flips)


def gibbs(E, b):
    logz = np.logaddexp.reduce(-b*E)
    return np.exp(-b*E-logz), logz


def windows():
    yield ("n", "h", "beta", "var_per_site", "drift_err", "column_err",
           "max_second", "min_good", "mean_bin_mass", "cross_rank",
           "hit_sum", "union_bound", "tilt_err")
    for n in range(5, 10):
        for h in fields:
            e, v, zs, flips = chain(n, h)
            W = sum(2*(v.T @ (z[:, None]*v))**2 + (v.T @ v[f])**2
                    for z, f in zip(zs, flips))/(3*n)
            dx = e[None, :] - e[:, None]
            drift = np.max(abs((W*dx).sum(1) + 4*e/(3*n)))
            col = np.max(abs(W.sum(0)-1))
            second = (W*dx**2).sum(1).max()
            assert max(drift, col) < 1e-10
            assert second <= (8*h*h + (4*sum(k**-2.5 for k in range(1, n)))**2)/3 + 1e-10
            for b in betas:
                p, logz = gibbs(e, b)
                mean = p@e
                var = p@(e-mean)**2
                # Numerical width only. The theorem can require a much larger width.
                left = mean-1
                target = (e >= left) & (e < left+2)
                below = e < left
                assert target.any()
                low = -mean/(3*n)
                high = 4*second/(-4*mean/(3*n))
                good = (W*((dx >= low) & (dx <= high))).sum(1)[e <= mean].min()
                assert high > low and good+1e-10 >= 2*low/high
                hit = target.astype(float)
                for _ in range(4):
                    hit = np.where(target, 1., W@hit)
                total = hit[below].sum()
                bound = 4*target.sum()
                assert total <= bound+1e-10
                q, logq = gibbs(e, .75*b)
                center = q@e
                active = abs(e-center) < 1
                I = .25*b*center-logq+logz
                err = abs(np.log(p[active].sum()/q[active].sum())+I)
                assert err <= .25*b + 1e-10
                yield (n, h, b, var/n, drift, col, second, good, p[target].sum(),
                       target.sum(), total, bound, err)


def adj(x):
    return x.conj().T


def fn(x, f):
    w, u = np.linalg.eigh((x+adj(x))/2)
    return (u*f(w)) @ adj(u)


def norm(x):
    return np.linalg.norm(x, 2)


def tr(x):
    return x.trace().real


def marginal(x, left):
    k = len(x)//left
    return x.reshape(left, k, left, k).trace(axis1=0, axis2=2)


def group(values):
    return [np.flatnonzero(values == i) for i in np.unique(values)]


def tensor_indices(I, B, d):
    return (I[:, None]*d+B).reshape(-1)


def take(x, I):
    return x[np.ix_(I, I)]


def entropy_pair(x, dx):
    logx = fn(x, np.log)
    return -tr(x@logx), -tr(dx@(logx+np.eye(len(x))))


def deficit(x, dx, bins, d):
    value = np.zeros(2)
    for I in bins:
        K = tensor_indices(I, np.arange(d), d)
        H, dH = take(x, K), take(dx, K)
        M, dM = marginal(H, len(I)), marginal(dH, len(I))
        value += np.log(len(I))*np.array([tr(H), tr(dH)])
        value += np.subtract(entropy_pair(M, dM), entropy_pair(H, dH))
    return value


def detector(x, bins, fine, d, E, choices=None):
    # Work in an energy basis on R and an eigenbasis of the memory marginal.
    lam = marginal(x, len(E)).diagonal().real
    groups = group(np.floor(-np.log(lam)))
    theta = np.zeros_like(x.real)
    parts = []
    for I in bins:
        for J in fine:
            J = np.intersect1d(I, J)
            if not len(J):
                continue
            for B in groups:
                K = tensor_indices(J, B, d)
                H = take(x.real, K)
                theta[np.ix_(K, K)] = H
                w, v = np.linalg.eigh(H)
                Y = np.log(w*len(I)*len(B)/lam[B].sum())
                parts.append((K, w, v, Y))
    ymean = sum(w@y for _, w, _, y in parts)
    assert abs(tr(theta)-1) < 1e-10
    # Small shifts exercise rounding and rejection at these dimensions.
    out = []
    for u, shift in choices or ((.71, .05), (.82, .27), (1.05, .52), (1.6, 1.)):
        P = np.zeros_like(theta)
        for K, w, v, Y in parts:
            P[np.ix_(K, K)] = (v*(Y >= u+shift))@v.T
        T = np.zeros((d, d))
        for I in bins:
            K = tensor_indices(I, np.arange(d), d)
            T += marginal(take(P, K), len(I))/len(I)
        G0 = fn(T, lambda z: z <= np.exp(-u))
        G = np.kron(np.eye(len(E)), G0)
        C = G@P@G
        Pi = fn(C, lambda z: z >= .5)
        loss = 1-tr(theta@G)
        cap = max(norm(marginal(take(Pi, tensor_indices(I, np.arange(d), d)),
                                len(I)))/len(I) for I in bins)
        prob = tr(x@Pi)
        assert abs(prob-tr(theta@Pi)) < 1e-9
        assert loss <= np.exp(1-shift)+1e-10
        assert abs(tr(theta@(P-C))) <= 2*np.sqrt(max(0, loss))+1e-7
        assert tr(theta@(C-C@C)) <= 4*loss+1e-9
        assert cap <= 2*np.exp(-u)+1e-9
        assert norm(Pi@Pi-Pi) < 1e-9
        assert norm((np.repeat(E, d)[:, None]-np.repeat(E, d))*Pi) <= 1.2+1e-9
        out.append((u, shift, ymean, tr(theta@P), loss, prob, cap))
    return out


def memory():
    yield ("n", "h", "suffix", "memory", "F", "Fdot", "diff_err", "order",
           "u", "shift", "real_mean", "raw", "removed", "rounded", "cap")
    rng = np.random.default_rng(271425)
    for n in (5, 6, 7):
        for h in fields:
            e, v, _, _ = chain(n, h)
            for d in (2, 5):
                # A flagged purification of a superposition of 8 energy levels.
                # Average its density with a two-sided exponential time law.
                idx = np.argsort(abs(e+.35*n))[:8]
                flags = rng.normal(size=(d, 8))+1j*rng.normal(size=(d, 8))
                flags *= np.geomspace(1., .17, d)[:, None]
                vec = (v[:, idx, None]*flags.T[None, :, :]).transpose(0, 2, 1)
                vec = vec.reshape(-1, 8)
                vec /= np.linalg.norm(vec)
                DE = e[idx, None]-e[None, idx]
                a = .39
                L = 1/(1+(DE/a)**2)
                assert min(np.linalg.eigvalsh(L*(a+1j*DE))) >= -1e-11
                for r in (2, 3, 4):
                    E, V, _, _ = chain(r, h)
                    z = vec.reshape(1 << (n-r), (1 << r)*d, 8)
                    def reduce_state(K):
                        return np.einsum("lij,ljk->ik", z @ K,
                                         z.conj().transpose(0, 2, 1))
                    x0 = reduce_state(L)
                    lam, M = np.linalg.eigh(marginal(x0, len(E)))
                    B = np.kron(V, M)
                    unit = np.eye(len(B))/len(B)
                    def state(t):
                        return .993*adj(B)@reduce_state(L*np.exp(1j*t*DE))@B+.007*unit
                    x = state(0)
                    dx = .993*adj(B)@reduce_state(L*(1j*DE))@B
                    Q = fn(x, lambda t: t**(-.5))
                    order = norm(Q@dx@Q)
                    assert order <= a+1e-8 and abs(tr(x)-1) < 1e-10
                    bins = group(np.floor((E+.16)/3.6))
                    fine = group(np.floor((E+.16)/1.2))
                    F, dF = deficit(x, dx, bins, d)
                    dt = .0001
                    diff = abs((deficit(state(dt), dx, bins, d)[0]-
                                deficit(state(-dt), dx, bins, d)[0])/(2*dt)-dF)
                    assert diff < 2e-7 and 0 <= F <= 2*r*np.log(2)
                    for row in detector(x, bins, fine, d, E):
                        yield (n, h, r, d, F, dF, diff, order, *row)


def dual():
    yield ("rep", "rank", "optimum", "duality_gap", "commutator", "trace",
           "distance", "distance_bound", "order_violation", "slack")
    rng = np.random.default_rng(710121)
    eye = np.eye(32)
    def random_matrix(n):
        return rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
    def gram(n):
        X = random_matrix(n)
        return X@adj(X)/n
    for rep in range(12):
        for r in (1, 2, 4, 6):
            F, D = np.zeros((2, 32, 32), dtype=complex)
            for i in (0, 16):
                Q = np.linalg.qr(random_matrix(8))[0][:, :r]
                F[i:i+16, i:i+16] = np.kron(Q@adj(Q), np.eye(2))
                D[i:i+16, i:i+16] = np.kron(np.eye(8), .6*np.eye(2)+gram(2))
                assert norm(marginal(F[i:i+16, i:i+16], 8)-r*np.eye(2)) < 1e-11
            G = eye-F
            plus = F@gram(32)@F
            sigma = D+plus-.12*G@gram(32)@G
            factor = tr(sigma)
            sigma, D, plus = (X/factor for X in (sigma, D, plus))
            assert np.linalg.eigvalsh(sigma)[0] > 0
            cost = tr(sigma@F)
            gap = abs(cost-r/8*tr(D)-tr(fn(sigma-D, lambda t: t.clip(0))))
            assert gap < 1e-11
            X = fn(sigma, np.sqrt)
            C = fn(D+plus, lambda t: 1/np.sqrt(t))@X
            Xp = fn(D, np.sqrt)@C
            new = Xp@adj(Xp)
            dist = tr((X-Xp)@adj(X-Xp))
            err = max(0., -np.linalg.eigvalsh(D-new)[0])
            assert dist <= tr(plus)+1e-10 and tr(new) <= 1+1e-10 and err < 1e-10
            # Projection onto the initial purification has probability one.
            # It exercises the amplitude transfer separately from the spin chain.
            slack = abs(np.trace(adj(X)@Xp))**2-(1-cost)**2/4
            assert slack >= -1e-10
            yield (rep, r, cost, gap, norm(sigma@D-D@sigma), tr(new),
                   dist, tr(plus), err, slack)


def rejection():
    yield ("mix", "u", "shift", "real_mean", "raw", "removed", "rounded", "cap")
    # One memory group, a deliberately crowded memory direction, and five
    # orthogonal superpositions sharing that direction. The rejected mass is
    # nonzero even though the high-likelihood subspace has small total rank.
    d, m = 6, 16
    for a in np.linspace(.035, .13, 12):
        lam = np.array([.268]+[.1464]*5)
        x = np.zeros((m*d, m*d))
        for j in range(5):
            y = np.zeros(m*d)
            y[d*j], y[d*(j+6)+1] = np.sqrt(1-a), np.sqrt(a)
            x += .052*np.outer(y, y)
        res = lam-marginal(x, m).diagonal()
        x += np.kron(np.eye(m)/m, np.diag(res))
        assert norm(marginal(x, m)-np.diag(lam)) < 1e-12
        row = detector(x, [np.arange(m)], [np.arange(m)], d,
                       np.zeros(m), [(1.34, .08)])[0]
        assert abs(row[4]-lam[0]) < 1e-10 and row[3] > .25 and row[5] < 1e-8
        yield (a, *row)


def echo():
    yield ("n", "h", "r", "time", "identity", "ode", "direct", "dressed",
           "difference", "projective_upper", "reverse_err", "corner_grid",
           "triangle", "energy", "prefix_diff", "endpoint_error")
    for n in range(5, 9):
        for h in fields:
            pairs = {l: chain(l, h)[:2] for l in range(1, n+1)}

            def Hamiltonian(l, off=0, t=None):
                e, v = pairs[l]
                X = (v*(e if t is None else np.exp(1j*t*e)))@v.T
                return np.kron(np.eye(2**off), np.kron(X, np.eye(2**(n-l-off))))

            H = Hamiltonian(n)
            A = Hamiltonian(2)
            Q = Hamiltonian(n-2, 2)
            for r in range(1, n-2):
                S = Hamiltonian(r, 2)
                R = Hamiltonian(n-r-2, r+2)
                AS = Hamiltonian(r+2)
                V = Q-R-S
                direct = H-AS-R-V
                def factors(t):
                    B = Hamiltonian(r+2, t=t)
                    L = Hamiltonian(r, 2, t)
                    R0 = adj(L)@Hamiltonian(n-2, 2, t)
                    W = Hamiltonian(n, t=t)
                    return adj(R0)@adj(B)@W, R0, B, L, W

                for t in (r/8, r/2):
                    C, R0, B, L, W = factors(t)
                    identity = norm(B@R0@C-W)
                    D = adj(B)@(V+direct)@B-adj(L)@V@L
                    deriv = 1j*adj(R0)@D@R0@C
                    step = 2e-5
                    diff = norm((factors(t+step)[0]-factors(t-step)[0])/(2*step)-deriv)
                    rev = norm(factors(-t)[0]-C.conj())
                    # Matrix units on the two-spin prefix give one admissible
                    # decomposition across x, with no minimization.
                    ev, vec = pairs[n-2]
                    upper = []
                    blocks = C.reshape(4, 2**(n-2), 4, 2**(n-2))
                    for s in (0, -.03, .03):
                        weight = np.exp(s*(ev[:, None]-ev[None, :]))
                        upper.append(sum(norm((vec.T@blocks[i, :, j, :]@vec)*weight)
                                         for i in range(4) for j in range(4)))
                    # Coarse energy blocks for a one-sided estimate. The grid
                    # probes a subset of the corners in the supremum.
                    trf = np.kron(np.eye(4), vec)
                    Cb = adj(trf)@C@trf
                    delta = 1.
                    groups = np.tile(np.floor(ev/delta).astype(int), 4)
                    number = int(groups.max()-groups.min()+1)
                    corner = 0.
                    for p in range(int(groups.min()), int(groups.max())-1):
                        sub = Cb[groups >= p+2][:, groups <= p]
                        if sub.size:
                            corner = max(corner, norm(sub))
                    triangle = norm(Cb*(groups[:, None] >= groups[None, :]+2))
                    assert triangle <= np.ceil(np.log2(number+1))*corner+1e-10
                    difference = W@A@adj(W)-B@A@adj(B)
                    gain = adj(C)@Q@C-Q
                    residual = norm(W@gain@adj(W)-difference)
                    # One cut across x, and two across y, with the y split
                    # inside the right interval compared one more time.
                    assert residual <= 2*norm(H-A-Q)+2*norm(H-AS-R)+2*norm(V)+1e-9
                    assert delta*corner <= norm(gain)+1e-9
                    assert identity < 1e-10 and diff < 1e-6 and rev < 1e-10
                    yield (n, h, r, t, identity, diff, norm(direct), norm(D),
                           norm(C-np.eye(len(C))), max(upper), rev, corner,
                           triangle, norm(gain), norm(difference), residual)


def sharp():
    """Integrate each linear and constant rank segment against dx/x."""
    rng = np.random.default_rng(1616)
    count = 0
    for d in [1, 2, 3, 4, 8, 31, 64, 128, 1024]:
        i = np.arange(1., d+1.)
        prev = np.maximum(i-1, 1.)
        a = i*np.log(i)-(i-1)*np.log(prev)-1
        z = np.exp(-a).sum()
        harmonic = (1/i).sum()
        for kind, p in enumerate([np.ones(d)/d, np.exp(-a)/z, (1/i)/harmonic,
                                  (i == 1).astype(float)] +
                                 [np.sort(rng.dirichlet(np.ones(d)))[::-1] for _ in range(12)]):
            top = np.r_[0, np.cumsum(p)[:-1]]
            logs = np.log(i/prev)
            projections = top@logs
            effects = (top-(i-1)*p)@logs+p.sum()
            pos = p > 0
            F = np.log(d)+p[pos]@np.log(p[pos])
            assert 1-1e-10 <= effects-F <= np.log(z)+1e-10
            assert -1e-10 <= projections-F <= np.log(harmonic)+1e-10
            assert abs(effects-(np.log(d)-p@a)) < 1e-10
            assert abs(projections-(np.log(d)-p@np.log(i))) < 1e-10
            if kind in (0, 3):
                assert abs(effects-F-1) < 1e-10
            if kind == 1:
                assert abs(effects-F-np.log(z)) < 1e-10
            if kind == 2:
                assert abs(projections-F-np.log(harmonic)) < 1e-10
            if kind == 3:
                assert abs(projections-F) < 1e-10
            count += 1
    print("Single-bin checks", count)


def report(name, data, save):
    path = ROOT/"records"/(name+".csv")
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
    sharp()
    for label, check in [("windows", windows), ("memory", memory), ("dual", dual),
                         ("rejection", rejection), ("echo", echo)]:
        report(label, check(), a.save)
