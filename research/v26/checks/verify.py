"""Finite matrix checks for the signed-work estimates of note 26. Requires NumPy."""
import argparse
import csv
import os
from pathlib import Path
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np

root = Path(__file__).resolve().parents[1]
fields = (.25, .55, .8, 1.)


def op(x):
    return np.linalg.norm(x, 2) if x.size else 0.


def adj(x):
    return x.conj().T


def chain(n, h):
    v = np.arange(2**n)
    z = [1.-2*((v >> i) & 1) for i in range(n)]
    H = np.diag(sum((z[i]*z[j]/(j-i)**2.5 for j in range(n) for i in range(j)),
                    np.zeros(len(v))))
    for i in range(n):
        H[v, v ^ (1 << i)] = h
    return H, *np.linalg.eigh(H)


def tr(x):
    return np.trace(x).real


def entropy(x):
    p = np.linalg.eigvalsh(x)
    p = p[p > 1e-14]
    return -p@np.log(p)


def logz(e, b):
    return np.logaddexp.reduce(-b*e)


def right(x, da):
    db = len(x)//da
    return x.reshape(da, db, da, db).trace(axis1=0, axis2=2)


def int_current(H, A, t, sign):
    e, v = np.linalg.eigh(H)
    # Integrate the commutator in the energy basis with the exact sinc kernel.
    j = sign*1j*v.T@(H@A-A@H)@v
    arg = sign*.5*t*(e[:, None]-e[None, :])
    return v@(j*t*np.exp(1j*arg)*np.sinc(arg/np.pi))@v.T


def transition(C, ev, gap):
    # For a fixed first low set the largest high set occurs immediately
    # above its largest input level. Include all degeneracies of that level.
    return max(op(C[ev > e+gap][:, ev <= e]) for e in np.unique(ev))


def direct():
    yield ("n", "h", "r", "time", "factor_error", "current_error", "signed_max",
           "work_max", "signed_min", "boundary_error", "work_rms", "int_abs",
           "gap", "up", "down", "layer_error", "interference", "mass_loss",
           "gain_identity", "entropy", "complex_error", "phase_error", "beta")
    rng = np.random.default_rng(20261220)
    for n in range(5, 9):
        for h in fields:
            blocks = {k: chain(k, h) for k in range(1, n+1)}
            def embed(k, offset=0, t=None):
                H, e, v = blocks[k]
                x = H if t is None else (v*np.exp(1j*t*e))@v.T
                return np.kron(np.eye(2**offset), np.kron(x, np.eye(2**(n-k-offset))))
            H = embed(n)
            A = embed(2)
            H0 = embed(n-2, 2)
            e, v0 = blocks[n-2][1:]
            ev = np.tile(e, 4)
            basis = np.kron(np.eye(4), v0)
            size = len(H)
            for r in range(1, n-2):
                S = embed(r, 2)
                B0 = embed(r+2)
                R = embed(n-r-2, r+2)
                budget = op(H0-S-R)+2*op(H-B0-R)+op(H-A-H0)+op(H-A-S-R)
                for run, t in enumerate((r/8, r/2)):
                    sign = [1, -1][run]
                    u = sign*t
                    F, B = embed(n, t=u), embed(2+r, t=u)
                    R0 = adj(embed(r, 2, u))@embed(n-2, 2, u)
                    C = adj(R0)@adj(B)@F
                    factor = op(F-B@R0@C)
                    D = F@A@adj(F)-B@A@adj(B)
                    intF = int_current(H, A, t, sign)
                    intB = int_current(B0, A, t, sign)
                    W = adj(C)@H0@C-H0
                    err = op(intF-intB-D)
                    boundary = op(F@W@adj(F)-D)
                    assert boundary <= budget+1e-10 and max(err, factor) < 1e-10
                    w, vec = np.linalg.eigh(W)
                    z = adj(basis)@vec[:, -1]
                    ce = adj(basis)@C@basis
                    gap = .47
                    up = transition(ce, ev, gap)
                    down = transition(adj(ce), ev, gap)
                    assert abs(up-transition(ce.conj(), ev, gap)) < 1e-10
                    assert gap*max(up, down) <= op(W)+1e-10
                    # Sum the exact layer cake, including the negative loss term.
                    a = np.unique(np.r_[ev, ev-gap])
                    mid, width = (a[:-1]+a[1:])/2, np.diff(a)
                    low = (ev[:, None] < mid)*z[:, None]
                    mask = ev[:, None] >= mid+gap
                    forward = ce@low
                    back = ce@(z[:, None]-low)
                    pure = np.sum(abs(forward*mask)**2, axis=0)@width
                    mixed = 2*((forward.conj()*mask*back).real.sum(0)@width)
                    loss = (abs(back*(~mask))**2).sum(0)@width
                    err_layer = abs(w[-1]-gap-pure-mixed+loss)
                    assert err_layer < 1e-9
                    # Mixed physical input with a memory qubit and a purifier.
                    X = rng.normal(size=(2*size, 3))+1j*rng.normal(size=(2*size, 3))
                    X /= np.linalg.norm(X)
                    def apply(V, Z):
                        return (V@Z.reshape(size, -1)).reshape(2*size, 3)
                    def matricize(Z):
                        return Z.reshape(4, size//2, 3).transpose(1, 0, 2).reshape(size//2, 12)
                    def flatten(Y):
                        return Y.reshape(size//2, 4, 3).transpose(1, 0, 2).reshape(2*size, 3)
                    def marginal(Y):
                        M = matricize(Y)
                        return M@adj(M)
                    def expectation(Y, O):
                        return np.vdot(Y, apply(O, Y)).real
                    Y = apply(C, X)
                    omega = apply(adj(B)@F, X)
                    start, end = marginal(X), marginal(omega)
                    sig = right(end, 2**r)
                    fsig = right(marginal(apply(F, X)), 2**r)
                    assert op(fsig-sig) < 1e-10
                    b = .56 if run == 0 else 1.35
                    deltaS = entropy(start)-entropy(marginal(Y))
                    gain = (entropy(start)-entropy(sig)
                            + b*(expectation(omega, R)-expectation(X, H0))
                            + logz(blocks[n-2-r][1], b)-logz(e, b))
                    cost = entropy(sig)-entropy(end)+b*expectation(omega, S)+logz(blocks[r][1], b)
                    correction = (b*expectation(Y, adj(R0)@(S+R)@R0-H0)
                                  + logz(blocks[n-2-r][1], b)+logz(blocks[r][1], b)-logz(e, b))
                    compare = abs(gain+cost-deltaS-b*expectation(X, W)-correction)
                    assert cost >= -1e-10 and compare < 1e-9
                    assert abs(correction) <= 2*b*op(H0-S-R)+1e-9
                    def polar(M, z):
                        a0, s, v = np.linalg.svd(M, full_matrices=False)
                        return (a0*s**(1+z))@v
                    def f(z):
                        inp = flatten(polar(matricize(X), z))
                        return np.vdot(polar(matricize(Y), -z.conjugate()), matricize(apply(C, inp)))
                    dt = 1e-5
                    num = (f(1j*dt)-f(-1j*dt))/(2j*dt)
                    complex_error = abs(2*num+deltaS)
                    assert complex_error < 1e-7
                    phase = abs(f(0)-1)
                    assert phase < 1e-10 and abs(f(.34j)) <= 1+1e-10
                    beta_mean = np.exp(-b*ev-logz(ev, b))
                    w_rms = np.sqrt(beta_mean@(abs(adj(basis)@W@basis)**2).sum(0))
                    yield (n, h, r, t, factor, err, np.linalg.eigvalsh(D)[-1], w[-1],
                           np.linalg.eigvalsh(D)[0], boundary, w_rms, op(intF)+op(intB),
                           gap, up, down, err_layer, mixed, loss, compare, deltaS,
                           complex_error, phase, b)


def resolution():
    yield ("n", "h", "beta", "ramp_variance", "D", "dephase_error", "energy_cost",
           "second_comm", "entropy_decomposition", "outcome_H", "max_mean")
    for n in range(3, 8):
        for h in fields:
            H, e, v = chain(n, h)
            # The energy average over all nontrivial cuts in this interval.
            K = sum(np.kron(np.eye(2**k), chain(n-k, h)[0]) for k in range(1, n))/(n-1)
            Q = 1j*(H@K-K@H)
            current = np.sqrt(n)*Q
            ev, U = np.linalg.eigh(current)
            comm = H@current-current@H
            second = op(current@comm-comm@current)
            for b in (.31, .8, 1.35):
                p = np.exp(-b*e-logz(e, b))
                rho = (v*p)@v.T
                vector = U[:, -1]
                state = .92*rho+.08*np.outer(vector, vector.conj())
                D = b*tr(H@state)+logz(e, b)-entropy(state)
                M = adj(U)@state@U
                avg = np.zeros_like(state)
                Hout = 0.
                expectations = []
                Dsum = 0.
                # Smooth two-outcome interpolation between successive integers.
                for k in range(int(np.floor(ev.min())), int(np.ceil(ev.max()))+1):
                    window = np.where(abs(ev-k) < 1, np.cos(np.pi/2*(ev-k)), 0.)
                    P = U@(window[:, None]*M*window)@adj(U)
                    avg += P
                    mass = tr(P)
                    if mass > 1e-14:
                        Hout -= mass*np.log(mass)
                        expectations.append(abs(tr(Q@P)/mass))
                        Dsum += mass*(b*tr(H@P)/mass+logz(e, b)-entropy(P/mass))
                dephase = np.max(abs(np.diag(adj(U)@avg@U)-np.diag(M)))
                energy = tr(H@(avg-state))
                rem = Dsum-D-b*energy-Hout
                assert rem < 1e-8 and dephase < 1e-10
                assert abs(tr(avg)-1) < 1e-10
                yield (n, h, b, tr(state@Q@Q), D, dephase, energy, second,
                       rem, Hout, max(expectations))


def filters():
    yield ("n", "h", "beta", "time", "gap", "total_twist", "filter_error", "up",
           "discarded_trace", "compressed_jump", "bin_bound", "dropped_dimension",
           "priced_max", "finite_ceiling", "sector_mixing")
    for n in (5, 6, 7):
        for h in fields:
            a = n//2
            r = 1
            def rot(k, t):
                _, e, v = chain(k, h)
                return (v*np.exp(1j*t*e))@v.T
            la, va = chain(a, h)[1:]
            lr, vr = chain(n-a, h)[1:]
            trans = np.kron(va, vr)
            s, d = len(la), len(lr)
            i = np.repeat(la, d)
            j = np.tile(lr, s)
            g = i+j
            for t in (.23, .57):
                C = (np.kron(np.eye(s), rot(n-a, -t))
                     @np.kron(np.eye(s), np.kron(rot(r, t), np.eye(d//2)))
                     @np.kron(rot(a+1, -t), np.eye(d//2))@rot(n, t))
                C = adj(trans)@C@trans
                gap = 1.35
                full = np.abs(g[:, None]-g[None, :]) <= gap/2
                drop = i[:, None]-i[None, :] <= -gap/2
                rise = j[:, None]-j[None, :] >= gap
                assert not np.any(rise & full & ~drop)
                err = op(C*(~full))
                twist = max(op(C*np.exp(k*(g[:, None]-g[None, :]))) for k in (-.03, .03))
                # Use right matrix units as product factors. A sharp finite
                # mask tests the support identity independently of smoothing.
                left = C.reshape(s, d, s, d).transpose(1, 3, 0, 2).reshape(d*d, s, s)
                low = left*(la[:, None]-la[None, :] <= -gap/2)
                M = sum(adj(X)@X for X in low)
                _, z = np.linalg.eigh(M)
                good = z[:, :-1]@adj(z[:, :-1])
                comp = transition((C*full)@np.kron(good, np.eye(d)), j, gap)
                # Integrate over the full finite receiver spectrum. The price
                # is the gap on the good sector and the span otherwise.
                span = np.ptp(j)
                P = np.kron(good, np.eye(d))
                Id = np.eye(len(j))
                W = adj(C)@(j[:, None]*C)-np.diag(j)
                price = gap*P+span*(Id-P)
                priced = np.linalg.eigvalsh(W-price)[-1]
                ceiling = 2*span*(err+comp)
                mixing = op(P@W@(Id-P))
                assert priced <= ceiling+1e-10
                for b in (.56, 1.35):
                    weights = np.exp(-b*la-logz(la, b))
                    hit = weights@np.diag(M).real
                    bound = np.exp(-b*gap/2)*sum(op(X)**2 for X in left)
                    assert hit <= bound+1e-10
                    yield (n, h, b, t, gap, twist, err, transition(C, j, gap), hit,
                           comp, bound, tr(np.eye(s)-good), priced, ceiling, mixing)



def pressure():
    # A small geometric analogue only. N=2, m=8 and r=1 are deliberately
    # outside the scale separation of the pressure test.
    yield ("h", "time", "beta", "lambda", "work_or_current", "pressure",
           "D_tilt", "tilt_mean", "variational_error", "commutator", "top")
    for h in fields:
        H, e, _ = chain(8, h)
        A = np.kron(chain(2, h)[0], np.eye(4))
        H0 = np.kron(np.eye(4), chain(2, h)[0])
        def u(n, t):
            _, en, Q = chain(n, h)
            return (Q*np.exp(1j*t*en))@Q.T
        for t in (.125, .5):
            F, B = u(4, t), np.kron(u(3, t), np.eye(2))
            R0 = np.kron(np.eye(4), np.kron(u(1, -t), np.eye(2))@u(2, t))
            C = adj(R0)@adj(B)@F
            W = adj(C)@H0@C-H0
            D = F@A@adj(F)-B@A@adj(B)
            for flag, X in enumerate((W, D)):
                K = sum(np.kron(np.eye(2**i), np.kron(X, np.eye(2**(4-i))))
                        for i in range(5))
                mix = op(H@K-K@H)
                top = np.linalg.eigvalsh(K)[-1]
                for b in (.56, 1.35):
                    for lam in (.08, .3):
                        ev, V = np.linalg.eigh(-b*H+lam*K)
                        ln = np.logaddexp.reduce(ev)
                        p = np.exp(ev-ln)
                        rho = (V*p)@adj(V)
                        cost = p@(ev-ln)+b*tr(H@rho)+logz(e, b)
                        press = ln-logz(e, b)
                        val = tr(K@rho)
                        err = abs(press+cost-lam*val)
                        assert err < 1e-9 and cost >= -1e-10
                        yield (h, t, b, lam, flag, press, cost, val, err, mix, top)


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
    for label, check in (("current", direct), ("resolution", resolution), ("filters", filters),
                         ("pressure", pressure)):
        report(label, check(), a.save)
