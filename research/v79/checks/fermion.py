"""Check the transported thermal fermion subspace on short open leads.

Each of 100 settings follows 100 RK4 steps in the crossing interpolation
parameter w.  The one-particle and full Fock transport ODEs are solved
independently.  No solution on one space initializes a step on the other.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import argparse, np, norm, store, tensor


def annihilators(n):
    eye, z, a = np.eye(2), np.diag([1., -1.]), np.array([[0., 1.], [0., 0.]])
    return np.array([tensor([z] * i + [a] + [eye] * (n-i-1)) for i in range(n)])


def exterior_plan(n):
    # The occupation bit for the first spin is the most significant one.
    groups = []
    for k in range(1, n+1):
        ids = [j for j in range(2**n) if bin(j).count("1") == k]
        occupied = np.array([[i for i in range(n) if j & (1 << (n-1-i))]
                             for j in ids])
        groups.append((ids, occupied))
    return groups


def exterior(s, plan):
    f = np.zeros((2**len(s),) * 2)
    f[0, 0] = 1.
    for ids, occ in plan:
        minors = s[occ[:, None, :, None], occ[None, :, None, :]]
        f[np.ix_(ids, ids)] = np.linalg.det(minors)
    return f


def transport_generator(h, cross, beta):
    vals, u = np.linalg.eigh(h)
    gaps = beta * (vals[:, None] - vals) / 4.
    filt = np.divide(np.tanh(gaps), gaps, out=np.ones_like(gaps),
                     where=np.abs(gaps) > 1.e-13)
    gen = (-beta/4.) * (u @ (filt * (u.T @ cross @ u)) @ u.T)
    return gen, vals, u


def advance(s, a, b, c, dt):
    d1 = a @ s
    d2 = b @ (s + (dt/2.) * d1)
    d3 = b @ (s + (dt/2.) * d2)
    d4 = c @ (s + dt * d3)
    return s + (dt/6.) * (d1 + 2*d2 + 2*d3 + d4)


def thermal_root(vals, u, beta):
    e = np.exp((-beta/2.) * (vals - vals.min()))
    return (u * (e / norm(e))) @ u.T


def prefix_projection(cols):
    q = np.linalg.qr(cols, mode="reduced")[0]
    return q @ q.T


def check(case):
    n = 3 + case % 2
    cut = 1 + (case//2) % (n-1)
    beta = .35 + 2.1 * ((37*case) % 101) / 100.
    rho = .07 + .29 * ((61*case + 19) % 101) / 100.
    g = (16. + case)**(-.25)
    # Star, then line coordinates 0, -1, +1 in radial order.
    coords = [0, -1, 1][:n-1]
    hop = np.zeros((n, n))
    hop[0, 1] = hop[1, 0] = g
    for j, x in enumerate(coords, 1):
        for k, y in enumerate(coords[:j-1], 1):
            r = abs(x-y)
            c = float(r == 1) + np.sin(np.pi*r/2.)/(r*r*np.log(np.e+r))
            hop[j, k] = hop[k, j] = c/2.
    h = np.eye(n) + rho*hop
    cross = np.zeros_like(h)
    cross[:cut, cut:] = h[:cut, cut:]
    cross += cross.T.copy()
    h0 = h - cross

    a = annihilators(n)
    ad = a.transpose(0, 2, 1)
    linear = np.concatenate((ad, a))
    def lift(mat):
        return sum(mat[i, j] * (ad[i] @ a[j]) for i in range(n) for j in range(n))
    H0, K = lift(h0), lift(cross)
    A = transport_generator(h0, cross, beta)[0]
    F, vals, u = transport_generator(H0, K, beta)
    Om0 = thermal_root(vals, u, beta)
    # The full prefix algebra, including all higher fermion degrees.
    m = 2**cut
    bare = np.array([np.kron(x, np.eye(2**(n-cut))) @ Om0
                     for x in np.eye(m*m).reshape(m*m, m, m)])
    plan = exterior_plan(n)
    s, S = np.eye(n), np.eye(2**n)
    dt = 1./100.
    worst = 0.
    for step in range(1, 101):
        w = step*dt
        mid = w - dt/2.
        hw, Hw = h0 + w*cross, H0 + w*K
        B = transport_generator(h0 + mid*cross, cross, beta)[0]
        C, lam, v = transport_generator(hw, cross, beta)
        s = advance(s, A, B, C, dt)
        A = C
        G = transport_generator(H0 + mid*K, K, beta)[0]
        J, vals, u = transport_generator(Hw, K, beta)
        S = advance(S, F, G, J, dt)
        F = J
        Om = thermal_root(vals, u, beta)
        restored = S @ Om0 @ S.T
        congruence = norm(restored/norm(restored) - Om)
        lift_error = norm(S - exterior(s, plan))

        plus = (1. + np.exp(-beta*lam))**(-.5)
        minus = (1. + np.exp(beta*lam))**(-.5)
        cp, cm = (v*plus) @ v.T, (v*minus) @ v.T
        raw = (linear @ Om).reshape(2*n, -1).T
        boltzmann = (v*np.exp(-beta*lam)) @ v.T
        balance = norm(raw[:, n:].T @ raw[:, n:] -
                       boltzmann @ (raw[:, :n].T @ raw[:, :n]))
        iso = np.empty_like(raw)
        iso[:, :n] = raw[:, :n] @ ((v/plus) @ v.T)
        iso[:, n:] = raw[:, n:] @ ((v/minus) @ v.T)
        isometry = norm(iso.T @ iso - np.eye(2*n))
        mats = iso.T.reshape(2*n, 2**n, 2**n)
        comm = (Hw @ mats - mats @ Hw).reshape(2*n, -1).T
        dynamics = norm(comm - np.column_stack((iso[:, :n] @ hw, -iso[:, n:] @ hw)))

        cols = (S @ bare @ S.T).reshape(m*m, -1).T
        q = np.linalg.qr(cols, mode="reduced")[0]
        observed = q @ (q.T @ iso)
        p = prefix_projection(cp @ s[:, :cut])
        r = prefix_projection(cm @ np.linalg.inv(s).T[:, :cut])
        predicted = np.column_stack((iso[:, :n] @ p, iso[:, n:] @ r))
        projection = norm(observed - predicted)
        # Deliberately replace the contragredient map on annihilators.
        wrong = norm(observed[:, n:] - iso[:, n:] @ prefix_projection(cm @ s[:, :cut]))
        worst = max(worst, wrong)
        errors = [congruence, lift_error, balance, isometry, dynamics, projection]
        assert max(errors) < 2.e-8, (case, step, errors)
        yield [case, n, beta, rho, step, cut, w, g] + errors + [wrong]
    assert worst > 1.e-4, (case, worst)


def rows():
    yield ["case", "n", "beta", "rho", "step", "cut", "w", "g",
           "congruence", "exterior", "balance", "isometry", "dynamics",
           "projection", "wrong_annihilator"]
    for case in range(100):
        yield from check(case)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--record", action="store_true")
    store("fermion", rows(), parser.parse_args().record)
