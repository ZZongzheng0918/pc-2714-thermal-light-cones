"""Open-chain order: polar end entry and direct five-spin top states."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from base import np, chain, store, norm, argparse


def top(H, parity):
    # The strictly positive top eigenvector has even global flip parity.
    # Work in this sector to avoid a near-degenerate parity doublet.
    vals, U = np.linalg.eigh(parity.T @ H @ parity)
    v = parity @ U[:, -1]
    assert norm(H @ v - vals[-1]*v) < 3.e-12
    if v[0] < 0:
        v = -v
    assert min(v) > 0.
    return v


def five(h):
    ops, bonds, fields = chain(5, 2.5, h)
    parity = (np.eye(32) + np.eye(32)[::-1])[:, :16]/np.sqrt(2.)
    Hnn = (sum(fields) + sum(A for (i, j), A in bonds.items() if j-i == 1)).real
    Hsat = (sum(fields) + sum(bonds.values())).real
    Z = [ops[i][2].real for i in range(5)]
    v, w = top(Hnn, parity), top(Hsat, parity)
    def corr(u):
        arr = np.array([op @ u for op in Z])
        return arr @ arr.T
    a, b = corr(v), corr(w)
    delta = (b-a)[np.triu_indices(5, k=1)]
    assert min(delta) >= -2.e-12
    # Raw total magnetization squared, including the diagonal.
    return a[0, -1], b[0, -1], a.sum(), b.sum(), min(delta)


def polar(n, h):
    A = np.diag(np.full(n, h)) - np.diag(np.ones(n-1), k=-1)
    U, s, Vh = np.linalg.svd(A)
    raw = abs((U @ Vh)[0, -1])
    # If the smallest singular value is numerically unresolved, SVD can
    # return either sign of its rank-one polar contribution. Both endpoint
    # entries of its exact left/right pair have the same sign. Indeed A^T A
    # and A A^T have strictly negative nearest off-diagonals, so each lowest
    # vector is one-signed, and (A v)[0]=h v[0] fixes their relative sign.
    if U[0, -1]*Vh[-1, -1] < 0.:
        assert s[-1] < 1.e-11
        U[:, -1] *= -1
    O = U @ Vh
    value = abs(O[0, -1])
    assert max(abs(raw-value), abs(1.-norm(O[0]))) < 1.e-10
    return value, abs(raw-value)


def study():
    yield ("case step h length polar bound slack abs_gap nn5 sat5 "
           "nn_m2 sat_m2 min_pair_gain nn_error").split()
    for case, h in enumerate(np.linspace(.01, .49, 100)):
        nn, sat, mn, ms, gain = five(h)
        bound = np.sqrt(1.-4.*h*h)
        error = abs(nn - polar(5, h)[0])
        assert error < 1.e-11 and sat >= nn-1.e-12
        for step in range(100):
            n = step+2
            value, gap = polar(n, h)
            slack = value-bound
            assert slack >= -1.e-11
            yield [case, step, h, n, value, bound, slack, gap,
                   nn, sat, mn, ms, gain, error]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--record", action="store_true")
    store("order", study(), parser.parse_args().record)
