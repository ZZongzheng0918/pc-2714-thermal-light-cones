"""Adversarial two-window concentration for left multiplication by Z_y.

Run python -I -B checks/lines.py [--record] from the v80 directory.
On |u><e_b| the commutator generator acts on u by H-E_b, and the spin
acts by Z_y.  A common translation of all three spectral intervals leaves
the norm unchanged.  Thus maximizing over their centers for one column
also gives the supremum for arbitrary matrix inputs, by orthogonality of
the right columns.  There is no thermal restriction on the trial vector.

Each case uses a width just above the shortest four-level interval, so
the input admits coherence.  The same width is allowed for each of two
output intervals, with no symmetry assumption on their centers.  For a
simple spectrum, counting transitions from a fixed eigenvector counts
distinct signed energy differences.  Numerical thresholds, roundoff and
the size-dependent choice of width preclude a uniform inference as n grows.
"""
from pathlib import Path
import argparse
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from base import np, norm, store


def spin_basis(n, y):
    """Open chain in the Z basis. All n(n-1)/2 bonds are included."""
    r = np.arange(1 << n)
    flips = np.array([1 << i for i in range(n)])
    z = 1.0 - 2.0 * ((r[:, None] & flips) != 0)
    diagonal = sum(z[:, i] * z[:, j] / (j - i)**2.5
                   for i in range(n) for j in range(i+1, n))
    field = np.zeros((len(r), len(r)))
    field[r[:, None], r[:, None] ^ flips] = 1.0
    return diagonal, field, z[:, y]


def candidates(E, U, spin, h):
    # In this basis T is the matrix of the actual local spin.
    T = U.T @ (spin[:, None] * U)
    prob = T*T
    moment = ((E[:, None]-E)**2 * prob).sum(axis=0)
    defect = max(abs(prob.sum(axis=0)-1).max(), abs(moment-4*h*h).max(),
                 norm(T.T @ T - np.eye(len(E))))
    assert defect < 1.e-9
    spacing = np.diff(E).min()
    assert spacing > 1.e-10
    lines = (prob > 1.e-10).sum(axis=0)
    two_lines = np.sort(prob, axis=0)[-2:].sum(axis=0).max()

    d = len(E)
    ranks = np.arange(d)
    width = (1.+1.e-6) * (E[3:]-E[:-3]).min()
    end = np.searchsorted(E, E+width, side="right")
    assert (end-ranks).max() == 4
    # An input interval can start at its first included eigenvalue.
    # Extending to full width and dropping contained intervals only
    # increases the available subspace.  For outputs extend the first
    # window, then start the second at the first still uncovered line.
    # These two disjoint index sets cover the original union, even if
    # its intervals overlapped.  The index d means no second window.
    starts = np.flatnonzero(np.r_[True, end[1:] > end[:-1]])
    a, b = np.nonzero(np.arange(d+1)[None, :] >= end[:, None])
    cumulative = np.vstack((np.zeros(d), prob.cumsum(axis=0)))
    mass = cumulative[end] - cumulative[:-1]
    suffix = np.vstack((np.maximum.accumulate(mass[::-1], axis=0)[::-1],
                        np.zeros(d)))
    baseline = (mass+suffix[end]).max()
    # This is the best pair for a single eigenvector, not an upper
    # bound on a superposition. Prune only by a PSD trace upper bound.
    kept = []
    for lo in starts:
        C = T[:, lo:end[lo]]
        k = C.shape[1]
        outer = C[:, :, None] * C[:, None, :]
        cum = np.concatenate((np.zeros((1, k, k)), outer.cumsum(axis=0)))
        G = np.concatenate((cum[end]-cum[:-1], np.zeros((1, k, k))))
        tr = np.trace(G, axis1=1, axis2=2)
        mask = tr[a]+tr[b] >= baseline-1.e-8
        if not mask.any():
            continue
        block = np.zeros((int(mask.sum()), 4, 4))
        block[:, :k, :k] = G[a[mask]] + G[b[mask]]
        kept.append(block)
    G = np.concatenate(kept)
    # Independent direct reference for the subsequent block power iteration.
    ev = np.linalg.eigvalsh(G)
    optimum = ev[:, -1].max()
    assert ev.min() > -1.e-9 and optimum < 1.+1.e-9
    assert two_lines <= baseline+1.e-9 and baseline <= optimum+1.e-9
    checks = (width, width/(E[-1]-E[0]), spacing, len(starts), len(a),
              int(lines.min()), int(lines.max()), two_lines, defect)
    return G, baseline, optimum, checks


def optimize(G, baseline, optimum):
    # For every surviving triple keep Q=G^s/||G^s||_HS. Its Rayleigh
    # quotient lower bounds the block optimum, while ||G^s||_HS^(1/s)
    # is a decreasing Schatten upper bound. Take maxima separately.
    # Also compare with a single normalization on the full direct sum.
    # The direct eigenvalue is used only for checking, never for updates.
    R = G
    log_norm = 0.
    low, high = baseline, 1.
    for step in range(1, 101):
        scale = np.sqrt((R*R).sum(axis=(1, 2)))
        Q = R / scale[:, None, None]
        log_norm += np.log(scale)
        R = G @ Q
        quotients = (Q*R).sum(axis=(1, 2))
        rayleigh = quotients.max()
        schatten = np.exp(log_norm.max()/step)
        weights = np.exp(2*(log_norm-log_norm.max()))
        pooled_low = weights.dot(quotients)/weights.sum()
        pooled_high = np.exp((log_norm.max()+.5*np.log(weights.sum()))/step)
        assert pooled_low <= rayleigh+1.e-9 and pooled_high >= schatten-1.e-9
        assert rayleigh <= optimum+1.e-9 and schatten >= optimum-1.e-9
        low = max(low, rayleigh)
        high = min(high, schatten)
        assert low <= high+1.e-9
        resid2 = ((R-pooled_low*Q)**2).sum(axis=(1, 2))
        yield (step, low, high, high-low, rayleigh, schatten,
               np.sqrt(weights.dot(resid2)/weights.sum()), pooled_low, pooled_high)


def trials():
    yield ("case n h J0 step lower upper gap rayleigh schatten residual "
           "pooled_low pooled_high "
           "site width relative_width min_spacing inputs output_pairs "
           "min_lines max_lines best_two_lines defect retained "
           "best_basis optimum leakage coherent_gain").split()
    for n in range(5, 9):
        y = (n-1)//2
        diagonal, field, spin = spin_basis(n, y)
        for idx in range(25):
            case = 25*(n-5)+idx
            h = (.46, .65, .91, 1.21, 1.64)[idx % 5]
            J0 = (.73, .86, 1., 1.14, 1.31)[idx // 5]
            E, U = np.linalg.eigh(J0*np.diag(diagonal) + h*field)
            G, baseline, optimum, checks = candidates(E, U, spin, h)
            for values in optimize(G, baseline, optimum):
                yield ((case, n, h, J0) + values + (y+1,) + checks +
                       (len(G), baseline, optimum, 1.-optimum, optimum-baseline))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--record", action="store_true")
    store("lines", trials(), p.parse_args().record)
