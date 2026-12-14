"""Finite spin-1/2 examples. These checks are separate from the Lean proofs."""
import numpy as np

n = 5
r = n - 1
beta, alpha, t = 0.8, 2.25, 0.4
X = np.array([[0, 1], [1, 0]], dtype=complex)
Z = np.diag([1., -1.]).astype(complex)


def site(a, j):
    return np.kron(np.eye(2**j), np.kron(a, np.eye(2**(n-j-1))))


def comm(a, b):
    return a @ b - b @ a


def check(name, terms, A, B, upper, abelian=False):
    largest = max(np.linalg.norm(comm(u, v), 2) for u in terms for v in terms)
    assert (largest < 1e-12) == abelian
    H = sum(terms)
    assert np.allclose(H, H.conj().T)
    assert np.linalg.norm(comm(A, B), 2) < 1e-12
    e, V = np.linalg.eigh(H)
    p = np.exp(-beta * (e - min(e)))
    p /= p.sum()
    w = (V * p**0.25) @ V.conj().T
    values = []
    for a, b in ((A, B), (B, A)):
        for time in (t, -t):
            U = (V * np.exp(1j * time * e)) @ V.conj().T
            C = comm(U @ a @ U.conj().T, b)
            signal = np.linalg.norm(w @ C @ w, 'fro')
            assert 1e-10 < signal <= upper + 1e-12
            assert signal <= np.linalg.norm(C, 2) + 1e-12
            values.append(signal)
    print(f"{name:12}  {largest:.6f}  {min(values):.8f}  {max(values):.8f}  {upper:.8f}")


xs = [site(X, i) for i in range(n)]
zs = [site(Z, i) for i in range(n)]
print(f"n={n}, alpha={alpha}, beta={beta}, J=K=1, r={r}, |t|={t}")
print("model         max_pair  min_signal  max_signal  upper")
check("commuting", [zs[i] @ zs[j] / (j-i)**alpha
                    for i in range(n) for j in range(i+1, n)],
      xs[0], xs[-1], 4*t/r**alpha, True)
# Neighboring interactions share X and Z at the intermediate site.
check("nearest", [zs[i] @ xs[i+1] for i in range(r)],
      xs[0], zs[-1], 2*np.exp(2*np.e*t - r))
# The only hub is site 1. Its four arms use two noncommuting Pauli axes.
check("hub", [zs[i] @ (xs[1] if i % 2 == 0 and i < 3 else zs[1]) / abs(i-1)**alpha
              for i in range(n) if i != 1], xs[0], xs[-1], 8*t/r)

# Independent sign and order check for the modular filter.  Only the
# endpoint algebra is tested here. There is no bound on the conditioning
# of this example's square-root congruence as n varies.
def root_density(H, p):
    E, V = np.linalg.eigh(H)
    a = np.exp(-beta * (E - E.min()))
    return (V * (a / a.sum())**p) @ V.conj().T


D = zs[0] @ xs[1] + 0.6*zs[2] @ xs[3] + 0.8*zs[3] @ xs[4] + 0.4*zs[4]
H = D + 0.7*zs[1] @ xs[2] + 0.2*zs[1] @ zs[4]
B = zs[4]
A = xs[0] + 1j*zs[1]
s = 0.5
h = beta/(2*s)
wd, wh = root_density(D, 0.5), root_density(H, 0.5)
E, V = np.linalg.eigh(D)
gap = E[:, None] - E[None, :]
b = V.conj().T @ B @ V
F = V @ (np.exp(-0.25*(s*gap)**2) * b) @ V.conj().T
G = V @ (np.exp(-0.25*(s*gap)**2 + beta*gap/2) * b) @ V.conj().T
nodes, weights = np.polynomial.hermite.hermgauss(64)


def quadrature(shift):
    out = np.zeros_like(D)
    for u, weight in zip(nodes, weights):
        U = (V * np.exp(1j*s*u*E)) @ V.conj().T
        out += (weight / np.sqrt(np.pi) * np.exp(shift**2-2j*shift*u)) * (U @ B @ U.conj().T)
    return out


S = root_density(H, 0.25) @ root_density(D, -0.25)
T = np.linalg.inv(S)
Fd, Gd = S @ F @ T, T.conj().T @ G @ S.conj().T
Z = S @ A @ T @ wh
tests = {
    "left_quadrature": F-quadrature(0),
    "right_quadrature": G-quadrature(h),
    "intertwining": F @ wd-wd @ G,
    "Gibbs_link": wh-S @ wd @ S.conj().T,
    "transported_pair": Fd @ wh-wh @ Gd,
    "output_detector": Z @ Gd-Fd @ Z,
}
print("endpoint algebra, Frobenius residuals")
for label, value in tests.items():
    err = np.linalg.norm(value)
    assert err < 1e-10
    print(f"{label:20} {err:.3e}")
wrong = np.linalg.norm(F @ wd-wd @ quadrature(-h))
assert wrong > 1e-3
print(f"reversed sign        {wrong:.3e} (negative control)")
