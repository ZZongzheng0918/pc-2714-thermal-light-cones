"""Finite-chain check of full signed displacement and analytic repair.

The chain has five physical spins. Spins 2 and 3 form a single hot block,
4 and 5 read it out, and spin 1 carries the rotation. There is no large
volume or scale-separation claim for this diagnostic. Each of 100 settings
uses 100 Gauss-Legendre time samples plus independent endpoint evaluations.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from base import np, norm, chain, store, argparse, I, X, Y, Z, dag


def adj(a):
    return a.conj().swapaxes(-2, -1)


def inner(a, b):
    """Real Frobenius product on each matrix in a batch."""
    return np.sum((a.conj() * b).real, axis=(-2, -1))


def cutoff(gap, bandwidth):
    x = 2. - np.abs(gap) / bandwidth
    y = np.zeros_like(x)
    y[x >= 1.] = 1.
    inside = (x > 0.) & (x < 1.)
    a, b = -1./x[inside], -1./(1.-x[inside])
    y[inside] = np.exp(a - np.logaddexp(a, b))
    return y


def trigger(h, theta, bandwidth):
    """Even A, including the inner filter on the four sites after spin 1."""
    block = np.kron(Z, Z) + h * (np.kron(X, I) + np.kron(I, X))
    energy, vec = np.linalg.eigh(block.real)
    psi = vec[:, -1]
    top = vec[:, energy >= energy[-1] - 1.]
    odd = top @ (top.T @ ((np.kron(Z, I) + np.kron(I, Z)).real @ psi))
    assert norm(odd) > .1
    odd /= norm(odd)
    p, v = np.outer(psi, psi), np.outer(odd, odd)
    N = p - v
    M = 1j * (np.outer(odd, psi) - np.outer(psi, odd))
    field = (np.kron(Z, I) + .5 * np.kron(I, Z)).diagonal().real
    C = np.diag(np.cos(theta * field))
    S = np.diag(np.sin(theta * field))
    F = np.kron(N, C) + np.kron(M, S) + np.kron(np.eye(4)-p-v, np.eye(4))
    assert norm(F @ F - np.eye(16)) < 1.e-10
    _, J, local = chain(4, 2.5, h)
    e, U = np.linalg.eigh((sum(J.values()) + sum(local)).real)
    A = U @ (cutoff(e[:, None] - e, bandwidth) * (U.T @ F @ U)) @ U.T
    flip = np.kron(np.kron(X, X), np.kron(X, X))
    assert norm(A - dag(A)) < 1.e-10 and norm(flip @ A - A @ flip) < 1.e-10
    assert norm(F - A) > 1.e-9
    return A


class Projections:
    """Solve the true marginal Sylvester equation for every nontrivial cut."""
    def __init__(self, rho, n):
        self.rho = rho
        self.data = []
        for i in range(1, n):
            a, b = 2**i, 2**(n-i)
            gamma = np.trace(rho.reshape(a,b,a,b), axis1=1, axis2=3)
            s, U = np.linalg.eigh(gamma)
            assert s.min() > 0.
            self.data.append((a, b, gamma, U, s[:,None]+s))

    def apply(self, G):
        rhoG = self.rho @ G
        N = G.shape[0]
        p = [np.trace(rhoG, axis1=1, axis2=2).real[:,None,None] * np.eye(len(self.rho))]
        err = 0.
        for a, b, gamma, U, denom in self.data:
            m = np.trace(rhoG.reshape(N,a,b,a,b), axis1=2, axis2=4)
            m = m + adj(m)
            c = U @ ((U.T @ m @ U)/denom) @ U.T
            err = max(err, np.max(np.abs(gamma @ c + c @ gamma - m)))
            p.append(np.einsum("nab,cd->nacbd", c, np.eye(b)).reshape(G.shape))
        return p + [G], err


def shells(n, J):
    """Partition the physical crossing bonds, including the boundary shells."""
    result = {}
    for i in range(1, n):
        crossing = [(a, b, K) for (a,b), K in J.items() if a < i <= b]
        check = np.zeros(2**n)
        for d in (1, 2, 4):
            diag = sum((K.diagonal().real for a,b,K in crossing
                        if d <= max(i-a, b-i+1) < 2*d), np.zeros(2**n))
            check += diag
            result[i,d] = 1j * (diag[:,None] - diag)
        assert norm(sum(K for a,b,K in crossing) - np.diag(check)) < 1.e-12
    return result


def study():
    yield ("case step h beta inner_band outer_band theta z horizon time weight "
           "source_signed rotated_signed width1 width2 width4 mixed_signed "
           "difference_signed projection_error current_error mixed_error "
           "unitarity_error source_displacement rotated_displacement "
           "difference_displacement mixed_displacement quadrature_error "
           "complement_error reversal_error quadratic stencil coefficient_error").split()
    n = 5
    nodes, weights = np.polynomial.legendre.leggauss(100)
    for case in range(100):
        # Each pair reverses the readout sign at otherwise identical settings.
        g = case // 2
        h = .16 + .67 * ((7*g+3) % 50)/49
        beta = .025 + .80 * ((13*g+9) % 50)/49
        b0 = 1.15 + 1.4 * ((17*g+4) % 50)/49
        b = 1.25 + 2.1 * ((19*g+1) % 50)/49
        theta = (-1.)**case * (.2 + .9*((23*g+12) % 50)/49)
        z = .035 + .21 * ((29*g+7) % 50)/49
        T = .065 + 1.55 * ((31*g+18) % 50)/49
        A = trigger(h, theta, b0)
        a, V = np.linalg.eigh(A)
        assert z * max(abs(a)) < .6
        Q = np.kron(Y, np.eye(16))
        PA = np.kron(Z, A)
        QA2 = np.kron(Y, A @ A)

        def rotate(r):
            # cos(arcsin(rA)) and sin(arcsin(rA)) by spectral calculus.
            phi = np.arcsin(r*a)
            return np.kron(Y, (V*np.cos(phi)) @ dag(V)) + np.kron(Z, (V*np.sin(phi)) @ dag(V))

        trial = rotate(z)
        unit_error = max(norm(trial @ trial - np.eye(32)), norm(trial - dag(trial)))
        assert unit_error < 1.e-10
        _, J, local = chain(n, 2.5, h)
        H = (sum(J.values()) + sum(local)).real
        E, U = np.linalg.eigh(H)
        gap = E[:,None] - E
        p = np.exp(-beta*(E - E.min()))
        rho = (U * (p/p.sum())) @ U.T
        P = Projections(rho, n)
        K = shells(n, J)
        f = cutoff(gap, b)

        def filtered(O):
            return (U.T @ O @ U) * f

        # Direct, independent endpoints for input, complement, and coefficient
        # tests. The quadratic term is W(PA) - W(Q,QA^2).
        eps = .006
        starts = np.stack([Q, trial, trial-Q, PA, QA2, rotate(-z),
                           rotate(z/np.sqrt(2.)), rotate(-z/np.sqrt(2.)),
                           rotate(eps), rotate(-eps), rotate(eps/2), rotate(-eps/2)])
        spectral = filtered(starts)
        endpoint = []
        for t in (-T, T):
            G = U @ (np.exp(1j*t*gap)*spectral) @ U.T
            proj, pe = P.apply(G)
            assert pe < 1.e-10
            C = np.stack(proj[1:n])
            D = G[None,:,:,:] - C
            q = inner(C @ rho, C).sum(axis=0)
            mix = inner(C[:,0] @ rho, C[:,2]).sum()
            comp = inner(D[:,0] @ rho, D[:,2]).sum()
            rot = inner(C[:,0] @ rho, C[:,4]).sum()
            endpoint.append(np.r_[q, mix, comp, rot])
        W = endpoint[0] - endpoint[1]
        complement_error = max(abs(W[12]+W[13]), abs(W[1]-W[0]-W[2]-2*W[12]))
        second = W[3] - W[14]
        stencil = 2*(W[6]+W[7]) - .5*(W[1]+W[5]) - 3*W[0]
        finite = (8*(W[10]+W[11]) - .5*(W[8]+W[9]) - 15*W[0])/(3*eps**2)
        coeff_error = abs(second - finite)

        # Use fresh interior times. Check the signed physical shells at each
        # cut before summing and integrate only the shell-based expression.
        times = T * nodes
        wt = T * weights
        total = []
        for left in range(0, 100, 20):
            ts = times[left:left+20]
            B = np.exp(1j*ts[:,None,None,None] * gap) * spectral[:2]
            B = B.reshape(-1,32,32)
            G = U @ B @ U.T
            dG = U @ (1j*gap*B) @ U.T
            C, pe = P.apply(G)
            dC, de = P.apply(dG)
            cR = [c @ rho for c in C]
            currents = np.zeros((20,2,3))
            mixed = np.zeros(20)
            perturb = np.zeros(20)
            residual = np.zeros(20)
            mix_res = np.zeros(20)
            for i in range(1, n):
                deriv = -2*inner(cR[i], dC[i]).reshape(20,2)
                delta = -2*inner(cR[i][1::2]-cR[i][0::2], dC[i][1::2]-dC[i][0::2])
                parts = np.zeros_like(currents)
                pair = np.zeros(20)
                for col, d in enumerate((1,2,4)):
                    XR = cR[min(n, i+2*d)] - cR[i]
                    comm = K[i,d] * (C[i] - C[max(0, i-2*d)])
                    parts[:,:,col] = 2*inner(XR, comm).reshape(20,2)
                    pair += inner(XR[0::2], comm[1::2]-comm[0::2])
                    pair += inner(XR[1::2]-XR[0::2], comm[0::2])
                residual = np.maximum(residual, abs(deriv-parts.sum(axis=2)).max(axis=1))
                mix_res = np.maximum(mix_res, abs(deriv[:,1]-deriv[:,0]-delta-2*pair))
                currents += parts
                mixed += pair
                perturb += delta
            total.append(np.column_stack((currents.sum(axis=2), currents[:,1,:],
                          mixed, perturb, np.full(20,max(pe,de)), residual, mix_res)))
        obs = np.concatenate(total)
        integrated = wt @ obs[:,[0,1,5,6]]
        quad_error = max(abs(integrated-W[[0,1,12,2]]))
        rev_error = max(abs(obs[:,0]+obs[::-1,0]))
        assert max(unit_error, quad_error, rev_error, complement_error,
                   np.max(obs[:,7:])) < 2.e-9
        assert coeff_error < 2.e-7
        for step, row in enumerate(obs):
            yield [case,step,h,beta,b0,b,theta,z,T,times[step],wt[step],*row,
                   unit_error,W[0],W[1],W[2],W[12],quad_error,complement_error,
                   rev_error,second,stencil,coeff_error]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--record", action="store_true")
    store("displace", study(), parser.parse_args().record)
