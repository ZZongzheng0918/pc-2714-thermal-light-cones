"""Sparse time translates and tagged derivatives in the saturated chain.

The finite checks test identities and conditioning. No fast sequence or
asymptotic separation is assumed to occur on these small systems.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from base import np, dag, norm, chain, gibbs, projection, store, argparse


def settings():
    for case in range(100):
        yield case, (.095, .31, .57, .83, 1.19)[case % 5], \
            (.1, .24, .51, .81, 1.13)[(case // 5) % 5], \
            (1.7, 3.2, 5., 8.3)[case // 25]


def gram():
    """Spectral, time quadrature and Laplace checks on one common orbit."""
    yield ("case h beta T step sep first last freq gram_min measured_min "
           "combination measured overlap gram_err time_err laplace "
           "wrong_boundary peak_ratio window_min early late").split()
    n = 4
    nodes, weights = np.polynomial.legendre.leggauss(80)
    M = 6.
    for case, h, beta, T in settings():
        ops, J, field = chain(n, 2.5, h)
        H = sum(J.values()) + sum(field)
        energies, U = np.linalg.eigh(H.real)
        Om = gibbs(H, beta)
        x = (U.T @ (1j*ops[0][1] @ Om) @ U).ravel()
        gap = (energies[:, None] - energies).ravel()
        cols, err, _, _ = projection(n, J, field, range(2), beta, steps=48)
        assert err < 1.e-8
        P = np.kron(U, U).T @ cols
        Q = np.eye(len(x)) - P @ dag(P)
        # Common receiver time Gram via direct integration of gap pairs.
        scale = T*(gap[None, :] - gap[:, None])/2
        A = Q*np.exp(1j*scale)*np.sinc(scale/np.pi)
        A = (A+dag(A))/2
        phases = np.exp(1j*T*(1+nodes[:, None])*gap/2)
        early = norm(Q @ x)**2
        late = np.vdot(x, A @ x).real
        rng = np.random.default_rng(780000+case)
        tau = T/4
        for step, spacing in enumerate(np.geomspace(.12, .48, 100), 1):
            # Four samples with a common random offset and unequal gaps.
            times = np.r_[0., np.cumsum(spacing*tau*rng.uniform(1., 1.3, 3))]
            times += rng.uniform(-tau, tau-times[-1])
            sep = np.min(np.diff(times))
            assert abs(times).max() <= tau + 1e-12
            V = x[:, None]*np.exp(1j*gap[:, None]*times)
            G = dag(V) @ V
            measured = dag(V) @ A @ V
            floor = np.linalg.eigvalsh(G)[0]
            mfloor = np.linalg.eigvalsh(measured)[0]
            assert floor > -1.e-10 and -1.e-10 < mfloor <= floor+1.e-10
            # Third divided difference with a carrier. The phase aims
            # at destructive interference at the central frequency.
            omega = rng.uniform(-2, 2)
            delta = times[:, None]-times[None, :]
            a = np.exp(-1j*times*omega)/np.prod(delta+np.eye(4), axis=1)
            a /= norm(a)
            y = V @ a
            mass = norm(y)**2
            G2 = np.sum(np.abs(x)**2 * abs(np.exp(1j*gap[:, None]*times) @ a)**2)
            gram_err = abs(G2-mass)+abs(np.vdot(a, G @ a)-mass)
            count = np.vdot(a, measured @ a).real
            orbit = phases*y
            # Q is an orthogonal projection. Evaluate the same average
            # independently via the removed part of its complement.
            signal = mass-.5*np.dot(weights, norm(orbit @ P.conj(), axis=1)**2)
            time_err = abs(signal-count)
            assert gram_err < 1.e-10 and time_err < 1.e-10
            # At moderate damping test the oriented Laplace boundary.
            z = 1/T+1j*omega
            den = z-1j*gap
            F = Q @ (x/den)
            FY = Q @ (y/den)
            polynomial = np.dot(a, np.exp(z*times))
            end = -np.expm1(-den[:, None]*times) @ (a*np.exp(z*times))
            boundary = Q @ (x*end/den)
            laplace = norm(polynomial*F-FY-boundary)
            wrong = norm(polynomial*F-FY+boundary)
            assert laplace < 1.e-10
            # The Laplace disk uses a larger real part. Shift all delays
            # by their maximum to keep the normalized coefficients finite.
            # Optimize local cancellation on the vertical line with a
            # second coefficient vector undoing the real exponential tilt.
            test = a*np.exp(-4*M*(times-times.min())/sep)
            test /= norm(test)
            d = test*np.exp(4*M*(times-times.max())/sep+1j*omega*times)
            d /= norm(d)
            window = np.sinc(M*delta/(2*np.pi*sep))**2
            window_min = np.linalg.eigvalsh(window)[0]
            ratio = np.vdot(d, window @ d).real
            assert min(ratio, window_min) >= 1-4*np.pi**2/(3*M**2)-1.e-10
            overlap = abs(np.vdot(Q @ x, Q @ y))
            yield (case,h,beta,T,step,sep,times[0],times[-1],omega,
                   floor,mfloor,mass,count,overlap,gram_err,time_err,
                   laplace,wrong,ratio,window_min,early,late)


def jets():
    """Remove the full real string space and detect the top star word."""
    yield ("case h beta T step order shift raw_norm remainder_norm "
           "residual_min rayleigh budget root_error witness_error "
           "lower_leak string_leak star_abs contiguous_removed "
           "contiguous_residual orthogonality evolution").split()
    n = 6
    m = n-2
    for case, h, beta, T in settings():
        ops, J, field = chain(n, 2.5, h)
        H = sum(J.values()) + sum(field)
        Om = gibbs(H, beta)
        prefix = np.eye(2**n)
        strings = []
        for x, y, z in ops:
            strings.extend([1j*prefix @ y, 1j*prefix @ z])
            prefix = prefix @ x
        strings = np.stack(strings)
        rows = (strings @ Om).reshape(len(strings), -1)
        assert norm((rows @ dag(rows)).real-np.eye(len(rows))) < 1.e-10
        # q_j are operator derivatives at zero before applying the Gibbs
        # square root. delta is the true Heisenberg generator i[H,.].
        derivatives = [1j*ops[0][1]]
        stars = []
        expected = []
        target = 1.
        for j in range(1,m+1):
            q = derivatives[-1]
            derivatives.append(1j*(H @ q-q @ H))
            # Leave site 1 empty. This separates the j=1 witness from
            # the string that would survive at a contiguous pair.
            star = 1j*ops[0][1 if j % 2 == 0 else 0]
            for leaf in range(2,j+2):
                star = star @ ops[leaf][2]
            stars.append(star.ravel().conj()/len(star))
            target *= 2*j/(j+1)**2.5
            expected.append((-1)**(j//2)*target)
        D = np.stack(derivatives)
        W = np.stack(stars)
        weights = ((D @ Om).reshape(len(D), -1) @ dag(rows)).real
        R = D - (weights @ strings.reshape(len(strings), -1)).reshape(D.shape)
        drows = D.reshape(len(D), -1)
        rrows = R.reshape(len(R), -1)
        pure = (R[1:] @ Om).reshape(m,-1)
        raw = (D[1:] @ Om).reshape(m,-1)
        # Test every coefficient before and after the actual real projection.
        coeff = rrows @ W.T
        original = drows @ W.T
        cert = norm(np.diag(coeff[1:])-expected)
        leakage = norm(np.triu(coeff))
        strings_leak = norm(strings.reshape(len(strings), -1) @ W.T)
        ortho = norm((pure @ dag(rows)).real)
        assert max(cert, leakage, strings_leak, ortho, norm(coeff-original)) < 1.e-9
        # Negative control. Projection can change the nearest-neighbor
        # coefficient. At positive temperature the change need not equal 2.
        contig = (1j*ops[0][0] @ ops[1][2]).ravel().conj()/len(Om)
        removed = abs((drows[1]-rrows[1]) @ contig)
        residual = abs(rrows[1] @ contig)
        # Complex coefficients are chosen *after* the real projection.
        G = pure.conj() @ pure.T
        eig = np.linalg.eigvalsh(G)
        assert eig[0] > 0
        C = np.linalg.cholesky(G)
        energies, U = np.linalg.eigh(H.real)
        rng = np.random.default_rng(781000+case)
        for step in range(1,101):
            if step % 10 == 1:
                a = rng.normal(size=m)+1j*rng.normal(size=m)
            a = np.linalg.solve(dag(C), np.linalg.solve(C,a))
            a /= norm(a)
            A = a @ pure
            rayleigh = np.vdot(a,G @ a).real
            assert rayleigh >= eig[0]-1.e-9 and abs(norm(A)**2-rayleigh) < 1.e-9
            j = (step-1) % m
            # Fresh lower-degree and arbitrary full linear contaminations.
            coeffs = a.copy()
            coeffs[j+1:] = 0
            coeffs[j] = np.exp(1j*rng.uniform(-np.pi,np.pi))
            b = rng.normal(size=len(strings))+1j*rng.normal(size=len(strings))
            probe = coeffs @ rrows[1:]+b @ strings.reshape(len(strings), -1)
            measured = probe @ W[j]
            witness = abs(measured-coeffs[j]*expected[j])
            shift = T*(step/50-1)
            Y0 = U.T @ A.reshape(len(Om),-1) @ U
            evolved = Y0*np.exp(1j*shift*(energies[:,None]-energies))
            evolution = abs(norm(evolved)-norm(A))
            assert max(witness, evolution)<1e-9
            yield (case,h,beta,T,step,j+1,shift,norm(a @ raw),norm(A),eig[0],
                   rayleigh,np.sum(abs(a))/norm(A),cert,witness,leakage,
                   strings_leak,abs(measured),removed,residual,ortho,evolution)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--record", action="store_true")
    args = p.parse_args()
    for f in (gram,jets):
        store(f.__name__,f(),args.record)
