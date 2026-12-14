"""Numerical cross-checks, independent of the formal certificate. NumPy only."""
import numpy as np

def herm_exp(A, z):
    e, v = np.linalg.eigh(A)
    return (v * np.exp(z * e)) @ v.conj().T


def generator(H, K, beta, reverse=False):
    e, v = np.linalg.eigh(H)
    gap = e[:, None] - e[None, :]
    out = np.full_like(gap, -beta / 4)
    np.divide(-np.tanh(beta * gap / 4), gap, out=out, where=np.abs(gap) > 1e-12)
    G = v @ (out * (v.conj().T @ K @ v)) @ v.conj().T
    return -G if reverse else G


def transport(D, K, beta, steps, reverse=False):
    S = T = np.eye(len(K), dtype=complex)
    def rhs(u, Y):
        A, B = Y
        G = generator(D + u*K, K, beta, reverse)
        return np.stack([G@A, -B@G])
    Y = np.stack([S, T])
    h = 1 / steps
    for j in range(steps):
        u = j*h
        k1 = rhs(u, Y)
        k2 = rhs(u+h/2, Y+h*k1/2)
        k3 = rhs(u+h/2, Y+h*k2/2)
        k4 = rhs(u+h, Y+h*k3)
        Y += h*(k1+2*k2+2*k3+k4)/6
    return Y


def thermal(H, beta):
    A = herm_exp(H, -beta/2)
    return A / np.linalg.norm(A)


def test_ode():
    X = np.array([[0,1],[1,0]], complex)
    Y = np.array([[0,-1j],[1j,0]])
    Z = np.diag([1.,-1.])
    I = np.eye(2)
    D = np.kron(X,I) + np.kron(I,Z)
    K = .52*np.kron(Y,X) + .17*np.kron(Z,Y) + .05*np.kron(X,X)
    assert np.linalg.norm(D@K-K@D) > .1
    H = D+K
    beta = 2.3
    target = herm_exp(H,-beta/2)
    G = generator(D,K,beta)
    diff = (herm_exp(D+1e-5*K,-beta/2)-herm_exp(D-1e-5*K,-beta/2))/2e-5
    h0 = herm_exp(D,-beta/2)
    residual = np.linalg.norm(diff-G@h0-h0@G)
    print(f"noncommuting direction, degenerate spectrum: derivative error {residual:.3e}")
    assert residual < 1e-7
    for steps in (12,48,192):
        S,T = transport(D,K,beta,steps)
        err = np.linalg.norm(S@h0@S.conj().T-target)
        inv = np.linalg.norm(T@S-np.eye(4))
        norm_link = S@thermal(D,beta)@S.conj().T
        link = np.linalg.norm(norm_link / np.linalg.norm(norm_link)-thermal(H,beta))
        print(f"RK4 N={steps:3d}  heat {err:.3e}  inverse {inv:.3e}  Gibbs {link:.3e}")
    assert max(err,inv,link) < 1e-9
    wrong,_ = transport(D,K,beta,48,True)
    err = np.linalg.norm(wrong@h0@wrong.conj().T-target)
    print(f"reversed generator (negative control) {err:.3e}")
    assert err > .1
    # Compare 2^16 summed Laplace transforms with the closed form.
    k = np.arange(2**16, dtype=float)
    a = 4*np.pi/beta*(k+.5)
    for gap in [0.,.3,7.,-9.]:
        approx = -8/beta * np.sum(1/(a*a+gap**2))
        exact = -np.tanh(beta*gap/4)/gap if gap else -beta/4
        assert abs(approx-exact) < 2e-6
    print("4 finite Laplace sums including zero gap: error < 2e-6")


def test_blocks():
    # Two communicating m-site blocks, a 2m+1-site idle buffer.
    # Tensor spectators cancel. Work with A and C explicitly for m<=4.
    beta, alpha = 1.6, 2.25
    print("m  exact sector loss   simulated sector   local loss at t=4m")
    for m in range(1,5):
        g = (4*m)**(-alpha)
        M = np.array([m-2*j.bit_count() for j in range(2**m)])
        H = g*M[:,None]*M[None,:]
        def loss(src,dst,t,dressed=False):
            row, col = H[dst], H[src]
            # The sector witness starts in the dressed range. The actual
            # one-site observable starts at X times the right Gibbs weight.
            w = np.exp(-beta*(row+col)/4) if dressed else np.exp(-beta*col/2)
            z = np.exp(1j*t*(row-col))*w
            b = np.exp(-beta*(row+col)/4)
            e = z-b*(np.vdot(b,z)/np.vdot(b,b))
            return np.linalg.norm(e)**2,np.linalg.norm(z)**2
        a,b = loss(0,2**m-1,1,dressed=True)
        observed = np.sqrt(a/b)
        expected = np.sqrt(-np.expm1(2*m*np.log1p(-2*np.sin(g*m)**2)))
        assert abs(observed-expected) < 2e-12
        ea,eb = np.sum([loss(j,j^1,4*m) for j in range(2**m)],axis=0)
        local = np.sqrt(ea/eb)
        bound = np.expm1((beta/2+8*m)*g*m)
        assert local <= bound+1e-12
        print(f"{m}  {expected:.10f}        {observed:.10f}       {local:.10f}")
    # Stable formula keeps the loss visible well below sqrt(machine epsilon).
    m = 2.**np.arange(5,26,5)
    g = (4*m)**(-alpha)
    loss = np.sqrt(-np.expm1(2*m*np.log1p(-2*np.sin(g*m)**2)))
    ratio = loss/(2*4**(-alpha)*m**(1.5-alpha))
    assert np.max(abs(ratio-1)) < .001
    print("large-block check: largest relative error vs leading term", f"{max(abs(ratio-1)):.3e}")


def test_current():
    # Nine sites, r=8. Sites 2,5,6,7 are idle and their normalized identity
    # factors cancel in Hilbert-Schmidt overlaps. Keep all other spins.
    loc = [0,1,3,4,8]
    alpha, beta = 2.25, 1.4
    X = np.array([[0,1],[1,0]], complex)
    Z = np.diag([1.,-1.])
    Y = np.array([[0,-1j],[1j,0]])
    def at(j, a):
        return np.kron(np.kron(np.eye(2**j),a),np.eye(2**(4-j)))
    terms = [(p,p,at(j,.41*X+.17*Y-.22*Z)) for j,p in enumerate(loc)]
    for j,p in enumerate(loc):
        for k,q in enumerate(loc):
            if p<q:
                K = (.63*at(j,Z)@at(k,X)+.32*at(j,Y)@at(k,Z))/(q-p)**alpha
                assert np.linalg.norm(K,2) <= (q-p)**-alpha
                terms.append((p,q,K))
    H = sum(x for _,_,x in terms)
    W = thermal(H,beta)
    A = at(0,X)
    e, U = np.linalg.eigh(H)
    def evolved(t):
        u = (U*np.exp(1j*t*e))@U.conj().T
        return u@A@u.conj().T@W
    bases = []
    for cut in (2,3):
        K = sum(M for p,q,M in terms if p<=cut<q)
        S,T = transport(H-K,K,beta,32)
        assert np.linalg.norm(T@S-np.eye(32)) < 1e-8
        l = 2**sum(j<=cut for j in loc)
        right = np.eye(32//l)
        basis = np.eye(l*l).reshape(-1,l,l)
        columns = np.column_stack([(S@np.kron(v,right)@T@W).ravel() for v in basis])
        bases.append(np.linalg.qr(columns,mode="reduced")[0])
    def residual(Q,z):
        a = z.ravel()
        return a-Q@(Q.conj().T@a)
    # Real.smoothTransition(x) = exp(-1/x)/(exp(-1/x)+exp(-1/(1-x)))
    # for 0<x<1. The derivative below is with respect to q, the squared norm.
    def smooth(q,delta):
        x = (q-delta**2)/(3*delta**2)
        if x <= 0: return 0.,0.
        if x >= 1: return delta,0.
        a,b = np.exp(-1/x),np.exp(-1/(1-x))
        y = a/(a+b)
        return delta*y,y*(1-y)*(1/x**2+1/(1-x)**2)/(3*delta)
    def score_and_rate(t,delta):
        z = evolved(t)
        vel = 1j*(H@z-z@H)
        score,rate = 0.,0.
        for Q in bases:
            qz = residual(Q,z)
            f,df = smooth(np.vdot(qz,qz).real,delta)
            score += f
            rate += 2*df*np.vdot(qz,residual(Q,vel)).real
        return score,rate
    for pos,t in enumerate([.9,-1.7]):
        delta = np.linalg.norm(residual(bases[pos],evolved(t)))/np.sqrt(2.5)
        v = score_and_rate(t,delta)[1]
        h = 1e-5
        fd = (score_and_rate(t+h,delta)[0]-score_and_rate(t-h,delta)[0])/(2*h)
        print(f"signed current t={t:4.1f}  delta={delta:.6f}  rate={v:.8f}  error={abs(v-fd):.3e}")
        assert abs(v-fd) < 1e-7 and abs(v) > 1e-5


if __name__ == "__main__":
    test_ode()
    test_blocks()
    test_current()
