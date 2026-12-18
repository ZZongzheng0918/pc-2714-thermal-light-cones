"""Small, independent checks of identities in research note 8. No asymptotic claims."""
from __future__ import print_function
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
from math import cos, cosh, sin, sqrt
from functools import reduce
from scipy.integrate import solve_ivp

norm = np.linalg.norm
dag = lambda a: a.conj().T
I = np.eye(2, dtype=complex)
X = np.array([[0.,1.],[1.,0.]], complex)
Y = np.array([[0.,-1j],[1j,0.]])
Z = np.diag([1.,-1.]).astype(complex)
def tensor(seq):
    return reduce(np.kron, seq)
def gibbs(H,beta):
    vals,U = np.linalg.eigh(H)
    ex = np.exp(-beta*(vals-min(vals))*.5)
    return (U*ex).dot(dag(U))/norm(ex)
def unitary(H,t):
    vals,U = np.linalg.eigh(H)
    return (U*np.exp(1j*t*vals)).dot(dag(U))
def transport(F,K,beta):
    n = F.shape[0]
    def rhs(u,mat):
        vals,U = np.linalg.eigh(F+u*K)
        x = (beta/4.)*(vals[:,None]-vals[None,:])
        kernel = np.ones_like(x)
        np.divide(np.tanh(x),x,out=kernel,where=(x!=0))
        G = U.dot(kernel*dag(U).dot(K).dot(U)).dot(dag(U))
        return (-beta/4.*G.dot(mat.reshape(n,n))).ravel()
    sol = solve_ivp(rhs,(0.,1.),np.eye(n,dtype=complex).ravel(),
                    rtol=1e-11,atol=1e-13)
    assert sol.success
    return sol.y[:,-1].reshape(n,n)
def dense(seed,beta):
    rng = np.random.RandomState(seed)
    n = 4
    dim = 2**n
    ops = [[tensor([P if i==j else I for j in range(n)])
           for P in (X,Y,Z)] for i in range(n)]
    fields = [sum(rng.uniform(-.15,.15)*a for a in row) for row in ops]
    bonds = {}
    for i in range(n):
        for j in range(i+1,n):
            bonds[i,j] = sum(rng.uniform(-.1,.1)*a.dot(b) for a in ops[i]
                             for b in ops[j])/(j-i)**2.23
    H = sum(fields)+sum(bonds.values())
    om = gibbs(H,beta)
    unit = np.eye(dim)
    L = 1j*(np.kron(H,unit)-np.kron(unit,H.T))
    A = ops[0][0]
    def state(t):
        U = unitary(H,t)
        return U.dot(A).dot(dag(U)).dot(om).ravel()
    eye = np.eye(dim**2)
    t = .61
    z = state(t)
    delta = 1.e-5
    Ps,Ds = [],[]
    trans,rate,off = [],[],[]
    for k in (1,2,3):
        K = sum(a for (i,j),a in bonds.items() if i<k<=j)
        F = H-K
        S = transport(F,K,beta)
        vec = S.dot(gibbs(F,beta)).dot(dag(S))
        trans.append(norm(vec/norm(vec)-om))
        Hright = sum(fields[k:])+sum(a for (i,j),a in bonds.items() if i>=k)
        R = gibbs(Hright[:2**(n-k),:2**(n-k)],beta)
        entries = np.eye(4**k).reshape(-1,2**k,2**k)
        B = np.column_stack([S.dot(np.kron(a,R)).dot(dag(S)).ravel() for a in entries])
        U = np.linalg.qr(B)[0]
        P = U.dot(dag(U))
        Q = eye-P
        D = L.dot(P)-P.dot(L)
        Ps.append(P)
        Ds.append(D)
        off.append(max(norm(dag(D)-D),norm(P.dot(D).dot(P)),norm(Q.dot(D).dot(Q))))
        deriv = (norm(Q.dot(state(t+delta)))**2-norm(Q.dot(state(t-delta)))**2)/(2*delta)
        actual = 2*np.vdot(Q.dot(z),Q.dot(L.dot(z))).real
        rate.append(max(abs(deriv-actual),abs(actual-np.vdot(z,D.dot(z)))))
    # Each column is one actual energy-basis entry of the single-site initial state.
    levels, basis = np.linalg.eigh(H)
    gaps = (levels[:,None]-levels[None,:]).ravel()
    pieces = np.kron(basis,basis.conj()) * (dag(basis).dot(A.dot(om)).dot(basis)).ravel()[None,:]
    assert norm(pieces.sum(axis=1)-state(0.))<1.e-11
    tested = [eye-P for P in Ps]
    meanQ = sum(tested)/len(tested)
    G = (dag(pieces).dot(meanQ).dot(pieces)).real
    xi = np.abs(gaps[:,None]-gaps[None,:]).ravel()
    # Pair all equal frequencies on the test grid only, up to roundoff.
    x,idx = np.unique(np.round(xi,12),return_inverse=True)
    c = np.bincount(idx.ravel(),weights=G.ravel())
    totals = np.cumsum(c[::-1])[::-1]
    def even(t):
        return sum(np.vdot(state(s),meanQ.dot(state(s))).real for s in (t,-t))*.5
    def rate(t):
        return sum(np.vdot(state(s),meanQ.dot(L.dot(state(s)))).real*sign
                   for s,sign in ((t,1),(-t,-1)))
    errs=[]
    for t in (.1,.61,1.72,-2.5,4.3):
        e=even(t)
        vals = np.cos(x*t)
        forward=2*sum(np.vdot(Q.dot(state(t)),Q.dot(L.dot(state(t)))).real
                      for Q in tested)/len(tested)
        errs.extend([abs(e-vals.dot(c)),
           abs(rate(t)-(-x*np.sin(x*t)).dot(c)),
           abs(e-even(0.)-totals[1:].dot(np.diff(vals))),
           abs(forward-2*np.vdot(state(t),meanQ.dot(L.dot(state(t)))).real)])
        assert abs(e-even(0.))<=np.abs(totals[1:]).dot(np.diff(x))*abs(t)+1.e-9
    print("four spins, beta %.2f, max spectral error %.3g, paired cost %.6g" %
          (beta,max(errs),np.abs(totals[1:]).dot(np.diff(x))))
    assert max(errs)<2.e-9

def moments():
    rng = np.random.RandomState(2714)
    delta = 0.
    for case in range(50):
        count=22
        x=np.sort(rng.uniform(.01,.93,size=count))
        if case%2==0:
            x[7]=x[6]+1.e-11
        b=rng.uniform(-1.,1.,size=count)/count
        s=np.cumsum(b[::-1])[::-1]
        nodes,weights=np.polynomial.legendre.leggauss(16)
        xx=np.cos(np.r_[0.,x])
        lo,hi=xx[1:],xx[:-1]
        y=(hi+lo)[:,None]/2+(hi-lo)[:,None]*nodes[None,:]/2
        w=((hi-lo)*s)[:,None]*weights[None,:]/2
        f=np.cos(np.arange(23)[:,None]*x[None,:]).dot(b)
        a=np.r_[0.,(f[0]-f[1:])/np.arange(1,23)]
        for j in range(21):
            direct=(w*np.cos(j*np.arccos(y))).sum()
            calc=a[1] if not j else (a[j+1]-a[j-1])/2.
            delta=max(delta,abs(calc-direct))
        # Choose three sign changes separated by extremely close frequencies.
        z=np.exp(1j*x)
        cut=(x[[3,6,15]]+x[[4,7,16]])/2
        roots=np.exp(1j*cut)
        poly=np.prod(2*(np.cos(x)[:,None]-np.cos(cut)[None,:]),axis=1)
        amp=np.abs(b)*np.sign(poly)
        signal=np.array([(amp*np.cos((n-len(cut))*x)).sum() for n in range(41)],complex)
        for r in roots:
            for p in (r,np.conj(r)):
                signal=signal[1:]-p*signal[:-1]
        exact=np.cos(np.arange(len(signal))[:,None]*x[None,:]).dot(amp*poly)
        delta=max(delta,np.max(np.abs(signal-exact)))
        assert max(np.abs(signal))<=abs(signal[0])+1.e-11
    print("50 cumulative and phase-cancellation checks, max error %.3g"%delta)
    assert delta<2.e-11

def transfer(r,beta):
    # Full 2^(r+1) spin operator, with no restriction on the excitation count.
    n=r+1
    def embed(P,j):
        return tensor([P if i==j else I for i in range(n)])
    h=sum(np.pi/(4*r)*sqrt(j*(r+1-j))*
          (embed(X,j-1).dot(embed(X,j))+embed(Y,j-1).dot(embed(Y,j)))
          for j in range(1,n))
    u=unitary(h,r)
    result=u.dot(embed(Z,0)).dot(dag(u))
    opposite=embed(X,r)
    err=norm(result-embed(Z,r))
    vals,V=np.linalg.eigh(h)
    w=np.exp(-beta*(vals-min(vals)))
    quarter=(V*((w/w.sum())**.25)).dot(dag(V))
    comm=norm(quarter.dot(result.dot(opposite)-opposite.dot(result)).dot(quarter))
    bound=2*np.exp(-beta*np.pi/4)
    print("r=%d, beta %.2f, transfer error %.3g, thermal norm %.6g >= %.6g"%
          (r,beta,err,comm,bound))
    assert err<1.e-10 and comm>=bound-1.e-11

if __name__=="__main__":
    for i,beta in enumerate((.41,1.7,4.)):
        dense(2714+i,beta)
        transfer(3+i,beta)
    moments()
    print("Signed-current diagnostics passed.")
