"""Small, independent checks of identities in research note 9. No asymptotic claims."""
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
    # Sweep the actual energy-gap window before grouping differences.
    errwin=0.
    for u in (.013,.141,.432,1.,2.1):
        order=np.argsort(np.r_[gaps-u,gaps])
        events=np.r_[gaps-u,gaps][order]
        vecs=np.cumsum(np.hstack((pieces,-pieces))[:,order],axis=1)[:,:-1]
        exact=np.diff(events).dot(np.sum(vecs.conj()*(meanQ@vecs),axis=0)).real
        pred=c.dot(np.maximum(u-x,0.))
        assert -1.e-12<=exact<=u+1.e-11
        errwin=max(errwin,abs(exact-pred))
    assert errwin<2.e-10
    print("spectral window sweep, max residual %.3g"%errwin)
    F,M,B,h=tails(x,c)
    assert max(errs)<2.e-9
    print("four spins beta %.2f, raw frequency cost %.7f, M0 %.7f, M1 %.7f, max residual %.3g"%(beta,F,M,B,max(h,max(errs))))

def tails(x,a):
    """x includes the zero node. a[0] is the constant coefficient."""
    assert x[0]==0 and np.all(np.diff(x)>=0)
    u,v=x[:-1],x[1:]
    d=v-u
    rev=lambda y:np.cumsum(y[::-1])[::-1]
    S=rev(a[1:])
    B=rev(v*a[1:])
    P=np.r_[B-u*S,0.]
    cost=d.dot(np.abs(S))
    exact=np.r_[0.,np.cumsum(d*np.sign(S))]
    M0=d.dot(S*S)
    M1=d.dot(B*B)
    rhs=d.dot(((u*u+u*v+v*v)*S*S+
              2*(P[:-1]**2+P[1:]**2+P[:-1]*P[1:]))/3.)
    err=max(abs(cost-a.dot(exact)),abs(rhs-M1),np.max(abs(np.diff(P)+d*S)))
    assert err<3.e-10*max(1.,M1,cost)
    R=max(1.e-8,M1**(1./3.))
    assert cost <= R+M0+M1/R**2+2.e-10
    assert cost**4 <= np.pi**2*M0*M1+1.e-9*max(1.,cost**4)
    return cost,M0,M1,err

def phi(u):
    w=np.clip(2.-u,0.,1.)
    return w*w*(3.-2.*w)

def check_grids():
    rng=np.random.RandomState(901)
    e=0.
    for j in range(180):
        x=np.r_[0.,np.sort(rng.rand(12)**4*3)]
        if j%3==1:
            x[5]=x[4]
        if j%3==2:
            x[5]=np.nextafter(x[4],x[6])
        a=rng.randn(len(x))
        a/=np.sum(np.abs(a))
        z,m,b,h=tails(x,a)
        e=max(e,h)
        width=1.6
        if x[-1]<width:
            x=np.r_[x,width]
            a=np.r_[a,0.]
        y=np.diff(np.minimum(x,width))
        mu=y.dot(np.cumsum(a[:0:-1])[::-1])/width
        T=np.cumsum(a[:0:-1])[::-1]
        weighted=a*phi(x/(width/2.))
        Tcut=np.cumsum(weighted[:0:-1])[::-1]
        lo=np.diff(np.minimum(x,width/2.))
        defect=lo.dot(abs(T-lo.dot(T)/(width/2.)))
        assert defect<=2.*np.diff(x).dot(abs(Tcut))+1.e-10
        assert np.diff(x).dot(abs(Tcut))<=4.*y.dot(abs(T-mu))+1.e-10

        # Direct double sums for the two quadratic forms.
        K=np.minimum(x[:,None],x[None,:])
        assert abs(a.dot(K.dot(a))-m)<2.e-12
        assert abs((a*x).dot(K.dot(a*x))-b)<2.e-12
    print("180 grids including ties and adjacent floats, max identity residual %.3g"%e)

def delayed():
    # Quadratic clock on a circle, computed by DFT and triangular averaging.
    # Numerical diagnostic uses a finite sample of the smooth bump.
    for M in [8,32,128,512,2048]:
        a=b=np.array([1.])
        while len(a)<M:
            a,b=np.r_[a,b],np.r_[a,-b]
        L=16
        N=32*L*M
        G=4*N
        s=2*np.pi*np.arange(G)/G
        c=-np.cos(s)
        chi=np.zeros_like(c)
        mask=c>0.
        chi[mask]=np.exp(1.-1./c[mask])
        coeff=np.zeros(G//2+1,complex)
        coeff[L*np.arange(1,M+1)]=a*G*.5
        rs=np.fft.irfft(coeff,n=G)
        assert np.max(abs(rs))<=np.sqrt(2.*M)+1.e-8
        f=.5*chi*(1.+rs/(2.*np.sqrt(2.*M)))
        x=np.arange(N,dtype=float)
        w=2.*np.fft.rfft(f).real[:N]/G*(1.-x/N)
        w[0]*=.5
        w*=phi(x/(2*L*M))
        cost=np.diff(x).dot(abs(np.cumsum(w[:0:-1])))
        print("delayed clock M %4d, cost %.6f, cost/sqrt(M) %.6f"%(M,cost,cost/np.sqrt(M)))
        assert .002<cost/np.sqrt(M)<1.

if __name__=="__main__":
    for i,beta in enumerate((.41,1.7,4.)):
        dense(2714+i,beta)
    check_grids()
    delayed()
    print("Frequency-tail diagnostics passed.")
