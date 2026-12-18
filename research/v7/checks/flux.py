"""Small, independent checks of identities in research note 7. No asymptotic claims."""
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
    defect = max(norm((eye-Ps[j]).dot(Ps[i])) for i in range(3) for j in range(i+1,3))
    assert defect>1e-8
    # Check the nonnested window inequality and both compression expansions.
    for trial in range(40):
        v = rng.randn(dim**2)+1j*rng.randn(dim**2)
        v /= norm(v)
        for direction in (1,-1):
            U,W = Ps[1],Ps[2]
            D = Ds[0]
            if direction<0:
                U,W,D = eye-Ps[1],eye-Ps[0],Ds[2]
            Q,T = eye-U,eye-W
            assert norm(Q.dot(W.dot(v)))**2 <= (norm(W.dot(v))**2-norm(U.dot(v))**2
                  +2*norm(U.dot(T.dot(v)))+1e-11)
            a = Q.dot(W.dot(v))+T.dot(v)-U.dot(T.dot(v))
            p = U.dot(v)
            difference = np.vdot(v,D.dot(v))-np.vdot(p,D.dot(p))
            assert abs(difference-np.vdot(a,D.dot(v))-np.vdot(p,D.dot(a))) < 1e-10
    assert max(trans)<1e-9 and max(rate)<1e-8 and max(off)<1e-10
    print("dense beta %.2f, Gibbs %.3g, derivative %.3g, off-diagonal %.3g, inclusion defect %.4g" %
          (beta,max(trans),max(rate),max(off),defect))

def diagonal(u,alpha,beta):
    # Full single-cell matrix units with both signs, before applying selection weights.
    L = int(np.ceil(sqrt(u)))
    basis = np.array([[1-2*((n>>i)&1) for i in range(2*u-1,-1,-1)]
                      for n in range(4**u)])
    A,C = basis[:,:u][:,::-1],basis[:,u:]
    M = np.array([[(i+j+1.)**(-alpha) if j+1>=L else 0 for j in range(u)]
                  for i in range(u)])
    b = M.sum(axis=0)
    ang = b*np.arange(1,u+1)
    ang *= .11/norm(ang)
    en = (A.dot(M)*C).sum(axis=1)
    wt = np.exp(-.5*beta*en)
    selected = (abs(A.sum(axis=1))==u)
    mask = (2**u-1)<<u
    obs = np.zeros((len(en),len(en)),complex)
    for c in np.where(selected)[0]:
        obs[c^mask,c] = np.exp(-1j*A[c,0]*C[c].dot(ang))*wt[c]
    obs /= norm(obs)
    def proj(k,t):
        # Construct each transported matrix unit on the retained sites.
        z = obs*np.exp(1j*t*(en[:,None]-en[None,:]))
        crossing = (A.dot(M[:,k:])*C[:,k:]).sum(axis=1)
        s = np.exp(-beta*crossing/4)
        d = 2**(u-k)
        total = 0.
        for a in range(len(en)//d):
            row = np.arange(d)+a*d
            col = row^mask
            h = s[row]*s[col]
            total += abs(np.vdot(h,z[row,col]))**2/np.dot(h,h)
        return total
    err,derr = 0.,0.
    for k in range(u):
        for t in (0.,.12,.23):
            R = [(cosh(beta*y)+cos(2*x+4*t*y))/(2*cosh(beta*y))
                 for x,y in zip(ang[k:],b[k:])]
            predicted = np.prod(R)
            speed = sum(2*y*sin(2*x+4*t*y)/cosh(beta*y)*predicted/R[j]
                        for j,(x,y) in enumerate(zip(ang[k:],b[k:])))
            err=max(err,abs(proj(k,t)-predicted))
            derr=max(derr,abs((proj(k,t-1e-5)-proj(k,t+1e-5))/2e-5-speed))
    print("cell u %d, beta %.2f, factor %.3g, derivative %.3g"%(u,beta,err,derr))
    assert err < 1e-11 and derr < 1e-8

if __name__=="__main__":
    for seed,beta in enumerate((.41,1.7,4.)):
        dense(2714+seed,beta)
        diagonal(4,2.25,beta)
    print("Finite checks passed.")
