"""Small, independent checks of identities in research note 10. No asymptotic claims."""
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
    # Direct phase rotations are performed on the vectors before the sweep.
    maxres=max(errs)
    for width in (.17,.61,1.34,2.7):
        events0=np.r_[gaps-width,gaps]
        order=np.argsort(events0)
        dw=np.diff(events0[order])
        for j in (0,1,3,9,20):
            brute=0.
            for direction in (-1,1):
                mat=pieces*np.exp(1j*direction*j*gaps/width)
                cols=np.cumsum(np.hstack((mat,-mat))[:,order],axis=1)[:,:-1]
                brute+=.5*dw.dot(np.sum(cols.conj()*(meanQ@cols),axis=0)).real/width
            pred=c.dot(np.maximum(1.-x/width,0.)*np.cos(j*x/width))
            maxres=max(maxres,abs(brute-pred))
            assert -1.e-10<=brute<=1.+1.e-10
        # Integrate the slopes on each clipped grid cell, also beyond the last node.
        idx0=np.flatnonzero(x<width)
        grid=np.r_[x[idx0],width]
        slope=np.cumsum(c[idx0])
        d=np.diff(grid)
        y=np.r_[0.,np.cumsum(d*slope)]
        chord=y-grid*y[-1]/width
        D=np.abs(np.diff(chord)).sum()
        pred=d.dot(abs(slope-y[-1]/width))
        maxres=max(maxres,abs(pred-D))
        assert max(abs(chord))<=.5*D+1.e-10
        assert np.abs(np.diff(y)).sum()<=D+y[-1]+1.e-10
    print("four spins beta %.2f, 20 phase sweeps, max error %.3g"%(beta,maxres))
    assert maxres<2.e-9

def phase_kernel():
    # Approximate the positive sampling weight by symmetric partial sums.
    x=np.linspace(-40.,40.,10001)
    z=np.zeros_like(x)
    for j in range(-180,181):
        z+=np.sinc((x-j)/(2*np.pi))**2/(2*np.pi*(1.+j*j))
    ratio=(1.+x*x)*z
    assert .01<ratio.min() and ratio.max()<8.
    v=np.geomspace(10.,1.e6,10000)
    h=1.-2.*np.sinc(v/(2*np.pi))+np.sinc(v/np.pi)
    assert h.min()>.5 and h.max()<1.5
    print("sampling weight ratios %.6g to %.6g, two-scale multiplier %.6g to %.6g"%
        (ratio.min(),ratio.max(),h.min(),h.max()))

def peak_test():
    # A smooth periodic pulse of width 1/V centered at 1/sqrt(V).
    for V in (16,64,256,1024,4096):
        t0=V**(-.5)
        n=128*V
        grid=np.arange(n)*2.*np.pi/n
        def bump(w):
            d=V*((w+np.pi)%(2*np.pi)-np.pi)
            y=np.zeros_like(d)
            m=abs(d)<.9
            y[m]=np.exp(1.-1./(1.-(d[m]/.9)**2))
            return y
        samples=bump(grid-t0)+bump(grid+t0)
        # The demonstration uses a sampled bump. No claim of rigorous quadrature.
        a=2.*np.fft.rfft(samples).real[:V]/n
        a[0]*=.5
        slopes=np.cumsum(a)
        variation=abs(slopes-slopes.mean()).sum()
        j=round(np.sqrt(V))
        k=np.arange(V)
        p=a.dot((1-k/V)*np.cos(k*j/V))
        assert .001<variation/j<3. and .01<p<1.
        print("pulse V=%4d, TV/sqrt(V)=%.6g, selected phase=%.6g"%(V,variation/j,p))

def rs(d):
    k=d & (d >> 1)
    return np.where(np.array([int(i).bit_count()%2 for i in k.ravel()]).reshape(k.shape),-1.,1.)

def split_test():
    # qubit X field and ZZ bonds, with short-distance signs and a positive tail
    for alpha in (2.18,2.5):
        for R in (8,32,128,512):
            row=np.arange(1-R,1)
            budget=0.
            for h in range(int(np.log2(R))):
                L=2**h
                col=np.arange(L,2*L)
                d=col[None,:]-row[:,None]
                M=rs(d)*d**(-alpha)*(d<R)
                outer=0
                while outer<R:
                    end=min(R,max(L,2*outer))
                    sub=M[R-end:R-outer,:]
                    budget+=L*np.sqrt(end-outer)*norm(sub,ord=2)
                    outer=end
            # One shell of the positive region, with an all-ones sender.
            d=np.arange(R,2*R)[None,:]-row[:,None]
            far=norm(np.sum(d**(-alpha),axis=0))
            print("alpha %.2f, R=%3d, short spectral diagnostic %.6g, scaled far test %.6g"%
                  (alpha,R,budget,far*R**(alpha-1.5)))
            assert .04<far*R**(alpha-1.5)<2.
            assert np.all(rs(np.array([1,2,3,4]))==[1,1,-1,1])

if __name__=="__main__":
    for i,beta in enumerate((.41,1.7,4.)):
        dense(2714+i,beta)
    phase_kernel()
    peak_test()
    split_test()
    print("Sliding spectral-window checks passed.")
