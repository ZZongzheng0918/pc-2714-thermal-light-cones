"""Search for a common conditional entropy current in a coupled spectral band.

The generator is the full real Ising matrix. Optimize a finite-band density
using the derivative of log evaluated in the state eigenbasis. No claim of
global optimization or admissibility as a projected-path witness is made.
"""
from pathlib import Path
import sys,csv,time
sys.path.insert(0,str(Path(__file__).resolve().parent))
import history as H
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize

def sector(n,h):
    e1,Q1=eigh(H.parity(H.chain(n,h)[0])[0],driver="evd")
    e2,Q2=eigh(H.parity(H.chain(n,h)[0])[1],driver="evd")
    return e1,Q1,e2,Q2

def states(data,beta,where,k=8):
    e1,U1,e2,U2=data
    e=np.r_[e1,e2]
    order=np.argsort(e)
    m=len(e1)
    vals=e[order]
    r=np.exp(-beta*(vals-vals[0]))
    if where=="thermal":
        j=np.clip(np.searchsorted(vals,vals@r/r.sum())-k//2,0,len(e)-k)
    elif where=="top":j=len(e)-k
    else:j=np.argmin(vals[k-1:]-vals[:len(e)-k+1])
    inds=order[j:j+k]
    columns=[]
    for a in inds:
        v=U1[:,a] if a<m else U2[:,a-m]
        columns.append(np.r_[v,v[::-1] if a<m else -v[::-1]]/np.sqrt(2.))
    return vals[j:j+k],np.array(columns).T.copy()

def herm(A):return (A+A.conj().T)/2

def log_deriv(S,B):
    w,V=eigh(herm(S),driver="evd",check_finite=False)
    assert w[0]>-1.e-9
    # The optimizer uses a very small isotropic admixture to make the
    # objective differentiable even when the trimmed output loses rank.
    assert w[0]>0.
    L=np.log(w)
    a,b=w[:,None],w[None,:]
    K=2/(a+b)
    np.divide(L[:,None]-L[None,:],a-b,out=K,where=abs(a-b)>1.e-6*(a+b))
    return (V*L)@V.conj().T,V@(K*(V.conj().T@B@V))@V.conj().T

class Marginal:
    def __init__(self,V,n,x,h,b):
        self.R=1<<(n-x)
        Y=V.reshape(1<<x,self.R,-1).transpose(1,2,0).reshape(self.R*V.shape[1],-1)
        self.K=(Y@Y.T).reshape(self.R,-1,self.R,V.shape[1]).transpose(0,2,1,3).reshape(self.R**2,-1)
        self.energy=b*H.chain(n-x,h)[0]
    def push(self,X):return (self.K@X.ravel()).reshape(self.R,self.R)
    def pull(self,Y):
        n=int(np.sqrt(self.K.shape[1]))
        return (self.K.T@Y.ravel()).reshape(n,n)
    def one(self,X,Y,tau):
        r=herm(self.push(X))
        S=(1-tau)*r+tau/self.R*np.eye(self.R)
        d=(1-tau)*herm(self.push(Y))
        L,T=log_deriv(S,d)
        A=L+self.energy
        return H.pairing(d,A),H.pairing(d,self.energy),self.pull(A)*(1-tau),self.pull(T)*(1-tau),S,L

class Candidate:
    def __init__(self,n,h,b,vals,V):
        self.e=vals-vals.mean()
        self.freq=self.e[:,None]-self.e[None,:]
        self.k=len(vals)
        a=n-4
        self.parts=[Marginal(V,n,j,h,b) for j in range(a,a+3)]
        w=eigh(H.chain(2,h)[0],eigvals_only=True)
        self.cost=np.kron(b*H.chain(2,h)[0]+np.log(np.exp(-b*w).sum())*np.eye(4),np.eye(4))
        self.start=a
    def assess(self,X,tau=1.e-10):
        Y=1j*self.freq*X
        q=[a.one(X,Y,tau) for a in self.parts]
        j=np.array([u[0] for u in q])
        heat=np.array([u[1] for u in q])
        grad=np.mean([u[3]-1j*self.freq*u[2] for u in q],axis=0)
        # Relative entropy of the two newly discarded spins conditioned
        # on all spins to the right. The reference there is the actual
        # marginal. Constants in the gradients cancel by trace preservation.
        M=q[0][5]+self.cost
        N=q[2][5]
        D=(H.pairing(q[0][4],M)-H.pairing(q[2][4],N))/2
        gd=(self.parts[0].pull(M)-self.parts[2].pull(N))*((1-tau)/2)
        assert D>-1.e-7
        return j,heat,D,herm(grad),herm(gd)
    def search(self,check=False):
        k=self.k
        def pack(A):return np.r_[A.real.ravel(),A.imag.ravel()]
        def factor(z):return (z[:k*k]+1j*z[k*k:]).reshape(k,k)
        def density(z):
            Y=factor(z)
            return Y@Y.conj().T/H.hs(Y)**2
        def objective(z):
            X=density(z)
            j,heat,D,gj,gd=self.assess(X)
            # Favor positive currents at low strip cost.
            G=gd-gj
            W=factor(z)
            grad=2*(G@W-H.pairing(X,G)*W)/H.hs(W)**2
            return D-j.mean(),pack(grad)
        x0=pack(np.eye(k)/np.sqrt(k))
        if check:
            rng=np.random.default_rng(345)
            x=x0+.015*rng.normal(size=len(x0))
            u=rng.normal(size=len(x0))
            e=1.e-6
            a=(objective(x+e*u)[0]-objective(x-e*u)[0])/(2*e)
            b=objective(x)[1]@u
            assert abs(a-b)<6.e-6*(1+abs(b)),(a,b)
        init=objective(x0)[0]
        result=minimize(objective,x0,method="L-BFGS-B",jac=True,
                        options={"ftol":2.e-12,"gtol":1.e-7,"maxiter":70})
        X=density(result.x)
        self.optimal=X.copy()
        assert result.fun<=init+1.e-9
        j,e,d,_,_=self.assess(X)
        j1,e1,d1,_,_=self.assess(X,1.e-12)
        ch=max(np.max(abs(j-j1)),np.max(abs(e-e1)),abs(d-d1))
        assert ch<1.e-5
        J=self.assess(X.conj())[0]
        assert np.max(abs(J+j))<1.e-7
        low=min(float(np.min(self.assess(X*np.exp(1j*self.freq*u))[0])) for u in (-1.,-.5,0.,.5,1.))
        return [init,result.fun,d,*j,*e,low,ch,result.nit]

NAMES=("index n h beta where a emin emax width initial loss density J0 J1 J2 "
       "Q0 Q1 Q2 minimum floor_shift iterations").split()
def run(i,data=None):
    n,h,b=H.GRID[i]
    if data is None:data=sector(n,h)
    rows=[]
    for key in ("top","thermal","tight"):
        v,V=states(data,b,key)
        A=Candidate(n,h,b,v,V)
        vals=A.search(check=i%5==0)
        a=[i,n,h,b,key,A.start,v[0],v[-1],v[-1]-v[0],*vals]
        assert len(a)==len(NAMES)
        rows.append(a)
    return rows

if __name__=="__main__":
    if len(sys.argv)==1:
        for row in run(10):print(row)
    else:
        last=None
        tic=time.monotonic()
        for i in range(int(sys.argv[2]),int(sys.argv[3])):
            n,h,b=H.GRID[i]
            if last!=(n,h):
                H.chain.cache_clear()
                data=sector(n,h)
                last=n,h
            ans=run(i,data)
            with (Path(sys.argv[1])/("band%03d.csv"%i)).open("x",encoding="utf8",newline="") as f:
                w=csv.writer(f,lineterminator="\n")
                w.writerow(NAMES)
                w.writerows(ans)
            print(i,round(time.monotonic()-tic,2),flush=True)
