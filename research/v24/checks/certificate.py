"""Feasible lower and upper values of the finite matrix test.

Use singular vectors of a scaled realignment to build the two dual factors.
The optimizer only proposes matrices. Each reported upper value uses the
factorization inequality independently of success of the optimization.
Floating point values are diagnostics, not interval enclosures.
"""
import sys,csv
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import history as H
import numpy as np
from scipy.optimize import minimize
from scipy.linalg import svd,eigh,svdvals

def weights(n,h,b,p):
    e,V=eigh(H.chain(n,h)[0])
    x=-b*(e-e[0])
    return (V*np.exp(p*(x-np.log(np.exp(x).sum()))))@V.T

def realign(l,s,r,h,b,t):
    n=l+s+r
    L,M,D,R=2**l,2**(l+s),2**(s+r),2**r
    e,U=eigh(H.chain(n,h)[0])
    W=(U*np.exp(1j*t*e))@U.T
    Y=(np.kron(np.eye(M),weights(r,h,b,-.5))@W@
       np.kron(np.eye(L),weights(s+r,h,b,.5)))
    return Y.reshape(M,R,L,D).transpose(3,1,2,0).reshape(D*R,L*M),D,R,L,M

def scale(P,V,Q,D,L):
    return np.kron(np.eye(D),P)@V@np.kron(np.eye(L),Q)

def pack(A,B):
    return np.concatenate([a.ravel() for a in (A.real,A.imag,B.real,B.imag)])

def unpack(x,r,m):
    i=r*r
    j=m*m
    return (x[:i]+1j*x[i:2*i]).reshape(r,r),(x[2*i:2*i+j]+1j*x[2*i+j:]).reshape(m,m)

def maxval(A):
    return np.linalg.eigvalsh((A+A.conj().T)*.5)[-1]

def cost(U,d):
    n=U.shape[0]//d
    A=U.reshape(d,n,-1)
    return maxval(np.einsum("aij,akj->ik",A,A.conj(),optimize=True))

def test(V,D,R,L,M,iterations):
    left=np.eye(R,dtype=complex)/np.sqrt(R)
    right=np.eye(M,dtype=complex)/np.sqrt(M)
    best=[0.,np.inf,0.,0.,0]
    def fun(x):
        F,G=unpack(x,R,M)
        a,b=H.hs(F),H.hs(G)
        F,G=F/a,G/b
        P=np.kron(np.eye(D),F)
        Q=np.kron(np.eye(L),G)
        Z=P@V@Q
        U,s,T=svd(Z,full_matrices=False,check_finite=False,lapack_driver="gesvd")
        obj=s.sum()
        K=U@T
        dF=H.marginal(K@(V@Q).conj().T,D)
        dG=H.marginal((P@V).conj().T@K,L)
        grad=pack((dF-obj*F)/a,(dG-obj*G)/b)
        if best[4]==0:best[2]=obj
        best[4]+=1
        best[0]=max(best[0],obj)
        if max(np.linalg.cond(F),np.linalg.cond(G))<3.e6:
            S1=np.kron(np.eye(D),np.linalg.inv(F))@(U*np.sqrt(s))
            S2=np.kron(np.eye(L),np.linalg.inv(G).conj().T)@(T.conj().T*np.sqrt(s))
            # Pay for any factorization residual by its nuclear norm.
            gap=H.hs(V-S1@S2.conj().T)
            upper=np.sqrt(cost(S1,D)*cost(S2,L))+np.sqrt(min(V.shape))*gap
            if best[4]==1:best[3]=upper
            best[1]=min(best[1],upper)
        return -obj,-grad
    x=pack(left,right)
    if iterations:
        minimize(fun,x,method="L-BFGS-B",jac=True,options={"ftol":1.e-13,"gtol":3.e-8,"maxiter":iterations})
    else:fun(x)
    assert best[0]<=best[1]+1.e-7*max(1,best[1])
    return best

def test_gradient():
    V,D,R,L,M=realign(1,1,1,.55,.8,.5)
    A=np.array([[.3,.02j],[-.05j,.6]],dtype=complex)
    B=np.eye(M)+.01j
    E=np.array([[.25,-.3j],[0,0]])
    F=np.eye(M)*.1j
    P=np.kron(np.eye(D),A)
    Q=np.kron(np.eye(L),B)
    U,s,T=svd(P@V@Q,full_matrices=False)
    dA=H.marginal(U@T@(V@Q).conj().T,D)
    dB=H.marginal((P@V).conj().T@U@T,L)
    a=np.vdot(E,dA).real+np.vdot(F,dB).real
    f=lambda h:svdvals(scale(A+h*E,V,B+h*F,D,L)).sum()
    assert abs((f(1.e-5)-f(-1.e-5))/2.e-5-a)<1.e-7

NAMES="index l s r h beta t lower upper flat flat_upper calls beta0_lower beta0_upper zero_time_lower zero_time_upper".split()
def run(index,it=36):
    h,b=H.GROUPS[index%20]
    l,s,r=[(1,1,1),(1,2,1),(2,1,2),(1,3,1),(2,2,2)][index//20]
    t=s*(.15,.5,1.,1.75)[(index%20)//5]
    t*=(-1)**(index%2)
    val=test(*realign(l,s,r,h,b,t),it)
    base=test(*realign(l,s,r,h,0,t),it)
    quiet=test(*realign(l,s,r,h,b,0),it)
    # At zero time the exact optimum is determined by the two Gibbs
    # matrices, including the bonds removed at the new cut.
    C=weights(r,h,b,-.5)
    gamma=weights(s+r,h,b,1.)
    zero=np.sqrt(maxval(C@H.marginal(gamma,2**s)@C))
    assert quiet[0]-1.e-7<zero<quiet[1]+1.e-7
    assert base[0]>=1-1.e-7
    return [index,l,s,r,h,b,t,*val,*base[:2],*quiet[:2]]

if __name__=="__main__":
    test_gradient()
    if len(sys.argv)==1:print(run(12,10))
    else:
        for j in range(int(sys.argv[2]),int(sys.argv[3])):
            ans=run(j)
            assert len(ans)==len(NAMES)
            with (Path(sys.argv[1])/("cert%03d.csv"%j)).open("x",encoding="utf8",newline="") as f:
                w=csv.writer(f,lineterminator="\n")
                w.writerow(NAMES)
                w.writerow(ans)
            print(j,ans[7:9],flush=True)
