"""Three sites, true marginal Sylvester projections, current split and spectral filter."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, norm, store, chain, gibbs, argparse, dag

def study():
    yield ("case step h beta time drop01 drop12 drop23 loss1 loss2 "
           "pythagoras current_error split_error pressure_error "
           "schur_error upper_transfer lower_transfer signed_high residual").split()
    for case in range(100):
        beta=.09+1.2*((13*case+21)%100)/100
        h=.05+2.3*((31*case+3)%100)/100
        ops,J,fs=chain(3,2.5,h)
        H=sum(J.values())+sum(fs)
        eig,U=np.linalg.eigh(H.real)
        om=gibbs(H,beta)
        rho=om@om
        def inner(x,y):
            return np.trace(rho@dag(x)@y).real
        def diff(x):
            return 1j*(H@x-x@H)
        def proj(i):
            a,b=2**i,2**(3-i)
            def partial(X):
                return np.trace(X.reshape(a,b,a,b),axis1=1,axis2=3)
            gamma=partial(rho).real
            d,V=np.linalg.eigh(gamma)
            def solve(G):
                M=V.T@partial(rho@G+G@rho)@V
                return np.kron(V@(M/(d[:,None]+d))@V.T,np.eye(b))
            return solve
        # The full-prefix projection is exactly the identity.
        P=[proj(i) for i in range(3)]+[lambda x:x]
        omega=eig[:,None]-eig
        src=U.T@ops[0][1]@U
        # At b=32 the physical energy differences are in the pass band.
        assert abs(omega).max()<32
        W=.3*np.log(2)/beta
        r=np.clip(omega/W-1,0.,1.)
        raise_filter=r*r*(3-2*r)
        V=J[0,1]+J[0,2]
        Vup=U@(raise_filter*(U.T@V@U))@U.T
        Vlow=V-Vup
        # Finite-memory test: check convergence of the logarithmic mean
        # evaluated at a very polarized qubit.  No small exponent is formed.
        weights=np.exp(-beta*(eig-eig.min()))
        weights/=weights.sum()
        for step in range(100):
            t=(step-50)*.11
            G=U@(np.exp(1j*t*omega)*src)@U.T
            C=[p(G) for p in P]
            changes=[p(diff(G)) for p in P]
            q=np.array([inner(x,x) for x in C])
            drop=np.diff(q)
            py=max(abs(inner(C[k+1]-C[k],C[k+1]-C[k])-drop[k]) for k in range(3))
            losses=[]
            err=0.
            for i in [1,2]:
                loss=-2*inner(C[i],changes[i])
                losses.append(loss)
                cross=sum(A for (a,b),A in J.items() if a<i<=b)
                x,y=G-C[i],C[i]-C[0]
                value=2*inner(x,1j*(cross@y-y@cross))
                err=max(err,abs(value-loss))
            X,Y=G-C[1],C[1]-C[0]
            high=2*np.trace(rho@X@Y@Vup).imag
            residual=-2*np.trace(rho@X@(V@Y-Y@Vlow)).imag
            split=abs(losses[0]-high-residual)
            schur=max(norm(p(C[i])-C[i]) for i,p in enumerate(P))
            length=50*1.07**step
            logratio=np.log(weights[:,None])-np.log(weights)
            kernel=(weights[:,None]-weights*np.exp(-length))/(length+logratio)/(1+np.exp(-length))
            pressure=abs(length*(kernel*abs(U.T@C[1]@U)**2).sum()-q[1])
            assert pressure<=max(abs(omega).max()*beta/(length-beta*abs(omega).max()),1.e-12)+1.e-10
            assert min(drop)>-1.e-10 and max(py,err,split,schur)<1.e-9,(case,step,drop,py,err,split,schur)
            yield [case,step,h,beta,t,*drop,*losses,py,err,split,pressure,
                   schur,norm(Vup@om),norm(Vlow@om),high,residual]

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    store("prefix",study(),p.parse_args().record)
