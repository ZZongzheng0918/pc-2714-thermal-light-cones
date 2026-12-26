"""Solve a convex one-sided comparison on coherent carrier subspaces."""
from pathlib import Path
import sys,argparse
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify import env,settings,np,store,dag,norm
def positive(A):
    d,v=np.linalg.eigh((A+dag(A))*.5)
    return (v*np.maximum(0.,d))@dag(v)
def trials():
    yield "case h beta T step rank lower upper gap baseline min_slack norm_G least_G dual_norm sign_share".split()
    for j,h,beta,T in settings():
        W,w,v,p,f,k,D,sw,*_=env(h,beta)
        # The same three packet columns for both sides. Real Gaussian frequency window.
        carr=np.array([-1.,0.,1.])*np.pi/T
        X=np.exp(-.075*(T*(w[:,None]-carr))**2)*v[:,None]
        ts=T*np.linspace(.13,.87,9)
        wave=X[None,:,:]*np.exp(1j*ts[:,None,None]*w[None,:,None])/3
        # Forward emission across a dressed cut into a common signal component.
        L=(D@wave).reshape(-1,3)
        M=((1j*(D*w-w[:,None]*D))@wave).reshape(-1,3)
        G=dag(L)@L
        J=(dag(L)@M+dag(M)@L)/2
        el,U=np.linalg.eigh(G)
        assert el.min()>1e-12
        R=np.zeros_like(G)
        best,ub=0.,norm(M)**2
        for i in range(1,101):
            R=positive(R+(J-(G@R+R@G)/2)/el.max())
            Y=L@R
            gap=J-(G@R+R@G)/2
            # Add the minimum column-space correction giving this positive increment.
            P=positive(gap)
            A=Y+L@np.linalg.solve(G,P)
            slack=np.linalg.eigvalsh((dag(L)@A+dag(A)@L)/2-J).min()
            assert slack>-1e-8
            val=2*np.trace(R@J).real-norm(Y)**2
            best=max(best,val)
            ub=min(ub,norm(A)**2)
            assert -1e-8<ub-best and best<=norm(M)**2+1e-8
            dd,V=np.linalg.eigh(R)
            num=np.diag(dag(V)@J@V).real
            den=np.diag(dag(V)@G@V).real
            # Optimize *all* positive dual eigenvalues in this same basis.
            direct=(np.maximum(num,0.)**2/den).sum()
            assert direct+1e-8>val and direct<ub+1e-8
            best=max(best,direct)
            yield j,h,beta,T,i,sum(dd>1e-10),best,ub,ub-best,norm(M)**2,slack,el[-1],el[0],norm(R),best/norm(M)**2
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    store("coherent",trials(),p.parse_args().record)
