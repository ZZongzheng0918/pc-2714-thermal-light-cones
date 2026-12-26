"""Two observation singular values and reconstruction of a cut packet."""
from pathlib import Path
import argparse,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import chain,gibbs,np,dag,norm,store,projection
from verify import settings

def reconstruct():
    yield ("case h beta T step s omega min_cubic witness_cubic first_power residual error "
           "certificate identity rank_gap inverse_bad quadratic_test_norm carrier_mass").split()
    for case,h,beta,T in settings():
        n=4
        ops,J,f=chain(n,2.5,h)
        H=(sum(J.values())+sum(f)).real
        e,U=np.linalg.eigh(H)
        Om=gibbs(H,beta).real
        w=(e[:,None]-e).ravel()
        prefix=np.eye(len(e))
        cols=[]
        for a,b,c in ops:
            cols.extend((U.T@(1j*prefix@op@Om)@U).ravel() for op in (b,c))
            prefix=prefix@a
        Y=np.array(cols).T
        G=np.linalg.qr(Y,mode="reduced")[0]
        def outside(C):
            return C-G@(dag(G)@C)
        W=np.kron(U,U)
        def cut(i):
            c=projection(n,J,f,range(i),beta,steps=24)[0]
            return W.T@(c@dag(c)).real
        D=cut(3)-cut(1)
        angle=np.exp(1j*T*np.linspace(-1,1,21)[:,None]*w)
        pulse=(angle*Y[:,0])@D.T
        E=outside(1j*w[:,None]*G)
        A=dag(G)@(w[:,None]*G)
        for step in range(1,101):
            s=10**(-2.25+1.65*(step-1)/99)
            phase=np.exp(1j*s*w)
            r=outside(phase[:,None]*G)
            a=np.linalg.svd(r,compute_uv=False)[-1]/s**3
            # Z at the source escapes only at second order. Cancel that term.
            b=Y[:,1]-1j*s*w*Y[:,1]/2
            high=norm(outside(phase*b))/norm(b)/s**3
            low=norm(outside(phase*Y[:,0]))/s
            omega=(-1+2*step/100)*abs(w).max()
            v=np.exp(-1j*omega*T*np.linspace(-1,1,21))@pulse/21
            q=outside(v)
            L=w-omega
            C=L[:,None]*G
            sv=np.linalg.svd(C,compute_uv=False)[-1]
            pinv=np.linalg.pinv(C)
            rec=q-G@(pinv@(L*q))
            value=norm(L*v)
            error=norm(rec-v)
            cert=norm(rec-v+G@(pinv@(L*v)))
            bad=norm(q+G@(pinv@(L*q))-v)
            inv=norm(pinv@((w[:,None]**2)*G),ord=2)
            assert cert<1e-8 and error*sv<=value+1e-9
            assert min(a,sv,low)>1e-7 and high+1e-6>=a
            yield (case,h,beta,T,step,s,omega,a,high,low,value,error,cert,
                   norm(dag(C)@C-(dag(E)@E+dag(A-omega*np.eye(len(A)))@(A-omega*np.eye(len(A))))),
                   sv,bad,inv,norm(v)**2)
if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    store("reconstruct",reconstruct(),parser.parse_args().record)
