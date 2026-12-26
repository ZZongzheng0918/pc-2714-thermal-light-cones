"""Numerical checks of the hypotheses and orders of the two observation bounds."""
from pathlib import Path
import argparse,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import chain,gibbs,np,dag,norm,store
from verify import settings

def observations():
    yield ("case h beta T step size time s first second ratio origin_order "
           "three_min exceptional_order gap_error gap_floor string_min first_good reversal").split()
    for case,h,beta,T in settings():
        x=case%2
        n=4+x
        ops,J,f=chain(n,2.5,h)
        H=(sum(J.values())+sum(f)).real
        e,U=np.linalg.eigh(H)
        Om=gibbs(H,beta).real
        w=(e[:,None]-e).ravel()
        def state(A):
            return (U.T@(1j*A@Om)@U).ravel()
        prefix=np.eye(len(e))
        cols=[]
        for a,b,c in ops[x:]:
            cols.extend((state(prefix@b),state(prefix@c)))
            prefix=prefix@a
        Y=np.array(cols).T
        assert norm((dag(Y)@Y).real-np.eye(len(cols)))<1e-8
        G=np.linalg.qr(Y,mode="reduced")[0]
        def outside(C):
            return C-G@(dag(G)@C)
        exc=[1] if x else [1,len(cols)-2]
        first=outside(1j*w[:,None]*Y)
        fg=np.linalg.svd(np.delete(first,exc,axis=1),compute_uv=False)[-1]
        low=np.linalg.svd(Y,compute_uv=False)[-1]
        field=sum(ops[j][2]/abs(j-x)**2.5 for j in range(n) if j!=x)
        gap=norm(w*Y[:,0])**2-4*h*h
        err=abs(gap-4*norm(field@Om)**2)
        assert max(err,norm(first[:,exc]))<1e-8 and min(low,fg,gap)>1e-6
        def R(t):
            v=Y[:,0]*np.exp(1j*w*t)
            return norm(v-Y@(dag(Y)@v).real)
        for step in range(1,101):
            s=10**(-3+2.4*(step-1)/99)
            t=0 if step%4==0 else T*np.cos(1.471*step)
            b,c=R(t),R(t+s)
            v=np.exp(1j*s*w)[:,None]
            stacked=np.vstack((outside(v*G),outside(v*v*G)))
            sing=np.linalg.svd(stacked,compute_uv=False)[-1]/s**2
            a=norm(outside(v[:,0]*Y[:,1]))/s**2
            rev=abs(b-R(-t))
            assert min(a,sing,(b+c)/s)>1e-7 and rev<1e-9
            yield (case,h,beta,T,step,n,t,s,b,c,(b+c)/s,R(s)/s,
                   sing,a,err,gap,low,fg,rev)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    store("observations",observations(),parser.parse_args().record)
