"""Energy-window and parity check for the positive physical effect."""
import importlib.util,sys,csv
from pathlib import Path
spec=importlib.util.spec_from_file_location("spectrum",Path(__file__).with_name("spectrum.py"))
sp=importlib.util.module_from_spec(spec)
spec.loader.exec_module(sp)
import numpy as np
from scipy.linalg import eigvalsh,svdvals

def matrix(n,h):
    vals=[]
    for f,(w,V) in zip((1,-1),sp.blocks(n,h)):
        S=np.vstack((V,f*V[::-1]))/np.sqrt(2.)
        assert np.linalg.norm(sp.ising(n,h)@S-S*w)<1.e-9
        vals.append((f,w,S))
    return vals

def compute(n,h,betas,times):
    gap=2
    p=n-4-gap
    spec=matrix(p,h)
    idx=np.arange(0,2**n,16)
    ev=sp.blocks(n,h)
    for t in times:
        U=sp.rows(ev,t,idx)
        M=sp.rows(ev,t/2,idx)
        M[:,(np.arange(M.shape[1])&8)!=0]*=-1
        for name,B in (("free",U),("pulse",sp.evolve_rows(ev,t/2,M))):
            for beta in betas:
                G=sp.effect(B,p,sp.parts(n-p,h,beta)[0])
                assert np.linalg.norm(G-G[::-1,::-1])<1.e-10
                top=eigvalsh(G)[-1]
                wmin=min(x[1].min() for x in spec)
                z=sum(np.exp(-beta*(w-wmin)).sum() for f,w,S in spec)
                for delta in (1.,.125,.01):
                    best=(-1.,)
                    sup,norm,cost=0.,0.,0.
                    for f,w,S in spec:
                        A=S.T@G@S
                        sup=max(sup,eigvalsh(A)[-1])
                        k=np.floor(w/delta).astype(int)
                        for j in np.unique(k):
                            ix=np.flatnonzero(k==j)
                            val=eigvalsh(A[np.ix_(ix,ix)])[-1]
                            wt=np.exp(-beta*(w[ix]-wmin)).sum()/z
                            best=max(best,(val,f,j,len(ix),wt))
                        theta=.05
                        Ew=np.exp(theta*(w[:,None]-w[None,:]))
                        norm=max(norm,svdvals(Ew*A)[0])
                        # For each offset the norm is the maximum over its blocks.
                        # Use a finite Frobenius upper bound to check the localization.
                        offsets=k[:,None]-k[None,:]
                        r=int(np.ceil((2.+h*t)/delta))
                        tail=np.linalg.norm(np.where(abs(offsets)>r,A,0.),"fro")
                        cost=max(cost,tail)
                    assert abs(top-sup)<2.e-10 and best[0]<=top+2.e-10
                    assert top<=(2*r+1)*best[0]+cost+1.e-10
                    assert norm>=top-1.e-10
                    yield [n,h,beta,gap,t,name,delta,top,*best,norm,r,cost]
def main():
    if len(sys.argv)==1:
        a=list(compute(9,.63,[.71],[.2,2.]))
        assert len(a)==12
        print("Energy bands and both parity sectors checked",len(a))
        return
    with Path(sys.argv[1]).open("x",encoding="utf8",newline="") as f:
        w=csv.writer(f,lineterminator="\n")
        w.writerow("n,h,beta,gap,t,protocol,delta,maximum,band,parity,index,rank,weight,tilted,r,tail_fro".split(","))
        for n in (9,10,11,12):
            for h in (.63,.25,1.):
                w.writerows(compute(n,h,[.15,.71,2.,4.],[.5,2.,8.,12.,16.]))
                f.flush()
                print(n,h,flush=True)
if __name__=="__main__":main()
