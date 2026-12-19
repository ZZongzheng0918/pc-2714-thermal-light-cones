"""Test the two spectral laws with a genuinely noncommuting passive density."""
from pathlib import Path
import sys,csv,time
sys.path.insert(0,str(Path(__file__).resolve().parent))
import bands as b
from bands import np,H

def logm(M):
    e,U=np.linalg.eigh(b.herm(M))
    assert e[0]>0
    return (U*np.log(e))@U.conj().T

def law(sigma,gamma):
    t,U=np.linalg.eigh(b.herm(sigma))
    r,V=np.linalg.eigh(b.herm(gamma))
    assert t[0]>0 and r[0]>0
    X=np.log(t)[None,:]-np.log(r)[:,None]
    p=abs(V.conj().T@U)**2*t[None,:]
    assert abs(p.sum()-1)<1.e-10
    assert abs(np.sum(p*np.exp(-X))-1)<1.e-9
    return X,p

def trial(i,data=None):
    n,h,beta=H.GRID[i]
    if data is None:data=b.sector(n,h)
    gamma=H.gibbs(H.chain(3,h)[0],beta)[0]
    ref=np.diag([.98,.02])
    rows=[]
    for key in ("top","thermal","tight"):
        v,V=b.states(data,beta,key)
        A=b.Candidate(n,h,beta,v,V)
        A.search()
        a=(v[-1]-v[0])/4
        Z=A.optimal/(1+(A.freq/a)**2)
        D=1j*A.freq*Z
        q=np.arange(len(v))
        u=.45+.11*q
        flags=np.stack([np.cos(u),np.sin(u)*np.exp(.47j*q)])
        W=(V[:,None,:]*flags[None,:,:]).reshape(-1,16,len(v))
        def push(M):
            return b.herm(np.einsum("aij,ajk->ik",W@M,W.conj().transpose(0,2,1)))
        eps=1.e-10
        s=(1-eps)*push(Z)+eps*np.eye(16)/16
        d=(1-eps)*push(D)
        tr=lambda x:np.trace(x.reshape(8,2,8,2),axis1=0,axis2=2)
        E=tr(s)
        assert np.linalg.norm(tr(d))<1.e-9
        comm=np.linalg.norm(E@ref-ref@E)
        G=np.kron(gamma,E)
        F=np.kron(gamma,ref)
        for sign in (-1,1):
            assert np.linalg.eigvalsh(s+sign*d/a)[0]>-1.e-8
        X,p=law(s,G)
        Y,q=law(s,F)
        L=logm(s)-logm(G)
        mu=np.sum(p*X)
        assert abs(mu-H.pairing(s,L))<1.e-8
        assert abs(np.sum(q*Y)-mu-H.pairing(E,logm(E)-logm(ref)))<1.e-8
        j=H.pairing(d,L)
        M=(X-mu)
        sd=np.sqrt(np.sum(p*M**2))
        assert abs(sd**2-H.pairing(s,L@L)+mu**2)<1.e-7
        assert abs(j)/a<=sd+1.e-7
        pos=np.sum(p*np.maximum(M,0))
        neg=np.sum(p*np.maximum(-M,0))
        assert abs(pos-neg)<1.e-9
        # At jumps of the left tail, and just above jumps of the right.
        # The exact constant here is sqrt(e/(1-exp(-1))).
        grid=np.unique(np.r_[1.001, X.ravel()/2, Y.ravel()])
        def slack(l):
            return np.sqrt(np.e/(1-np.exp(-1)))*np.exp(-l/2)+np.sqrt(q[Y>l].sum())-p[X>=2*l].sum()
        margin=min(slack(l) for l in grid if l>1.)
        assert margin>=-1.e-8
        t=pos/2
        item=[i,n,h,beta,key,comm,a,j,mu,sd,pos,p[M>=t].sum(),p[M<=-t].sum(),margin]
        assert len(item)==len(COL)
        rows.append(item)
    return rows

COL="index n h beta where comm rate current mean sd half_l1 positive negative margin".split()
if __name__=="__main__":
    if len(sys.argv)==1:
        for row in trial(10):print(row)
    else:
        last=None
        tic=time.monotonic()
        for i in range(int(sys.argv[2]),int(sys.argv[3])):
            n,h,beta=H.GRID[i]
            if last!=(n,h):
                H.chain.cache_clear()
                data=b.sector(n,h)
                last=n,h
            ans=trial(i,data)
            with (Path(sys.argv[1])/("tails%03d.csv"%i)).open("x",encoding="utf8",newline="") as f:
                w=csv.writer(f,lineterminator="\n")
                w.writerow(COL)
                w.writerows(ans)
            print(i,round(time.monotonic()-tic,2),flush=True)
