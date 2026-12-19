"""Check the population, internal and signed real-basis currents in Sections 20-22."""
from pathlib import Path
import sys,csv,time
sys.path.insert(0,str(Path(__file__).resolve().parent))
import bands as b
from bands import np,H
from tails import logm

def partition(beta,h,s,d,dk,a,j,size):
    e,U=np.linalg.eigh(H.chain(3,h)[0])
    prob=np.exp(-beta*(e-e[0]))
    prob=prob/prob.sum()
    N=8//size
    pop=internal=cin=cap=entropy=0.
    F=np.zeros_like(s.real)
    eta=max(e[z+size-1]-e[z] for z in range(0,8,size))
    for z in range(0,8,size):
        sl=slice(z,z+size)
        Q=prob[sl].sum()
        V=np.kron(U[:,sl],np.eye(2))
        S=b.herm(V.T@s@V)
        T=b.herm(V.T@d@V)
        p=np.trace(S).real
        r=S/p
        E=np.trace(r.reshape(size,2,size,2),axis1=0,axis2=2)
        L=logm(r)-logm(np.kron(np.diag(prob[sl]/Q),E))
        pop-=np.trace(T).real*np.log(Q)
        internal+=H.pairing(T,L)
        cin+=H.pairing(S,L)
        cap+=2*p*np.log(size)
        entropy+=p*np.log(p/Q)
        t,Y=np.linalg.eigh(S.real)
        assert t[0]>0
        W=V@Y
        F+=(W*(np.log(t)+beta*e[sl].mean()))@W.T
    full=H.pairing(d,F)
    cross=H.pairing(dk,F)
    assert abs(pop)<=a*(entropy+np.log(N))+1.e-7
    assert abs(internal)<=a*(cin+np.log(2))+1.e-7
    assert cin<=cap+beta*eta+1.e-7
    assert abs(j-pop-internal)<=3*a*np.log(2*N)+1.e-7
    assert abs(j-full)<=a*(np.log(4*N)+beta*eta)+1.e-7
    assert abs(full-cross)<=4*eta+1.e-7
    return [size,N,eta,pop,internal,entropy,cin,j-pop-internal,full,cross,j-full,full-cross]

def trial(i,data=None):
    n,h,beta=H.GRID[i]
    if data is None:data=b.sector(n,h)
    gamma=H.gibbs(H.chain(3,h)[0],beta)[0]
    z=H.chain(n,h)[1]
    x=n-3
    K=np.zeros(len(z))
    kernels=[]
    for m in range(1,x+1):
        for l in range(x):
            for r in range(x,n):
                if max(x-l,r-x+1)==m:
                    K+=z[:,l]*z[:,r]*(r-l)**-2.5
        kernels.append(np.repeat(K.copy(),2))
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
        L=logm(s)-logm(np.kron(gamma,E))
        j=H.pairing(d,L)
        vals=[]
        for k in kernels:
            B=W*k.reshape(-1,16,1)
            C=(1-eps)*np.einsum("aij,ajk->ik",B@Z,W.conj().transpose(0,2,1))
            dk=1j*(C-C.conj().T)
            vals.append(H.pairing(dk,L))
        R=np.kron(H.chain(3,h)[0],np.eye(2))
        check=np.linalg.norm(d-dk-1j*(R@s-s@R))
        assert check<1.e-8 and abs(j-vals[-1])<1.e-8
        for size in (1,2,4,8):
            item=[i,n,h,beta,key,a,j,*vals[:3],check,*partition(beta,h,s,d,dk,a,j,size)]
            assert len(item)==len(COL)
            rows.append(item)
    return rows

COL=("index n h beta where rate current range1 range2 range3 check size bins width pop internal "
     "kl cost remainder measured crossing delta internal_error").split()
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
            with (Path(sys.argv[1])/("pop%03d.csv"%i)).open("x",encoding="utf8",newline="") as f:
                w=csv.writer(f,lineterminator="\n")
                w.writerow(COL)
                w.writerows(ans)
            print(i,round(time.monotonic()-tic,2),flush=True)
