"""Moving marks in a saturated chain.
Compare the union of monotone schedules with the fixed marks. An optional
finite energy band is imposed BEFORE taking the span of the left images.
"""
from pathlib import Path
import importlib.util,csv,sys,time,itertools
spec=importlib.util.spec_from_file_location("sp",Path(__file__).with_name("spectrum.py"))
sp=importlib.util.module_from_spec(spec)
spec.loader.exec_module(sp)
import numpy as np
from scipy.linalg import eigh,expm
from functools import lru_cache
cache_blocks=lru_cache(maxsize=1)(sp.blocks)
def norm2(X):return np.vdot(X,X).real
def rotation(H,t):return expm(1j*t*H)
def z(n,i):return np.diag(1.-2.*((np.arange(1<<n)>>(n-1-i))%2))
def verify():
    n=6
    h=.63
    err=0.
    for marks in itertools.combinations_with_replacement((2,3,4),3):
        a=b=c=np.eye(1<<n)
        for j,x in enumerate(marks):
            t=[.2,-.3,.4][j]
            L=np.kron(rotation(sp.ising(x,h),t),np.eye(1<<(n-x)))
            R=np.kron(np.eye(1<<x),rotation(sp.ising(n-x,h),t))
            if j==1:
                L=z(n,x-1)@L
                R=z(n,x)@R
            a=L@R@a
            b=L@b
            c=R@c
        err=max(err,np.linalg.norm(a-b@c))
    assert err<1.e-11
    print("Ordered left and right products",10,"worst discrepancy",err)
def evolve(ev,Y,t):
    a,b=np.split(Y,2)
    c=[V@(np.exp(1j*t*e)[:,None]*(V.T@(a+s*b[::-1]))) for s,(e,V) in zip((1,-1),ev)]
    return np.vstack((c[0]+c[1],(c[0]-c[1])[::-1]))*.5
def run(n,h,beta,t,steps,rev,which):
    # Two intervening spins and a four-spin terminal test.
    l=n-6
    q=1<<(l+2)
    H=sp.ising(l,h)
    HM=sp.ising(2,h)
    HE=np.kron(H,np.eye(4))+np.kron(np.eye(1<<l),HM)
    w,Q=eigh(HE)
    wl,Vl=eigh(H)
    v=Vl[:,which:which+1] if which>=0 else Vl[:,which,None]
    e=wl[which]
    wc,Vc=eigh(HM)
    W=sp.parts(6,h,beta)[0]
    X=np.kron(v,W)
    ev=cache_blocks(n,h)
    if rev:
        X=evolve(ev,X,t)
        X*=(1.-2.*((np.arange(1<<n)>>(n-1-l))%2))[:,None]
        X=evolve(ev,X,-t/2)
        ts=[2*t/steps]*(steps//2)+[-t/steps]*(steps//2)
    else:
        X=evolve(ev,X,t)
        ts=[t/steps]*steps
    assert abs(norm2(X)-1.)<1.e-9
    A=X.reshape(q,16,-1)
    m=np.array([4-2*i.bit_count() for i in range(16)])
    AX=A.reshape(q,-1)
    JX=A[:,[0,-1]].reshape(q,-1)
    MX=(A*m[None,:,None]).reshape(q,-1)
    p=norm2(JX)
    f=norm2(MX)
    assert 16*p<=f+1.e-9
    # Work in the output energy basis for numerical stability.
    A0=Q.T@AX
    J0=Q.T@JX
    M0=Q.T@MX
    gamma=np.exp(beta*(e-w))/np.exp(-beta*wc).sum()
    U={(x,dt):np.kron(rotation(sp.ising(x,h),dt),np.eye(1<<(l+2-x))) for x in range(l,l+3) for dt in set(ts)}
    mats=[]
    fixed=[]
    for marks in itertools.combinations_with_replacement(range(l,l+3),steps):
        Y=np.kron(v,Vc)
        for j,(x,dt) in enumerate(zip(marks,ts)):
            if rev and j==steps//2 and marks[j-1]>l:
                Y=z(l+2,l)@Y
            Y=U[x,dt]@Y
        mats.append(Q.T@Y)
        if marks[0]==marks[-1]:fixed.append(mats[-1])
    for band in (0,1,2):
        # Use the same unit grid on input and output.
        mask=abs(np.floor((e+wc)[None,:]+.271828)-np.floor(w[:,None]+.271828))<=band
        trade=[]
        for name,Wlist in (("fixed",fixed),("moving",mats)):
            Y=np.hstack([R*mask for R in Wlist])
            # Build the span in descending input energy, as in the weighted dimension proof.
            # Enforce exact structural zeros before the SVD. Even invisible
            # roundoff on excluded rows is amplified by the Gibbs weights.
            B=np.zeros((q,0),dtype=complex)
            allowed=np.zeros(q,dtype=bool)
            for col in np.argsort(-wc):
                allowed|=mask[:,col]
                Xg=Y[:,col::4]
                for _ in range(2): Xg=Xg-B@(B.conj().T@Xg)
                if not np.any(allowed):continue
                V,d,_=np.linalg.svd(Xg[allowed],full_matrices=False)
                nadd=int(np.sum(d>2.e-9))
                if not nadd:continue
                C=np.zeros((q,nadd),dtype=complex)
                C[allowed]=V[:,:nadd]
                for _ in range(2):C=C-B@(B.conj().T@C)
                C[allowed]=np.linalg.qr(C[allowed],mode='reduced')[0]
                B=np.hstack([B,C])
            rank=B.shape[1]
            assert np.linalg.norm(B.conj().T@B-np.eye(rank))<1.e-9
            assert np.linalg.norm(Y-B@(B.conj().T@Y))<4.e-8
            cost=(np.sum(abs(B)**2,axis=1)*gamma).sum()
            assert cost<=len(Wlist)*np.exp(beta*(band+1))+1.e-7
            mass=norm2(B.conj().T@A0)
            hot=norm2(B.conj().T@J0)
            pair=norm2(B.conj().T@M0)
            assert hot<=p+1.e-9 and mass<=1.+1.e-9 and 16*hot<=pair+1.e-9
            assert abs(norm2(J0-B@(B.conj().T@J0))+hot-p)<1.e-9
            trade.append((mass,hot,rank))
            yield [n,l,h,beta,t,steps,int(rev),which,band,name,len(Wlist),rank,cost,p,mass,hot,f,pair]
        assert trade[1][0]+1.e-5>=trade[0][0] and trade[1][1]+1.e-5>=trade[0][1]
COL="n,l,h,beta,t,steps,reverse,source,band,marks,paths,rank,cost,prob,mass,joint,pair,pair_inside".split(",")
def schedule():
    for n in (9,10,11,12):
        for h in (.63,1.,.25):
            for beta in (.71,2.,4.):
                for t in (1.,4.,12.):
                    for rev in (False,True):
                        for which in (-1,1):
                            yield n,h,beta,t,4,rev,which
def main():
    verify()
    if len(sys.argv)==1:
        for rev in (False,True):assert len(list(run(9,.63,.71,2.,4,rev,-1)))==6
        print("Four bins, common energy span and signed pair checks passed")
    else:
        t0=time.monotonic()
        with Path(sys.argv[1]).open("x",encoding="utf8",newline="") as f:
            wt=csv.writer(f,lineterminator="\n")
            wt.writerow(COL)
            for i,a in enumerate(schedule(),1):
                wt.writerows(run(*a))
                f.flush()
                if i%12==0:print(i,"elapsed %.1f"%(time.monotonic()-t0),flush=True)
if __name__=="__main__":main()
