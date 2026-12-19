"""Periodized reflection test, pressure, ground-state coercivity and low frequencies."""
import importlib.util,sys,time,itertools,csv,math
from pathlib import Path
spec=importlib.util.spec_from_file_location("filters",Path(__file__).with_name("frequency.py"))
f=importlib.util.module_from_spec(spec)
spec.loader.exec_module(f)
sp=f.sp
import numpy as np
from scipy.linalg import eigh,eigvalsh
from scipy.special import logsumexp,zeta
def ring(d,h):
    # Diagonal chosen so that the alternating vector is null.
    assert d%2==0
    kappa=4*(1-2**(-2.5))*zeta(2.5,1.)
    t=np.arange(d)
    dist=(t[:,None]-t[None,:])%d
    K=np.zeros((d,d))
    for j in range(1,d):
        K[dist==j]=(zeta(2.5,j/d)+zeta(2.5,1-j/d))/d**2.5
    K[np.diag_indices(d)]=kappa-K[0].sum()
    assert np.linalg.norm(K@((-1.)**t))<1.e-10
    c=K[:d//2,d//2:][:,::-1]
    assert eigvalsh(c)[0]>-1.e-11
    ar=np.arange(1<<d)
    Z=1.-2.*((ar[:,None]>>t)%2)
    H=sp.ising(d,h)
    H[np.diag_indices(len(H))]=np.sum((Z@K)*Z,axis=1)/2
    return H,Z,K
def reflection(d,h,beta,b):
    H,Z,K=ring(d,h)
    n=d//2
    f0=logsumexp(-beta*eigvalsh(H))
    half=1<<n
    # The right half is reflected and spin-reversed relative to the left labels.
    def val(L,R):
        m=np.r_[L,-R[::-1]]
        B=H.copy()
        B[np.diag_indices(len(H))]+=.5*m@K@m-Z@(K@m)
        return logsumexp(-beta*eigvalsh(B))
    z=b*(1.-2.*((np.arange(half)[:,None]>>np.arange(n))%2))
    A=np.array([[val(a,r) for r in z] for a in z])
    gap=2*A-np.diag(A)[None,:]-np.diag(A)[:,None]
    assert gap.max()<1.e-8 and abs(A.max()-f0)<1.e-8
    return A.size
def scan(d,h,betas,meshes):
    H=sp.ising(d,h)
    e,V=eigh(H,driver="evd")
    M=np.array([d-2*i.bit_count() for i in range(1<<d)])
    m=V.T@(M[:,None]*V)
    w=e[:,None]-e[None,:]
    kappa=4*(1-2**(-2.5))*zeta(2.5,1.)
    C=2*zeta(1.5,1.)
    # Largest eigenvalue of kappa M^2/(2d) - (H-E0)
    X=-H.copy()
    X[np.diag_indices(len(X))]+=e[0]+kappa*M*M/(2*d)
    vmax=eigvalsh(X,subset_by_index=[len(e)-1,len(e)-1])[0]
    assert vmax<=C+np.sqrt(kappa*h)+1.e-8
    fields=(.13,.83,1.7)
    fld={}
    for t in fields:
        A=H.copy()
        A[np.diag_indices(len(A))]-=t*M
        fld[t]=eigvalsh(A,driver="evd")
    for beta in betas:
        p0=logsumexp(-beta*e)
        wt=np.exp(-beta*e-p0)
        gap=max((logsumexp(-beta*fld[t])-p0)/beta-d*t*t/(2*kappa) for t in fields)
        assert gap<=C+1.e-8
        for eta in meshes:
            N=f.cut(2*abs(w/eta)-3)*m
            E,O=eigh(N,driver="evd")
            P=O[:,abs(E)>=.5*d]
            base=np.dot(wt,np.sum(P*P,axis=1))
            m2=np.dot(wt,np.sum(N**2,axis=1))
            exact=np.sum(m**2,axis=1)@wt
            assert m2<=exact+1.e-8
            assert base*(.5*d)**2<=m2+1.e-8
            # Direct frequency response of the lowest normalized state.
            near=np.linalg.norm(N[:,0])**2
            assert near<=2*d*(C+np.sqrt(kappa*h))/kappa+1.e-8
            yield [d,h,beta,eta,vmax,gap,near,base,m2,exact]
COL="d h beta eta coercivity pressure ground_near price_near thermal_near thermal_raw".split()
def main():
    if len(sys.argv)==1:
        print("Periodic fields and reflection",reflection(4,.63,.71,.42))
        print("Uniform field and smooth-frequency checks",len(list(scan(5,.63,(.71,2.),(.1,.5)))))
    else:
        print("Periodic field choices",sum(reflection(d,h,beta,b) for d,h,beta,b in itertools.product((4,6),(.25,.63,1.),(.71,4.),(.13,.83))))
        tic=time.monotonic()
        with Path(sys.argv[1]).open("x",encoding="utf8",newline="") as out:
            w=csv.writer(out,lineterminator="\n")
            w.writerow(COL)
            for d,h in itertools.product(range(4,12),(.25,.63,1.)):
                w.writerows(scan(d,h,(.71,2.,4.),(.1,.4,1.)))
                out.flush()
                print(d,h,round(time.monotonic()-tic,1),flush=True)
if __name__=="__main__":main()
