"""Ordered signed displacement and magnetic tests on small spin chains."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, norm, dag, store, argparse
from gibbs import setup
from functools import lru_cache

def groups(n,g,q):
    out={}
    for j in range(n+1):
        out.setdefault((j+q)//g,[]).append(j)
    return [(v[0],v[-1]+1) for v in out.values()]

def kernels(n,t):
    # Matrices of forward offsets before antisymmetrization.
    ans=[]
    g=t
    while True:
        o=np.zeros((n+1,n+1))
        for q in range(g):
            ls=groups(n,g,q)
            for h,w in ([(1,1)] if not ans else [(2,2),(3,1)]):
                for (a,b),(l,r) in zip(ls,ls[h:]):
                    o[l:r,a:b]+=w/t
        ans.append(o)
        if len(ans)>1:
            if 2*g>=n: break
            g*=2
        elif g>=n: break
    j=np.arange(n+1)
    err=norm(sum(ans)-sum(ans).T-(j[:,None]-j)/t)
    assert err<2.e-11
    return ans,err

def spline():
    yield "cuts step shells residual".split()
    for n in list(range(1,27))+[31,33,60,65,90,127,151,203]:
        for t in [1,2,3,4,7,16,32]:
            s,e=kernels(n,t)
            yield n,t,len(s),e

def physical():
    yield "sites field beta lag speed_sign shift signed adjacent forward backward error wrong_sign nonnested".split()
    for n in [4,5,6]:
        for h in [.36,1.07]:
            for b in [.44,1.2]:
                V,w,tau,proj,frame,ops=setup(n,h,b)
                m=n-1
                def pieces(X):
                    grid=[np.zeros_like(X)]+[proj(j,X) for j in range(1,n)]+[X]
                    return [B-A for A,B in zip(grid,grid[1:])]
                def charge(X):
                    return sum(norm(X-proj(j,X))**2 for j in range(1,n))
                def apply(z,u,r):
                    arr=[tau(u,y) for y in pieces(z)]
                    return sum(pieces(sum(a*x for a,x in zip(line,arr)))[j] for j,line in enumerate(r))
                defect=norm(frame(1)-frame(2)@(dag(frame(2))@frame(1)))
                for t in [1,2]:
                    (l,*ks),_=kernels(m,t)
                    k=sum(ks,np.zeros_like(l))
                    for sign in [-1,1]:
                        for offset in [0.,.43,1.4]:
                            X=tau(offset,V)
                            U=sign*t
                            Y=tau(U,X)
                            d=(charge(Y)-charge(X))/t
                            adj=np.vdot(Y,apply(X,U,l-l.T)).real
                            forward=np.vdot(Y,apply(X,U,k)).real
                            backward=np.vdot(X,apply(Y,-U,k)).real
                            e=abs(d-adj-forward+backward)
                            assert e<2e-10
                            yield n,h,b,t,sign,offset,d,adj,forward,backward,e,abs(d-adj-forward-backward),defect

def make_filter(n,setup_data,nu,beta):
    V,w,tau,P,frame,ops=setup_data
    # One mean per cut, d=1 and N=2. Use full normalized B and no time smoothing.
    maps=[]
    for j in range(1,n-1):
        Z=sum((j+1-i)**(-2.5)*ops[i][2] for i in range(j))
        s=np.diag(Z).real/norm(Z,2)
        z=(.5*(s[:,None]-s)+.5*np.tanh(beta*nu/4)*(s[:,None]+s)).ravel()
        A=frame(j)
        if j>1: A=A-frame(j-1)@(dag(frame(j-1))@A)
        B=A*z[:,None]
        R=np.linalg.qr(B,mode="r")
        maps.append(R@dag(frame(j)))
    return np.vstack(maps)

def spectral():
    yield "sites beta field lag frequency cutoff value tested_norm projection_norm cold_norm reconstruction".split()
    for n in [4,5]:
        for beta in [.55,1.12]:
            for h in [.41,1.2]:
                data=setup(n,h,beta)
                V,w,tau,P,frame,ops=data
                def piece(A,j):
                    a=0 if not j else P(j,A)
                    b=A if j==n-1 else P(j+1,A)
                    return b-a
                for nu in [0.,.8,-1.1]:
                    f=make_filter(n,data,nu,beta)
                    _,s,v=np.linalg.svd(f,full_matrices=False)
                    for lag in [1,2]:
                        ks,_=kernels(n-1,lag)
                        R=sum(ks[1:],np.zeros_like(ks[0]))
                        X=tau(.5,V)
                        Y=tau(lag,X).ravel()
                        arr=[tau(lag,piece(X,j)) for j in range(n)]
                        Z=sum(piece(sum(a*x for a,x in zip(row,arr)),j) for j,row in enumerate(R)).ravel()
                        test=norm(f@Z)
                        for delta in [.03,.13,.31,.66]:
                            vh=v[s>=delta,:]
                            proj=lambda x:dag(vh)@(vh@x)
                            Yh=proj(Y)
                            C=Y-Yh
                            ep=norm(proj(Z))
                            ec=norm(f@C)
                            err=abs(np.vdot(Y,Z)-np.vdot(C,Z)-np.vdot(Yh,Z))
                            assert ep*delta<=test+1e-10
                            assert ec<=delta*norm(C)+1e-10
                            assert abs(np.vdot(Yh,Z))<=norm(Y)*test/delta+1e-10 and err<1e-10
                            yield n,beta,h,lag,nu,delta,norm(Z),test,ep,ec,err

def exponents():
    # Log coordinates permit a check of the power comparisons at large scales.
    yield "q log2_t width_ratio velocity_power omega_loss initial_loss drift_gap rare_gap sum_gap log2_drift_margin log2_rare_margin log2_sum_margin".split()
    for q in [4,6,12,32,100]:
        for N in [32,128,512,2048,8192]:
            for rho in [127/128,.995,1.]:
                for exponent in [.1,.35,.75,1.]:
                    a=exponent/(32*q)
                    om=(8*q+6)*a
                    initial=3*q*a
                    residual=1-q/(32*q)+(1/rho-1)
                    gap=1-2/100-residual
                    rare=1-2/100-om-.5
                    cost=rho/100-1.5/300
                    assert gap>0 and rare>0 and cost>0 and initial<1-2/100
                    yield q,N,rho,a,om,initial,gap,rare,cost,N*rho*gap,N*rho*rare,N*cost

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    args=p.parse_args()
    for table in (spline,physical,spectral,exponents):
        store(table.__name__,table(),args.save)
