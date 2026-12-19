"""Laplace averaging, order derivatives and conditional costs on the same bands."""
from pathlib import Path
import sys,csv,time
sys.path.insert(0,str(Path(__file__).resolve().parent))
import bands as b
from bands import np,H

class Smoothed(b.Candidate):
    def analyze(self,Y,a):
        # The exact transform of (a/2)*exp(-a*abs(s)) at energy difference w.
        Z=Y/(1+(self.freq/a)**2)
        D=1j*self.freq*Z
        res=min(np.linalg.eigvalsh(b.herm(Z+sign*D/a))[0] for sign in (-1,1))
        assert res>-1.e-9
        nr=max(np.linalg.norm(b.herm(Z*np.exp(1j*u*self.freq)-Z),2)
               for u in (-.25,.25))
        J,Q,d,_,_=self.assess(Z)
        margin=np.inf
        var=np.inf
        for z,j in zip(self.parts,J):
            A=b.herm(z.push(Z))
            B=b.herm(z.push(D))
            # The same isotropic admixture as in the search is stationary.
            S=(1-1.e-10)*A+1.e-10*np.eye(z.R)/z.R
            L,_=b.log_deriv(S,B)
            K=L+z.energy
            value=H.pairing(S,K)
            sd=np.sqrt(max(0,H.pairing(S,K@K)-value**2))
            var=min(var,sd-abs(j)/a)
            for r in (-1,1):
                T=S+r*(1-1.e-10)*B/a
                assert np.linalg.eigvalsh(b.herm(T))[0]>0
                LL=b.log_deriv(T,np.zeros_like(T))[0]
                gap=H.pairing(T,LL+z.energy)-value-r*j/a
                assert abs(gap-H.pairing(T,LL-L))<1.e-7
                margin=min(margin,gap,np.log(2)-gap)
        assert margin>-1.e-7 and var>-1.e-7
        return [a,res,nr,d,*J,*Q,margin,var]
def trial(i,data=None):
    n,h,beta=H.GRID[i]
    if data is None:data=b.sector(n,h)
    ans=[]
    for where in ("top","thermal","tight"):
        v,V=b.states(data,beta,where)
        A=Smoothed(n,h,beta,v,V)
        init=A.search()
        X=A.optimal
        j0=A.assess(X)[0]
        assert np.max(abs(j0-np.array(init[3:6])))<1.e-8
        for scale in (1.,.25,.0625):
            row=[i,n,h,beta,where,v[-1]-v[0],scale,*j0,*A.analyze(X,(v[-1]-v[0])*scale)]
            assert len(row)==len(COL)
            ans.append(row)
    return ans

COL=("index n h beta where width scale I0 I1 I2 rate order motion density J0 J1 J2 Q0 Q1 Q2 gap variance_margin").split()
if __name__=="__main__":
    if len(sys.argv)==1:
        print(trial(10)[-1])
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
            with (Path(sys.argv[1])/("smooth%03d.csv"%i)).open("x",encoding="utf8",newline="") as f:
                w=csv.writer(f,lineterminator="\n")
                w.writerow(COL)
                w.writerows(ans)
            print(i,round(time.monotonic()-tic,2),flush=True)
