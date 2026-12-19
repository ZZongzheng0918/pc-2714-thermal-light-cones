"""Check the local filtered energy witness and grouped canonical probabilities."""
from pathlib import Path
import sys,csv,time
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bands import H,np,sector

def trial(i,data=None):
    n,h,beta=H.GRID[i]
    if data is None:data=sector(n,h)
    x,U,y,V=data
    e=np.r_[x,y]
    u=np.exp(-beta*(e-e.min()))
    u/=u.sum()
    mean=u@e
    var=u@((e-mean)**2)
    r=len(x)
    p,q=u[:r],u[r:]
    w=x[:,None]-y[None,:]
    f=w*np.exp(-w**2)
    dx=np.zeros((r,r))
    dy=np.zeros((r,r))
    total=0.
    for j in range(n):
        # Z is off diagonal in the global spin-flip parity decomposition.
        Z=(U.T*H.chain(n,h)[1][:r,j])@V
        v=f*Z
        dx+=-Z@v.T-(np.exp(beta*w)*v)@Z.T
        dy+=Z.T@v+(np.exp(-beta*w)*v).T@Z
        weights=p[:,None]+q[None,:]
        assert abs(np.sum(weights*w**2*Z**2)-4*h*h)<1.e-8
        total+=np.sum((p[:,None]*np.exp(beta*w)+q[None,:]*np.exp(-beta*w))*Z**2*w*f)
    avg=p@np.diag(dx)+q@np.diag(dy)
    cov=(p*x)@np.diag(dx)+(q*y)@np.diag(dy)
    norm=p@np.sum(dx**2,axis=0)+q@np.sum(dy**2,axis=0)
    assert abs(avg)<1.e-8 and abs(cov+total)<1.e-8 and total>0
    lower=total**2/norm
    assert 0<lower<=var+1.e-8
    worst=0.
    for t in (-beta/2,-beta/3,beta/4,beta/2):
        z=u*np.exp(t*(e-mean))
        psi=np.log(z.sum())
        z/=z.sum()
        center=z@e
        width=2*np.sqrt(z@((e-center)**2))
        inside=abs(e-center)<=width
        mass=u[inside].sum()
        assert z[inside].sum()>=.75-1.e-8
        err=abs(-np.log(mass)-t*(center-mean)+psi)
        assert err<=abs(t)*width+np.log(4/3)+1.e-8
        worst=max(worst,err)
    return [i,n,h,beta,var/n,lower/n,avg,cov+total,total/n,norm/n,worst]

COL="index n h beta variance lower avg residual covariance norm worst".split()
if __name__=="__main__":
    if len(sys.argv)==1:print(trial(12))
    else:
        last=None
        tic=time.monotonic()
        for i in range(int(sys.argv[2]),int(sys.argv[3])):
            n,h,beta=H.GRID[i]
            if last!=(n,h):
                H.chain.cache_clear()
                data=sector(n,h)
                last=n,h
            row=trial(i,data)
            with (Path(sys.argv[1])/("heat%03d.csv"%i)).open("x",encoding="utf8",newline="") as f:
                w=csv.writer(f,lineterminator="\n")
                w.writerow(COL)
                w.writerow(row)
            print(i,round(time.monotonic()-tic,2),flush=True)
