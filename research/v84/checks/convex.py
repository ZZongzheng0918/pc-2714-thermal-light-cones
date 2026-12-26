"""Adaptive delay optimization on short chains with thermal prefix measurements."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, norm, store, chain, projection, gibbs, argparse

def study():
    yield ("case step h beta horizon transport source initial uniform "
           "power lower_grid lower_cont residual move variational "
           "slab_error null_fraction sample_gap").split()
    for case in range(100):
        h=.13+2.2*((case*17)%100)/100
        beta=.1+.88*((case*37+12)%100)/100
        T=.32+6.1*((case*41+3)%100)/100
        ops,J,fields=chain(3,2.5,h)
        H=sum(J.values())+sum(fields)
        val,U=np.linalg.eigh(H.real)
        omega=(val[:,None]-val).ravel()
        change=np.kron(U,U)
        om=gibbs(H,beta)
        xi=(U.T@(1j*ops[0][1])@om@U).real.ravel()
        zeta=(U.T@ops[0][2]@om@U).real.ravel()
        source=norm(xi+omega*zeta/(2*h))
        assert source<1.e-11
        mats=[]
        transport=0.
        for i in [1,2]:
            col,err,_,_=projection(3,J,fields,list(range(i)),beta,steps=24)
            B=change.T@col.real
            Q=np.eye(64)-B@B.T
            transport=max(transport,err)
            L=[]
            for (a,b),V in J.items():
                if a<i<=b:
                    D=(U.T@V@U).real
                    D=np.kron(D,np.eye(8))-np.kron(np.eye(8),D.T)
                    L.append(1j*(Q@D-D@Q))
            mats.append(L)
        mats=np.array(mats)
        count=25
        delays=np.linspace(0,T,count)
        times=T*(np.arange(16)-7.5)/4
        r=(1+(times/(1+T))**2)**-2
        r=r/norm(r)
        t=times[None,:]-delays[:,None]
        phase=np.exp(1j*t.reshape(-1,1)*omega)
        out=((phase*xi)@mats.swapaxes(-1,-2))*phase.conj()
        out=out.reshape(2,2,count,16,64)*r[None,None,None,:,None]
        raw=out[:,:,0].sum(axis=1)
        blocks=raw.reshape(2,4,4,64).mean(axis=2)
        slab_error=abs(norm(raw)**2-4*norm(blocks)**2-
                       norm(raw.reshape(2,4,4,64)-blocks[:,:,None,:])**2)
        null_fraction=norm(blocks[:,:,abs(omega)<1.e-10])**2/max(1.e-30,norm(blocks)**2)
        assert slab_error<1.e-10 and null_fraction<=1+1.e-10
        out=out.reshape(2,2*count,-1)
        gram=(out@out.conj().swapaxes(-1,-2)).real
        # Linear interpolation of each scalar support function has error
        # bounded by mesh^2/8 times the supremum of its second derivative.
        d2=norm(mats*(omega[:,None]-omega)**2,axis=(-2,-1)).sum(axis=1)
        step_error=(T/(count-1))**2/8*d2
        def apply(x):
            return np.einsum('ijk,ik->ij',gram,x)
        def power(x):
            return np.sum(x*apply(x))
        x=np.zeros((2,2*count))
        x[:,::count]=1
        initial=power(x)
        unif=np.ones_like(x)/count
        uniform=power(unif)
        if uniform<initial:
            x=unif.copy()
        best=best_grid=0.
        for step in range(100):
            u=apply(x)
            value=np.sum(x*u)
            spot=u.reshape(2,2,count).argmin(axis=2)
            target=np.zeros_like(x)
            target[np.arange(2)[:,None],spot+np.arange(2)*count]=1
            gap=value-np.sum(target*u)
            error=np.sqrt(np.maximum(0,np.sum(x*u,axis=1)))@step_error
            best_grid=max(best_grid,value-2*gap)
            best=max(best,value-2*(gap+error))
            direction=target-x
            dd=power(direction)
            move=np.clip(gap/dd,0,1) if dd>1.e-17 else 0.
            y=x+move*direction
            new=power(y)
            variational=abs(new-value+2*move*gap-move**2*dd)
            assert -1.e-9<=gap and best<=best_grid+1.e-9
            assert best_grid<=new+1.e-9 and new<=value+1.e-9
            assert variational<1.e-9 and abs(y.sum()-4)<1.e-9 and y.min()>-1.e-12
            yield [case,step,h,beta,T,transport,source,initial,uniform,new,
                   best_grid,best,new-best_grid,move,variational,slab_error,
                   null_fraction,error]
            x=y

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    store("convex",study(),p.parse_args().record)
