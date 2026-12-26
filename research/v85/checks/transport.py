"""Coherent time means and signed Gibbs-pressure changes on three physical sites.

The middle leaf is Q_1 P_2. Its spin multiplier is a diagnostic for
interval synthesis. Large-chain masks and asymptotic constants are not used.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, store, chain, projection, gibbs, argparse


def adj(A):
    return A.conj().swapaxes(-1,-2)


def mass(A):
    return (abs(A)**2).sum(axis=(-2,-1))


def slog(p):
    return p*np.log(np.maximum(p,1.e-300))


def suffix_stats(W,probe):
    """Slot density matrices and normalized last-spin X coordinates."""
    states=np.stack((W@adj(W),adj(W)@W),axis=-3)
    weights=mass(W)[...,None]
    normal=states/np.maximum(weights[...,None,None],1.e-50)
    moments=(normal*probe).sum(axis=(-2,-1)).real
    # Both last-spin matrices commute with spin flip by global parity.
    red=np.trace(normal.reshape(*normal.shape[:-2],4,2,4,2),axis1=-4,axis2=-2)
    odd=np.maximum(abs(red[...,0,0]-red[...,1,1]),
                   abs(red[...,0,1]-red[...,1,0]))
    assert odd.max()<3.e-8 and (abs(moments)<=1.+1.e-10).all()
    return weights, normal, np.clip(moments,-1.,1.)


def iso_cost(weights,x,h,beta):
    p=(1.+x)/2
    return weights*(slog(p)+slog(1.-p)+beta*h*x+np.log(2*np.cosh(beta*h)))


def pressure2(H,probe,beta,x):
    """True last-site restricted pressure by parity and a scalar Legendre test.

    For a target commuting with X_3, product-flip averaging the field
    cannot decrease the objective. A scalar identity field cancels.
    Compute the maximum over c X_3 by bracketing the scalar derivative.
    """
    n=len(H)
    # Orthogonal decomposition into even and odd global parity sectors.
    first=np.eye(n)[:,:n//2]
    parity=np.array([(first+first[::-1])/np.sqrt(2),
                     (first-first[::-1])/np.sqrt(2)])
    A=adj(parity)@(-beta*H.real)@parity
    B=adj(parity)@probe.real@parity
    logZ=np.log(np.exp(np.linalg.eigvalsh(A)).sum())
    def tilt(u):
        d,V=np.linalg.eigh(A+u[:,None,None,None]*B)
        mx=d.max(axis=(-2,-1))
        ex=np.exp(d-mx[:,None,None])
        den=ex.sum(axis=(-2,-1))
        dx=((B@V)*V).sum(axis=-2)
        return mx+np.log(den)-logZ,(dx*ex).sum(axis=(-2,-1))/den
    target=x.ravel()
    grid=np.r_[-2.**np.arange(20,3,-1),np.linspace(-8.,8.,513),
               2.**np.arange(4,21)]
    slope=tilt(grid)[1]
    assert np.diff(slope).min()>-5.e-13
    pos=np.searchsorted(np.maximum.accumulate(slope),target)
    assert pos.min()>0 and pos.max()<len(grid)
    lo,hi=grid[pos-1],grid[pos]
    for _ in range(20):
        c=(lo+hi)/2
        phi,m=tilt(c)
        high=(m>target)
        hi=np.where(high,c,hi)
        lo=np.where(high,lo,c)
    # Concavity bounds the optimizer gap by distance times residual slope.
    residual=abs(m-target)
    gap=residual*(hi-lo)
    assert gap.max()<1.e-9
    return (target*c-phi).reshape(x.shape),gap.max(),residual.max()


def study():
    yield ("case step h beta duration shift transport normalization coherent_ratio "
           "order_min mixture_slack leaf_error entropy total_drop measured_drop "
           "signed_change entropy_ratio global_shift suffix_shift "
           "overlap identity_error global_drift legendre_gap slope_error").split()
    for case in range(100):
        h=.21+1.74*((13*case+7)%100)/100
        beta=.12+.76*((37*case+6)%100)/100
        duration=.65+4.35*((19*case+9)%100)/100
        origin=.35+3.7*((43*case+11)%100)/100
        ops,J,fields=chain(3,2.5,h)
        H=sum(fields)+sum(J.values())
        energy,U=np.linalg.eigh(H.real)
        logZ=np.log(np.exp(-beta*energy).sum())
        om=gibbs(H,beta)
        xi=1j*ops[0][1]@om
        X3=ops[2][0].real
        Z1=ops[0][2].real
        proj=[]
        err=0.
        for i in (1,2):
            cols,res,_,_=projection(3,J,fields,list(range(i)),beta,steps=24)
            err=max(err,res)
            proj.append((cols@adj(cols)).real)
        P1,P2=proj
        tree=np.array([P1@P2,P2-P1@P2,np.eye(64)-P2])
        B=tree[1]
        def evolve(t,W):
            phase=np.exp(1j*t[...,None]*energy)
            Y=U.T@W@U
            return U@(Y*phase[...,None]*phase.conj()[...,None,:])@U.T
        clocks=origin+duration*(np.arange(5)+.5)/5
        X=evolve(clocks,xi)
        rec=(X.reshape(5,-1)@B.T).reshape(5,8,8)
        masked=Z1@rec-.5*rec@Z1
        emitted=(masked.reshape(5,-1)@B).reshape(5,8,8)
        source=evolve(-clocks,emitted)
        weights=(1.+((clocks-origin)/duration)**2)**-2
        source=source*weights[:,None,None]
        scale=mass(source).mean()
        source/=np.sqrt(scale)
        mean=source.mean(axis=0)
        ratio=mass(mean)
        assert scale>1.e-14 and 1.e-14<ratio<1+1.e-10
        shifts=origin+duration*np.linspace(-1.,2.,100)
        parts=evolve(shifts[:,None],source[None,:,:,:])
        combined=parts.mean(axis=1)
        Z=combined/np.sqrt(ratio)
        leaves=(Z.reshape(100,64)[:,None,:]@tree.transpose(0,2,1)[:,None,:,:]
                ).reshape(3,100,8,8).swapaxes(0,1)
        wp,rp,xp=suffix_stats(parts,X3)
        allw,rho,x=suffix_stats(np.concatenate((Z[:,None],leaves),axis=1),X3)
        wc,rc,xc=allw[:,0]*ratio,rho[:,0],x[:,0]
        diff=(rp*wp[...,None,None]).mean(axis=1)-rc*wc[...,None,None]
        # Full-slot matrix order implies order after tracing out the prefix.
        order=np.linalg.eigvalsh(diff).min(axis=(1,2))
        cost=iso_cost(wp,xp,h,beta).mean(axis=1)
        # Mixing the coherent mean with its positive remainder costs binary entropy.
        slack=(cost-iso_cost(wc,xc,h,beta)-slog(ratio)-slog(max(0.,1-ratio))).min(axis=-1)
        ent=slog(np.maximum(np.linalg.eigvalsh(rho),0.)).sum(axis=-1)
        d0=ent+beta*(rho*H.real).sum(axis=(-1,-2)).real+logZ
        d2,gap,resid=pressure2(H,X3,beta,x)
        assert np.min(d0-d2)>-1.e-8 and np.min(d2)>-1.e-8
        leaf=allw[:,1:,0]
        leaf_error=abs(leaf.sum(axis=1)-1)
        entropy=-slog(leaf).sum(axis=1)
        def pair(d):
            total=d.sum(axis=2)
            return total[:,0],(total[:,1:]*leaf).sum(axis=1)
        total,measured=pair(d0-d2)
        change=measured-total
        g0,l0=pair(d0)
        g2,l2=pair(d2)
        grad0=l0-g0
        grad2=l2-g2
        identity=abs(change-grad0+grad2)
        drift=abs(g0-g0[0])
        # The first cut is global. There is no spatial enlargement at this size.
        overlap=np.maximum(0.,d0[:,0].min(axis=0)-d2[:,0].max(axis=0)).sum()
        assert order.min()>-1e-10 and slack.min()>-1e-10
        assert max(leaf_error.max(),identity.max(),drift.max())<1e-9
        assert overlap<=total.min()+1e-9
        for step in range(100):
            i=step
            yield [case,step,h,beta,duration,shifts[i],err,scale,ratio,order[i],
                   slack[i],leaf_error[i],entropy[i],total[i],measured[i],change[i],
                   abs(change[i])/(1+entropy[i]),grad0[i],grad2[i],overlap,
                   identity[i],drift[i],gap,resid]


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    store("transport",study(),p.parse_args().record)
