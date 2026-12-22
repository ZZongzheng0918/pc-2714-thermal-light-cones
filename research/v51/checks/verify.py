"""Finite diagnostics for research note 51. No inference about the large-chain limit."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse,chain,unitary
from gibbs import setup
from functools import lru_cache

def close(x,y=0,tol=3e-9):
    gap=float(np.max(np.abs(x-y)))
    assert np.isfinite(gap) and gap<tol,gap
    return gap

def inner(x,y):
    return np.vdot(x,y).real

def herm(A):
    return (A+dag(A))*.5

@lru_cache(None)
def data(n,h,beta):
    raw,om,tau,_,frame,ops=setup(n,h,beta)
    _,bonds,fields=chain(n,2.5,h)
    H=sum(bonds.values())+sum(fields)
    P=[frame(i)@dag(frame(i)) for i in range(1,n)]
    Q=[np.eye(4**n)-r for r in P]
    return raw.ravel(),H,P,Q,ops

@lru_cache(None)
def logref(n,h,beta):
    _,bb,ff=chain(n,2.5,h)
    H=sum(bb.values())+sum(ff)
    return -beta*H-np.log(np.exp(-beta*np.linalg.eigvalsh(H)).sum())*np.eye(2**n)

def cost(x,n,h,beta,cut):
    # Keep the entire column space when making the suffix into the row index.
    A=x.reshape(2**cut,2**(n-cut),2**n).transpose(1,0,2).reshape(2**(n-cut),-1)
    L=logref(n-cut,h,beta)
    U,s,V=np.linalg.svd(A,full_matrices=False)
    K=(U*(2*s*np.log(np.maximum(s,1e-300))))@V-L@A
    F=inner(A,K)
    p=inner(A,A)
    D=F-p*np.log(max(1e-300,p))
    assert D>-1e-9
    return D,F,K.reshape(2**(n-cut),2**cut,2**n).transpose(1,0,2).ravel()

def spinU(H,time):
    V=unitary(H,time)
    return np.kron(V,V.conj())

def ledger():
    yield ("field","start","steps","test_order","commutator","current","lost_strip",
           "added_strip","jump","identity","loss_residual","cross_slack","signed_drop")
    n=4
    for h in (.45,1.1):
        raw,H,P,Q,_=data(n,h,.71)
        U=spinU(H,.46)
        for shift in (.37,1.43,3.17):
            for count in (3,6,10):
                for rev in (0,1):
                    y=spinU(H,shift)@raw
                    lo=lambda k: (2*k)//count
                    hi=lambda k: 2+k//count
                    def interval(a,b):
                        return sum(Q[a:b],np.zeros_like(U))
                    start=inner(y,interval(lo(0),hi(0))@y)
                    current=lost=added=jump=res=paid=slack=drop=comm=0.
                    for k in range(count):
                        A=interval(lo(k),hi(k+1))
                        added+=inner(y,interval(hi(k),hi(k+1))@y)
                        val=inner(y,A@y)
                        y=U@y
                        current+=inner(y,A@y)-val
                        for R in [P[2],Q[0]][::1-2*rev]:
                            new=R@y
                            e=y-new
                            diff=inner(new,A@new)-inner(y,A@y)
                            err=close(diff,-inner(e,A@e)-2*inner(e,A@new))
                            res=max(err,res)
                            drop+=inner(e,A@e)
                            jump+=diff
                            paid+=norm(e)**2
                            cm=norm(A@R-R@A,2)
                            comm=max(comm,cm)
                            slack+=2*cm*norm(y)*norm(e)-abs(2*inner(e,A@new))
                            y=new
                        lost+=inner(y,interval(lo(k),lo(k+1))@y)
                    end=inner(y,interval(lo(count),hi(count))@y)
                    res=max(res,close(current,end-start+lost-added-jump))
                    loss=close(norm(y)**2+paid,1.)
                    assert comm>1e-8 and slack>=-1e-9
                    yield h,shift,count,rev,comm,current,lost,added,jump,res,loss,slack,drop

def reflection():
    yield "sites","field","t","start","reverse","moment","zero","tail","cross","law_mass"
    for n in (2,3):
        for h in (.45,1.1):
            raw,H,P,Q,_=data(n,h,.71)
            A=sum(Q)
            for time in (.13,.85,2.2):
                U=spinU(H,time)
                W=herm((dag(U)@A@U-A)/time)
                l,S=np.linalg.eigh(W)
                reverse=close(W@U.conj(),-U.conj()@W.conj())
                for t in (-2.35,.5,2.6):
                    x=spinU(H,t)@raw
                    y=spinU(H,-t-time)@raw
                    mass=abs(dag(S)@x)**2
                    mass2=abs(dag(S)@y)**2
                    pos=np.maximum(0,l)
                    err=close(mass@pos**2+mass2@pos**2,norm(W@x)**2)
                    z=close(mass@pos,0.5*(inner(x,W@x)+mass@abs(l)))
                    knots=np.unique(np.r_[0.,pos])
                    mid=(knots[1:]+knots[:-1])/2
                    val=np.diff(knots)@((l[None,:]>=mid[:,None])@(l*mass))
                    area=close(val,mass@pos**2)
                    assert abs(val)>1e-9
                    yield n,h,time,t,reverse,err,z,area,val,close(sum(mass),1.)

def entropy():
    yield ("field","cut","label","power","orientation","small_norm","price_ratio",
           "cost_identity","rank_gradient","grad_check","future","modular_defect")
    rng=np.random.default_rng(512714)
    n=3
    for h in (.5,1.12):
        beta=.91
        raw,H,P,Q,_=data(n,h,beta)
        V=spinU(H,.68)
        for cut in (0,1,2):
            fn=lambda z:cost(z,n,h,beta,cut)
            for label,R in enumerate(P,1):
                z=rng.normal(size=4**n)+1j*rng.normal(size=4**n)
                a,b=R@z,z-R@z
                a/=norm(a)
                b/=norm(b)
                for power in (0,2,4,6):
                    for orientation in (-1,1):
                        y=a+1j*10.**(-power)*b
                        y/=norm(y)
                        if orientation==-1:
                            y=dag(y.reshape(2**n,-1)).ravel()
                        r=R@y
                        s=y-r
                        D,F,K=fn(y)
                        D1,F1,K1=fn(r)
                        D2,F2,K2=fn(s)
                        p1,p2=norm(r)**2,norm(s)**2
                        residual=close(D1+D2-D,F1+F2-F-p1*np.log(p1)-p2*np.log(p2))
                        ratio=abs(D1+D2-D)/np.sqrt(p1*p2)
                        grad=R@K1+K2-R@K2-K
                        gradcheck=close(grad,R@(K1-R@K)+(np.eye(len(R))-R)@(K2-K+R@K))
                        v=rng.normal(size=y.shape)+1j*rng.normal(size=y.shape)
                        v/=norm(v)
                        if power==0:
                            def diff(x):
                                return fn(R@x)[1]+fn(x-R@x)[1]-fn(x)[1]
                            eps=1e-5
                            gradcheck=max(gradcheck,close((diff(y+eps*v)-diff(y-eps*v))/(2*eps),
                                                          2*inner(v,grad),1e-6))
                        future=close(fn(V@r)[0]-fn(V@y)[0],D1-D+(fn(V@r)[0]-D1)-(fn(V@y)[0]-D))
                        yield h,cut,label,power,orientation,norm(s),ratio,residual,norm(grad),gradcheck,future,norm(K1-R@K)

def sharp():
    yield "reference","sign","angle","defect","ratio","wrong_price","residual"
    for p in (.18,.31,.43):
        logdiag=np.log([p,1-p])
        e=np.array([1.,1.])/np.sqrt(2.)
        f=np.array([1.,-1.])/np.sqrt(2.)
        fn=lambda z:-(abs(z)**2)@logdiag
        for sign in (1,-1):
            for a in (.24,.04,.007,.001,.0001,1e-6):
                r=e*np.cos(a)
                s=sign*f*np.sin(a)
                delta=fn(r)+fn(s)-fn(r+s)
                ratio=abs(delta)/(norm(r)*norm(s))
                err=close(delta,sign*np.log(p/(1-p))*np.sin(a)*np.cos(a))
                yield p,sign,a,delta,ratio,abs(delta)/norm(s)**2,err

def restart():
    yield ("field","mark","step_count","trial","order","free","observed",
           "lookahead_sum","jump_identity","mass_residual","price","cs_slack","rejected_entropy")
    n=3
    beta=.77
    for h in (.89,1.45):
        raw,H,P,Q,_=data(n,h,beta)
        dt=.42
        Us=[spinU(H,i*dt) for i in range(10)]
        for cut in (0,1,2):
            D=lambda y:cost(y,n,h,beta,cut)[0]
            for count in (2,4,9):
                for trial in (.23,1.13):
                    for reverse in (1,-1):
                        x=spinU(H,trial)@raw
                        y=x
                        base=D(Us[count]@x)
                        gain=price=lost=budget=discarded=0.
                        for k in range(count):
                            y=Us[1]@y
                            A=Us[count-k-1]
                            for R in [P[1],Q[0]][::reverse]:
                                t=R@y
                                z=y-t
                                gain+=D(A@t)-D(A@y)
                                discarded+=D(z)
                                price+=norm(y)*norm(z)
                                budget+=(1+(count-k-1)*dt)*norm(y)*norm(z)
                                lost+=norm(z)**2
                                y=t
                        slack=np.sqrt(2*count*lost)-price
                        assert slack>=-1e-10
                        residual=close(gain,D(y)-base)
                        mass=close(lost+norm(y)**2,1)
                        yield h,cut,count,trial,reverse,base,D(y),gain,residual,mass,budget,slack,discarded

def shell():
    yield ("sites","field","shift","spin_side","receiver","rotation","groups",
           "shell_residual","price_slack","coefficient_slack","moment","coherence")
    for n in (3,4):
        for h in (.72,1.17):
            raw,H,P,Q,ops=data(n,h,1.05)
            # A physical dressed row with the receiver strictly outside its prefix.
            row=P[n-3]@Q[0] if n==4 else P[0]
            for time in (.37,1.73):
                y=(row@(spinU(H,time)@raw)).reshape(2**n,-1)
                for side in (-1,1):
                    for receiver in (n-1,n,n+3):
                        for rot in (-.41,.85):
                            V=unitary(H,rot)
                            parts={}
                            S=np.zeros_like(V)
                            sq=0.
                            for j in range(n-2):
                                d=receiver-j
                                r=2**(d.bit_length()-1)
                                B=(V@ops[j][2]@dag(V))/d**2.5
                                S+=B
                                parts[r]=parts.get(r,0)+B
                                sq+=norm(B@y if side==1 else y@B)**2
                            action=lambda B:B@y if side==1 else y@B
                            total=norm(action(S))**2
                            sep=sum(r*norm(action(B))**2 for r,B in parts.items())
                            assert total<=2*sep+1e-10
                            charge=min(r**(-4)-sum((receiver-j)**(-5) for j in range(n-2) if r<=receiver-j<2*r) for r in parts)
                            assert charge>-1e-10
                            yield n,h,time,side,receiver,rot,len(parts),close(S,sum(parts.values())),2*sep-total,charge,total,total-sq

def rounding():
    yield "times","threshold","slope","offset","count","terminal","lost","recovery","density_error","rounding"
    # One-dimensional commuting positions with nonintegral threshold motion.
    for count in (37,121,512):
        for q in (.31,1.44,2.35,3.83):
            for w in (1.,2.,4.):
                for b in (.09,.38,.72):
                    t=np.arange(count+1)
                    a=np.floor(b+q*t)
                    x=b+w*t
                    p=np.floor(x)
                    weight=np.maximum(p-a,0)
                    lost=np.minimum(np.maximum(p[1:]-a[:-1],0),np.diff(a))
                    direct=np.maximum(p[1:]-a[:-1],0)-weight[:-1]
                    error=close(sum(direct),weight[-1]-weight[0]+sum(lost))
                    if w>q:
                        close(sum(direct)/count,w)
                    else:
                        assert sum(direct)<=4+q/(q-w)+1e-8
                    grid=(np.arange(8192)+.5)/8192
                    k=count//3
                    exact=np.floor(grid+q*k)-np.floor(grid+q*(k-1))
                    discrepancy=abs(exact.mean()-q)
                    assert discrepancy<=2/8192
                    yield count,q,w,b,sum(direct)/count,weight[-1]/count,sum(lost)/count,error,discrepancy,close(sum(np.diff(a)),a[-1]-a[0])

def chaincost():
    yield ("beta","field","cut","end","rotation","orientation","pass","mass",
           "strip","cross_term","budget","identity","boundary_slack")
    n=4
    def marg(x,cut):
        A=x.reshape(2**cut,2**(n-cut),-1).transpose(1,0,2).reshape(2**(n-cut),-1)
        return A@dag(A)
    def masslog(A):
        s=np.linalg.eigvalsh(herm(A))
        s=s[s>0.]
        return s@np.log(s)
    for beta in (.53,1.15):
        for h in (.72,1.27):
            raw,H,P,Q,_=data(n,h,beta)
            for a,b in ((0,1),(0,3),(1,2),(1,3),(2,3)):
                A=logref(n-a,h,beta)
                B=np.kron(logref(b-a,h,beta),np.eye(2**(n-b)))
                C=np.kron(np.eye(2**(b-a)),logref(n-b,h,beta))
                cap=2*beta*sum((j-i)**(-2.5) for i in range(a,b) for j in range(b,n))
                for u in (.31,1.21):
                    v=spinU(H,u)@raw
                    for side in (-1,1):
                        for which,R in enumerate((Q[0],P[0])):
                            x=(R@v).reshape(2**n,-1)
                            y=(x if side>0 else dag(x)).ravel()
                            p=inner(y,y)
                            r,t=marg(y,a),marg(y,b)
                            direct=masslog(r)-masslog(t)-inner(r,B)
                            corr=inner(r,A-B-C)
                            Da,Db=[cost(y,n,h,beta,m)[0] for m in (a,b)]
                            err=close(direct-Da+Db,corr)
                            assert direct>-1e-9 and abs(corr)<=p*cap+1e-9
                            yield beta,h,a,b,u,side,which,p,direct,corr,p*cap,err,p*cap-abs(corr)

def past():
    # Intentionally close labels to expose noncommutation on small chains.
    yield ("field","start","direction","original","lags","type","telescope",
           "decomposition","commutator","omission_slack","nesting_error",
           "reordering","coherence","difference")
    n=4
    for h in (.49,1.13):
        raw,H,P,Q,_=data(n,h,.83)
        I=np.eye(4**n)
        A=sum(Q)
        R=P[1]
        comm=A@R-R@A
        jac=A@comm-comm@A
        err=close(A@A@R-R@A@A,2*comm@A+jac)
        nonnest=norm(Q[2]@P[0],2)
        assert nonnest>1e-7
        for t in (.42,1.13):
            x=spinU(H,t)@raw
            for reverse in (1,-1):
                U=spinU(H,reverse*.38)
                for obs in (0,1):
                    for count in (2,4,7):
                        for kind in (0,1):
                            steps=[(P[2] if i%2 else Q[0])@U if obs else U for i in range(count)]
                            G=[(P[2-kind],Q[0]) if i%2 else (P[2],Q[1-kind]) for i in range(count)]
                            C=P[2]@Q[0]
                            def run(mask,swap=False):
                                y=x
                                for i,B in enumerate(steps):
                                    y=B@y
                                    if i>=mask:
                                        F,D=G[i]
                                        y=(D@F if swap else F@D)@y
                                return C@y
                            orig,loc=run(count),run(0)
                            y=x
                            V=C
                            gap=0.
                            lost=0.
                            for B in steps:
                                v=U@y
                                y=B@y
                                lost+=norm(y-v)**2
                            slack=count*lost-norm(y-np.linalg.matrix_power(U,count)@x)**2
                            assert slack>=-1e-10
                            diff=np.zeros_like(x)
                            pieces=[]
                            for i in reversed(range(count)):
                                z=x
                                for B in steps[:i+1]:
                                    z=B@z
                                F,D=G[i]
                                left,right,corr=(I-D)@z,(I-F)@z,-(I-F)@(I-D)@z
                                gap=max(gap,close(z-F@D@z,left+right+corr))
                                part=V@(left+right+corr)
                                gap=max(gap,close(part,run(i+1)-run(i)))
                                diff+=part
                                pieces.append(part)
                                V=V@F@D@steps[i]
                            yield (h,t,reverse,obs,count,kind,close(orig-loc,diff),gap,err,slack,
                                   nonnest,norm(loc-run(0,True)),norm(diff)**2-sum(norm(b)**2 for b in pieces),norm(diff))

def regions():
    yield ("sites","field","order","rounds","mask","variation","flow","jump",
           "ledger","omitted_diag","cross","band_error","mass")
    n=3
    for h in (.53,1.39):
        raw,H,P,Q,_=data(n,h,.9)
        U=spinU(H,.55)
        A=sum(Q)
        for order in (1,-1):
            for count in (3,8,11):
                for kind in (1,2,3):
                    sets=[({k%2} if kind==1 else ({0,1} if (k%kind) else {1})) for k in range(count)]
                    masks=[sum(Q[i] for i in S) for S in sets]
                    y=spinU(H,1.8)@raw
                    flow=drift=join=jump=variation=diagonal=cross=0.
                    initial=inner(y,masks[0]@y)
                    for k,G in enumerate(masks):
                        if k:
                            join+=inner(y,(G-masks[k-1])@y)
                            variation+=len(sets[k]^sets[k-1])
                        z=U@y
                        gain=lambda B:inner(z,B@z)-inner(y,B@y)
                        flow+=gain(G)
                        drift+=gain(A)-gain(G)-gain(A-G)
                        y=z
                        for R in [Q[0],P[1]][::order]:
                            z=R@y
                            e=y-z
                            jump+=inner(z,G@z)-inner(y,G@y)
                            diagonal+=inner(e,G@e)
                            cross+=2*inner(e,G@z)
                            y=z
                    end=inner(y,masks[-1]@y)
                    residual=max(close(end-initial,flow+jump+join),close(jump,-diagonal-cross))
                    assert abs(join)<=variation+1e-9 and diagonal<=max(map(len,sets))+1e-8
                    yield n,h,order,count,kind,variation,flow,jump,residual,diagonal,cross,close(drift),norm(y)**2

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    flags=p.parse_args()
    for f in (ledger,reflection,entropy,sharp,restart,shell,rounding,regions,chaincost,past):
        store(f.__name__,f(),flags.save)
