"""Independent small-system diagnostics for note 59."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from base import *

def traced(A,n,sites):
    rest=[i for i in range(n) if i not in sites]
    T=list(sites)+rest
    a,b=2**len(sites),2**len(rest)
    return np.trace(A.reshape((2,)*(2*n)).transpose(T+[x+n for x in T]).reshape(a,b,a,b),axis1=1,axis2=3)

def extend(A,n,sites):
    T=list(sites)+[i for i in range(n) if i not in sites]
    perm=np.arange(2**n).reshape((2,)*n).transpose(T).ravel()
    inv=np.argsort(perm)
    return np.kron(A,np.eye(2**(n-len(sites))))[np.ix_(inv,inv)]

def sample(a,seed):
    r=np.random.default_rng(seed)
    A=r.standard_normal((a,a))+1j*r.standard_normal((a,a))
    return A/norm(A,2)

def flag(m):
    labels=np.arange(2**m)
    z=1-2*((labels[:,None]>>np.arange(m))%2)
    return np.diag((z.sum(1)>=1).astype(float))

def center(T,red):
    a,b=T.shape[0]//len(red),len(red)
    return np.einsum('aibj,ji->ab',T.reshape(a,b,a,b),red)

def gram():
    yield ["beta","field","orientation","index","p","q","r","half_power","diagonal_slack","ordinary_gram","symmetric_gram","dual_error","commutator"]
    n=7
    for beta,h in ((.32,.61),(.93,.51),(1.1,1.4)):
        ops,J,fields=chain(n,2.5,-h)
        H=sum(J.values())+sum(fields)
        O=gibbs(H,beta)
        rho=O@O
        U=unitary(H,.63)
        V=U@ops[0][1]@dag(U)@O
        W=V@O
        for mode in range(3):
            gs,rows=[],[]
            for j,S in enumerate([[1,2,3],[4,5,6]]):
                B=sample(16,42+j)
                F=flag(3)
                Q=np.kron(I,F)
                E=extend(F,n,S)
                p=np.trace(rho@E).real
                q=np.trace(O@E@O@E).real
                A=[Q@B@Q,Q@B,B@Q][mode]
                Afull=extend(A,n,[0]+S)
                D=center(A,traced(rho,n,S))
                G=Afull-extend(D,n,[0])
                r=norm((dag(Afull) if mode==2 else Afull)@O)**2
                scale=p if mode==0 else p+r
                K=np.trace(O@dag(Afull)@O@Afull).real
                slack=(q if mode==0 else np.sqrt(q*r))-K
                assert slack>=-1e-10
                Z=traced(W,n,[0]+S)-np.kron(traced(W,n,[0]),traced(rho,n,S))
                Z=[Q@Z@Q,Q@Z,Z@Q][mode]
                err=abs(np.vdot(B,Z)-np.vdot(G@O,V))
                assert err<1e-10
                gs.append(G/np.sqrt(scale))
                rows.append([j,p,q,r,K,slack,err,norm(A@Q-Q@A)])
            norms=[]
            for mats in ([G@O for G in gs],gs):
                if not norms:
                    gram0=np.array([[np.vdot(x,y) for y in mats] for x in mats])
                else:
                    gram0=np.array([[np.trace(O@dag(x)@O@y) for y in mats] for x in mats])
                assert norm(gram0-dag(gram0))<1e-10
                eig=np.linalg.eigvalsh(gram0)
                assert min(eig)>-1e-10
                norms.append(max(eig))
            for row in rows:
                yield [beta,h,mode]+row[:6]+norms+row[6:]

def swap():
    yield ["n","beta","cut","slice","side","path_weight","error","connected_cost","full"]
    for n in (4,5,6):
        ops,J,fields=chain(n,2.5,-.69)
        H=sum(J.values())+sum(fields)
        L=[0,1]
        R=[n-2,n-1]
        F=flag(2)
        Q=np.kron(np.eye(4),F)
        C=extend(F@sample(4,n)@F,n,L)
        for beta in (.38,.96):
            O=gibbs(H,beta)
            for cut in range(2,n-1):
                K=sum(M for (i,j),M in J.items() if i<cut<=j)
                cost=sum(abs(M[0,0]) for (i,j),M in J.items() if i<cut<=j)
                P=gibbs(H-K,beta)
                red=traced(P@P,n,R)
                for sl in (0,1):
                    def test(A,B):
                        return np.trace(A@dag(C)@A@B if sl else A@A@dag(C)@B)
                    for mode in (0,1,2):
                        B=sample(16,16+n)
                        # Keep the earlier flag commuting for coincident slices.
                        if not sl:
                            q=np.kron(F,np.eye(4))
                            B=q@B@q
                        T=[Q@B@Q,Q@B,B@Q][mode]
                        A=extend(T,n,L+R)
                        priv=extend(center(T,red),n,L)
                        orig=extend(center(T,traced(O@O,n,R)),n,L)
                        err=abs(test(P,A)-test(P,priv))
                        assert err<1e-10
                        mass=np.exp(-2*beta*cost)*(np.exp(-beta*np.linalg.eigvalsh(H-K)).sum()/np.exp(-beta*np.linalg.eigvalsh(H)).sum())**2
                        assert 0<mass<=1+1e-10
                        diff=test(O,A-orig)
                        yield [n,beta,cut,sl,mode,mass,err,abs(diff),abs(test(O,A))]

def tilts():
    yield ["n","beta","h","power","threshold","p","q","q_over_p","opposite_ratio","lambda_min","lambda_max","gap","opposite_gap"]
    for n in range(3,9):
        a=np.arange(2**n)
        z=1-2*((a[:,None]>>np.arange(n))%2)
        for beta,h in ((.41,.7),(1.1,.8),(.62,1.47)):
            ops,J,fields=chain(n,2.5,-h)
            O=gibbs(sum(J.values())+sum(fields),beta)
            pair=abs(O)**2
            for power in (0,2.5):
                w=(1+np.arange(n)/n)**(-power)
                s=z@w
                feat=np.stack(np.broadcast_arrays(s[:,None],s[None,:]),-1).reshape(-1,2)
                t=.67
                def calc(x):
                    a=pair.ravel()*np.exp(feat@x)
                    p=a/a.sum()
                    center0=feat-p@feat
                    V=(center0.T*p)@center0
                    return np.log(a.sum()),np.linalg.eigvalsh(V)
                phi,eig=calc([t,0])
                gap=phi-calc([t/2,t/2])[0]
                opp=phi-calc([t/2,-t/2])[0]
                assert min(gap,opp,min(eig))>0
                z0=.52*sum(w)
                f=(s>=z0).astype(float)
                p=f@pair.sum(1)
                q=f@pair@f
                r=f@pair@f[::-1]
                assert 0<q<p and 0<r<p
                yield [n,beta,h,power,z0,p,q,q/p,r/p,*eig,gap,opp]
def projection(n,J,fields,outer,beta,steps=20):
    # Group the arbitrary and the Gibbs sites; use physical ordering for the ODE.
    ext=list(outer)
    mid=sorted(set(range(n))-set(outer))
    perm=ext+mid
    H=sum(J.values())+sum(fields)
    K=sum(M for (i,j),M in J.items() if (i in mid)!=(j in mid))
    F=H-K
    def gen(t):
        e,u=np.linalg.eigh(F+t*K)
        r=beta*(e[:,None]-e)/4
        weight=np.divide(np.tanh(r),r,out=np.ones_like(r),where=abs(r)>1e-13)
        return (-beta/4)*u@(weight*(dag(u)@K@u))@dag(u)
    S=np.eye(2**n)
    dt=1./steps
    A=gen(0)
    for j in range(steps):
        B=gen((j+.5)*dt)
        C=gen((j+1)*dt)
        v1=A@S
        v2=B@(S+dt*v1/2)
        v3=B@(S+dt*v2/2)
        v4=C@(S+dt*v3)
        S=S+dt/6*(v1+2*v2+2*v3+v4)
        A=C
    full=S@gibbs(F,beta)@dag(S)
    error=norm(full/norm(full)-gibbs(H,beta))
    assert error<5e-8
    a=2**len(ext)
    b=2**len(mid)
    order=np.arange(2**n).reshape((2,)*n).transpose(perm).ravel()
    inv=np.argsort(order)
    R=sum([fields[i] for i in mid]+[M for (i,j),M in J.items() if i in mid and j in mid])
    root=gibbs(R[np.ix_(order[:b],order[:b])],beta)
    cols=[]
    for x in np.eye(a*a):
        M=np.kron(x.reshape(a,a),root)[np.ix_(inv,inv)]
        cols.append((S@M@dag(S)).ravel())
    return np.linalg.qr(np.stack(cols,axis=1),mode="reduced")[0],error

def returns():
    yield ["beta","t","u","v","r","abs_kernel","centering_error","trace_error","contour_error","one_sided","two_sided"]
    n=4
    ops,J,fields=chain(n,2.5,-.8)
    H=sum(fields)+sum(J.values())
    E,U=np.linalg.eigh(H)
    basis=np.kron(U,U.conj())
    y=(E[:,None]-E[None,:]).ravel()
    diff=y[None,:]-y[:,None]
    B=ops[0][1]
    fwd=lambda A:dag(basis)@A.ravel()
    inv=lambda x:(basis@x).reshape(H.shape)
    rot=lambda t,x:np.exp(1j*t*y)*x
    for beta in (.27,.84):
        O=gibbs(H,beta)
        rho=O@O
        pr=[]
        for i in range(1,4):
            V=projection(n,J,fields,range(i),beta)[0]
            pr.append(dag(basis)@V@dag(V)@basis)
        step=np.exp(1j*y)
        A=(pr[2]-pr[1])@(step[:,None]*pr[0])
        C=(pr[2]-pr[1])@(step.conj()[:,None]*pr[0])
        R=step.conj()[:,None]*A-C*step[None,:]
        T=R*np.exp(-.5*diff**2)
        lam=beta/7
        tilted=lambda Q:Q*np.exp(.5*lam**2-.5*(diff+lam)**2)
        flag0=extend(flag(2),n,[2,3])
        for t in (0.,.7):
            Bt=inv(rot(t,fwd(B)))
            x=fwd(Bt@O)
            for u,v in [(0.,0.),(.51,-.3),(10.,-30.),(140.,5.)]:
                J1=T*np.exp(1j*u*diff)
                J2=T*np.exp(1j*v*diff)
                z=dag(J1)@(J2@x)
                calc=tilted(dag(R))*np.exp(1j*u*diff)@((tilted(R)*np.exp(1j*v*diff))@(np.exp(lam*y)*x))
                err=norm(calc-np.exp(lam*y)*z)
                k=np.vdot(J1@x,J2@x)
                assert err<1e-9
                for r in (0.,-1.2,.31):
                    V=dag(inv(rot(-r,fwd(Bt))))@inv(rot(-r,z))
                    W=V@O
                    terr=abs(np.trace(W)-k)
                    test=flag0@sample(16,5)@flag0
                    ins=fwd(Bt@inv(rot(r,fwd(test)))@O)
                    cer=abs(np.vdot(J1@ins,J2@x)-np.vdot(test,W))
                    assert max(terr,cer)<1e-9
                    DD=traced(W-k*rho,n,[2,3])
                    Q=flag(2)
                    yield [beta,t,u,v,r,abs(k),cer,terr,err,norm(Q@DD,"nuc"),norm(Q@DD@Q,"nuc")]

def history():
    yield ["n","K","clip_norm","count_max","tail_gibbs","tail_left","clip_error","cs_upper","defect"]
    for n in (4,5,6,7):
        ops,J,fields=chain(n,2.5,-.5)
        H=sum(J.values())+sum(fields)
        O=gibbs(H,.65)
        U=unitary(H,.9)
        V=U@ops[0][0]@dag(U)@O
        for K in (1,2,3):
            s=0*O
            count=0*O
            diff=0*O
            a=b=c=d=0.
            for i in range(n):
                P=(np.eye(2**n)+ops[i][2])/2
                B=extend(sample(2**(i+1),4+i),n,list(range(i+1)))
                F=P@B@P
                S=np.diag((np.diag(count).real<K).astype(float))
                s+=S@F@S
                count+=P
                diff+=F-S@F@S
                a+=norm(P@O)**2
                b+=norm(P@(V-S@V))**2
                c+=norm(P@V)**2
                d+=norm(P@(O-S@O))**2
            upper=np.sqrt(a*b)+np.sqrt(c*d)
            err=abs(np.vdot(diff@O,V))
            defect=max(0.,err-upper,norm(s,2)-K)
            assert defect<1e-10
            yield [n,K,norm(s,2),np.diag(count).real.max(),d,b,err,upper,defect]

def graph():
    yield ["n","J","distance","connection","power_weight","mass_error"]
    for n in (3,4,5,6):
        pairs=[(i,j) for i in range(n) for j in range(i+1,n)]
        for J in (.21,1.4):
            p=np.array([-np.expm1(-J/(j-i)**2.5) for i,j in pairs])
            labels=np.arange(1<<len(pairs))[:,None]
            flags=(labels>>np.arange(len(pairs)))%2
            pmf=np.prod(np.where(flags,p,1-p),axis=1)
            reach=np.zeros((len(flags),n),bool)
            reach[:,0]=True
            for _ in range(n):
                for k,(i,j) in enumerate(pairs):
                    reach[:,j]|=reach[:,i]&(flags[:,k]>0)
                    reach[:,i]|=reach[:,j]&(flags[:,k]>0)
            cert=pmf@reach
            assert abs(pmf.sum()-1)<1e-9
            for j in range(1,n):
                assert cert[j]>=-np.expm1(-J/j**2.5)-1e-10
                yield [n,J,j,cert[j],(1+j)**2.5*cert[j],abs(pmf.sum()-1)]

def windows():
    yield ["m","Q","bands","shell","shell_power","mean_error","parseval","all_pairs","joint_bound","worst_ratio"]
    for seed in range(8):
        rng=np.random.default_rng(518+seed)
        m=4+seed
        for Q in (2.,4.,9.):
            K=5
            grid=Q**(5*np.arange(K+1))
            # Frequencies are harmonics of 1/T, in radians per unit time.
            T=1.e4*grid[-1]
            k=np.rint(np.concatenate(([0.],10**rng.uniform(1,np.log10(T),150))))
            k=np.unique(np.concatenate((k,-k)))
            f=2*np.pi*k/T
            co=rng.normal(size=(m,len(f)))+1j*rng.normal(size=(m,len(f)))
            co/=norm(co,axis=1)[:,None]
            sq=abs(co)**2
            mask=[(abs(f)>1/b)&(abs(f)<=1/a) for a,b in zip(grid,grid[1:])]
            powers=np.array([sq[:,S].sum() for S in mask])
            assert sum(powers)<=m+1e-10
            j=np.argmin(powers)
            A,B=grid[j:j+2]
            P=abs(f)<=1./B
            G=co.conj()@(P[None,:]*co).T
            err=np.zeros((m,m))
            for w in (Q*A,Q**1.5*A,Q**2*A):
                for lag in (-B/Q,-Q**3*A,Q**3*A,B/Q):
                    mul=np.exp(1j*f*(lag+w/2))*np.sinc(f*w/(2*np.pi))
                    assert abs(mul[P]-1).max()<=2/Q+1e-10
                    assert abs(mul[abs(f)>1/A]).max(initial=0)<=2/Q+1e-10
                    err=np.maximum(err,abs(co.conj()@(co*mul).T-G))
            costs=np.sqrt(sq[:,mask[j]].sum(1))
            bound=2/Q+np.outer(costs,costs)
            assert np.all(err<=bound+1e-10)
            assert err.sum()<=m*m*(2/Q+1/K)+1e-10
            mean=norm((P*co)[:,f==0]-co[:,f==0])
            yield [m,Q,K,j,powers[j],mean,abs(sq.sum()-m),err.sum(),bound.sum(),np.max(err/bound)]

def grouping():
    yield ["m","threshold","within","remote","classes","banned","gap"]
    for stride in (2,3,4,6):
        for m in (50,180,420):
            # Integer-index analogue with a strictly increasing cutoff.
            # Width 2^k has allowed partners up to index 2*k+stride.
            start=[1]
            while start[-1]<=m:
                start.append(2*start[-1]+stride)
            ids=np.searchsorted(start,np.arange(1,m+1),side="right")-1
            k=np.arange(1,m+1)
            color=4*(ids%2)+k%4
            same=(color[:,None]==color[None,:])&(k[:,None]<k[None,:])
            near=same&(ids[:,None]==ids[None,:])
            far=same&~near
            remote=k[None,:]>2*k[:,None]+stride
            bad=(near&remote)|(far&~remote)
            assert not bad.any()
            gap=np.min((k[None,:]-2*k[:,None]-stride)[far])
            yield [m,stride,near.sum(),far.sum(),len(set(color)),bad.sum(),gap]

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    args=p.parse_args()
    for f in (gram,swap,tilts,returns,history,graph,windows,grouping):
        store(f.__name__,f(),args.save)
