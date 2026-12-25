"""Tests for delayed subspaces and joint thermal bounds. No remote data or external solver."""
from pathlib import Path
import sys, argparse
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,projection,chain,gibbs

pi=np.pi
def trnorm(m):
    return np.linalg.svd(m,compute_uv=False).sum()

def posroot(M):
    a,U=np.linalg.eigh((M+M.T)/2)
    assert a[0]>-2e-10
    return (U*np.sqrt(np.maximum(a,0)))@U.T

def make(n,h,beta):
    ops,zz,fields=chain(n,2.5,h)
    H=(sum(zz.values())+sum(fields)).real
    e,U=np.linalg.eigh(H)
    d=len(e)
    omega=gibbs(H,beta).real
    Y=(1j*ops[0][1]).real
    vec=(U.T@(Y@omega)@U).ravel()
    gap=(e[:,None]-e).ravel()
    B=np.kron(U,U)
    cuts=[]
    errors=[]
    for i in range(1,n):
        cols,err,_,_=projection(n,zz,fields,range(i),beta,steps=48)
        assert norm(cols.imag)<1e-11
        v=B.T@cols.real
        Q=np.eye(d*d)-v@v.T
        errors.append(max(err,norm(Q@((U.T@omega@U).ravel())),norm(Q@Q-Q)))
        cuts.append(Q)
    return vec,gap,cuts,max(errors)



def forms(v,e,cuts,tau,T,early,late,detail=False):
    # Real compression of independent one- and two-time observations.
    ii=np.flatnonzero((abs(v)>1.e-11)&(abs(e)>0.00001))
    offset=np.average(e[ii],weights=v[ii]**2)
    x=(e[ii]-offset)/np.max(abs(e[ii]-offset))
    F=v[ii,None]*np.vander(x,min(22,len(ii)),increasing=True)
    uu,s,_=np.linalg.svd(F,full_matrices=False)
    U=uu[:,s>1.e-9*s[0]]
    d=U.shape[1]
    e=e[ii]
    atom=e[None,:]-e[:,None]
    mats=[]
    for raw in cuts:
        Q=raw[np.ix_(ii,ii)]
        E=U.T@(Q*np.sinc(atom*tau/(2*pi)))@U
        G=U.T@(Q*np.sinc(atom*T/pi))@U
        mats.extend([early*np.eye(d)-E,G-late*np.eye(d)])
        for s1,s2,sign in [(.5,.125,1),(.5,-.5,-1),(.25,0,-1)]:
            b=(np.exp(1j*e*s1*tau)+sign*np.exp(1j*e*s2*tau))*.5
            mats.append(early*np.eye(d)-(dag(b[:,None]*U)@Q@(b[:,None]*U)).real)
        shift=tau/16
        point=1.5*shift
        # exact response and soft high-pass matrix
        soft=np.maximum(1-abs(atom)*tau/8,0)**6
        B=-2*Q*np.sin(atom*point)*np.sin(atom*shift)
        small=U.T@(B*soft)@U
        big=U.T@(B*(1-soft))@U
        q=lambda t: U.T@(Q*np.cos(atom*t))@U
        assert norm(small+big-q(point+shift)+q(point-shift))<1.e-9
        mats+=[early*np.eye(d)+small+big,early*np.eye(d)-small-big]
    A=np.array(mats)
    assert norm(A-A.transpose(0,2,1))<1.e-9
    A=.5*(A+A.transpose(0,2,1))
    if detail:
        return A,e,U,ii
    return A

def optimize():
    yield "case n field beta T tau early late dim step separate best_rank current_rank hinge best_hinge lower_bound gap coeff ode".split()
    for k in range(100):
        n=3+(k%4==0)
        h=(.08,.23,.54,.91,1.37)[k%5]
        beta=(.14,.32,.55,.79,1.09)[(k//5)%5]
        T=(1.8,4.5,9.,17.)[k//25]
        tau=T/(4+k%3)
        early=(.06,.15,.28,.45)[(k//2)%4]
        late=(.06,.16,.29,.4)[(k//7)%4]
        v,e,Q,err=make(n,h,beta)
        A=forms(v,e,Q[1:],tau,T,early,late)
        m,d,_=A.shape
        R=100.
        eps=1.e-8
        count=lambda a: int(sum(a>=-eps))
        separate=best=min(map(count,np.linalg.eigvalsh(A)))
        w=np.zeros(m)
        bestH=float(d)
        lb=0.
        for j in range(100):
            M=np.einsum('k,kij->ij',w,A)
            a,U=np.linalg.eigh(M)
            r=count(a)
            best=min(best,r)
            H=np.maximum(1+a,0).sum()
            bestH=min(H,bestH)
            U=U[:,a>-1]
            gradient=np.einsum('kij,ij->k',A,U@U.T)
            idx=np.argmin(gradient)
            b=np.zeros(m)
            if gradient[idx]<0:
                b[idx]=R
            gap=gradient@(w-b)
            assert abs(gradient@w-sum(a[a>-1]))<1.e-7
            lb=max(lb,H-gap)
            assert lb<=bestH+1.e-7
            assert best<=separate and bestH<=d+1.e-7
            yield k,n,h,beta,T,tau,early,late,d,j+1,separate,best,r,H,bestH,lb,gap,sum(w),err
            w+=2/(j+2)*(b-w)

def packing():
    yield "case n field beta tau mass after positive slack normY two_time entropy ground max_prefix err modular old_error recovery".split()
    for k in range(100):
        n=3+(k%5==0)
        h=.045+.132*(k%10)
        beta=.07+.098*(k//10)
        tau=.25+.28*((k*7)%13)
        v,e,Q,err=make(n,h,beta)
        ops,J,fields=chain(n,2.5,h)
        H=(sum(J.values())+sum(fields)).real
        eig,V=np.linalg.eigh(H)
        d=len(eig)
        z=np.exp(-beta*(eig-min(eig)))
        rho=np.diag(z/sum(z))
        # Finite Parseval frame, exact subdensity selection.
        s=np.linspace(-tau/5,tau/5,17)
        weights=np.cos(np.linspace(-1.,1.,17))**4
        weights/=sum(weights)
        matrix=v[:,None]*np.exp(1j*e[:,None]*s)*np.sqrt(weights)
        X=np.fft.fft(matrix,axis=1,norm="ortho")
        assert norm(dag(matrix.T)@matrix.T-dag(X.T)@X.T)<2.e-10
        D=e[None,:]-e[:,None]
        score=Q[-1]*np.sinc(5*tau*D/pi)-.9*Q[-1]*np.sinc(tau*D/pi)-.12*np.eye(len(e))
        take=[]
        for g in np.array_split(X,4,axis=1):
            a,U=np.linalg.eigh(dag(g)@score@g)
            take.extend((g@U[:,a>1.e-9]).T)
        positive=len(take)
        if not take:
            take=[X[:,-2]]  # API stress test only, no transmission claim
        ys=np.array(take).T
        power=norm(ys)**2
        shift=3*tau
        Y=np.exp(1j*e[:,None]*shift)*ys
        P=sum(dag(b.reshape(d,d))@b.reshape(d,d) for b in Y.T)
        M=Y*np.exp(-beta*.5*e[:,None])
        S=sum(b.reshape(d,d)@dag(b.reshape(d,d)) for b in M.T)
        slack=min(np.linalg.eigvalsh(rho-P)[0],np.linalg.eigvalsh(rho-S)[0])
        assert slack>=-1.e-9
        # Congruence removal and contraction to the prefix, in spin coordinates.
        j=n-1
        C,root,error=projection(n,J,fields,range(j),beta,steps=48,factors=True)
        inv=np.linalg.inv(C.real)
        left=2**j
        reduced=np.zeros((left,left),complex)
        leftH=sum(fields[:j])+sum(vv for (k0,k1),vv in J.items() if k1<j)
        omL=gibbs(leftH[::2,::2],beta).real
        om0=np.kron(omL,root.real)
        om=V@np.diag(np.sqrt(np.diag(rho)))@V.T
        i0=np.linalg.inv(om0)
        ig=np.linalg.inv(om)
        C=C.real
        Dleft=np.einsum("aibj,ji->ab",(C.T@C).reshape(left,2,left,2),root.real@root.real)
        assert np.linalg.eigvalsh(Dleft)[0]>0
        psi=np.arange(left**2,dtype=float).reshape(left,left)
        psi/=norm(psi)
        dressed=C@np.kron(psi,root.real)@C.T
        test=C.T@dressed@inv.T
        coeff=np.einsum("aibj,ij->ab",test.reshape(left,2,left,2),root.real)
        recovery=norm(np.linalg.solve(Dleft,coeff)-psi)
        assert recovery<1.e-10
        modular=0.
        wrong=0.
        for y in Y.T:
            obs=V@y.reshape(d,d)@V.T
            b=C.T@obs@inv.T
            compare=inv@om@obs@ig@C
            modular=max(modular,norm(om0@b@i0-compare))
            wrong=max(wrong,norm(om0@inv@obs@inv.T@i0-compare))
            assert modular<2.e-7
            pre=np.einsum("aibj,ij->ab",b.reshape(left,2,left,2),root.real)
            reduced+=dag(pre)@pre
        parent=inv@V@rho@V.T@inv.T
        envelope=norm(C,2)**2*np.einsum("aibi->ab",parent.reshape(left,2,left,2))
        assert np.linalg.eigvalsh(envelope-reduced)[0]>=-1.e-8
        sel=Y[:,0]/norm(Y[:,0])
        b=Q[0]@(np.exp(1j*e*.15*tau)*sel)
        c=Q[-1]@(np.exp(-1j*e*.22*tau)*sel)
        tw=trnorm(np.outer(b,c.conj()))
        assert abs(tw-norm(b)*norm(c))<2.e-9
        t=.01
        ent=-.5*t*np.log(t/2)-(1-t/2)*np.log(1-t/2)
        budget=t*(n*h+2*sum((b-a)**(-2.5) for a,b in J))
        assert np.log(sum(z))>=n*ent-beta*budget-1.e-9
        yield k,n,h,beta,tau,norm(X)**2,power,positive,slack,norm(M)**2,tw,n*ent-beta*budget,np.log(sum(z)),np.trace(reduced).real,max(err,error),modular,wrong,recovery

def corners():
    yield "case h beta ode slot measured sylvester telescoped thermal one_delay free_delay shift_bound".split()
    n=4
    for case in range(100):
        h=.055+.157*(case%10)
        beta=.07+.092*(case//10)
        o,J,fields=chain(n,2.5,h)
        H=(sum(J.values())+sum(fields)).real
        G=gibbs(H,beta).real
        rho=G@G
        d=2**n
        p2,err2,_,_=projection(n,J,fields,range(2),beta,steps=48)
        p3,err3,_,_=projection(n,J,fields,range(3),beta,steps=48)
        P=p2.real@p2.real.T
        R=p3.real@p3.real.T
        eye=np.eye(d*d)
        # The right group of a four-label grid splits at the third cut.
        B=eye-P
        T=np.vstack([R@B,(eye-R)@B])
        assert norm(T.T@T-B)<1.e-8
        Z1,Z2=o[0][2].real,o[1][2].real
        coeff=.57+.03*(case%8)
        obs=(Z1+coeff*Z2)@(Z1+coeff*Z2)+.15*Z1
        filt=np.diag(obs)>1.5
        th=np.trace(rho[np.ix_(filt,filt)])
        # Discrete moving-delay estimate with a pulse avoiding time wrap.
        K=39
        grid=np.arange(K)-K//2
        g=np.maximum(0,1-(grid/9)**2)**3
        g/=norm(g)
        e,U=np.linalg.eigh(H)
        E=(e[:,None]-e)
        start=U.T@(1j*o[0][1]).real@G@U
        dt=.1+.024*(case%10)
        ts=dt*grid
        A=np.exp(1j*ts[:,None,None]*E)*start[None,:,:]*g[:,None,None]
        X=np.fft.fft(A,axis=0,norm="ortho")
        F=U.T@rho@U
        assert norm(np.sum(X.conj().transpose(0,2,1)@X,axis=0)-F)<1.e-8
        lags=((np.arange(K)*7+case)%11)-5
        Y=X*np.exp(1j*dt*lags[:,None,None]*E)
        inv=np.diag(1/np.sqrt(np.diag(F)))
        ratio=lambda X:np.linalg.eigvalsh(inv@np.sum(X.conj().transpose(0,2,1)@X,axis=0)@inv)[-1]
        free=ratio(Y)
        other=Y*np.exp(-beta*.5*E)
        free=max(free,ratio(other.conj().transpose(0,2,1)))
        bound=2+2*11*10*norm(np.diff(g))**2
        assert free<=bound+1.e-8
        for side in [0,1]:
            w=np.repeat(np.diag(obs),d) if side==0 else np.tile(np.diag(obs),d)
            top=w>1.5
            bottom=w<.6
            assert top.any() and bottom.any()
            gap=min(w[top])-max(w[bottom])
            large=np.tile(top,2)
            block=T[np.ix_(large,bottom)]
            actual=norm(block,2)
            C=(np.tile(w,2)[:,None]-w[None,:])*T
            syl=norm(C[np.ix_(large,bottom)],2)/gap
            comm=lambda p:norm((w[:,None]-w[None,:])*p,2)
            tel=(comm(P)+2**.5*comm(R))/gap
            assert actual<=syl+1.e-9 and syl<=tel+1.e-9
            yield case,h,beta,max(err2,err3),side,actual,syl,tel,th,ratio(X),free,bound


def block_search(v,e,cuts,tau,T,early,late):
    A,ener,U,ii=forms(v,e,cuts,tau,T,early,late,True)
    d=U.shape[1]
    eye=np.eye(d)
    P=list(A)
    om=ener[None,:]-ener[:,None]
    for cut in cuts:
        Q=cut[np.ix_(ii,ii)]
        for s in (-.5,-.375,-.25,-.125,0,.125,.25,.375,.5):
            P.append(early*eye-dag(U)@(Q*np.exp(1j*om*tau*s))@U)
    P=np.array(P)
    def pos(a):
        return int(sum(a>=-1.e-8))
    scalar=min(map(pos,np.linalg.eigvalsh(P)))
    rank=scalar
    # Start with positive matrix weights; the Pauli factors are in the auxiliary slot.
    pauli=np.array([[[0.,1.],[1.,0.]],[[0.,-1j],[1j,0.]],[[1.,0.],[0.,-1.]]])
    def restart(f):
        w=.08+.084*f
        out=w*np.kron(np.eye(2),P[1])+(1-w)*np.kron(np.eye(2),P[0])*.25
        for a,b in enumerate(pauli):
            idx=len(P)-1-(a+f)%4
            out+=(1-w)*.125*(np.kron(np.eye(2)+b,P[idx])+np.kron(np.eye(2)-b,P[-9+((a+f)%4)]))
        return out
    B=restart(0)
    for j in range(100):
        vals,V=np.linalg.eigh(B)
        rank=min(rank,pos(vals)//2)
        r=2*max(1,rank)
        y=V[:,-r].reshape(2,d)
        # Optimize the first variation over one rank-one auxiliary charge.
        s=y.conj()@P@y.T
        val,vec=np.linalg.eigh(s)
        idx=np.argmin(val[:,0])
        c=vec[idx,:,0].conj()
        target=np.kron(np.outer(c,c.conj()),P[idx])
        assert abs(np.vdot(y.ravel(),target@y.ravel())-val[idx,0])<1.e-8
        scales=np.array([.5,.12,.026,.004,.00045])[:,None,None]
        trial=B+scales*(target-B)
        eig=np.linalg.eigvalsh(trial)
        q=np.argmin(eig[:,-r])
        rank=min(rank,pos(eig[q])//2)
        yield j+1,scalar,rank,r,vals[-r],val[idx,0],eig[q,-r],idx
        if (j+1)%10==0:
            B=restart((j+1)//10)
        elif eig[q,-r]<vals[-r]-1.e-11:
            B=trial[q]
        else:
            B=.9*B+.1*restart(((j+3)*3)%10)

def amplified():
    yield "case n field beta step separate upper target edge charge trial index".split()
    X=np.array([[0.,1.],[1.,0.]])
    Y=np.array([[0.,-1j],[1j,0.]])
    Z=np.diag([1.,-1.])
    test=sum(np.kron(M.T,M) for M in [X,Y,Z])
    np.testing.assert_allclose(np.linalg.eigvalsh(test),[-1,-1,-1,3],atol=1.e-10)
    for k in range(100):
        n=3+(k%4==0)
        h=(.08,.23,.54,.91,1.37)[k%5]
        beta=(.14,.32,.55,.79,1.09)[(k//5)%5]
        T=(1.8,4.5,9.,17.)[k//25]
        tau=T/(4+k%3)
        early=(.06,.15,.28,.45)[(k//2)%4]
        late=(.06,.16,.29,.4)[(k//7)%4]
        v,e,Q,err=make(n,h,beta)
        for row in block_search(v,e,Q[1:],tau,T,early,late):
            yield (k,n,h,beta)+row

def refine(v,e,cuts,tau,T,early,late):
    A,ener,U,ii=forms(v,e,cuts,tau,T,early,late,True)
    # Exact observation matrices on a uniform grid. Test complex superpositions.
    N=64
    d=U.shape[1]
    gap=ener[None,:]-ener[:,None]
    t=np.linspace(0,tau/2,N+1)
    Z=np.exp(1j*t[:,None,None]*gap)
    W=[]
    late_list=[]
    for Q in cuts:
        q=Q[np.ix_(ii,ii)]
        W.append(dag(U)@(Z*q)@U)
        late_list.append(dag(U)@(q*np.sinc(gap*T/pi))@U)
    E=np.concatenate(W)
    G=np.array(late_list)
    guard=np.ptp(ener)**2*(tau/(2*N))**2/8
    eye=np.eye(d)
    pool=np.concatenate((A,early*eye-E.real))
    B=np.mean(G,axis=0)-np.mean(E.real,axis=0)+(early-late)*eye
    B*=.5
    pos=lambda a:int(sum(a>=-1.e-8))
    upper=min(map(pos,np.linalg.eigvalsh(pool)))
    lower=0
    for j in range(100):
        b,V=np.linalg.eigh(B)
        upper=min(upper,pos(b))
        # Find a candidate complex-linear space by testing the leading vectors together.
        if lower<upper:
            Y=V[:,-(lower+1):]
            a=np.linalg.eigvalsh(Y.T@G@Y).min()
            if a>late+1.e-7:
                m=np.linalg.eigvalsh(Y.T@E@Y).max()
                if m+guard<early-1.e-7:
                    lower+=1
        assert lower<=upper
        # Probe the last currently permitted direction and try several convex steps.
        r=max(1,upper)
        y=V[:,-r]
        vals=np.einsum('kij,i,j->k',pool,y,y)
        idx=int(np.argmin(vals))
        direction=pool[idx]
        scales=np.array([1.,.5,.2,.06,.015,.003,.0005,.00007])[:,None,None]
        cand=B+scales*(direction-B)
        lam=np.linalg.eigvalsh(cand)
        q=int(np.argmin(lam[:,-r]))
        nextB=cand[q]
        nextR=pos(lam[q])
        upper=min(upper,nextR)
        assert lower<=upper
        yield j+1,lower,upper,guard,r,b[-r],idx,vals[idx],lam[q,-r],nextR
        if j%10==9:
            # Deterministic restart on late vs one member of the entry-time grid.
            a=(j//10+1)/11
            R=E[((j//10)*23)%len(E)].real
            B=a*(np.mean(G,axis=0)-late*eye)+(1-a)*(early*eye-R)
        elif lam[q,-r]<b[-r]-1.e-11:
            B=nextB
        else:
            # Try an additional positive mixture, retaining the incumbent rank.
            k=(j*47+29)%len(pool)
            B=.8*B+.2*pool[k]

def envelope():
    yield "case n field beta step lower upper remainder target edge violated_test minimum next_edge next_upper".split()
    for k in range(100):
        n=3+(k%4==0)
        h=(.08,.23,.54,.91,1.37)[k%5]
        beta=(.14,.32,.55,.79,1.09)[(k//5)%5]
        T=(1.8,4.5,9.,17.)[k//25]
        tau=T/(4+k%3)
        early=(.06,.15,.28,.45)[(k//2)%4]
        late=(.06,.16,.29,.4)[(k//7)%4]
        v,e,Q,err=make(n,h,beta)
        for row in refine(v,e,Q[1:],tau,T,early,late):
            yield (k,n,h,beta)+row


def clock():
    yield "case modes window rank early late signed soft residual mixed trace".split()
    for k in range(100):
        D=51+2*(k%20)
        tau=1.
        T=5.
        a=(D-1)//2
        ell=np.arange(-a,a+1)
        freq=2*pi*ell/12
        points=12.*ell/D
        V=np.exp(1j*freq[:,None]*points)/np.sqrt(D)
        Q=V[:,abs(points)>2.7]@dag(V[:,abs(points)>2.7])
        assert norm(Q.imag)<1.e-10
        Q=Q.real
        delta=freq[None,:]-freq[:,None]
        early=Q*np.sinc(delta*tau/(2*pi))
        late=Q*np.sinc(delta*T/pi)
        bound=(.0001,.001,.005,.01,.02)[k//20]
        # On the span of positive eigenvectors both quadratic inequalities hold.
        vals,vec=np.linalg.eigh(late-early/bound)
        B=vec[:,vals>.19]
        assert B.shape[1]
        E=np.linalg.eigvalsh(B.T@early@B)[-1]
        G=np.linalg.eigvalsh(B.T@late@B)[0]
        assert E<=bound and G>=.19
        y=B[:,-1]
        d=tau/16
        l=1.5*d
        f=lambda t: norm(Q@(np.exp(1j*t*freq)*y))**2
        raw=-2*np.sin(delta*d)*np.sin(delta*l)*Q
        soft=y@(raw*np.maximum(1-abs(delta)/18,0)**6)@y
        residual=y@raw@y-soft
        assert abs(soft+residual-(f(l+d)-f(l-d)))<1.e-10
        # Exact triangular odd integral by parts, with no finite time quadrature.
        Id=y@(Q*(1-np.sinc(T*delta/pi))*(-2)*np.divide(np.sin(d*delta),delta,out=np.full_like(delta,d),where=delta!=0))@y
        signed=Id
        assert signed>0
        X=np.exp(1j*freq*d)*y
        Z=np.outer(X,X.conj())-np.outer(X.conj(),X)
        L=Q*np.exp(1j*freq*.2)
        R=Q*np.exp(-1j*freq*.3)
        mixed=trnorm(L@Z@dag(R))
        assert mixed<=sum((f(.2+u)*f(-.3+u))**.5 for u in [-d,d])+1.e-9
        yield k,D,bound,B.shape[1],E,G,signed,soft,residual,mixed,trnorm(Z)

if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--record",action="store_true")
    args=a.parse_args()
    for f in [optimize,packing,clock,envelope,amplified,corners]:
        store(f.__name__,f(),args.record)
