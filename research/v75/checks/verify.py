"""Tests for moving thermal cut tests and repeated projections. No remote data or external solver."""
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




def cases():
    for j in range(100):
        n=4 if (j+j//5)%5==0 else 3
        h=(.07,.19,.43,.84,1.28)[(j//5)%5]
        beta=(.1,.27,.48,.69,.98)[j%5]
        S=(.1,.4,.95,1.9)[j//25]
        yield j,n,h,beta,S

def model(n,h,beta):
    v,e,Q,err=make(n,h,beta)
    p=np.eye(len(e))-Q[0]
    # Use all labels of an unshifted four-cell grid clipped to n labels.
    if n==4:
        hit=Q[2]@Q[1]
    else:
        hit=Q[1]
    ops,J,fields=chain(n,2.5,h)
    H=(sum(J.values())+sum(fields)).real
    _,U=np.linalg.eigh(H)
    x=np.kron(U,U)
    z1,z2=np.diag(ops[0][2]).real,np.diag(ops[1][2]).real
    f=z1*z2>0
    D=len(f)
    event=np.repeat(f,D)|np.tile(f,D)
    T=(x@hit)[event]
    assert norm(p@p-p)<2.e-8
    return e,p,T,v,err

def moving():
    yield "case n field beta S ode dimension step path_length distance staying direct_prefix accumulated telescope backward counts".split()
    for k,n,h,beta,S in cases():
        e,P,T,v,err=model(n,h,beta)
        gap=e[:,None]-e
        p=lambda s:P*np.exp(1j*gap*s)
        # Propagate a vector through the observation sequence. At each round
        # add the delay producing the largest defect of the final receiver.
        prev=None
        variation=0.
        y=v.astype(complex)
        telescope=0.
        predicted=np.zeros(T.shape[0],dtype=complex)
        K=P*np.sinc(gap*S/pi)
        dim=np.count_nonzero(np.linalg.eigvalsh(K)<1.e-6)
        grid=np.linspace(-S,S,13)
        Ps=np.array([p(s) for s in grid])
        B=np.column_stack([v,1j*e*v,np.cos(e*S)*v])
        B=B/norm(B,axis=0)
        test=T@B
        W=B.astype(complex)
        hits=np.zeros(13)
        for j in range(100):
            ids=np.arange(len(grid))
            if prev is not None:
                # Adversarial choices among nearby distinct times.
                ids=ids[(abs(ids-prev)<=2)&(ids!=prev)]
            cand=W[None,:,:]-Ps[ids]@W
            dist=np.linalg.norm(T@cand-test,axis=(1,2))
            # Penalize oversampling a single pair of times.
            hidx=np.argmax(dist-.003*hits[ids])
            val=ids[hidx]
            hits[val]+=1
            W=cand[hidx]
            a=Ps[val]@y
            last=y
            y=y-a
            predicted+=T@a
            defect=norm(T@(v-y))
            assert abs(norm(last)**2-norm(a)**2-norm(y)**2)<4.e-9
            assert norm(T@(v-y)-predicted)<1.e-8
            if prev is None:
                telescope=norm(T@a)
            else:
                variation+=abs(grid[val]-grid[prev])
                change=T@((Ps[val]-Ps[prev])@last)
                assert norm(change-T@a)<2.e-8
                telescope+=norm(change)
            assert defect<=telescope+1.e-7 and norm(y)<=1+1.e-7
            # Direct test at the current delay and in reverse time.
            direct=norm(T@(Ps[val]@v))
            backward=norm(T@(Ps[12-val]@v))
            assert abs(direct-backward)<1.e-8
            prev=val
            yield k,n,h,beta,S,err,dim,j+1,variation,dist[hidx],norm(y),direct,defect,telescope,backward,np.count_nonzero(hits)

def histories():
    yield "case n field beta S step threshold weak_rank op_loss bound actual_weak late_weight op_visible spectrum tail".split()
    for k,n,h,beta,S in cases():
        e,P,T,v,err=model(n,h,beta)
        gap=e[:,None]-e
        K=P*np.sinc(S*gap/pi)
        l,B=np.linalg.eigh(K)
        assert min(l)>-1.e-10 and max(l)<1+1.e-10
        l=np.maximum(l,0)
        V=T@B
        M=(V*l)@V.T
        leak=np.sqrt(max(0,np.linalg.eigvalsh(M)[-1]))
        assert abs(np.trace(M)-sum(l*norm(V,axis=0)**2))<1.e-8
        # Independent quadrature check on the analytic Gram integral.
        x,w=np.polynomial.legendre.leggauss(42)
        A=sum(.5*t*P*np.exp(1j*S*gap*s) for s,t in zip(x,w))
        assert norm(K-A)<1.e-8
        b=B.T@v
        vals=np.geomspace(1.e-7,.98,100)
        prev=-1
        for j,q in enumerate(vals):
            rank=int(np.count_nonzero(l<=q))
            assert rank>=prev
            if prev!=rank:
                err=norm(V[:,rank:],2) if rank<len(l) else 0.
                weak=norm(V[:,:rank],2) if rank else 0.
                vis=norm(V[:,rank:]@b[rank:])
                weight=norm(b[:rank])**2
                prev=rank
            assert err<=leak/np.sqrt(q)+1.e-7
            assert vis<=err*norm(b[rank:])+1.e-7
            yield k,n,h,beta,S,j+1,q,rank,err,leak/np.sqrt(q),weight,norm(T@v)**2,weak,leak,vis

def stopping():
    yield "case m field beta rank event_law hit labels entropy log_mass gram conditional_peak remote cumulative".split()
    for k in range(100):
        m=2*(1+k%5)
        h=(.15,.47,.9,1.32)[(k//5)%4]
        beta=(.16,.37,.55,.71,.94)[k//20]
        states=np.arange(2**m)
        mask=np.array([int(x).bit_count()==m//2 for x in states])
        f=mask.astype(float)/np.sqrt(sum(mask))
        # Rotate an X-basis balanced word into the Z basis by Walsh butterflies.
        for j in range(m):
            F=f.reshape(-1,2,2**j)
            f=np.stack((F[:,0]+F[:,1],F[:,0]-F[:,1]),axis=1).ravel()/np.sqrt(2.)
        count=np.array([int(x).bit_count() for x in states])
        a=1-2*count/m
        assert abs(f@f-1)<1.e-10
        assert abs((f*f)@(a*a)-(.5+1./m))<1.e-9
        q=(2*np.cosh(beta*h))**(-m)
        N=int(np.ceil(1/q))
        hit=-np.expm1(N*np.log1p(-q))
        # Entropy conditional on a hit, using the exact geometric first moment.
        logq=np.log1p(-q)
        mean=(1-q)/q-N*np.exp(N*logq)/hit
        H=np.log(hit/q)-mean*logq
        assert H>=np.log(hit/q)-1.e-8
        assert 1-np.exp(-1)-1.e-10<=hit<=1
        # Compare the exact two-frequency laws at arbitrary delays.
        r=np.exp(-beta*h*np.array([1.,-1.]))/(2*np.cosh(beta*h))
        phase=np.exp(2j*h*np.array([-1.,1.])*(1+k*.011))
        a0=r@phase
        b0=(hit*r+np.exp(N*logq)*r)@phase
        peak=sum(f[a>.25]**2)
        assert peak>.05
        # For an exchangeable spin word, verify the second moment of a fixed prefix.
        j=max(1,m//2)
        col=np.array([1-2*int(x).bit_count()/j for x in states%(2**j)])
        moment=(f*f)@(col*col)
        assert abs(moment-(1/j+(1-1/j)*m/(2*(m-1))))<2.e-8
        yield k,m,h,beta,sum(mask),q,hit,N,H,np.log(hit/q),abs(a0-b0),peak,moment,hit+np.exp(N*logq)

def entropy():
    yield "case step groups top cap adaptive coverage clipped shannon conditional missing budget old_cap".split()
    # Compressible position laws and adversarial selection of high-probability groups.
    # Shift each group's preferred observation independently along a pulse.
    rng=np.random.default_rng(7525)
    for k in range(100):
        b=3+k%8
        n=16+3*(k%17)
        m=19+k%7
        t=np.linspace(-1,1,m)
        c=rng.uniform(-1,1,size=(b,n))
        raw=rng.uniform(.02,1.,size=(b,n))
        mass=raw[:,:,None]*(.1+np.cos(2*(t-c[:,:,None]))**2)
        cap=mass.max(axis=2).sum(axis=0)
        top=min(n-1,2+k%9)
        mx=cap.sum()
        w=mass/mx
        cap/=mx
        law=w.sum(axis=0)
        hit=law.max(axis=1)
        best=np.sort(hit)[-top:].sum()
        L=law[:,m//2];L=L/sum(L)
        H=-np.sum(L*np.log(L))
        loss=1-np.sort(L)[-top:].sum()
        assert loss<=H/np.log(top)+1.e-10
        joint=w[:,:,m//2];joint=joint/joint.sum()
        conditional=-np.sum(joint*np.log(joint/joint.sum(axis=1,keepdims=True)))
        assert conditional<=H+1.e-9
        r=rng.permutation(n)[:top]
        s=rng.integers(0,m,(b,n))
        for j in range(100):
            u=j%top
            x=r[u]
            a=(k+j)%b
            s[a,x]=np.argmax(w[a,x])
            val=np.take_along_axis(w,s[:,:,None],axis=2).squeeze(2).sum(axis=0)
            inside=val[r].sum()
            alt=np.max(np.where(np.isin(np.arange(n),r),-1.,val))
            if alt>min(val[r]):
                r[np.argmin(val[r])]=np.argmax(np.where(np.isin(np.arange(n),r),-1.,val))
            coverage=val[r].sum()
            assert coverage+1.e-10>=inside and coverage<=sum(cap[r])+1.e-10
            eps=.9*np.mean(cap)
            budget=np.maximum(cap-eps,0).sum()
            assert coverage<=top*eps+budget+1.e-10
            yield k,j+1,n,top,cap[r].sum(),val.sum(),coverage,budget,H,conditional,loss,top*eps+budget,best


def signed():
    yield "case field beta n half obs step delay base static high_rate low_rate cross positive near exact mixed_max common_max excess".split()
    for k,n,h,beta,S in cases():
        v,e,Q,err=make(n,h,beta)
        ops,J,fields=chain(n,2.5,h)
        H=(sum(J.values())+sum(fields)).real
        _,U=np.linalg.eigh(H)
        x=np.kron(U,U)
        I=np.eye(len(e))
        leaves=[(I-Q[0])@(I-Q[1]),Q[0]@(I-Q[1])]
        if n==3:
            leaves.append(Q[1])
        else:
            leaves.extend([(I-Q[2])@Q[1],Q[2]@Q[1]])
        assert norm(sum(b.T@b for b in leaves)-I)<2.e-8
        t=1.5+.11*(k%23)
        state=np.exp(1j*e*t)*v
        d=2**n
        B=[]
        for z,T in enumerate(leaves):
            f=np.zeros(d,dtype=bool)
            if z>=2:
                f=np.diag(ops[z-2][2]).real*np.diag(ops[z-1][2]).real>0
            hit=np.repeat(f,d)|np.tile(f,d)
            B.append((x@T,hit))
        mat=np.vstack([a for a,_ in B])
        event=np.stack([b for _,b in B])
        M=np.arange(n)[:,None]
        out=(mat@state).reshape(n,-1)
        term=np.sum(M*abs(out)**2)
        hist=term-sum(norm(q@state)**2 for q in Q)
        a=b=c=-1.e10
        for j in range(100):
            s=S*(.25+.75*j/99)
            rev=np.exp(-1j*e*s)*state
            flows=np.stack([q@rev for q in Q])*np.exp(1j*e*s)
            y=(mat@flows.T).reshape(n,-1,n-1)
            parts=M*abs(out)**2-norm(y,axis=2)**2
            high=parts[event].sum()
            low=parts[~event].sum()
            direct=term-sum(norm(q@rev)**2 for q in Q)
            assert abs(high+low-direct)<1.e-8
            near=pos=cross=other=0.
            for i in range(1,n):
                v1=y[:,:,i-1]
                v2=out-v1
                far=(M>=i+1)&event
                close=(M==i)&event
                cross+=np.vdot(out[far],v2[far]).real
                pos+=norm(v2[far])**2
                near+=norm(out[close])**2
                other+=norm(v1[(M<=i)&event])**2
            assert abs(high-(2*cross-pos+near-other))<1.e-8
            a=max(a,high/s)
            b=max(b,low/s)
            c=max(c,direct/s)
            assert a+b>=c-1.e-8
            yield k,h,beta,n,S,t,j+1,s,term,hist,high/s,low/s,cross,pos,near,direct/s,a+b,c,a+b-c

def aligned():
    yield "case cutoff length derivative norm_bound error signed_lower weighted_first harmonic_mass decay gap".split()
    for j in range(100):
        M=32+8*j
        m=M*M
        r=np.arange(M|1,m,2,dtype=float)
        deriv=2*np.sum((1-r/m)/r)
        bound=2/(M-1)
        budget=2*bound*(1+np.log(m))
        h=np.arange(M,int(M**1.5)+1)
        a=np.arange(1,2*h[-1]+2,dtype=float)
        partial=np.r_[0.,np.cumsum((a%2)/(a*a))]
        tail=partial[2*h]-partial[h]
        # Bound the second order remainder of conjugation in absolute row norm.
        remainder=np.expm1(2*bound)-2*bound
        lower=.5*np.sum(h*np.maximum(tail-remainder,0)**2)
        assert deriv>0 and np.all(tail>=1/(16*h)-1.e-10)
        yield j,M,m,deriv,bound,budget,deriv-budget,lower,.5*np.sum(h*tail**2),1/M,np.min(h*tail)

def exact_wave():
    yield "case cutoff length displacement derivative bound positive signed squares weighted near".split()
    for k in range(100):
        m=60+2*k
        M=3+k%13
        j=np.arange(m)
        gap=np.abs(j[:,None]-j[None,:])
        H=np.sin(pi*gap/2)/np.maximum(gap,1)**2*(gap>=M)
        vals,B=np.linalg.eigh(H)
        U=(B*np.exp(1j*vals))@B.T
        y=np.exp(.5j*pi*j)/np.sqrt(m)
        direct=np.vdot(y,j*y).real-np.vdot(dag(U)@y,j*(dag(U)@y)).real
        der=np.vdot(y,(1j*(j[:,None]-j[None,:])*H)@y).real
        rr=np.arange(M|1,m,2)
        assert abs(der-2*np.sum((1-rr/m)/rr))<2.e-9
        backward=dag(U)@y
        # Row z, column i stores the amplitude P_i(1) y at z, labels zero-based.
        A=np.column_stack([np.zeros(m),np.cumsum(U*backward,axis=1)[:,:-1]])
        diff=A-np.triu(np.broadcast_to(y[:,None],(m,m)),1)
        Q=np.tril(A)
        positive=norm(diff)**2
        cross=2*np.sum((y.conj()[:,None]*Q).real)
        assert abs(direct-cross+positive)<2.e-8
        near=np.sum(np.abs(np.tril(y.conj()[:,None]*Q)-np.tril(y.conj()[:,None]*Q,-M)))
        assert abs(direct-der)<=4*(1+np.log(m))/(M-1)+1.e-8
        yield k,M,m,direct,der,4*(1+np.log(m))/(M-1),positive,cross,norm(Q)**2,np.sum(gap*abs(Q)**2),near


def twists():
    yield "case n h beta a step H m delay angle first second direct bound shell average direct_vector error".split()
    for k,n,h,beta,S in cases():
        v,e,Q,err=make(n,h,beta)
        vals,X=np.linalg.eigh(sum(Q))
        pos=np.floor(vals+1.e-7)
        diff=pos[:,None]-pos
        delta=S/2
        U=(X.T*np.exp(1j*e*delta))@X
        row=X.T@v
        # All exponents share one physical small step. The floor uses a tolerance
        # only in this finite numerical diagnostic.
        polys=[(X.T*np.exp(1j*e*delta*m))@X for m in range(1,11)]
        for j in range(100):
            H=1+(k+j)%(n-1)
            m=1+j%10
            a=(.05+1.91*((k*7+19*j)%101)/100)/H
            first=2*np.sin(.5*a*diff)
            factor=first**2
            x=norm(first*U)
            y=norm(factor*U)
            B=polys[m-1]
            direct=norm(factor*B)
            limit=m*y+m*(m-1)*x*x
            assert direct<=limit+1.e-8
            shell=norm(B[abs(diff)>=H])
            mean=norm(2*(1-np.sinc(diff/(pi*H)))*B)
            assert .31*shell<=mean+1.e-8
            phase=np.exp(1j*a*pos)
            b=2*(B@row)-phase*(B@(phase.conj()*row))-phase.conj()*(B@(phase*row))
            discrepancy=norm(b-(factor*B)@row)
            assert discrepancy<1.e-8
            yield k,n,h,beta,delta,j+1,H,m,m*delta,a,x,y,direct,limit,shell,mean,norm(b),discrepancy


def localization():
    yield "case n h beta step z rate radius cost total clipped strict transfer error phase_error potential".split()
    for k,n,h,beta,S in cases():
        v,e,Q,err=make(n,h,beta)
        vals,X=np.linalg.eigh(sum(Q))
        pos=np.maximum(0,np.floor(vals+1.e-7)).astype(int)
        U=(X.T*np.exp(1j*e))@X
        q=1.5+.11*(k%23)
        x=X.T@(v*np.exp(1j*e*q))
        y=U@x
        def current(w):
            return np.dot(pos,abs(U@w)**2-abs(w)**2)
        j=np.arange(n)
        for t in range(100):
            z=(t//10+k)%n
            a=(1+(k+t)%8)/8
            radius=.1+(t%10)*.31
            gate=np.minimum(1.,abs(j-z)/radius)*a
            r=gate[pos]
            primitive=np.r_[0.,np.cumsum(gate[1:]**2)]
            maxloss=np.sum(1-gate[1:]**2)
            assert max(abs(j-primitive))<=maxloss+1.e-8
            f=primitive[pos]
            clipped=current(r*x)
            net=np.dot(f,abs(y)**2-abs(x)**2)
            lhs=np.vdot(r*y,pos*(U@(r*x))-U@(pos*r*x)).real
            phase=norm(U@(r*x)-r*y)
            assert abs(clipped-lhs)<=phase*norm(pos*(U@(r*x))-U@(pos*r*x))+1.e-8
            diff=pos[:,None]-pos
            mult=(r[:,None]*r)*diff-(f[:,None]-f)
            transfer=np.vdot(y,(U*mult)@x).real
            assert abs(lhs-net-transfer)<1.e-8
            yield k,n,h,beta,t+1,z,a,radius,maxloss,current(x),clipped,net,transfer,abs(lhs-net-transfer),phase,max(abs(j-primitive))

def tents():
    yield "case step n H gap x y father fine diff refine active distance_error".split()
    def basis(x,L):
        a=x//L
        u=(x-a*L)/L
        return [(a,1-u),(a+1,u)]
    def ref(a,b):
        return sum(w*v for i,w in basis(a,2) for j,v in basis(b,2) if abs(i-j)<=6)
    def close(x,y,L):
        return sum(w*v for i,w in basis(x,L) for j,v in basis(y,L) if abs(i-j)<=6)
    rng=np.random.default_rng(327500)
    for k in range(100):
        n=2**(8+k%23)
        for t in range(100):
            L=2**int(rng.integers(0,6+k%23))
            x=int(rng.integers(0,n+1))
            y=min(n,max(0,x+int(rng.integers(-16*L,16*L+1))))
            a=close(x,y,2*L)
            b=close(x,y,L)
            z=0.
            active=0
            err=0.
            for i,w in basis(x,L):
                for j,v in basis(y,L):
                    coeff=ref(i,j)-int(abs(i-j)<=6)
                    assert 0<=coeff<=1
                    if coeff*w*v>0:
                        assert 7<=abs(i-j)<=14
                        active+=1
                        err+=max(0,5*L-abs(x-y),abs(x-y)-16*L)
                    z+=w*v*coeff
            assert abs(a-b-z)<1.e-10 and err==0
            yield k,t+1,n,L,abs(x-y),x,y,a,b,a-b,z,active,err


def cells():
    yield "case step dim rank local jump mask worst_gap plus minus exact sup avg_error aligned".split()
    rng=np.random.default_rng(75321)
    # Complete enumeration of signs and adaptive subset optimization in a
    # comparison model. The unitary here is a dense matrix, not a spin chain.
    for k in range(100):
        m=3+k%5
        n=m*(4+k%3)
        z=np.arange(n)
        length=n//m
        row=np.minimum(z%length,length-z%length)/(length/2)
        W=(z[:,None]//length==np.arange(m))*row[:,None]
        H=rng.standard_normal((n,n))
        H=(H+H.T)/2/(1+(z[:,None]-z)**2)
        e,X=np.linalg.eigh(H)
        U=(X*np.exp(1j*e))@X.T
        Delta=dag(U)@(z[:,None]*U)-np.diag(z)
        x=rng.standard_normal(n)+1j*rng.standard_normal(n)
        x/=norm(x)
        vectors=x[:,None]*W
        Q=dag(vectors)@Delta@vectors
        unit=np.diag(Q).real
        f=np.cumsum(W**2,axis=0)
        gain=(abs(U@x)**2-abs(x)**2)@f
        diff=unit-gain
        bits=(np.arange(2**m)[:,None]>>np.arange(m))&1
        signs=2*bits-1
        assert norm(signs.T@signs/len(signs)-np.eye(m))<1.e-10
        vals=bits@diff
        big=np.max(abs(vals))
        assert np.sum(abs(diff))<=2*big+1.e-10
        mask=bits[int(rng.integers(0,len(bits)))].copy()
        for step in range(100):
            # Alternate the objective. Evaluate every single-site modification.
            opt=1 if (step//10)%2==0 else -1
            candidates=np.vstack((mask,(mask+np.eye(m,dtype=int))%2))
            score=candidates@diff*opt
            mask=candidates[np.argmax(score)]
            S=signs*mask
            exact=mask@diff
            check=np.mean(np.sum((S@Q)*S,axis=1)).real-mask@gain
            aligned=(mask@Q@mask).real-mask@gain
            assert abs(check-exact)<1.e-9
            if step%10==9:
                assert abs(opt*exact-np.max(opt*vals))<1.e-9
            yield k,step+1,n,m,mask@unit,mask@gain,sum(mask),np.sum(abs(diff)),max(vals),min(vals),exact,big,abs(check-exact),aligned

if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--record",action="store_true")
    args=a.parse_args()
    for f in [moving,histories,entropy,stopping,signed,aligned,exact_wave,twists,localization,tents,cells]:
        store(f.__name__,f(),args.record)
