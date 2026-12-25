"""Checks for simultaneous currents and shared Fourier pulses. No remote data or external solver."""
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
    return vec,gap,np.array(cuts),max(errors),U,omega


def settings():
    for j in range(100):
        yield j,4,(.095,.31,.57,.83,1.19)[j%5],(.1,.24,.51,.81,1.13)[(j//5)%5],(1.7,3.2,5.,8.3)[j//25]

def coefficients(v,e,S,delta=.20,count=256):
    # Midpoint samples in [-1,1], expanded in the full finite Fourier basis.
    r=-1+(np.arange(count)+.5)*2/count
    g=np.where(abs(r)<delta,np.cos(pi*r/(2*delta))**6,0.)
    g/=norm(g)
    V=np.exp(1j*S*r[:,None]*e)*v
    C=np.fft.fft(V*g[:,None],axis=0,norm="ortho")
    k=np.fft.fftfreq(count)*count
    C*=np.exp(1j*pi*k*(1-1/count))[:,None]
    assert norm(C.imag)<1.e-10
    return k,C.real,r,V,g

def rates(Q,X,e,S,t,k):
    # Shape (carrier,time,position). Remove the carrier before differentiation.
    phase=np.exp(1j*S*t[:,None]*e)
    Z=X[:,None,:]*phase[None,:,:]
    dZ=Z*(1j*(S*e[None,None,:]-pi*k[:,None,None]))
    Y=Z.reshape(-1,len(e))
    G=dZ.reshape(-1,len(e))
    z=np.stack([Y@q for q in Q],axis=-1)
    a=(2*np.einsum("nd,ndj->nj",G.conj(),z)).real
    return a.reshape(len(k),len(t),len(Q))

def physical():
    yield "case n field beta S step cell time first last selected total bottleneck best mask ordered_BV bound transport parseval unital dual gradient rejection".split()
    for it,n,h,beta,S in settings():
        v,e,Q,err,W,omega=make(n,h,beta)
        k,C,r,V,g=coefficients(v,e,S)
        d=len(omega)
        M=np.kron(W,W)
        X=(C@M.T).reshape(-1,d,d)
        gram=C.T@C
        B=V*g[:,None]
        res=norm(gram-dag(B)@B)
        right=norm(np.einsum('kri,krj->ij',X,X)-omega@omega)
        X=(omega@X)@np.linalg.inv(omega)
        dual=norm(np.einsum('kir,kjr->ij',X,X)-omega@omega)
        assert max(res,right,dual,err)<1.e-7
        occ=norm(C,axis=1)**2
        good=np.argsort(-occ)[:14]
        t=np.linspace(0,1,51)
        H=rates(Q,C[good],e,S,t,k[good])
        # Independent full pulse computation in the energy pair basis.
        freq=1j*S*(e[None,:]-e[:,None])
        phase=np.exp(1j*S*t[:,None]*e)
        def clock(A):
            return np.array([np.sum((phase.conj()@(A*q*freq))*phase,axis=1).real for q in Q]).T
        total=clock(gram)
        direct=rates(Q,V[g>0]*g[g>0,None],e,S,t,np.zeros(np.count_nonzero(g)))
        grad=abs(direct.sum(axis=0)-total).max()
        assert grad<2.e-8
        # The ordered projections of the rounded mean. Total variation
        # across successive positions is bounded by the same derivative pair.
        z,U=np.linalg.eigh(sum(Q))
        D=np.floor(z+1.e-7)
        ordered=np.array([(U*(D>=j))@U.T for j in range(1,n)])
        a=rates(ordered,C[good],e,S,t,k[good])
        change=abs(np.diff(a,axis=2)).sum(axis=2).max(axis=1)
        bound=2*norm(C[good],axis=1)*norm(C[good]*(e[None,:]*S-pi*k[good,None]),axis=1)
        assert np.max(change-bound)<1.e-8
        # Scan for a robust positive rate on two adjacent cuts for six times
        # and three distinct carriers. Change the window and the carrier subset.
        blocks=np.lib.stride_tricks.sliding_window_view(H,(6,2),axis=(1,2))
        low=blocks.min(axis=(-1,-2))/occ[good,None,None]
        full=np.lib.stride_tricks.sliding_window_view(total,(6,2),axis=(0,1)).min(axis=(-1,-2))
        ranking=np.sort(low,axis=0)[-3]
        opt=np.minimum(full,ranking)
        rng=np.random.default_rng(760100+it)
        state=(0,0)
        best=-1.e12
        for j in range(100):
            choices=[state]
            for dx,dy in ((1,0),(-1,0),(0,1),(0,-1)):
                choices.append(((state[0]+dx)%46,(state[1]+dy)%2))
            # Include a complete permutation of all 92 candidate windows.
            if j==0: perm=rng.permutation(92)
            b=perm[j%len(perm)]
            choices.append((b//2,b%2))
            a0,c=max(choices,key=lambda ind:opt[ind])
            ix=np.argsort(-low[:,a0,c])[:3]
            val=low[ix,a0,c].min()
            assert opt[a0,c]>=best-1.e-10
            best=opt[a0,c]
            state=(a0,c)
            if j>=91: assert abs(best-opt.max())<1.e-10
            mask=sum(1<<int(y) for y in ix)
            yield (it,n,h,beta,S,j+1,c+1,a0,t[a0],t[a0+5],val,full[a0,c],min(val,full[a0,c]),best,mask,
                   change.max(),bound.max(),err,res,right,dual,grad,1-occ[good].sum())

def strings():
    yield "case n field beta iter mask moment second gap_second gaplambda overlap flip optimal majorana_op dual_error skew residualnorm cutoff normfit cutapprox tail_energy".split()
    for it,n,h,beta,S in settings():
        ops,bonds,field=chain(n,2.5,h)
        v,e,Q,err,U,A=make(n,h,beta)
        d=len(A)
        rho=A@A
        H=(sum(field)+sum(bonds.values())).real
        T=np.eye(d)
        G=[]
        for x,y,z in ops:
            G.extend([T@z,T@y])
            T=T@x
        G=np.stack(G)
        W=(G@A).reshape(2*n,-1)
        gen=1j*(H@G-G@H)
        K=(W.conj()@((gen@A).reshape(2*n,-1)).T).real
        skew=norm(K+K.T)
        assert max(skew,norm((W.conj()@W.T).real-np.eye(2*n)))<2e-10
        B=np.einsum('ki,kj->kij',np.stack([z.diagonal().real for x,y,z in ops]),
                    np.stack([z.diagonal().real for x,y,z in ops]))
        lam=np.exp(-beta*h)
        prob=A*A
        rng=np.random.default_rng(760200+it)
        inv=np.linalg.inv(A)
        energies=np.linalg.eigvalsh(H)
        for j in range(100):
            mask=j%15+1
            sites=[i for i in range(n) if (mask>>i)&1]
            product=sum(B[i] for i in sites)
            mu=(product*prob).sum()
            second=(product**2*prob).sum()
            Z=ops[sites[0]][2]
            g=norm((H@Z-Z@H)@A)**2
            assert mu>=lam*len(sites)-1e-10 and g<=4*h*h+1e-10
            rare=prob[product<=0].sum()
            F=np.eye(d)
            for i in sites: F=F@ops[i][0]
            opt=abs((F@rho).diagonal()).sum()
            assert opt<=2*np.sqrt(rare)+1e-9
            u=rng.normal(size=2*n)+1j*rng.normal(size=2*n)
            u/=norm(u)
            O=np.einsum('i,ijk->jk',u,G)
            on=norm(O,2)
            assert on<=np.sqrt(2)+1e-10
            t=S*(j+1)/100
            V=(U@((np.exp(1j*t*e)*v).reshape(d,d))@U.T)
            r=-1j*V
            fit=(W.conj()@r.ravel()).real
            projected=fit@W
            res=norm(r.ravel()-projected)
            fiterr=abs(res**2+norm(fit)**2-1)
            assert fiterr<1e-9
            l=(u@W).reshape(d,d)
            Zt=(U.T@l@U).ravel()
            gapenergy=np.dot(e,abs(Zt)**2)
            i=j%3+1
            target=((u[:2*i]@W[:2*i]).reshape(d,d))
            cutoff=norm(Zt-Q[i-1]@Zt-(U.T@target@U).ravel())
            rgt=norm((l@inv)-O)
            tt=np.dot(abs(Zt)**2,abs(e)>=3.)
            assert tt<=norm((H@O-O@H)@A)**2/9+1e-9
            yield (it,n,h,beta,j+1,mask,mu,second,g,lam,rare,2*np.sqrt(rare),opt,on,rgt,skew,
                   res,i,fiterr,cutoff,tt)

def coherent():
    yield "case iter field beta S cut start gap cardinal mindiag mineigen gainmax lower absrow slack phase check".split()
    for it,n,h,beta,S in settings():
        v,e,Q,err,U,A=make(n,h,beta)
        k,C,r,V,g=coefficients(v,e,S)
        idx=np.argsort(-norm(C,axis=1))[:14]
        G=C[idx]/norm(C[idx],axis=1)[:,None]
        times=np.linspace(.05,.95,31)
        R=np.exp(1j*S*times[:,None]*e)
        grid=G[None,:,:]*R[:,None,:]
        Dgrid=grid*(1j*S*e)
        def matrices(q):
            a=(Dgrid.conj()@q)@grid.transpose(0,2,1)
            return a+dag3(a)
        def dag3(x):
            return x.conj().transpose(0,2,1)
        mats=np.stack([matrices(q) for q in Q])
        rng=np.random.default_rng(760300+it)
        for j in range(100):
            gap=1+(j%4)
            start=int(rng.integers(21))
            center=j%3
            chosen=np.flatnonzero((np.rint(k[idx]).astype(int)-j//4)%gap==0)
            w=np.sin(pi*np.arange(1,12)/12.)**4
            w/=w.sum()
            q=Q[center]
            G0=np.einsum('k,kij->ij',w,mats[center,start:start+11])
            if len(chosen)<2: chosen=np.array([0,1])
            sub=G0[np.ix_(chosen,chosen)]
            diagonal=sub.diagonal().real
            E,basis=np.linalg.eigh(sub)
            rows=(abs(sub).sum(axis=1)-abs(diagonal))
            lb=(diagonal-rows).min()
            assert lb<=E[0]+1e-9
            z=basis[:,0]
            Y=z@G[chosen]
            phase=R[start:start+11]
            direct=2*np.sum(w*np.einsum("ij,ij->i",(Y*phase*(1j*S*e)).conj(),(Y*phase)@q).real)
            test=abs(E[0]-direct)
            assert test<1e-9
            yield (it,j+1,h,beta,S,center+1,start,gap,len(chosen),diagonal.min(),E[0],E[-1],
                   lb,rows.max(),E[0]-lb,norm(z.imag),test)

def example():
    yield "case n M range velocity step scaled cut minrate wave_norm taylor bound gram overlap0 singular_sum".split()
    for j in range(100):
        M=2+(j%9)
        L=M*M
        n=224+4*(j//9)*8
        x=np.arange(1,10*n+1)
        phase=(1j)**(x%4)
        k=np.arange(M,L+1)
        K=np.sin(k*pi/2).round()/k**2
        v=2*sum(np.sin(k*pi/2).round()**2/k)
        profile=lambda r:np.maximum(1-(r/.75)**2,0)
        a=lambda r:profile(r)**4
        da=lambda r:-8*r/.75**2*profile(r)**3
        norm0=np.sqrt(np.sum(a(x/n-4)**2))
        frame=lambda s:(phase*a(x/n-4-s)+phase.conj()*a(x/n-4+s))/(np.sqrt(2)*norm0)
        f0=frame(0)
        rot=-f0/norm(f0)
        rot[0]+=1.
        rot/=norm(rot)
        H=np.zeros((L,L))
        for r,z in zip(k,K):
            ii=np.arange(r)
            H[ii,r-ii-1]=z
        sn=trnorm(H)
        assert sn<=6/np.sqrt(M)
        assert norm(np.eye(1,len(x))[0]-rot*2*rot[0].conjugate()-f0/norm(f0))<1e-10
        for t,clock in enumerate(np.linspace(2.,2.25,100)):
            f=frame(clock)
            df=(-phase*da(x/n-4-clock)+phase.conj()*da(x/n-4+clock))/(np.sqrt(2)*norm0)
            a1=np.zeros_like(f)
            for r,z in zip(k,K):
                a1[r:]+=z*f[:-r]
                a1[:-r]+=z*f[r:]
            err=norm(df-1j*n/v*a1)
            rate=2*np.real((df*f.conj())[::-1].cumsum()[::-1])
            seg=rate[6*n:6*n+n//4+1]
            ix=seg.argmin()
            assert seg[ix]>.05 and err<=12*L/(n*v)
            assert abs(norm(f)-1)<1e-5
            yield (j,n,M,L,v,t+1,clock,6*n+ix,seg[ix],norm(f),err,12*L/(n*v),
                   abs(np.vdot(f,df).real),abs(np.vdot(f,f0)),sn)

def clifford():
    yield "case n M beta it cut cut_prob bare error omega_shift entropy energy matrix_sym gen sign orbit".split()
    from base import tensor,I,X,Y,Z
    for j in range(100):
        n=5
        M=1+(j%2)
        beta=(.05,.25,.45,.8,1.3)[j//2%5]
        rng=np.random.default_rng(763510+j)
        G=[]
        for s in range(n):
            G.append(tensor([Z]*s+[(X+1j*Y)/2]+[I]*(n-s-1)))
        G=np.array(G)
        rr=rng.normal(size=3)
        rr/=norm(rr)
        r=np.zeros(n)
        r[:3]=rr
        R=np.eye(n)-2*np.outer(r,r)
        L=np.zeros((n,n))
        for a in range(n):
            for b in range(a+M,n):
                L[a,b]=L[b,a]=np.sin(pi*(b-a)/2)/(b-a)**2
        HH=R@L@R.T+1.05*np.eye(n)
        H=sum(HH[u,w]*(dag(G[u])@G[w]) for u in range(n) for w in range(n))
        def creation(x):
            A=np.einsum('i,ijk->jk',x.conj(),G)
            return A+dag(A)
        e,U=np.linalg.eigh(H)
        q,T=np.linalg.eigh(HH)
        omega=gibbs(H,beta)
        A=creation(1j*np.eye(n)[0])
        di=norm(A-tensor([Y]+[I]*(n-1)))
        assert di<1e-10
        cut=3+j%2
        # Bare product comparison exact at fixed temperature.
        rho=omega@omega
        C=HH.copy()
        C[:cut,cut:]=0
        C[cut:,:cut]=0
        H0=sum(C[u,w]*(dag(G[u])@G[w]) for u in range(n) for w in range(n))
        a=2**cut
        b=2**(n-cut)
        HR=sum(C[u,w]*(dag(G[u])@G[w]) for u in range(cut,n) for w in range(cut,n))[:b,:b]
        Om=gibbs(H0,beta)
        OmR=gibbs(HR,beta)
        for it,t in enumerate(np.linspace(0.,6.,100)):
            Ut=(U*np.exp(1j*t*e))@U.T.conj()
            f=1j*((T*np.exp(1j*t*q))@T.T)[:,0]
            Zt=creation(f)
            err=norm(Ut@A@dag(Ut)-Zt)
            assert err<1e-9
            X0=Zt@Om
            reduced=np.einsum('irjs,rs->ij',X0.reshape(a,b,a,b),OmR.conj())
            bare=norm(X0-np.kron(reduced,OmR))**2
            cp=norm(f[cut:])**2
            assert abs(bare-cp)<2e-10
            thermo=norm(omega-Om)
            entropy=-sum(w*np.log(w) for w in abs(f)**2 if w>0)
            v=1j*HH@f
            residual=norm(creation(v)-1j*(H@Zt-Zt@H))
            assert residual<1e-9
            yield (j,n,M,beta,it+1,cut,cp,bare,abs(bare-cp),thermo,entropy,norm(v),
                   norm(H-H.T),residual,di,err)

def optimize():
    yield "case n field beta S it groups budget energy atom_cost step upper lower max_lower gap cross trace norm_dual stationarity best_slack".split()
    for k,n,h,beta,S in settings():
        v,e,Q,err,W,omega=make(n,h,beta)
        phase=np.exp(1j*e*S)
        Z=v*phase
        d=len(omega)
        cells=[Z-Q[0]@Z]+[(Q[j-1]-Q[j])@Z for j in range(1,len(Q))]+[Q[-1]@Z]
        targets=W@np.array(cells).reshape(n,d,d)@W.T
        ix=np.linalg.inv(omega)
        cost=norm(np.linalg.svd(targets@ix,compute_uv=False)[:,0])
        A=np.zeros_like(targets)
        # Derive the exact dual interval from the residual at each step.
        normtarget=norm(targets)
        radius=(.55,.70,.85,1.,1.15)[k%5]
        lower=0.
        previous=normtarget+1.
        Y=targets-A@omega
        for j in range(100):
            gradient=Y@omega
            U,s,Vh=np.linalg.svd(gradient,full_matrices=False)
            nuclear=s.sum(axis=1)
            penalty=norm(nuclear)
            atom=radius*(nuclear/penalty)[:,None,None]*(U@Vh)
            vdot=np.vdot(Y,atom@omega).real
            cross=abs(vdot-radius*penalty)
            assert cross<1.e-9
            upper=norm(Y)
            assert upper<previous+1.e-9
            previous=upper
            lb=(np.vdot(targets,Y).real-radius*penalty)/upper
            lower=max(lower,lb)
            assert lower<upper+1.e-9
            E=(atom-A)@omega
            t=min(1.,max(0.,np.vdot(Y,E).real/(norm(E)**2+1.e-30)))
            val=norm(np.linalg.svd(A,compute_uv=False)[:,0])
            assert val<=radius+1.e-9
            yield (k,n,h,beta,S,j+1,n,radius,normtarget,cost,t,upper,lb,lower,
                   upper-lower,cross,penalty,penalty/upper,abs(np.vdot(Y,E).real),radius-val)
            A+=t*(atom-A)
            Y=targets-A@omega

def clocks():
    # Physical small systems. The graph norm includes the exact energy gap.
    # Searches and certificates pertain to the sampled clock problem only.
    yield "case n h beta scale step groups current best upper common trace orth residual degree same".split()
    for k,n,h,beta,S in settings():
        v,e,Q,err,W,omega=make(n,h,beta)
        ops,_,_=chain(n,2.5,h)
        # Twelve single-site thermal inputs, orthonormalized in graph norm.
        X=np.column_stack([(W.T@P@omega@W).ravel() for row in ops for P in row])
        wt=np.sqrt(1.+e**2)
        A,_=np.linalg.qr(X*wt[:,None])
        U=A/wt[:,None]
        orth=norm(dag(U)@((wt**2)[:,None]*U)-np.eye(U.shape[1]))
        assert orth<1e-10
        grid=np.linspace(-S,S,25)
        phase=np.exp(1j*grid[:,None]*e)
        incoming=phase.conj()[:,:,None]*U
        # Width two. Average the two offsets and allow a separate time on
        # every interval including the clipped intervals at the boundary.
        Q0=np.eye(len(e))
        D=[Q0-Q[1],Q[1],Q0-Q[0],Q[0]-Q[2],Q[2]]
        allmaps=np.stack([phase[:,:,None]*(D0@incoming)-(D0@U) for D0 in D])/np.sqrt(2)
        gram=allmaps.conj().transpose(0,1,3,2)@allmaps
        upper=np.linalg.eigvalsh(gram)[:,:,-1].max(axis=1).sum()
        common=np.linalg.eigvalsh(gram.sum(axis=0))[:,-1].max()
        rng=np.random.default_rng(760605+k)
        choices=np.full(5,int(np.argmax(np.linalg.eigvalsh(gram.sum(axis=0))[:,-1])))
        best=-1.
        for j in range(100):
            if j and j%10==0:
                choices=rng.integers(0,len(grid),size=5)
            _,A0=np.linalg.eigh(gram[np.arange(5),choices].sum(axis=0))
            c=A0[:,-1]
            profits=np.einsum('a,ijab,b->ij',c.conj(),gram,c).real
            choices=profits.argmax(axis=1)
            H=gram[np.arange(5),choices].sum(axis=0)
            val,V0=np.linalg.eigh(H)
            now=val[-1]
            best=max(best,now)
            y=U@V0[:,-1]
            check=sum(norm(phase[t]*(B@(phase[t].conj()*y))-B@y)**2 for B,t in zip(D,choices))*.5
            residual=abs(check-now)
            assert residual<1e-9 and best<=upper+1.e-10 and best>=common-1.e-10
            assert abs(norm(wt*y)-1)<1e-8
            yield (k,n,h,beta,S,j+1,len(D),now,best,upper,common,np.trace(H).real,orth,residual,
                   norm(e*y),int(choices.max()==choices.min()))


def replicas():
    yield "case n h beta strength step bias centered tilted maxcov slack variance bound sums theta graph_gap".split()
    for k,n,h,beta,S in settings():
        ops,J,H0=chain(n,2.5,h)
        omega=gibbs(sum(H0)+sum(J.values()),beta).real
        signs=np.stack([z.diagonal().real for x,y,z in ops])
        A=signs[:,:,None]*signs[:,None,:]
        B=np.broadcast_to(signs[:,:,None],A.shape)
        A=A.reshape(n,-1)
        B=B.reshape(n,-1)
        rho=(omega**2).ravel()
        p=np.array([1.-np.exp(-4.*beta/(b-a)**2.5) for a,b in J.keys()])
        conn=np.zeros((n,n))
        for mask in range(1<<len(p)):
            use=(mask>>np.arange(len(p)))&1
            adj=np.eye(n,dtype=bool)
            for bit,(a,b) in zip(use,J.keys()):
                if bit: adj[a,b]=adj[b,a]=True
            for j in range(n):
                adj|=adj[:,j,None]&adj[j,None,:]
            conn+=np.prod(np.where(use,p,1-p))*adj
        gap=abs(conn.diagonal()-1.).max()
        assert gap<1e-11
        rng=np.random.default_rng(767000+k)
        for j in range(100):
            bias=rng.normal(size=n)
            angle=rng.uniform(-1,1,size=(n,1))
            f=angle*A+(1-abs(angle))*B
            upper=2*conn.sum(axis=1).max()
            z=bias@f
            z=S*z/max(1.,norm(bias))
            w=rho*np.exp(z-z.max())
            w/=w.sum()
            avg=f@w
            cov=(f*w)@f.T-np.outer(avg,avg)
            slack=(2*conn-abs(cov)).min()
            u=rng.normal(size=n)
            u/=norm(u)
            value=u@cov@u
            test=u@f
            theta=rng.uniform(-2.,2.)
            mgf=np.log(w@np.exp(theta*(test-test@w)))
            assert slack>=-1e-10 and value<=upper+1e-10
            assert mgf<=upper*theta**2/2+1e-10
            assert abs(w.sum()-1.)<1e-10
            yield (k,n,h,beta,S,j+1,norm(bias),mgf,norm(avg),abs(cov).max(),slack,
                   value,upper,abs(w.sum()-1.),theta,gap)

if __name__=="__main__":
    t=argparse.ArgumentParser(description=__doc__)
    t.add_argument("--record",action="store_true")
    args=t.parse_args()
    for f in [replicas,clocks,optimize,example,clifford,physical,strings,coherent]:
        store(f.__name__,f(),args.record)
