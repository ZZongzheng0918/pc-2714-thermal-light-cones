from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse,chain,unitary,gibbs,I,X,Y,Z,tensor

"""Small-chain checks use the physical Gibbs transport at every cut."""
from scipy.integrate import solve_ivp
from numpy.polynomial.legendre import leggauss
from functools import lru_cache

def setup(n,h,beta):
    ops,bonds,field=chain(n,2.5,h)
    H=sum(bonds.values())+sum(field)
    w=gibbs(H,beta)
    E,U=np.linalg.eigh(H)
    def tau(s,v):
        t=(U*np.exp(1j*s*E))@dag(U)
        return t@v@dag(t)
    V=ops[0][1]@w
    @lru_cache(None)
    def frame(k):
        K=sum(A for (i,j),A in bonds.items() if i<k<=j)
        F=H-K
        def rhs(z,S):
            energies,W=np.linalg.eigh(F+z*K)
            x=beta*(energies[:,None]-energies)/4
            g=np.ones_like(x)
            np.divide(np.tanh(x),x,out=g,where=x!=0)
            A=W@(g*(dag(W)@K@W))@dag(W)
            return (-beta/4*A@S.reshape(H.shape)).ravel()
        y=solve_ivp(rhs,(0,1),np.eye(len(E),dtype=complex).ravel(),
                    rtol=1e-10,atol=1e-12,method="DOP853")
        assert y.success
        S=y.y[:,-1].reshape(H.shape)
        oo,bb,ff=chain(n-k,2.5,h)
        right=gibbs(sum(ff)+sum(bb.values()),beta)
        m=2**k
        rows=[(S@np.kron(a.reshape(m,m),right)@dag(S)).ravel() for a in np.eye(m*m)]
        Q=np.linalg.qr(np.array(rows).T)[0]
        assert norm(Q@dag(Q)@w.ravel()-w.ravel())<1e-8
        return Q
    def proj(k,v):
        if k==0: return np.zeros_like(v)
        Q=frame(k)
        return (Q@(dag(Q)@v.ravel())).reshape(H.shape)
    def group(k,v,adj=False):
        if adj: return proj(k,v-proj(k-1,v))
        y=proj(k,v)
        return y-proj(k-1,y)
    # Test d=1 and N=2. The last site of the prefix has index k-1.
    def detector(k,nu,threshold,T,order=44):
        v,wg=leggauss(order)
        v*=5*T
        wg*=5*np.exp(-.5*(v/T)**2)/np.sqrt(2*np.pi)
        B=sum((k+1-i)**(-2.5)*ops[i][2] for i in range(k))
        z=np.diag(B).real/norm(B,2)
        b=np.tanh(beta*nu/4)
        signed=.5*(z[:,None]-z)+.5*b*(z[:,None]+z)
        alt=(z[:,None]-np.exp(-beta*nu/2)*z)/(1+np.exp(-beta*nu/2))
        assert norm(signed-alt)<1e-10
        active=abs(signed)>threshold
        assert np.all(~active|((abs(z[:,None])>threshold/2)|(abs(z)>threshold/2)))
        Y=signed*active
        def apply(A,adj=False):
            if not adj: A=group(k,A)
            out=sum(c*np.exp((-1j if adj else 1j)*nu*t)*tau(t,Y*tau(-t,A))
                    for t,c in zip(v,wg))
            if adj: out=group(k,out,True)
            return out
        return apply
    return V,w,tau,proj,group,detector

def thermal():
    yield "sites field beta cut frequency adjoint prefix quadrature norm_sq".split()
    rng=np.random.default_rng(44)
    for n in (4,5):
        for h in (.5,1.12):
            for beta in (.4,1.1):
                V,w,tau,P,A,F=setup(n,h,beta)
                for k in range(1,n-1):
                    for nu in (-1.,0.,.8):
                        x=tau(.65,V)
                        y=rng.normal(size=x.shape)+1j*rng.normal(size=x.shape)
                        y/=norm(y)
                        f=F(k,nu,.2,.22)
                        out=f(x)
                        back=f(y,True)
                        err=abs(np.vdot(y,out)-np.vdot(back,x))
                        ins=norm(P(k,back)-back)
                        quad=norm(out-F(k,nu,.2,.22,64)(x))
                        assert max(err,ins,quad)<1e-9
                        assert norm(out)<=norm(A(k,x))+1e-10
                        yield n,h,beta,k,nu,err,ins,quad,norm(out)**2

def physical():
    yield "sites field beta frequency threshold mass square_return pair_error remote_real".split()
    for n in (4,5):
        for h in (.36,.98):
            for beta in (.6,1.):
                V,w,tau,P,A,F=setup(n,h,beta)
                for nu in (0.,1.25):
                    for threshold in (.1,.35):
                        fs=[F(k,nu,threshold,.2) for k in range(1,n-1)]
                        times=np.linspace(.05,3.5,9)
                        packets=[]
                        mass=0.
                        for s in times:
                            Xs=tau(s,V)
                            row=[]
                            for f in fs:
                                g=f(Xs)
                                mass+=norm(g)**2/len(times)
                                row.append(f(g,True))
                            packets.append(row)
                        Z=sum(tau(-s,sum(row)) for s,row in zip(times,packets))/len(times)
                        square=norm(Z)**2
                        pair=remote=0.
                        for i,s in enumerate(times):
                            for j,u in enumerate(times):
                                for a,Y in enumerate(packets[i]):
                                    for b,X in enumerate(packets[j]):
                                        y=np.vdot(Y,tau(s-u,X)).real/len(times)**2
                                        pair+=y
                                        if abs(s-u)>.9 and abs(a-b)<=abs(s-u):
                                            remote+=y
                        err=abs(pair-square)
                        assert err<1e-9 and abs(np.vdot(V,Z)-mass)<1e-10
                        assert mass**2<=square+1e-10
                        yield n,h,beta,nu,threshold,mass,square,err,remote

def paths():
    # All subsets of the 12 vertices. Solve a fractional chain cover
    # independently of the exhaustive maximum-weight antichain search.
    from scipy.optimize import linprog
    yield "sites field beta frequency speed horizon total antichain chain_cost marginal_error dual_gap".split()
    subsets=((np.arange(1,4096)[:,None]>>np.arange(12))&1).astype(float)
    for n in (4,5):
        times=np.linspace(.17,2.9,12//(n-2))
        dt=np.subtract.outer(np.repeat(np.arange(len(times)),n-2),
                             np.repeat(np.arange(len(times)),n-2))
        pos=np.tile(np.arange(n-2),len(times))
        dx=abs(np.subtract.outer(pos,pos))
        for h in (.36,1.17):
            for beta in (.52,1.2):
                V,w,tau,P,A,F=setup(n,h,beta)
                for nu in (0.,1.06):
                    fs=[F(k,nu,.14,.17) for k in range(1,n-1)]
                    z=np.array([norm(f(tau(s,V)))**2 for s in times for f in fs])
                    for speed in (.2,.7,1.3):
                        for horizon in (1,3):
                            below=(dt>0)&(dx<=dt*np.where(dt<=horizon,speed,2.))
                            assert not np.any((below@below)&~below)
                            both=below|below.T
                            size=subsets.sum(1)
                            edges=((subsets@both)*subsets).sum(1)
                            mx=max(subsets[edges==0]@z)
                            chains=subsets[edges==size*(size-1)]
                            result=linprog(np.ones(len(chains)),A_eq=chains.T,b_eq=z,
                                           method="highs",options={"primal_feasibility_tolerance":1e-10,
                                           "dual_feasibility_tolerance":1e-10})
                            assert result.success and min(result.x)>=-1e-10
                            residual=max(abs(chains.T@result.x-z))
                            gap=abs(result.fun-mx)
                            assert max(gap,residual)<1e-9
                            yield n,h,beta,nu,speed,horizon,sum(z),mx,result.fun,residual,gap

def graph():
    # Noncommuting synthetic projections. Check the algebra, including
    # the boundary terms with nonconstant times at neighboring cuts.
    yield "seed n slope g defect window telescope shifted product reconstruction".split()
    for seed in range(6):
        rng=np.random.default_rng(224+seed)
        for n in (9,17):
            m=n+1
            E=np.eye(m,dtype=complex)
            Ps=[0*E]
            for i in range(1,m):
                H=rng.normal(size=(m,m))+1j*rng.normal(size=(m,m))
                rot=unitary((H+dag(H))/(1+abs(np.subtract.outer(np.arange(m),np.arange(m))))**2,.07)
                Ps.append(rot[:,:i]@dag(rot[:,:i]))
            def P(i): return Ps[i] if 0<=i<=n else (E if i>n else Ps[0])
            x=rng.normal(size=m)+1j*rng.normal(size=m)
            x/=norm(x)
            H=rng.normal(size=(m,m))
            H=(H+H.T)/(1+abs(np.subtract.outer(np.arange(m),np.arange(m))))**2
            H/=norm(H,2)
            Icur=[1j*(H@p-p@H) for p in Ps]
            nodes,weights=leggauss(32)
            for slope in (.1,.4,.9):
                time=lambda j:slope*(.4*j+.5*np.cos(j+.3))
                def vec(t): return unitary(H,t)@x
                for g in (1,3):
                    window=telescope=defect=rec=pe=0.
                    for i in range(1-g,n+g+1):
                        D=lambda r:P(i+r)-P(i-r)
                        C=lambda r:E-D(r)
                        e=P(i-g)@(E-P(i+g))
                        d=D(g)
                        v=vec(time(i))
                        window+=norm(d@v)**2
                        telescope+=np.vdot(v,d@v).real
                        defect+=2*np.vdot(v,e@v).real
                        assert norm(d@d-d-e-dag(e))<1e-10
                        q=E.copy()
                        out=E*0
                        r=g
                        terms=[]
                        while True:
                            out+=q@D(r)
                            if norm(C(r))<1e-10: break
                            term=q@(C(r)-E)
                            q=q@C(r)
                            pe=max(pe,norm(q-C(r)-sum((z@C(r) for z in terms),start=0*E)))
                            terms.append(term)
                            r*=2
                        rec=max(rec,norm(out-E))
                    shifted=2*g
                    for j in range(1,n+1):
                        a,b=time(j-g),time(j+g)
                        for node,wt in zip(nodes,weights):
                            v=vec((a+b+(b-a)*node)/2)
                            shifted+=.5*(b-a)*wt*np.vdot(v,Icur[j]@v).real
                    assert max(rec,pe,abs(window-telescope-defect),abs(telescope-shifted))<1e-9,(rec,pe,window,telescope,defect,shifted)
                    yield seed,n,slope,g,defect,window,telescope,shifted,pe,rec

if __name__=="__main__":
    q=argparse.ArgumentParser()
    q.add_argument("--save",action="store_true")
    a=q.parse_args()
    store("thermal",thermal(),a.save)
    store("physical",physical(),a.save)
    store("paths",paths(),a.save)
    store("graph",graph(),a.save)
