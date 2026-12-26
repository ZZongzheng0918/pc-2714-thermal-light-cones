"""Finite checks for location-dependent likelihoods and leafwise propagation times."""
from pathlib import Path
import sys, argparse
sys.path.insert(0, str(Path(__file__).resolve().parent))
from base import np, norm, dag, store, projection, chain, gibbs

def settings():
    for j in range(100):
        yield (j, (.095,.31,.57,.83,1.19)[j % 5], (.1,.24,.51,.81,1.13)[(j//5) % 5],
               (1.7,3.2,5.,8.3)[j//25])

def spin(h,beta,origin,cuts):
    ops,J,f=chain(4,2.5,h)
    H=sum(J.values())+sum(f)
    e,U=np.linalg.eigh(H.real)
    Om=gibbs(H,beta)
    gap=(e[:,None]-e).ravel()
    projections=[]
    for i in cuts:
        Q,err,_,_=projection(4,J,f,range(i),beta,steps=48)
        assert err<1.e-8
        projections.append((Q@dag(Q)).real)
    # The real projection includes both imaginary and real string columns.
    words=[]
    p=np.eye(16)
    for x,y,z in ops[origin:]:
        words.extend([p@y,p@z])
        p=p@x
    words=np.stack(words)
    strings=(1j*words@Om).reshape(len(words),-1)
    assert norm((strings@dag(strings)).real-np.eye(len(strings)))<1.e-9
    return ops,Om,gap,np.kron(U,U),projections,words,strings

def reduced(C):
    # Remove the first two spins, keeping both of the final spins.
    return np.trace(C.reshape(-1,4,4,4,4),axis1=1,axis2=3)

def excess(C):
    return np.maximum(0.,np.linalg.eigvalsh((C+C.conj().swapaxes(-2,-1))*.5)).sum(axis=-1)

def localtag():
    yield ("case h beta T step time control_mass single_mass full_control reduced_control "
           "isolated_control full_single reduced_single isolated_single tag_full tag_reduced "
           "trace_error order_slack reference_cost reference_gap linear_orth split_error").split()
    for j,h,beta,T in settings():
        ops,Om,gap,B,(P2,P3),words,strings=spin(h,beta,1,(2,3))
        full=Om@Om
        ref=reduced(full)[0]
        _,J2,f2=chain(2,2.5,h)
        root=gibbs(sum(J2.values())+sum(f2),beta)
        isolated=root@root
        cost=excess(ref-isolated)
        # Four-spin control, two commuting remote tags on the first site.
        tags=np.stack([(.5*np.eye(16)+.5*s*ops[0][0]) for s in (1,-1)])
        controlled=tags@words[[2,4]]
        O=controlled.sum(axis=0)
        assert norm(O-dag(O))+abs(np.trace(O))+norm(O@O-np.eye(16))<1.e-9
        single=ops[1][1]
        initial=(1j*np.stack([O,single])@Om).reshape(2,-1)
        times=np.linspace(0.,T,100)
        # The common pulse is the cumulative mixture at the first 'step' times.
        ph=np.exp(1j*times[:,None]*gap)
        V=(ph[None,:,:]*(initial@B)[:,None,:])@B.T
        R=V-(V@dag(strings)).real@strings
        orth=norm((R@dag(strings)).real,axis=2).max(axis=0)
        # Two physical groups P3-P2 and 1-P3. Omit smaller positions in both trials.
        Y=np.stack([R@(P3-P2),R-R@P3],axis=2).reshape(2,100,2,16,16)
        P=Y@Y.conj().swapaxes(3,4)
        Q=Y.conj().swapaxes(3,4)@Y
        mix=np.stack([P,Q],axis=3).cumsum(axis=1)/np.arange(1,101)[None,:,None,None,None,None]
        # Separate comparison on the unprojected two tagged branches.
        W=(1j*controlled@Om).reshape(2,-1)
        tagged=((ph[:,None,:]*(W@B)[None,:,:])@B.T).reshape(100,2,16,16)
        split=norm(tagged.sum(axis=1).reshape(100,-1)-V[0],axis=1)
        raw=(tagged.conj().swapaxes(2,3)@tagged).cumsum(axis=0)/np.arange(1,101)[:,None,None,None]
        factor=1.4
        for k,t in enumerate(times):
            states=np.concatenate([mix[:,k].reshape(8,16,16),raw[k]])
            probs=np.trace(states,axis1=1,axis2=2).real
            small=reduced(states)
            submass=np.trace(small,axis1=1,axis2=2).real
            err=max(abs(probs-submass))
            G=excess(states-factor*probs[:,None,None]*full)
            L=excess(small-factor*probs[:,None,None]*ref)
            I=excess(small-factor*probs[:,None,None]*isolated)
            slack=min(G-L)
            diff=max(abs(L-I))
            # Monotonicity requires the true reduced reference. For an isolated
            # reference a trace distance term controls the difference.
            assert slack>=-1.e-10 and max(abs(L-I)-factor*probs*cost)<1.e-10
            assert max(err,orth[k],split[k])<1.e-9
            agg=lambda v:[sum(v[:4]),sum(v[4:8]),sum(v[8:])]
            g,l,q=agg(G),agg(L),agg(I)
            p=[sum(probs[:4:2]),sum(probs[4:8:2])]
            yield (j,h,beta,T,k+1,t,*p,g[0],l[0],q[0],g[1],l[1],q[1],g[2],l[2],
                   err,slack,cost,diff,orth[k],split[k])

def primitive(nodes,w,endpoints):
    # Integrate the Legendre interpolant of fixed shared derivative samples,
    # preserving the orientation when the upper limit is negative.
    q=np.polynomial.legendre
    count=len(nodes)
    P=q.legvander(nodes,count-1)
    H=q.legvander(endpoints,count)-q.legvander([0.],count)
    H[:,2:]=H[:,2:]-H[:,:-2]
    return ((.5*H[:,1:])@P.T)*w

def clocks():
    yield ("case h beta T step u0 u1 u2 u3 change nonlinear_change derivative_error "
           "nonlinear_error wrong_sign clock_bound slack descendant_error "
           "naive_single_clock linear_change transport_norm").split()
    nodes,weights=np.polynomial.legendre.leggauss(80)
    for j,h,beta,T in settings():
        ops,Om,gap,B,(P1,P2,P3),_,strings=spin(h,beta,0,(1,2,3))
        D=B.T@P2@B
        left=B.T@P1@B
        right=B.T@P3@B
        base=(1j*ops[0][1]@Om).ravel()@B
        v=base*np.exp(1j*T*gap)
        # A true central Gibbs cut and its two descendant splits.
        def leaves(a):
            z=a.reshape(100,4,-1)
            return np.stack([z[:,0]@left,z[:,1]-z[:,1]@left,
                             z[:,2]@right,z[:,3]-z[:,3]@right],axis=1)
        radius=min(2.,T*.5)
        rng=np.random.default_rng(781400+j)
        signs=rng.choice([-1.,1.],size=(100,4))
        delays=radius*np.linspace(.01,1.,100)[:,None]*signs*rng.uniform(.2,1.,(100,4))
        # U_s [iL,D] U_{-s} applied to V(T), evaluated at a common grid.
        shift=np.exp(1j*radius*nodes[:,None]*gap)
        kernel=1j*(gap[:,None]-gap)*D
        derivative=(shift.conj()*v)@kernel.T*shift
        # Integrate before evaluating the leaf-level clocks. For 1-D the sign flips.
        coeff=primitive(nodes,weights,delays.ravel()/radius)*radius
        integrated=coeff@derivative
        sig=np.array([1.,1.,-1.,-1.])[None,:,None]
        predicted=leaves(integrated)*sig
        angles=np.exp(1j*delays.ravel()[:,None]*gap)
        early=angles.conj()*v
        linear_basis=strings@B
        def linear(x):
            return (x@dag(linear_basis)).real@linear_basis
        def differ(x,xnow):
            return leaves((x@D)*angles-xnow@D)*sig+leaves((x*angles-xnow).reshape(100,4,-1)*((1-sig)*.5))
        actual=differ(early,v)
        lin=differ(linear(early),linear(v))
        nonlinear=differ(early-linear(early),v-linear(v))
        # For the two parents use exactly opposite derivatives. The Cauchy
        # bound uses the maximum clock length once and the full two-sided
        # interval of the shared derivative, with no leaf count multiplier.
        total=2*radius*np.dot(weights,norm(derivative,axis=1)**2)
        A=derivative@left
        C=derivative@right
        isometry=max(abs(norm(A,axis=1)**2+norm(derivative-A,axis=1)**2+
                         norm(C,axis=1)**2+norm(derivative-C,axis=1)**2-
                         2*norm(derivative,axis=1)**2))
        transport=max(abs(norm(early,axis=1)-1))
        single=delays[:,0]
        common=np.exp(1j*single[:,None]*gap)
        change=(common.conj()*v)@D*common-v@D
        alt=leaves(np.repeat(change,4,axis=0))*sig
        for k,u in enumerate(delays):
            error=norm(predicted[k]-actual[k])
            nl_error=norm(predicted[k]-lin[k]-nonlinear[k])
            wrong=norm(predicted[k]+actual[k])
            bound=max(abs(u))*total
            value=norm(actual[k])**2
            assert bound-value>=-1.e-9
            assert max(error,nl_error,isometry,transport)<1.e-9
            yield (j,h,beta,T,k+1,*u,value,norm(nonlinear[k])**2,error,nl_error,
                   wrong,bound,bound-value,isometry,norm(actual[k]-alt[k]),norm(lin[k]),transport)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--record",action="store_true")
    args=p.parse_args()
    for f in (localtag,clocks):
        store(f.__name__,f(),args.record)
