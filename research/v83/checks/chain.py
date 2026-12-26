"""Three spins: check signed displacements, actual Gibbs cuts and mixed commutators."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, chain as spin_chain, projection, store, norm, gibbs, argparse


def study():
    yield ("case step n h beta s omega packet_time gibbs_error source_error "
           "cross power increments signed_error telescope causal_gain "
           "causal_power causal_far causal_strip causal_error mixed_gain "
           "mixed_comm inserted filtered aperture phase_error mixed_error").split()
    for case in range(100):
        n=3
        h=.24+.023*((17*case+29)%100)
        beta=.1+.01*((37*case+7)%100)
        s=.13*((53*case+11)%101-50)
        ops,J,fields=spin_chain(n,2.5,h)
        H=sum(fields)+sum(J.values())
        vals,U=np.linalg.eigh(H.real)
        W=(vals[:,None]-vals).ravel()
        Om=gibbs(H,beta)
        xi=(U.T@(1j*ops[0][1])@Om@U).real.ravel()
        prim=(U.T@ops[0][2]@Om@U).real.ravel()
        source_error=norm(xi+W*prim/(2*h))
        assert source_error<1.e-11 and abs(norm(xi)-1.)<1.e-12
        R=np.kron(U,U)
        P=[]
        gibbs_error=0.
        for i in [1,2]:
            cols,err,_,_=projection(n,J,fields,list(range(i)),beta,steps=24)
            gibbs_error=max(gibbs_error,err)
            D=R.T@cols.real
            P.append(D@D.T)
            assert norm(P[-1]@P[-1]-P[-1])<1.e-12
        P1,P2=P
        eye=np.eye(len(W))
        Q1,Q2=eye-P1,eye-P2
        F=(Q1+Q2)/2
        # Position observation from two successive Gibbs projections.
        obs=Q1@P2
        phase1=np.exp(1j*W)
        def step(A):
            return phase1.conj()[:,None]*A*phase1[None,:]-A
        effect=step(obs.T@obs)+obs.T@obs
        flux=step(F)
        flux2=step(Q2)
        x=np.exp(1j*s*W)*xi
        Fx=F@x
        prev=Fx
        total=np.zeros_like(x)
        total2=np.zeros_like(x)
        cross=0.
        increments=0.
        # The second probe uses a normalized resolvent packet at the same s.
        omega=W[np.argmax(abs(xi))]+(case-50)*.0011
        packet_time=1.+(case%12)*.63
        Xs=np.exp(1j*s*(W-omega))*xi/(1+(packet_time*(W-omega))**2)
        Xs/=norm(Xs)
        JX=flux@Xs
        PJX=effect@JX
        B=np.zeros_like(x)
        for T in range(1,101):
            k=T-1
            pk=np.exp(1j*k*W)
            pT=np.exp(1j*T*W)
            value=pT.conj()*(F@(pT*x))
            jump=value-prev
            cross+=2*np.vdot(prev-Fx,jump).real
            increments+=norm(jump)**2
            power=norm(value-Fx)**2
            signed_error=cross-power+increments
            prev=value
            # Independent accumulation using the original one-step operator.
            total+=pk.conj()*(flux@(pk*x))
            total2+=pk.conj()*(flux2@(pk*x))
            delta2=pT.conj()*(Q2@(pT*x))-Q2@x
            telescope=max(norm(total-(value-Fx)),norm(total2-delta2))
            # The earlier input uses P1, whereas displacement uses Q2.
            causal_gain=np.vdot(x,delta2).real
            causal_power=norm(delta2)**2
            causal_far=2*np.vdot(P1@x,total2).real
            causal_strip=2*np.vdot((P2-P1)@x,delta2).real
            causal_error=causal_far-causal_gain-causal_power+causal_strip
            # Mixed left vector from the reverse conjugation at lag T.
            Y=F@Xs-pT*(F@(pT.conj()*Xs))
            B+=np.exp(1j*k*(W-omega))
            mean=B/T
            comm=(mean[:,None]-mean[None,:])*effect
            mixed=np.vdot(Y,comm@JX)
            gain=np.vdot(Y,JX)
            inserted=np.vdot(Y,mean*PJX)
            filtered=np.vdot(Y,effect@(mean*JX))
            aperture=np.vdot(Y,(effect-eye)@JX)
            phase_error=np.vdot((mean.conj()-1)*Y,PJX)
            # Check the full complex identities, retaining signed real outputs.
            mixed_error=max(abs(mixed-inserted+filtered),
                            abs(mixed-gain-phase_error-aperture+filtered))
            assert max(abs(signed_error),telescope,abs(causal_error),mixed_error)<1.e-10
            yield [case,T,n,h,beta,s,omega,packet_time,gibbs_error,source_error,
                   cross,power,increments,signed_error,telescope,causal_gain,
                   causal_power,causal_far,causal_strip,causal_error,gain.real,
                   mixed.real,inserted.real,filtered.real,aperture.real,
                   phase_error.real,mixed_error]


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--record",action="store_true")
    store("chain",study(),parser.parse_args().record)
