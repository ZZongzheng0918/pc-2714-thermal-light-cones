"""Check the two filter orders and the discrete telescoping identity on Gibbs cuts."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,chain,projection,store,norm,gibbs,argparse
def order():
    yield "case step n h beta phase T0 source_error gain leading insertion switched comm real_comm aperture lhs rhs error telescope primal dual grad".split()
    for k in range(100):
        h=.24+.023*((17*k+29)%100)
        beta=.1+.01*((37*k+7)%100)
        n=3
        ops,J,F=chain(n,2.5,h)
        H=sum(F)+sum(J.values())
        vals,U=np.linalg.eigh(H.real)
        W=(vals[:,None]-vals).ravel()
        Om=gibbs(H,beta)
        xi=(U.T@(1j*ops[0][1])@Om@U).real.ravel()
        prim=(U.T@ops[0][2]@Om@U).real.ravel()
        residual=norm(xi+W*prim/(2*h))
        assert residual<1.e-11
        R=np.kron(U,U)
        P=[R.T@projection(n,J,F,list(range(i)),beta,steps=24)[0].real for i in [1,2]]
        P1,P2=[x@x.T for x in P]
        Q=np.eye(len(W))-P2
        # Actual two-split observation T=P2 followed by Q1 on that branch.
        obs=(np.eye(len(W))-P1)@P2
        U1=np.exp(1j*W)
        def rotate(Q):
            return U1.conj()[:,None]*Q*U1[None,:]
        effect=rotate(obs.T@obs)
        flux=rotate(Q)-Q
        omega=W[np.argmax(abs(xi))]+(k-50)*.0011
        T0=1.+(k%12)*.63
        x=xi/(1+(T0*(W-omega))**2)
        x=x/norm(x)
        y=flux@x
        B=np.zeros(len(W),complex)
        phase=np.exp(1j*(W-omega))
        G0=Q@x
        sumerr=np.zeros_like(B)
        # In addition to checking the actual vector, use the leading singular
        # direction at the previous step as the warm start for a second probe.
        a=x.copy().astype(complex)
        for T in range(1,101):
            B=B+phase**(T-1)
            mean=B/T
            leading=np.vdot(x,effect@(mean*y))
            insertion=np.vdot(x,mean*(effect@y))
            switched=np.vdot(x,effect@y)
            comm=(mean[:,None]-mean[None,:])*effect
            co=np.vdot(x,comm@y)
            base=np.vdot(x,y)
            aperture=np.vdot(x,(effect-np.eye(len(x)))@y)
            lhs=co-base
            rhs=np.vdot(x,(mean-1)*(effect@y))+aperture-leading
            error=max(abs(lhs-rhs),abs(co-insertion+leading))
            # Sum U_{k-1} Q(U-e^{i omega}) and both endpoints after demodulation.
            sumerr+=phase**(T-2)*np.exp(-1j*omega)*(Q@((U1-np.exp(1j*omega))*x))
            telescope=norm(mean*y-(sumerr+(phase**(-1)-phase**(T-1))*G0)/T)
            assert error<1.e-12 and telescope<1.e-11
            for _ in range(2):
                v=comm.conj().T@(comm@a)
                if norm(v)>1.e-17:
                    a=v/norm(v)
            primal=norm(comm@a)
            dual=norm(comm)
            grad=norm(comm.conj().T@(comm@a)-primal**2*a)
            assert abs(co)<=norm(y)*dual+1.e-12 and primal<=dual+1.e-12
            yield [k,T,n,h,beta,omega,T0,residual,base.real,abs(leading),abs(insertion),
                   abs(switched),abs(co),co.real,abs(aperture),abs(lhs),abs(rhs),error,telescope,primal,dual,grad]
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    store("order",order(),p.parse_args().record)
