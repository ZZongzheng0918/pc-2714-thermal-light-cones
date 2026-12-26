"""Adversarial Gibbs-prefix pairs on the three-site Ising chain.

The optimizations vary the full real unit spheres of two SLD increments.
The Hermitian witness X+Y realizes both increments. It need not arise
from the time evolution of a single-site source. No large-volume claim.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from base import np, norm, store, chain, tensor, dag, I, X, Y, Z, argparse


def rise(z):
    out=np.zeros_like(z)
    out[z>=1]=1.
    mid=(z>0)&(z<1)
    a=-1./z[mid]
    b=-1./(1.-z[mid])
    out[mid]=np.exp(a-np.logaddexp(a,b))
    return out


def s4(A):
    return norm(dag(A)@A)**.5


def prefix_projector(gamma,k):
    # An independent SLD Sylvester solve for a Hermitian input.
    a,b=2**k,2**(3-k)
    def reduced(A):
        return A.reshape(a,b,a,b).trace(axis1=1,axis2=3)
    val,W=np.linalg.eigh(reduced(gamma))
    assert val.min()>0
    def project(G):
        rhs=reduced(G@gamma+gamma@G)
        result=W@((W.T@rhs@W)/(val[:,None]+val))@W.T
        return np.kron(result,np.eye(b))
    return project


def study():
    yield ("case step colder h beta threshold gram_error sld_error unit_error "
           "ceiling initial value improvement saturation gap residual "
           "trace_error scaled_high unfiltered reverse witness_norm "
           "modular_norm holder_ratio mask_ratio").split()
    # First 4 and 16 basis elements span the one- and two-site prefixes.
    letters=(I,X,Y,Z)
    pauli=np.array([tensor((P,Q,R)) for R in letters for Q in letters
                    for P in letters])
    for case in range(100):
        group=case//2
        cold=case%2
        h=.20+1.15*((group*31+3)%50)/49
        beta=(.85+.80*((group*23+7)%50)/49 if cold else
              .025+.25*((group*23+7)%50)/49)
        W=.06+1.95*((group*13+7)%50)/49
        ops,J,fields=chain(3,2.5,h)
        H=(sum(J.values())+sum(fields)).real
        e,U=np.linalg.eigh(H)
        d=e[:,None]-e
        p=np.exp(-beta*(e-e.min()))
        p/=p.sum()
        pur=U*np.sqrt(p)
        gamma=pur@pur.T
        P1=prefix_projector(gamma,1)
        P2=prefix_projector(gamma,2)
        feat=(pauli@pur).reshape(64,-1)
        gram=(feat.conj()@feat.T).real
        # Lower triangular whitening preserves every leading prefix.
        L=np.linalg.cholesky((gram+gram.T)/2)
        coord=np.linalg.solve(L,np.eye(64))
        basis=(coord@pauli.reshape(64,-1)).reshape(64,8,8)
        F=(basis@pur).reshape(64,-1)
        gram_error=abs((F.conj()@F.T).real-np.eye(64)).max()
        assert gram_error<1.e-8
        A=basis[16:]
        B=basis[4:16]
        V=J[1,2].real
        Ve=U.T@V@U
        high=Ve*rise(d/W-1.)
        R=U@high@U.T
        # T_ab=Im tr Gamma A_a B_b R. The SVD is used only to check.
        T=(F[16:].conj()@(B@R@pur).reshape(12,-1).T).imag
        cap=np.linalg.svd(T,compute_uv=False)[0]
        assert cap>1.e-10
        # Finite q=4 test, using the true shifted matrix norm here.
        sigma=.05
        s=beta/4+sigma
        four=s4(np.exp(beta*d/4)*high*p**.25)
        envelope=2*np.sqrt(2.)*np.exp(-sigma*W)*s4(np.exp(s*d)*Ve*p**.25)
        assert four<=envelope+1.e-9
        modular=norm(np.exp(.5*beta*d)*high,ord=2)
        assert cap<=modular+1.e-8
        k=np.arange(1,13)
        b=np.sin((group+1.5)*k)+np.cos(.51*k*k)
        b/=norm(b)
        initial=prev=norm(T@b)
        for step in range(100):
            a=T@b
            a/=norm(a)
            b=T.T@a
            b/=norm(b)
            value=a@T@b
            residual=norm(T@b-value*a)
            assert prev-1.e-10<=value<=cap+1.e-10
            prev=value
            x=(a@A.reshape(48,-1)).reshape(8,8)
            y=(b@B.reshape(12,-1)).reshape(8,8)
            G=x+y
            sld=max(norm(P1(G)),norm(P2(G)-y),norm(G-dag(G)))
            unit=max(abs(norm(x@pur)-1.),abs(norm(y@pur)-1.),
                     abs(np.vdot(x@pur,y@pur).real))
            direct=np.trace(gamma@x@y@R).imag
            error=abs(direct-value)
            assert max(sld,unit,error)<1.e-8
            unfiltered=np.trace(gamma@x@y@V).imag
            reverse=np.trace(gamma@x@y@R.T).imag
            scaled=np.exp(sigma*W)*direct
            holder=direct/(np.sqrt(norm(y,ord=2))*four)
            assert holder<=1.+1.e-8
            yield [case,step,cold,h,beta,W,gram_error,sld,unit,cap,initial,
                   value,value-initial,value/cap,cap-value,residual,error,
                   scaled,unfiltered,reverse,norm(G,ord=2),modular,holder,
                   four/envelope]


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    store("search",study(),p.parse_args().record)
