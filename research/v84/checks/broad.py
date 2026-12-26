"""Frequency-sum checks for the one-sided exponential output filter.

All examples are finite abstract spectra.  The duration sweep includes a
uniform-window zero.  No spin-chain asymptotic bound is inferred.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, store, norm, argparse


def study():
    yield ("case step dimension harmonic duration box_response broad_response "
           "box_inverse_capped box_power broad_power resolvent_error "
           "filter_error adjoint_error signed_gap support_error "
           "support_min support_slack power_slack").split()
    rng=np.random.default_rng(840831)
    nodes,weight=np.polynomial.legendre.leggauss(48)
    u=(1+nodes)/2
    weight=weight/2
    q=np.exp(-1.)
    for case in range(100):
        dim=6+case%7
        harmonic=1+case%4
        period=float(np.exp(rng.uniform(-2.,2.)))
        omega=np.r_[0.,2*np.pi*harmonic,-2*np.pi*harmonic,
                    rng.uniform(-6.,6.,size=dim-3)]/period
        channels=rng.normal(size=(8,dim))+1j*rng.normal(size=(8,dim))
        y=rng.normal(size=dim)+1j*rng.normal(size=dim)
        # Twenty positive controls concentrate the synthesis on the resonant
        # pair.  The nine-point delay test below remains nontrivial.
        if case%5==0:
            y[:]=0.
            y[1:3]=np.array([1+1j,1-1j])
            channels=rng.uniform(.75,1.25,size=(8,1))*y[None,:]
        y/=norm(y)
        channels/=norm(channels)
        v=channels.sum(axis=0)
        delays=np.linspace(0.,.16/(2*np.pi*harmonic),9)*period
        candidates=channels[:,None,:]*np.exp(1j*delays[:,None]*omega)[None,:,:]
        baseline=(candidates@y.conj()).real.min(axis=1).sum()
        for step in range(100):
            duration=period*(1+(step-49)/500.)
            angle=duration*omega
            grid=np.exp(1j*angle[:,None]*u)
            box=grid@weight
            broad=grid@(weight*np.exp(-u)/(1-q))
            # Integrate the infinite exponential through 40 complete intervals
            # of unit duration in the rescaled integration variable.
            wind=np.exp(-1+1j*angle)
            laplace=(1-q)*broad*(wind[:,None]**np.arange(40)).sum(axis=1)
            resolvent=1/(1-1j*angle)
            resolvent_error=norm(resolvent-laplace)
            filter_error=max(norm((1-wind)*resolvent/(1-q)-broad),
                             norm(np.sinc(angle/(2*np.pi))*np.exp(.5j*angle)-box))
            Z=(1-q)*(1+1j*angle)*y/(1-wind.conj())
            adjoint_error=norm(Z*broad.conj()-y)
            signed=np.vdot(y,v).real
            signed_gap=np.vdot(Z,broad*v).real-signed
            masses=((candidates*broad)@Z.conj()).real
            support=masses.min(axis=1).sum()
            support_error=abs(support-baseline)
            selected=np.einsum("ad,adl->l",np.full((8,len(delays)),1/len(delays)),
                                candidates*broad)
            support_slack=np.vdot(Z,selected).real-support
            power_slack=norm(Z)**2*norm(selected)**2-max(0.,support)**2
            box_amp=abs(box[1])
            broad_amp=abs(broad[1])
            if step==49:
                assert box_amp<2.e-13
                assert abs(broad_amp-1/np.sqrt(1+(2*np.pi*harmonic)**2))<2.e-13
                if case%5==0:
                    assert norm(box*v)<1.e-12 and norm(broad*v)>.09
            assert max(resolvent_error,filter_error,adjoint_error,
                       abs(signed_gap),support_error)<1.e-10
            assert min(support_slack,power_slack)>-1.e-10
            yield [case,step,dim,harmonic,duration,box_amp,broad_amp,
                   1/max(1.e-10,box_amp),norm(box*v)**2,norm(broad*v)**2,
                   resolvent_error,filter_error,adjoint_error,signed_gap,
                   support_error,support,support_slack,power_slack]


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--record",action="store_true")
    store("broad",study(),parser.parse_args().record)
