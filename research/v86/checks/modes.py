"""Causal convolution versus the signed diagonal Fourier pairing.

Three physical spins, both time orientations, a compressed evolution,
and a common interval mean. This uses the discrete delay kernel on a circle
of four times the observation length. The spectral windows are nested.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,store,chain,gibbs,norm,dag,argparse
def study():
    yield ("case step h beta duration delay start orientation mean_norm "
           "direct fourier signed_low signed_high absolute_low bound total_bound "
           "split_error zero_error derivative_error").split()
    L=100
    x=np.arange(L)
    circ=4*L
    m=np.arange(circ)
    freq=np.minimum(m,circ-m)
    for c in range(100):
        beta=.024+.37*((13*c+11)%100)/99
        h=.19+1.15*((31*c+9)%100)/99
        ops,J,fields=chain(3,2.5,h)
        H=sum(J.values())+sum(fields)
        Om=gibbs(H,beta)
        xi=(1j*ops[0][1]@Om).ravel()
        A=np.kron(H,np.eye(8))-np.kron(np.eye(8),H.T)
        X=np.array([(np.kron(z.reshape(2,2),np.eye(4))@Om).ravel() for z in np.eye(4)])
        O=np.linalg.qr(X.T)[0]
        P=O@dag(O); Q=np.eye(64)-P
        C=Q@A@Q
        F=1j*Q@A@P
        sigma=1 if c%2 else -1
        dt=(.5+6.*((41*c+5)%100)/99)/L
        d=2+(7*c)%23
        b=1+c%8
        def evol(H):
            w,T=np.linalg.eigh(H)
            def u(t,v):
                return ((v@T.conj())*np.exp(1j*t[:,None]*w))@T.T
            return u
        U,V=evol(A),evol(C)
        t=sigma*dt*x
        state=U(t,xi)
        receiver=Q@np.kron(ops[0][2],np.eye(8))@Q
        mean=U(-t,state@receiver.T).mean(axis=0)
        output=U(t,mean)@dag(receiver).T
        f=V(-t,state@F.T)
        g=sigma*V(-t,output@Q.T)/(1+(x/L)**2)[:,None]**2
        # Derivative identity, both orders are evaluated separately.
        deriv=sigma*(V(-t,state@(1j*Q@A).T)-V(-t,state@Q.T)@(1j*C).T)
        derr=norm(deriv-sigma*f)
        assert derr<1.e-10
        f[:b]=0
        response=(x[None,:]>=x[:,None]+d)@g
        direct=np.vdot(f,response).real
        fp,gp=[np.fft.fft(z,n=circ,axis=0,norm="ortho") for z in (f,g)]
        coeff=np.fft.ifft(((m>=d)&(m<=L)).astype(float))*circ
        prod=(fp.conj()*gp).sum(axis=1)
        summands=(prod*coeff).real
        full=summands.sum()
        zero=abs(summands[0]-(L-d+1)*np.vdot(f.sum(axis=0),g.sum(axis=0)).real/circ)
        mass=norm(f)*norm(g)
        assert max(zero,abs(full-direct))<1.e-9
        for step in range(100):
            take=freq<=step
            lo=summands[take].sum()
            hi=summands[~take].sum()
            bound=abs(coeff[~take]).max()*norm(fp[~take])*norm(gp[~take])
            total=mass/np.sin(np.pi*(step+1)/circ)
            assert abs(hi)<=bound+1.e-9 and bound<=total+1.e-9
            yield [c,step,h,beta,dt*L,d,b,sigma,norm(mean),direct,full,lo,hi,
                   abs(summands[take]).sum(),bound,total,abs(lo+hi-direct),zero,derr]
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    store("modes",study(),p.parse_args().record)
