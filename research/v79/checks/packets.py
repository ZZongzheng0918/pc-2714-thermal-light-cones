"""Discrete time-frequency and signed splitting controls with genuine 3-spin cuts."""
from pathlib import Path
import sys,argparse
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify import env,settings,np,store,dag,norm

def square():
    yield "case h beta T step groups H2 H2_total receiver_total raw_shift sign_swap k_energy reality pulse reverse".split()
    for j,h,beta,T in settings():
        W,w,v,p,f,k,D,sw,*_=env(h,beta)
        n=8
        A=W@D
        ell=A[np.arange(n)*(n+1)]
        # Different receiver coordinates, one and the same sender.
        m=np.repeat(((A[2]-A[2*n])/np.sqrt(2))[None,:],n,axis=0)
        plus=(ell+1j*m)/2
        minus=plus.conj()
        assert norm(plus[:,sw].conj()-plus)<1e-10
        ts=T*np.linspace(.04,1.42,100)
        traj=np.exp(1j*ts[:,None]*w)*v
        x=np.fft.fft(traj,axis=0)/100
        r=x@ell.T
        sp=x@plus.T
        sm=x@minus.T
        dist=((abs(sp)-abs(sm))**2).sum(axis=1)
        receiver=(abs(r)**2).sum(axis=1)
        assert max(dist-receiver)<1e-11 and sum(receiver)<1+1e-10
        direct=np.mean(np.vdot(traj@plus.T,traj@plus.T)-np.vdot(traj@minus.T,traj@minus.T)).real/100
        assert abs(direct-np.sum(abs(sp)**2-abs(sm)**2))<1e-10
        # One positive sector on the output, first average Gaussian, second triangular.
        # Different kernels from the theorem. Test algebraic identities for every bandwidth.
        test=(W[np.arange(n)*(n+1)]+1j*np.repeat(((W[2]-W[2*n])/np.sqrt(2))[None,:],n,axis=0))/(2*np.sqrt(n))
        B=dag(test)@test
        gap=w[:,None]-w
        for i,t in enumerate(ts):
            a=10**(-1+4*i/99)
            R=B*np.exp(-.5*(gap*a)**2)
            ev,U=np.linalg.eigh(R)
            assert ev.min()>-1e-12
            C=(U*np.sqrt(np.maximum(ev,0)))@dag(U)
            S=C*np.maximum(0,1-abs(gap)*np.sqrt(a))
            row=np.exp(1j*t*w)*p*f
            def recover(Y):
                return (1+np.tanh(beta*w/2))*Y/2+Y[sw].conj()/(2*np.cosh(beta*w/2))
            Y=S@D@row
            Z=recover(Y)
            rev=recover(S.conj()@D@row.conj())
            E=np.vdot(Z,w*Z).real
            F=np.vdot(rev,w*rev).real
            swap=norm(rev-Z.conj())
            dec=abs(E-np.vdot(k*Z,k*Z))
            real=norm(Z[sw].conj()-np.exp(-beta*w/2)*Z)
            assert max(swap,dec,real,abs(E-F),-E)<1e-10
            yield j,h,beta,T,i+1,n,dist[i],sum(dist),sum(receiver),norm(C-S),swap,dec,real,E,F

if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--record",action="store_true")
    store("square",square(),cli.parse_args().record)
