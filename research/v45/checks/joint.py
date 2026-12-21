"""A joint threshold test and two signs of the common-band identity."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from current import np, norm, dag, store, argparse, setup, kernels

def joint():
    # Real Gibbs projections and the full matrix of U. Twelve distinct
    # measurement rows per parameter family, including time shifts.
    yield "sites field beta step threshold full_score hot_loss spectral_bound exact_error band_error phase_error".split()
    n=4
    size=4**n
    for h in (.41,1.05):
        for beta in (.45,1.16):
            V,w,tau,P,frame,ops=setup(n,h,beta)
            H=h*sum(z[0] for z in ops)+sum(
                ops[i][2]@ops[j][2]/(j-i)**2.5 for i in range(n) for j in range(i+1,n))
            energies,Q=np.linalg.eigh(H)
            E=(energies[:,None]-energies[None,:]).ravel()
            B=np.kron(Q,Q.conj())
            def U(t): return (B*np.exp(1j*t*E))@dag(B)
            P0=np.zeros((size,size),complex)
            Id=np.eye(size)
            Ps=[P0]+[frame(k)@dag(frame(k)) for k in range(1,n)]+[Id]
            Ds=[b-a for a,b in zip(Ps,Ps[1:])]
            A=sum(Id-p for p in Ps[1:-1])
            L=(B*E)@dag(B)
            J=1j*(A@L-L@A)
            # One column per actual propagated initial Pauli.
            x=tau(.73,V).ravel()
            for t in (1,2):
                k,_=kernels(n-1,t)
                def jump(q,s):
                    u=U(s)
                    return sum(q[i,j]*Ds[i]@u@Ds[j] for i,j in zip(*np.nonzero(q)))
                R=sum(k[1:],np.zeros_like(k[0]))
                Rp,Rm=jump(R,t),jump(R,-t)
                Dp,Dm=jump(k[0],t),jump(k[0],-t)
                y=U(t)@x
                direct=(np.vdot(y,A@y)-np.vdot(x,A@x)).real/t
                adj=(np.vdot(y,Dp@x)-np.vdot(x,Dm@y)).real
                large=(np.vdot(y,Rp@x)-np.vdot(x,Rm@y)).real
                exact=abs(direct-adj-large)
                assert exact<2e-10
                assert norm((A@U(t)-U(t)@A)/t-Rp+dag(Rm)-Dp+dag(Dm))<1e-9
                # Use an artificial short grid. Widths include 1 and 2.
                full,short=np.zeros_like(A),np.zeros_like(A)
                for d in (1,2):
                    k0=d
                    C=(Id-Ps[0])@Ps[k0]
                    for N in (d+1,2*d+2,6*d+3):
                        z=sum((k0+N-j-1)**(-2.5)*ops[j][2] for j in range(k0))
                        z=np.diag(z).real*N**1.5
                        for nu in (.0,.95):
                            f=.5*(z[:,None]-z)+.5*np.tanh(beta*nu/4)*(z[:,None]+z)
                            F=U(.15*nu)@(f.ravel()[:,None]*(U(-.15*nu)@C))
                            G=dag(F)@F*(d*d/N**3)/2
                            full+=G
                            if N<=4*t: short+=G
                vals,vec=np.linalg.eigh(short)
                assert min(vals)>-1e-9
                tail=norm(full-short,2)
                # Compressed current in a common band and the central difference.
                center=float(E[np.argmin(abs(E-.46))])
                width=.48
                ids=np.where(abs(E-center)<=width)[0]
                assert len(ids)>1
                Basis=B[:,ids]
                C=.5*(np.exp(-1j*t*center)*Rp-np.exp(1j*t*center)*Rm)
                Cf=.5*(np.exp(-1j*t*center)*(Rp+Dp)-np.exp(1j*t*center)*(Rm+Dm))
                central=(U(-t)@A@U(t)-U(t)@A@U(-t))/(2*t)
                compress=lambda M:norm(dag(Basis)@M@Basis,2)
                bd=compress(central-J)
                phase=compress(central-Cf-dag(Cf))
                assert bd<=2*(n-1)*t*width**2+1e-9
                assert phase<=t*width*(norm(Rp+Dp,2)+norm(Rm+Dm,2))+1e-9
                for delta in [.01,.04,.11,.19,.31]:
                    v=vec[:,vals<delta**2]
                    L0=v@dag(v)
                    Ly,Lx=L0@y,L0@x
                    score=np.vdot(Ly,full@Ly).real
                    err=abs(large-(np.vdot(Ly,Rp@x)-np.vdot(Lx,Rm@y)).real)
                    bound=(np.sqrt(max(0,np.vdot(Rp@x,short@Rp@x).real))
                           +np.sqrt(max(0,np.vdot(Rm@y,short@Rm@y).real)))/delta
                    assert score<=(delta**2+tail)*norm(Ly)**2+1e-9
                    assert err<=bound+1e-9
                    assert compress(C+dag(C)-L0@C-dag(C)@L0)<=2*np.sqrt(
                        max(0,norm(dag(C@Basis)@short@(C@Basis),2)))/delta+1e-9
                    yield n,h,beta,t,delta,score,err,bound,exact,bd,phase

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    store("joint",joint(),p.parse_args().save)
