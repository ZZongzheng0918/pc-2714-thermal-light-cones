"""Real-pair / early-source checks on saturated open Ising chains."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, norm, dag, projection, chain, gibbs, store, argparse

def run():
    yield "case n h beta step scaled_gap pair source wedge_max wedge identity derivative relative_initial fixed_count small_power pos neg".split()
    for k in range(100):
        n=3+k%2
        h=.15+.017*k
        beta=.1+.013*((37*k)%100)
        ops,J,fields=chain(n,2.5,h)
        H=sum(J.values())+sum(fields)
        src=1j*ops[0][1]@gibbs(H,beta)
        E,U=np.linalg.eigh(H)
        rot=np.kron(U,U.conj())
        vec=(dag(U)@src@U).real.ravel()
        W=(E[:,None]-E).ravel()
        S=.75+.21*(k%20)
        P1=projection(n,J,fields,[0],beta,steps=32)[0]
        P2=projection(n,J,fields,[0,1],beta,steps=32)[0]
        # P2-P1 is a contrast, not an orthogonal projection.
        D=P2@dag(P2)-P1@dag(P1)
        B=J[0,n-1]
        C=np.kron(B,np.eye(len(B)))-np.kron(np.eye(len(B)),B.T)
        D=D.real
        DC=(D@C).real
        rot=rot.real
        L=(D@rot).real
        M=(D@C@rot).real
        # Direct exact trigonometric data at fixed times for the source integral.
        zeta=np.arange(1,17)/64.
        for step in range(1,101):
            nu=S*W[np.argmax(abs(vec))]+(step-50.5)*.12
            A=S*W-nu
            X=vec/(1+A*A)
            Y=A*X
            Z=vec/(1-1j*A)
            LX,LY,MX,MY=L@X,L@Y,M@X,M@Y
            g=LY@MX-LX@MY
            j=lambda v:np.vdot(L@v,1j*(M@v)).real
            comm=X@(A*(L.T@MX)-L.T@MY)
            # Linear term at zero in the signed response.
            dt=1.e-5/(1+abs(A).max())
            derivative=(j(X*np.exp(1j*dt*A))-j(X*np.exp(-1j*dt*A)))/(2*dt)
            err0=norm(X+1j*Y-Z)
            err1=norm(X+A*Y-vec)
            err2=max(abs(g-j(Z)),abs(comm-g))
            err3=abs(g-derivative)
            t=zeta[:,None]
            # Compare analytic spectral integrals and the physical unitary.
            translated=(np.exp(1j*t*S*W)*Z)@rot.T
            removed=(-np.expm1((-1+1j*A)*t)/(1-1j*A)*vec)@rot.T
            err4=norm(translated*np.exp(-(1+1j*nu)*t)+removed-(rot@Z)[None,:])
            # Sign stability where the input and receiver stay close.
            both=(translated*np.exp(-(1+1j*nu)*t))
            u0=L@Z
            v0=M@Z
            u=both@D.T
            v=both@DC.T
            a=np.abs(u-u0).max(axis=0)
            b=np.abs(v-v0).max(axis=0)
            pro=np.real(np.conj(u0)*1j*v0)
            mask=(a<.1*abs(u0))&(b<.1*abs(v0))&(abs(pro)>.25*abs(u0*v0))
            assert np.all((np.conj(u[:,mask])*1j*v[:,mask]).real*pro[mask]>0)
            assert max(err0,err1,err2,err3,err4)<1.e-9
            yield (k,n,h,beta,step,nu,err0,err1,err2,g,err4,err3,
                   norm(removed@D.T)/max(1.e-20,norm(u0)),mask.sum(),
                   norm(u0)**2,np.maximum(pro,0).sum(),np.maximum(-pro,0).sum())

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--record",action="store_true")
    store("damped",run(),ap.parse_args().record)
