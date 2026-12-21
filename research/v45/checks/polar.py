"""Check the simultaneous projection inequality and phase alignment.

The active measurement is fixed first. The radius is obtained by solving
a quadratic penalty problem. Secondary constraints, rescaled to be slack,
give a finite max norm with that same exact nearest point.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from current import np,norm,dag,store,argparse,setup,groups

def jumps(X,Ps,U):
    out=[]
    g=1
    n=len(Ps)-2
    while g<n:
        for q in range(g):
            D=[Ps[b]-Ps[a] for a,b in groups(n,g,q)]
            for m in (2,3):
                for a,b in zip(D,D[m:]):
                    # T=1. The spacing weight cancels the translation average.
                    out.append(b@(U@(a@X)))
        g*=2
    return np.column_stack(out)

def check(Y,F,G,J,shifts=()):
    assert abs(norm(Y)-1)<1e-9
    H=dag(F)@F
    for lam in [.4,3.,19.,140.]:
        C=np.linalg.solve(np.eye(len(Y))+lam*H,Y)
        rho=norm(F@C)
        assert rho>1.e-8
        maps=[F]+[A*min(1,.9*rho/(norm(A@C)+1e-15)) for A in G]
        p=lambda z:max(norm(A@z) for A in maps)
        E=Y-C
        residual=norm(E-lam*H@C)
        assert residual<1e-9 and abs(p(C)-rho)<1.e-10 and norm(C)<=1+1.e-10
        # The active normal shows that C is the metric projection of Y.
        inner=np.vdot(E,C).real
        assert abs(inner-lam*rho**2)<1e-9
        assert abs(inner+norm(C-.5*Y)**2-.25)<1e-9
        terms=E.conj()@J
        total=sum(abs(terms))
        Z=J@np.exp(-1j*np.angle(terms))
        err=abs(np.vdot(E,Z)-total)
        assert err<1.e-9 and total*rho<=inner*p(Z)+1.e-9
        assert 4*total*rho<=p(Z)+1.e-9
        pulled=0.
        for W,Jloc in shifts:
            direct=(W@E).conj()@Jloc
            J0=dag(W)@Jloc
            pulled=max(pulled,norm(direct-E.conj()@J0))
            aligned=J0@np.exp(-1j*np.angle(direct))
            assert 4*sum(abs(direct))*rho<=p(aligned)+1e-9
        assert pulled<1e-10
        yield lam,J.shape[1],rho,norm(E),total,abs(sum(terms)),p(Z),err,residual,len(shifts),pulled

def polar():
    yield "physical index sign penalty terms radius distance absolute signed_modulus gauge alignment_error normal_error shifts pullback_error".split()
    n=4
    for i,(h,beta) in enumerate([(.38,.7),(1.07,1.2)]):
        V,w,tau,P,frame,ops=setup(n,h,beta)
        H=h*sum(z[0] for z in ops)+sum(
            ops[j][2]@ops[k][2]/(k-j)**2.5 for j in range(n) for k in range(j+1,n))
        energies,Q=np.linalg.eigh(H)
        E=(energies[:,None]-energies[None,:]).ravel()
        B=np.kron(Q,Q.conj())
        def U(t): return (B*np.exp(1j*t*E))@dag(B)
        I=np.eye(4**n)
        Ps=[0*I]+[frame(k)@dag(frame(k)) for k in range(1,n)]+[I]
        X=tau(.73,V).ravel()
        maps=[]
        for nu in (0.,.85,-1.13):
            rows=[]
            for a in (1,2,3):
                z=sum((a+1-j)**(-2.5)*ops[j][2] for j in range(a))
                z=np.diag(z).real*2**1.5
                f=.5*(z[:,None]-z)+.5*np.tanh(beta*nu/4)*(z[:,None]+z)
                # The output unitary does not affect the norm.
                rows.append(f.ravel()[:,None]*(U(-.4*nu)@((I-Ps[a-1])@Ps[a]))/3)
            maps.append(np.vstack(rows))
        for s in (-1,1):
            Y=U(s)@X
            J=jumps(X,Ps,U(s))
            shifts=[(U(u),jumps(U(u)@X,Ps,U(s))) for u in (-.26,.19)]
            family=maps+[A@W for W,_ in shifts for A in maps]
            for j,F in enumerate(maps):
                for row in check(Y,F,family[:j]+family[j+1:],J,shifts):
                    yield (1,3*i+j,s)+row
    rng=np.random.default_rng(951045)
    size=32
    def gauss(k): return (rng.normal(size=(k,size))+1j*rng.normal(size=(k,size)))/8
    for i in range(10):
        V=np.linalg.qr(gauss(size))[0]
        Ps=[V[:,:a]@dag(V[:,:a]) for a in range(size+1)]
        X=gauss(1).ravel()
        X/=norm(X)
        F=gauss(16)
        G=[gauss(7),gauss(11)]
        W=np.linalg.qr(gauss(size))[0]
        for s,U in [(1,W),(-1,dag(W))]:
            for row in check(U@X,F,G,jumps(X,Ps,U)):
                yield (0,i,s)+row

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    store("polar",polar(),p.parse_args().save)
