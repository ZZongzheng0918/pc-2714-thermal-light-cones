from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse,chain,unitary,gibbs,I,X,Y,Z,tensor

def signs():
    yield "beta frequency first second split error".split()
    rng=np.random.default_rng(4310)
    for beta in (.08,.7,2.,8.):
        for nu in (0.,.001,.1,.45,1.,3.):
            for _ in range(12):
                x,y=rng.normal(size=2)+1j*rng.normal(size=2)
                r=np.exp(-beta*nu/2)
                a=abs(x-r*y)**2/(1+r*r)
                b=abs(r*x-y)**2/(1+r*r)
                c=1/np.cosh(beta*nu/2)
                split=((1+c)*abs(x-y)**2+(1-c)*abs(x+y)**2)/4
                err=abs((a+b)/2-split)
                assert err<1e-11 and split>=abs(x-y)**2/4-1e-11
                yield beta,nu,a,b,split,err

def double():
    yield "seed time peak direct average jensen error".split()
    # Real trigonometric signals, integrated independently on the frequency axis.
    for seed in range(8):
        rng=np.random.default_rng(758+seed)
        E=rng.normal(size=3)
        F=np.r_[E,-E]
        u=rng.normal(size=3)+1j*rng.normal(size=3)
        a=np.r_[u,u.conj()]/(2*sum(abs(u)))
        for R in (.25,.82,2.,6.):
            r=R*np.sqrt(2/3)
            z=np.linspace(min(F)-9/R,max(F)+9/R,4097)
            spec=np.sqrt(2/np.pi)*R*abs(a@np.exp(-(R*(F[:,None]-z))**2))**2
            for nu in (0.,.25,1.,2.):
                direct=np.sum(spec*np.exp(-(R*(nu+z))**2))*(z[1]-z[0])
                v=a*np.exp(-.5*(r*(F+nu))**2)
                avg=np.vdot(v,np.exp(-.5*(r*(F[:,None]-F))**2)@v).real
                err=abs(direct*np.sqrt(1.5)-avg)
                jensen=abs(a@np.exp(-(r*(F+nu))**2))**2
                assert err<1e-10 and jensen<=avg+1e-10
                yield seed,R,nu,direct,avg,jensen,err

def posterior():
    yield "angle width commutator first second posterior variance dephasing_error".split()
    v=np.array([2.+1j,1.-.5j])/np.sqrt(6.25)
    for theta in (0.,.015,.08,.32,1.):
        A=Z
        B=np.cos(theta)*Z+np.sin(theta)*X
        for s in (.14,.22,.4,.65):
            x=np.linspace(-1-9*s,1+9*s,301)
            dx=x[1]-x[0]
            def kraus(M):
                e,U=np.linalg.eigh(M)
                f=np.exp(-((x[:,None]-e)/s)**2/4)*(2*np.pi*s*s)**(-.25)
                return np.sqrt(dx)*(U[None,:,:]*f[:,None,:])@dag(U)
            Ka,Kb=kraus(A),kraus(B)
            post=(Kb[:,None]@(Ka@v)[None,:,:,None]).reshape(-1,2)
            w=np.sum(abs(post)**2,axis=1)
            assert abs(sum(w)-1)<1e-10
            C=.5*(A+1j*B)
            def channel(M,D):
                e,U=np.linalg.eigh(M)
                return U@((dag(U)@D@U)*np.exp(-((e[:,None]-e)/s)**2/8))@dag(U)
            first=norm(C@v)**2
            second=norm(post@C.T)**2
            est=np.vdot(v,channel(A,channel(B,dag(C)@C))@v).real
            err=abs(second-est)
            vals=np.sum(post.conj()*(post@C.T),axis=1)
            obs=sum(abs(vals)**2/np.maximum(w,1e-300))
            eta=norm(A@B-B@A,2)
            assert err<1e-10 and obs<=second+1e-10 and abs(first-obs)<=s*s+8*eta/s+1e-9
            yield theta,s,eta,first,second,obs,second-obs,err

if __name__=="__main__":
    q=argparse.ArgumentParser()
    q.add_argument("--save",action="store_true")
    a=q.parse_args()
    store("signs",signs(),a.save)
    store("double",double(),a.save)
    store("posterior",posterior(),a.save)
