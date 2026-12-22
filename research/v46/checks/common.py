"""Finite active-set checks of the common trajectory and its two-sided bound."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from trajectory import np,norm,dag,store,argparse,taper,real_case
from scipy.optimize import minimize

def score(X,R):
    return np.vdot(X,R@X).real

def project(x,Rs,rho):
    I=np.eye(len(x))
    def solve(lam):
        return np.linalg.solve(I+sum(l*r for l,r in zip(lam,Rs)),x)
    def dual(lam):
        z=solve(lam)
        return np.vdot(x,z).real+rho*rho*sum(lam),rho*rho-np.array([score(z,r) for r in Rs])
    opt=minimize(dual,np.zeros(len(Rs)),jac=True,bounds=[(0,None)]*len(Rs),
                 method="L-BFGS-B",options={"ftol":2.e-15,"gtol":1.e-12,"maxiter":700})
    lam=opt.x
    z=solve(lam)
    grad=dual(lam)[1]
    active=lam>1.e-6
    err=max(np.max(abs(lam*grad)),np.max(np.maximum(0,-grad)),
            norm(x-z-sum(l*(r@z) for l,r in zip(lam,Rs))))
    assert err<1.e-6 and norm(z)<=norm(x)+1e-9, (opt.message,err)
    return z,err,int(sum(active))

def common():
    yield "synthetic sample sign edges threshold active kkt rms_vector polar_bound scalar_rms retained_score original_mean retained_mean".split()
    rng=np.random.default_rng(1234601)
    for case in range(12):
        if case<4:
            U,x,D,A,sets=real_case(3,(.39,.72,1.07,1.42)[case],.92)
        else:
            n=9
            def gauss():return (rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))/np.sqrt(2*n)
            Q=np.linalg.qr(gauss())[0]
            J=gauss()
            E=np.linalg.eigvalsh((J+dag(J))*.5)
            def U(t):return (Q*np.exp(1j*t*E))@dag(Q)
            x=gauss()[0]
            x/=norm(x)
            D=[np.diag(a) for a in np.eye(n)]
            sets=[]
            for j in range(3):
                a=gauss()[:5,:]
                sets.append(dag(a)@a)
        for step in [-1,1]:
            u=U(step)
            K,_=taper(u,D,6)
            for m in [2,5]:
                Us=[U(step*j) for j in range(m+1)]
                W=[dag(Us[j+1])@K@Us[j] for j in range(m)]
                I=np.eye(len(x))
                # Three observation schedules, including one using time offsets.
                Rs=[]
                for k in range(3):
                    def H(j):
                        a=sets[(j+k)%3]
                        if k==2:
                            V=U(.21)
                            a=.6*a+.4*dag(V)@a@V
                        return a+I/36
                    b=sum(dag(Us[t])@np.linalg.solve(H(t),Us[t])
                          for j in range(m) for t in [j,j+1])/m
                    r=np.linalg.inv(b)
                    Rs.append((r+dag(r))*.5)
                S2=sum(dag(w)@w+w@dag(w) for w in W)/m
                def bound(r):
                    d,V=np.linalg.eigh(r)
                    root=(V*np.sqrt(d))@dag(V)
                    return np.sqrt(np.linalg.eigvalsh(root@S2@root)[-1])
                op=max(bound(r) for r in Rs)
                for ratio in [.24,.48,.75,.92]:
                    rho=ratio*np.sqrt(max(score(x,r) for r in Rs))
                    z,kkt,active=project(x,Rs,rho)
                    e=x-z
                    rms=np.sqrt(sum(norm(w@e)**2+norm(dag(w)@e)**2 for w in W)/m)
                    scores=max(score(z,r) for r in Rs)
                    vx=np.array([score(x,w) for w in W])
                    vz=np.array([score(z,w) for w in W])
                    scalar=norm(vx-vz)/np.sqrt(m)
                    assert abs(rms**2-score(e,S2))<1e-10
                    assert scores<=rho**2+1e-6
                    assert rms<=op/(4*rho)+1e-6 and scalar<=np.sqrt(2)*rms+1e-9
                    yield int(case>=4),case,step,m,rho,active,kkt,rms,op/(4*rho),scalar,scores,vx.mean(),vz.mean()

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    store("common",common(),p.parse_args().save)
