"""Motion errors, Gaussian contour and binary tree comparisons."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse,chain,unitary

def contour():
    yield "sites beta time frequency shifted_error identity_error relative_bound".split()
    rng=np.random.default_rng(4242)
    for n in (2,3,4):
        ops,pairs,fields=chain(n,2.5,.78)
        H=sum(fields)+sum(pairs.values())
        en,Q=np.linalg.eigh(H)
        omega=en[:,None]-en[None,:]
        S=dag(Q)@sum((n+1-i)**(-2.5)*a[2] for i,a in enumerate(ops))@Q
        v=rng.normal(size=S.shape)+1j*rng.normal(size=S.shape)
        v/=norm(v)
        for beta in (.11,.8,1.65):
            b=beta/2
            t=np.exp(-b*(en-en.min()))
            t/=norm(t)
            B=v/t
            for T in (1.,2.3,8.,24.):
                for nu in (-3.15,-.57,0.,1.7):
                    q=np.exp(-b*nu)
                    F=np.exp(-.5*T*T*(nu+omega)**2)*S
                    shifted=q*np.exp((b/T)**2/2-.5*T*T*(nu+omega-b/T**2)**2)*S
                    err=norm(F*t/t[:,None]-shifted)
                    signed=F@v-q*v@F
                    comm=(F@B-B@F)*t
                    identity=norm(signed-comm-v@(shifted-q*F))
                    # Explicit L1 estimate in Proposition 9.
                    cap=np.expm1(.5*(b/T)**2)+np.exp(.5*(b/T)**2)*b*np.sqrt(2/np.pi)/T
                    ratio=norm(signed-comm)/(q*norm(S,2)*cap)
                    assert max(err,identity)<2e-10 and ratio<1+1e-9
                    yield n,beta,T,nu,err,identity,ratio

def motion():
    yield "dimension sign duration window drift_error boundary_ratio correction_ratio".split()
    rng=np.random.default_rng(4231)
    for n in (3,6,8,11):
        B=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
        A=B+dag(B)
        A/=norm(A,2)
        en=rng.normal(size=n)
        d=en[None,:]-en[:,None]
        x,y=rng.normal(size=(2,n))+1j*rng.normal(size=(2,n))
        x,y=x/norm(x),y/norm(y)
        for sign in (-1,1):
            for t in (1.,4.,13.,40.):
                for T in (.7,2.7,9.):
                    def avg(l):
                        return np.exp(1j*sign*l*d/2)*np.sinc(l*d/(2*np.pi))
                    def delta(l):
                        return np.expm1(1j*sign*l*d)
                    # Time-integrated unit step minus a single step at duration t.
                    correction=A*delta(1.)*np.sinc(T*d/np.pi)
                    drift=A*(delta(1.)*avg(t)*t-delta(t))
                    exact=A*delta(t)*(avg(1.)-1)
                    error=norm(drift-exact)
                    ratio=norm(correction,2)*T
                    boundary=norm(A*avg(t)*(np.sinc(T*d/np.pi)-1),2)*t/T
                    assert max(ratio,boundary)<=1+1e-9 and error<1e-11
                    yield n,sign,t,T,error,boundary,ratio

def branches():
    yield "dimension depth mass_error signed_energy change bound relative_change".split()
    rng=np.random.default_rng(4120)
    for n in (4,7,10,13):
        for depth in (2,3,4,5):
            for _ in range(6):
                def random(shape):
                    return rng.normal(size=shape)+1j*rng.normal(size=shape)
                R=random((n,n))
                R/=norm(R,2)
                x=random(n)
                x/=norm(x)
                tree=[x]
                cost=0.
                for j in range(depth):
                    new=[]
                    for v in tree:
                        V=np.linalg.qr(random((n,rng.integers(1,n))))[0]
                        P=V@dag(V)
                        cost+=2*norm(R,2)*norm(R@P-P@R,2)*norm(v)**2
                        new.extend([P@v,v-P@v])
                    tree=new
                total=sum(norm(R@v)**2 for v in tree)
                err=abs(1-sum(norm(v)**2 for v in tree))
                change=abs(total-norm(R@x)**2)
                assert err<1e-12 and change<=cost+1e-12
                yield n,depth,err,total,change,cost,change/cost

if __name__=="__main__":
    q=argparse.ArgumentParser()
    q.add_argument("--save",action="store_true")
    a=q.parse_args()
    store("contour",contour(),a.save)
    store("motion",motion(),a.save)
    store("branches",branches(),a.save)
