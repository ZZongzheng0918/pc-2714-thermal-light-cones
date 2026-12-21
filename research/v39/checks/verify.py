"""Check the signed current against independent source and transfer formulas."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from base import np, norm, dag, argparse, cases, store

def f(x):
    y=np.abs(x)
    a=np.maximum(2*y-1,0.)
    b=np.maximum(2-2*y,0.)
    g=np.exp(-1/np.maximum(a,1e-100))
    h=np.exp(-1/np.maximum(b,1e-100))
    return h/(g+h)

def scalar(u,v):
    return np.vdot(u,v)

def check(Q,lam,z,b,t,width,w,s):
    e=1./t
    d=lam-w
    F=f(d/width)
    U=np.exp(1j*s*lam)
    a=U*F*z
    c=U*F*b
    y=a/(e-1j*d)
    x=c/(e+1j*d)
    h=scalar(c,y)
    phase=np.exp(-1j*w*t)
    v=y+phase*x
    box=max(norm(v)**2+norm(x)**2+norm(y)**2,1.)
    err=np.zeros(7)
    low=1./(5*t)
    for q in Q:
        def J(u):
            return 1j*(q@(lam*u)-lam*(q@u))
        jy,jx,jv=J(y),J(x),J(v)
        qy,px=q@y,x-q@x
        xy=scalar(x,jy)
        trans=h-scalar(c,y-qy)-scalar(x,q@a)
        ly=2*e*norm(qy)**2-2*scalar(a,qy).real
        lx=2*e*norm(px)**2-2*scalar(c,px).real
        exact=scalar(v,jv).real
        diff=lam[None,:]-lam[:,None]
        mat=1j*diff*q*np.outer(v.conj(),v)
        high=np.sum(mat*(1-f(diff/low)))
        lo=np.sum(mat*f(diff/low))
        bound=2*(norm(q@a)+norm(c-q@c))*(norm(x)+norm(y))
        values=np.array([abs(trans-xy),abs(scalar(y,jy)-ly),abs(scalar(x,jx)-lx),
            abs(exact-ly-lx-2*(phase.conjugate()*xy).real),abs(exact-high-lo),
            abs(mat[diff==0]).max(),max(0,2*(phase.conjugate()*h).real-bound-exact)])
        err=np.maximum(err,values/box)
    assert err.max()<3e-10,err
    return (*err,abs(h),norm(y),norm(x))

fields="mixed forward backward combined split diagonal bound_error transfer y_norm w_norm".split()
def physical():
    yield "n model h beta t width omega s".split()+fields
    for key,H,th,cuts,Z in cases():
        eig,u=np.linalg.eigh(H)
        T=np.kron(u,u.conjugate())
        lam=(eig[:,None]-eig[None,:]).ravel()
        z=dag(T)@Z.ravel()
        Q=[np.eye(len(lam))-m@dag(m) for m in [dag(T)@c for c in cuts]]
        for t in (1.2,-2.1):
            b=Q[-1]@(np.exp(1j*lam*t)*z)
            b/=norm(b)
            for w,width,s in [(.24,1.8,0.),(-.41,3.,.35),(.63,5.2,-.1)]:
                yield (*key,t,width,w,s,*check(Q,np.sign(t)*lam,z,b,abs(t),width,w,s))

def general():
    yield "n type t width omega s".split()+fields
    rng=np.random.default_rng(271439)
    for n in (9,16,32,48):
        def c(k):
            a=rng.normal(size=k)+1j*rng.normal(size=k)
            return a/norm(a)
        for j in range(30):
            z,b=c(n),c(n)
            lam=np.sort(rng.uniform(-3,3,n))
            if j%3==0:
                lam[1::2]=lam[:2*(n//2):2]
            if j%3==1:
                lam[1::2]=lam[:2*(n//2):2]+1e-10
            Q=[]
            for k in [1,n//2,n-1]:
                M=np.linalg.qr(c((n,k)))[0]
                Q.append(M@dag(M))
            t,width,w,s=rng.uniform(.5,8),rng.uniform(.6,4),rng.normal(),rng.uniform(-1.,1.)
            yield (n,j%3,t,width,w,s,*check(Q,lam,z,b,t,width,w,s))

def paths():
    yield "n parity t omega cuts transfer mixed_error positive_floor floor_error".split()
    # All frequencies retained. The endpoint basis vectors have zero wrong-side leakage.
    for n in (5,8,11,18,28):
        i=np.arange(n-1)
        for parity in (-1,1):
            h=np.exp(1j*parity*(.17+.05*i))
            H=np.diag(h,1)+np.diag(h.conj(),-1)+np.diag(.21*np.sin(np.arange(n)))
            lam,u=np.linalg.eigh(H)
            for w in (-.83,-.45,.12,.28,.65,.9):
                t=n*.8
                a=np.eye(n)/t-1j*(H-np.eye(n)*w)
                y=np.linalg.solve(a,np.eye(n)[:,0])
                x=np.linalg.solve(dag(a),np.eye(n)[:,-1])
                h=y[-1]
                phase=h/abs(h)
                v=y+phase*x
                err=0.
                currents=[]
                for k in range(1,n):
                    q=np.diag((np.arange(n)>=k).astype(float))
                    J=1j*(q@H-H@q)
                    err=max(err,abs(scalar(x,J@y)-h))
                    currents.append(scalar(v,J@v).real)
                floor=min(currents)
                gap=max(0,2*abs(h)-floor)
                assert err<2e-11 and gap<2e-11 and floor>0
                yield n,parity,t,w,n-1,abs(h),err,floor/norm(v)**2,gap

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    a=p.parse_args()
    for name,source in (("physics",physical),("random",general),("paths",paths)):
        store(name,source(),a.save)
