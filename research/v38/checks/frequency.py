"""Independent checks of the odd step filter and the common frequency restriction."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from base import np, norm, dag, argparse, store, cases, unitary

def chi(x):
    u=np.clip(np.abs(x)-1,0.,1.)
    a=np.exp(-1./np.maximum(1-u,1.e-100))
    b=np.exp(-1./np.maximum(u,1.e-100))
    return a/(a+b)

def quad():
    # Positive quadrature of a smooth step density.
    y,w=np.polynomial.legendre.leggauss(64)
    v=.75+.25*y
    w=w*np.exp(-1./(1-y*y))
    return v,w/w.sum()

def rhohat(x):
    # Autocorrelation of a bump supported in (-1/2,1/2).
    grid,w=np.polynomial.legendre.leggauss(80)
    def bump(q):
        return np.exp(-1./np.maximum(1-q*q,1e-100))
    def overlap(dx):
        dx=abs(dx)
        if dx>=1:
            return 0.
        return (1-dx)*np.dot(w,bump((1-dx)*grid+dx)*bump((1-dx)*grid-dx))
    return np.vectorize(overlap)(x)/overlap(0.)

def numbers(C,A,z,lam,L,k):
    v,w=quad()
    jump=L*(lam[None,:]-lam[:,None])
    f=2j*sum(a*np.sin(b*jump) for a,b in zip(w,v))
    g=f*(chi(jump/k)-chi(jump*k*k))
    b=chi(jump/(4*k))-chi(jump*4*k*k)
    # Compare direct two-sided time conjugation and spectral evaluation.
    def step(t):
        u=np.exp(1j*t*lam)
        return np.vdot(u.conj()*(C@(u*z)),A@z)
    direct=sum(a*(step(L*t)-step(-L*t)) for a,t in zip(w,v))
    exact=np.vdot((C*f)@z,A@z)
    defect=abs(direct-exact)
    x=jump*k**4
    kernel=rhohat(x)
    gram=z.conjugate()[:,None]*z[None,:]
    # Common output index contracted first or last.
    test=gram*kernel
    single=(test*(dag(C*g)@A)).sum()
    double=(test*(dag(C*g)@(A*b))).sum()
    alt=np.einsum("ij,ai,aj->",test,(C*g).conjugate(),A*b)
    filtered=abs(single-double)
    reorder=abs(double-alt)
    outside=0.
    nmatch=0
    for idx in range(len(lam)):
        w1=jump[idx,:,None]
        w2=jump[idx,None,:]
        mask=(np.abs(w2-w1)>1.000001/k**4)|(w1*w2<=0)
        values=np.abs(g[idx,:,None]*kernel*b[idx,None,:])
        outside=max(outside,np.max(values[mask],initial=0.))
        nmatch+=np.count_nonzero((values>1.e-10)&(np.abs(x)>1.e-9))
    assert max(defect,filtered,reorder,outside)<1.e-9
    # Set t=5 L k^4. On the retained support the scaled input mismatch has size at most 5.
    y=5*x
    tphase=np.where(kernel!=0,y,0)
    p,q=np.polynomial.legendre.leggauss(32)
    fwd=sum(qj*.5*np.exp(1j*(pj+1)*.5*tphase) for pj,qj in zip(p,q))
    signed=fwd-fwd.conjugate()
    exact_odd=1j*y*np.sinc(y/(2*np.pi))**2
    weight=test*(dag(C*g)@(A*b))
    sign_error=abs((weight*(signed-exact_odd)).sum())
    exact_zero=abs((weight*signed*(y==0)).sum())
    dk=exact_odd*(chi(y/k**2)-chi(y*k**2))
    charge=(weight*dk).sum()
    near=abs((weight*dk*((abs(y)<1/k**2)|(abs(y)>2*k**2))).sum())
    direct_pair=np.einsum("ij,ri,rj->",test*dk,(C*g).conjugate(),A*b)
    err=abs(charge-direct_pair)
    assert max(sign_error,exact_zero,near,err)<1.e-9
    return (defect,filtered,reorder,outside,nmatch,abs(double),abs(exact),
            abs(exact-np.vdot((C*g)@z,A@z)),sign_error,exact_zero,near,err,charge.real)

def run():
    yield ("type","dimension","L","k","odd_filter","restriction","reordering","outside",
           "offdiagonal","absolute_filtered","absolute_unfiltered","band_loss",
           "sign_error","zero_mismatch","outside_joint","joint_error","joint_real")
    rng=np.random.default_rng(3810)
    for k in (2,4,8,16):
        for L in (.5,4.,24.):
            for d in (7,13,21):
                for tag in range(3):
                    a=rng.normal(size=d)
                    if tag==0:
                        a[1::2]=a[:-1:2]
                    elif tag==1:
                        a[1::2]=a[:-1:2]+.21/(L*k**4)
                    u=np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]
                    v=np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]
                    C=v[:,:d//2]@dag(v[:,:d//2])
                    A=u[:,1:4]@dag(u[:,1:4])
                    z=rng.normal(size=d)+1j*rng.normal(size=d)
                    yield (tag,d,L,k,*numbers(C,A,z/norm(z),a,L,k))
    for row,H,th,cuts,Z in cases():
        if row[0]!=3:
            continue
        lam,u=np.linalg.eigh(H)
        basis=np.kron(u,u.conjugate())
        ham=(lam[:,None]-lam[None,:]).ravel()
        left,right=[c@dag(c) for c in cuts]
        A=dag(basis)@(right@(np.eye(len(ham))-left))@basis
        C=dag(basis)@(np.eye(len(ham))-right)@basis
        z=dag(basis)@(unitary(H,.6)@Z@unitary(H,-.6)).ravel()
        for k in (2,4,8):
            yield (3,len(ham),1.,k,*numbers(C,A,z,ham,1.,k))

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    store("frequency",run(),p.parse_args().save)
