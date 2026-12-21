"""Numerical cross-checks of the two-tree displacement formulas."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from base import np, dag, norm, argparse, store, cases, unitary

def apply(u,x):
    return x @ u.T

def paired(B, X, V, h):
    if h>=len(B):
        return 0.
    return float((np.vdot(B[h:], apply(V,X[:-h])) - np.vdot(B[:-h], apply(V,X[h:]))).real)

def trees(P):
    # Both ordinary orderings and a balanced tree on n+1 cells.
    n,d,_=P.shape
    eye=np.eye(d)
    flags=np.concatenate((np.zeros((1,d,d)),P,eye[None,:,:]))
    splits=flags[1:]-flags[:-1]
    forward=flags[1:]@(eye-flags[:-1])
    reverse=dagbatch(forward)
    def rec(i,j,U):
        if j==i+1:
            return [U]
        k=(i+j)//2
        return rec(i,k,flags[k]@U)+rec(k,j,(eye-flags[k])@U)
    B=np.stack(rec(0,n+1,eye))
    F=dagbatch(B)@B
    assert norm(F.sum(axis=0)-eye)<1e-9
    return splits,forward,reverse,B,F

def dagbatch(B):
    return B.conj().transpose(0,2,1)

def trial(P,u,z):
    y=u@z
    D,A,C,B,F=trees(P)
    n=len(D)
    i=np.arange(n)
    x,w=D@z,D@y
    J0=np.sum(i*((w@y.conjugate())-(x@z.conjugate()))).real
    mat=(w.conjugate()@apply(u,x).T).real
    J1=np.sum((i[:,None]-i[None,:])*mat)
    K=dagbatch(B)
    V=np.block([[b@u@a for a in K] for b in B])
    b1,b2=(B@z).reshape(-1),(B@y).reshape(-1)
    group_err=max(norm(V@b1-b2),norm(dag(V)@b2-b1))
    g=paired(F@y,F@z,u,1)
    N=len(z)
    vout=np.zeros_like(b1)
    for a in range(n):
        for b in (a-1,a+1):
            if 0<=b<n:
                vout[b*N:(b+1)*N]+=(b-a)*V[b*N:(b+1)*N,a*N:(a+1)*N]@b1[a*N:(a+1)*N]
    match_err=abs(g-np.vdot(b2,vout).real)
    approx=paired(C@y,A@z,u,1)
    err=abs(J0-J1)
    assert max(err,group_err,match_err)<1e-9
    delta=B@z
    check=abs(norm(delta)**2-norm(z)**2)
    assert check<1e-9 and abs(g)<=2+1e-10
    return (J0,err,group_err,match_err,check,norm((D-F)@z),norm((D-A)@z),
            norm((D-C)@y),paired(w,x,u,1),g,approx)

def physics(data):
    yield ("n","mixed","h","beta","start","duration","position","identity","tree_return",
           "match","isometry","effect","sender","receiver","difference_flux","effect_flux","two_test_flux")
    for row,H,th,cuts,Z in data:
        P=np.stack([a@dag(a) for a in cuts])
        for t in (-1.2,.35,1.7):
            z=(unitary(H,t)@Z@unitary(H,-t)).ravel()
            for s in (-.8,.63):
                A=unitary(H,s)
                u=np.kron(A,A.conjugate())
                yield (*row,t,s,*trial(P,u,z))

def perturb(n,L,rng):
    # Perturb exactly nested coordinate projections by small, independent rotations.
    d=n+1
    eye=np.eye(d)
    out=[]
    for j in range(1,d):
        x=rng.normal(size=d)+1j*rng.normal(size=d)
        x/=norm(x)
        U=eye+np.expm1(1j/(L*n))*np.outer(x,x.conjugate())
        out.append(U[:,:j]@dag(U[:,:j]))
    return np.stack(out)

def residual():
    yield ("n","L","position","identity","tree_return","match","isometry","effect","sender",
           "receiver","difference_flux","effect_flux","two_test_flux","weighted_defect",
           "effect_scaled","sender_scaled","receiver_scaled")
    rng=np.random.default_rng(3801)
    for n in (3,5,8,11,15):
        for _ in range(4):
            d=n+1
            U=np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]
            z=U[:,0]
            for L in (1,4,16,64,256):
                P=perturb(n,L,rng)
                defect=max((j-i)*L*norm((np.eye(d)-P[j])@P[i],ord=2)
                           for i in range(n) for j in range(i+1,n))
                out=trial(P,U,z)
                ratios=np.array(out[5:8])*L/(1+np.log(n))
                assert defect<2+1e-9 and max(ratios)<5
                yield (n,L,*out,defect,*ratios)

def bandtests():
    yield ("size","k","moment","base","h2","h3","refine","shift_formula","terminal",
           "positive_gain","absolute_gain","cancellation")
    rng=np.random.default_rng(3802)
    for n in (4,7,16,31,65,96):
        for _ in range(5):
            d=9
            A=rng.normal(size=(d,n))+1j*rng.normal(size=(d,n))
            B=rng.normal(size=(d,n))+1j*rng.normal(size=(d,n))
            A/=norm(A)
            B/=norm(B)
            m=(dag(B)@A).real
            a=np.arange(n)
            r=a[:,None]-a[None,:]
            hat=lambda q:np.maximum(1-np.abs(q),0)
            def h(k,j):
                return ((hat(r/k-j)-hat(r/k+j))*m).sum()
            def grid(k,j):
                val=0.
                for shift in range(k):
                    labels=(a+shift)//k
                    X=np.zeros((d,labels.max()+1),complex)
                    Y=X.copy()
                    for i,p in enumerate(labels):
                        X[:,p]+=A[:,i]
                        Y[:,p]+=B[:,i]
                    val+=(np.vdot(Y[:,j:],X[:,:-j])-np.vdot(Y[:,:-j],X[:,j:])).real
                return val/k
            target=np.sum(r*m)
            k=1
            while k<n:
                y,b,c=[h(k,i) for i in (1,2,3)]
                g=max(abs(v-grid(k,i)) for i,v in enumerate((y,b,c),1))
                f=abs(2*k*h(2*k,1)-k*y-k*(2*b+c))
                t=abs(2*k*h(2*k,1)-target) if 2*k>=n else 0.
                term=(hat(r/k-1)-hat(r/k+1))*m
                cash=abs(term).sum()
                assert max(f,g,t)<1e-9
                yield (n,k,target,y,b,c,f,g,t,max(y,0),cash,cash-abs(y))
                k*=2

def relay():
    yield ("size","jump","K","drift","coarse_flux","formula_error","signed_zero","matched_amplitude")
    for n in (64,128,256):
        for k in (2,4,8,16):
            for jump in (1, k//2, k, 2*k-1, 2*k):
                pos=n//2-jump//2
                val=np.zeros(n)
                val[pos]=1.
                def value(dir):
                    return sum((int((pos+dir*jump+s)//k-(pos+s)//k==1)-
                                int((pos+dir*jump+s)//k-(pos+s)//k==-1)) for s in range(k))/k
                exact=min(jump,max(0,2*k-jump))
                err=abs(k*value(1)-exact)
                cancel=abs(value(1)+value(-1))
                assert err+cancel<1e-10
                yield (n,jump,k,jump,k*value(1),err,cancel,abs(value(1)))

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--save",action="store_true")
    args=parser.parse_args()
    for name,gen in [("physics",physics(list(cases()))),("flags",residual()),("bands",bandtests()),("relay",relay())]:
        store(name,gen,args.save)
