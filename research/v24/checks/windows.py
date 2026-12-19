"""Independent dense checks of conditional components, signed overlaps and variance."""
import sys,csv
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import slices as S
import history as H
import numpy as np
from scipy.special import expit
from scipy.linalg import svd

class Frame:
    def __init__(self,X,ref):
        self.ref=ref
        self.X=X
        A=ref.row(X)
        U,s,V=svd(A,full_matrices=False,check_finite=False)
        keep=s>2.e-14
        self.W=ref.U.T@U[:,keep]*s[keep]
        self.V=V[keep]
        self.M=-ref.w[:,None]+2*np.log(s[keep])
        self.hat=np.floor(-ref.w[:,None]).astype(int)+np.floor(2*np.log(s[keep])).astype(int)
        self.p=np.abs(self.W)**2
        self.mean=(self.M*self.p).sum()
        assert abs(ref.entropy(ref.density(X))-self.mean)<3.e-8
        assert abs(self.p.sum()-1)<2.e-9
        assert (np.exp(-self.M)*self.p).sum()<=1+1.e-9

    def apply(self,mask):
        return self.ref.undo(self.ref.U@(self.W*mask)@self.V)

    def labels(self):
        r=np.unique(self.hat)
        Z=np.array([self.apply(self.hat==a).ravel() for a in r])
        assert H.hs(Z.sum(axis=0)-self.X.ravel())<1.e-8
        gram=Z@Z.conj().T
        assert H.hs(gram-np.diag(gram.diagonal()))<1.e-8
        return r,Z,gram.diagonal().real

def varcheck(A,L,R,U):
    out=[]
    for q in [1/32,1/128,1/512]:
        Fx,K,Z=L.thermal(L.density(A),q,True)
        Fy=R.thermal(R.density(U(A)),q)
        Y=L.undo(K@L.row(A))
        I=Frame(Y,L)
        O=Frame(U(Y),R)
        delta=O.mean-I.mean
        vec=O.apply(O.M)-U(I.apply(I.M))
        assert abs(np.vdot(O.X,vec)-delta)<2.e-8
        var=H.hs(vec-delta*O.X)**2
        err=Fy-Fx-delta
        out.extend((var,err,err-q*var))
    return out

def design(index):
    # Compact chains keep the full interference matrix available.
    h,b=H.GROUPS[index%20]
    n=6+(index//20)%3
    return n,h,b

def conditional(X,L,R,U):
    return R.entropy(R.density(U(X)))-L.entropy(L.density(X))

def transfer(X,L,R,U,width=4):
    A=Frame(X,L)
    B=Frame(U(X),R)
    r,Y,p=A.labels()
    s,Z,p1=B.labels()
    Yt=np.array([U(y.reshape(X.shape)).ravel() for y in Y])
    cross=(Z.conj()@Yt.T).real
    norm=max(max(abs(cross.sum(axis=0)-p)),max(abs(cross.sum(axis=1)-p1)))
    assert norm<1.e-8
    diff=s[:,None]-r[None,:]
    check=(cross*diff).sum()-(s@p1-r@p)
    assert abs(check)<1.e-7
    mid=.5*(A.mean+B.mean)
    slope=.12
    data=[]
    # Average over every offset of the finite bin partition.
    for u in range(width):
        a=(r-u)//width
        c=(s-u)//width
        hs=cost=total=den=0.
        for j in set(a)|set(c):
            i=a==j
            k=c==j
            m=p[i].sum()
            b2=H.hs(Z[k].sum(axis=0)-Yt[i].sum(axis=0))**2
            gap=cross[k][:,~i].sum()+cross[~k][:,i].sum()
            assert abs(b2-gap)<4.e-8
            cost+=b2
            hs+=(cross*diff)[k][:,i].sum()
            if m>1.e-12:
                G=Y[i].sum(axis=0).reshape(X.shape)/np.sqrt(m)
                F=expit(slope*(u+j*width-mid))
                weight=F*(1-F)*slope*m
                d=conditional(G,L,R,U)
                total+=weight*d
                den+=weight
        data.append([hs,cost,total,den])
    ha,ba,da,za=np.mean(data,axis=0)
    assert za>1.e-14
    shift=da/za
    left=expit(slope*(r-mid))
    right=expit(slope*(s-mid-shift))
    balance=right@p1-left@p-(cross*(right[:,None]-left[None,:])).sum()
    assert abs(balance)<1.e-8
    return [B.mean-A.mean,shift,ba,ha,(cross*diff).sum(),np.minimum(cross,0).sum(),norm,
            abs(balance),*varcheck(X,L,R,U)]

COLUMNS=("index n h beta input branch sign t mass gain shift mismatch same all neg marginals balance "
         "var32 raw32 residual32 var128 raw128 residual128 var512 raw512 residual512").split()
def run(i):
    n,h,b=design(i)
    st=H.Study(n,h,b)
    kind=H.KINDS[(i//20+i%5)%5]
    t=(.125,.25,.5,1.,1.75)[i%5]
    sign=(-1)**(i//5)
    L=S.Ref(n,4,h,b)
    R=S.Ref(n,5,h,b)
    X=st.initial(kind)
    if i%2:X=X.conj().T
    Y=st.rotate(X,t)
    Z=st.cuts[4].project(Y)
    P=st.prop(sign*t)
    def rot(A):
        return P@A@P.conj().T
    rng=np.random.default_rng(9700+i)
    z=rng.normal(size=len(X))+1j*rng.normal(size=len(X))
    z=z/H.hs(z)
    # An extra rank-one stress test is separate from the physical paths.
    pure=np.outer(z,z.conj())
    rows=[]
    for name,mat in [("free",Y),("keep",Z),("reject",Y-Z),("pure",pure)]:
        mass=H.hs(mat)**2
        line=[i,n,h,b,kind,name,sign,t,mass,*transfer(mat/np.sqrt(mass),L,R,rot)]
        assert len(line)==len(COLUMNS)
        rows.append(line)
    st.prop.cache_clear()
    H.chain.cache_clear()
    return rows

if __name__=="__main__":
    if len(sys.argv)==1:
        print("max marginal error",max(x[15] for x in run(34)))
    else:
        dest=Path(sys.argv[1])
        for i in range(int(sys.argv[2]),int(sys.argv[3])):
            data=run(i)
            with (dest/("overlap%03d.csv"%i)).open("x",encoding="utf8",newline="") as f:
                w=csv.writer(f,lineterminator="\n")
                w.writerow(COLUMNS)
                w.writerows(data)
            print(i,max(x[15] for x in data),flush=True)
