"""Joint tests on actual thermal orbits and on finite complex data."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from window import np,norm,dag,store,argparse,tents
from gibbs import setup

def opsum(P,coef):
    return sum(v*a for v,a in zip(coef,P))

def real_case(n,h,beta):
    initial,w,tau,P,frame,ops=setup(n,h,beta)
    H=h*sum(z[0] for z in ops)+sum(ops[i][2]@ops[j][2]/(j-i)**2.5
        for i in range(n) for j in range(i+1,n))
    energies,Q=np.linalg.eigh(H)
    E=(energies[:,None]-energies[None,:]).ravel()
    B=np.kron(Q,Q.conj())
    def U(t): return (B*np.exp(1j*t*E))@dag(B)
    I=np.eye(4**n)
    Ps=[I*0]+[frame(k)@dag(frame(k)) for k in range(1,n)]+[I]
    D=[b-a for a,b in zip(Ps,Ps[1:])]
    A=sum(I-p for p in Ps[1:-1])
    assert norm(A-opsum(D,np.arange(n)))<1e-10
    X=tau(.43,initial).ravel()
    sets=[]
    for nu in [0.,.83,-1.1]:
        rows=[]
        for j in range(1,n):
            z=np.diag(ops[j-1][2]).real
            f=.5*(z[:,None]-z)+.5*np.tanh(beta*nu/4)*(z[:,None]+z)
            f=(f*(abs(f)>.11)).ravel()
            R=U(.24*nu)
            Fi=(f[:,None]*(dag(R)@((I-Ps[j-1])@Ps[j])))
            # Store the effect. The outer unitary cancels.
            rows.append(dag(Fi)@Fi)
        sets.append(sum(rows))
    return U,X,D,A,sets

def taper(U,D,G):
    n=len(D)-1
    m,h,k,c=tents(n,G)
    K=np.zeros_like(U)
    for hl,kl in zip(h,k):
        H=opsum(D,hl)
        B=opsum(D,kl)
        K+=G*(B@U@H-H@U@B)/c
    a=np.arange(n+1)
    w=(a[:,None]-a[None,:])*(h.T@h)/c
    lookup=sum(w[i,j]*(D[i]@U@D[j]) for i,j in zip(*np.nonzero(w)))
    err=norm(lookup-K)
    assert err<1e-9
    return K,err

def physical():
    yield "sites field beta step G epsilon edges removed taper_error raw velocity projected mixed both_error dual_error dual_value joint_limit retained_norm".split()
    for n in (3,4):
        for h,beta in [(.38,.61),(1.07,1.2)]:
            U,x,D,A,sets=real_case(n,h,beta)
            I=np.eye(len(x))
            for step in (-1,1):
                u=U(step)
                us=[U(step*j) for j in range(6)]
                for G in (2,6,17):
                    K,err=taper(u,D,G)
                    K2,e2=taper(dag(u),D,G)
                    assert norm(K+dag(K2))<1e-9
                    eps=1/G
                    H=[z+eps**2*I for z in sets]
                    inv=[np.linalg.inv(z) for z in H]
                    for count in (1,2,5):
                        W=sum(dag(us[j+1])@K@us[j] for j in range(count))/count
                        ends=[i for j in range(count) for i in (j,j+1)]
                        B=sum(dag(us[j])@inv[j%3]@us[j] for j in ends)/count
                        raw=(np.vdot(us[count]@x,A@us[count]@x)-np.vdot(x,A@x)).real/count
                        check=sum(np.vdot(us[j+1]@x,(A@u-u@A)@(us[j]@x)).real
                                  for j in range(count))/count
                        assert abs(raw-check)<1.e-9
                        e,V=np.linalg.eigh(B)
                        assert min(e)>0
                        for frac in (.15,.55,.85):
                            # Choose a spectral gap to avoid splitting a numerical multiplicity.
                            target=int(frac*(len(e)-1))
                            cuts=np.where(np.diff(e)>1.e-7)[0]
                            cut=cuts[np.argmin(abs(cuts-target))]
                            val=(e[cut]+e[cut+1])/2
                            P=V[:,:cut+1]@dag(V[:,:cut+1])
                            L=I-P
                            z=L@x
                            direct=np.vdot(x,W@x).real
                            kept=np.vdot(z,W@z).real
                            mix=(np.vdot(x,W@(P@x))+np.vdot(P@x,W@z)).real
                            projerr=abs(direct-kept-mix)
                            Y=V@((dag(V)@z)/e)
                            parts=[inv[j%3]@(us[j]@Y) for j in ends]
                            recon=sum(dag(us[j])@a for j,a in zip(ends,parts))/count
                            score=sum(np.vdot(a,H[j%3]@a).real for j,a in zip(ends,parts))/count
                            dual=max(norm(recon-z),abs(score-np.vdot(z,Y).real))
                            limit=norm(z)**2/val
                            assert dual<1.e-8 and score<=limit+1.e-9 and projerr<1.e-10
                            yield n,h,beta,step,G,eps,count,cut+1,max(err,e2),raw,direct,kept,mix,projerr,dual,score,limit,norm(z)

def gram():
    yield "dimension G offset choice defect left quadratic correction error omitted_cancel".split()
    rng=np.random.default_rng(46002)
    for n in [4,7,11,16,27]:
        def gauss(a,b): return (rng.normal(size=(a,b))+1j*rng.normal(size=(a,b)))/np.sqrt(2*n)
        u=np.linalg.qr(gauss(n,n))[0]
        r=2*n
        F,H=gauss(r,n),gauss(r,n)
        L=np.hstack([u@dag(F),-dag(H)])
        N=dag(L)@L
        a=gauss(r,1).ravel()
        b=np.linalg.lstsq(dag(H),u@dag(F)@a,rcond=None)[0]
        pos=rng.integers(0,4*n,size=2*r)
        for G in (2,5,9,19,32):
            m,h,k,c=tents(4*n,G)
            for offset in [0.,.0001,.1,1.]:
                z=np.r_[a,b+offset*gauss(r,1).ravel()]
                for j,f in enumerate([h,k]):
                    g=f[:,pos]
                    d=g.T@g/c
                    cf=d[0,0]
                    dist=2*(cf-d)
                    left=norm(L@(g*z).T)**2/c
                    correction=np.vdot(z,(dist*N)@z).real/2
                    defect=norm(L@z)
                    right=cf*defect**2-correction
                    naive=cf*(norm(L[:,:r]@z[:r])**2+norm(L[:,r:]@z[r:])**2)
                    err=abs(left-right)
                    assert err<1.e-10
                    yield n,G,offset,j,defect,left,right,correction,err,naive-cf*defect**2

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    a=p.parse_args()
    for f in [physical,gram]:
        store(f.__name__,f(),a.save)
