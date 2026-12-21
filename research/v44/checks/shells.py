from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse,chain,unitary,gibbs,I,X,Y,Z,tensor

"""Array, time and spectral comparisons on finite test problems."""
def shells():
    yield "sites offset shell norm row column cauchy nested".split()
    # Test the shell sum without assuming orthogonality of the cut ranges.
    rng=np.random.default_rng(440)
    for n in (20,36,64):
        H=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
        H=(H+dag(H))/(1+abs(np.arange(n)[:,None]-np.arange(n)))**2.5
        P=[np.zeros((n,n),complex)]
        for j in range(1,n+1):
            U=unitary(H,.02*np.sin(j))
            P.append(U[:,:j]@dag(U[:,:j]))
        for offset in (1,2,3,4):
            A=[(np.eye(n)-P[i-offset])@P[i] for i in range(offset,n+1,offset)]
            rows=[]
            for i,Ai in enumerate(A):
                row=np.zeros((1,n),complex)
                row[0,(i+1)*offset-1]=1
                rows.append(row@Ai)
            F=np.vstack(rows)
            B=unitary(H,.41)
            K=F@B@dag(F)
            j=np.arange(len(A))
            for g in (2,3,4):
                mask=(j[:,None]-j>=g)&(j[:,None]-j<2*g)
                KK=K*mask
                actual=norm(KK,2)
                row=max(norm(KK,axis=1))
                col=max(mask.sum(axis=0))
                local=0.
                for i in range(len(A)):
                    slots=j[mask[i]]
                    if not len(slots): continue
                    b=(i+1)*offset-(g*offset)//2
                    piece=F[slots,:]
                    op=F[i]@B
                    small=norm(op@P[b])*norm(piece,2)
                    small+=norm(op)*norm((np.eye(n)-P[b])@dag(piece),'fro')
                    local=max(local,small)
                assert actual<=row*np.sqrt(col)+1e-9
                assert row<=local+1e-9
                yield n,offset,g,actual,row,col,row*np.sqrt(col),local

def masks():
    yield "times sites velocity lag raw step_error time_strip spatial_sum bound".split()
    rng=np.random.default_rng(1893)
    for n in (8,12,16):
        for sites in (4,6):
            F=rng.normal(size=(sites,sites))+1j*rng.normal(size=(sites,sites))
            F=F/norm(F,2)
            H=rng.normal(size=(sites,sites))
            H=(H+H.T)/2
            H*=abs(np.arange(sites)[:,None]-np.arange(sites))==1
            grid=np.arange(n)
            pos=np.arange(sites)
            rows=np.vstack([F@unitary(H,i*.25) for i in grid])
            take=rng.random(n*sites)>.16
            rows=rows*take[:,None]
            G=rows@dag(rows)/n
            dt=np.repeat(grid,sites)
            dt=dt[:,None]-dt
            dx=np.tile(pos,n)
            dx=abs(dx[:,None]-dx)
            V=G*(dt>0)
            for vel in (.5,1.,1.5):
                for lag in (1,2,3):
                    W=G*((dt>=lag)&(dx<=vel*dt))
                    time=G*((dt>0)&(dt<lag))
                    space=V-W-time
                    blocks=np.array([[norm(space[i:i+sites,j:j+sites],2)
                                      for j in range(0,n*sites,sites)]
                                      for i in range(0,n*sites,sites)])
                    cutoff=np.sqrt(blocks.sum(0).max()*blocks.sum(1).max())
                    bound=(lag-1)/n+cutoff
                    assert norm(time,2)<=(lag-1)/n+1e-9
                    assert norm(V-W,2)<=bound+1e-9
                    yield n,sites,vel,lag,norm(V,2),norm(V-W,2),norm(time,2),cutoff,bound

def restricted():
    yield "seed width threshold retained direct averaged small large".split()
    for seed in range(10):
        rng=np.random.default_rng(996+seed)
        e=rng.normal(size=4)
        e=np.r_[e,-e]
        a=rng.normal(size=4)+1j*rng.normal(size=4)
        a=np.r_[a,a.conj()]/(2*sum(abs(a)))
        freq=rng.normal(size=30)
        wt=rng.random(size=30)
        wt/=wt.sum()
        for R in (.35,1.,3.,6.):
            r=R*np.sqrt(2/3)
            z=np.linspace(min(e)-10/R,max(e)+10/R,4097)
            spec=np.sqrt(2/np.pi)*R*abs(a@np.exp(-(R*(e[:,None]-z))**2))**2
            for cut in (.0,.2,.8):
                w=wt*(abs(freq)<cut+1.2)*(freq>cut-.65)
                direct=np.einsum('i,ij,j->',w,np.exp(-(R*(freq[:,None]+z))**2),spec)
                direct*=(z[1]-z[0])*np.sqrt(1.5)
                C=np.exp(-.5*(r*(e[:,None]-e))**2)
                v=a[None,:]*np.exp(-.5*(r*(freq[:,None]+e))**2)
                avg=np.einsum('i,ij,jk,ik->',w,v.conj(),C,v).real
                small=w@(abs((v*np.exp(-.5*(r*(freq[:,None]+e))**2)).sum(1))**2)
                large=w@(abs(v).sum(1)**2)
                assert abs(avg-direct)<1e-10 and small<=avg+1e-10 and avg<=large+1e-10
                yield seed,R,cut,w.sum(),direct,avg,small,large

def horizon():
    # Work in units d*J^10. No enormous Hilbert spaces or time arrays.
    yield "J order blocks scale earliest fraction span_rate relative_budget".split()
    for J in (4,8,16,32,64,128):
        th=1/(J*(1+np.log(J))**3)
        for B in (1,3,6):
            for count in (4.5,50.2,1e5+.5,1e12+.75):
                p=int(count)
                for m in (p,int(1.5*p),int(p/th)):
                    short=th/1024
                    largest=int(count/J**B)
                    frac=largest/m
                    span=m*short/count
                    # Substitute a representative tail already smaller
                    # than the asymptotic threshold used in the lemma.
                    tail=th/(2048*J**B)
                    lhs=(short+J**B*tail)/count
                    ratio=lhs*p/th
                    assert span>=short/2 and frac<=2/J**B
                    assert ratio<=1/256
                    yield J,m,count,B,short,frac,span,ratio

if __name__=="__main__":
    q=argparse.ArgumentParser()
    q.add_argument("--save",action="store_true")
    a=q.parse_args()
    store("shells",shells(),a.save)
    store("masks",masks(),a.save)
    store("restricted",restricted(),a.save)
    store("horizon",horizon(),a.save)
