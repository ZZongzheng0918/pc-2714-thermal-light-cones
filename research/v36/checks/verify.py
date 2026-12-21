"""Independent finite checks for note 36. No test extrapolates the asymptotic rate."""
from fractions import Fraction as Q
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
import argparse, csv
from pathlib import Path
import numpy as np
from functools import reduce

root=Path(__file__).resolve().parents[1]
def steps():
    yield ("n","layers","a","v","out","xi","junction","delay","spatial","top","smallest","kappa")
    for n in list(range(129))+[188,388,988,3988]:
        a=Q(2,n+6)
        v=Q(2,n+8)
        out=Q(2,n+7)
        assert v==a/(1+a) and v<out<a
        xi=v*v/100
        B=1+v
        lam=1+3*v/4
        H=v/100
        theta=1/(1+a)
        U=(1-v)/2
        b0=(1+v)/2
        m0=1+v/4
        assert U==(n+6)*v/4
        assert 2/(3+1/a)==Q(4,n+12)
        gaps=[B-lam,2*lam-B-1, Q(5,2)*lam-1-B-b0, B-1-3*H/2,
              Q(5,2)*lam-1-B-2*H, B-b0-m0/2, m0-1, v-xi,
              xi-b0+theta*(B-m0)+m0/2, b0-1-xi+m0/2,
              2*m0-1-b0,Q(3,2)*m0-1, 2*m0-1-2*H,
              m0+B/2-1, v/2-xi]
        delay=[]; junction=[]; spatial=[]; top=[]
        for i in range(n+6):
            u=i*v/4
            tau=1-u
            m=2*(v+u-xi)
            d=tau-xi
            h=v*(1-v-2*u)+xi
            ht=max(0,h-xi-v/4)+xi
            r=max(xi,d-m)
            delay.append(d-(1+h-m/2))
            junction.append(tau-v/4-(1+ht-m/2))
            spatial.append(min(B-r*(1+a),B-d-a*r))
            top.append(2+m-B-d)
            gaps.extend([m,d,1-r,1-d,B-m,B-tau-m/2,2*(B-d)-m,
                h,h-tau+theta*(B-m)+m/2,ht,
                ht-(tau-v/4)+theta*(B-m)+m/2,v-h,
                Q(5,2)*lam-1-B-h-m/2,tau-1-h+m/2,2-v-d])
        margins=list(map(min,[junction,delay,spatial,top]))
        smallest=min(gaps+margins)
        assert smallest>0,(n,smallest)
        yield [n,n+6,a,v,out,xi,*margins,smallest,Q(4,n+12)]

dag=lambda a:a.conj().T
norm=np.linalg.norm
def unit(a):
    return a/norm(a)
def powmat(A,p):
    x,U=np.linalg.eigh((A+dag(A))/2)
    assert x.min()>0
    return (U*(x**p))@dag(U)
def N(A,g,p):
    b=powmat(g,-p)@A
    return norm(np.linalg.svd(b,compute_uv=False),ord=1/(.5-p))
def low(A,g,M):
    # A rectangular matrix, possibly with zero singular values.
    x,U=np.linalg.eigh(g)
    L,s,Rh=np.linalg.svd(A,full_matrices=False)
    kept=s>1e-14*norm(A)
    s,L,Rh=s[kept],L[:,kept],Rh[kept]
    r=2*np.log(s/norm(A))[None,:]-np.log(x)[:,None]
    weights=(dag(U)@L)*s
    z=np.clip(abs(r)/M-1,0,1)
    mask=1-10*z**3+15*z**4-6*z**5
    return U@(mask*weights)@Rh,norm(np.exp(.07*r)*weights)
def reset():
    yield ("rows","cols","rank","M","input","error","budget","norm_ratio","holder","order_ratio")
    rng=np.random.default_rng(3601)
    rand=lambda n,k:rng.normal(size=(n,k))+1j*rng.normal(size=(n,k))
    for n in (4,7,12,20):
        for k in (n//2,n+2):
            for j in range(16):
                rank=max(1,min(k,n)-j%4)
                A=unit(rand(n,rank)@rand(rank,k))*10**((j%7)-3)
                U=np.linalg.qr(rand(n,n))[0]
                a=np.exp(np.linspace(-9,0,n))
                g=(U*(a/a.sum()))@dag(U)
                M=2+.55*(j%9)
                p=.07
                delta=.2/M
                Y,w=low(A,g,M)
                nr=N(A,g,p)
                er=norm(Y-A)/nr
                budget=np.exp(-p*M)+np.exp(-M/2)
                test=N(Y,g,p+delta)/nr
                order=norm(powmat(g,-.5)@Y,ord=2)/norm(A)/np.exp(M)
                assert w<=nr*(1+1e-9) and er<budget+1e-10
                assert norm(Y)<=norm(A)*(1+1e-10)
                yield n,k,rank,M,nr,er,budget,test,w/nr,order

def averages():
    yield ("trial","radius","box","l","avg","cost","bound","ratio","upper_tail")
    rng=np.random.default_rng(3602)
    for j in range(160):
        n=4097
        x=n//2
        g=rng.exponential(size=n)*(rng.random(n)<.07)
        g[x+rng.integers(-25,26)]+=200
        g=np.cumsum(np.r_[0,g])
        b=int(rng.integers(3,42))
        l=int(rng.integers(b,430))
        radius=int(rng.integers(1,690))
        mass=lambda y,d:g[y+d+1]-g[y-d]
        grid=np.arange(b,x+1)
        cost=np.max((1+mass(x,grid))*b/grid)
        centers=np.arange(x+l,x+2*l)
        avg=np.mean(1+mass(centers,radius))
        raw=mass(x,2*l+radius)
        bound=1+min(1.,(2*radius+1)/l)*raw
        assert avg<=bound+1e-9 and bound<=1+10*(radius/b)*cost+1e-9
        yield j,radius,b,l,avg,cost,bound,avg/bound,1+10*(radius/b)*cost

def unitary(H,t):
    e,U=np.linalg.eigh(H)
    return (U*np.exp(1j*t*e))@dag(U)
def chain(n,rng):
    q=np.eye(2,dtype=complex)
    pauli=[np.array(x,complex) for x in ([[1,0],[0,-1]],[[0,1],[1,0]],[[0,-1j],[1j,0]])]
    tools=[[reduce(np.kron,[P if k==i else q for k in range(n)]) for P in pauli] for i in range(n)]
    terms={}
    for i in range(n):
        terms[i,i]=sum(rng.uniform(-.6,.6)*a for a in tools[i])
        for k in range(i+1,n):
            terms[i,k]=rng.uniform(-1.,1.)*(tools[i][int(rng.integers(3))]@tools[k][int(rng.integers(3))])/(k-i)**2.5
    return terms
def pieces(terms,x):
    # Crossing decomposition in a small analogue of the last-cut identity.
    zero=np.zeros_like(terms[0,0])
    pick=lambda test:sum((T for (i,k),T in terms.items() if test(i,k)),zero)
    pref=pick(lambda i,k:k<x)
    near=pick(lambda i,k:i<x<=k and k-i<2)
    far=pick(lambda i,k:i<x<=k and k-i>=2 or x<=i<x+2 and k-i>=2)
    K=pick(lambda i,k:i>=x and (i>=x+2 or k-i<2))
    K0=pick(lambda i,k:i>=x and (i>=x+2 or k<x+2))
    return pref,near,far,K,K0

def blocks():
    yield ("n","trial","time","cut","identity","near_error","far","residual","isometry","feedback","smoothing")
    rng=np.random.default_rng(3603)
    nodes,weights=np.polynomial.legendre.leggauss(14)
    for n in (4,5):
        for j in range(24):
            terms=chain(n,rng)
            H=sum(terms.values())
            x=1+(j%2 if n==5 else 0)
            d=2**n
            A=unit(rng.normal(size=(d,3))+1j*rng.normal(size=(d,3)))
            t=(-1)**j*(.1+.06*j)
            P,Nr,V,K,K0=pieces(terms,x)
            assert norm(P+Nr+V+K-H)<1e-11
            # On the prefix frame the generator is P+K0+Nr.
            generator=P+K0+Nr
            integ=np.zeros_like(A)
            ne=np.zeros_like(A)
            fe=np.zeros_like(A)
            smooth=np.zeros_like(A)
            paid=0.
            m=2**(n-x)
            e,U=np.linalg.eigh(K[:m,:m])
            a=np.exp(-.7*e)
            g=(U*(a/a.sum()))@dag(U)
            for node,wt in zip(nodes,weights):
                s=t*(node+1)/2
                exact=unitary(H,s)@A
                f=unitary(K,t-s)
                f0=unitary(K0,t-s)
                frame=unitary(generator,t-s)@dag(f0)
                diff=f@Nr-f0@Nr@dag(f0)@f
                factor=1j*wt*t/2
                ne+=factor*(frame@diff@exact)
                fe+=factor*(frame@f@V@exact)
                E=frame@(diff+f@V)
                Y=exact.reshape(2**x,m,-1).transpose(1,0,2).reshape(m,-1)
                Ylow,_=low(Y,g,.8)
                cut=Ylow.reshape(m,2**x,-1).transpose(1,0,2).reshape(d,-1)
                integ+=factor*(E@exact)
                smooth+=factor*(E@cut)
                paid+=abs(factor)*norm(E,ord=2)*norm(exact-cut)
            init=unitary(generator,t)@unitary(K0,-t)@unitary(K,t)@A
            final=unitary(H,t)@A
            err=norm(final-init-integ)
            approx=norm(final-init-smooth)
            iso=abs(norm(init)-norm(A))
            assert max(err,iso,norm(integ-fe-ne))<2e-11 and approx<=paid+2e-11
            yield n,j,t,x,err,norm(ne),norm(fe),norm(integ),iso,paid,approx


def histories():
    yield ("n","trial","filters","survival","charge","telescoping","log_error",
           "entropy_gap","decomposition","crosscheck","low_fraction")
    rng=np.random.default_rng(3604)
    for n in (3,4,5):
        d=2**n
        for j in range(24):
            _,_,_,K,_=pieces(chain(n,rng),1)
            H=sum(chain(n,rng).values())
            H=.4*K+H
            m=2**(n-1)
            g=np.linalg.eigh(H[:m,:m])
            lam=np.exp(-.8*g[0])
            lam=lam/lam.sum()
            U=g[1]
            project=np.eye(d)
            project[np.arange(d)%3==j%3,np.arange(d)%3==j%3]=0.
            count=3+j%5
            maps=[unitary(H,(-1)**i*(.16+.23*i)) for i in range(count)]
            maps[1]=project@maps[1]
            A=unit(rng.normal(size=(d,3))+1j*rng.normal(size=(d,3)))
            A0=A.copy()
            raw=A.copy()
            correction=np.zeros_like(A)
            checks=[]
            logs=[]
            gaps=[]
            contributions=[]
            for i,step in enumerate(maps):
                raw=step@raw
                incoming=step@A
                logs.append(-2*np.log(norm(incoming)/norm(A)))
                B=incoming.reshape(2,m,3).transpose(1,0,2).reshape(m,6)
                L,s,Rh=np.linalg.svd(B,full_matrices=False)
                b=(dag(U)@L)*s
                sigma=s**2/norm(B)**2
                label=np.log(np.maximum(sigma,1e-300))[None,:]-np.log(lam)[:,None]
                threshold=.08+.02*i
                x=np.clip(label-threshold,0,1)
                mask=10*x**3-15*x**4+6*x**5
                Y=U@(mask*b)@Rh
                A=Y.reshape(m,2,3).transpose(1,0,2).reshape(d,3)
                assert norm(A)>1e-12
                logs.append(-2*np.log(norm(A)/norm(B)))
                correction=step@correction+incoming-A
                # Direct future rotations on each rejected vector.
                tail=incoming-A
                for later in maps[i+1:]:
                    tail=later@tail
                contributions.append(tail)
                e=Y/norm(Y)
                vals=lambda M:np.maximum(np.linalg.eigvalsh(M),1e-300)
                ln=lambda a:a@np.log(a)
                D=ln(vals(e@dag(e)))-(np.abs(dag(U)@e)**2).sum(axis=1)@np.log(lam)
                C=Rh@dag(e)@e@dag(Rh)
                DC=ln(vals(C))-np.diag(C).real@np.log(np.maximum(sigma,1e-300))
                dif=D-DC-(np.abs(mask*b)**2*label).sum()/norm(Y)**2
                checks.append(abs(dif))
                gaps.append(D-threshold)
            work=norm(raw-A-sum(contributions))
            identity=norm(raw-A-correction)
            charge=sum(logs)
            logerr=abs(charge+2*np.log(norm(A)/norm(A0)))
            assert min(gaps)>-1e-9 and min(logs)>-1e-9
            assert max(max(checks),identity,work,logerr)<1e-9
            yield n,j,count,norm(A)**2,charge,work,logerr,min(gaps),max(checks),identity,norm(correction)/norm(raw)

def dual():
    yield ("n","trial","probes","threshold","min_rank","max_rank","gibbs_ratio",
           "projection","cross","defect_ratio","forward","backward","noncommutation","subsets")
    rng=np.random.default_rng(3605)
    for n in (3,4,5,6):
        d=2**n
        for j in range(24):
            H=sum(chain(n,rng).values())
            proj=np.diag(np.arange(d)%4!=j%4)
            count=3+j%4
            maps=[unitary(H,(-1)**i*(.13+.22*i)) for i in range(count)]
            maps[1]=proj@maps[1]
            unitvec=lambda:unit(rng.normal(size=(d,3))+1j*rng.normal(size=(d,3)))
            start=unitvec()
            inputs=[start]
            for op in maps:
                inputs.append(op@inputs[-1])
            mask=np.sqrt(rng.uniform(.08,1,d))[:,None]
            terminal=unit(mask*inputs[-1]) if j%2 else unitvec()
            witness=mask*terminal
            amp=np.vdot(witness,inputs[-1])
            original=witness
            cutoffs=.1+.11*(j%5)
            projections=[]
            defects=[]
            ranks=[]
            ratios=[]
            errors=[]
            crosses=[]
            comm=[]
            low=[]
            for i in reversed(range(count)):
                # Probe at the input of maps[i].
                original=dag(maps[i])@original
                x=1+(i+j)%(n-1)
                k=2**x
                m=d//k
                W=original.reshape(k,m,3).transpose(1,0,2).reshape(m,-1)
                U=np.linalg.qr(rng.normal(size=(m,m))+1j*rng.normal(size=(m,m)))[0]
                g=np.exp(np.linspace(-7,0,m))
                g/=g.sum()
                gamma=(U*g)@dag(U)
                L,s,R=np.linalg.svd(W,full_matrices=False)
                mass=s*s
                a=dag(U)@(L*s)
                keep=g[:,None]<mass[None,:]*np.exp(-cutoffs)
                hi=a*keep
                lowmass=norm(a-hi)
                # The range is independent of the choice of basis. Use a direct
                # singular value decomposition instead of ordered Gram-Schmidt.
                T,v,_=np.linalg.svd(hi,full_matrices=False)
                Q=U@T[:,v>1e-12]
                P=Q@dag(Q)
                ranks.append(Q.shape[1])
                full=np.kron(np.eye(k),P)
                projections.insert(0,full)
                cost=np.trace(gamma@P).real
                ratios.append(cost*np.exp(cutoffs)/norm(W)**2)
                errors.append(max(norm(P-P@P),norm(dag(P)-P)))
                defect=norm(original-full@original)
                defects.insert(0,defect)
                low.append(defect/max(lowmass,1e-14))
                err=abs(np.vdot(original,full@inputs[i])-amp)
                crosses.append(err/max(defect*norm(inputs[i]),1e-14))
                comm.append(norm(P@gamma-gamma@P))
                assert defect<=lowmass+1e-10 and err<=defect*norm(inputs[i])+1e-10
                assert ratios[-1]<=1+1e-9 and errors[-1]<1e-9
            fmax=bmax=0
            for ids in range(1,2**count):
                used=[i for i in range(count) if (ids>>i)&1]
                cost=norm(np.array(defects)[used])
                A=start
                back=witness
                for i,op in enumerate(maps):
                    A=op@(projections[i]@A if i in used else A)
                for i in reversed(range(count)):
                    back=dag(maps[i])@back
                    if i in used:
                        back=projections[i]@back
                assert abs(np.vdot(witness,A)-np.vdot(back,start))<1e-10
                f=abs(np.vdot(witness,A)-amp)
                b=norm(back-original)
                assert f<=b+1e-10 and b<=cost+1e-10
                fmax=max(fmax,f/max(cost,1e-14))
                bmax=max(bmax,b/max(cost,1e-14))
            yield n,j,count,cutoffs,min(ranks),max(ranks),max(ratios),max(errors),max(crosses),max(low),fmax,bmax,max(comm),2**count-1


def record(name,gen,save):
    it=iter(gen)
    cols=next(it)
    rows=np.array(list(it),dtype=float)
    assert np.isfinite(rows).all()
    f=root/"records"/(name+".csv")
    if save:
        with f.open("w",encoding="ascii",newline="") as stream:
            writer=csv.writer(stream,lineterminator="\n")
            writer.writerow(cols)
            writer.writerows([[format(v,".13g") for v in row] for row in rows])
    assert f.read_text().splitlines()[0]==",".join(cols)
    np.testing.assert_allclose(rows,np.loadtxt(f,delimiter=",",skiprows=1),atol=1e-8,rtol=1e-7)
    print(name,len(rows),"rows",flush=True)
    for k,a in zip(cols,rows.T):
        print("  %-16s %.8g .. %.8g"%(k,min(a),max(a)))

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--save",action="store_true")
    args=parser.parse_args()
    for name,fn in [("steps",steps),("reset",reset),("averages",averages),("blocks",blocks),("histories",histories),("dual",dual)]:
        record(name,fn(),args.save)
