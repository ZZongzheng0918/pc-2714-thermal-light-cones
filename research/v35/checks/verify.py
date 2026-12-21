"""Small, independent checks of identities in research note 35. No asymptotic claims."""
from __future__ import print_function
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
from pathlib import Path
import argparse, csv
root=Path(__file__).resolve().parents[1]
from functools import reduce
from scipy.integrate import solve_ivp

norm = np.linalg.norm
dag = lambda a: a.conj().T
I = np.eye(2, dtype=complex)
X = np.array([[0.,1.],[1.,0.]], complex)
Y = np.array([[0.,-1j],[1j,0.]])
Z = np.diag([1.,-1.]).astype(complex)
def tensor(seq):
    return reduce(np.kron, seq)
def gibbs(H,beta):
    vals,U = np.linalg.eigh(H)
    ex = np.exp(-beta*(vals-min(vals))*.5)
    return (U*ex).dot(dag(U))/norm(ex)
def unitary(H,t):
    vals,U = np.linalg.eigh(H)
    return (U*np.exp(1j*t*vals)).dot(dag(U))
def transport(F,K,beta):
    n = F.shape[0]
    def rhs(u,mat):
        vals,U = np.linalg.eigh(F+u*K)
        x = (beta/4.)*(vals[:,None]-vals[None,:])
        kernel = np.ones_like(x)
        np.divide(np.tanh(x),x,out=kernel,where=(x!=0))
        G = U.dot(kernel*dag(U).dot(K).dot(U)).dot(dag(U))
        return (-beta/4.*G.dot(mat.reshape(n,n))).ravel()
    sol = solve_ivp(rhs,(0.,1.),np.eye(n,dtype=complex).ravel(),
                    rtol=1e-11,atol=1e-13)
    assert sol.success
    return sol.y[:,-1].reshape(n,n)

def chain(n,alpha,h):
    ops=[[tensor([P if i==j else I for j in range(n)]) for P in (X,Y,Z)] for i in range(n)]
    bonds={(i,j):(ops[i][2]@ops[j][2])/(j-i)**alpha for i in range(n) for j in range(i+1,n)}
    return ops,bonds,[h*a for a,_,_ in ops]
def cut_basis(bonds,fields,beta,k):
    n=len(fields)
    da,dr=2**k,2**(n-k)
    F=sum(fields)+sum(g for (i,j),g in bonds.items() if not i<k<=j)
    V=sum(g for (i,j),g in bonds.items() if i<k<=j)
    S=transport(F,V,beta)
    right=sum(fields[k:])+sum(g for (i,j),g in bonds.items() if i>=k)
    R=gibbs(right[:dr,:dr],beta)
    q=np.column_stack([(S@np.kron(a,R)@dag(S)).ravel() for a in np.eye(da**2).reshape(-1,da,da)])
    return np.linalg.qr(q)[0]




from fractions import Fraction as F
def steps():
    yield ("step","a","v","gap","xi","m","d","tau","n0","h1","pN","delay","junction","time","smallest_margin","kappa")
    a=F(262,1000)
    for i in range(24):
        f=max((1+3*a)/(7+9*a),(1+2*a)/(6+9*a))
        v=F(1,5) if i==0 else (a+f)/2
        assert F(178,1000)<f<v<=F(1,5)
        b=1+v
        d=((2-2*v-(1-v)/(1+a))+(1+5*v)/2)/2
        gap=v-f
        xi=gap/1000
        m=2*v-xi
        n=4*v-4*xi
        tau=1-v+xi
        h=1-(b-m)/(1+a)-m/2+xi
        short=xi/4
        pn=tau-(b-n)/(1+a)+xi
        la=F(116,100)
        margins=[d-m,b-2*(d-m),b-d-a*(d-m),2*(b-d)-m,5*(b-d)-d,m-d+3*(b-d),
                 short-(tau-(b-m)/(1+a)-m/2),h,v-h,d-1-h+m/2,tau-1-short+m/2,
                 b-la,b-1-m/2,b-tau-n/2,F(5,2)*la-1-b-h-m/2,2*la-b-1,
                 2*n-1-pn,pn,F(51,100)-pn,F(5,2)*la-1-b-pn,v-(pn-n/2),
                 v-F(17,100),2*n-1-tau/2,F(3,2)*n-1,2*n-F(102,100),b/2+n-1,
                 n+F(3,10)-1,b+F(34,100)-F(3,10)*(1+a)-1,b-F(3,10)*a-1,2-v-d]
        assert min(margins)>0,(i,margins.index(min(margins)),float(min(margins)))
        yield [float(q) for q in [i,a,v,gap,xi,m,d,tau,n,h,pn,margins[9],margins[10],margins[21],min(margins),2*v/(1+3*v)]]
        a=F(201,1000) if i==0 else (v+a)/2
        a=F(-(-a*10**18//1),10**18)

def powers(M,q):
    vals,U=np.linalg.eigh((M+dag(M))/2)
    assert min(vals)>0
    return (U*(vals**q))@dag(U)
def sn(A,p):
    return np.linalg.norm(np.linalg.svd(A,compute_uv=False),ord=p)
def normal(M):
    return M/norm(M)
def cut_filter(Y,G,h):
    # Smooth taper for the reset.
    g,U=np.linalg.eigh(G)
    s,V=np.linalg.eigh(dag(Y)@Y)
    assert min(s)>0
    z=dag(U)@Y@V
    lab=np.log(s)[None,:]-np.log(g)[:,None]
    step=np.clip(lab-h,0,1)
    mask=1-10*step**3+15*step**4-6*step**5
    return U@(mask*z)@dag(V),lab,abs(z)**2
def multipliers():
    yield ("n","beta","trial","p","delta","holder","moment","tail","order_ratio","hilbert","imaginary")
    rng=np.random.default_rng(35)
    for n in (2,3,4,5):
        ops,bonds,fields=chain(n,2.5,.65)
        H=sum(fields)+sum(bonds.values())
        for beta in (.35,.8,1.3):
            rootG=gibbs(H,beta)
            G=rootG@rootG
            for j in range(8):
                c=rng.normal(size=n)
                B=sum(c[i]*ops[i][2] for i in range(n))/norm(c)
                B-=np.trace(G@B)*np.eye(2**n)
                Y=normal(rng.normal(size=(2**n,2**n//2))+1j*rng.normal(size=(2**n,2**n//2)))
                delta=1/(4+2*(j%4))
                p=.025*(1+j%3)
                N=lambda M,t:sn(powers(G,-t)@M,1/(.5-t))
                m=sn(powers(G,-p)@B@powers(G,p+delta),1/delta)
                holder=N(B@Y,p)/(m*N(Y,p+delta))
                moment=sn(B@powers(G,delta),1/delta)/(np.trace(G@np.linalg.matrix_power(B,round(1/delta))).real**delta)
                h=np.log(N(Y,p))/p
                l=h+(.35 if j%2 else -.2)
                Y1,X,w=cut_filter(Y,G,l)
                tail=norm(Y-Y1)/np.exp(p*(h-l))
                order=sn(powers(G,-.5)@Y1,np.inf)**2/np.exp(l)
                test=norm(powers(G,-p)@Y@powers(dag(Y)@Y,p))/N(Y,p)
                assert max(holder,moment,tail,test)<=1+2e-10
                assert norm(Y1)<=1+1e-10 and abs(np.sum(w)-1)<1e-10
                yield n,beta,j,p,delta,holder,moment,tail,order,test,m

def entropy(M):
    e=np.linalg.eigvalsh((M+dag(M))/2)
    e=e[e>1e-13]
    return -e@np.log(e)
def reshape_density(Y,dims,keep):
    rest=[k for k in range(len(dims)) if k not in keep]
    A=Y.reshape(dims).transpose(list(keep)+rest).reshape(int(np.prod([dims[k] for k in keep])),-1)
    return A@dag(A)
def exteriors():
    yield ("trial","width","mass","left","right","left_diff","left_ratio","right_ratio","left_slack","right_slack")
    rng=np.random.default_rng(353)
    dims=[2,2,4,2,2]
    for j in range(64):
        Psi=normal(rng.normal(size=dims)+1j*rng.normal(size=dims))
        gamma=normal(rng.normal(size=(4,4))+1j*rng.normal(size=(4,4)))
        gamma=.85*gamma@dag(gamma)+.15*np.eye(4)/4
        C=reshape_density(Psi,dims,[0,1])
        R=reshape_density(Psi,dims,[3,4])
        ac,U=np.linalg.eigh(C)
        ag,B=np.linalg.eigh(gamma)
        ar,V=np.linalg.eigh(R)
        lab=np.log(ac)[:,None,None]-np.log(ag)[None,:,None]-np.log(ar)[None,None,:]
        w=.15+(j%8)*.8
        Uall=tensor([U,B,V])
        z=dag(Uall)@Psi.ravel()
        # A Gaussian phase mixture also has the exterior domination property.
        A=(Uall@(np.exp(-.5*(lab.ravel()/w)**2)*z)).reshape(dims)
        D=Psi-A
        p=norm(D)**2
        assert 0<p<4
        ent=lambda X,L: entropy(reshape_density(X,dims,L))
        def costs(X):
            return (np.log(2)+ent(X,[0,1])-ent(X,[0]),np.log(2)-ent(X,[3,4])+ent(X,[4]))
        x=normal(D)
        l,r=costs(x)
        lo,ro=costs(Psi)
        diff=abs(l-(np.log(2)-ent(x,[1,2,3,4])+ent(x,[2,3,4])))
        lr,rr=[np.linalg.eigvalsh(powers(G,-.5)@reshape_density(D,dims,reg)@powers(G,-.5)).max()
                   for G,reg in [(C,[0,1]),(R,[3,4])]]
        margins=[4*(lo+np.log(2))-p*l,4*(ro+np.log(2))-p*r]
        assert max(lr,rr)<4+1e-9 and min(margins)>=-1e-10 and diff<1e-10
        yield j,w,p,l,r,diff,lr,rr,*margins


def moving_diagnostic(v,bonds,fields,beta,H,z,B,time,t2,weight,expected):
    """Direct one-copy Duhamel identity. Keep both spectral parts at small volume."""
    n=len(fields)
    d=2**n
    rot=lambda t:np.kron(unitary(H,t),unitary(H,t).conj())
    def data(x):
        dr=2**(n-x)
        right=sum(fields[x:])+sum(g for (i,k),g in bonds.items() if i>=x)
        G=gibbs(right[:dr,:dr],beta)
        S=G@G
        g,U=np.linalg.eigh(S)
        V=sum(a for (i,k),a in bonds.items() if i<x<=k and k-i<3)
        def split(w):
            rows=w.reshape(-1,dr,d).transpose(1,0,2).reshape(dr,-1)
            prob=norm(rows)**2
            L,s,Rh=np.linalg.svd(rows,full_matrices=False)
            lam=s**2/prob
            X=np.log(np.maximum(lam,1e-300))[None,:]-np.log(g)[:,None]
            entries=(dag(U)@L)*s
            cutoff=.4
            arg=np.clip(X-cutoff,0,1)
            high=10*arg**3-15*arg**4+6*arg**5
            hot=(U@(high*entries)@Rh).reshape(dr,-1,d).transpose(1,0,2).ravel()
            D=(abs(entries)**2*X).sum()/prob
            assert norm(hot)**2 <= prob*min(1.,(1+D)/cutoff)+1e-10
            return hot,w-hot
        ref=lambda t:np.kron(unitary(H-V,t),unitary(H,t).conj())
        return ref,1j*np.kron(V,np.eye(d)),split
    r1,q1,s1=data(1)
    r2,q2,s2=data(z)
    f=r2(t2)@B
    initial=f@r1(time)@v
    pieces=np.zeros((2,len(v)),complex)
    nodes,weights=np.polynomial.legendre.leggauss(10)
    for dt,state,post,ref,q,split in (
        (time,v,f,r1,q1,s1),(t2,B@rot(time)@v,np.eye(len(v)),r2,q2,s2)):
        for node,c in zip(nodes,weights):
            s=dt*(node+1)/2
            pair=np.column_stack(split(rot(s)@state))
            pieces+=c*dt/2*(post@ref(dt-s)@q@pair).T
    raw=initial+pieces.sum(axis=0)
    diff=norm(expected-raw)
    assert diff<5e-10
    return diff,norm(weight*pieces[0]),norm(weight*pieces[1])

def responses():
    yield ("n","beta","h","z","y","trial","complement","p","terminal","initial","continuous","jump","vector_error","scalar_error","normalized","jump_bound","reflected","conj_initial","conj_cont","jump_zero","conj_error","normed_conj","shift_error","tail_identity","moving_error","moving_high","moving_low")
    rng=np.random.default_rng(3517)
    for n in (3,4):
        d=2**n
        for beta,h in ((.7,.65),(1.2,1.05)):
            ops,bonds,fields=chain(n,2.5,h)
            H=sum(fields)+sum(bonds.values())
            G=gibbs(H,beta)
            I0=np.eye(d*d)
            turn=lambda r:np.kron(unitary(H,r),unitary(H,r).conj())
            K=1j*(np.kron(H,np.eye(d))-np.kron(np.eye(d),H.T))
            start=cut_basis(bonds,fields,beta,1)
            for z in (1,2):
                left=2**z
                sw=lambda a:a.reshape(left,d*d//left,left,d*d//left).transpose(2,1,0,3).reshape(d*d,d*d)
                mag=np.diag(sum(a[2] for a in ops[z:])).real/(n-z)
                effect=np.repeat(np.abs(mag)*(mag**2>.24),d)[:,None]
                for y in (1,2):
                    A=cut_basis(bonds,fields,beta,y)
                    P=A@dag(A)
                    for j in range(3):
                        time=(-1)**j*(.01+.28*j)
                        t2=-.45*time
                        v=start@normal(rng.normal(size=4)+1j*rng.normal(size=4))
                        inp=np.outer(v,G.ravel())
                        # The donor is stationary until the swap. After it, both rotations
                        # are included to keep the terminal vectors in the same frame.
                        U,J=turn(time),turn(t2)
                        for comp in (0,1):
                            B=P if comp==0 else I0-P
                            after=U@inp@U.T
                            final=J@B@after@J.T
                            prob=norm(final)**2
                            assert prob>1e-14
                            target=effect*sw(final)
                            first=effect*(J@B@U@sw(inp)@U.T@J.T)
                            x=effect*(J@sw(P@after)@J.T)
                            r=effect*(J@P@sw(after)@J.T)
                            jump=(1-2*comp)*(x-r)
                            aux=effect*(J@(sw(B@after)-B@sw(after))@J.T)
                            assert norm(jump-aux)<5e-12
                            through=lambda C:sw(B@sw(C))
                            jzero=norm(sw(B@after)-through(sw(after)))
                            firstc=effect*(J@through(U@sw(inp)@U.T)@J.T)
                            cont=np.zeros_like(target)
                            contc=np.zeros_like(target)
                            tail=sum(g for (i,k),g in bonds.items() if i<z<=k and k-i>=2)
                            kt=1j*np.kron(tail,np.eye(d))
                            short=sum(g for (i,k),g in bonds.items() if i<z<=k and k-i<2)
                            ks=1j*np.kron(short,np.eye(d))
                            gen=lambda M,C:M@C+C@M.T
                            ref=lambda C:gen(K-kt,C)+sw(gen(kt,sw(C)))
                            Safter=sw(after)
                            error_tail=norm(sw(gen(K,after))-ref(Safter)
                                            -sw(gen(ks,after))+gen(ks,Safter))
                            for_rotation=0
                            for duration,state,future,donor in ((time,inp,J@B,J),(t2,B@after,I0,I0)):
                                nodes,weights=np.polynomial.legendre.leggauss(10)
                                for node,weight in zip(nodes,weights):
                                    s=duration*(node+1)/2
                                    L=turn(s)
                                    C=L@state@L.T
                                    M=sw(C)
                                    integrand=sw(K@C+C@K.T)-K@M-M@K.T
                                    rot=turn(duration-s)
                                    cont+=weight*duration/2*(effect*(future@rot@integrand@rot.T@donor.T))
                                    Arot=rot@integrand@rot.T
                                    term=J@through(Arot)@J.T if for_rotation==0 else Arot
                                    contc+=weight*duration/2*(effect*term)
                                for_rotation+=1
                            err=norm(target-first-cont-jump)
                            errc=norm(target-firstc-contc)
                            shift=norm(cont+jump-contc-firstc+first)
                            assert max(jzero,errc,shift,error_tail)<2e-10
                            direction=normal(target)
                            val=lambda M:np.vdot(direction,M).real
                            sc=abs(norm(target)-val(first)-val(cont)-val(jump))
                            refl=norm(B@after-(after+(1-2*comp)*(2*P-I0)@after)/2)
                            assert max(err,sc,refl)<2e-10
                            assert norm(jump)<=norm(x)+norm(r)+1e-12
                            moving=moving_diagnostic(v,bonds,fields,beta,H,z,B,time,t2,effect[:,0],J@B@U@v)
                            yield n,beta,h,z,y,j,comp,prob,norm(target),val(first),val(cont),val(jump),err,sc,sc/np.sqrt(prob),norm(x)+norm(r),refl,val(firstc),val(contc),jzero,errc,abs(norm(target)-val(firstc)-val(contc))/np.sqrt(prob),shift,error_tail,*moving


def report(name, data, save):
    path = root/"records"/(name+".csv")
    data = iter(data)
    columns = next(data)
    rows = np.array(list(data))
    assert np.isfinite(rows).all()
    if save:
        with path.open("w", newline="", encoding="ascii") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(columns)
            w.writerows([[format(x, ".13g") for x in row] for row in rows])
    assert path.read_text().splitlines()[0] == ",".join(columns)
    expected = np.loadtxt(path, delimiter=",", skiprows=1)
    np.testing.assert_allclose(rows, expected, atol=2e-7, rtol=1e-7)
    print(name, len(rows), "rows", flush=True)
    for label, vals in zip(columns, rows.T):
        print("  %-16s %.7g .. %.7g" % (label, vals.min(), vals.max()))


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--save", action="store_true")
    a = args.parse_args()
    for label, check in (("steps",steps),("multipliers",multipliers),("exteriors",exteriors),("responses",responses)):
        report(label, check(), a.save)
