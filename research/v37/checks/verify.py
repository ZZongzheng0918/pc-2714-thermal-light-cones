"""Finite checks of the selection estimates. Transport routine adapted from note 32."""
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

def action(H,t,V):
    U=unitary(H,t)
    return U@V@dag(U)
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




def power(A,r):
    L,d,R=np.linalg.svd(A,full_matrices=False)
    return (L*(np.where(d>5e-15*max(d),d,0)**r))@R

class Thermal:
    def __init__(self,H,beta):
        x,U=np.linalg.eigh(H)
        t=np.exp(-beta*(x-x.min()))
        self.g=t/t.sum()
        self.U=U
        self.w=self.ref(.5)
    def ref(self,r):
        return (self.U*self.g**r)@dag(self.U)
    def N(self,A,p):
        return norm(np.linalg.svd(self.ref(-p)@A,compute_uv=False),ord=1/(.5-p))
    def frame(self,A,p):
        return power(self.ref(-p)@A/self.N(A,p),1/(1-2*p))
    def J(self,A,p):
        return self.ref(-p)@power(self.frame(A,p),1+2*p)
    def divergence(self,A):
        A=A/norm(A)
        z=np.linalg.svd(A,compute_uv=False)**2
        return z@np.log(np.maximum(z,1e-300))-(np.abs(dag(self.U)@A)**2).sum(1)@np.log(self.g)
    def rare(self,W,D):
        L,d,R=np.linalg.svd(W,full_matrices=False)
        a=dag(self.U)@(L*d)
        keep=self.g[:,None]<np.exp(-D)*d[None,:]**2
        hi=a*keep
        B,s,_=np.linalg.svd(hi,full_matrices=False)
        Q=self.U@B[:,s>1e-12]
        P=Q@dag(Q)
        cost=np.trace(self.ref(1.)@P).real
        deficit=norm(W-P@W)
        assert cost<=np.exp(-D)*norm(W)**2+1e-10
        assert deficit<=norm(a-hi)+1e-10
        return P,cost,deficit

def selected(A,cut,pos):
    y=(cut@(dag(cut)@A.ravel())).reshape(A.shape)
    return y if pos else A-y

def cases():
    for n in (3,4):
        for h in (.54,.99):
            for beta in (.5,1.25):
                for mix in (0,1):
                    ops,bonds,fields=chain(n,2.5,h)
                    if mix:
                        bonds={(i,j):.71*w+.29*(-1)**i*ops[i][0]@ops[j][1]/(j-i)**2.5 for (i,j),w in bonds.items()}
                    H=sum(fields)+sum(bonds.values())
                    th=Thermal(H,beta)
                    cuts=[cut_basis(bonds,fields,beta,i) for i in range(1,n)]
                    assert max(norm(selected(th.w,c,False)) for c in cuts)<2e-10
                    yield (n,mix,h,beta),H,th,cuts,ops[0][mix]@th.w

def individual(data):
    yield ("n","mixed","h","beta","outcome","p","idempotence","duality","growth","dual_defect",
           "dual_gain","clarkson_slack","signed_slack","entropy","remainder")
    rng=np.random.default_rng(371)
    for row,H,th,cuts,A in data:
        B=rng.normal(size=A.shape)+1j*rng.normal(size=A.shape)
        for flag in (False,True):
            P=lambda Z:selected(Z,cuts[-1],flag)
            Y=P(B)
            Y=Y/norm(Y)
            for p in (.005,.01,.02,.04,.08):
                # Construct an input from a norming functional to stress the tilted projection.
                J=th.J(Y,p)
                C=P(J)
                d=th.N(J-C,-p)
                k=1/(.5+p)
                V=th.ref(p)@power(th.ref(p)@C/th.N(C,-p),k-1)
                assert abs(th.N(V,p)-1)<1e-9
                W=P(V)
                R=th.N(W,p)
                dual=th.J(W,p)
                E=dual-P(dual)
                slack=1+2*th.N(E,-p)**k-th.N(P(dual),-p)**k
                upper=1-np.vdot(E,V).real
                err=max(abs(np.vdot(J,Y).real-th.N(Y,p)),abs(th.N(J,-p)-1))
                assert err<1e-9 and slack>=-1e-10 and R<=upper+1e-10
                assert R+1e-10>=th.N(C,-p)>=1-1e-10
                assert R**k<=1+2*th.N(E,-p)**k+1e-10
                yield *row,int(flag),p,norm(P(Y)-Y),err,(R-1)/p**2,d/p,(th.N(C,-p)-1)/p**2,slack,upper-R,th.divergence(W),norm(V-W)

def walk(data):
    yield ("n","mixed","h","beta","trial","steps","survival","original","recovered",
           "drop_budget","defect_sum","signed","bridge","back_error","trace_ratio","rank","overlap")
    for row,H,th,cuts,A in data:
        n=row[0]
        for trial in range(8):
            steps=3+trial%4
            Us=[unitary(H,(-1)**(j+trial)*(.23+.14*j+.08*trial)) for j in range(steps)]
            tests=[(cuts[(trial+i)%(n-1)],(i+2*trial)%4!=3) for i in range(steps)]
            a=A.copy()
            raw=A.copy()
            path=[]
            defect=0.
            for i,(U,(C,pos)) in enumerate(zip(Us,tests)):
                if i%2==0:
                    raw=U@raw@dag(U)
                    defect+=norm(selected(raw,C,not pos))**2
                else:
                    raw=selected(U@raw@dag(U),C,pos)
                path.append(a)
                a=selected(U@a@dag(U),C,pos)
            assert norm(a)>1e-11 and norm(a-raw)**2<=defect+1e-10
            F=np.zeros_like(H)
            F[:len(H)//4,:len(H)//4]=np.eye(len(H)//4)
            e=F@a/norm(F@a)
            amp=np.vdot(e,F@a)
            W=F@e
            Z=W.copy()
            cost=0.
            local=[]
            plist=[]
            for i in reversed(range(steps)):
                C,pos=tests[i]
                U=Us[i]
                adj=lambda V:dag(U)@selected(V,C,pos)@U
                W=adj(W)
                Z=adj(Z)
                D=.04+.04*(trial%4)
                P,w,b=th.rare(W,D)
                cost+=b*b
                Z=P@Z
                plist.insert(0,P)
                sing=abs(np.vdot(W,P@path[i])-amp)
                assert sing<=b*norm(path[i])+1e-10
                local.append((w*np.exp(D)/norm(W)**2,np.trace(P).real,sing))
            fwd=A.copy()
            for U,(C,pos),P in zip(Us,tests,plist):
                fwd=selected(U@P@fwd@dag(U),C,pos)
            back=norm(Z-W)
            signed=abs(amp-np.vdot(e,F@fwd))
            assert signed<=back+1e-10 and back**2<=cost+1e-10
            assert abs(np.vdot(Z,A)-np.vdot(e,F@fwd))<1e-10
            yield *row,trial,steps,norm(a)**2,norm(a-raw)**2,norm(raw)**2,defect,cost,signed,abs(amp),back,*np.max(local,axis=0)

def trees(data):
    yield ("n","mixed","h","beta","mode","leaves","mass","depth","balance","divergence",
           "root_cost","telescope","path_cost","empirical_h","local_slack","leaf_mean")
    for row,H,th,cuts,A in data:
        depth=4
        p=.04
        tree={():A}
        gates={}
        for level in range(depth):
            for u in [k for k in tree if len(k)==level]:
                t=(-1)**sum(u)*(.18+.31*level+.13*sum(u))
                B=action(H,t,tree[u])
                cut=cuts[(sum(u)+level)%len(cuts)]
                split=lambda Z,b:selected(Z,cut,b)
                for idx in (0,1):
                    tree[u+(idx,)]=split(B,idx)
                tilted=th.frame(B,p)
                ab=np.array([norm(split(tilted,b)) for b in (0,1)])
                ratios=np.array([th.N(split(B,b),p)/th.N(B,p) for b in (0,1)])
                c=ab[::-1]
                # Smallest nonnegative h fitting the two component estimates.
                value=max((np.sqrt(np.maximum(0,c*c+4*(ratios-ab)))-c)/2)
                gates[u]=(ab,ratios,max(0,value))
        leaves=[u for u in tree if len(u)==depth]
        assert abs(sum(norm(tree[u])**2 for u in leaves)-1)<1e-9
        for mode in range(4):
            use=[u for u in leaves if (mode==0 or (mode==1 and sum(u)<=1)
                 or (mode==2 and u[0]==0) or (mode==3 and sum(u)==2))]
            weights={u:norm(tree[u])**2 for u in use}
            mass=sum(weights.values())
            prob={u:sum(w for v,w in weights.items() if v[:len(u)]==u)/mass for u in tree}
            local=G=M=0.
            h=max(z[2] for z in gates.values())
            slack=1e10
            for u,(ab,ratios,h0) in gates.items():
                z=prob[u]
                if z==0: continue
                r=np.array([prob[u+(b,)]/z for b in (0,1)])
                s=np.sqrt(r)
                u0=r>0
                val=r[u0]@np.log(ratios[u0]/s[u0])
                local+=z*val
                G+=z*s[0]*s[1]
                M+=z
                resid=2*h*s[0]*s[1]+3*h*h-val-norm(s-ab)**2/4
                slack=min(resid,slack)
            D=sum(prob[u]*th.divergence(tree[u]) for u in use)
            mean=sum(prob[u]*np.log(th.N(tree[u],p)/norm(tree[u])) for u in use)
            rootcost=np.log(th.N(A,p))
            tel=abs(mean-(rootcost+local-.5*np.log(mass)))
            assert tel<1e-8 and slack>=-1e-9 and p*D<=mean+1e-9
            assert mean<=rootcost-.5*np.log(mass)+2*h*G+3*h*h*M+1e-9
            yield *row,mode,len(use),mass,M,G,D,rootcost,tel,local,h,slack,mean

def ladder():
    yield ("L","substeps","depth","charge","ratio","direct","error","relative_weight")
    for L in (2,3,4,5,6,16,32,128,512,2048):
        for b in (2,4,8,2*L+1,3*L+1):
            a=L*b
            charge=-2*a*np.log(np.cos(np.pi/(2*b)))
            ratio=charge*a/L**2
            assert np.pi**2/4-1e-7<=ratio<=np.pi**2/2+1e-7
            direct=int(L<=6)
            err=-1.
            if direct:
                n=L+1
                d=2**n
                omega=np.ones(d)/np.sqrt(d)
                states=[]
                for k in range(n):
                    v=np.zeros(d)
                    v[:2**(n-k)]=np.repeat([1.,-1.],2**(n-k-1))/np.sqrt(2**(n-k))
                    states.append(v)
                V=states[0].copy()
                for k in range(L):
                    for i in range(1,b+1):
                        t=np.pi*i/(2*b)
                        w=np.cos(t)*states[k]+np.sin(t)*states[k+1]
                        V=w*(w@V)+omega*(omega@V)
                err=abs(-np.log(norm(V)**2)-charge)
                assert err<1e-9 and norm(V-states[-1]*np.exp(-charge/2))<1e-9
            yield L,b,a,charge,ratio,direct,err,L*np.log(2)

def compression(data):
    # Exact product checks for the two possible deletion orders. Small chains
    # need not satisfy the asymptotic condition on spacetime separation.
    yield ("n","mixed","h","beta","length","trials","PP","QQ","PQ","largest_ratio","telescope","switch_ratio","unflagged")
    rng=np.random.default_rng(3737)
    for row,H,th,cuts,A in data:
        n=row[0]
        for m in (3,4,5,6,7):
            index=sorted(rng.integers(0,n-1,size=m))
            c=[cuts[i] for i in index]
            un=[unitary(H,(-1)**i*.15*2**(m-2-i)) for i in range(m-1)]
            rot=lambda i,B:un[i]@B@dag(un[i])
            pos=lambda i,B:selected(B,c[i],True)
            neg=lambda i,B:selected(B,c[i],False)
            # PP. Remove the last test, then continue with free rotations only.
            V=pos(0,A)
            exact=V.copy()
            err=np.zeros_like(A)
            paid=0.
            for i in range(m-1):
                V=rot(i,V)
                lost=neg(i+1,rot(i,exact))
                paid+=norm(lost)
                err=rot(i,err)+lost
                exact=pos(i+1,rot(i,exact))
            residual=norm(V-exact-err)
            epp=norm(V-exact)
            ratios=[epp/max(1e-11,paid)]
            # QQ. Replace the earliest remaining test by identity.
            raw=A.copy()
            ref=neg(0,A)
            changes=[]
            for i in range(m-1):
                difference=neg(i+1,rot(i,pos(i,raw)))
                for k in range(i+1,m-1):
                    difference=neg(k+1,rot(k,difference))
                changes.append(difference)
                raw=rot(i,raw)
                ref=neg(i+1,rot(i,ref))
            full=neg(m-1,raw)-ref
            residual=max(residual,norm(full-sum(changes)))
            eqq=norm(full)
            ratios.append(eqq/max(1e-11,sum(map(norm,changes))))
            worst=0.
            count=0
            free=0
            for mask in range(2**m):
                flags=[(mask>>i)&1 for i in range(m)]
                pairs=[i for i in range(m-1) if flags[i]==1 and flags[i+1]==0]
                others=[i for i in range(m) if i not in pairs and i-1 not in pairs]
                assert len(others)+2*len(pairs)==m
                if not pairs:
                    free+=1
                    assert flags==sorted(flags)
                B=A.copy()
                account=norm(B)
                for i,f in enumerate(flags):
                    if i in pairs:
                        before=norm(B)
                    B=selected(B,c[i],f)
                    if i-1 in pairs:
                        account*=norm(B)/max(1e-30,before)
                    if i<m-1:
                        B=rot(i,B)
                assert norm(B)<=account+1e-10
                if account>1e-10:
                    worst=max(worst,norm(B)/account)
                count+=len(pairs)
            assert free==m+1 and residual<1e-10 and max(ratios)<1+1e-9
            yield *row,m,2**m,epp,eqq,count,max(ratios),residual,worst,free


def triangles():
    yield ("dim","rank","p","spread","triangle","transfer","lowcost","tailratio",
           "pairtrace","distance","error","idempotence","rightleft")
    rng=np.random.default_rng(3738)
    for d in [4,9,16,32,48]:
        for j in range(24):
            rank=max(1,d-j%5)
            spread=[0.,6.,15.,24.][j%4]
            th=Thermal(np.diag(np.round(np.linspace(0,spread,d),1)),1.)
            p=.05+.04*(j%6)
            rand=lambda m,n:rng.normal(size=(m,n))+1j*rng.normal(size=(m,n))
            A=rand(d,rank)@rand(rank,d)
            A/=norm(A)
            R=np.tril(A)
            S=A-R
            weights=lambda V:max(th.N(V,p),th.N(dag(V),p))
            ratios=[]
            transfer=[]
            tails=[]
            prices=[]
            lowerrors=[]
            planes=[]
            D=.01+.03*(j%6)
            for C,original in [(R,A),(dag(S),dag(A))]:
                ratios.append(weights(C)/th.N(original,p))
                transfer.append(th.N(dag(C),p)/th.N(C,p))
                L,s,Uh=np.linalg.svd(C,full_matrices=False)
                label=2*np.log(np.maximum(s,1e-300))[None,:]-np.log(th.g)[:,None]
                L0=L*s
                z=np.clip(label-D,0,1)
                lo=(L0*(1-10*z**3+15*z**4-6*z**5))@Uh
                if len(planes)==0:
                    pairing=np.vdot(A,np.tril(lo))
                else:
                    pairing=np.vdot(dag(A),np.tril(lo,-1))
                lowerrors.append(abs(np.vdot(C,lo)-pairing))
                tails.append(norm(C-lo)*np.exp(p*D)/th.N(C,p))
                P,w,b=th.rare(C,D)
                planes.append(P)
                prices.append(w)
            P,B=planes
            rem=(np.eye(d)-P)@A@(np.eye(d)-B)
            qA=A-rem
            diff=abs(norm(qA)**2+norm(rem)**2-norm(A)**2)
            test=norm((np.eye(d)-P)@qA@(np.eye(d)-B))
            assert max(diff,test,*lowerrors)<1e-9
            assert sum(prices)*np.exp(D)<=1+1e-10 and max(tails)<=1+1e-10
            assert max(ratios)<=np.sqrt(2)+1e-10 and max(transfer)<=1+1e-10
            yield d,rank,p,spread,max(ratios),max(transfer),max(lowerrors),max(tails),sum(prices)*np.exp(D),norm(rem),diff,test,norm(S)-norm(R)



def coherent(data):
    # Compare three computations. The expanded sum is used only for small tests.
    from itertools import combinations
    yield ("n","mixed","h","beta","m","k","h_split","words","direct","fourier",
           "parseval","power_cost","phase_sum","phase_error","nuclear","register_error","max_opnorm")
    rng=np.random.default_rng(734)
    for row,H,th,cuts,A in data:
        d=len(A)
        for m in (4,6):
            idx=rng.integers(len(cuts),size=m)
            un=[unitary(H,rng.uniform(-1,1)) for _ in range(m)]
            default=rng.integers(2,size=m)
            def step(i,x):
                a=un[i]@x@dag(un[i])
                y=selected(a,cuts[idx[i]],default[i])
                return y,a-y
            def apply(i,x,v):
                aa,bb=map(np.array,zip(*(step(i,y) for y in x)))
                return aa,np.einsum('ij,jkl->ikl',v,bb)
            def poly(vs):
                out=[np.zeros((len(vs[0]),d,d),complex)]
                out[0][0]=A
                for i,V in enumerate(vs):
                    nxt=[np.zeros_like(out[0]) for _ in range(len(out)+1)]
                    for j,a in enumerate(out):
                        b,c=apply(i,a,V)
                        nxt[j]+=b
                        nxt[j+1]+=c
                    out=nxt
                return np.array(out)
            words={():A}
            for i in range(m):
                nxt={}
                for w,a in words.items():
                    nxt[w],nxt[w+(i,)]=step(i,a)
                words=nxt
            assert len(words)==2**m
            vs=[np.linalg.qr(rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)))[0] for _ in range(m)]
            coeff=poly(vs)
            out=np.zeros_like(coeff)
            for w,x in words.items():
                v=np.eye(3)[0]
                for i in w:
                    v=vs[i]@v
                out[len(w)]+=v[:,None,None]*x
            err=norm(coeff-out)
            mass=norm(coeff)**2
            direct=[]
            p=.04
            for z in .5*np.exp(2j*np.pi*np.arange(m+1)/(m+1)):
                x=coeff[0]*0
                x[0]=A
                for i in range(m):
                    a,b=apply(i,x,vs[i])
                    x=a+z*b
                direct.append(x)
            hat=np.fft.fft(np.array(direct),axis=0)/(m+1)
            dif=norm(hat*2.**np.arange(m+1)[:,None,None,None]-coeff)
            cost=max(th.N(np.hstack(x),p) for x in direct)/th.N(A,p)
            assert max(err,dif,abs(mass-norm(A)**2))<1e-10
            e=rng.normal(size=A.shape)+1j*rng.normal(size=A.shape)
            e=e/norm(e)
            f=(np.eye(d)+np.kron(Z,np.eye(d//2)))*.5
            vals={w:np.vdot(e,f@x) for w,x in words.items()}
            phases=[np.array([[np.exp(-1j*np.angle(vals[(i,)]))]]) for i in range(m)]
            total=sum(abs(vals[(i,)]) for i in range(m))
            gap=abs(np.vdot(e,f@poly(phases)[1,0])-total)
            assert gap<1e-10
            for k,h in ((2,1),(3,1),(3,2)):
                pref=list(combinations(range(m),h))
                suff=list(combinations(range(m),k-h))
                mat=np.array([[vals.get(b+c,0.) for c in suff] for b in pref])
                u,s,vh=np.linalg.svd(mat,full_matrices=False)
                B=dag(u@vh)
                reg=[list(combinations(range(m),j if j<h else k-j)) for j in range(k+1)]
                off=np.cumsum([0]+list(map(len,reg)))
                gates=[]
                for i in range(m):
                    G=np.zeros((off[-1],off[-1]),complex)
                    for j in range(k):
                        for a,w in enumerate(reg[j]):
                            if j<h:
                                if w+(i,) not in pref and j+1==h:
                                    continue
                                if j+1==h:
                                    G[off[j+1]:off[j+2],off[j]+a]=B[:,pref.index(w+(i,))]
                                    continue
                                if w+(i,) not in reg[j+1]:
                                    continue
                                dest=w+(i,)
                            else:
                                if w[0]!=i:
                                    continue
                                dest=w[1:]
                            G[off[j+1]+reg[j+1].index(dest),off[j]+a]=1
                    gates.append(G)
                op=max(norm(V,ord=2) for V in gates)
                val=np.vdot(e,f@poly(gates)[k,-1])
                regerr=abs(val-s.sum())
                assert op<=1+1e-10 and regerr<1e-10
                yield (*row,m,k,h,len(words),err,dif,mass,cost,total,gap,s.sum(),regerr,op)


def store(name,source,save):
    fields=next(source)
    values=np.array(list(source))
    assert np.isfinite(values).all()
    file=root/"records"/(name+".csv")
    if save:
        file.parent.mkdir(parents=True,exist_ok=True)
        with file.open("w",encoding="ascii",newline="") as f:
            w=csv.writer(f,lineterminator="\n")
            w.writerow(fields)
            w.writerows([[format(v,".13g") for v in row] for row in values])
    assert file.read_text().splitlines()[0]==",".join(fields)
    np.testing.assert_allclose(values,np.loadtxt(file,delimiter=",",skiprows=1),atol=1e-7,rtol=1e-6)
    print(name,len(values),"rows",flush=True)
    for field,col in zip(fields,values.T):
        print(field,"%.7g .. %.7g"%(col.min(),col.max()))
if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--save",action="store_true")
    args=parser.parse_args()
    data=list(cases())
    for name,gen in [("individual",individual(data)),("walk",walk(data)),("trees",trees(data)),("ladder",ladder()),("compression",compression(data)),("triangles",triangles()),("coherent",coherent(data))]:
        store(name,gen,args.save)
