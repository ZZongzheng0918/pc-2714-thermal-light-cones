"""Finite cross-checks. No fit of exponents or uniform constants is used."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, chain, dag, norm, mass, gibbs, unitary, projection, store, argparse
from itertools import product
from math import log

def markov():
    yield "h beta cut time transport triangular invariant undressed_defect prefix_commutator gibbs_ratio diagonal_ratio comparison_slack".split()
    n=4
    for h,beta in product((.24,.91,1.65),(.27,.86,1.35)):
        ops,J,F=chain(n,2.5,h)
        H=sum(J.values())+sum(F)
        O=gibbs(H,beta)
        zz=ops[0][2]
        M=(np.eye(len(H))+zz)*.5
        eye=np.eye(H.size)
        left=lambda B: np.kron(B,np.eye(len(H)))
        projectors={}
        for cut in (1,2,3):
            Q,err,S,sep=projection(n,J,F,range(cut),beta,steps=48)
            projectors[cut]=(Q@dag(Q),err,S,sep)
        for i in (1,2):
            L,err,S,sep=projectors[i]
            P=projectors[i+1][0]
            N=S@M@np.linalg.inv(S)
            A=left(N)
            R=left(M)
            invariant=norm((eye-L)@A@L)
            raw=norm((eye-L)@R@L)
            comm=norm(P@R-R@P)
            lhs=P@A@(P-L)
            rhs=P@(eye-L)@A-P@A@(eye-P)+P@L@A@(eye-L)
            tri=norm(lhs-rhs)
            # Split versus true diagonal law for every singleton.
            s=gibbs(sep,beta)
            p0=(s@s).diagonal().real
            p=(O@O).diagonal().real
            ratio=max(np.max(p/p0),np.max(p0/p))
            W=sum(norm(v,2) for (j,k),v in J.items() if j<i<=k)
            assert ratio<=np.exp(2*beta*W)+1e-10
            c=1/norm(S@s@dag(S))
            bound=(norm(S,2)**4)*(c*c)*mass(M@s)
            assert max(tri,invariant,err)<2e-8 and raw>1e-6
            for t in (0.,.23,1.1):
                U=unitary(H,t)
                Y=O@U@ops[0][0]@dag(U)
                test=mass(N@Y)
                assert test<=bound+1.e-7 and abs(test-mass(N@O))<1.e-10
                yield h,beta,i,t,err,tri,invariant,raw,comm,test/mass(M@O),ratio,bound-test

def energy():
    yield "h beta shift time input_power leaf_power total_mass projected_drift reconstruction extremal_hit right_hit".split()
    n=4
    for h,beta in product((.32,1.28),(.19,.83,1.34)):
        ops,J,F=chain(n,2.5,h)
        H=sum(J.values())+sum(F)
        O=gibbs(H,beta)
        L=np.kron(H,np.eye(len(H)))-np.kron(np.eye(len(H)),H.T)
        P={}
        for i in range(1,n):
            Q,_,_,_=projection(n,J,F,range(i),beta,48)
            P[i]=Q@dag(Q)
        for t in (.01,.37,1.52,3.8):
            U=unitary(H,t)
            v=(U@ops[0][1]@dag(U)@O).ravel()
            for q in range(4):
                # Three physical cuts, with formal P_0 and P_4.
                leaves=[]
                def split(labels,y,g,depth):
                    if len(labels)==1:
                        leaves.append((labels[0],y,g))
                        return
                    k=next((i for i in labels if i>labels[0] and (i+q)%depth==0),None)
                    if k is None:
                        split(labels,y,g,depth//2)
                        return
                    p=P[k]
                    a=p@y
                    b=p@g+(L@p-p@L)@y
                    split([i for i in labels if i<k],a,b,depth//2)
                    split([i for i in labels if i>=k],y-a,g-b,depth//2)
                split(list(range(4)),v,L@v,4)
                g0=mass(L@v)
                g1=sum(mass(L@y) for i,y,g in leaves)
                w=sum(mass(y) for i,y,g in leaves)
                error=max(norm(g-L@y) for i,y,g in leaves)
                shift=.18
                A=unitary(H,-shift)
                left=right=0.
                for i,y,g in leaves:
                    y=A@y.reshape(H.shape)@dag(A)
                    edge=min(i,1)
                    idx=[k for k in range(16) if ((k>>(1-edge))&7) in (0,7)]
                    left+=mass(y[idx,:])
                    right+=mass(y[:,idx])
                assert len(leaves)==n and abs(w-1)<1e-10 and error<1e-10
                assert abs(g0-mass(L@(ops[0][1]@O).ravel()))<1e-10
                assert max(left,right)<=w+1e-10
                yield h,beta,q,t,g0,g1,w,abs(g0-g1),error,left,right

def walk():
    yield "m h time amplitude max_return max_other rate odd_bound derivative_error average_error".split()
    for m,h in product(range(2,9),(.18,.71,1.65)):
        ops,J,F=chain(m,2.5,h)
        H=sum(J.values())+sum(F)
        e,V=np.linalg.eigh(H)
        for t in (.012,.046,.15,.21):
            U=(V*np.exp(1j*e*t))@dag(V)
            arr=abs(U)
            ret=arr.diagonal().max()
            off=arr.copy()
            np.fill_diagonal(off,0)
            gap=-np.log(arr.max())/(m*t*t)
            assert np.allclose(U@dag(U),np.eye(len(H)),atol=2e-12)
            assert off.max()<=np.sinh(h*t)+1e-10
            assert gap>0 and arr.max()<1
            # Exact spectral quadrature of the two integrals on generator eigenvalues.
            lam=(e[:6,None]-e[None,:6]).ravel()
            nodes,weights=np.polynomial.legendre.leggauss(24)
            s=t*(nodes+1)/2
            E=np.exp(1j*s[:,None]*lam)
            lhs=(weights@E)/2-1j*t*((weights*(1-s/t))@E)*lam/2
            err=abs(lhs-1).max()
            # Zero time curvature from H^2, independent of diagonal bonds.
            var=(np.sum(abs(H)**2,axis=1)-abs(np.diag(H))**2)
            deriv=abs(var-m*h*h).max()
            assert max(err,deriv)<1.e-10
            yield m,h,t,arr.max(),ret,off.max(),gap,np.sinh(h*t),deriv,err

def first():
    yield "word_length cell_width words hit entropy loss direct hazard lower entropy_gap".split()
    for m in range(2,11):
        q=2.**(1-m)
        N=int(1/q)
        w=q*(1-q)**np.arange(N)
        p=w.sum()
        assert abs(p-(1-(1-q)**N))<1.e-11
        for f in (1,2,4,8,16):
            labels=(np.arange(N)*(m+1)+m)//f
            v=np.bincount(labels,weights=w/p)
            v=v[v>0]
            residual=np.cumsum(v[::-1])[::-1]
            h=v/residual
            g=-h*np.log(h)-(1-h)*np.log(np.maximum(1-h,1e-200))
            pi=h*np.cumprod(np.r_[1.,(1-h)[:-1]])
            direct=-v@np.log(pi)
            hazard=g@residual
            lower=log(p/(f*q))
            assert max(abs(direct-hazard),abs(pi-v).max(),abs(pi.sum()-1))<1e-10
            assert direct>=lower-1e-10
            yield m,f,N,p,-v@np.log(v),-np.log(v.max()),direct,hazard,lower,direct-lower

def permutations():
    yield "m words dimension hit orthogonality hermitian involution marker_correct trace".split()
    for m,N in ((2,2),(3,2),(4,2),(2,3),(5,1)):
        n=N*(m+1)+1
        a=np.arange(2**n)
        b=a.copy()
        label=np.full_like(a,-1)
        flips=np.zeros_like(a)
        for j in range(N):
            base=n-(j+1)*(m+1)
            pat=(a>>(base+1))&((1<<m)-1)
            hit=(label<0)&((pat==0)|(pat==(1<<m)-1))
            b[hit]^=((1<<(m+1))-1)<<base
            flips[hit]=base
            label[hit]=j
        b[label<0]^=1
        p=np.mean(label>=0)
        marker=np.all(((a^b)&-(a^b))==(1<<flips))
        assert abs(p-(1-(1-2.**(1-m))**N))<1e-13
        assert np.array_equal(b[b],a) and np.all(a!=b) and marker
        yield m,N,len(a),p,int(len(np.unique(b))==len(a)),int(np.all(label==label[b])),int(np.all(b[b]==a)),int(marker),np.mean(a==b)

def reweight():
    yield "h beta shift time orientation response guess_cost binary_cost posterior_entropy spin_entropy covered uncovered kraft".split()
    n=4
    # A finite experiment for the two changes of measure. Short windows here
    # test the identities only, not the asymptotic cutoffs of the paper.
    def ent(x):
        v=x[x>0]
        return -(v@np.log(v))
    for h,beta in product((.28,1.1),(.3,1.05)):
        ops,J,F=chain(n,2.5,h)
        H=sum(J.values())+sum(F)
        O=gibbs(H,beta)
        P={}
        for i in range(1,n):
            Q,_,_,_=projection(n,J,F,range(i),beta,48)
            P[i]=Q@dag(Q)
        word=np.arange(16)
        spins=1-2*((word[:,None]>>np.arange(3,-1,-1))&1)
        W=np.stack([((2*spins[:,i]+spins[:,(i+1)%4])/3)**2 for i in range(4)])
        for q,t in product(range(4),(.32,1.24,2.8)):
            U=unitary(H,t)
            data={}
            def split(lo,end,y,b):
                if end-lo==1:
                    data[lo]=y.reshape(H.shape)
                    return
                i=next((i for i in range(lo+1,end) if (i+q)%b==0),None)
                if i is None:
                    split(lo,end,y,b//2)
                    return
                a=P[i]@y
                split(lo,i,a,b//2)
                split(i,end,y-a,b//2)
            split(0,4,(U@ops[0][2]@dag(U)@O).ravel(),4)
            A=unitary(H,-.07)
            entries=np.array([abs(A@data[i]@dag(A))**2 for i in range(4)])
            for sign in (0,1):
                raw=entries.sum(axis=2-sign)
                a=np.sum(W*raw)
                V=W*raw/a
                prior=np.ones(16)
                pi=np.zeros_like(V)
                risk=0.
                for i in range(4):
                    # Each step sees exactly the first i spins.
                    mask=word>>(4-i)
                    for k in range(1<<i):
                        keep=mask==k
                        possible=V[i:,keep].sum()
                        if not possible:
                            continue
                        r=V[i,keep].sum()/possible
                        pi[i,keep]=prior[keep]*r
                        prior[keep]*=1-r
                        risk+=possible*ent(np.array([r,1-r]))
                posterior=ent(V.sum(axis=1))
                direct=-np.sum(V*np.log(np.maximum(pi,1.e-250)))
                S=ent(V.ravel())-posterior
                conditional=V/np.maximum(1.e-300,V.sum(axis=1)[:,None])
                chosen=conditional>=np.exp(-2*S)
                successful=raw[chosen].sum()
                uncovered=V[~chosen].sum()
                kraft=pi.sum(axis=0).max()
                assert abs(direct-risk)<2.e-10 and direct<=posterior+1.e-10
                assert kraft<1+1.e-11 and uncovered<=.5+1.e-10
                assert successful>=a/2-1.e-10 and (chosen.sum(axis=1)<=np.exp(2*S)+1.e-8).all()
                assert a*a<=np.sum(raw*W**2)+1.e-10
                yield h,beta,q,t,sign,a,direct,risk,posterior,S,successful,uncovered,kraft

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--save",action="store_true")
    save=parser.parse_args().save
    for name,test in (("cuts",markov),("energy",energy),("strings",walk),("hazard",first),("permutations",permutations),("tilt",reweight)):
        store(name,test(),save)
