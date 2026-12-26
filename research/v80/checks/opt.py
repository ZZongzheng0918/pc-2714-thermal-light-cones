"""Ordered prefixes and exact frequency masking. No light-cone inference."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, norm, dag, projection, chain, gibbs, store, argparse

def strips():
    yield "case d gap0 cap step primal dual gap abel_error variation reverse polynomial max_prefix".split()
    for k in range(100):
        rng=np.random.default_rng(1200+k)
        d=8*2**(k%5)
        n=4*d
        D=d+int(rng.integers(0,3*d))+2**int(np.ceil(np.log2(4*np.sqrt(d))))
        u=np.arange(1,n+1)
        v=np.arange(1,d+1)
        sigma=np.sign(rng.standard_normal(n)+[0,.5,1,4][k//5%4])
        if k%7==0: sigma[n//4:]*=-1
        K=(D+u[:,None]+v-2.)**(-2.5)
        target=d*(sigma@K)
        # Finite Abel identity: collapse all tails at the last row/column.
        Delta=np.diff(np.diff(np.pad(K,((0,1),(0,1))),axis=0),axis=1)
        weight=d*u[:,None]*np.sqrt(v)*Delta
        assert weight.min()>=-1e-14 and weight.sum()<3
        A=sigma.cumsum()/u
        C=np.tril(np.ones((d,d)))/np.sqrt(v[:,None])
        cap=.025+.75*((k*37)%101)/100
        order=min(d,1+int(np.ceil(np.log2(1+np.log2(d)))))
        Q=np.linalg.qr(np.polynomial.legendre.legvander(np.linspace(-1,1,d),order-1))[0]
        poly=norm(target-Q@(Q.T@target))
        target0=target/norm(target)
        lip=norm(C,2)**2
        x=np.zeros(d)
        y=x.copy()
        best=0.
        upper=.5
        for step in range(1,101):
            z=y+C@(target0-C.T@y)/lip
            xx=np.sign(z)*np.maximum(0,np.abs(z)-cap/lip)
            y=xx+(step-1)/(step+2)*(xx-x)
            x=xx
            raw=target0-C.T@x
            upper=min(upper,float(.5*raw@raw+cap*abs(x).sum()))
            b=raw/max(1,norm(raw),abs(C@raw).max()/cap)
            c=np.diff(np.r_[0,np.clip(C@raw,-cap,cap)*np.sqrt(v)])
            c/=max(1,norm(c))
            value=lambda t:target0@t-.5*t@t
            if value(c)>value(b): b=c
            best=max(best,float(value(b)))
            B=C@b
            ab=A[:,None]*B
            mixed=(weight*ab).sum()
            variation=(weight*np.maximum(ab,0)**2).sum()
            err=abs(mixed-target@b)
            rev=(weight*np.maximum(-ab,0)**2).sum()
            assert err<1e-11 and best<=upper+1e-11 and abs(B).max()<=cap+1e-10
            assert max(0,mixed)**2<=weight.sum()*variation+1e-11
            assert max(0,-mixed)**2<=weight.sum()*rev+1e-11
            yield k,d,D,cap,step,best,upper,upper-best,err,variation,rev,poly,abs(B).max()

def gram():
    yield "case n h beta step spacing offdiag gain_cross total gain_plus scalar positive_lower mixed_slack window_norm".split()
    for k in range(100):
        h=.15+1.9*((13*k+3)%101)/100
        beta=.07+1.2*k/100
        n=3+k%2
        ops,J,fields=chain(n,2.5,h)
        H=sum(J.values())+sum(fields)
        U1=projection(n,J,fields,[0],beta,steps=24)[0]
        U2=projection(n,J,fields,[0,1],beta,steps=24)[0]
        D=U2@dag(U2)-U1@dag(U1)
        eig,R=np.linalg.eigh(H)
        gap=(eig[:,None]-eig).ravel()
        S=.7+k%6
        W=S*gap
        start=(dag(R)@(1j*ops[0][1])@gibbs(H,beta)@R).ravel().real
        rot=np.kron(R,R.conj())
        x=W[None,:]-W[:,None]
        kernel=np.clip(1-abs(x),0,1)*np.exp((.43+.02*(k%20))*1j*x)
        B=J[0,n-1]
        C=np.kron(B,np.eye(len(B)))-np.kron(np.eye(len(B)),B.T)
        L=D@rot
        M=1j*D@C@rot
        gramL=(dag(L)@L)*kernel
        gramM=(dag(M)@M)*kernel
        gramLM=(dag(L)@M)*kernel
        mid=W[np.argmax(abs(start))]
        for step in range(1,101):
            sep=.1+.04*step
            nu=mid+sep*np.arange(-2,3)
            t=W[:,None]-nu
            A=start[:,None]*np.maximum(0,1-t*t)**2
            G,U,V=[dag(A)@g@A for g in (gramL,gramM,gramLM)]
            Jm=.5*(V+dag(V))
            other=lambda g:norm(g-np.diag(np.diag(g)))
            off=max(other(g) for g in (G,U,V))
            a=np.maximum(0,np.diag(G).real)
            j=np.maximum(0,np.diag(Jm).real)
            scale=np.divide(j,a,out=np.zeros_like(a),where=a>1e-24)
            scalar=j@scale
            slack=.5*(G*scale+scale[:,None]*G)-Jm
            neg=max(0,-np.linalg.eigvalsh(slack)[0])
            _,P=np.linalg.eigh(Jm)
            c=np.maximum(0,np.diag(dag(P)@G@P).real)
            b=np.maximum(0,np.diag(dag(P)@Jm@P).real)
            lower=np.divide(b*b,c,out=np.zeros_like(c),where=c>1e-17).sum()
            total=np.trace(U).real
            if sep>3:
                assert off<1e-12 and neg<1e-12 and lower<=scalar+1e-10
            assert max(scalar,lower)<total+1e-10
            yield k,n,h,beta,step,sep,off,other(Jm),total,j.sum(),scalar,lower,neg,norm(A)

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--record",action="store_true")
    flag=ap.parse_args().record
    store("strips",strips(),flag)
    store("gram",gram(),flag)
