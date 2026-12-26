"""Finite adversarial tests of spin contrasts, dual normalization and signed pairs."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,chain,projection,store,norm,gibbs,argparse
def hat(v):
    x=np.minimum(abs(v),4.)
    return (np.maximum(0,4-x)**3-4*np.maximum(0,2-x)**3)/32
def dhat(v):
    x=np.minimum(abs(v),4.)
    return -np.sign(v)*3*(np.maximum(0,4-x)**2-4*np.maximum(0,2-x)**2)/32
def physical():
    yield "case step h beta S nu center initial best grad move floor diagonal off unsigned signed row0 row1 row2".split()
    for k in range(100):
        n=4
        h=.11+.019*((7*k+13)%100)
        beta=.10+.011*((19*k+4)%100)
        S=.95+.24*(k%16)
        ops,J,fields=chain(n,2.5,h)
        H=sum(fields)+sum(J.values())
        vals,U=np.linalg.eigh(H.real)
        energy=S*(vals[:,None]-vals).ravel()
        a=(U.T@(1j*ops[0][1])@gibbs(H,beta)@U).real.ravel()
        assert abs(norm(a)-1)<1.e-11
        R=np.kron(U,U)
        P=[projection(n,J,fields,list(range(i)),beta,steps=28)[0].real for i in [1,2]]
        D=P[1]@P[1].T-P[0]@P[0].T
        M=D@R
        L=[]
        for i in range(1,n):
            z=np.diag(J[0,i]).real
            C=(z[:,None]-z[None,:]).ravel()
            L.append(D@(C[:,None]*R)/3.)
        L=np.array(L)
        gap=energy[:,None]-energy
        i,j=np.where((abs(gap)>=.12)&(abs(gap)<=10.)&(abs(np.outer(a,a))>1.e-14))
        B=((L.transpose(0,2,1)@M)[:,i,j]*gap[i,j])*(a[i]*a[j])
        g0=4*gap[i,j]
        L2=L.transpose(0,2,1)@L
        K0=hat(4*gap)
        gram=L2*(1+K0)
        def pair(z,detail=False):
            nu,center=z
            x=energy-nu
            y=1/(1+x*x)
            c=y[i]*y[j]
            cp=c*2*(x[i]*y[i]+x[j]*y[j])
            K=.5*(hat(g0-4*center)+hat(g0+4*center))
            kp=2*(dhat(g0+4*center)-dhat(g0-4*center))
            r=B@(c*K)
            dr=np.array([B@(cp*K),B@(c*kp)])
            X,Y=y*a,x*y*a
            xp=2*x*y*X
            yp=x*xp-X
            gx,gy=gram@X,gram@Y
            den=1.e-5+gx@X+gy@Y
            dd=2*(gx@xp+gy@yp)
            assert den.min()>9.9e-6
            lam=np.maximum(r,0)/den
            f=lam@r
            grad=2*(dr@lam)
            grad[0]-=(lam*lam)@dd
            if detail:
                dual=lam/np.sqrt(max(f,1.e-30))
                A=dual[:,None,None]*L
                ker=K0*(np.outer(X,X)+np.outer(Y,Y))
                cov=(A@ker).reshape(3,-1)@A.reshape(3,-1).T
                diag=np.trace(cov)
                assert diag<=1+1.e-9 and np.linalg.eigvalsh(cov).min()>-1.e-9
                off=cov.sum()-diag
                blind=np.sum(np.abs(cov))-diag
                return f,grad,[den.min(),diag,off,blind,sum(r),*r]
            return f,grad
        z=np.array([energy[np.argmax(abs(a))]+.35*np.sin(5*k),1.15+.07*(k%67)])
        z=max([z]+[z+[np.sin(k+.8*j)*3.,.13*j] for j in range(1,8)],key=lambda a:pair(a)[0])
        lo,hi=np.array([-40.,1.13]),np.array([40.,8.5])
        f,g=pair(z)
        for e in np.eye(2)*1.e-5:
            diff=(pair(z+e)[0]-pair(z-e)[0])/2
            assert abs(diff-g@e)<1.e-11
        initial=f
        t=.18
        for it in range(1,101):
            direction=g/max(norm(g),1.e-13)
            for _ in range(32):
                trial=np.clip(z+t*direction,lo,hi)
                f1,g1=pair(trial)
                if f1>=f+1.e-3*(g@(trial-z))-1.e-18: break
                t*=.5
            if f1<f: trial=z
            mv=norm(trial-z)
            z=trial
            f,g,extra=pair(z,True)
            t=min(.35,t*1.28)
            assert f>=initial-1.e-14
            yield [k,it,h,beta,S,*z,initial,f,norm(g),mv,*extra]
def hostile():
    yield "case step rows sites active multiplier objective best upper diagonal shared near far load norm2".split()
    for k in range(100):
        rng=np.random.default_rng(27148200+k)
        m,n=7+k%17,19+k%37
        a=rng.uniform(.1,1.,n)
        cells=rng.integers(0,m,n)
        group=np.eye(m)[cells]
        b=rng.normal(0.,1.,n)
        b/=norm(b)
        G=np.diag((b*b)@group+np.exp(-5-.04*k))
        r=group.T@(a*b)
        H=np.arange(n)
        loc=(abs(H[:,None]-H[None,:])<=1+k%5)|(cells[:,None]==cells[None,:])
        load=(loc@(a*a)).max()
        L=G.diagonal().max()
        z=p=np.zeros(m)
        upper=r@(np.maximum(r,0)/G.diagonal())
        best=0.
        for it in range(1,101):
            x=np.maximum(0,p+(r-G@p)/L)
            p=x+((it-1)/(it+2))*(x-z)
            z=x
            f=2*r@x-x@G@x
            best=max(f,best)
            scale=np.sqrt(x@G@x)
            h=x[cells]*b/max(scale,1.e-20)
            y=a*h
            C=np.outer(y,y)
            diag,joint=np.trace(C),C.sum()
            near,far=abs(C[loc]).sum(),C[~loc].sum()
            assert near<=load*(h@h)+1.e-9 and best<=upper+1.e-9
            assert joint<=near+far+1.e-8 and diag<=1.000001
            yield [k,it,m,n,(x>0).sum(),scale,f,best,upper,diag,joint,near,far,load,h@h]
def rays():
    yield "case step orders width load shared direct signed adjacent far grad unsigned residual".split()
    for k in range(100):
        rng=np.random.default_rng(823000+k)
        n=24+k%41
        freq=rng.normal(size=n)
        mag=rng.uniform(.2,1,n)
        theta=rng.uniform(-np.pi,np.pi,n)
        slope=rng.uniform(-1.,1.,n)
        y=rng.normal(size=n)
        y/=norm(y)
        idx=np.arange(n)
        width=k%6
        near=abs(idx[:,None]-idx[None,:])<=width
        B=near@(mag*mag)
        for it in range(1,101):
            c=mag*y
            shared=(c*np.cos(theta)).sum()
            d=-2*shared*c*np.sin(theta)
            theta+=d/(4*n)
            v=c*np.cos(theta)
            a=v.sum()
            assert a*a>=shared*shared-1.e-10
            C=np.outer(v,v)
            diag=np.trace(C)
            close,far=C[near].sum(),C[~near].sum()
            assert abs(a*a-close-far)<1.e-9 and abs(C[near]).sum()<=B.max()+1.e-9
            s=(it-50.5)*.06
            X=np.cos(freq*s)*np.exp(1j*slope*s)
            Y=(slope*np.cos(freq*s)+1j*freq*np.sin(freq*s))*np.exp(1j*slope*s)
            g=np.real(np.vdot(np.roll(Y,1),v*X)-np.vdot(np.roll(X,1),v*Y))
            h0=1.e-5
            def primitive(t):
                x=np.cos(freq*t)*np.exp(1j*slope*t)
                return np.real(np.vdot(np.roll(x,1),1j*v*x))
            err=abs((primitive(s+h0)-primitive(s-h0))/(2*h0)-g)
            assert err<2.e-7
            yield [k,it,n,width,B.max(),a*a,diag,g,close,far,norm(d),abs(C[~near]).sum(),err]
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    rec=p.parse_args().record
    for name,work in [("hostile",hostile),("rays",rays),("physical",physical)]:
        store(name,work(),rec)
