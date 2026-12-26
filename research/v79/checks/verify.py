"""Finite controls. Run with python -I -B to avoid import from the working directory."""
from pathlib import Path
import sys,argparse
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,dag,norm,gibbs,chain,projection,store
def settings():
    for j in range(100):
        yield j,(.115,.29,.56,.92,1.37)[j%5],(.10,.23,.49,.80,1.12)[(j//5)%5],(1.4,2.8,4.7,8.0)[j//25]
def env(h,beta,n=3):
    ops,B,fields=chain(n,2.5,h)
    H=(sum(B.values())+sum(fields)).real
    e,U=np.linalg.eigh(H)
    Om=gibbs(H,beta).real
    W=np.kron(U,U)
    w=(e[:,None]-e).ravel()
    def vec(A):
        return (U.T@A@Om@U).ravel()
    v=vec(1j*ops[0][1]).real
    p=vec(ops[0][2]).real
    x=beta*w/2
    f=np.sqrt(np.divide(w,np.tanh(x),out=np.full_like(w,2/beta),where=abs(x)>1e-11))/(2*h)
    k=w/(2*h*f)
    assert norm(v+w*p/(2*h))<1e-11
    def cut(a):
        col,err,_,_=projection(n,B,fields,range(a),beta,steps=40)
        assert err<1e-7
        return W.T@(col@dag(col)).real@W
    D=cut(2)-cut(1)
    inds=np.arange(len(w)).reshape(len(e),-1).T.ravel()
    assert norm(D-D[inds,:][:,inds])<1e-10
    return W,w,v,p,f,k,D,inds,U,Om,ops

def common(glob=False):
    # Match a single imaginary Hermitian receiver to 17 different emission times.
    yield "case h beta T step smooth low high gap min_index trace test_norm active FW_step raw_peak".split()
    for j,h,beta,T in settings():
        W,w,v,p,f,k,D,sw,*_=env(h,beta)
        # Keep both aligned pairs in the first two sites of a 3-spin chain.
        ix=[0,1,6,7]
        O=W[[8*a+b for a in ix for b in ix]]
        re=np.arange(16).reshape(4,4).T.ravel()
        assert norm(O[:,sw]-O[re])<1e-10
        lags=np.linspace(.07,.93,17)*T
        t=np.linspace(.6,1,13)*T if glob else np.array([T])
        cur=[]
        for frac in lags/T:
            src=np.exp(1j*t[:,None]*frac*w)*v
            phase=np.exp(1j*t[:,None]*(1-frac)*w)
            Y=((src@D.T)*phase)@O.T
            dY=(((src*(1j*w))@D.T-(src@D.T)*(1j*w))*phase)@O.T
            A=(dY.T@Y.conj()+Y.T@dY.conj())/len(t)
            A=1j*A.imag
            cur.append((A-A[re,:][:,re])/2)
        cur=np.array(cur)
        peak=max(abs(np.linalg.eigvalsh(cur)).sum(axis=1))
        assert peak>1e-11
        A=cur/peak
        prob=np.ones(len(A))/len(A)
        lower,upper=0.,np.inf
        def dual(M,tau):
            ev,Q=np.linalg.eigh(M)
            C=(Q*(ev/np.hypot(ev,tau)))@dag(Q)
            return abs(ev).sum(),C
        for i in range(1,101):
            tau=.04/(i**1.4)
            M=np.einsum('k,kab->ab',prob,A)
            hi,C=dual(M,tau)
            response=np.einsum('ab,kba->k',C,A).real
            low=response.min()
            z=response.argmin()
            lower=max(lower,low)
            upper=min(upper,hi)
            assert lower<=upper+1e-9 and norm(C+np.conj(C))<1e-7
            assert norm(C-C.conj()[re,:][:,re])<1e-7
            # Frank-Wolfe exact directional slope, followed by bisection.
            V=A[z]-M
            l,r=0.,1.
            for _ in range(13):
                s=(l+r)/2
                _,test=dual(M+s*V,tau)
                if np.vdot(test,V).real<0:
                    l=s
                else:
                    r=s
            prob*=1-l
            prob[z]+=l
            assert prob.min()>=0 and abs(prob.sum()-1)<1e-10
            yield j,h,beta,T,i,tau,lower*peak,upper*peak,(upper-lower)*peak,z,hi*peak,norm(C,2),sum(prob>1e-9),l,peak

def primitive():
    yield "case h beta T step t current energy defect reconstructed residual first primitive kms passivity reality projection imaginary".split()
    for j,h,beta,T in settings():
        W,w,v,p,f,k,D,sw,*_=env(h,beta)
        b=beta/2
        C=1j*(D*w-w[:,None]*D)
        C=(D@C+C@D)/2
        C/=norm(C,2)
        assert norm(C-C[sw][:,sw].conj())<1e-10
        phase=np.exp(1j*np.linspace(-T,T,100)[:,None]*w)
        Pc=p*np.exp(-b*w/2)
        s=(w[:,None]+w)/2
        diff=w[None,:]-w[:,None]
        d=np.outer(w,w)/(4*h*h)*np.cosh(b*s)-s*np.outer(f,f)*np.sinh(b*s)
        close=abs(diff)<1e-7
        assert abs(d[close]).max()<1e-9
        # Set the diagonal primitive to zero. This changes only a constant.
        kernel=-np.divide(d,diff**2,out=np.zeros_like(d),where=~close)*C
        pc=phase*Pc
        def quad(A,x=pc):
            return ((x@A.T)*x.conj()).sum(axis=1).real
        J=quad(C,phase*v)
        E=quad(s*C,phase*p*f)
        val,first,second=[quad(kernel*(1j*diff)**m) for m in range(3)]
        assert max(abs(J-E-second))<1e-8
        for i,z in enumerate(phase):
            Y=D@(p*z*f)
            X=Y*(1+np.tanh(b*w))/2+Y[sw].conj()/(2*np.cosh(b*w))
            reality=norm(X[sw].conj()-np.exp(-b*w)*X)
            pr=abs(np.vdot(Y-X,X).real)
            test=abs(np.vdot(X,w*X)-np.vdot(k*X,k*X))
            err=norm(z[sw].conj()*Pc[sw]-z*Pc)
            assert max(err,test,reality,pr)<1e-9
            yield j,h,beta,T,i+1,T*(2*i/99-1),J[i],E[i],J[i]-E[i],second[i],abs(J[i]-E[i]-second[i]),first[i],val[i],err,test,reality,pr,norm(Y-X)

def graph():
    yield "case h beta T step t min_matrix_slack max_matrix_violation scalar_violation rank bound energy signed gram".split()
    for j,h,beta,T in settings():
        W,w,v,p,f,k,D,sw,U,Om,ops=env(h,beta)
        B=U.T@(1j*ops[0][1])@U
        eng=w.reshape(8,8)
        limit=norm(B*eng,2)
        for i,t in enumerate(np.linspace(.03*T,2*T,100)):
            A=B*np.exp(1j*t*eng)
            u=t*np.array([0.,.11,.3,.35,.68,.77,.97])
            X=np.exp(1j*u[:,None]*w)*((v*np.exp(1j*(t-u[:,None])*w))@D.T)
            Y=(dag(A)@X.reshape(-1,8,8)).reshape(X.shape)
            G=X.conj()@X.T
            erg=(X.conj()*w)@X.T
            diff=erg-(Y.conj()*w)@Y.T
            e=np.linalg.eigvalsh([limit*G+diff,limit*G-diff])
            gram=norm(G-Y.conj()@Y.T)
            worst=abs(np.diag(diff)).max()-limit*abs(np.diag(G)).max()
            assert max(gram,-e.min(),worst)<1e-9
            yield j,h,beta,T,i+1,t,e.min(),max(0.,-e.min()),max(0.,worst),sum(np.linalg.eigvalsh(G)>1e-9),limit,np.trace(erg).real,np.trace(diff).real,gram

if __name__=="__main__":
    t=argparse.ArgumentParser()
    t.add_argument("--record",action="store_true")
    a=t.parse_args()
    store("primitive",primitive(),a.record)
    store("graph",graph(),a.record)
    store("pointgame",common(),a.record)
    store("pulsegame",common(True),a.record)
