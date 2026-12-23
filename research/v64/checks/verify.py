"""Finite diagnostics for the thermal propagation manuscript. No asymptotic inference."""
import sys
from pathlib import Path
from fractions import Fraction as Fr
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import *

def margins():
    yield ["n","layers","v","min_join","min_location","min_positive","edge","inner","raw","cap_slack"]
    for n in range(101):
        k=n+2
        a=Fr(2,k)
        v=Fr(2,k+2)
        assert a/(1+a)==v
        B=1+v
        lam=1+3*v/4
        xi=v*v/100
        star=B/2
        assert Fr(k)*v/4==(1-v)/2
        near=[]; loc=[]; strict=[]; cap=[]
        for i in range(k):
            u=i*v/4
            tau=1-u
            m=2*(v+u-xi)
            d=tau-xi
            h=v*(1-v-2*u)+xi
            hh=max(0,v*(1-v-2*u)-v/4)+xi
            om=max(xi,d-m)
            near.extend([d-(1+h-m/2),tau-d,tau-v/4-(1+hh-m/2)])
            loc.extend([B-(1+a)*om,B-(d+a*om),m-(B+d-2),1-om,om])
            assert d-om<=m
            strict.extend([m,B-m,v-h,B-tau-m/2,2*(B-d)-m,
                h-max(0,tau-(1-v)*(B-m)-m/2),
                hh-max(0,tau-v/4-(1-v)*(B-m)-m/2)])
            cap.append(star-h-m/2)
        assert min(near+loc+strict)>0 and min(cap)>=0
        edge=B-lam
        inner=5*lam/2-1-B-star
        raw=B-star-lam/2
        assert raw==v/8 and inner==3*v/8 and edge>0
        yield [n,k,*map(float,[v,min(near),min(loc),min(strict),edge,inner,raw,min(cap)])]

def direction():
    yield ["numerator","a","v","layers","travel_margin","filter_margin","delay_margin","raw_edge_margin","min_cap"]
    for i in range(1,91):
        a=Fr(i,80)
        v=4*a/5
        b=1+v
        k=int(-(-2*(1-v)//v))
        assert 1<=k and (1-v)/(2*k)<=v/4
        move=b-(1-7*v/16)*(1+a)
        assert move==3*a/20+7*a*a/20 and move>0
        assert v<9*a/10 and b<2
        cap=[]
        for j in range(k):
            r=j*(1-v)/(2*k)
            t=1-r
            m=v+2*r
            d=t-7*v/16
            h=v/64
            delay=d-(1+h-m/2)
            verify=2*(b-d)-m
            assert d>0 and 0<m<b
            assert delay==3*v/64 and verify==15*v/8
            assert t-(1-v/16)*(b-m)-m/2<0
            cap.append(b/2-h-m/2)
        assert min(cap)>0
        yield [i,float(a),float(v),k,*map(float,[move,verify,delay,v/8,min(cap)])]

def powers():
    yield ["alpha","q_base","q_g","infimum","mesh_min_slack","strict_min_slack"]
    for i in range(1,100):
        u=Fr(i,200)
        p=1+u
        b=Fr(1,2)-u
        sig=Fr(1,2)+u
        low=u/(1-u)
        g=min(p/(2*(1-u)),(2+4*u)/(5*(1-u)))
        end=min(g,u*p/(b-u*u)) if b>u*u else g
        assert end>low
        opt=max((b-u*u)/p,b/(p+u*g))
        assert opt==b/(p+u*end)
        q=(low+end)/2
        ell=1/(1-u)
        for j in range(1,80):
            x=ell-Fr(1,2**j)
            sl=[p*x-2*q,(1+p)*x-1-5*q/2,sig*x-q,sig*(1+q)-3*q/2,1+q-x,q/u-(1+q),1-q+2*u*x]
            if min(sl)>0:
                break
        assert min(sl)>0
        m=1
        while True:
            e=(q-low)/m
            mesh=[p+u*(t-e)-b*(t/u+2*e) for t in [low+e,q]]
            if min(mesh)>0:
                break
            m*=2
            assert m<2**25
        assert e/u>2*e
        yield list(map(float,[2+u,low,g,opt,min(mesh),min(sl)]))

def logm(A):
    l,u=np.linalg.eigh(A)
    return (u*np.log(np.maximum(l,1.e-30)))@dag(u)

def sharp():
    yield ["alpha","m","unit_leak","scaled_leak","asymptote","divergence","correction","log_weight","direct_error"]
    import math
    for al in [2.15,2.5,2.85]:
        for m in [2,3,4,5,8,12,16,24,32,64,128,256,512,1024,2048]:
            x=np.arange(m+1,dtype=float)*2-m
            w=np.array([math.comb(m,i)/(2**m) for i in range(m+1)])
            g=(3.*m)**(-al)
            theta=2*g*m
            # cos(theta) = 1 - 2 sin^2(theta/2) avoids cancellation.
            leak=math.sqrt(-math.expm1(2*m*math.log1p(-2*math.sin(theta/2)**2)))
            err=abs(math.sqrt(max(0.,1-abs(w@np.exp(1j*theta*x))**2))-leak)
            assert err<1.e-8
            beta=.8
            shift=np.log(w@np.cosh(beta*g*x)**m)
            cost=m*np.log(2)+shift
            r=.06
            k=1/(.5-r)
            L=r*cost+np.log(w@np.exp(k*r*beta*g*m*x))/k
            assert abs(shift)<=2*beta*g*m**2 and abs(L-r*m*np.log(2))<3*r*beta*g*m**2
            yield [al,m,leak,leak*m**(al-1.5),2*3**(-al),cost,shift,L,err]

def test_static():
    yield ["alpha","beta","seed","tilt","DPI_slack","variational_slack","double_conjugation","Gibbs_error","projection","commutator"]
    for seed in range(3):
        rng=np.random.default_rng(seed)
        for al in [2.2,2.5,2.8]:
            n=4
            ops,J,F=chain(n,al,.4)
            F=[F[i]+.23*ops[i][1] for i in range(n)]
            J={(i,j):J[i,j]+.17*ops[i][0]@ops[j][1]/(j-i)**al for i,j in J}
            H=sum(F)+sum(J.values())
            c=rng.normal(size=n)
            A=sum(c[i]*ops[i][2] for i in range(n))/norm(c)
            for beta in [.23,1.1]:
                O=gibbs(H,beta)
                G=O@O
                U,err=projection(n,J,F,[0,1],beta,48)
                P=U@dag(U)
                d=dag(P)
                assert norm(P@P-P)<1.e-11
                R,_=projection(n,J,F,[0,1,2],beta,48)
                E=R@dag(R)
                cm=norm(E@P-P@E)
                for t in [-1.,-.07,.2,.76]:
                    D=np.diag(np.exp(np.diag(A)*t/2))
                    M=np.trace(G@D@D).real
                    S=D@G@D/M
                    T=O@D@D@O/M
                    dpi=t*np.trace(S@A).real-np.log(M)-np.trace(T@(logm(T)-logm(G))).real
                    gg=np.linalg.eigvalsh(logm(G)+t*A)
                    gap=np.log(np.sum(np.exp(gg)))+beta*np.trace(H@(S-T)).real-np.log(M)
                    di=np.linalg.inv(D)
                    err2=abs(np.trace(S@(H-(D@H@di+di@H@D)/2))-np.trace(H@(S-T)))
                    assert min(dpi,gap)>-1.e-11 and err2<1.e-11
                    yield [al,beta,seed,t,dpi,gap,err2,err,norm(d-P),cm]

def gradient():
    yield ["beta","w","seed","input_norm","output_norm","finite_difference","gradient_error","rotation_identity","window_error"]
    for beta in [.08,.5,1.]:
        for seed in range(6):
            rng=np.random.default_rng(300+seed)
            n=4
            ops,J,F=chain(n,2.5,.42)
            H=sum(F)+sum(J.values())
            H0=H-J[0,3]-J[0,2]-J[1,3]
            sx=lambda v:v.reshape(4,4,16).transpose(1,0,2).reshape(4,64)
            us=lambda v:v.reshape(4,4,16).transpose(1,0,2).reshape(16,16)
            Hr=(F[2]+F[3]+J[2,3])[:4,:4]
            L=logm(gibbs(Hr,beta)@gibbs(Hr,beta))
            def K(a):
                b=sx(a)
                return us((logm(b@dag(b))-L)@b)
            def f(a):
                return np.vdot(a,K(a)).real
            a=rng.normal(size=(16,16))+1j*rng.normal(size=(16,16))
            a=a/norm(a)
            for w in [.1,.7,2.,5.]:
                R=unitary(H0,w)
                A=R@a
                Y=dag(R)@K(A)-K(a)
                V=H-H0
                z=1j*V@a
                eps=1.e-5
                def gain(t):
                    b=unitary(V,t)@a
                    return f(R@b)-f(b)
                num=(gain(eps)-gain(-eps))/(2*eps)
                diff=abs(num-2*np.vdot(Y,z).real)
                rot=abs(np.vdot(Y,1j*H0@a).real-(np.vdot(K(A),1j*H0@A)-np.vdot(K(a),1j*H0@a)).real)
                # Common resolution on a finite spectrum, a normalized Gaussian pair.
                x=beta*np.linalg.eigvalsh(H0)
                nodes,weights=np.polynomial.hermite.hermgauss(48)
                delta=x[:,None]-x
                win=np.exp(-delta**2/4)
                phase=sum(coef*np.exp(1j*node*delta) for node,coef in zip(nodes,weights))/np.sqrt(np.pi)
                err=norm(win-phase)
                assert max(err,rot,diff)<2.e-8
                yield [beta,w,seed,norm(a),norm(A),num,diff,rot,err]

def tree():
    yield ["h","beta","shift","time","input","selected_mass","entropy_nats","event_nats","prior_error","gain","mass_error","telescope","turn_error","hot_label_mean","decomposition"]
    n=4
    for h,beta in [(.08,.05),(.37,.48),(1.3,.84)]:
        H,O,P,ops=one_chain(n,h,beta)
        for shift in range(4):
            I=np.eye(4**n)
            for t in [.01,.1,.7,2.,17.,100.]:
                U=unitary(H,t)
                for k,B in enumerate([ops[0][0],(ops[0][2]+np.eye(16))/2]):
                    v=U@B@dag(U)@O
                    v=v/norm(v)
                    errors=[]
                    def rec(l,r,b,y):
                        if r-l==1:
                            return [y],0.
                        cutat=((l+shift)//b+1)*b-shift
                        if cutat>=r:
                            return rec(l,r,b//2,y)
                        i=cutat
                        defect=P[i]@(P[r]-P[l])-(P[i]-P[l])
                        errors.append(norm(defect+P[i]@(I-P[r])-(I-P[i])@P[l]))
                        a,c=cut(y,P[i])
                        x,g=rec(l,i,b//2,a)
                        z,j=rec(i,r,b//2,c)
                        return x+z,g+j+entropy(a,H,beta)+entropy(c,H,beta)-entropy(y,H,beta)
                    arr,g=rec(0,n,n,v)
                    p=np.array([mass(y) for y in arr])
                    D=np.array([entropy(y,H,beta) for y in arr])
                    sel=np.array([.06,.77,.24,.59])
                    s=sel*p
                    pr=s/s.sum()
                    ell=-np.log(np.maximum(pr,1.e-200))
                    cost=(pr@ell)
                    gap=abs(s@ell-s.sum()*cost)
                    tot=abs(dag(p)@np.ones_like(p)-1)
                    tel=abs(g+entropy(v,H,beta)-D.sum())
                    assert max([tot,tel,gap]+errors)<2.e-10
                    # Compare the two label means from the exact Schmidt frames.
                    ev,R=np.linalg.eigh(O)
                    score=0.
                    for y,py in zip(arr,p):
                        if py<1.e-20: continue
                        for W in [y,dag(y)]:
                            _,sing,uh=np.linalg.svd(W/np.sqrt(py))
                            weights=abs(dag(R)@W@dag(uh))**2
                            score+=(weights*(np.log(np.maximum(sing**2,1.e-200))[None,:]-2*np.log(ev[:,None]))).sum()
                    assert abs(score-D.sum())<1.e-9
                    yield [h,beta,shift,t,k,s.sum(),-p@np.log(np.maximum(p,1.e-200)),cost,gap,g,tot,tel,max(errors),score,abs(score-D.sum())]

if __name__=="__main__":
    arg=argparse.ArgumentParser()
    arg.add_argument("--save",action="store_true")
    save=arg.parse_args().save
    for key,fn in (("sharp",sharp),("direction",direction),("margins",margins),("powers",powers),("static",test_static),("gradient",gradient),("tree",tree)):
        store(key,fn(),save)
