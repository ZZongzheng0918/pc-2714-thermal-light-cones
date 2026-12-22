"""Small finite tests for note 50. These do not extrapolate a propagation speed."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse,chain,gibbs,I,X,Y,Z,tensor
from gibbs import setup
from numpy.polynomial.legendre import leggauss

def close(x,y=0,tol=3e-9):
    err=float(np.max(np.abs(x-y)))
    assert np.isfinite(err) and err<tol,err
    return err

def herm(x):
    return (x+dag(x))*.5

def spin(n,h,beta):
    raw,w,tau,proj,frame,ops=setup(n,h,beta)
    _,bonds,fields=chain(n,2.5,h)
    E,U=np.linalg.eigh(sum(bonds.values())+sum(fields))
    R=np.kron(U,U.conj())
    size=len(E)**2
    A=sum(np.eye(size)-frame(k)@dag(frame(k)) for k in range(1,n))
    x=dag(R)@raw.ravel()
    A=herm(dag(R)@A@R)
    l=(E[:,None]-E).ravel()
    J=1j*(l[None,:]-l[:,None])*A
    close(A.imag)
    close(J.real)
    close(A@(dag(R)@w.ravel()))
    close(x.real)
    return l,A,x,J

def random_herm(rng,n):
    B=herm(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))
    return B/norm(B,2)

def moments(D,x,u,m):
    y=x.copy()
    for _ in range(m):
        y=x+u*D@y
    return y

def resolvent():
    yield "dimension","children","degree","u","residual","expansion","cancellation","defect","energy"
    rng=np.random.default_rng(271450)
    for n in [3,6,11]:
        x=rng.normal(size=n)+1j*rng.normal(size=n)
        x/=norm(x)
        for count in (2,5,9):
            kids=[.33*random_herm(rng,n) for _ in range(count)]
            C=sum(kids)/count
            for m in [2,5,9]:
                for u in (.11,.33,.71):
                    p=moments(C,x,u,m)
                    I=np.eye(n)
                    gain=lambda D,y:(2*np.vdot(x,y)-np.vdot(y,(I-u*D)@y)).real
                    residual=expansion=defect=energy=0.
                    for D in kids:
                        q=moments(D,x,u,m)
                        e=q-p
                        r=x-(I-u*D)@q
                        t=x-(I-u*C)@p
                        residual=max(residual,close(r,np.linalg.matrix_power(u*D,m+1)@x))
                        expansion=max(expansion,close(gain(D,q)-gain(D,p),
                            np.vdot(e,(I-u*D)@e).real+2*np.vdot(r,e).real))
                        defect=max(defect,close((I-u*D)@e,u*(D-C)@p+t-r))
                        energy+=norm(e)**2/count
                    cancel=close(sum(gain(D,p) for D in kids)/count,gain(C,p))
                    yield n,count,m,u,residual,expansion,cancel,defect,energy

def hidden():
    yield "a","d","first","second","mass","scaled_defect"
    x=np.array([1.,0.])
    for a in (.12,.27,.49):
        for d in (.06,.14,.29,.43):
            C=a*X
            D=np.diag([0.,d])
            kids=[C+D,C-D]
            e=max(close((k-C)@x) for k in kids)
            error=sum(norm((k-C)@C@x)**2 for k in kids)/2
            close(error,(a*d)**2)
            assert error>0
            close(sum(kids)/2,C)
            v=np.array([1.,1.])/np.sqrt(2)
            yield a,d,e,error,abs(np.vdot(v,x))**2,close(norm((kids[0]-C)@v),d/np.sqrt(2))

def phases():
    yield "sites","field","sign","theta","steps","shell","twist","linear_error","taylor_slack","drift","filter_mass"
    for n in (2,3,4):
        for h,beta in ((.59,.44),(.97,1.36)):
            l,A,x,_=spin(n,h,beta)
            a,S=np.linalg.eigh(A)
            f=a[:,None]-a
            x=x*np.exp(.43j*l)
            for sign in (-1,1):
                V=dag(S)@(np.exp(sign*1j*l)[:,None]*S)
                Y=dag(S)@x
                # Smooth shells on differences, checked by summing positive and negative parts.
                amp=lambda t:np.exp(-t**2)
                mask=(abs(f)>1e-10)
                summ=np.zeros_like(f)
                for j in range(-44,20):
                    summ+=amp(f/2**(j+1))-amp(f/2**j)
                shell=close((f*summ)[mask],f[mask])
                for theta in [2e-4,-.028,.17]:
                    phase=np.exp(-1j*theta*a)
                    U=phase[:,None]*V*phase.conj()
                    for t in (1,2,4,9):
                        T=np.linalg.matrix_power(V,t)
                        K=np.linalg.matrix_power(U,t)
                        tw=close(K,phase[:,None]*T*phase.conj())
                        lin=norm((K-T+1j*theta*f*T)@Y)
                        slack=.5*theta**2*norm(f*f*T)-lin
                        assert slack>-1e-9
                        W=herm(dag(T)@(f*T)/t)
                        dx,Q=np.linalg.eigh(W)
                        a0=max(dx)
                        scale=max(.1,norm(W,2))
                        coeff=(1-((dx-a0)/(2*scale))**2)**6
                        z=Q@(coeff*(dag(Q)@Y))
                        # Direct recomputation via the polynomial without diagonalization.
                        P=np.eye(len(a))-(W-a0*np.eye(len(a)))@(W-a0*np.eye(len(a)))/(4*scale**2)
                        close(z,np.linalg.matrix_power(P,6)@Y,1e-8)
                        drift=close(norm((W-a0*np.eye(len(a)))@z),norm(((f-a0*t)*T)@z)/t)
                        yield n,h,sign,theta,t,shell,tw,lin,slack,drift,norm(z)**2

def cohere():
    yield "spin","speed","fraction","angle","generator","initial","variance","deviation","ratio"
    for j in (3,7,16,36):
        m=np.arange(-j,j+1,dtype=float)
        raise1=np.diag(np.sqrt(j*(j+1)-m[:-1]*(m[:-1]+1)),-1)
        x=(raise1+raise1.T)*.5
        y=(raise1-raise1.T)/(2j)
        z=np.diag(m)
        start=np.eye(len(m))[:,0]
        e,Q=np.linalg.eigh(x)
        rotate=lambda a:(Q*np.exp(-1j*a*e))@dag(Q)
        psi=rotate(np.pi/2)@start
        init=close(y@psi,j*psi)
        for u in [1.,4.,13.]:
            for fraction in [.1,.5,1.]:
                t=fraction*j**.75/u
                theta=t*u/j
                V=rotate(theta)
                move=dag(V)@z@V-z
                gen=close(move,(np.cos(theta)-1)*z+np.sin(theta)*y)
                var=close(norm((z-j*np.sin(theta)*np.eye(len(m)))@V@psi)**2,
                          j*np.cos(theta)**2/2)
                err=norm(move@psi-t*u*psi)
                dev=close(err**2,j/2*(1-np.cos(theta))**2+j**2*(np.sin(theta)-theta)**2)
                yield j,u,fraction,theta,gen,init,var,dev,err/(t*u)

def history():
    # At each time use none, either, or both in either order.
    yield ("dimension","steps","noise","trial","schedules","commutator","defect",
           "forward","backward","pair_gap","plain_loss","worst_loss","contract","duality")
    rng=np.random.default_rng(27145011)
    for n in (4,7):
        def unit():
            x=rng.normal(size=n)+1j*rng.normal(size=n)
            return x/norm(x)
        for count in (1,2,3):
            for eps in (.0001,.004,.03):
                for trial in (1,2):
                    M=random_herm(rng,n)
                    d,Q=np.linalg.eigh(M)
                    U=(Q*np.exp(.7j*d))@dag(Q)
                    r=unit()
                    start=r.copy()
                    physical=r+.31*unit()
                    physical/=norm(physical)
                    cost=0.
                    hist=np.eye(n)[None,:,:].astype(complex)
                    comm=0.
                    for step in range(count+1):
                        if step:
                            hist=U@hist
                            new=U@r+eps*unit()
                            cost+=norm(new-U@r)
                            r=new
                        proj=[]
                        for jj in range(2):
                            a=unit()
                            a-=r*np.vdot(r,a)/norm(r)**2
                            a=a/norm(a)+eps*r
                            a=a/norm(a)
                            P=np.eye(n)-np.outer(a,a.conj())
                            close(P@P,P)
                            cost+=norm(P@r-r)
                            proj.append(P)
                        P,R=proj
                        comm=max(comm,norm(P@R-R@P))
                        hist=np.concatenate((hist,P@hist,R@hist,(P@R)@hist,(R@P)@hist))
                    assert comm>1e-3 and len(hist)==5**(count+1)
                    out=hist@start
                    rev=hist.conj().transpose(0,2,1)@r
                    fw=max(norm(out-r,axis=1))
                    bw=max(norm(rev-start,axis=1))
                    assert 0<fw<=cost+1e-10 and 0<bw<=cost+1e-10
                    dual=close((hist@physical)@r.conj(),rev.conj()@physical)
                    small=min(norm(hist@physical,axis=1))
                    gap=norm(r)*small+cost-abs(np.vdot(start,physical))
                    loss=1-min(norm(out,axis=1)**2)
                    ref=1-norm(out[0])**2
                    ctr=1-max(norm(out,axis=1)**2)
                    assert gap>=-1e-10 and 0<loss<=4*cost+1e-10
                    assert abs(ctr)<1e-10 and abs(ref)<1e-10
                    yield n,count,eps,trial,len(hist),comm,cost,fw,bw,gap,ref,loss,ctr,dual

def cycle():
    yield ("n","range","speed","group_error","generator_norm","fourier_cost","mass",
           "evolution_error","cut_ratio","survival","steps","prefix_ratio","sign")
    rng=np.random.default_rng(27145013)
    for n in (128,256,512,1024):
        size=16*n
        j=np.arange(size)
        signed=(j+8*n)%size-8*n
        dist=abs(signed)
        pos=np.clip(dist-n,0,n)
        angle=2*np.pi*j/size
        fft=lambda y:np.fft.fft(y,norm="ortho")
        inv=lambda y:np.fft.ifft(y,norm="ortho")
        R=int(np.log(n))
        odd=np.arange(1,R+1,2)
        coef=(-1.)**((odd-1)//2)/(odd**2*np.log(np.e+odd))
        speed=sum(1/(odd*np.log(np.e+odd)))
        G=coef@np.cos(odd[:,None]*angle)
        velocity=close(speed,sum(odd*coef*np.sin(odd*np.pi/2)))
        assert max(abs(G))<1.1
        phase=np.exp(1j*G)
        for sign in (-1,1):
            # The two carriers and their real combinations.
            carrier=np.array([1,1j,-1,-1j])[j%4]
            def bump(a):
                z=1-(8*a/n)**2
                return np.exp(1.-1./np.maximum(z,1e-6))
            def pulse(time):
                y=bump(signed-speed*time)*carrier
                return y+sign*bump(signed+speed*time)*carrier.conj()
            c=norm(pulse(0))
            source=pulse(0)/c
            assert norm(pos*source)<1e-12
            xhat=fft(source)
            cost=norm(xhat,4/3)
            t0=3*n/speed
            out=inv(np.exp(1j*t0*G)*xhat)
            mass=np.dot(pos,abs(out)**2)/n
            err=norm(out-pulse(t0)/c)
            close(norm(fft(out),4/3),cost)
            cut=max(norm(fft((dist<n+a)*out),4/3)/cost for a in (1,n//2,n))
            begin=int(np.ceil(1.25*n/speed))
            end=int(np.floor(1.75*n/speed))
            y=inv(np.exp(1j*begin*G)*xhat)
            for step in range(begin,end+1):
                if step>begin:
                    y=inv(phase*fft(y))
                low=int(np.floor(step*speed-n-n/6))
                high=int(np.ceil(step*speed-n+n/6))
                assert 1<=low<high<=n
                y*=((dist>=n+low)&(dist<n+high))
            success=norm(y)**2
            assert 0<success<=1+1e-9
            f=rng.normal(size=size)+1j*rng.normal(size=size)
            f[n:]=0
            h=f*(j<n//3)
            ratio=norm(fft(h),4)/norm(fft(f),4)
            assert ratio<=np.sqrt(2.)+1e-12
            yield n,R,speed,velocity,max(abs(G)),cost,mass,err,cut,success,end-begin+1,ratio,sign

def jumps():
    yield ("field","temperature_inverse","shift","count","reverse","commutator",
           "norm_loss","energy_change","identity","rejection","budget","slack","drift","max_gain","min_margin")
    for h,beta in ((.46,.7),(.88,1.25)):
        V,_,tau,_,frame,_=setup(3,h,beta)
        P=[frame(k)@dag(frame(k)) for k in (1,2)]
        Q=[np.eye(64)-R for R in P]
        A=Q[0]+Q[1]
        comm=norm(P[0]@P[1]-P[1]@P[0],2)
        assert comm>1e-8
        value=lambda y:np.vdot(y,A@y).real
        for shift in (.19,1.12):
            for count in (1,4,9):
                for rev in (0,1):
                    tests=[Q[0],P[1]][::1-2*rev]
                    R=tests[0]
                    gain0,Q0=np.linalg.eigh(herm(R@A@R-A))
                    v=Q0[:,-1]
                    positive=gain0[-1]
                    margin=2*comm*norm(v-R@v)-positive
                    assert positive>1e-9 and margin>0
                    y=tau(shift,V).ravel()
                    start=value(y)
                    change=drift=lost=err=absolute=0.
                    for k in range(count):
                        tmp=tau(1,y.reshape(8,8)).ravel()
                        drift+=value(tmp)-value(y)
                        y=tmp
                        for R in tests:
                            dest=R@y
                            e=y-dest
                            gain=value(dest)-value(y)
                            change+=gain
                            lost+=norm(e)**2
                            err=max(err,close(gain,-value(e)-2*np.vdot(e,A@dest).real))
                            absolute+=2*comm*norm(y)*norm(e)
                            assert gain<=2*comm*norm(y)*norm(e)+1e-9
                            y=dest
                    rejection=close(1-norm(y)**2,lost)
                    err=max(err,close(value(y)-start,drift+change))
                    upper=2*comm*np.sqrt(2*count*lost)
                    assert upper>=absolute-1e-9 and upper-change>=-1e-9
                    yield h,beta,shift,count,rev,comm,lost,change,err,rejection,upper,upper-change,drift,positive,margin

def law():
    yield "sites","time","width","shift","mass","fourier","parseval","tv_l1","tv_bound","wrong_order"
    p,k=leggauss(28)
    def raw(d):
        return np.maximum(0.,1-d*d)**5*(1+.31*d)
    factor=np.sqrt(k@(raw(p)**2))
    chi=lambda d:raw(d)/factor
    dx=.016
    ds=np.arange(-12,12,dx)
    for n in [2,3]:
        l,A,x,_=spin(n,.81,1.11)
        a,S=np.linalg.eigh(A)
        for t in [-.69,.13,1.26]:
            U=dag(S)@(np.exp(1j*l*t)[:,None]*S)
            for width in [.47,1.13]:
                v,Q=np.linalg.eigh(herm(dag(U)@(a[:,None]*U)-np.diag(a)))
                freq=np.array([-3.1,-.9,.37,1.5,3.7])
                chi0=np.exp(-1j*freq[:,None]*p)@(k*chi(p))
                phase=np.exp(1j*np.outer(freq,a/width))
                for shift in [0.,.71]:
                    X0=dag(S)@(np.exp(1j*l*shift)*x)
                    target=chi0[:,None]*phase.conj()*((phase*X0)@U.T)
                    reverse=chi0[:,None]*phase*((phase.conj()*X0)@U.T)
                    # Direct position measurement, one output spectral component at a time.
                    wave=np.zeros((len(ds),len(a)),complex)
                    for j,d0 in enumerate(a):
                        active=np.abs(U[j]*X0)>1e-15
                        wave[:,j]=chi(ds[:,None]+(a[active]-d0)/width)@(U[j,active]*X0[active])
                    compare=(chi(ds[:,None]-v/width)*(dag(Q)@X0))@(U@Q).T
                    left=norm(wave,axis=1)**2
                    right=norm(compare,axis=1)**2
                    mass=max(close(dx*left.sum(),1,3e-8),close(dx*right.sum(),1,3e-8))
                    ft=dx*(np.exp(-1j*freq[:,None]*ds)@wave)
                    error=close(ft,target,3e-8)
                    wrong=norm(reverse-ft)
                    assert wrong>1e-4
                    tv=sum(abs(left-right))*dx
                    gap=2*np.sqrt(dx)*norm(wave-compare)-tv
                    assert gap>=-1e-8
                    dual=np.fft.fft(wave-compare,axis=0,norm="ortho")
                    parseval=close(dx*norm(dual)**2,dx*norm(wave-compare)**2)
                    yield n,t,width,shift,mass,error,parseval,tv,gap,wrong

def signed():
    yield "sites","field","time","ratio","scale","positive","weight","shift","derivative","cross","boundary","margin"
    rng=np.random.default_rng(4950)
    for n in (2,3):
        for h in (.43,1.07):
            l,A,x,_=spin(n,h,.81)
            delta=l[None,:]-l[:,None]
            assert np.ptp(delta)>1 and norm(A*delta)>.1
            for T in [.6,1.7]:
                for ratio in (2,4,11):
                    S=T/ratio
                    # Gaussian time smoothing in a diagnostic independent of filter choice.
                    def smooth(t):
                        D=random_herm(rng,len(l)).real
                        Z=D*np.exp(-.5*(delta*t)**2)
                        return Z,Z*(-2j*np.sin(.5*t*delta))
                    zS,dS=smooth(S)
                    zT,dT=smooth(T)
                    D=lambda t:A*np.expm1(1j*t*delta)/t
                    V=D(T)
                    mean=sum(D(S)*np.exp(1j*j*S*delta) for j in range(ratio))/ratio
                    wt=close(V,mean)
                    for scale in (4.,11.,72.):
                        O=np.outer(x,x.conj())*np.exp(-scale*abs(delta))
                        pair=lambda a,b:np.trace(O@dag(a)@b)
                        sft=lambda R,t:R*np.exp(1j*t*delta)
                        # Parallelogram including the shifted Cauchy density.
                        w=close(pair(D(S),D(S))+pair(sft(D(S),S),sft(D(S),S)),
                                2*pair(D(2*S),D(2*S))+2*pair(D(S)-D(2*S),D(S)-D(2*S)))
                        derivative=norm(dT*delta,2)*T
                        assert 1e-6<derivative<=2*np.sqrt(2/np.pi)+1e-8
                        cross=pair(dS,dT).real
                        margin=2*S/T+4*S/scale-abs(cross)
                        assert margin>=-1e-9 and abs(cross)>1e-13
                        boundary=close(dS,sft(zS,-S/2)-sft(zS,S/2))
                        identity=close(pair(dS+dT,dS+dT).real,
                                       pair(dS,dS).real+pair(dT,dT).real+2*cross)
                        yield n,h,T,ratio,scale,identity,wt,w,derivative,cross,boundary,margin

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--save",action="store_true")
    args=parser.parse_args()
    for f in (resolvent,hidden,phases,cohere,law,signed,history,cycle,jumps):
        store(f.__name__,f(),args.save)
