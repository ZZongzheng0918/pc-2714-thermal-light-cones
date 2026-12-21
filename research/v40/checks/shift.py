"""Shifted Parseval on nonnested projections and an exactly directed example."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, dag, norm, store, argparse

def parseval():
    yield "n shift samples edge_parseval window_charge ratio selection_error".split()
    rng=np.random.default_rng(41110)
    for n in (6,9,14,19):
        for j in range(30):
            g=int(rng.integers(1,2*n))
            d=g if j%2==0 else -g
            def unit():
                return np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
            eye=np.eye(n)
            U=unit()
            x=unit()[:,0]
            y=U@x
            cuts=[u[:,:k]@dag(u[:,:k]) for k,u in enumerate([unit() for _ in range(n)])]+[eye]
            P=lambda c: cuts[min(n,max(0,c))]
            layers=np.diff(cuts,axis=0)
            ix=np.arange(-2*g-1,n+2*g+1)
            z=np.stack([U@(P(i)@x)-P(i+d)@y for i in ix])
            # A half-cell shift avoids dividing by zero. The grid resolves the finite polynomial.
            count=4*(len(ix)+1)
            q=2*np.pi*(np.arange(count)+.5)/count
            coeff=np.exp(1j*np.outer(q,np.arange(n)))
            a=(coeff@(layers@x))@U.T
            b=(coeff@(layers@y))*np.exp(-1j*d*q[:,None])
            dual=np.mean(np.sum(abs(a-b)**2,axis=1)/abs(np.expm1(1j*q))**2)
            e=abs(dual-norm(z)**2)
            k=np.stack([(P(i+g)-P(i))@x for i in ix])
            w=norm(k)**2
            residual=sum(np.vdot(x,(eye-P(i+g))@P(i)@x).real for i in ix)
            e2=abs(w-g-2*residual)
            u=np.stack([U@(P(i+g)-P(i))@x-(P(i+d+g)-P(i+d))@y for i in ix])
            probs=np.sum(abs(k)**2,axis=1)
            err=np.sum(abs(u)**2,axis=1)
            good=probs>1e-10
            ratio=min(err[good]/probs[good])
            e3=max(0.,sum(err)-4*norm(z)**2,ratio*sum(probs[good])-sum(err))
            assert max(e,e2,e3)<2e-10
            yield n,d,count,e,e2,ratio,e3

def translation():
    yield "n width travel cells shift_error exit_deficit speed_error".split()
    # A cyclic shift in abstract cut coordinates. No translated vector meets the wrap.
    rng=np.random.default_rng(40271)
    for n in (90,128,192):
        for width in (2,3,6,9):
            for travel in (5,9,12,17,21):
                x=np.zeros(n,complex)
                x[26:n-26]=rng.normal(size=n-52)+1j*rng.normal(size=n-52)
                x/=norm(x)
                P=lambda i,z: z*(np.arange(n)<i)
                U=lambda z: np.roll(z,travel)
                y=U(x)
                a=0.
                b=0.
                for i in range(-travel,n+1):
                    a+=norm(U(P(i,x))-P(i+travel,y))**2
                    b+=norm(U(P(i,x))-P(i,y))**2
                i=n//2
                z=P(i+width,x)-P(i,x)
                z/=norm(z)
                e=norm(U(z)-P(i+travel+width,U(z))+P(i+travel,U(z)))
                assert max(a,e,abs(b-travel))<1e-11
                yield n,width,travel,n+travel+1,a,e,abs(b-travel)

def transmitted():
    # Select overlapping linear combinations by the full Gram matrix,
    # then compute the least transmission on their span by a second SVD.
    yield "p dimension perturbation gram_error inverse_condition individual span gap_bound deficit sv_error".split()
    rng=np.random.default_rng(32670)
    for p in (2,3,5,8,12):
        n=8*p
        for j in range(16):
            e=.001*(j+1)
            def columns():
                return rng.normal(size=(n,p))+1j*rng.normal(size=(n,p))
            src=np.eye(n)[:,p:2*p]+e*columns()/np.sqrt(n)
            src/=norm(src,axis=0)
            U=np.roll(np.eye(n),4*p,axis=0)
            u=np.linalg.qr(np.eye(n)[:,:3*p]+e*np.tile(columns(),(1,3))/np.sqrt(n))[0]
            v=np.linalg.qr(np.eye(n)[:,:4*p]+e*np.tile(columns(),(1,4))/np.sqrt(n))[0]
            P=u@dag(u)
            B=v@dag(v)
            V=P@src
            G=dag(V)@V
            low=np.linalg.eigvalsh(G)[0]
            gram=norm(G-np.eye(p),2)
            individual=max(norm(B@U@V,axis=0))
            basis=np.linalg.qr(V)[0]
            span=norm(B@U@basis,2)
            bound=individual*np.sqrt(p/low)
            least=np.linalg.svd((np.eye(n)-B)@U@basis,compute_uv=False)[-1]
            sv=np.linalg.svd((np.eye(n)-B)@U@P,compute_uv=False)[p-1]
            err=abs(least**2+span**2-1)
            assert low>.5 and span<=bound+1e-12 and sv>=least-1e-12 and err<1e-11
            yield p,n,e,gram,low,individual,span,bound,1-least,err

def profile():
    """Analytic translation model. The two frequency intervals are disjoint."""
    import math
    yield "order s u band_separation mass_error gain gain_error current_error derivative_error boundary_error".split()
    half=3/8
    center=5/8
    # Integral via the sine integral series and integration by parts.
    si=sum((-1)**k/((2*k+1)*math.factorial(2*k+1)) for k in range(17))
    expected=2*(si-2*np.sin(.5)**2)/np.pi
    for order in (10,12,16,20,24,32):
        x,w=np.polynomial.legendre.leggauss(order)
        gain=.5*np.sum(w*np.sinc(x/(2*np.pi))**2)/np.pi
        a=center+half*np.concatenate(((x-1)/2,(x+1)/2))
        b=-a[::-1]
        wt=half*np.tile(w,2)/2
        f=np.maximum(0.,1-np.abs(a-center)/half)
        m2=wt@(f*f)/2
        mass=max(abs(wt@f/2-3/16),abs(m2-1/8))
        wa=wt*f/np.sqrt(m2)
        wb=wa[::-1]
        delta=a[:,None]-b[None,:]
        # Integral on the positive half-line with a decaying exponential,
        # followed by the zero-damping limit away from the diagonal.
        block=1j*np.outer(wa,wb)/(4*np.pi*delta)
        current=(-1j*delta)*block
        def value(M,s,u):
            return np.exp(-1j*s*a)@M@np.exp(1j*u*b)
        def boundary(s,sign):
            return half*np.exp(1j*sign*center*s)*np.sinc(half*s/(2*np.pi))**2/(2*np.sqrt(np.pi*m2))
        for k in range(12):
            s=(k-5)*1.2
            u=(k-4)*(-.61)
            eps=2e-4
            def F(h):
                return value(block,s+h,u+h)
            deriv=(F(-2*eps)-8*F(-eps)+8*F(eps)-F(2*eps))/(12*eps)
            cross=value(current,s,u)
            closed=boundary(s,1).conjugate()*boundary(u,-1)
            ce=abs(value(current,0,0)-9/(32*np.pi))
            de=abs(cross-deriv)
            be=abs(cross-closed)
            assert delta.min()>.5 and gain>35/(36*np.pi)>.30
            assert ce<1e-13 and de<1e-10 and be<1e-13 and mass<1e-13 and abs(gain-expected)<1e-13
            yield order,s,u,delta.min(),mass,gain,abs(gain-expected),ce,de,be

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    a=p.parse_args()
    store("parseval",parseval(),a.save)
    store("translation",translation(),a.save)
    store("transmitted",transmitted(),a.save)
    store("profile",profile(),a.save)
