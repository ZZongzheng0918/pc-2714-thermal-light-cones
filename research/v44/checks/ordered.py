from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse,chain,unitary,gibbs,I,X,Y,Z,tensor

"""Finite versions of the causal factorization and the disk argument."""
from itertools import combinations
from math import factorial

def random_matrix(rng,r,c):
    return (rng.normal(size=(r,c))+1j*rng.normal(size=(r,c)))/np.sqrt(2*c)

def products():
    yield "seed times count order mass ordered_real ordered_imag unordered_real error".split()
    for seed in range(16):
        rng=np.random.default_rng(4400+seed)
        n=8
        d=4
        x=random_matrix(rng,d,1).ravel()
        x/=norm(x)
        f=random_matrix(rng,3,d)
        b=random_matrix(rng,d,d)
        H=(b+dag(b))*.5
        t=np.linspace(0,6,n)
        us=[unitary(H,s) for s in t]
        rows=np.vstack([f@u for u in us])/np.sqrt(n)
        h=rows@x
        gram=rows@dag(rows)
        time=np.repeat(np.arange(n),3)
        pos=np.tile(np.arange(3),n)
        dt=time[:,None]-time
        dx=abs(pos[:,None]-pos)
        keep=(dt>=2)&(dx<=dt*.7)
        W=gram*keep
        V=gram*((dt>0)+.5*(dt==0))
        assert norm(V+dag(V)-gram)<1e-12
        plain=dag(rows)@rows
        for m in range(1,4):
            power=np.vdot(h,np.linalg.matrix_power(W,m)@h)*factorial(m+1)
            total=0j
            count=0
            for times in combinations(range(n),m+1):
                if min(np.diff(times))<2: continue
                i=times[0]
                for idx in np.ndindex(*([3]*(m+1))):
                    if np.any(abs(np.diff(idx))>.7*np.diff(times)): continue
                    y=us[i]@x
                    for l,(k,a) in enumerate(zip(times,idx)):
                        if l: y=us[k]@dag(us[times[l-1]])@y
                        y=f[a].conj()*np.dot(f[a],y)
                    total+=np.vdot(us[times[-1]]@x,y)
                    count+=1
            total*=factorial(m+1)/n**(m+1)
            err=abs(power-total)
            assert err<1e-11
            un=np.vdot(x,np.linalg.matrix_power(plain,m+1)@x).real
            yield seed,n,count,m,norm(h)**2,total.real,total.imag,un,err

def resolvent():
    yield "seed scale order mass perturbation radius circle_ratio extrapolation ratio_slack".split()
    rng=np.random.default_rng(451)
    for seed in range(9):
        d=5
        n=14
        for scale in (.28,.8):
            rows=scale*random_matrix(rng,n,d)/np.sqrt(n)
            gram=rows@dag(rows)
            V=np.tril(gram,-1)+.5*np.diag(gram.diagonal())
            x=random_matrix(rng,d,1).ravel()
            x/=norm(x)
            h=rows@x
            a=norm(h)**2
            for p in (1,2,3,4,6,8):
                # Tiny arbitrary perturbations test the disk bound separately
                # from the factorial tail, which uses strict time ordering.
                E=random_matrix(rng,n,n)
                E*=a/(300*p*norm(E,2))
                W=V+E
                b=32*(p+1)/a
                radius=32*p/a
                z=b+radius*np.exp(2j*np.pi*np.arange(128)/128)
                vals=np.array([np.vdot(h,np.linalg.solve(np.eye(n)+s*W,h)) for s in z])
                ratio=max(abs(vals*z))/2
                assert ratio<=1+1e-9
                c=[(-1)**j*np.vdot(h,np.linalg.matrix_power(W,j)@h).real for j in range(p)]
                poly=np.polynomial.polynomial.polyval(z,c)
                ext=max(abs(poly))/a
                slack=ext-(p/(p+1))**(p-1)
                assert slack>=-1e-9
                yield seed,scale,p,a,norm(E,2),radius,ratio,ext,slack

def scalar():
    yield "levels mass delay order coefficient exact scaled_error".split()
    # Constant scalar observation, continuous unit time interval. Shifting
    # ordered times by i*delay reduces the simplex length by m*delay.
    for levels in (8,15,31,96):
        for a in (.025,.22,.7,1.):
            for gap in (0,1,2):
                delay=gap/levels
                for m in (1,2,3,5,8):
                    f=np.full(levels,np.sqrt(a/levels))
                    gram=np.outer(f,f)
                    W=np.tril(gram,-max(1,gap))
                    val=factorial(m+1)*(f@np.linalg.matrix_power(W,m)@f)
                    N=levels-m*(max(1,gap)-1)
                    exact=a**(m+1)*np.prod([max(0,N-i)/levels for i in range(m+1)])
                    assert abs(val-exact)<1e-11
                    limit=(a*max(0.,1-m*delay))**(m+1)
                    assert abs(val-limit)<=m*(m+1)/levels+1e-9
                    yield levels,a,delay,m,val,exact,abs(val-limit)

if __name__=="__main__":
    q=argparse.ArgumentParser()
    q.add_argument("--save",action="store_true")
    a=q.parse_args()
    store("products",products(),a.save)
    store("resolvent",resolvent(),a.save)
    store("scalar",scalar(),a.save)
