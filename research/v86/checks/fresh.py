"""Prefix reset on a genuine one-site orbit in the positive saturated chain.

In each setting, vary the real unit vector v of the initial Pauli v.sigma
on site one. Power iteration maximizes the integrated squared sender
commutator after one prefix reset, with an independent 3 by 3 ceiling.
The true receiver is kept for the physical shell currents. All response
forms are computed on the three coordinate orbits before optimizing.
No spectral filtering is used. These are finite diagnostics only.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from base import np, norm, chain, store, argparse


def adj(a):
    return a.conj().swapaxes(-2,-1)


def gram(a,b,root):
    left=(a@root).reshape(3,-1)
    right=(b@root).reshape(3,-1)
    return (left.conj()@right.T).real


def projector(n,k,rho,pur):
    """Solve the actual marginal SLD and check it via a purification SVD."""
    a,b=2**k,2**(n-k)
    P=pur.reshape(a,-1)
    gamma=rho.reshape(a,b,a,b).trace(axis1=1,axis2=3)
    w,U=np.linalg.eigh(gamma)
    W,s,V=np.linalg.svd(P,full_matrices=False)
    assert min(w)>0 and min(s)>0
    errors=[]
    def solve(x,local=False):
        rhs=(x@rho+rho@x).reshape(3,a,b,a,b).trace(axis1=2,axis2=4)
        c=U@((U.T@rhs@U)/(w[:,None]+w))@U.T
        y=(x@pur).reshape(3,a,-1)
        K=(W.T@y@V.T)*s
        ref=W@((K+adj(K))/(s[:,None]**2+s**2))@W.T
        errors.append(max(norm(c-ref),norm(c@gamma+gamma@c-rhs)))
        return c if local else np.kron(c,np.eye(b))
    return solve,errors


def isolated(n,h,beta):
    ops,J,field=chain(n,2.5,h)
    val,U=np.linalg.eigh((sum(J.values())+sum(field)).real)
    prob=np.exp(-beta*(val-val.min()))
    return prob/prob.sum(),U,ops


def s8(x):
    g=adj(x)@x
    return norm(g@g)**.25


def tail_test(q,c,d,h,beta,threshold):
    """Stacked S4 and modularly translated high tail at Laplace time one.

    q consists of the three fresh sender increments on CM alone.
    All norms in this test use the isolated product references.
    """
    p,U,_=isolated(c,h,beta)
    g,V,ops=isolated(2*d,h,beta)
    a,b=len(p),len(g)
    basis=np.kron(U,V)
    z=basis.T@q@basis
    A=sum(np.exp(-r/d)*ops[d-r][2] for r in range(d))/np.sqrt(d)
    A=V.T@A@V
    F=A*g[None,:]**.5/g[:,None]**.5
    e,Q=np.linalg.eigh(A)
    high=(Q*(e*(abs(e)>threshold)))@adj(Q)
    R,s,S=np.linalg.svd(F)
    right=(R*(s*(s>threshold)))@S
    kl=s8(high*g**.125)
    kr=s8((g[:,None]**.125)*right)
    root=np.diag(np.kron(p,g)**.5)
    Az=np.kron(np.eye(a),A)
    left=np.kron(np.eye(a),high)
    rhs=np.kron(np.eye(a),right)
    hv=left@z
    hw=z@root@rhs
    comm=Az@z-z@Az
    def squares(x):
        t=x.reshape(3,-1)
        return (t.conj()@t.T).real
    tests=[squares(x) for x in (z@root,comm@root,hv@root,hw)]
    W=z.reshape(3,a,b,a,b).transpose(0,1,3,2,4)
    W=W*p[None,None,:,None,None]**.5
    W=W*g[None,None,None,:,None]**(-.125)*g**.375
    W=W.reshape(3,-1)
    def check(v):
        blocks=(v@W).reshape(a*a,b,b)
        row=blocks.transpose(1,0,2).reshape(b,-1)
        col=blocks.reshape(-1,b)
        stacked=max(norm(row@adj(row)),norm(adj(col)@col))**.5
        mass,leak,lhi,rhi=[np.sqrt(max(0.,v@K@v)) for K in tests]
        bound=2*threshold*mass+(kl+kr)*stacked
        violation=max(0.,mass-stacked,leak-bound,lhi-kl*stacked,rhi-kr*stacked)
        assert violation<1.e-9
        return [mass,stacked,leak,lhi,rhi,bound,violation]
    return check


def setting(case):
    d=1+case%2
    c=3-d
    i=c+2*d
    n=i+1
    h=.22+1.19*((case*33+1)%100)/99
    beta=.012+.192*((case*41+4)%100)/99
    prior=.3+3.7*((case*19+7)%100)/99
    lag=d*(.08+.92*((case*57+8)%100)/99)*(-1 if case%4<2 else 1)
    threshold=.69+.46*((case*73+17)%100)/99
    ops,J,field=chain(n,2.5,h)
    H=(sum(J.values())+sum(field)).real
    val,U=np.linalg.eigh(H)
    root=np.exp(-beta*(val-min(val))*.5)
    root/=norm(root)
    pur=(U*root)@U.T
    rho=pur@pur
    def evolve(x,t):
        L=(U*np.exp(1j*t*val))@U.T
        return L@x@adj(L)
    def bracket(A,x):
        return 1j*(A@x-x@A)
    def size(x):
        return gram(x,x,pur)
    PC,ec=projector(n,c,rho,pur)
    PI,ei=projector(n,i,rho,pur)
    letters=np.array(ops[0])
    past=evolve(letters,prior)
    reset=PC(past)
    fresh=evolve(reset,lag)
    inherited=evolve(past-reset,lag)
    full=evolve(letters,prior+lag)
    assert norm(size(full)-np.eye(3))<1.e-10
    lag_error=max(norm(full-fresh-inherited),norm(gram(fresh,inherited,pur)))
    prefix=PI(full)
    receiver=full-prefix
    sender=prefix-PC(full)
    si=PI(fresh)-PC(fresh)
    so=PI(inherited)-PC(inherited)
    split_error=max(norm(sender-si-so),norm(PC(prefix)-PC(full)),
                    norm(gram(receiver,sender,pur)))
    check=tail_test(si[:,::2,::2],c,d,h,beta,threshold)
    # There is one site past the cut, so the nonempty rectangle has
    # distances d+r, 0<=r<d. Laplace measure t^(3/2)exp(-t)/Gamma(5/2).
    B=ops[i][2]
    fields=[ops[i-d-r][2] for r in range(d)]
    shell=sum(J[i-d-r,i] for r in range(d))
    crossing=sum(z for (x,y),z in J.items() if x<i<=y)
    def current(A,x):
        return 2*gram(receiver,bracket(A,x),pur)
    def response(x):
        terms=[bracket(A,x) for A in fields]
        K=sum(gram(L,R,pur)*(1+(a+b)/d)**(-2.5)/d
              for a,L in enumerate(terms) for b,R in enumerate(terms))
        cur=current(shell,x)
        check=sum(2*gram(receiver,L@B,pur)/(d+a)**2.5
                  for a,L in enumerate(terms))
        return .5*(K+K.T),cur,norm(cur-check)
    K,ci,ei1=response(si)
    Ko,co,ei2=response(so)
    Kf,cf,ei3=response(sender)
    # Check the sign of the full crossing current against the derivative.
    # Only the symmetric part contributes for common real coefficients.
    diff=current(crossing,prefix)+2*gram(prefix,PI(bracket(H,full)),pur)
    current_error=max(norm(cf-ci-co),norm(diff+diff.T)/2,ei1,ei2,ei3)
    sld_error=max(ec+ei)
    assert max(sld_error,lag_error,split_error,current_error)<1.e-9
    eig=np.linalg.eigvalsh(K)
    assert eig[0]>-1.e-12 and eig[-1]>1.e-12
    ceiling=eig[-1]
    v=np.array([np.sin(.27+case),np.cos(.53+case),.73])
    v/=norm(v)
    start=previous=v@K@v
    y0=K[1,1]
    before=size(reset)
    increment=size(si)
    for step in range(100):
        v=K@v
        v/=norm(v)
        value=v@K@v
        assert previous-1.e-12<=value<=ceiling+1.e-12
        residual=norm(K@v-value*v)/ceiling
        previous=value
        extra=check(v)
        yield [case,step,n,d,c,h,beta,prior,lag,threshold,*v,
               start,y0,ceiling,value,value/ceiling,residual,
               v@before@v,v@increment@v,v@Ko@v,v@Kf@v,
               v@ci@v,v@co@v,v@cf@v,
               sld_error,lag_error,split_error,current_error,*extra]


def study():
    yield ("case step sites width prefix h beta prior lag threshold vx vy vz "
           "initial_sq y_source_sq ceiling_sq fresh_sq fraction residual "
           "reset_mass increment_mass inherited_sq total_sq "
           "fresh_current inherited_current total_current "
           "sld_error lag_error split_error current_error "
           "product_norm stacked_norm product_comm high_left high_right "
           "tail_bound tail_violation").split()
    for case in range(100):
        yield from setting(case)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    store("fresh",study(),p.parse_args().record)
