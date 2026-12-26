"""Finite-temperature tests on the actual five-site saturated Ising chain.

Each pair of settings uses the same field, input filter and signed observation
times at a warmer and a colder temperature. Every setting tests both physical
shells before selecting one for a detailed raising-term measurement.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from base import np, norm, chain, store, argparse, dag


def rise(z):
    """Smooth step increasing from zero at 0 to one at 1."""
    z=np.asarray(z)
    y=np.zeros_like(z)
    y[z>=1]=1.
    k=(z>0)&(z<1)
    # logaddexp avoids division of two tiny exponentials near an endpoint.
    a=-1./z[k]
    b=-1./(1-z[k])
    y[k]=np.exp(a-np.logaddexp(a,b))
    return y


def s4(x):
    return norm(dag(x)@x)**.5


def study():
    yield ("case step colder h beta bandwidth ell time threshold projection_error "
           "activation drop pythagoras orthogonal signed_full signed_shell signed_high "
           "residual current_error split_error trace_error reversal_error "
           "triangular_error sharp_ratio smooth_ratio interp_power interp_ratio "
           "modular_norm scaled_high").split()
    n=5
    i=3
    for case in range(100):
        group=case//2
        colder=case%2
        h=.20+1.15*((group*31+3)%50)/49
        beta=(1.10+2.40*((group*23+7)%50)/49 if colder else
              .025+.25*((group*23+7)%50)/49)
        bandwidth=1.+1.8*((group*17+11)%50)/49
        pick=1+group%2
        ops,J,fs=chain(n,2.5,h)
        H=(sum(J.values())+sum(fs)).real
        eig,U=np.linalg.eigh(H)
        gap=eig[:,None]-eig
        prob=np.exp(-beta*(eig-eig.min()))
        prob/=prob.sum()
        root=prob**.5
        pur=U*root
        rho=pur@pur.T
        src=U.T@ops[0][1]@U
        filt=rise(2-abs(gap)/bandwidth)
        removed=norm((1-filt)*src*root)
        assert removed>1.e-8
        src=src*filt
        def metric(x,y):
            return np.vdot(x@pur,y@pur).real
        def projector(k):
            # Use a purification SVD to solve the true marginal Sylvester
            # equation without explicitly inverting a Gibbs density.
            a,b=2**k,2**(n-k)
            T=pur.reshape(a,-1)
            W,s,Vh=np.linalg.svd(T,full_matrices=False)
            assert min(s)>0.
            m=s[:,None]**2+s**2
            gamma=T@T.T
            def solve(G):
                F=(G@pur).reshape(a,-1)
                A=(W.T@F@Vh.T)*s
                C=W@((A+dag(A))/m)@W.T
                M=F@T.T
                defect=norm(gamma@C+C@gamma-M-dag(M))
                return np.kron(C,np.eye(b)),defect
            return solve
        P1,P3=projector(1),projector(i)
        # C_0 is the scalar thermal mean. C_5 equals G.
        shells={L:sum(z for (a,b),z in J.items()
                       if a<i<=b and L<=max(i-a,b-i+1)<2*L).real
                for L in (1,2)}
        cross=sum(z for (a,b),z in J.items() if a<i<=b).real
        assert norm(shells[1]+shells[2]-cross)<1.e-13
        # Use the whole selected shell with its ell^{-3/2} factor removed.
        V=(pick**1.5)*shells[pick]
        Ve=U.T@V@U
        W=.38*np.log(2*pick)/(.2+beta)
        r=rise(gap/W-1.)
        high=Ve*r
        Vup=U@high@U.T
        Vlow=V-Vup
        # Exact sharp-mask identity for the fourth Schatten norm.
        M=Ve*(prob**.25)
        L=(gap>W)*M
        split=np.where(gap>=0,L.T@M,M.T@L)
        triangle=norm(L.T@L-split)
        base4=s4(M)
        sharp_ratio=s4(L)/base4
        four=s4(high*prob**.25)
        smooth_ratio=four/base4
        assert triangle<1.e-10 and max(sharp_ratio,smooth_ratio)<=2**.5+1.e-10
        # This finite-dimensional interpolation holds for every a>0.
        # The calculation makes no assertion that 0.09 is an asymptotic
        # exponential moment for the family of infinite chains.
        a=.09/beta
        lam=.25/(a+.25)
        u=lam*a
        two=norm(np.exp(.09*gap)*high*root)
        shell_factor=two**lam * four**(1.-lam)
        mod=norm(np.exp(.5*beta*gap)*high,ord=2)
        signs=[]
        for step in range(100):
            t=(step-49.5)*.13
            time_src=np.exp(1j*t*gap)*src
            G=U@time_src@U.T
            dG=U@(1j*gap*time_src)@U.T
            C0=np.eye(2**n)*np.trace(rho@G).real
            C1,e1=P1(G)
            C3,e3=P3(G)
            dC3,ed=P3(dG)
            err=max(e1,e3,ed)
            X=G-C3
            loss=-2*metric(C3,dC3)
            currents={}
            for ell,Ca in ((1,C1),(2,C0)):
                y=C3-Ca
                A=shells[ell]
                currents[ell]=2*metric(X,1j*(A@y-y@A))
            current_error=abs(loss-sum(currents.values()))
            Ca=C1 if pick==1 else C0
            Y=C3-Ca
            dx=metric(X,X)
            dy=metric(Y,Y)
            drop=dx+dy
            pyth=abs(metric(G,G)-metric(Ca,Ca)-drop)
            orth=abs(metric(X,Y))
            val=currents[pick]*pick**1.5
            signed_high=2*np.trace(rho@X@Y@Vup).imag
            residual=-2*np.trace(rho@X@(V@Y-Y@Vlow)).imag
            split_error=abs(val-signed_high-residual)
            # Repeat the raising trace in the energy basis, with the input
            # probabilities on the column of the raising matrix.
            bridge=U.T@(X@Y)@U
            check=2*np.sum(bridge.T*high*prob).imag
            trace_error=abs(check-signed_high)
            if step<50:
                signs.append((loss,signed_high))
                reversal=0.
            else:
                left=signs[99-step]
                reversal=max(abs(loss+left[0]),abs(signed_high+left[1]))
            Ynorm=max(abs(np.linalg.eigvalsh(Y)))
            bound=2*np.sqrt(dx)*Ynorm**(1-2*u)*dy**u*shell_factor
            ratio=abs(signed_high)/max(1.e-14,bound)
            # Finite diagnostic only, with sigma=min(.01,beta/4).
            scaled=np.exp(min(.01,beta/4)*W)*abs(signed_high)/(np.sqrt(pick)*drop)
            assert drop>1.e-10 and ratio<=1+1.e-8
            assert max(err,pyth,orth,current_error,split_error,trace_error,reversal)<1.e-8
            yield [case,step,colder,h,beta,bandwidth,pick,t,W,err,removed,drop,
                   pyth,orth,loss,val,signed_high,residual,current_error,split_error,
                   trace_error,reversal,triangle,sharp_ratio,smooth_ratio,.5+u,
                   ratio,mod,scaled]


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    store("thermal",study(),p.parse_args().record)
