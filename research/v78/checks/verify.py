"""Saddle-point iteration for common thermal effects, delayed edge flux and packet controls."""
from pathlib import Path
import sys,argparse
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,projection,chain,gibbs
def settings():
    for j in range(100):
        yield j,(.095,.31,.57,.83,1.19)[j%5],(.1,.24,.51,.81,1.13)[(j//5)%5],(1.7,3.2,5.,8.3)[j//25]

def env(n,h,beta):
    ops,B,fields=chain(n,2.5,h)
    H=(sum(B.values())+sum(fields)).real
    e,U=np.linalg.eigh(H)
    Om=gibbs(H,beta).real
    W=np.kron(U,U)
    w=(e[:,None]-e).ravel()
    v=(U.T@(1j*ops[0][1]@Om)@U).real.ravel()
    def cut(k):
        col,err,_,_=projection(n,B,fields,range(k),beta,steps=40)
        assert err<1e-7
        return W.T@(col@dag(col)).real@W
    return H,e,U,Om,W,w,v,cut

def minimax():
    yield "case h beta T step lower upper gap best_lower best_upper best_gap lag thermal worst response round_real".split()
    # Three actual spins. Two output coordinates at a cut with aligned row.
    for j,h,beta,T in settings():
        H,e,U,Om,W,w,v,cut=env(3,h,beta)
        rho=(Om@Om).reshape(4,2,4,2).trace(axis1=1,axis2=3)
        Q=cut(2)
        D=Q-cut(1)
        # The response is a contraction up to numerical precision.
        O=(W@D)[[0,3,8,11]]
        lag=np.linspace(-T,T,17)
        sig=(O[None,:,:]*np.exp(1j*lag[:,None,None]*w)).conj()@W.T
        m=sig.reshape(len(lag),4,4,-1)
        scale=.25+.25*beta
        mean=np.zeros((4,4))
        records=np.zeros((4,4))
        lo,up=-1e99,1e99
        def adversary(A):
            # Cost in the output space is a four by four Hermitian matrix per delay.
            cutout=np.einsum("ba,liac->libc",np.eye(4)-A,m)
            mats=np.einsum("liac,ljac->lij",m.conj(),cutout)
            vals,C=np.linalg.eigh(mats)
            q=vals[:,-1].argmax()
            r=np.einsum("i,iac->ac",C[q,:,-1],m[q])
            G=r@dag(r)
            assert abs(np.trace(G@(np.eye(4)-A))-vals[q,-1])<1e-9
            return vals[q,-1]+scale*np.trace(rho@A).real,G.real,q
        for i in range(1,101):
            # Fictitious play on an exactly sign-symmetrized family.
            val,R,q=adversary(mean)
            records+=(R-records)/i
            lam,P=np.linalg.eigh(records-scale*rho)
            idx=lam>0
            test=P[:,idx]@P[:,idx].T
            mean+=(test-mean)/i
            lower=np.trace(records)-lam[idx].sum()
            upper,_,_=adversary(mean)
            lo=max(lo,lower)
            up=min(up,upper)
            assert lo<=up+1e-9 and np.linalg.eigvalsh(mean)[-1]<=1+1e-8
            a,C=np.linalg.eigh(mean)
            rounded=C[:,a>.5]@C[:,a>.5].T
            cost,_,_=adversary(rounded)
            assert cost<=2*upper+1e-9
            yield (j,h,beta,T,i,lower,upper,upper-lower,lo,up,up-lo,lag[q],
                   np.trace(rho@mean).real,val,cost,norm(rounded-rounded.T))

def flux():
    yield "case h beta T step left right endpoint integral abs_total residual wrong cancelled incident reflection local_time".split()
    x,y=np.polynomial.legendre.leggauss(64)
    for j,h,beta,T in settings():
        H,e,U,Om,W,w,v,cut=env(3,h,beta)
        A,B=cut(1),cut(2)
        D=np.stack([A,B-A,np.eye(len(w))-B])
        K=np.stack([A,B])*(1j*(w[None,:]-w[:,None]))
        # A common low-rank imaginary receiver, chosen from genuine evolved amplitudes.
        rng=np.random.default_rng(78000+j)
        R=np.linalg.qr(rng.normal(size=(3*len(w),4)))[0].reshape(3,len(w),-1)
        M=rng.normal(size=(4,4))
        M=1j*(M-M.T)
        M/=norm(M,2)
        def calc(times):
            before=np.exp(1j*times[:,None]*w)*v
            back=np.exp(1j*(T-times[:,None])*w)
            test=(before@D.transpose(0,2,1))*back[None,:,:]
            small=np.einsum("jtk,jka->ta",test,R)
            val=(small.conj()*(small@M.T)).sum(axis=1).real
            rec=np.einsum("ta,jka->jtk",small@M.T,R)
            src=(before@K.transpose(0,2,1))*back[None,:,:]
            arr=2*(rec[:-1].conj()*src).real.sum(axis=2)
            sub=2*(rec[1:].conj()*src).real.sum(axis=2)
            return val,arr,sub
        for k in range(1,101):
            left=.44*T*(k-1)/99
            right=T-((k*31)%100)*.45*T/100
            times=np.r_[left,(left+right)/2+(right-left)*.5*x,right]
            z,a,b=calc(times)
            weight=y*(right-left)*.5
            a=a[:,1:-1]
            b=b[:,1:-1]
            exact=z[-1]-z[0]
            total=((a-b)@weight).sum()
            gross=((abs(a)+abs(b))@weight).sum()
            wrong=((a+b)@weight).sum()
            err=abs(total-exact)
            assert err<1e-9 and abs(total)<=gross+1e-9
            end=np.exp(1j*T*w)*v
            stack=(D@end).reshape(-1)@R.reshape(-1,4)
            sign=abs(np.vdot(stack,M@stack)+np.vdot(stack.conj(),M@stack.conj()))
            assert sign<1e-9
            yield (j,h,beta,T,k,left,right,exact,total,gross,err,abs(exact-wrong),gross-abs(total),
                   z[0],sign,(right-left)/T)

def slots():
    yield "case h beta T step width mass rank trGP bound trace_error slack ratio gap_error mix_error pinched off_norm".split()
    # Rotate eight genuine matrix packets and re-use one high projector for both slots.
    for j,h,beta,T in settings():
        H,e,U,Om,W,w,v,cut=env(3,h,beta)
        d=len(e)
        prob=np.diag(U.T@Om@Om@U)
        rec=(np.exp(1j*np.linspace(-T,T,8)[:,None]*w)*v)@(cut(2)-cut(1)).T
        carrier=np.fft.fft(rec,axis=0,norm="ortho").reshape(8,d,d)
        rng=np.random.default_rng(1700+j)
        unit=np.linalg.qr(rng.normal(size=(8,8))+1j*rng.normal(size=(8,8)))[0]
        test=U[:2].T@U[:2]
        for i in range(1,101):
            width=(e[-1]-e[0])*(.015+.91*i/100)
            keep=abs(w.reshape(d,d))<=width
            A=carrier*keep
            cov=(A.conj().swapaxes(-1,-2)@A+A@A.conj().swapaxes(-1,-2)).sum(axis=0)
            p=norm(A)**2
            coeff=unit[i%8]
            C=np.einsum('k,kij->ij',coeff,A)
            b=np.floor((e-e[0])/width).astype(int)
            factor=1.1+5*(1-i/100)
            P=np.zeros_like(C)
            block=(b[:,None]==b)
            M=cov*block
            for lane in np.unique(b):
                s=np.where(b==lane)[0]
                z,V=np.linalg.eigh(M[np.ix_(s,s)])
                win=V[:,z>p*factor*np.max(prob[s])]
                P[np.ix_(s,s)]=win@dag(win)
            tr=np.dot(prob,np.diag(P)).real
            Q=np.eye(d)-P
            gap=max(norm((C@Q)[abs(w.reshape(d,d))>2*width]),
                    norm((Q@C)[abs(w.reshape(d,d))>2*width]))
            pinched=np.linalg.eigvalsh(7*M-cov).min()
            lam=7*factor*p*np.exp(beta*width)
            slack=np.linalg.eigvalsh(lam*np.diag(prob)-Q@cov@Q).min()
            off=norm(test@C@Q)**2+norm(Q@C@test)**2
            ratio=off/(2*np.trace(test@np.diag(prob))*49*np.exp(4*beta*width)*lam)
            mix=np.einsum('kl,lij->kij',unit,A)
            err=norm((mix.conj().swapaxes(-1,-2)@mix+mix@mix.conj().swapaxes(-1,-2)).sum(axis=0)-cov)
            assert tr<=2/factor+1e-10 and min(slack,pinched)>=-1e-8
            assert ratio<1+1e-9 and max(gap,err,abs(2*p-np.trace(cov)))<1e-8
            yield (j,h,beta,T,i,width,p,np.trace(P).real,tr,2/factor,abs(2*p-np.trace(cov)),slack,ratio,gap,err,pinched,off)

def oldspace():
    yield "case h beta T step threshold rank input output tracebound early early_slack op_slack undeleted cap actual gram_error".split()
    for j,h,beta,T in settings():
        H,e,U,Om,W,w,v,cut=env(3,h,beta)
        n=len(v)
        P,Q=cut(1),cut(2)
        D=np.stack([Q-P,np.eye(n)-Q])
        early=(np.exp(1j*np.linspace(-T/4,T/4,16)[:,None]*w)*v)/4
        _,a,V=np.linalg.svd(early,full_matrices=False)
        old=(D@early.T)
        total=norm(old)**2
        for i in range(1,101):
            thr=10**(-10+10*(i-1)/100.)
            C=V[a**2>thr].T
            mats=dag(C)@D
            trace=norm(mats)**2
            op=sum(norm(m,ord=2)**2 for m in mats) if C.size else 0.
            y=np.exp(1j*np.array([T*(1-i/400),T*(1+i/400)])[:,None]*w)*v
            dest=np.einsum('ajk,ak->aj',D,y)
            erased=norm(dest@C.conj())**2
            err=norm(early-(early@V.conj().T)@V)
            assert max(erased-op,op-trace,thr*trace-total,err)<1e-9
            yield (j,h,beta,T,i,thr,C.shape[1],norm(y)**2,erased,trace,total,total-thr*trace,
                   op-erased,norm(dest)**2-erased,total/thr,op,err)

if __name__=="__main__":
    t=argparse.ArgumentParser(description=__doc__)
    t.add_argument("--record",action="store_true")
    args=t.parse_args()
    for f in [minimax,flux,slots,oldspace]:
        store(f.__name__,f(),args.record)
