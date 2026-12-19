"""Discard the receiver without measuring it. Reset it, run the adjoint
and independently evaluate joint returns of both recorded effects.
The full time evolution, thermal columns and reduced matrices are retained.
"""
import itertools,time,csv,sys,importlib.util
from pathlib import Path
s=importlib.util.spec_from_file_location("echo",Path(__file__).with_name("echo.py"))
z=importlib.util.module_from_spec(s)
s.loader.exec_module(z)
g=z.g
sp=z.sp
q=z.q
import numpy as np
from scipy.linalg import eigh,eigvalsh
def full(ev,t):
    m=len(ev[0][0])
    pair=[(V*np.exp(1j*t*w))@V.T for w,V in ev]
    A=(pair[0]+pair[1])*.5
    B=(pair[0]-pair[1])*.5
    return np.block([[A,B[:,::-1]],[B[::-1],A[::-1,::-1]]])
def entropy(B):
    a=eigvalsh(B)
    assert a[0]>-1.e-8 and abs(a.sum()-1.)<1.e-7
    a=a[a>1.e-14]
    return -float(a@np.log(a))
def run(n,h,ratios,betas,d=4):
    l=3
    r=n-d-l+1
    L=2**l
    D=2**d
    K=2**(n-l)
    F=2**(n-d)
    el,vl=eigh(sp.ising(l,h))
    er,vr=eigh(sp.ising(n-l,h))
    ev=sp.blocks(n,h)
    evidence=g.make(d,h,.251)
    e,V,B,A,shift,piv,loss,_=evidence
    assert shift>0
    for ratio in ratios:
        t=ratio*r
        U=full(ev,t)
        # Sender label on the input is in its isolated energy basis.
        J=(vl.T@U.T.reshape(L,-1)).reshape(L,K,F*D).transpose(0,2,1).copy()
        del U
        source=J[-1]@vr
        assert np.linalg.norm(source.conj().T@source-np.eye(K))<1.e-7
        for beta in betas:
            wr=np.exp(-beta*(er-er[0]))
            wr/=wr.sum()
            w=np.exp(-beta*(e-e[0]))
            w/=w.sum()
            Q=V*np.sqrt(w)
            T=source*np.sqrt(wr)
            Y=T.reshape(F,D,K)
            def partial(X):
                X=X.reshape(F,-1)
                return X@X.conj().T
            marginal=partial(Y)
            event=partial(Y[:,[0,-1],:])
            measured=partial((A@V.T@Y))
            p=np.trace(measured).real
            pe=np.trace(event).real
            assert pe**.5<=p**.5+loss+1.e-8
            # T_i=(I tensor sqrt(gamma)*) U (|i> tensor I). The
            # returned sender density has entries tr(T_i* marginal T_j).
            M=(Q.T@J.reshape(L*F,D,K)).reshape(L,F,D*K)
            def output(G,all_entries):
                Y=G@M
                if all_entries:
                    S=M.reshape(L,-1).conj()@Y.reshape(L,-1).T
                    assert np.linalg.norm(S-S.conj().T)<1.e-8
                    return S
                return np.einsum("ilk,ilk->i",M.conj(),Y).real
            S=output(marginal,True)
            joint=output(event,False)
            post=output(measured,False)
            diag=np.diag(S).real
            assert abs(joint.sum()-pe)<1.e-8 and abs(post.sum()-p)<1.e-8
            assert np.all(joint<=diag+1.e-8) and np.all(post<=diag+1.e-8)
            assert np.sqrt(max(0.,joint[-2:].sum()))<=np.sqrt(max(0.,post[-2:].sum()))+loss+1.e-8
            if n<=8 and beta==2.:
                A0=np.kron(marginal,Q@Q.T)
                # Independent computation via a density in all spin coordinates.
                B0=J.transpose(1,0,2).reshape(F*D,L*K)
                S2=np.trace((B0.conj().T@A0@B0).reshape(L,K,L,K),axis1=1,axis2=3)
                assert np.linalg.norm(S2-S)<1.e-8
            drop=el[-1]-el
            energy=drop@diag
            low=diag[:-2].sum()
            assert low*drop[-3]<=energy+1.e-8
            assert low*drop[-3]**2<=drop**2@diag+1.e-8
            if t==0.:assert abs(diag[-1]-1)<1.e-7
            yield [n,l,d,r,h,beta,ratio,t,shift,loss,pe,p,diag[-1],low,energy,
                np.sqrt(max(0.,drop**2@diag)),entropy(S),joint[:-2].sum(),joint[-2:].sum(),
                post[:-2].sum(),post[-2:].sum(),drop@joint,drop@post,drop[-3]]
            del M
        del J,source
COL="n l d distance h beta ratio t delta error event p same lossprob meandrop rms entropy eventlow eventhigh plow phigh eventdrop pdrop gap".split()
def main():
    if len(sys.argv)==1:
        print("Thermal reset and direct density",len(list(run(8,.63,(0.,.25,1.),(2.,)))))
        return
    lo,hi=map(int,sys.argv[2:4])
    tic=time.monotonic()
    with Path(sys.argv[1]).open("x",encoding="utf8",newline="") as out:
        w=csv.writer(out,lineterminator="\n")
        w.writerow(COL)
        for n,h in itertools.product(range(lo,hi+1),(.25,.63,1.)):
            print("start",n,h,flush=True)
            for k,row in enumerate(run(n,h,(0.,.125,.25,.5,1.,2.,4.),(.71,2.,4.)),1):
                assert len(row)==len(COL)
                w.writerow(row)
                if k%3==0:
                    out.flush()
                    print(n,h,k,"elapsed %.1f"%(time.monotonic()-tic),flush=True)
if __name__=="__main__":main()
