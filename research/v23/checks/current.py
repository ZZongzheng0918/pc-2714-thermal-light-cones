"""Sweep distance at fixed sender, receiver and time/distance.
The signed moments are evaluated on the unmeasured trajectory.
"""
import sys,importlib.util,time,itertools,csv
from pathlib import Path
def read(name):
    s=importlib.util.spec_from_file_location(name,Path(__file__).with_name(name+".py"))
    a=importlib.util.module_from_spec(s)
    s.loader.exec_module(a)
    return a
z=read("echo")
f=read("frequency")
g=z.g
sp=z.sp
q=z.q
import numpy as np
from scipy.linalg import eigh
def run(n,h,ratios,betas,tol=.113):
    l,d=3,4
    distance=n-l-d+1
    L,R,D=2**l,2**(n-l),2**d
    el,vl=eigh(sp.ising(l,h))
    er,vr=eigh(sp.ising(n-l,h))
    ev,rotate=q.sectors(n,h)
    X=np.kron(vl[:,[-1]],vr)
    weights=np.array([np.exp(-b*(er-er[0])) for b in betas])
    weights/=weights.sum(axis=1,keepdims=True)
    E,V,B,A,shift,piv,loss,_=g.make(d,h,tol)
    mag=np.array([d-2*i.bit_count() for i in range(D)])
    mat=V.T@(mag[:,None]*V)
    def signed(eta):
        M=V@(mat*f.cut((E[:,None]-E[None,:])/eta))@V.T
        assert np.max(abs(M+M.T-np.diag(mag)))<1.e-8
        return M
    def diagops():
        return (np.eye(D),np.diag(abs(mag)==d),np.diag(mag**2),
                *(x.T@x for x in (signed(1.),signed(.1),signed(.01))))
    ops=diagops()
    def forward(Y):
        out=np.zeros((R,2*len(ops)))
        # One thermal column for each input energy eigenvector.
        for start in range(0,R,16):
            block=Y[:,start:start+16]
            count=block.shape[1]
            Z=(vl.T@block.reshape(L,-1)).reshape(L,R//D,D,count)
            for offset,Q in enumerate((Z,Z[-2:])):
                T=Q.transpose(3,2,0,1).reshape(count,D,-1)
                sigma=T@T.conj().transpose(0,2,1)
                for j,op in enumerate(ops):
                    out[start:start+count,j+offset*len(ops)]=np.einsum("tij,ji->t",sigma,op).real
        return weights@out
    def energy(Y):
        prob=np.zeros((R,L))
        for start in range(0,R,16):
            block=Y[:,start:start+16]
            count=block.shape[1]
            Z=(vl.T@block.reshape(L,-1)).reshape(L,R,count)
            prob[start:start+count]=np.sum(abs(Z)**2,axis=1).T
        return weights@prob
    for ratio in ratios:
        t=distance*ratio
        Y=rotate(X,t)
        F=forward(Y)
        assert max(abs(F[:,0]-1.))<1.e-7
        assert min(F[:,1]-F[:,7])>=-1.e-7
        Z,_=z.readout(Y,V,A)
        del Y
        fo=energy(Z)
        RY=rotate(Z,-t)
        del Z
        re=energy(RY)
        del RY
        for beta,row,pf,pr in zip(betas,F,fo,re):
            p=pf.sum()
            assert p>0 and abs(pr.sum()/p-1.)<1.e-7
            assert row[1]**.5<p**.5+loss+1.e-7
            assert row[7]**.5<=pf[-2:].sum()**.5+loss+1.e-7
            C=el[-1]-el
            if ratio==0.:
                assert abs(pr[-1]/p-1)<1.e-7
            assert (C**2)@pr>=(el[-1]-el[-3])**2*pr[:-2].sum()-1.e-11
            yield [n,distance,h,beta,ratio,t,shift,loss,p,*row[1:],
                   float(pf[:-2].sum()/p),float(pr[:-2].sum()/p),C@pf/p,C@pr/p,
                   np.sqrt((C**2)@pr/p),np.sqrt((C**2)@pr)]
COL="n distance h beta ratio t delta loss p event M2 D1 D01 D001 highprob event_hi M2_hi D1_hi D01_hi D001_hi low_f low_r mean_f mean_r rms_r current".split()
def main():
    if len(sys.argv)==1:
        print("Distance and current",len(list(run(8,1.,(0.,.5),(2.,4.)))))
        return
    lo,hi=map(int,sys.argv[2:4])
    tic=time.monotonic()
    with Path(sys.argv[1]).open("x",encoding="utf8",newline="") as out:
        w=csv.writer(out,lineterminator="\n")
        w.writerow(COL)
        for n,h in itertools.product(range(lo,hi+1),(.25,.63,1.)):
            print("start",n,h,flush=True)
            for k,row in enumerate(run(n,h,(0.,.125,.25,.5,1.,2.,4.),(.71,2.,4.),float(sys.argv[4]) if len(sys.argv)>4 else .113),1):
                assert len(row)==len(COL)
                w.writerow(row)
                if k%3==0:
                    out.flush()
                    print(n,h,k,"elapsed %.1f"%(time.monotonic()-tic),flush=True)
if __name__=="__main__":main()
