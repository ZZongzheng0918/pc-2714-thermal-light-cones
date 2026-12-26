"""Positive Pauli paths for h=J_0=1 and alpha=5/2.

Run 100 deterministic reattachment searches of 100 steps each, starting
from a preorder complete binary tree rooted at physical site zero. The
objective is the log of the selected Taylor contribution at s=beta/2.
Activate every vertex, or only the parents. Each activated vertex has
one field event before all its child bonds. A leaf still has an incoming
bond in the second convention. Recorded moves reconstruct the current
tree; all diagnostics labelled best refer to the running incumbent.

The direct test is separate. Use the first seven breadth-first vertices
of each incumbent tree and close gaps between their physical positions.
On this seven-site problem at s=1 compare the selected paths with ALL
paths to the same terminal letter, optionally adding one spectator site
to start from ZZ. Compression changes the Hamiltonian and the weights.
This comparison does not check the uncompressed large trees directly.

An additional integer check aggregates minimal-order paths inside a
ten-site block. It runs independently of the floating-point search.
"""
import sys
from pathlib import Path
from math import exp, factorial, log
from functools import lru_cache
sys.path.insert(0, str(Path(__file__).resolve().parent))
from base import np, chain, store, argparse


ALPHA = 2.5
LOG = [log(max(1, i)) for i in range(512)]
# Upper bound on sum_{k>=1} 2^-k log(2^k-1) by the linear tail.
TREE_SUM = sum(2.**(-k)*log(2**k-1) for k in range(1,33)) + 34.*log(2)/2**32


def binary(m):
    """Preorder site layout. An absent incoming edge is encoded by -1."""
    assert m>0 and (m & (m+1))==0
    parents=[]
    def add(parent,n):
        root=len(parents)
        parents.append(parent)
        if n>1:
            add(root,n//2)
            add(root,n//2)
    add(-1,m)
    return tuple(parents)


def children(tree):
    links=[[] for _ in tree]
    for v,p in enumerate(tree[1:],1):
        links[p].append(v)
    return links


def score(tree,all_fields,log_beta):
    """A_v counts events in the subtree at v except its incoming edge.
    The incoming bond hook is A_v+1 and the field hook, if present, A_v.
    """
    m=len(tree)
    links=children(tree)
    order=[0]
    for v in order:
        order.extend(links[v])
    assert len(order)==m and tree[0]==-1
    size=[int(bool(k) or all_fields) for k in links]
    log_hook=log_distance=0.
    for v in reversed(order):
        q=size[v]
        log_hook+=LOG[q]
        if v:
            p=tree[v]
            log_distance+=LOG[abs(v-p)]
            log_hook+=LOG[q+1]
            size[p]+=q+1
    q=size[0]
    return q*log_beta-log_hook-ALPHA*log_distance,q,log_hook,log_distance


def block_beta(m,q,log_hook,log_distance):
    """Sufficient beta diagnostic for repeating this finite motif.
    Connect roots of B=2^k-1 copies by the preorder binary tree. A block
    with t blocks in its rooted subtree has new field hook (q+1)t-1 and
    incoming hook (q+1)t if nonroot. All other hooks are unchanged.
    Their ratio to the old root hook q is at most (q+1)^2 t^2 / q.
    The additional length product is m^(B-1) 2^(B-k). Thus any beta
    above this threshold suffices for exponential growth, up to rounding.
    This is a path bound on a modular multiplier, not a transport bound.
    """
    assert m>=2 and q>0
    return exp((log_hook+ALPHA*log_distance+2*log(q+1)-log(q)
                +2*TREE_SUM+ALPHA*log(2*m))/(q+1))


def direct(m,spectator):
    """All gauged paths, compared at every order to a dense commutator.
    Bit zero denotes the last tensor factor. The optional spectator at
    bit zero is outside the tree, moving its root to bit one.
    """
    n=m+spectator
    dim=2**n
    ops,bonds,fields=chain(n,ALPHA,1.)
    H=(sum(bonds.values())+sum(fields)).real
    A=ops[n-1-spectator][2].real
    if spectator:
        A=A@ops[n-1][2].real
    bits=[1<<v for v in range(n)]
    edges=[(bits[i],bits[j],2.*(j-i)**(-ALPHA))
           for i in range(n) for j in range(i+1,n)]
    # M[x xor a,x] is the Walsh transform of the ungauged coefficients.
    idx=np.arange(dim)
    xor=idx[:,None]^idx
    sign=np.array([(-1)**bin(i).count("1") for i in idx],float)
    walsh=sign[idx[:,None]&idx]
    gauge=walsh*sign[:,None]
    paths={(0,1+2*spectator):1.}
    tables=[]
    error=0.
    for order in range(2*m):
        dense=(A[xor,idx]@walsh)*gauge/dim
        data=np.zeros_like(dense)
        for (a,b),value in paths.items():
            data[a,b]=value
        error=max(error,np.max(abs(data-dense))/max(1.,np.max(abs(data))))
        tables.append(data)
        if order==2*m-1:
            break
        A=(H@A-A@H)/(order+1)
        nxt={}
        for (a,b),value in paths.items():
            c=value/(order+1)
            for x in bits:
                if b&x:
                    key=(a^x,b)
                    nxt[key]=nxt.get(key,0.)+2*c
            for x,y,w in edges:
                if bool(a&x)!=bool(a&y):
                    key=(a,b^x^y)
                    nxt[key]=nxt.get(key,0.)+w*c
        paths=nxt
    assert error<1.e-10
    return tables,error


@lru_cache(None)
def count_paths(tree,all_fields):
    """Independent linear-extension count, checking every allowed event.
    Each available step is legal on the actual gauged Pauli letter,
    regardless of the order of independent steps.
    """
    links=children(tree)
    events=[]
    fields={}
    edges={}
    queue=[0]
    for v in queue:
        if v:
            edges[v]=len(events)
            events.append((1<<fields[tree[v]],1<<v,1<<tree[v]))
        if all_fields or links[v]:
            fields[v]=len(events)
            events.append((1<<edges[v] if v else 0,1<<v,0))
        queue.extend(links[v])
    q=len(events)
    a_final=sum(1<<v for v in fields)
    b_final=1
    for v,p in enumerate(tree[1:],1):
        b_final^=(1<<v)^(1<<p)
    @lru_cache(None)
    def visit(mask,a,b):
        if mask==(1<<q)-1:
            assert (a,b)==(a_final,b_final)
            return 1
        count=0
        for k,(prev,x,y) in enumerate(events):
            if (mask>>k)&1 or (mask&prev)!=prev:
                continue
            if y:
                assert bool(a&y) and not (a&x)
                count+=visit(mask|(1<<k),a,b^x^y)
            else:
                assert (b&x) and not (a&x)
                count+=visit(mask|(1<<k),a^x,b)
        return count
    count=visit(0,0,1)
    visit.cache_clear()
    weight=2.**q*count/factorial(q)
    for v,p in enumerate(tree[1:],1):
        weight*=abs(v-p)**(-ALPHA)
    value,n,hook,_=score(tree,all_fields,log(2))
    assert n==q and abs(count*exp(hook)/factorial(q)-1)<1.e-12
    assert abs(weight/exp(value)-1)<1.e-12
    return q,a_final,b_final,count,weight


def compact(tree):
    """Breadth-first, with children in physical order. Retain site order."""
    links=children(tree)
    queue=[0]
    for v in queue:
        queue.extend(links[v])
        if len(queue)>=7:
            break
    sites=sorted(queue[:7])
    return tuple([-1]+[sites.index(tree[v]) for v in sites[1:]])


def integer_check(m,reference=None):
    """An exact lower bound from every minimal-order all-active path.

    A path to a=all ones in 2m-1 steps needs m fields and m-1 additions
    of new sites by bonds. Its first event is the root field. Keep the
    integer numerators of the ordered weights with each distance factor
    rounded down to a multiple of 1/scale. The vector of terminal b
    amplitudes divided by (2m-1)! scale^(m-1) is then a lower bound at
    beta=1. Norms of this positive vector can be compared by squaring.

    The block_beta argument also works with these local lists: fix one
    local ordering per block, and interleave those chains with the
    interblock edges. Only the first event of each chain has a changed
    hook, from q to (q+1)t-1. Extra outgoing bonds toggle only the local
    root's b bit, which is never tested again. The terminal vector is a
    tensor product up to fixed bit permutations and a common multiplier.
    The upper bound on exp(2 TREE_SUM) used here is 4 sqrt(3)<7, from
    keeping the first two terms and bounding the rest by k log(2).
    """
    scale=10**7
    weights=[0]
    for r in range(1,m):
        c=int(scale/r**ALPHA)
        assert c*c*r**5<=scale**2<(c+1)**2*r**5
        weights.append(c)
    full=(1<<m)-1
    bits=[[(1<<i,i) for i in range(m) if mask&(1<<i)]
          for mask in range(full+1)]
    states={(1,1):1}
    q=2*m-1
    for _ in range(1,q):
        nxt={}
        for (a,b),w in states.items():
            for x,_ in bits[b&~a]:
                key=(a|x,b)
                nxt[key]=nxt.get(key,0)+w
            for y,j in bits[full^(a|b)]:
                for x,i in bits[a]:
                    key=(a,b^x^y)
                    nxt[key]=nxt.get(key,0)+w*weights[abs(i-j)]
        states=nxt
    assert all(a==full for a,b in states)
    c2=sum(t*t for t in states.values())
    den=factorial(q)*scale**(m-1)
    if reference is not None:
        exact=reference[q][full]
        lower=np.array([2**q*states.get((full,b),0)/den for b in range(full+1)])
        assert np.max(lower-exact)<1.e-12
        assert np.linalg.norm(lower)>.9999*np.linalg.norm(exact)
    if m==10:
        # For beta sqrt(h J_0) >= 45/8 the squared block multiplier
        # is strictly larger than one. This test uses only integers.
        left=45**(2*(q+1))*c2*q*q
        right=8**(2*(q+1))*den**2*(q+1)**4*49*(2*m)**5
        assert left>right
        print("integer m=10 terms=%d squared_margin=%.12g numerator=%d"
              %(len(states),left/right,c2),flush=True)


def small_checks():
    expected={1:2.,3:.282842712474619,7:.00239572699600}
    for m in (1,3,7):
        tree=binary(m)
        results=[]
        for spectator in (0,1):
            data,error=direct(m,spectator)
            q,a,b,count,weight=count_paths(tree,True)
            assert q==2*m-1 and a==b==2**m-1
            total=data[q][a<<spectator,(b<<spectator)|spectator]
            assert total>=weight*(1.-1.e-12)
            if not spectator:
                assert abs(total/expected[m]-1.)<1.e-10
            print("binary m=%d spectator=%d selected=%.13g full=%.13g dense_error=%.4g"
                  %(m,spectator,weight,total,error),flush=True)
            results.append((data,error))
    integer_check(7,results[0][0])
    integer_check(10)
    return results


def optimize(case):
    # Five sizes, ten beta values, two activation conventions.
    m=(7,15,31,63,127)[case//20]
    beta=2+(case//2)%10
    all_fields=case%2
    lb=log(beta)
    state=93401+7919*case
    def draw(bound):
        nonlocal state
        state=state*48271%2147483647
        return (state*bound)//2147483647
    current=best=binary(m)
    measured=incumbent=score(current,all_fields,lb)
    seed=measured[0]
    first=-1
    for step in range(100):
        # Reheat from the current incumbent every 25 attempts. Alternate
        # random moves with a search over short and dyadic displacements.
        reset=int(step>0 and step%25==0)
        if reset:
            current,measured=best,incumbent
        links=children(current)
        v=1+draw(m-1)
        if step%3==0:
            sample=[v]+[1+draw(m-1) for _ in range(4)]
            v=max(sample,key=lambda z:abs(z-current[z]))
        branch=[v]
        for w in branch:
            branch.extend(links[w])
        forbidden=set(branch+[current[v]])
        allowed=[p for p in range(m) if p not in forbidden]
        if not allowed:
            # The chosen branch contains all sites other than the root.
            v=next(z for z in range(1,m) if not links[z])
            allowed=[p for p in range(m) if p!=v and p!=current[v]]
        if step%5==0:
            options=[allowed[draw(len(allowed))]]
        elif m<=31:
            options=allowed
        else:
            shortlist={0,v+3,v-3,*(allowed[draw(len(allowed))] for _ in range(4))}
            for r in (1,2,4,8,16,32,64):
                shortlist.update((v+r,v-r))
            options=[p for p in allowed if p in shortlist]
        assert options
        candidate=None
        for p in options:
            tree=current[:v]+(p,)+current[v+1:]
            value=score(tree,all_fields,lb)
            if candidate is None or value[0]>proposal[0]+1.e-10:
                candidate,proposal=tree,value
        delta=proposal[0]-measured[0]
        heat=.03+1.7*(1.-(step%25)/24)*(1.-step/100)
        accepted=int(delta>=-1.e-10 or log((draw(1000000)+.5)*1.e-6)<delta/heat)
        old=current[v]
        if accepted:
            current,measured=candidate,proposal
        if measured[0]>incumbent[0]+1.e-10:
            best,incumbent=current,measured
            first=step
        value,q,hook,dist=incumbent
        assert value>=seed and measured[0]<=value+1.e-9
        assert m<=q<=2*m-1
        if all_fields:
            assert q==2*m-1
        row=[case,step,m,beta,all_fields,reset,v,old,candidate[v],len(options),
             accepted,delta,seed,measured[0],value,value-seed,first,q,hook,dist,
             block_beta(m,q,hook,dist)]
        yield row,best


def study():
    yield ("case step sites beta all_fields reset vertex old_parent proposed_parent "
           "candidates accepted proposed_gain seed_log current_log best_log gain "
           "best_step best_events best_log_hook best_log_distance best_block_beta "
           "small_spectator small_order small_count small_selected small_full "
           "small_fraction dense_error").split()
    tables=small_checks()
    for case in range(100):
        for row,tree in optimize(case):
            spectator=(row[1]+case)%2
            data,error=tables[spectator]
            q,a,b,count,weight=count_paths(compact(tree),case%2)
            full=data[q][a<<spectator,(b<<spectator)|spectator]
            assert full>=weight*(1.-1.e-11)>0.
            yield row+[spectator,q,count,weight,full,weight/full,error]


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    store("paths",study(),p.parse_args().record)
