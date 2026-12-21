"""Two independent adaptive trees and an exact expansion between opposite cuts."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify import (np, norm, cases, selected, unitary, dag, argparse, store)


def split(U, x, c, pos):
    y = U @ x @ dag(U)
    a = selected(y, c, pos)
    return a, y-a


def nuclear(x):
    return np.linalg.svd(x, compute_uv=False).sum()


def adaptive(rng, H, cuts, X, D):
    # Choose the test and duration at each node before its two descendants.
    nodes = [X]
    for _ in range(D):
        result = []
        for x in nodes:
            c = cuts[rng.integers(len(cuts))]
            U = unitary(H, rng.uniform(-1, 1))
            result.extend(split(U, x, c, rng.integers(2)))
        nodes = result
    return nodes


def simulate():
    yield ("n", "mixed", "h", "beta", "depth", "deviations", "selected", "mass", "G", "G_ratio",
           "trace_ratio", "bad_mass", "diagonal_ratio", "tree_error", "steps", "expansion",
           "double_expansion", "exit_mass_error", "recompute", "matched_ratio", "offdiag_ratio",
           "grafted_mass", "parent_mass", "graft_split_error", "local_ratio", "weighted_mass_ratio", "integral_error")
    rng = np.random.default_rng(2437)
    for data, H, th, cuts, A in cases():
        for depth in (3, 4, 5, 6):
            e = rng.normal(size=A.shape) + 1j*rng.normal(size=A.shape)
            e /= norm(e)
            left = adaptive(rng, H, cuts, A, depth)
            right = adaptive(rng, H, cuts, e, depth)
            Y = np.stack(left).reshape(len(left), -1).T
            W = np.stack(right).reshape(len(right), -1).T
            mass_error = max(abs(norm(Y)**2 - norm(A)**2), abs(norm(W)**2-1))
            assert mass_error < 1e-10
            # Use random row projectors and a deliberately modest threshold in small volume.
            J = []
            Z = []
            for i, x in enumerate(left):
                u = rng.normal(size=len(x)) + 1j*rng.normal(size=len(x))
                u /= norm(u)
                y = np.outer(u, u.conjugate()) @ x
                if norm(x) > 1e-12 and norm(y) >= .2*norm(x):
                    J.append(i)
                Z.append(y.ravel())
            F = np.stack(Z, axis=1)
            # Each parent is allowed to choose a different successful continuation.
            # The unselected sibling is a leaf of zero weight in the conditional law.
            graft = []
            for x in left:
                b = x
                for _ in range(3):
                    c = cuts[rng.integers(len(cuts))]
                    b = max(split(unitary(H,rng.uniform(-1,1)), b, c, True), key=norm)
                u = rng.normal(size=len(x)) + 1j*rng.normal(size=len(x))
                u /= norm(u)
                out = norm(np.outer(u,u.conjugate())@b)**2
                graft.append(out if norm(x)>1e-12 and out >= .04*norm(b)**2 else 0.)
            m = 2*depth+1
            L = A.copy()
            ll, ys, pp, ss = [], [], [], []
            # Free interaction picture. The two tests can differ at each time.
            def proj(U, c, x):
                return dag(U) @ selected(U@x@dag(U), c, True) @ U
            for i in range(m):
                U = unitary(H, (i+1)*.37)
                indices = sorted(rng.integers(len(cuts), size=2))
                pp.append((U, cuts[indices[0]]))
                ss.append((U, cuts[indices[1]]))
                ll.append(L)
                nxt = proj(*pp[-1], L)
                ys.append(L-nxt)
                L = nxt
            R = e.copy()
            ws, rs = [None]*m, [None]*m
            for i in reversed(range(m)):
                w = proj(*ss[i], R)
                ws[i] = w
                R = R-w
                rs[i] = R
            leak = max(abs(norm(L)**2 + sum(norm(x)**2 for x in ys)-norm(A)**2),
                       abs(norm(R)**2 + sum(norm(x)**2 for x in ws)-1))
            val = np.vdot(e, A)
            mat = np.array([[np.vdot(w, y) for y in ys] for w in ws])
            back = np.array([np.vdot(w, y) for w, y in zip(rs, ys)])
            direct = np.vdot(e,L)+back.sum()+np.trace(mat)+np.tril(mat,-1).sum()
            full = np.vdot(e,L)+sum(np.vdot(R,y) for y in ys)+mat.sum()
            check = max(abs(back[i]-(np.vdot(rs[i],ll[i])-np.vdot(rs[i],proj(*pp[i],ll[i]))))
                        for i in range(m))
            assert max(abs(direct-val), abs(full-val), leak, check) < 1e-10
            for k in (1, 2):
                idx = [i for i in range(2**depth) if i.bit_count() <= k]
                z = F[:,idx]
                q = norm(z)**2
                pi = np.zeros(2**depth)
                pi[idx] = (abs(z)**2).sum(0)/q
                G = 0.
                for _ in range(depth):
                    G += np.sqrt(pi[0::2]*pi[1::2]).sum()
                    pi = pi[0::2]+pi[1::2]
                ratio = nuclear(dag(W)@z)/np.sqrt(q)
                bad = sorted(set(idx).intersection(J))
                P = norm(Y[:, bad])**2
                diag = abs(np.diag(dag(W[:,bad])@Y[:,bad])).sum()
                assert .04*P <= q+1e-10
                assert G <= np.sqrt(depth*k)+1e-10 and ratio <= 1+1e-10
                assert diag <= np.sqrt(P)+1e-10
                cells = [i for i in range(m) if (i+1)%(k+1)]
                b = np.sqrt(sum(norm(ys[i])**2 for i in cells))
                matched = abs(np.diag(mat)[cells]).sum()
                offdiag = sum(abs(mat[i+1:,i].sum()) for i in cells)
                assert matched <= b+1e-10 and offdiag <= 2*np.sqrt(len(cells))*b+1e-10
                good = [i for i in idx if graft[i]>0]
                gq = sum(graft[i] for i in good)
                gp = norm(Y[:,good])**2
                assert .04*gp/8 <= gq+1e-10
                pi = np.zeros(2**depth)
                if gq:
                    pi[good]=np.array(graft)[good]/gq
                expanded = np.zeros((2**depth,8))
                expanded[np.arange(2**depth),rng.integers(8,size=2**depth)] = pi
                def charge(pi):
                    total=0.
                    while len(pi)>1:
                        total+=np.sqrt(pi[0::2]*pi[1::2]).sum()
                        pi=pi[0::2]+pi[1::2]
                    return total
                diff = abs(charge(pi)-charge(expanded.ravel()))
                assert diff<1e-10 and charge(pi)<=np.sqrt(depth*k)+1e-10
                # Distinct vertices, plus duplicate requests. Verify level-set packing.
                requests = [(i,float(.2+(7*i % 13)/9.)) for i in range(1,2**(depth+1))]
                requests += [(2,.31),(2,.29),(5,.57)]
                high = {0:0.}
                segments = []
                for i,w in requests:
                    # Place duplicates by regrouping in parent-before-child order below.
                    high[i]=0.
                for i,w in sorted(requests):
                    a = max(high[i],high[i//2])
                    high[i]=a+w
                    segments.append((a,a+w,i))
                Ht = max(high.values())
                pts = sorted(set(z for a,b,i in segments for z in (a,b)))
                def covers(x,y):
                    while y>x:
                        y//=2
                    return y==x
                integrated = 0.
                for a,b in zip(pts,pts[1:]):
                    active = [i for start,end,i in segments if start<=a<end]
                    assert all(not covers(x,y) for j,x in enumerate(active) for y in active[j+1:])
                    integrated+=(b-a)*sum(2.**(1-i.bit_length()) for i in active)
                total=sum(w*2.**(1-i.bit_length()) for i,w in requests)
                assert abs(total-integrated)<1e-10 and total<=Ht+1e-10
                yield (*data,depth,k,len(idx),q,G,G/np.sqrt(depth*k),ratio,P,
                       diag/max(np.sqrt(P),1e-14),mass_error,m,abs(direct-val),abs(full-val),
                       leak,check,matched/max(b,1e-14),offdiag/max(2*np.sqrt(len(cells))*b,1e-14),
                       gq,gp,diff,.04*gp/max(8*gq,1e-14),total/Ht,abs(total-integrated))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--save",action="store_true")
    opt = parser.parse_args()
    store("frontiers",simulate(),opt.save)
