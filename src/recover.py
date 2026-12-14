"""Recover a hidden parity basis under arbitrary invertible binary scrambling.
All inputs are pairs (nonzero bitmask, coefficient). No support ordering is used.
The theorem requires disjoint heavy triangles and both weak lifts at each site.
"""
from collections import defaultdict
from functools import reduce
from itertools import product
from operator import xor
from random import Random
from time import perf_counter
from tables import save
from recovery_masks import build,explicit
import numpy as np

def require(test):
    if not test:raise ValueError('input fails the promised structure')

class Linear:
    def __init__(self):self.pivots={}
    def insert(self,x,c=0):
        while x:
            t=x.bit_length()-1
            if t not in self.pivots:
                self.pivots[t]=x,c
                return True
            a,b=self.pivots[t];x^=a;c^=b
        return False
    def normal(self,x):
        residual=0;c=0
        while x:
            t=x.bit_length()-1
            if t in self.pivots:
                a,b=self.pivots[t];x^=a;c^=b
            else:
                residual|=1<<t;x^=1<<t
        return residual,c

def recover(items,n,threshold=1.):
    """Return pairs of lifted root and parity labels, heavy triples and residual edges."""
    items=list(items);coef=dict(items)
    require(len(items)==len(coef) and all(0<a<1<<(3*n) and c for a,c in items))
    heavy={a for a,c in items if abs(c)>threshold}
    require(len(heavy)==3*n)
    H=Linear()
    for a in heavy:H.insert(a)
    require(len(H.pivots)==2*n)
    classes=defaultdict(list)
    for a,c in items:
        if a not in heavy:
            u,_=H.normal(a);require(u!=0)
            classes[u].append(a)
    singles=[];doubles=[]
    for u,a in classes.items():
        require(len(a) in (1,2))
        if len(a)==2:doubles.append((u,a))
        else:singles.append((u,a[0]))
    require(len(doubles)==n)
    U=Linear()
    for i,(u,pair) in enumerate(doubles):require(U.insert(u,1<<i))
    roots={};edges={}
    for u,label in singles:
        v,c=U.normal(u)
        require(not v and c.bit_count()==2)
        i=(c&-c).bit_length()-1;j=c.bit_length()-1
        matches=[(a,b) for a,b in product(doubles[i][1],doubles[j][1]) if a^b==label]
        require(len(matches)==1)
        x,y=matches[0]
        require(roots.setdefault(i,x)==x and roots.setdefault(j,y)==y)
        edges[frozenset((x,y))]=coef[label]
    require(len(roots)==n)
    groups={};used=set()
    for i,(u,(s,t)) in enumerate(doubles):
        a=s^t;x=roots[i]
        require(a in heavy)
        b=next((v for v in heavy if (v^a) in heavy),None)
        require(b is not None and not used.intersection((a,b,a^b)))
        used.update((a,b,a^b))
        groups[x]=(a,b,a^b)
    require(used==heavy)
    return groups,edges

def marginal_fields(groups,C):
    fields={}
    for x,(a,b,c) in groups.items():
        def f(s):return np.logaddexp.reduce([C[a]*u+C[b]*v+C[c]*u*v+C[x^a]*s*u for u,v in product((1,-1),repeat=2)])
        fields[x]=C[x]+.5*(f(1)-f(-1))
    return fields

def random_basis(n,rng):
    # Rejection sampling builds a uniform ordered basis over GF(2).
    H=Linear();rows=[]
    while len(rows)<n:
        v=rng.getrandbits(n)
        if H.insert(v):rows.append(v)
    return rows

def trial(side,seed):
    e,j,nb,t,h,d,u,pp,pm=build(side,seed);n=side**2;rng=Random(seed+18)
    B=random_basis(3*n,rng)
    mask=lambda a:reduce(xor,(B[i] for i in a),0)
    items=[(mask(a),w) for a,w in explicit(nb,h,d)]
    rng.shuffle(items);C=dict(items)
    start=perf_counter();groups,edges=recover(items,n)
    out=marginal_fields(groups,C);elapsed=perf_counter()-start
    assert len(edges)==len(e) and set(groups)==set(B[:n])
    assert all(edges[frozenset((B[a],B[b]))]==w for (a,b),w in zip(e,j))
    assert all(groups[B[i]][0]==mask([i,n+i]+[v for v,_ in nb[i]]) for i in range(n))
    err=max(abs(out[B[i]]-u[i]) for i in range(n))
    assert err<1e-12
    # Deliberately break the recovery promise by removing one of the two weak lifts.
    altered=[(m,v) for m,v in items if m!=B[0]]
    try:recover(altered,n)
    except ValueError:pass
    else:raise AssertionError('missing lift was accepted')
    return dict(side=side,seed=seed,spins=3*n,terms=len(items),mean_support=sum(m.bit_count() for m,w in items)/len(items),seconds=elapsed,fields_matched=n,edges_matched=len(e),max_error=err,missing_lift_rejected=True)

if __name__=='__main__':
    rows=[]
    for side in [4,8,16,24,32]:
        for seed in [809,811,813]:
            rows.append(trial(side,seed))
            print(rows[-1],flush=True);save('gl_recovery',rows)
