"""Exhaustive exact checks for the group and affine arguments. No floats."""
from itertools import product, permutations, combinations
from math import prod
from fractions import Fraction as F

def compact():
    # Use twice the real-valued matrix coefficients on S3 x S3. The first
    # two use the sum-zero representation on differences of basis vectors.
    perm=list(permutations(range(3)))
    def single(g):
        v=[0,1,-1]
        return v[g[0]]-v[g[1]]
    def sign(g):
        return 2*(-1)**sum(g[i]>g[j] for i,j in combinations(range(3),2))
    def values(g,h):
        # tr(U(g)^* U(h))/2 is the coefficient on an entangled vector.
        return (single(g),single(h),sum(i==j for i,j in zip(g,h))-1,sign(g),sign(h))
    functions=list(zip(*(values(g,h) for g,h in product(perm,repeat=2))))
    supports=(1,2,3,1,2)
    assert all(sum(x)==0 for x in functions)
    # Activities i*n/16. All angular quantities used in the test have
    # rational tangent and rational squared cosine.
    z=(3,-4,5,-2,1)
    def mul(y,x):return (y[0]*x[0]-y[1]*x[1],y[1]*x[0]+y[0]*x[1])
    def norm(x):return x[0]**2+x[1]**2
    checks=0
    for B in range(32):
        states=[(1,0)]*36; angles=[(1,0)]*2
        for j in range(5):
            if (B>>j)&1:
                states=[mul(y,(32,z[j]*v)) for y,v in zip(states,functions[j])]
                for i in range(2):
                    if (supports[j]>>i)&1:
                        angles[i]=mul(angles[i],(16,abs(z[j])))
        Z=tuple(map(sum,zip(*states)))
        assert all(0<=im<=re for re,im in angles)
        assert F(norm(Z),(36*32**B.bit_count())**2)>=prod(F(a[0]**2,norm(a)) for a in angles)
        for j,v in enumerate(functions):
            moment=tuple(sum(h[t]*u for h,u in zip(states,v)) for t in (0,1))
            for i,(re,im) in enumerate(angles):
                if (supports[j]>>i)&1:
                    assert norm(moment)*re**2<=4*norm(Z)*im**2
                    checks+=1
    print('S3 x S3: 32 exact cosine bounds and',checks,'active-coordinate moment bounds')

def six():
    # K_3,3, a finite cubic graph. Check all rows with all possible pins.
    # This is not a finite-size test of asymptotic expansion.
    cases=0
    for i in range(6):
        N=[j for j in range(6) if j!=i]
        lookup={}
        for spin in product([-1,1],repeat=5):
            exponent=sum(s for j,s in zip(N,spin) if (j<3)!=(i<3))
            odds=F(3,2)**(2*prod(spin))*F(33,32)**(2*exponent)
            lookup[spin]=(odds-1)/(odds+1)
        for k in range(5):
            assert min(abs(lookup[x]-lookup[x[:k]+(-x[k],)+x[k+1:]])/2 for x in lookup)>F(3,10)
        for pins in product([-1,0,1],repeat=5):
            a=[v for x,v in lookup.items() if all(not p or p==s for p,s in zip(pins,x))]
            k=1
            while k<len(a):
                for j in range(0,len(a),2*k):
                    for l in range(j,j+k):
                        a[l],a[l+k]=a[l]+a[l+k],a[l]-a[l+k]
                k*=2
            assert sum(map(abs,a))<len(a)
            cases+=1
    print(cases,'exact pinned Walsh norms below one; all five individual influences exceed 0.30')

def histories():
    # Compare every output distribution on all starts, averaging over
    # *unrevealed* fair values. Compute the image directly as a set.
    schedules=collapsed=0
    records=[(i,mask) for i in range(2) for mask in (None,0,1<<(1-i))]
    for seq in product(records,repeat=5):
        S={0,1,2,3}
        for i,m in reversed(seq):
            if m is None:S={x for x in S if not (x>>i)&1}
            else:S={(x^(m|(1<<i))) if (x>>i)&1 else x for x in S}
        rows=[]
        for start in range(4):
            states=[start]
            for t,(i,m) in enumerate(seq):
                states=[(x&~(1<<i))|(v<<i) for x in states for v in
                        ([0,1] if m is None else [((x&m).bit_count()+t)%2])]
            rows.append(tuple(states.count(y) for y in range(4)))
        assert (S=={0})==(len(set(rows))==1)
        schedules+=1;collapsed+=int(S=={0})
    print(schedules,'explicit fair-coin histories;',collapsed,'with a common conditional output law')

if __name__=='__main__':
    compact()
    six()
    histories()
