"""Backward rank test, perfect sampling and small exact transition-matrix checks."""
import os
for k in ['OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS']:os.environ[k]='1'
from walk import Model,exact,walsh,sign,bits
from tables import save
import random,math,time
import numpy as np

def reduce_basis(cols):
    b={}
    for x in cols:
        while x:
            t=x.bit_length()-1
            if t not in b:
                b[t]=x;break
            x^=b[t]
    return list(b.values())

def update(basis,site,toggle):
    # toggle includes the selected spin. None denotes a fair coin whose value is unobserved.
    i=1<<site
    v=next((x for x in basis if x&i),None)
    if v is None:return basis
    others=[x^v if x&i else x for x in basis if x!=v]
    if toggle is None:return others
    return reduce_basis(others+[v^toggle])

def perfect(n,rows,rng):
    basis=[1<<i for i in range(n)]
    records=[]
    while basis:
        i=rng.randrange(n);row=rows[i]
        move=row.draw(rng) if rng.random()<row.mass else None
        records.append((i,move))
        basis=update(basis,i,None if move is None else move[0])
    # Generate fresh coin values only after the rank test. Arbitrary initial state.
    x=0
    for i,move in reversed(records):
        if move is None:x=(x&~(1<<i))|(rng.randrange(2)<<i)
        else:
            t,sg=move
            if sg.real*sign(t&x)<0:x^=1<<i
    return x,len(records)

def matrix_check(n,J):
    m=Model(J,n)
    rows=[m.table(i)[1] for i in range(n)]
    rho=m.norm();N=1<<n
    h=walsh([J.get(a,0.) for a in range(N)])
    pi=np.exp(h);pi/=pi.sum()
    P=np.zeros((N,N));M=np.zeros_like(P)
    for x in range(N):
        for i,row in enumerate(rows):
            z=x^(1<<i)
            p=1/(1+math.exp(h[z]-h[x]))
            P[x,x]+=p/n;P[x,z]+=(1-p)/n
            p=.5*(1+sum(sg.real*sign(x&t) for t,sg in m.table(i)[0].items()))
            M[x,x]+=p/n;M[x,z]+=(1-p)/n
    assert np.max(abs(P-M))<1e-14 and rho<1
    tmax=math.ceil(n*math.log(4*n)/(1-rho))
    def tv(t):return np.abs(np.linalg.matrix_power(P,t)-pi[None,:]).sum(1).max()/2
    lo=0;hi=tmax
    while lo+1<hi:
        mid=(lo+hi)//2
        if tv(mid)>.25:lo=mid
        else:hi=mid
    assert tv(tmax)<=.25+1.e-12
    return rows,pi,rho,tmax,hi
def exhaustive():
    # Compare dual rank stopping to forward affine row rank for every schedule of length 4.
    from itertools import product
    count=0
    n=3
    for seq in product([(i,t) for i in range(n) for t in (None,1<<i,7,(1<<i)|(1<<((i+1)%n)))],repeat=4):
        b=[1,2,4]
        for i,t in reversed(seq): b=update(b,i,t)
        a=[1,2,4]
        for j,(i,t) in enumerate(seq):
            if t is None:a[i]=1<<(n+j)
            else:
                z=0
                for h in bits(t^(1<<i)):z^=a[h]
                a[i]=z
        assert len(b)==len(reduce_basis(a))-len(reduce_basis([x>>n for x in a]))
        count+=1
    return count
def main():
    print('exhaustive',exhaustive())
    rng=random.Random(1445);out=[]
    for n in range(3,10):
        for regime in ['parity','mixed']:
            J={(1<<n)-1:.68}
            if regime=='mixed':
                J[(1<<n)-1]=-.22
                for i in range(n):
                    J[1<<i]=rng.choice([-.1,.1])
                    J[(1<<i)|(1<<((i+1)%n))]=rng.choice([.12,-.12])
            rows,pi,rho,tmax,t=matrix_check(n,J)
            draws=20000 if n==6 else 2000
            samples=[perfect(n,rows,rng) for _ in range(draws)]
            emp=np.bincount([x for x,k in samples],minlength=1<<n)/draws
            out.append(dict(n=n,kind=regime,dobrushin=(n-1)*math.tanh(.68) if regime=='parity' else '',
                rho=rho,quarter_bound=tmax,quarter_exact=t,draws=draws,mean_updates=np.mean([k for x,k in samples]),
                expected_bound=n*sum(1/j for j in range(1,n+1))/(1-rho),parity_error=abs(walsh(emp-pi)[-1])/2))
    save('rank',out)
    for x in out[-2:]:print(x)
if __name__=='__main__':main()
