"""Independent dense, anticommuting and stochastic checks for pauli.py."""
import os
for k in ['OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS']:os.environ[k]='1'
from pauli import *
import numpy as np
from scipy.linalg import expm
from itertools import product
import csv,time
def save(name,rows):
    with open(name+'.csv','w',newline='') as f:
        out=csv.DictWriter(f,fieldnames=rows[0]);out.writeheader();out.writerows(rows)

def mat(p,n):
    x,z=p
    I=np.eye(2);X=I[::-1];Z=I.copy();Z[1,1]=-1;Y=1j*X@Z
    a=np.ones((1,1))
    for j in range(n):a=np.kron(a,[I,X,Z,Y][((x>>j)&1)+2*((z>>j)&1)])
    return a
def dense(P,v,n):
    u=np.eye(1<<n,dtype=complex)
    for row in v:
        h=sum(c*mat(p,n) for p,c in zip(P,row))
        u=u@expm(h/len(v))
    return u

def small():
    rng=np.random.default_rng(5991)
    rows=[]
    for n in range(1,6):
        allp=[(x,z) for x in range(1<<n) for z in range(1<<n)]
        stack=np.array([mat(p,n) for p in allp])
        for k in range(12):
            p=[allp[t] for t in rng.choice(np.arange(1,len(allp)),min(2*n+3,len(allp)-1),replace=False)]
            for j in range(10):
                u=allp[rng.integers(len(allp))];v=allp[rng.integers(len(allp))]
                m,ph=mul(u,v)
                assert np.allclose(mat(u,n)@mat(v,n),mat(m,n)*ph)
            f=np.exp(2j*np.pi*rng.random((1+k%4,len(p))))
            l=max(sum(((x|z)>>j)&1 for x,z in p) for j in range(n))
            w=.5/math.sqrt(max(n,2))/l
            U=dense(p,f*w,n);tr=U.trace()
            mm=np.einsum('ijk,kj->i',stack,U)/tr
            a=1/math.sqrt(max(n,2));logZ=math.log(abs(tr)/(1<<n))
            assert abs(mm[1:]).max()<=a and logZ>=-w*len(p)*a-1e-12
            rows.append(dict(n=n,t=k,slices=len(f),max_moment=max(abs(mm[1:])),a=a,log_abs=logZ,lower=-w*len(p)*a))
    save('quantum_dense',rows)

def clique(k):
    P=[[0,0] for _ in range(k+1)];t=0
    for i in range(k+1):
        for j in range(i+1,k+1):
            P[i][0]|=1<<t;P[j][1]|=1<<t;t+=1
    return list(map(tuple,P))

def test():
    out=[]
    for k in [1,2,3,7,15,31,63,127]:
        P=clique(k);n=(k+1)*k//2
        assert all(anti(p,q) for p in P for q in P if p!=q)
        assert all((p[0]|p[1]).bit_count()==k for p in P)
        assert all(sum((x|z)>>i&1 for x,z in P)==2 for i in range(n))
        t=math.pi/(2*math.sqrt(k+1))
        res=abs(dense(P,[[1j*t]*len(P)],n).trace())/(1<<n) if k<=3 else ''
        out.append(dict(k=k,n=n,L_at_zero=2*t,dense_residual=res))
    save('quantum_zeros',out)
    rows=[]
    for k in [1,2,4,8,16,32,64,128]:
        p=clique(k)
        a=1/math.sqrt(max(3,k));w=a/4
        model=Dyson(p,[w]*len(p),a,81+k)
        f=lambda j,t:1j
        N=60000
        start=time.perf_counter();z=np.array([model.logdraw(f) for _ in range(N)])
        truth=np.log(np.cos(math.sqrt(k+1)*w))
        rows.append(dict(k=k,n=k*(k+1)//2,truth=truth,est=z.real.mean(),SE=z.std()/math.sqrt(N),error=abs(z.mean()-truth),calls=model.calls/N,poisson=model.twist_count,subtractions=model.pairs,N=N,seconds=time.perf_counter()-start))
    save('quantum_mc',rows)
    for z in rows:print('clique',z['k'],z['est'],z['truth'],z['error']/z['SE'],z['calls'])

def ordered():
    rows=[]
    cases=[['X','Y','Z'],['XI','ZZ','YX','IY','YY'],['ZXI','XYZ','YYI','IXX','IIY','XZI']]
    for j,words in enumerate(cases):
        n=len(words[0]);P=list(map(parse,words));rng=np.random.default_rng(98+j)
        w=.27/max(sum(((x|z)>>i)&1 for x,z in P) for i in range(n))
        a=.49
        for m in [1,3]:
            vals=np.exp(1j*rng.uniform(-np.pi,np.pi,(m,len(words))))
            u=dense(P,w*vals,n);target=cmath.log(u.trace()/(1<<n))
            f=lambda k,t:vals[min(m-1,int(t*m)),k]
            d=Dyson(P,[w]*len(words),a,919+j+5*m)
            for typ in ['log','moment']:
                N=150000
                d.calls=d.twist_count=d.pairs=0
                if typ=='log':
                    obs=target
                    z=np.array([d.logdraw(f) for _ in range(N)])
                else:
                    obs=np.trace(mat(P[0],n)@u)/u.trace()
                    z=np.array([a*d.query(P[0],f) for _ in range(N)])
                se=z.std(ddof=1)/math.sqrt(N)
                rows.append(dict(n=n,slices=m,query=typ,target_real=obs.real,target_imag=obs.imag,mc_real=z.mean().real,mc_imag=z.mean().imag,SE=se,error=abs(obs-z.mean()),zscore=abs(obs-z.mean())/se,N=N,calls=d.calls/N))
                print('ordered',n,m,typ,rows[-1]['zscore'])
    save('quantum_ordered',rows)
if __name__=='__main__':small();test();ordered()
