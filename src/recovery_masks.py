"""Residual and mask generator shared by the two recovery tests."""
import numpy as np
from math import exp
K=5.5
def build(side,seed):
    rng=np.random.default_rng(seed)
    n=side**2;r=np.arange(n)
    edges=np.array([(int(i),int(i)+1) for i in r if (i+1)%side]+[(int(i),int(i)+side) for i in r[:-side]],dtype=int)
    j=rng.choice([-.063,.063],size=len(edges))
    nbr=[[] for i in r]
    for (u,v),w in zip(edges,j):
        nbr[u].append((v,w));nbr[v].append((u,w))
    t=(side//2)*side+side//2
    h=rng.uniform(-.135,.135,size=n)
    d=rng.uniform(-.045,.045,size=n);d[t]=.43
    # a=x y prod_N x, b=x z prod_N x, log factor K(a+b+ab)+d x a.
    # Integrate out a,b. Stable after removing the dominant constant 3K.
    eta=2*exp(-4*K)/(1+exp(-4*K))
    u=h+d+.5*(np.log1p(eta*np.exp(-2*d))-np.log1p(eta*np.exp(2*d)))
    prob=lambda sign:eta*np.exp(-2*d*sign)/(1+eta*np.exp(-2*d*sign))
    return edges,j,nbr,t,h,d,u,prob(1),prob(-1)
def explicit(nbr,h,d):
    n=len(h);factors=[]
    for i,adj in enumerate(nbr):
        star=[int(v) for v,_ in adj]
        factors.extend([([i],h[i]),([i,n+i]+star,K),([i,2*n+i]+star,K),([n+i,2*n+i],K),([n+i]+star,d[i])])
        for v,w in adj:
            if i<v:factors.append(([i,int(v)],w))
    return factors
