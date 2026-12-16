"""Independent coefficient controls and measured asymmetric runs.
All arithmetic in the certificate uses integers and fractions.
"""
from makecase import make,encode
from fractions import Fraction as F
import csv,hashlib,random,subprocess,sys,time,json,math
from pathlib import Path
out=Path('output')
def run(rows,a,K,exe='active'):
    data=encode(rows,a,K).encode()
    t=time.perf_counter()
    p=subprocess.run(['./'+exe],input=data,capture_output=True,check=True)
    wall=time.perf_counter()-t
    v,pr,z,rss,internal=p.stderr.decode().split()
    co=list(map(int,p.stdout.split()))
    assert len(co)==K
    return co,dict(sha256=hashlib.sha256(data).hexdigest(),visits=int(v),pruned=int(pr),
                   zero_label=int(z),peak_kib=int(rss),kernel_s=internal,wall_s=f'{wall:.5f}')

def exhaustive(rows,a,K):
    # Direct nullspace enumeration via independently computed reduced rows.
    R=[sum(1<<j for j in row) for row in rows]
    n=len(a);piv={}
    for v in R:
        while v:
            i=v.bit_length()-1
            if i in piv:v^=piv[i]
            else:piv[i]=v;break
    free=[j for j in range(n)if j not in piv]
    assert len(free)<=20
    W=[0]*(K+1)
    for x in range(1<<len(free)):
        mask=sum(1<<j for i,j in enumerate(free) if x>>i&1)
        for j,r in sorted(piv.items()):
            if (mask&r).bit_count()%2:mask|=1<<j
        assert not any((mask&r).bit_count()%2 for r in R)
        d=mask.bit_count()
        if d<=K:W[d]+=math.prod(b for i,b in enumerate(a)if mask>>i&1)
    D=[0]*(K+1)
    for k in range(1,K+1):D[k]=k*W[k]-sum(W[j]*D[k-j] for j in range(1,k))
    return D[1:],W

def check():
    rng=random.Random(137);cases=0
    for t in range(90):
        m=rng.randrange(2,12)
        rows=[rng.sample(range(m),rng.randint(1,min(5,m))) for _ in range(rng.randint(1,11))]
        rows+=[[j] for j in range(m)if not any(j in r for r in rows)]
        a=[rng.randint(-7,7) for _ in range(m)]
        K=7
        ref,_=exhaustive(rows,a,K)
        assert ref==run(rows,a,K)[0]==run(rows,a,K,'inverse')[0]
        cases+=1
    print(cases,'signed, irregular controls agree on both recursions')
    for n,h in [(6,1),(8,2),(10,2),(12,3)]:
        rows,a,_=make(n,h,781+n);K=8
        ref,W=exhaustive(rows,a,len(a))
        assert run(rows,a,K)[0]==ref[:K]
        assert run(rows,a,5,'inverse')[0]==ref[:5]
        T=sum(F(b,k*10**(8*k)) for k,b in enumerate(ref[:K],1))
        value=sum(F(b,10**(8*k)) for k,b in enumerate(W))
        # log W via the positive atanh series and exact geometric remainder.
        x=(value-1)/(value+1);assert 0<=x<1
        L=2*sum(x**(2*i+1)/(2*i+1) for i in range(10))
        U=L+2*x**21/(21*(1-x*x))
        assert T-tail(len(a),K)<=L<=U<=T+tail(len(a),K)
        print(n,h,1<<(n+2*h),'words',float(max(abs(T-L),abs(T-U))),'log discrepancy upper bound')

def refine(rows,m):
    # Bipartite incidence graph. No input labels, colors only distinguish sides.
    adj=[[] for _ in range(m)]+rows
    for i,r in enumerate(rows):
        for v in r:adj[v].append(i+m)
    color=[0]*m+[1]*len(rows);prev=2
    for t in range(1,len(adj)+1):
        ids={};nxt=[]
        for i,r in enumerate(adj):
            key=(color[i],tuple(sorted(color[j] for j in r)))
            nxt.append(ids.setdefault(key,len(ids)))
        if len(ids)==len(adj):return t
        if len(ids)==prev:return -1
        color=nxt;prev=len(ids)
    return -1

def tail(m,K,mult=1):
    # R_5 = tan(pi/16) > 0.1989 and 0.0095/0.1989 < 0.048.
    q=F(48,1000)*mult
    return m*q**(K+1)/((K+1)*(1-q))

def decimal(x,up=False,s=16):
    z=x*10**s;v=-(-z.numerator//z.denominator) if up else z.numerator//z.denominator
    return ('-' if v<0 else '')+str(abs(v)//10**s)+'.'+str(abs(v)%10**s).zfill(s)

def measure():
    out.mkdir(exist_ok=True)
    records=[];expected={}
    for n in (1024,4096,16384,65536):
        h=5;rows,a,perm=make(n,h,781+n);m=len(a)
        assert len(set(a))==m and min(a)>=650000 and max(a)<=950000
        degree=[0]*m
        for row in rows:
            for j in row:degree[j]+=1
        c=max(degree);assert 5==max(map(len,rows))
        assert min(a)**2*25*c*100**2 > 46**2*10**16
        rounds=refine(rows,m);assert rounds>0,(n,rounds)
        # Each hub pair plus one private column gives a cubic word.
        hub3=0
        for t in range(h):
            i,j=perm[n+2*t:n+2*t+2]
            odd=[r for r in rows if (i in r)!=(j in r)]
            assert len(odd)==1
            v,=[v for v in odd[0] if degree[v]==1]
            hub3+=a[i]*a[j]*a[v]
        assert len(set(tuple(r) for r in rows))==len(rows)
        for exe,K in [('active',8)]+([('inverse',6)]if n<=4096 else []):
            co,meta=run(rows,a,K,exe)
            assert co[:2]==[0,0] and co[2]>=3*hub3>0
            if n in expected:assert co==expected[n][:K]
            else:expected[n]=co
            T=sum(F(v,d*10**(8*d)) for d,v in enumerate(co,1))
            R=tail(m,K)
            (out/f'{exe}-{n}.json').write_text(json.dumps(dict(n=n,h=h,K=K,
                coefficients=co,hub_triples=hub3,T=str(T),radius=str(R)),indent=2)+'\n')
            item=dict(n=n,checks=len(rows),columns=m,c=c,min_degree=min(degree),
                min_weight=min(a)/1e8,max_weight=max(a)/1e8,BR=0.46/(5*math.sqrt(c)),
                refinement=rounds,algorithm=exe,K=K,estimate=decimal(T),err=decimal(R,True),
                lower=decimal(T-R),upper=decimal(T+R,True),stress_err=decimal(tail(m,K,16),True),**meta)
            records.append(item);print(item,flush=True)
            with (out/'asymmetric.csv').open('w',newline='')as f:
                w=csv.DictWriter(f,fieldnames=records[0]);w.writeheader();w.writerows(records)
if __name__=='__main__':
    if sys.argv[1]=='run':measure()
    elif sys.argv[1]=='check':check()
    else:raise ValueError(sys.argv[1])
