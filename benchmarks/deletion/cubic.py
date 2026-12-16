"""Second family with no degree-one columns or near-copy hubs."""
from cases import run,refine,exhaustive,decimal,F,out
import csv,math,json,random
def cubic(n,h):
    assert n%2==0 and n>=6
    g=random.Random(599001+n)
    cycle=[(j,(j+1)%n)for j in range(n)]
    p=list(range(n))
    while True:
        g.shuffle(p)
        matching=list(zip(p[::2],p[1::2]))
        if all(abs(i-j)not in (1,n-1)for i,j in matching):break
    edges=cycle+matching;g.shuffle(edges)
    use=[g.sample(range(3),3) for _ in range(n)]
    rows=[]
    def pair(j,d):return [3*j+k for k in range(3) if k!=d]
    for j,(u,v) in enumerate(edges):
        t=n+g.randrange(h);r=g.randrange(3)
        rows.append(pair(u,use[u].pop())+pair(v,use[v].pop())+pair(t,r))
    m=3*(n+h);perm=g.sample(range(m),m)
    a=g.sample(range(650000,950001),m)
    return [[perm[i]for i in r]for r in rows],a,perm

def verify():
    for n,h in [(6,1),(8,1),(10,1)]:
        rows,a,_=cubic(n,h)
        ref,_=exhaustive(rows,a,8)
        assert run(rows,a,8)[0]==ref
        print(n,'cubic exact OK')

def experiment():
    out.mkdir(exist_ok=True)
    rec=[]
    for n in (1024,4096,16384):
        h=3
        rows,a,perm=cubic(n,h)
        rounds=refine(rows,len(a));assert rounds>0
        C=[set()for _ in a]
        for j,r in enumerate(rows):
            for i in r:C[i].add(j)
        assert min(map(len,C))==2 and len({frozenset(c)for c in C})==len(a)
        assert all(not(C[perm[i]]^C[perm[i+1]]^C[perm[i+2]]) for i in range(0,len(a),3))
        big=[C[j]for j in perm[n*3:]]
        md=min(len(t^v) for i,t in enumerate(big) for v in big[:i])
        c=max(map(len,C))
        assert min(a)**2*36*c*100**2 > 46**2*10**16
        K=8
        co,meta=run(rows,a,K)
        assert co[:2]==[0,0] and co[2]>=3*sum(math.prod(a[perm[j]]for j in range(i,i+3)) for i in range(0,len(a),3))
        T=sum(F(b,d*10**(8*d)) for d,b in enumerate(co,1))
        q=F(60,1000);R=len(a)*q**(K+1)/((K+1)*(1-q))
        (out/f'cubic-{n}.json').write_text(json.dumps(dict(n=n,h=h,K=K,
            coefficients=co,T=str(T),radius=str(R)),indent=2)+'\n')
        item=dict(n=n,checks=len(rows),columns=len(a),c=c,min_hub_dist=md,min_degree=2,
                  min_weight=min(a)/1e8,max_weight=max(a)/1e8,BR=.46/(6*math.sqrt(c)),refinement=rounds,
                  estimate=decimal(T),err=decimal(R,True),lower=decimal(T-R),upper=decimal(T+R,True),**meta)
        print(item,flush=True);rec.append(item)
        with (out/'cubic.csv').open('w',newline='')as f:
            w=csv.DictWriter(f,fieldnames=rec[0]);w.writeheader();w.writerows(rec)
if __name__=='__main__':
    import sys
    if sys.argv[1]=='run':experiment()
    elif sys.argv[1]=='check':verify()
    else:raise ValueError(sys.argv[1])
