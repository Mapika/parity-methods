from random import Random

def make(n,h,seed):
    """Undirected cycle plus distinct random chords. Each pair of auxiliary
    coordinates is assigned a random subset of edges. One occurrence per
    pair omits its second coordinate. Every edge gets a private bit."""
    rng=Random(seed)
    edges={(j,(j+1)%n) if j+1<n else (0,j) for j in range(n)}
    while len(edges)<n+n//2:
        i,j=sorted(rng.sample(range(n),2))
        edges.add((i,j))
    edges=sorted(edges);rng.shuffle(edges)
    rows=[]
    for j,(u,v) in enumerate(edges):
        g=j%h if j<3*h else rng.randrange(h)
        rows.append([u,v,n+2*g,n+2*h+j]+([n+2*g+1] if j>=h else []))
    m=n+2*h+len(rows)
    ids=list(range(m));rng.shuffle(ids)
    rows=[[ids[v] for v in e] for e in rows]
    rng.shuffle(rows)
    weights=rng.sample(range(650000,950001),m)
    return rows,weights,ids

def encode(rows,a,K):
    return '\n'.join(' '.join(map(str,row)) for row in [[len(rows),len(a),K],a]+[[len(e)]+e for e in rows])+'\n'

if __name__=='__main__':
    import sys
    n,h,K=map(int,sys.argv[1:]);print(encode(*make(n,h,781+n)[:2],K),end='')
