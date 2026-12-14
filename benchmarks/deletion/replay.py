"""Regenerate the measured order-eight inputs without trusting the cached labels.
The wall interval includes generation, incidence refinement, encoding, process
launch, C++ calculation, rational certification and checks against saved files."""
import csv, json, hashlib, subprocess, time, sys
from fractions import Fraction as F
from pathlib import Path
from cases import refine, decimal
from makecase import make, encode
from cubic import cubic

REF = Path(__file__).resolve().parent / "reference"

def verify(family,r):
    start=time.perf_counter()
    n=int(r['n'])
    if family=='A':
        rows,w,perm=make(n,5,781+n)
        name='active'; width=5; q=F(48,1000); hubs=perm[n:n+10]
    else:
        rows,w,perm=cubic(n,3)
        name='cubic'; width=6; q=F(60,1000); hubs=perm[3*n:]
    m=len(w)
    assert (len(rows),m)==(int(r['checks']),int(r['columns']))
    assert len(set(w))==m and 650000<=min(w)<=max(w)<=950000
    assert max(map(len,rows))==width
    col=[set() for _ in w]
    for i,row in enumerate(rows):
        for j in row:col[j].add(i)
    assert len({frozenset(c) for c in col})==m
    assert min(map(len,col))==int(r['min_degree'])>0
    c=max(map(len,col))
    assert c==int(r['c']) and (min(w)*width*100)**2*c>(46*10**8)**2
    assert refine(rows,m)==int(r['refinement'])>0
    if family=='A':
        for u,v in zip(hubs[::2],hubs[1::2]):
            i,=col[u]^col[v]
            assert any(col[j]=={i} for j in rows[i])
    else:
        assert min(len(col[u]^col[v]) for u in hubs for v in hubs if u!=v)==int(r['min_hub_dist'])
        for i in range(0,m,3):
            u,v,t=perm[i:i+3]
            assert not (col[u]^col[v]^col[t])
    data=encode(rows,w,8).encode()
    assert hashlib.sha256(data).hexdigest()==r['sha256']
    before=time.perf_counter()
    process=subprocess.run(['./active'],input=data,capture_output=True,check=True)
    wall=time.perf_counter()-before
    counts=process.stderr.decode().split()
    assert [int(x) for x in counts[:3]]==[int(r[k]) for k in ('visits','pruned','zero_label')]
    coeff=list(map(int,process.stdout.split()))
    saved=json.loads(Path(REF,f'{name}-{n}.json').read_text())
    assert len(coeff)==8 and coeff==saved['coefficients']
    T=sum(F(v,d*10**(8*d)) for d,v in enumerate(coeff,1))
    R=m*q**9/(9*(1-q))
    assert T==F(saved['T']) and R==F(saved['radius'])
    assert decimal(T-R)==r['lower'] and decimal(T+R,True)==r['upper']
    assert F(r['lower'])<=T-R<=T+R<=F(r['upper'])
    total=time.perf_counter()-start
    return [family,n,m,'%.6f'%wall,'%.6f'%total,counts[3],r['lower'],r['upper']]

if __name__=='__main__':
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['family','N','variables','solver_wall_s','pipeline_wall_s','solver_peak_kib','lower','upper'])
    for family,name in [('A','asymmetric'),('B','cubic')]:
        with (REF / (name + '.csv')).open() as stream:
            for r in csv.DictReader(stream):
                if r.get('algorithm','active')=='active':
                    out.writerow(verify(family,r))
                    sys.stdout.flush()
