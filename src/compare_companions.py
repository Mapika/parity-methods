"""Check the companion replay against the archived CSVs, excluding elapsed times."""
from pathlib import Path
import csv,math
reference = Path(__file__).resolve().parents[1] / "data" / "reference"
for name in "bias bias_limit gl_recovery quantum_dense quantum_mc quantum_ordered quantum_zeros rank sparse_recovery twist uniform_zeros".split():
    ref = reference / (name + ".csv")
    new = Path("build/companions",ref.name)
    def rows(file):
        with file.open() as f:return list(csv.DictReader(f))
    x,y=rows(ref),rows(new)
    assert len(x)==len(y)>0
    for i,(r,t) in enumerate(zip(x,y)):
        assert r.keys()==t.keys()
        for k in r:
            if k in ('seconds','elapsed','time_s') or r[k]==t[k]:continue
            u,v=float(r[k]),float(t[k])
            assert math.isclose(u,v,rel_tol=1e-8,abs_tol=1e-10),(ref,i,k,u,v)
    print(ref.name,len(x),'rows reproduced (excluding runtime)')
