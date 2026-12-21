"""Independent exact check of the K(4,6) instance. Exact arithmetic only.
Row = (X,Y,Z,T,H1..H6) in {0,1}^10.  96 counts: for left i, right j, cell (a,b).
Method 1: Farkas certificates (found with z3 as an oracle, VERIFIED here in pure
          Python Fractions) exclude row types; the rest is brute-forced exactly.
Method 2: z3 integer enumeration over all 1024 variables with blocking clauses.
"""
import itertools, sys, json
from fractions import Fraction as F
import z3

L = ['X','Y','Z','T']
DATA = {
 'X': [(7,3,11,3),(9,1,5,9),(10,0,4,10),(8,2,12,2),(1,9,7,7),(2,8,0,14)],
 'Y': [(16,0,2,6),(12,4,2,6),(11,5,3,5),(16,0,4,4),(5,11,3,5),(1,15,1,7)],
 'Z': [(5,4,13,2),(1,8,13,2),(6,3,8,7),(9,0,11,4),(8,1,0,15),(2,7,0,15)],
 'T': [(9,3,9,3),(7,5,7,5),(7,5,7,5),(10,2,10,2),(4,8,4,8),(1,11,1,11)],
}
b = {}
for i,l in enumerate(L):
    for j in range(6):
        for k,(a,c) in enumerate([(0,0),(0,1),(1,0),(1,1)]):
            b[(i,j,a,c)] = DATA[l][j][k]
CELLS = sorted(b)
assert len(CELLS) == 96
ROWS = list(itertools.product((0,1), repeat=10))
def cells(r):
    return [(i,j,r[i],r[4+j]) for i in range(4) for j in range(6)]
# sanity: every edge table sums to 24, single-variable margins agree
for i in range(4):
    for j in range(6):
        assert sum(b[(i,j,a,c)] for a in (0,1) for c in (0,1)) == 24
for i in range(4):
    assert len({b[(i,j,0,0)]+b[(i,j,0,1)] for j in range(6)}) == 1
for j in range(6):
    assert len({b[(i,j,0,1)]+b[(i,j,1,1)] for i in range(4)}) == 1
print("margins consistent; left zeros:", [b[(i,0,0,0)]+b[(i,0,0,1)] for i in range(4)],
      "right ones:", [b[(0,j,0,1)]+b[(0,j,1,1)] for j in range(6)])

# ---------- Method 1: certificates ----------
alive = set(ROWS)      # not yet excluded
possible = set()       # shown to be in support of some rational solution
certs = []
def price(y, r):
    return sum(y[c] for c in cells(r))
def verify_cert(y):
    """pure-Python check: price>=0 on every one of the 1024 rows and y.b == 0.
    Then any nonneg solution x has sum_r price(r) x_r = y.b = 0, so x_r=0 where price>0."""
    assert sum(y[c]*b[c] for c in CELLS) == 0
    killed = []
    for r in ROWS:
        p = price(y, r)
        assert p >= 0
        if p > 0: killed.append(r)
    return killed
def toF(v):
    return F(v.numerator_as_long(), v.denominator_as_long())
while True:
    todo = [r for r in ROWS if r in alive and r not in possible]
    if not todo: break
    r0 = todo[0]
    # primal LP over rationals: is there x>=0, Ax=b, x_r0>=1 ?
    s = z3.Solver()
    xs = {r: z3.Real('x_'+''.join(map(str,r))) for r in alive}
    for r in alive: s.add(xs[r] >= 0)
    by = {c: [] for c in CELLS}
    for r in alive:
        for c in cells(r): by[c].append(xs[r])
    for c in CELLS: s.add(z3.Sum(by[c]) == b[c])
    s.add(xs[r0] > 0)
    if s.check() == z3.sat:
        m = s.model()
        for r in alive:
            if toF(m.eval(xs[r], model_completion=True)) > 0: possible.add(r)
        continue
    # dual certificate
    d = z3.Solver()
    ys = {c: z3.Real('y_%d_%d_%d_%d'%c) for c in CELLS}
    for r in ROWS: d.add(z3.Sum([ys[c] for c in cells(r)]) >= 0)
    d.add(z3.Sum([ys[c] for c in cells(r0)]) >= 1)
    d.add(z3.Sum([ys[c]*b[c] for c in CELLS]) == 0)
    assert d.check() == z3.sat, "no certificate?!"
    m = d.model()
    y = {c: toF(m.eval(ys[c], model_completion=True)) for c in CELLS}
    killed = verify_cert(y)
    assert r0 in killed
    certs.append({ '%d,%d,%d,%d'%c: str(v) for c,v in y.items() if v != 0})
    alive -= set(killed)
print("certificates used:", len(certs), " surviving row types:", len(alive))
json.dump(certs, open(sys.argv[1] if len(sys.argv)>1 else 'certs.json','w'))
S = sorted(alive)
for r in S: print("  ", ''.join(map(str,r[:4])), ''.join(map(str,r[4:])))

# exact brute force over the survivors (pure Python)
ub = {r: min(b[c] for c in cells(r)) for r in S}
sols = []
rem = dict(b)
cell_rows = {c: [r for r in S if c in cells(r)] for c in CELLS}
def dfs(k, x):
    if k == len(S):
        if all(v == 0 for v in rem.values()): sols.append(dict(x))
        return
    r = S[k]; cs = cells(r)
    # cells whose last contributing row is r must be met exactly
    for v in range(min(rem[c] for c in cs), -1, -1):
        for c in cs: rem[c] -= v
        ok = True
        for c in cs:
            later = [q for q in cell_rows[c] if q > r]
            if (not later and rem[c] != 0) or rem[c] > sum(ub[q] for q in later): ok = False; break
        if ok:
            x[r] = v; dfs(k+1, x)
        for c in cs: rem[c] += v
dfs(0, {})
print("Method 1: number of feasible tables =", len(sols))
for t,x in enumerate(sols):
    print(" table", t, "rows:", sum(x.values()))
    for r in S:
        if x[r]: print("    %2d x"%x[r], ''.join(map(str,r[:4])), ''.join(map(str,r[4:])))
if len(sols) >= 2:
    for a in range(len(sols)):
        for c in range(a+1, len(sols)):
            common = sum(min(sols[a][r], sols[c][r]) for r in S)
            print(" tables %d,%d share %d rows -> a move between them replaces %d rows"%(a,c,common,24-common))

# ---------- Method 2: z3 integers over all 1024 types ----------
s = z3.Solver()
xi = {r: z3.Int('n_'+''.join(map(str,r))) for r in ROWS}
for r in ROWS: s.add(xi[r] >= 0)
by = {c: [] for c in CELLS}
for r in ROWS:
    for c in cells(r): by[c].append(xi[r])
for c in CELLS: s.add(z3.Sum(by[c]) == b[c])
found = []
while s.check() == z3.sat:
    m = s.model()
    sol = {r: m.eval(xi[r], model_completion=True).as_long() for r in ROWS}
    assert all(sum(sol[r] for r in ROWS if c in cells(r)) == b[c] for c in CELLS)
    found.append({r:v for r,v in sol.items() if v})
    s.add(z3.Or([xi[r] != sol[r] for r in ROWS]))
    if len(found) > 50: break
print("Method 2: z3 integer enumeration found", len(found), "tables, then UNSAT" if len(found)<=50 else "(stopped)")
m1 = sorted(sorted((r,v) for r,v in x.items() if v) for x in sols)
m2 = sorted(sorted(f.items()) for f in found)
print("methods agree:", m1 == m2)
