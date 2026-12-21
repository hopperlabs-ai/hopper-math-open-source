"""Further independent checks (exact integers).
A. Page-3 hand argument of the note: six affine scores, budget 2X+7Y+4Z, total 144.
B. K(3,3) six-row example: enumerate the whole fibre, check which tables exist.
C. Four-bit K4 example (3,2,2,2 / all overlaps 1).
"""
import itertools, z3
# ---------- A ----------
coef=[(-1,-3,5,-2),(-2,3,4,-4),(-5,4,2,2),(-4,-1,3,3),(-1,-2,2,4),(-2,3,1,3)]
right={ (0,0,0):'000000',(1,0,0):'010001',(0,1,0):'110010',(1,1,0):'111001',
        (0,0,1):'000011',(1,0,1):'001011',(0,1,1):'100111',(1,1,1):'011111'}
rows_n={(0,0,0):1,(1,0,0):4,(0,1,0):1,(1,1,0):3,(0,0,1):6,(1,0,1):5,(0,1,1):2,(1,1,1):2}
ok=True
for (x,y,z),h in right.items():
    s=[a+b*x+c*y+d*z for a,b,c,d in coef]
    assert all(v!=0 for v in s)
    assert sum(max(0,v) for v in s)==2*x+7*y+4*z
    assert ''.join('1' if v>0 else '0' for v in s)==h, (x,y,z,s,h)
# loss >= 0 for all 1024 rows, zero loss rows are exactly the 16 listed
zero=[]
for r in itertools.product((0,1),repeat=10):
    x,y,z,t=r[:4]; H=r[4:]
    s=[a+b*x+c*y+d*z for a,b,c,d in coef]
    loss=2*x+7*y+4*z-sum(hj*sj for hj,sj in zip(H,s))
    assert loss>=0
    if loss==0: zero.append(r)
assert len(zero)==16 and all(''.join(map(str,r[4:]))==right[r[:3]] for r in zero)
total_charge=sum(n*(2*x+7*y+4*z) for (x,y,z),n in rows_n.items())
# total score from the REPORTED counts only: sum_j [ a_j*#(Hj=1) + b_j*#(X=1,Hj=1) + ... ]
DATA={'X':[(7,3,11,3),(9,1,5,9),(10,0,4,10),(8,2,12,2),(1,9,7,7),(2,8,0,14)],
      'Y':[(16,0,2,6),(12,4,2,6),(11,5,3,5),(16,0,4,4),(5,11,3,5),(1,15,1,7)],
      'Z':[(5,4,13,2),(1,8,13,2),(6,3,8,7),(9,0,11,4),(8,1,0,15),(2,7,0,15)]}
score=0
for j,(a,b,c,d) in enumerate(coef):
    hj=DATA['X'][j][1]+DATA['X'][j][3]
    score+=a*hj+b*DATA['X'][j][3]+c*DATA['Y'][j][3]+d*DATA['Z'][j][3]
charge=2*14+7*8+4*15
print("A. scores nonzero, budget identity, loss>=0 on 1024 rows, 16 zero-loss rows: OK;",
      "charge from counts =",charge,"score from counts =",score,"table charge =",total_charge)
assert charge==score==144==total_charge

# ---------- generic fibre enumerator for a bipartite edge report ----------
def fibre(nl,nr,table,limit=10000):
    R=list(itertools.product((0,1),repeat=nl+nr))
    def cells(r): return [(i,j,r[i],r[nl+j]) for i in range(nl) for j in range(nr)]
    b={}
    for r in table:
        for c in cells(r): b[c]=b.get(c,0)+1
    s=z3.Solver(); x={r:z3.Int('n'+''.join(map(str,r))) for r in R}
    by={}
    for r in R:
        s.add(x[r]>=0)
        for c in cells(r): by.setdefault(c,[]).append(x[r])
    for c,l in by.items(): s.add(z3.Sum(l)==b.get(c,0))
    out=[]
    while s.check()==z3.sat and len(out)<limit:
        m=s.model(); sol={r:m.eval(x[r],model_completion=True).as_long() for r in R}
        out.append({r:v for r,v in sol.items() if v})
        s.add(z3.Or([x[r]!=sol[r] for r in R]))
    return out
def show(t): return ' '.join(''.join(map(str,r))+('x%d'%n if n>1 else '') for r,n in sorted(t.items()))
def components(tabs,D):
    n=sum(tabs[0].values()); par=list(range(len(tabs)))
    def f(a):
        while par[a]!=a: par[a]=par[par[a]]; a=par[a]
        return a
    for a in range(len(tabs)):
        for c in range(a+1,len(tabs)):
            common=sum(min(v,tabs[c].get(r,0)) for r,v in tabs[a].items())
            if n-common<=D: par[f(a)]=f(c)
    return len({f(a) for a in range(len(tabs))})
# ---------- B: K(3,3), order A B C | A' B' D ----------
t=[tuple(map(int,w)) for w in "000001 001000 010010 100100 100100 111111".split()]
F=fibre(3,3,t)
print("B. K(3,3) fibre has",len(F),"tables:")
for u in F: print("    ",show(u))
for D in (4,5,6): print("    components with moves of at most",D,"rows:",components(F,D))
# ---------- C: complete graph K4, singles (3,2,2,2), all pair overlaps 1, six rows ----------
R=list(itertools.product((0,1),repeat=4))
s=z3.Solver(); x={r:z3.Int('m'+''.join(map(str,r))) for r in R}
for r in R: s.add(x[r]>=0)
s.add(z3.Sum(list(x.values()))==6)
for i,c in enumerate((3,2,2,2)): s.add(z3.Sum([x[r] for r in R if r[i]])==c)
for i in range(4):
    for j in range(i+1,4): s.add(z3.Sum([x[r] for r in R if r[i] and r[j]])==1)
sols=[]
while s.check()==z3.sat:
    m=s.model(); sol={r:m.eval(x[r],model_completion=True).as_long() for r in R}
    sols.append({r:v for r,v in sol.items() if v}); s.add(z3.Or([x[r]!=sol[r] for r in R]))
print("C. K4 report (3,2,2,2; overlaps 1) has",len(sols),"tables:")
for u in sols: print("    ",show(u))
