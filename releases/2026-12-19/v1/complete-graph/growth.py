"""Independent exact check of the complete-graph growth construction (d=8 and d=16).
Builds the stage system from scratch, checks the solution space is one-dimensional
by exact rational elimination, builds the two tables on m=2L+6d-3 bits and checks
that EVERY single count and EVERY pair count agrees, and that supports are disjoint.
(The step 'no other table exists' for all 2^m patterns is a hand argument, not run here.)"""
import sys, itertools
from fractions import Fraction as F
def sylvester(d):
    H=[[1]]
    while len(H)<d: H=[r+r for r in H]+[r+[-x for x in r] for r in H]
    return H
def rank_null(rows,ncols):
    M=[[F(x) for x in r] for r in rows]; piv=[]; r=0
    for c in range(ncols):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; pv=M[r][c]; M[r]=[x/pv for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=M[i][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
        if r==len(M): break
    free=[c for c in range(ncols) if c not in piv]
    return r,piv,free,M
def run(d,L):
    b=d//4; H=sylvester(d)
    plus=[{j for j in range(d) if row[j]==1} for row in H[1:]]   # d-1 nonconstant rows
    assert all(len(p)==d//2 for p in plus)
    assert all(len(p&q)==b for p,q in itertools.combinations(plus,2))
    Astar=plus[0]; A=plus[1:]                                    # d-2 sets
    names=['x%d'%i for i in range(d-2)]+['y%d'%j for j in range(d)]+['w','u']
    # coordinate subsets (equations)
    eqs=[]
    for j in range(d): eqs.append({'y%d'%j}|{'x%d'%i for i in range(d-2) if j in A[i]})
    eqs.append({'w'}|{'y%d'%j for j in Astar})
    for i in range(d-3): eqs.append({'x%d'%(i+1),'w'}|{'y%d'%j for j in A[i]})
    K=len(eqs); assert K==2*d-2
    a={c:tuple(1 if c in e else 0 for e in eqs) for c in names}
    I,O='x0','x%d'%(d-3)
    diff=[k for k in range(K) if a[I][k]!=a[O][k]]
    a2={c:tuple((1-v) if k in diff else v for k,v in enumerate(a[c])) for c in names}
    assert a2[I]==a[O] and a2[O]==a[I]
    # single-stage kernel
    rows=[[1]*len(names)]+[[a[c][k] for c in names] for k in range(K)]
    r,piv,free,M=rank_null(rows,len(names)); assert len(free)==1, "stage kernel not 1-dim"
    # global system over admitted (row,col) pairs
    priv=[c for c in names if c not in (I,O)]
    cols=['b%d'%i for i in range(L+1)]+['p0_'+c for c in priv]+['p1_'+c for c in priv]
    vec={}
    for l in range(L+1):  # connector vectors
        vec['b%d'%l]= (a[I] if l%2==0 else a2[I]) if l<L else (a[O] if (L-1)%2==0 else a2[O])
    for l in range(L):    # consistency of both roles
        st=a if l%2==0 else a2
        assert vec['b%d'%l]==st[I] and vec['b%d'%(l+1)]==st[O]
    for c in priv: vec['p0_'+c]=a[c]; vec['p1_'+c]=a2[c]
    admitted=[]
    for l in range(L):
        admitted+= [(l,'b%d'%l),(l,'b%d'%(l+1))]+[(l,'p%d_'%(l%2)+c) for c in priv]
    admitted+= [('*',c) for c in cols if not (c[0]=='b' and 0<int(c[1:])<L)]
    idx={p:i for i,p in enumerate(admitted)}
    R=list(range(L))+['*']; rows=[]
    for rr in R:
        mine=[p for p in admitted if p[0]==rr]
        row=[0]*len(admitted)
        for p in mine: row[idx[p]]=1
        rows.append(row)
        for k in range(K):
            row=[0]*len(admitted)
            for p in mine: row[idx[p]]=vec[p[1]][k]
            rows.append(row)
    for c in cols:
        row=[0]*len(admitted)
        for p in admitted:
            if p[1]==c: row[idx[p]]=1
        rows.append(row)
    r,piv,free,M=rank_null(rows,len(admitted))
    assert len(free)==1, "global solution space has dimension %d"%len(free)
    f=free[0]; G=[F(0)]*len(admitted); G[f]=F(1)
    for i,c in enumerate(piv): G[c]=-M[i][f]
    s=G[idx[(0,'b0')]]; G=[x/s for x in G]
    assert all(x.denominator==1 for x in G); G=[int(x) for x in G]
    h=b**(d-3)
    assert G[idx[(0,'b0')]]==1 and abs(G[idx[(L-1,'b%d'%L)]])==h**L
    # tables on m bits: rows one-hot, cols one-hot, T, Z_k
    m=(L+1)+len(cols)+1+K; assert m==2*L+6*d-3
    def pattern(rr,c,t):
        return tuple([1 if x==rr else 0 for x in R]+[1 if x==c else 0 for x in cols]+[t]+[t*v for v in vec[c]])
    Dp={},; Dm={}
    Dp=Dp[0]
    for p,g in zip(admitted,G):
        if g>0: Dp[pattern(p[0],p[1],1)]=g; Dm[pattern(p[0],p[1],0)]=g
        elif g<0: Dp[pattern(p[0],p[1],0)]=-g; Dm[pattern(p[0],p[1],1)]=-g
    assert not set(Dp)&set(Dm)
    def report(D):
        one=[0]*m; two={}
        for pat,cnt in D.items():
            on=[i for i,v in enumerate(pat) if v]
            for i in on: one[i]+=cnt
            for i,j in itertools.combinations(on,2): two[(i,j)]=two.get((i,j),0)+cnt
        return sum(D.values()),one,two
    rp,rm=report(Dp),report(Dm)
    assert rp==rm, "reports differ"
    n=rp[0]
    print("d=%d L=%d: m=%d bits, stage and global solution spaces one-dimensional, "
          "all %d single and %d pair counts agree, tables disjoint, rows n=%d, 2^(m-1)=%d, n>2^(m-1): %s"
          %(d,L,m,m,m*(m-1)//2,n,2**(m-1),n>2**(m-1)))
for L in (1,2,3,6,12): run(8,L)
run(16,2)
