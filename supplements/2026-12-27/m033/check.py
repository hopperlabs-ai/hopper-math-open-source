#!/usr/bin/env python3
"""Exact arithmetic for the four-bit bound. This does not prove the cone lemmas."""
import json,math
from collections import Counter
from itertools import combinations,product
from functools import lru_cache

@lru_cache(None)
def determinant(rows):
    if not rows:return 1
    # Expand in the first row, skipping zeros. Column order is unchanged.
    return sum((-1)**j*a*determinant(tuple(r[:j]+r[j+1:] for r in rows[1:]))
               for j,a in enumerate(rows[0]) if a)

def exponent(rows):
    d=abs(determinant(rows))
    assert d
    g=d
    for i in range(len(rows)):
        for j in range(len(rows)):
            M=tuple(r[:j]+r[j+1:] for k,r in enumerate(rows) if k!=i)
            g=math.gcd(g,determinant(M))
            if g==1:return d
    return d//g

def main():
    p=4
    points=tuple((1,)+w for w in product((0,1),repeat=p))
    n,r=len(points),len(points[0])
    d=n-r
    dets=Counter()
    exp=Counter()
    for B in combinations(points,r):
        a=abs(determinant(B))
        dets[a]+=1
        if a:exp[exponent(B)]+=1
    E=math.lcm(*exp.keys())
    delta=math.isqrt((r**r)//n**2)
    assert max(dets)==delta==3 and E==6
    assert sum(dets.values())==math.comb(n,r)
    assert sum(k*k*v for k,v in dets.items())==n**(r-2)
    sums=Counter()
    for I in combinations(points,p):
        row=[determinant(I+(x,)) for x in points]
        sums[sum(z*z for z in row)]+=1
    assert sums=={0:100,8:1120,16:480,32:120}
    rho2=max(sums)//4
    assert rho2==8 and rho2*4==max(sums)
    R2=n**(p-1)*rho2**(d-1)
    R=math.isqrt(R2)
    assert R*R==R2 and R==2**21
    U=d*(d+1)*E*R
    # The primitive hub Euclidean norm is strictly smaller than U.
    step=n*(math.isqrt(rho2*U**2)+d*delta)
    assert 2**36<step<2**37
    # Also verify the implication without a square root.
    assert (2**37-n*d*delta)**2>n**2*rho2*U**2
    return dict(p=p,n=n,r=r,d=d,basis_sizes=dict(sorted(dets.items())),
                inverse_denominators=dict(sorted(exp.items())),E=E,delta=delta,
                cofactor_squared_norms=dict(sorted(sums.items())),
                rho_squared=rho2,H=R,hub_upper_exclusive=U,
                width_upper_inclusive=step,comparison=2**37)

if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions must be enabled")
    print(json.dumps(main(),indent=2))
