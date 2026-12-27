#!/usr/bin/env python3
"""Finite certificates for explicit bipartite constructions.
Python 3.9+, standard library. Tables are represented by exact multiplicities.
No enumeration of all complete rows and no dependence on the search software.
"""
from pathlib import Path
from itertools import product
from math import gcd,lcm,isqrt
import json

def bits(v,d):return tuple((v>>i)&1 for i in range(d))
def linear(c,x):return sum(a*b for a,b in zip(c,(1,)+tuple(x)))
def dot(u,v):return sum(a*b for a,b in zip(u,v))
def prime(t):
    return t>1 and all(t%i for i in range(2,isqrt(t)+1))

# Rank modulo a prime lower bounds the rational rank. The displayed integral
# kernel vector supplies the reverse bound, so no floating arithmetic is used.
def rank(data,p=65537):
    assert prime(p)
    base={}
    for row in data:
        v=[t%p for t in row]
        for j in range(len(v)):
            if not v[j]:continue
            if j not in base:
                a=pow(v[j],-1,p)
                base[j]=[(t*a)%p for t in v]
                break
            v=[(b-v[j]*c)%p for b,c in zip(v,base[j])]
    return len(base)

def check_groups(d,g,rows):
    # Every table has the same untagged inventory. Compute both tagged
    # endpoints and compare all four counts on each edge.
    assert len(g)==len(rows) and len(set(rows))==len(rows)
    assert all(len(x)==d for x,h in rows)
    assert gcd(*g)==1 and sum(g)==0
    q=len(rows[0][1])
    assert all(len(h)==q for x,h in rows)
    def report(positive):
        cols=[]
        for i in range(d+1):
            if i<d:
                y=[x[i] for x,h in rows]
            else:
                y=[int((t>0)==positive) for t in g]
            a=sum(abs(t)*b for t,b in zip(g,y))
            total=sum(map(abs,g))
            for j in range(q):
                c=sum(abs(t)*h[j] for t,(x,h) in zip(g,rows))
                e=sum(abs(t)*b*h[j] for t,b,(x,h) in zip(g,y,rows))
                cols.append([total-a-c+e,c-e,a-e,e])
        return cols
    left=report(False)
    assert left==report(True)
    return left

def twenty_six():
    S=[(0,-1,-8,7),(-1,5,2,-3),(-1,2,0,2),
       (-1,-6,8,2),(-1,-2,2,4),(-8,7,7,7)]
    B=(0,5,9,12)
    pairs=[]
    for v in range(8):
        x=bits(v,3)
        for h in product((0,1),repeat=6):
            z=linear(B,x)-sum(u*linear(s,x) for u,s in zip(h,S))
            assert z>=0
            if z==0:pairs.append((x,h))
    g=(-6,5,3,1,-2,-3,-2,4)
    enc=lambda y:sum(b<<i for i,b in enumerate(y))
    assert [(enc(x),enc(h)) for x,h in pairs]==list(zip([0,0,1,2,3,4,5,6],[0,1,6,26,46,29,55,60]))
    matrix=[(1,)+h for x,h in pairs]
    assert rank(matrix)==7
    def det(A):
        n=len(A)
        if n==1:return A[0][0]
        return sum((-1)**j*a*det([w[:j]+w[j+1:] for w in A[1:]])
                   for j,a in enumerate(A[0]) if a)
    cof=tuple((-1)**i*det(matrix[:i]+matrix[i+1:]) for i in range(len(matrix)))
    assert cof==g or cof==tuple(-z for z in g)
    slack=[linear(B,bits(v,3))-sum(max(0,linear(s,bits(v,3))) for s in S)
           for v in range(8)]
    assert slack==[0]*7+[1]
    assert [(v,j) for v in range(7) for j,s in enumerate(S)
            if not linear(s,bits(v,3))]==[(0,0)]
    assert dot(g,[x[0] for x,h in pairs])==-1
    edges=check_groups(3,g,pairs)
    return dict(rows=sum(map(abs,g)),allowed_pairs=len(pairs),cofactors=cof,edges=edges)

BASE3=dict(dimension=3,budget=(0,2,7,4),signed=[1,-4,-1,3,6,-5,-2,2],
           scores=[(-1,-3,5,-2),(-2,3,4,-4),(-5,4,2,2),
                   (-4,-1,3,3),(-1,-2,2,4),(-2,3,1,3)],
           ties=[(0,-2,3,1),(2,-3,2,-1),(1,-3,2,1),(2,-3,-2,-1),
                 (1,-3,-2,1),(2,-2,2,-1),(1,-2,2,1),(1,-2,3,-1)])

def design(D,link=None):
    d=D["dimension"];m=2**d
    g=D["signed"]
    X=[bits(v,d) for v in range(m)]
    assert all(type(t)==int and t!=0 for t in g)
    assert len(g)==m and gcd(*g)==1 and len(D["scores"])==m-2
    assert all(len(s)==d+1 and all(type(a)==int for a in s)
               for s in D["scores"]+D["ties"]+[D["budget"]])
    matrix=[]
    for x in X:
        s=[linear(a,x) for a in D["scores"]]
        assert all(s) and sum(max(0,a) for a in s)==linear(D["budget"],x)
        matrix.append((1,)+tuple(int(a>0) for a in s))
    assert all(dot(g,h)==0 for h in zip(*matrix))
    assert rank(matrix)==m-1
    moment=[dot(g,t) for t in zip(*X)]
    assert any(moment)
    groups=[(x,R[1:],z) for x,R,z in zip(X,matrix,g)]
    seen=set();totals=[sum(map(abs,g))];splits=[]
    if D is BASE3:
        masks=[sum(z<<i for i,z in enumerate(c)) for c in list(zip(*matrix))[1:]]
        assert masks==[76,142,168,192,244,250] and moment[0]==-4
    for score in D["ties"]:
        signs=[linear(score,x) for x in X]
        assert signs.count(0)==1
        v=signs.index(0)
        assert v not in seen
        seen.add(v)
        b=-sum(z for z,s in zip(g,signs) if s>0)
        a=g[v]-b
        assert a and b
        splits.append((v,a,b))
        new=[]
        for x,h,w in groups:
            s=linear(score,x)
            if s:new.append((x,h+(int(s>0),),w))
            else:
                assert x==X[v] and w==g[v]
                new+=[(x,h+(0,),a),(x,h+(1,),b)]
        groups=new
        totals.append(sum(abs(w) for x,h,w in groups))
    rows=[(x,h) for x,h,w in groups]
    signed=[w for x,h,w in groups]
    check_groups(d,signed,rows)
    out=dict(p=d+1,q=len(groups)-2,mass=totals[-1],rank=m-1,axis_moments=moment,
             prefix_masses=totals)
    if D is BASE3:
        assert splits==[(0,9,-8),(7,9,-7),(3,9,-6),(2,6,-7),(6,5,-7),
                        (1,5,-9),(5,4,-9),(4,9,-3)]
        out.update(splits=splits,masks=masks)
    if link:
        assert link[0][1:]==link[1][1:]
        assert all(linear(s,x) for s in link for x in X)
        A,B=(sum(w for w,x in zip(g,X) if linear(s,x)>0) for s in link)
        assert A and B and gcd(A,B)==1
        out["link"]=[A,B]
    return out

def primeset(k,tail=None):
    V=2**k-1
    P=[m for m in range(2,V+1) if prime(m)]
    if tail:
        assert len(P)>=tail
        return P[-tail:]
    out=[]
    for m in P:
        t=m
        while t*m<=V:t*=m
        out.append(t)
    assert lcm(*out)==lcm(*range(1,V+1))
    return out

def paired(k,tail=None):
    T=primeset(k,tail)
    L=lcm(*T)
    words={}
    for i in range(k+1):
        for plus in (0,1):
            for s in (range(2) if i else [0]):
                P=tuple(int(i==j) for j in range(1,k+1))
                D=tuple(int(i<j if plus else i==j) for j in range(1,k+1))
                words[i,plus,s]=(0,0,s*plus,s)+P+D
    base=set(words.values())
    assert len(base)==4*k+2
    p=2*k+4
    assert all(len(w)==p for w in base)
    m={w:1 for w in base};vectors={}
    for N in T:
        v=bits(N,k)
        lam={words[i,a,v[i-1] if i else 0]:(1 if a else -1)*(2**(i-1) if i else 1)
             for i in range(k+1) for a in (0,1)}
        assert len(lam)==2*k+2
        assert sum(lam.values())==0 and gcd(*lam.values())==1
        assert [sum(t*w[j] for w,t in lam.items()) for j in range(p)]==[0,0,N]+[0]*(p-3)
        assert rank([(1,)+w[:2]+w[3:] for w in lam])==len(lam)-1
        assert set(lam)=={w for w in base if w[3]==dot(v,w[4:4+k])}
        for w,t in lam.items():m[w]=max(m[w],1+L//N*abs(t))
        vectors[N]=lam
    def moments(b):
        return (sum(b.values()),)+tuple(sum(t*w[j] for w,t in b.items()) for j in range(p))
    def report(theta):
        h=m.copy()
        for g,e in product((0,1),repeat=2):
            h[(1,g,e,0)+(0,)*(2*k)]=theta if g==e else L-theta
        report=[moments(h)]
        for i in range(k+1):
            for a in (0,1):
                group=[w for (j,b,s),w in words.items() if (i,a)==(j,b)]
                report.append(moments({w:h[w] for w in group}))
        report.append(moments({w:t for w,t in h.items() if w[3]}))
        for N in T:
            active={}
            v=bits(N,k)
            for w,t in h.items():
                score=2*w[1]-w[0]+w[3]-dot(v,w[4:4+k])
                if score==0:
                    assert w in vectors[N]
                    z=vectors[N][w]
                    active[w]=L//N*max(0,z if theta==0 else -z)
                else:active[w]=t if score>0 else 0
                assert 0<=active[w]<=t
            report.append(moments(active))
        return report
    r0=report(0)
    assert r0==report(L)
    assert len(r0)-1==2*k+3+len(T)
    return dict(k=k,p=p,q=len(r0)-1,T=T,left_words=len(base),gap=L,
                lower=2*L,log2_lower_floor=(2*L).bit_length()-1,observations=r0[0][0])

def main():
    f=Path(__file__).with_name("designs.json")
    records=json.loads(f.read_bytes())
    out={}
    for key,D in records.items():
        link=None
        if key=="7,62":link=((-17,8,4,-2,10,2,6),(-15,8,4,-2,10,2,6))
        obj=design(D,link)
        assert key==f'{obj["p"]},{obj["q"]}'
        out[key]=obj
    b3=design(BASE3,((1,-4,6,2),(-1,-4,6,2)))
    assert b3["prefix_masses"]==[24,40,54,66,78,88,98,106,112]
    assert b3["link"]==[9,8]
    assert out["8,126"]["mass"]==out["7,62"]["mass"]*sum(map(abs,out["7,62"]["link"]))
    examples=[paired(5),paired(8),paired(12,78)]
    assert examples[0]["lower"]==144403552893600
    return dict(six_right=twenty_six(),four_left=b3,records=out,paired=examples)

if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions must be enabled")
    print(json.dumps(main(),indent=2))
