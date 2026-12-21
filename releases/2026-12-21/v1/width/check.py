"""Replay the three finite cut certificates and count extensions, using integers.

Run python3 check.py for the examples or pass the path to Width.lean to
also replay the elimination certificates. No Lean code is executed here.
"""
from ast import literal_eval
from fractions import Fraction
from pathlib import Path
import re
import sys

S = 'LPMRLPMRPLMRPLM'
FRONT = 'P'+S
BLOCK, SPIKE = 'RLPMRPLM', 'PRRLLLRR'
W = ([100000, 72540], [100000, 76715])
Z = ([10000, 5650], [10000, 6473])


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def step(xs, c):
    return [a+b for a, b in zip([0]+xs, xs+[0])][int(c in 'LM'):len(xs)+1-int(c in 'RM')]


def run(w, xs):
    for c in w:
        xs = step(xs, c)
    return xs


def dual(w):
    return w[::-1].translate(str.maketrans('PLRM', 'MRLP'))


def cuts(v, u):
    check(len(v) == len(u), 'unaligned path counts')
    sums = [0]
    for a, b in zip(v, u):
        sums.append(sums[-1]+a*b)
    return sums


def score(w):
    total, = run(w, [1])
    best = 0
    for i in range(1, len(w)):
        v, u = run(w[:i], [1]), run(dual(w[i:]), [1])
        s = cuts(v, u)
        check(s[-1] == total and len(v) > 1, 'ordinal cut or count mismatch')
        best = max(best, max(min(x,total-x) for x in s))
    return total, best, Fraction(best,total)


def degree(w):
    # At rank i+j+1, i,j zero based, each path has taken X_i or Y_j.
    a = b = 0
    deg = {}
    for k, c in enumerate(w):
        a += c in 'LM'
        b += c in 'RM'
        for i in range(a,k+1-b):
            for vertex in [('X',i), ('Y',k-i)]:
                deg[vertex] = deg.get(vertex,0)+1
    return max(deg.values())


def above_d4(q):
    deficit = 68257-194056*q
    return deficit < 0 or deficit**2 < 27**2*433


def rectangle(w, left, right):
    # A common light side at all four corners bounds the full rectangle.
    for i in range(1,len(w)+1):
        corners = [cuts(run(w[:i],v),run(dual(w[i:]),u)) for v in left for u in right]
        for j in range(len(corners[0])):
            check(any(all(100000*(s[-1]-s[j] if flip else s[j]) <= 34884*s[-1]
                          for s in corners) for flip in (False,True)), (w,i,j))


def rows(vs, m, a, h):
    return [tuple([(a-h*int(test(i)))*x for i,x in enumerate(v)] for v in vs)
            for test in (lambda i:i<m, lambda i:i>m)]


def eliminate(blocks, name, vs, m, a, h, guarded):
    # Each inequality is two coefficient vectors. At the actual mixture of
    # endpoints the scalar product with the suffix vector must be positive.
    initial = rows(vs,m,a,h)
    if guarded:
        initial.append(([-64728,100000],[-64728,100000]))
    alive = [('', vs, m, initial)]
    endings, sizes, excluded = [], [], 0
    for k, sheet in enumerate(blocks):
        check(len(alive)==len(sheet), (name,'layer',k,len(alive),len(sheet)))
        following = []
        for (word,span,median,old), certs in zip(alive,sheet):
            # Only a two-state layer can close in one letter. Its suffix is [1,1].
            if len(span[0])==2 and all(max(map(sum,row))>0 for row in old):
                endings.append(word+'M')
            check(len(certs)==8, 'branch arity')
            for branch, cert in enumerate(certs):
                c = 'PLRM'[branch//2]
                j = median + branch%2 - int(c in 'LM')
                new = tuple(step(v,c) for v in span)
                dim = len(new[0])
                if dim < 2 or not 0 <= j < dim:
                    continue
                if any(0<=i<dim and all((h-2*a)*v[i]>=a*v[j] for v in new)
                       for i in (j-1,j+1)):
                    continue
                constraints = rows(new,j,a,h) + [tuple(step(v,c) for v in row) for row in old]
                if cert:
                    check(all(0<=index<len(constraints) and mul>=0 for index,mul in cert),'bad multiplier')
                    check(all(sum((mul+1)*constraints[index][end][i] for index,mul in cert)<=0
                              for end in (0,1) for i in range(dim)),(name,'invalid exclusion',k,word,c))
                    excluded += 1
                    continue
                following.append((word+c,new,j,constraints))
        alive = following
        sizes.append(len(alive))
    print(name,'layer sizes',sizes,'exclusions',excluded,'possible closures',endings)
    return {item[0] for item in alive},endings


def certificates(source):
    def extract(name,n):
        return [literal_eval(re.search(r'^def '+name+'D'+str(i)+r' : Sheet := (.*)$',source,re.M)[1])
                for i in range(n)]
    start, early = eliminate(extract('start',21),'start',([1,1],[1,1]),1,3488434595928,10**13,False)
    first, mid = eliminate(extract('first',11),'first',([2640,2004],[2640,2004]),0,348844,10**6,True)
    repeat, late = eliminate(extract('later',11),'repeat',([100000,76695],[100000,76715]),0,348844,10**6,True)
    print('forced starts', sorted({s[:15] for s in start}), sorted({s[:8] for s in first}), sorted({s[:8] for s in repeat}))
    check({s[:15] for s in start}=={S},'initial block')
    check({s[:8] for s in first}=={BLOCK,SPIKE},'first step')
    check({s[:8] for s in repeat}=={BLOCK} and not late,'propagation')
    for word in ['P'+s for s in early] + [FRONT+s for s in mid]:
        check(len(word)==3 or above_d4(score(word)[2]),'short case '+word)


def main():
    check(run(FRONT,[1])==[2640,2004],'prefix')
    check(run(BLOCK,[1,0])==[42,32] and run(BLOCK,[0,1])==[27,21],'transfer')
    check(run(dual(S),[1,0])==[921,1719] and run(dual(S),[0,1])==[699,1305],'endpoint')
    check(degree(FRONT+SPIKE)>=5,'forbidden block')
    rectangle(S,([1,1],),Z)
    rectangle(BLOCK,W,Z)
    rectangle('RL',W,W)
    print('size  extensions  minority  score')
    for m in range(7):
        cap = FRONT+BLOCK*m
        w = cap+'RL'+dual(cap)
        n,b,q = score(w)
        check(degree(w)==4 and above_d4(q),'example')
        z = Fraction(565,1000)
        for _ in range(m):
            z = (27+21*z)/(42+32*z)
        check(q <= (921+699*z)/(2640+2004*z),'bound')
        print(len(w),n,b,q)
    if len(sys.argv)>1:
        certificates(Path(sys.argv[1]).read_text(encoding='utf-8'))
    else:
        print('Pass the path to Width.lean to replay all three elimination tables.')


if __name__=='__main__':
    main()
