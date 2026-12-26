"""Finite checks of the code and key claims. No asymptotic or readiness tests."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from functools import lru_cache

def test(g, ends, q, order):
    n = len(g)
    paths = defaultdict(list)
    def generate(i, v, p):
        paths[i, v[-1]].append((tuple(v), tuple(p), tuple(int(k in p) for k in order)))
        for k, (a, b, _) in enumerate(g):
            if v[-1] in (a, b):
                j = b if v[-1] == a else a
                if j not in v:
                    generate(i, v+[j], p+[k])
    for i in sorted({x for a,b,_ in g for x in (a,b)}):
        generate(i,[i],[])
    @lru_cache(maxsize=None)
    def best(x,i,j):
        return min((sum(x[k]+g[k][2] for k in p), z, v, p) for v,p,z in paths[i,j])
    o,z = ends
    groups = defaultdict(list)
    lowered = ties = 0
    for x in product(range(q), repeat=n):
        w, aux, path, edges = best(x,o,z)
        if sum(w==sum(x[k]+g[k][2] for k in p) for _,p,_ in paths[o,z])>1:
            ties+=1
        outside = tuple(None if k in edges else x[k] for k in range(n))
        groups[edges, path, outside].append(x)
        positive = {k for k in edges if x[k]}
        for h in range(1,len(positive)+1):
            for pick in combinations(positive,h):
                y = tuple(x[k]-(k in pick) for k in range(n))
                assert best(y,o,z)==(w-h,aux,path,edges)
                lowered += 1
    pairs = changes = 0
    decoding={}
    for (p, v, outside), group in groups.items():
        for k in range(len(p)+1):
            w = v[k]
            first = {tuple(x[i] for i in p[:k]) for x in group}
            last = {tuple(y[i] for i in p[k:]) for y in group}
            # Every possible prefix, every possible suffix, including incompatible pairs.
            for head, tail in product(first,last):
                mix=list(outside)
                for e,b in zip(p,head+tail): mix[e]=b
                mix=tuple(mix)
                assert best(mix,o,w)[-1]==p[:k]
                assert best(mix,w,z)[-1]==p[k:]
                code=(k,w,mix)
                key=(p,v,outside,head)
                assert decoding.setdefault(code,key)==key
                pairs += 1
                changes += best(mix,o,z)[-1]!=p
    print(f'{ends}, order {tuple(order)}, {q**n} environments, {ties} ties, {lowered} decreases, '
          f'{pairs} prefix/suffix codes, {changes} hybrids with another global winner.')
    assert pairs == len(decoding)

if __name__ == '__main__':
    for g,ends,q in [
        ([(0,1,1),(1,2,1),(0,2,3)],(0,2),4),
        ([(0,1,1),(1,3,1),(0,2,1),(2,3,1),(1,2,1),(0,3,4)],(0,3),3),
        ([(0,1,1),(1,2,1),(2,3,1),(3,4,1),(4,5,1),(0,5,7),(0,3,3),(2,5,3)],(0,5),3)]:
        for order in [range(len(g)), range(len(g)-1,-1,-1)]:
            test(g,ends,q,order)
    for a in range(2,101):
        assert F(99,100)*F(27,20)**(10*a) > 2**(4*a)
        assert F(1,2)*F(11,8)**(10*a) > 2**(4*a)
        assert 320*a*a-(140*a*(a-1)+1+1+1+150*a*a+189*a+15)==30*a*a-49*a-18>0
    print('All checks passed')
