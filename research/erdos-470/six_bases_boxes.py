from bisect import bisect_left
from math import prod
from five_bases import C, D, TARGET, a, b, primes_up_to, search_exponents
import sys

MAX_PENULTIMATE = (2*b-1)//(b-a)
primes = primes_up_to(MAX_PENULTIMATE + 100)
prime_set = set(primes)
top = primes[-1]

def prime(n):
    if n <= top:
        return n in prime_set
    if n % 2 == 0:
        return False
    if n >= 2**64:
        raise RuntimeError(f'Prime test out of range: {n}')
    k = (n-1) & -(n-1)
    d = (n-1)//k
    for base in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if base % n == 0:
            continue
        x = pow(base, d, n)
        if x in (1, n-1):
            continue
        for _ in range(k.bit_length()-2):
            x = x*x % n
            if x == n-1:
                break
        else:
            return False
    return True

def prefixes(prefix, start, ca, cb, da, db):
    if len(prefix) == 5:
        if da < D*db:
            yield prefix
        return
    left = 6 - len(prefix)
    for i,p in enumerate(primes[start:], start):
        if p > MAX_PENULTIMATE:
            break
        smallest_completion = primes[i:i+left]
        if ca*prod(smallest_completion) <= D*cb*prod(p-1 for p in smallest_completion):
            break
        yield from prefixes((*prefix,p), i+1, ca*p, cb*(p-1), da*(p+1), db*p)

def candidates(prefix):
    todo = [((0,)*5, (1,)*5, prefix, tuple(p+1 for p in prefix))]
    while todo:
        fixed, minimum, powers, sums = todo.pop()
        ca = C*prod(sums)
        cb = prod(powers)
        if ca >= D*cb:
            continue
        min_q = max(prefix[-1]+2, (ca-TARGET+D*cb-ca-1)//(D*cb-ca))
        hi_a = C*prod(s if f else p for f,p,s in zip(fixed,prefix,sums))
        hi_b = prod(t if f else p-1 for f,p,t in zip(fixed,prefix,powers))
        delta = D*hi_b-hi_a
        if delta > 0:
            max_q = (D*hi_b-1)//delta
            if max_q-min_q < 8 or all(fixed):
                assert max_q-min_q < 100_000, (prefix,min_q,max_q)
                for q in range(min_q|1, max_q+1, 2):
                    if prime(q):
                        yield q, ((*fixed,0), (*minimum,1), (*powers,q), (*sums,q+1))
                continue
        i = min((j for j in range(5) if not fixed[j]),
                key=lambda j:(prefix[j]-1)*powers[j])
        t = powers[i]*prefix[i]
        todo.append((fixed, (*minimum[:i],minimum[i]+1,*minimum[i+1:]), (*powers[:i],t,*powers[i+1:]),
                     (*sums[:i],sums[i]+t,*sums[i+1:])))
        todo.append(((*fixed[:i],minimum[i],*fixed[i+1:]),minimum,powers,sums))

prefix = tuple(map(int,sys.argv[1:])) or (631,641)
counts = [0,0,0]
for ps in prefixes(prefix, bisect_left(primes,prefix[-1]+1), C*prod(prefix),
                   prod(p-1 for p in prefix), C*prod(p+1 for p in prefix), prod(prefix)):
    counts[0] += 1
    for q, box in candidates(ps):
        counts[1] += 1
        es,nodes,_ = search_exponents((*ps,q), box)
        counts[2] += nodes
        if es is not None:
            print('WITNESS',(*ps,q),es)
            raise SystemExit
    if counts[0] % 10000 == 0:
        print('Progress', counts, flush=True)
print('No six-base solution with starting primes', prefix,
      'prefixes, supports, exponent nodes:', counts)
