from bisect import bisect_left, bisect_right
from math import isqrt, prod
import sys

C, D, TARGET = 104, 105, 105
SMALL = (1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315)

def available(ds):
    bits = 1
    for d in ds:
        bits |= bits << d
    return bits

def has(bits, n):
    return bits >> n & 1 != 0

def subset(ds, n):
    sums = {0: ()}
    for d in ds:
        for v, used in list(sums.items()):
            if v + d <= n:
                sums[v + d] = (*used, d)
    return sums.get(n)

def certificate():
    expected = (2, 307, 310, 311, 312, 313, 314, 317, 622)
    assert SMALL == tuple(d for d in range(1,316) if 315%d == 0)
    assert sum(SMALL) == 624
    bits = available(SMALL)
    assert tuple(x for x in range(625) if not has(bits, x)) == expected
    assert all(has(bits, x) for x in range(6,630,12))
    p_exceptions = tuple(p for p in primes_up_to(630) if p >= 11 and not has(bits, 630-p))
    assert p_exceptions == (313,317)
    for n in (945, 1575, 2205):
        ds = [d for d in range(1, n) if n%d == 0]
        answer = subset(ds, n)
        assert answer and sum(answer) == n and len(set(answer)) == len(answer)
        print(n, '=', '+'.join(map(str,answer)))

def primes_up_to(n):
    sieve = bytearray(b'\1') * (n+1)
    sieve[:2] = b'\0\0'
    for p in range(2, isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p] = b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if sieve[p]]

def sigma(p, t):
    return (p*t-1)//(p-1)

def exponents(ps, minima, target_min, target_max):
    powers = tuple(p**e for p,e in zip(ps,minima))
    stack = [(0, powers, tuple(sigma(p,t) for p,t in zip(ps,powers)))]
    nodes = 0
    while stack:
        fixed, powers, sums = stack.pop()
        nodes += 1
        mn_t = prod(powers)
        mn_s = C*prod(sums)
        lo = mn_s - D*mn_t
        if lo > target_max:
            continue
        if lo >= target_min:
            return powers, nodes
        free = [i for i,p in enumerate(ps) if not (fixed >> i & 1)]
        if not free:
            continue
        # Compare the maximum of C*sigma(t)/t with D.
        hi_a, hi_b = mn_s, mn_t
        for i in free:
            hi_a = (hi_a//sums[i])*ps[i]
            hi_b = (hi_b//powers[i])*(ps[i]-1)
        if hi_a <= D*hi_b:
            continue
        if len(free) == 1:
            i, = free
            p = ps[i]
            c = mn_s//sums[i]
            d = D*(mn_t//powers[i])
            delta = c*p-d*(p-1)
            lower = c+target_min*(p-1)
            upper = c+target_max*(p-1)
            power = powers[i]
            while delta*power < lower:
                power *= p
            if delta*power <= upper:
                return (*powers[:i],power,*powers[i+1:]), nodes
            continue
        i = min(free, key=lambda i: (ps[i]-1)*powers[i])
        pnext = powers[i]*ps[i]
        stack.append((fixed, (*powers[:i],pnext,*powers[i+1:]),
                      (*sums[:i],sums[i]+pnext,*sums[i+1:])))
        stack.append((fixed | (1<<i),powers,sums))
    return None, nodes

def supports(seed, min_e, external):
    first = [p for p in primes_up_to(700) if p > 630][:external-1]
    seed_a,seed_b = (seed,seed-1) if seed else (1,1)
    aa = C*seed_a*prod(first)
    bb = D*seed_b*prod(p-1 for p in first)
    assert aa < bb, 'prefix does not give uniform upper bound'
    qmax = (bb-1)//(bb-aa)
    print('seed',seed,'minimum exponent',min_e,'external primes',external,'largest possible prime',qmax,flush=True)
    primes = [p for p in primes_up_to(qmax) if p > 630]
    def visit(i, ps, left, ua, ub, la, lb):
        if left == 1:
            assert D*ub > ua and D*lb > la
            delta = D*lb-la
            target_max = (ps[0]-1)//6
            if target_max < TARGET:
                return
            lower = (la-target_max+delta-1)//delta
            upper = (D*ub-1)//(D*ub-ua)
            for q in primes[bisect_left(primes, lower, i):bisect_right(primes, upper, i)]:
                yield (*ps,q)
            return
        for j in range(i,len(primes)-left+1):
            ls = primes[j:j+left]
            if ua*prod(ls) <= D*ub*prod(q-1 for q in ls):
                break
            q = primes[j]
            yield from visit(j+1,(*ps,q),left-1,ua*q,ub*(q-1),la*(q+1),lb*q)
    return visit(0,(seed,) if seed else (),external,C*seed_a,seed_b,C*sigma(seed,seed**min_e) if seed else C,seed**min_e if seed else 1)

if __name__ == '__main__':
    certificate()
    if len(sys.argv) < 3:
        raise SystemExit
    seed, min_e = map(int,sys.argv[1:3])
    external = int(sys.argv[3]) if len(sys.argv)>3 else 5
    count, boxes = 0,0
    for ps in supports(seed,min_e,external):
        count += 1
        target_max = (ps[0]-1)//6
        answer, nodes = exponents(ps,((min_e,) if seed else ())+(1,)*external,TARGET,target_max)
        boxes += nodes
        if answer:
            t = prod(answer)
            excess = C*prod(sigma(p,v) for p,v in zip(ps,answer))-D*t
            assert TARGET <= excess <= target_max
            print('Overall excess:', 6*excess)
            print('WITNESS',315*t,ps,answer,flush=True)
            break
        if count%100000 == 0:
            print(count,boxes,flush=True)
    else:
        print('NO WITNESS',seed,min_e,external,'supports',count,'boxes',boxes)
