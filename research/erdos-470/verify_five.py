from math import isqrt, prod
from bisect import bisect_left, bisect_right
from five_bases import C, D, TARGET

# Primality checked by trial division independently of the sieve in five_bases.
ps = [p for p in range(631, 7746, 2)
      if all(p % d for d in range(3, isqrt(p) + 1, 2))]

def tuples(start=0, left=5, prefix=()):
    # For pruning use the weaker bound that all remaining bases could
    # contribute as much as the next base.
    aa = C * prod(prefix)
    bb = D * prod(p-1 for p in prefix)
    if left == 1:
        strict_upper = (bb - 1) // (bb - aa)
        q_low = C * prod(p+1 for p in prefix)
        delta = D * prod(prefix) - q_low
        lower = (q_low - TARGET + delta - 1) // delta
        yield from ((*prefix, p) for p in
                    ps[bisect_left(ps, lower, start):bisect_right(ps, strict_upper, start)])
        return
    for i in range(start, len(ps)-left+1):
        p = ps[i]
        if aa*p**left <= bb*(p-1)**left:
            break
        yield from tuples(i+1, left-1, (*prefix,p))

def verify(primes):
    geos = []
    for p in primes:
        row = []
        for e in range(1, 5):
            power = p**e
            sigma = (power*p-1)//(p-1)
            row.append((sigma, power, p if e == 4 else sigma,
                        p-1 if e == 4 else power, p if e == 4 else 0))
        geos.append(row)
    # Cover positive exponents with 1, 2, 3 and the full tail [4,infinity).
    # For any unpruned box with one tail variable, solve that equation exactly.
    def box(i, c, d, hi_s, hi_t, tail_prime, tails):
        lo_s = c * prod(p+1 for p in primes[i:])
        lo_t = d * prod(primes[i:])
        if lo_s-lo_t > TARGET:
            return
        if hi_s * prod(primes[i:]) <= hi_t * prod(p-1 for p in primes[i:]):
            return
        if i < len(primes):
            for s, t, upper_s, upper_t, p in geos[i]:
                box(i+1, c*s, d*t, hi_s*upper_s, hi_t*upper_t,
                    p or tail_prime, tails+bool(p))
            return
        if not tails:
            assert c-d != TARGET, primes
        elif tails == 1:
            p = tail_prime
            c //= (p**5-1)//(p-1)
            d //= p**4
            q, rem = divmod(c + TARGET*(p-1), c*p - d*(p-1))
            if rem or q < p**4:
                return
            while q % p == 0:
                q //= p
            assert q != 1, primes
        else:
            raise RuntimeError(f'Unresolved multi-tail box for {primes}')
    box(0, C, D, C, D, 0, 0)

if __name__ == '__main__':
    count = 0
    for primes in tuples():
        verify(primes)
        count += 1
    print('Independent check covered', count, 'possible supports.')
