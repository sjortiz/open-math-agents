from bisect import bisect_left, bisect_right
from heapq import heappop, heappush
from math import isqrt, prod

C, D, TARGET = 32656, 32865, 105

def primes_up_to(n):
    sieve = bytearray(b'\x01') * (n + 1)
    sieve[:2] = b'\x00\x00'
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = b'\x00' * ((n - p*p) // p + 1)
    return [p for p in range(631, n + 1) if sieve[p]]

first_four = primes_up_to(700)[:4]
a = C * prod(first_four)
b = D * prod(p-1 for p in first_four)
assert a < b
# C*I(t) > D and I(t) < I_inf(first four primes)*q/(q-1)
# force q < b/(b-a).
largest_bound = (b - 1) // (b - a)
primes = primes_up_to(largest_bound)

def supports(start, left, ps, ca, cb, da, db):
    # ca/cb is C times the maximal index of the chosen bases.
    # da/db is C times the minimal index, and db is the minimal multiplier.
    if left == 1:
        delta = D * db - da
        assert delta > 0 and D * cb > ca
        lower = max(631, (da - TARGET + delta - 1) // delta)
        upper = (D * cb - 1) // (D * cb - ca)
        for i in range(bisect_left(primes, lower, start),
                       bisect_right(primes, upper, start)):
            yield (*ps, primes[i])
        return
    for i in range(start, len(primes) - left + 1):
        smallest_completion = primes[i:i+left]
        if ca * prod(smallest_completion) <= D * cb * prod(p-1 for p in smallest_completion):
            break
        p = primes[i]
        yield from supports(i + 1, left - 1, (*ps, p),
                            ca*p, cb*(p-1), da*(p+1), db*p)

def search_exponents(ps, initial=None):
    lengths = len(ps)
    # A positive exponent means it is fixed. Zero marks an exponent
    # still ranging from the minimum attached to that coordinate to infinity.
    stack = [initial or ((0,)*lengths, (1,)*lengths, ps, tuple(p+1 for p in ps))]
    nodes = 0
    depth_limit = 1
    while stack:
        fixed, minimum, powers, sums = stack.pop()
        nodes += 1
        depth_limit = max(depth_limit, *minimum)
        min_t = prod(powers)
        min_excess = C * prod(sums) - D * min_t
        # Increasing any exponent strictly increases the index and the
        # multiplier. In particular it strictly increases positive excess.
        if min_excess > TARGET:
            continue
        if min_excess == TARGET:
            return minimum, nodes, depth_limit
        free = [i for i, e in enumerate(fixed) if e == 0]
        if not free:
            continue
        max_numer = C
        max_denom = 1
        for i,p in enumerate(ps):
            if fixed[i]:
                max_numer *= sums[i]
                max_denom *= powers[i]
            else:
                max_numer *= p
                max_denom *= p - 1
        if max_numer <= D * max_denom:
            continue
        if len(free) == 1:
            # Solve the last exponent exactly, including its unbounded tail.
            i = free[0]
            p = ps[i]
            c = C * prod(s for j,s in enumerate(sums) if j != i)
            d = D * (min_t // powers[i])
            coeff = c*p - d*(p-1)
            power, remainder = divmod(c + TARGET*(p-1), coeff)
            if remainder or power < powers[i]:
                continue
            exponent = 0
            while power % p == 0:
                power //= p
                exponent += 1
            if power == 1:
                return (*minimum[:i], exponent, *minimum[i+1:]), nodes, depth_limit
            continue
        # Remaining width of the index factor at minimum e is
        # 1/((p-1)*p^e). Split the coordinate with greatest width.
        i = min(free, key=lambda j: (ps[j]-1)*powers[j])
        stack.append((
            fixed,
            (*minimum[:i], minimum[i]+1, *minimum[i+1:]),
            (*powers[:i], powers[i]*ps[i], *powers[i+1:]),
            (*sums[:i], sums[i]+powers[i]*ps[i], *sums[i+1:]),
        ))
        stack.append(((*fixed[:i], minimum[i], *fixed[i+1:]), minimum, powers, sums))
    return None, nodes, depth_limit

if __name__ == '__main__':
    deficient_four = C * prod(first_four) < D * prod(p-1 for p in first_four)
    assert deficient_four
    total, nodes, depth_limit = 0, 0, 1
    print('Largest-prime bound:', largest_bound, 'prime table size:', len(primes), flush=True)
    for ps in supports(0, 5, (), C, 1, C, 1):
        exponents, visited, local_depth = search_exponents(ps)
        depth_limit = max(depth_limit, local_depth)
        total += 1
        nodes += visited
        if exponents is not None:
            t = prod(p**e for p, e in zip(ps, exponents))
            assert C*prod(sum(p**i for i in range(e+1)) for p,e in zip(ps,exponents))-D*t == TARGET
            print('WITNESS', ps, exponents, 'n=', 98595*t)
            break
    else:
        print('No five-base solution.', 'Prime supports:', total, 'Exponent nodes:', nodes, 'Largest exponent lower bound encountered:', depth_limit)
