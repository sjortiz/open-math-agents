from collections import Counter
from heapq import merge
from pathlib import Path
from math import prod

def is_prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    for p in (3,5,7,11,13,17,19,23,29,31,37):
        if n % p == 0:
            return n == p
    assert n < 2**64
    d = n-1
    low = (d & -d)
    d //= low
    s = low.bit_length()-1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a % n == 0:
            continue
        w = pow(a,d,n)
        if w == 1 or w == n-1:
            continue
        for _ in range(s-1):
            w = w*w % n
            if w == n-1:
                break
        else:
            return False
    return True

def divisors(fs):
    ds = [1]
    for p,e in fs:
        ds = [d * p**i for d in ds for i in range(e+1)]
    return sorted(ds)

def subset_intervals(ds, cap):
    intervals = [(0,0)]
    for d in ds:
        if d > cap:
            break
        shifted = ((a+d, min(b+d,cap)) for a,b in intervals if a+d <= cap)
        new = []
        for a,b in merge(intervals,shifted):
            if new and a <= new[-1][1]+1:
                x,y = new[-1]
                if b > y:
                    new[-1]=(x,b)
            else:
                new.append((a,b))
        intervals=new
        if len(intervals) > 100_000:
            return None
    return intervals

def gaps(intervals, cap):
    start = 0
    for a,b in intervals:
        if start < a:
            yield start,a-1
        start = b+1
    if start <= cap:
        yield start,cap

def first_extensions(m,s,limit):
    delta = 2*m-s
    found = 0
    p = max(3,s//delta+1) | 1
    p_max = (4*s+delta-1)//(2*delta)
    while p <= p_max and found < limit:
        if m % p and is_prime(p):
            found += 1
            yield p
        p += 2

def scan(path):
    count = Counter()
    largest = 0
    for line in path.open():
        m,s,*f=map(int,line.split())
        fs=list(zip(f[::2],f[1::2]))
        assert prod(p**e for p,e in fs)==m
        ds=divisors(fs)
        assert sum(ds)==s
        count['cores'] += 1
        for p in first_extensions(m,s,16):
            count['deficient extensions'] += 1
            new_s=s*(p+1)
            new_delta=2*m*p-new_s
            low=max(p+2,new_s//(new_delta+1)+1)|1
            high=(new_s-1)//new_delta
            if low>high:
                continue
            cap=new_s-low*new_delta
            largest=max(largest,m*p*high)
            count['odd q values covered']+=(high-low)//2+1
            reach=subset_intervals(merge(ds,(p*d for d in ds)),cap)
            if reach is None:
                count['extensions stopped at interval limit']+=1
                continue
            for a,b in gaps(reach,cap):
                start=max(low,(new_s-b+new_delta-1)//new_delta)|1
                end=min(high,(new_s-a)//new_delta)
                for q in range(start,end+1,2):
                    if m%q==0:
                        continue
                    count['gap prime tests']+=1
                    if is_prime(q):
                        excess=new_s-new_delta*q
                        assert a<=excess<=b and 0<excess<q
                        print('WITNESS',m*p*q,fs,(p,1),(q,1),'excess',excess)
                        return
    print(dict(count))
    print('Candidate-size upper bound before odd primality and gap checks:',largest)

if __name__=='__main__':
    from random import Random
    import sys
    rng=Random(470)
    for _ in range(300):
        ds=sorted(rng.sample(range(1,100),12))
        cap=rng.randrange(200)
        reach=subset_intervals(iter(ds),cap)
        s={0}
        for d in ds:
            s|={a+d for a in s if a+d<=cap}
        assert s=={v for a,b in reach for v in range(a,b+1)}
    scan(Path(sys.argv[1]))
