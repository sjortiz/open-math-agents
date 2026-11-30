from math import isqrt
from pathlib import Path
import re

root = Path(__file__).resolve().parent / "six_shards"
primes = [
    p for p in range(631, 941, 2)
    if all(p % d for d in range(3, isqrt(p) + 1, 2))
]
sum_counts = [0] * 5
peak_exponent = 0
for p in primes:
    line = (root / f"{p}.out").read_text().strip()
    exact_summary = (
        rf"No solution with first prime in \[{p}, {p}\], prefixes (\d+), "
        r"exponent boxes (\d+), prime completions (\d+), "
        r"single-exponent direct solves (\d+), GMP retries (\d+), "
        r"largest exponent lower bound (\d+)"
    )
    match = re.fullmatch(exact_summary, line)
    assert match, f"Missing successful exclusion for first prime {p}"
    values = list(map(int, match.groups()))
    for i in range(5):
        sum_counts[i] += values[i]
    peak_exponent = max(peak_exponent, values[5])
assert sum_counts[0] == 46_119_527
labels = ("eligible prefixes", "exponent boxes", "prime completions",
          "single-exponent direct solves", "GMP retries")
print(f"No solution across all {len(primes)} first-prime shards.")
for label, count in zip(labels, sum_counts):
    print(f"{label}: {count:,}")
print(f"largest exponent lower bound visited: {peak_exponent}")
