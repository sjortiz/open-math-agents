#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <vector>
#include <gmpxx.h>

using U = uint64_t;
using W = __uint128_t;
using S = __int128_t;
using Factor = std::pair<U, unsigned>;

std::string decimal(W n) {
    if (n == 0) return "0";
    std::string result;
    while (n > 0) {
        result.push_back('0' + n % 10);
        n /= 10;
    }
    std::reverse(result.begin(), result.end());
    return result;
}

class PrimeTable {
    U limit;
    std::vector<uint16_t> least;

    static U power_mod(U base, U exponent, U modulus) {
        U result = 1;
        for (; exponent; exponent >>= 1) {
            if (exponent & 1) result = W(result) * base % modulus;
            base = W(base) * base % modulus;
        }
        return result;
    }

public:
    explicit PrimeTable(U bound) : limit(bound), least((limit + 1) / 2) {
        assert(limit <= U(65535) * 65535);
        for (U p = 3; p * p <= limit; p += 2) {
            if (least[p / 2]) continue;
            for (U n = p * p; n <= limit; n += 2 * p) {
                if (!least[n / 2]) least[n / 2] = p;
            }
        }
    }

    U factor(U odd) const {
        assert(1 < odd && (odd & 1) && odd <= limit);
        return least[odd / 2] ? least[odd / 2] : odd;
    }

    bool prime(U n) const {
        if (n < 2 || !(n & 1)) return n == 2;
        if (n <= limit) return least[n / 2] == 0;
        U odd_part = n - 1;
        int shift = __builtin_ctzll(odd_part);
        odd_part >>= shift;
        for (U base : {2, 325, 9375, 28178, 450775, 9780504, 1795265022}) {
            base %= n;
            if (!base) continue;
            U x = power_mod(base, odd_part, n);
            if (x == 1 || x == n - 1) continue;
            for (int i = 1; i < shift && x != n - 1; ++i) {
                x = W(x) * x % n;
            }
            if (x != n - 1) return false;
        }
        return true;
    }
};

bool reachable(U target, const std::vector<Factor>& factors) {
    std::vector<U> divisors{1};
    for (auto [p, e] : factors) {
        if (p > target) break;
        const size_t old_size = divisors.size();
        U power = 1;
        for (unsigned i = 0; i < e && power <= target / p; ++i) {
            power *= p;
            for (size_t j = 0; j < old_size; ++j) {
                if (divisors[j] <= target / power) {
                    divisors.push_back(divisors[j] * power);
                }
            }
        }
    }
    std::sort(divisors.begin(), divisors.end());
    mpz_class sums = 1;
    mpz_class shifted;
    for (U d : divisors) {
        mpz_mul_2exp(shifted.get_mpz_t(), sums.get_mpz_t(), d);
        mpz_ior(sums.get_mpz_t(), sums.get_mpz_t(), shifted.get_mpz_t());
        if (mpz_tstbit(sums.get_mpz_t(), target)) return true;
        mpz_fdiv_r_2exp(sums.get_mpz_t(), sums.get_mpz_t(), target + 1);
    }
    return false;
}

struct Stats {
    U cores = 0;
    U largest_excess = 0;
    std::array<U, 4> checks{};
    std::map<W, U> seen;

    void check(U core, W multiplier, U excess, int kind, U p, U q, unsigned e,
               const std::vector<Factor>& factors) {
        ++checks[kind];
        largest_excess = std::max(largest_excess, excess);
        W n = core * multiplier;

        auto [it, inserted] = seen.emplace(n, excess);
        if (!inserted) {
            assert(it->second == excess);
            return;
        }
        if (reachable(excess, factors)) return;
        std::cout << "WITNESS n=" << decimal(n) << " core=" << core
                  << " p=" << p << " e=" << e << " q=" << q
                  << " excess=" << excess << std::endl;
        std::exit(0);
    }
};

// The excess of base*r^e is (r^e * (s-delta*(r-1))-s)/(r-1).
// For e >= 2, excess in (0, r) forces s/delta < r < s/delta+1.
// Once the excess is positive, its next increment is at least r.
void check_repeated_prime(Stats& stats, const PrimeTable& primes, U core,
                          U s, U delta, U first_prime,
                          const std::vector<Factor>& factors) {
    if (s % delta == 0) return;
    const U r = s / delta + 1;
    if (r < 3 || r <= first_prime || !(r & 1) || core % r == 0 || !primes.prime(r)) return;
    S excess = S(s) - S(delta) * r;
    W power = r;
    unsigned exponent = 1;
    do {
        excess = excess * r + s;
        power *= r;
        ++exponent;
    } while (excess <= 0);
    const U cutoff = first_prime ? first_prime : r;
    if (excess >= cutoff) return;
    int kind = first_prime ? 3 : 1;
    if (first_prime) {
        stats.check(core, W(first_prime) * power, excess, kind, first_prime, r, exponent, factors);
    } else {
        stats.check(core, power, excess, kind, r, 0, exponent, factors);
    }
}

int main(int argc, char** argv) {
    const U bound = argc > 1 ? std::stoull(argv[1]) : 100000000;
    assert(bound >= 500 && bound <= 500000000);
    const PrimeTable primes(bound);
    Stats stats;
    std::vector<Factor> factors;
    factors.reserve(16);
    for (U m = 3; m <= bound; m += 2) {
        U remaining = m;
        U s = 1;
        factors.clear();
        while (remaining > 1) {
            const U p = primes.factor(remaining);
            U power = 1;
            U sum = 1;
            unsigned e = 0;
            do {
                remaining /= p;
                power *= p;
                sum += power;
                ++e;
            } while (remaining % p == 0);
            s *= sum;
            factors.emplace_back(p, e);
        }
        if (s >= 2 * m) continue;
        ++stats.cores;
        const U delta = 2 * m - s;

        U one_lower = std::max<U>(3, s / (delta + 1) + 1) | 1;
        for (U p = one_lower; p <= (s - 1) / delta; p += 2) {
            if (m % p == 0 || !primes.prime(p)) continue;
            stats.check(m, p, s - delta * p, 0, p, 0, 1, factors);
        }

        check_repeated_prime(stats, primes, m, s, delta, 0, factors);

        U two_lower = std::max<U>(3, s / delta + 1) | 1;
        U two_upper = (4 * s + delta - 1) / (2 * delta);
        for (U p = two_lower; p <= two_upper; p += 2) {
            if (m % p == 0 || !primes.prime(p)) continue;
            U next_delta = delta * p - s;
            U next_s = s * (p + 1);
            check_repeated_prime(stats, primes, m, next_s, next_delta, p, factors);
            U q_lower = std::max(p + 1, (next_s - p) / next_delta + 1) | 1;
            for (U q = q_lower; q <= (next_s - 1) / next_delta; q += 2) {
                if (m % q == 0 || !primes.prime(q)) continue;
                stats.check(m, W(p) * q, next_s - next_delta * q, 2, p, q, 1, factors);
            }
        }
    }
    std::cout << "Bound: " << bound << "\nDeficient cores: " << stats.cores
              << "\nCandidate checks by type (p, p^e with e>=2, pq, pq^e with e>=2): "
              << stats.checks[0] << ", " << stats.checks[1] << ", " << stats.checks[2] << ", " << stats.checks[3]
              << "\nDistinct candidates: " << stats.seen.size()
              << "\nLargest candidate: " << decimal(stats.seen.rbegin()->first)
              << "\nLargest excess: " << stats.largest_excess << '\n';
}
