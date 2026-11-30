#include <gmpxx.h>
#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
#include <numeric>
#include <stdexcept>
#include <type_traits>
#include <cstdlib>
#include <chrono>

using Wide = __uint128_t;
using Word = unsigned long;
constexpr Word C = 104, D = 105, E = 105;
Word seed, minExponent, maxPenultimate;
struct Overflow {};
template <class N> N mul(const N& a, const N& b) {
  if constexpr (std::is_same_v<N, Wide>) {
    N out;
    if (__builtin_mul_overflow(a,b,&out)) throw Overflow{};
    return out;
  } else return a*b;
}
template <class N> N add(const N& a, const N& b) {
  if constexpr (std::is_same_v<N, Wide>) {
    N out;
    if (__builtin_add_overflow(a,b,&out)) throw Overflow{};
    return out;
  } else return a+b;
}
template <class N> Word word(const N& a) {
  if constexpr (std::is_same_v<N, Wide>) {
    if ((a >> 64) != 0) throw Overflow{};
    return Word(a);
  } else {
    if (!a.fits_ulong_p()) throw std::runtime_error("prime bound exceeds word");
    return a.get_ui();
  }
}
template <class N> std::string num(const N& a) {
  if constexpr (std::is_same_v<N, Wide>) {
    const Word limbs[2] = {Word(a), Word(a >> 64)};
    mpz_class out;
    mpz_import(out.get_mpz_t(), 2, -1, sizeof(Word), 0, 0, limbs);
    return out.get_str();
  } else return a.get_str();
}

struct State {
  std::vector<Word> sievePrimes;
  std::vector<bool> prime;
  std::array<Word,7> bases{};
  Word prefixes = 0, boxes = 0, assign = 0, big = 0, terminals = 0;
  unsigned maxExponent = 0;
  State() : prime(2000001, true) {
    prime[0]=prime[1]=false;
    for (Word p=2; p*p<prime.size(); ++p)
      if (prime[p]) for (Word k=p*p; k<prime.size(); k+=p) prime[k]=false;
    for (Word p=631; p<17100; ++p) if (prime[p]) sievePrimes.push_back(p);
  }
  bool possiblePrime(Word p) const {
    // Actual primes pass this test, including beyond the sieve. Treat any
    // pseudoprime as an extra case to be examined, never as a rejection.
    if (p<prime.size()) return prime[p];
    const mpz_class n(p);
    return mpz_probab_prime_p(n.get_mpz_t(), 12) != 0;
  }
};

template <class N> struct Box {
  std::array<N,7> power{};
  std::array<N,7> sum{};
  std::array<unsigned,7> exp{};
  unsigned fixed = 0;
};

template <class N> bool terminal(State& s, const Box<N>& b, const std::array<Word,7>& ps,
                                 unsigned size, unsigned i, const N& minT, const N& minS) {
  ++s.terminals;
  const N p = ps[i];
  const N c = minS/b.sum[i];
  const N d = mul<N>(N(D),N(minT/b.power[i]));
  const N hi = mul<N>(c,p);
  const N correction = mul<N>(d,N(p-1));
  if (hi <= correction) return false;
  const N coeff = hi-correction;
  const N rhs = add<N>(c,mul<N>(N(E),N(p-1)));
  if (rhs % coeff != 0) return false;
  N root = rhs/coeff;
  if (root < b.power[i]) return false;
  const N power = root;
  while (root % p == 0) root /= p;
  if (root != 1) return false;
  std::cerr<<"ARITHMETIC WITNESS ";
  for (unsigned j=0;j<size;++j) std::cerr<<ps[j]<<' ';
  std::cerr<<" variable power "<<num(power)<<'\n';
  return true;
}

template <class N> bool visit(State& s, Box<N>& b, unsigned size) {
  ++s.boxes;
  const auto& ps=s.bases;
  N minS(C), minT(1);
  for (unsigned i=0;i<size;++i) {
    minS=mul<N>(minS,b.sum[i]);
    minT=mul<N>(minT,b.power[i]);
  }
  const N target = mul<N>(N(D),minT);
  // For a known support (6 primes), use the absolute excess monotonicity
  // whenever the minimum abundancy is already above the threshold.
  if (size==7) {
    if (minS >= target) {
      const N excess=minS-target;
      if (excess > E) return false;
      if (excess == E) {
        std::cerr<<"ARITHMETIC WITNESS ";
        for (unsigned i=0;i<size;++i) std::cerr<<ps[i]<<'^'<<b.exp[i]<<' ';
        std::cerr<<'\n';
        return true;
      }
    }
  } else if (minS >= target) return false;

  const unsigned freeCount = size-__builtin_popcount(b.fixed);
  if (size==7 && !freeCount) return false;

  unsigned split=0;
  if (freeCount) {
    while (b.fixed & (1u<<split)) ++split;
    if (size==7 && freeCount==1) return terminal(s,b,ps,size,split,minT,minS);
  }

  N hiS(C), hiD(D);
  for (unsigned i=0;i<size;++i) {
    if (b.fixed & (1u<<i)) {
      hiS=mul<N>(hiS,b.sum[i]);
      hiD=mul<N>(hiD,b.power[i]);
    } else {
      hiS=mul<N>(hiS,N(ps[i]));
      hiD=mul<N>(hiD,N(ps[i]-1));
    }
  }
  if (size==7) {
    if (hiS<=hiD) return false;
  } else {
    const Word qMinOrder=ps[5]+2;
    const N minDen = target-minS;
    const N lo = (minS-E-1)/minDen+1;
    if (hiD>hiS) {
      const N hi = (hiD-1)/(hiD-hiS);
      if (hi < lo || hi < qMinOrder) return false;
      const N lower=lo>qMinOrder?lo:N(qMinOrder);
      if (hi-lower<=5 || !freeCount) {
        const Word first=word(lower)|1, last=word(hi);
        if (last>=~Word(0)-2) throw std::runtime_error("terminal prime bound too large");
        for (Word q=first; q<=last; q+=2) {
          if (!s.possiblePrime(q)) continue;
          ++s.assign;
          s.bases[6]=q;
          b.power[6]=q;
          b.sum[6]=N(q)+1;
          b.exp[6]=1;
          if (visit(s,b,7)) return true;
        }
        return false;
      }
    }
  }
  if (!freeCount) throw std::logic_error("a deficient singleton must bound q");
  N width=mul<N>(N(ps[split]-1),b.power[split]);
  for (unsigned i=split+1;i<size;++i) {
    if (b.fixed & (1u<<i)) continue;
    const N w=mul<N>(N(ps[i]-1),b.power[i]);
    if (w<width) {
      split=i;
      width=w;
    }
  }
  b.fixed |= (1u<<split);
  const bool found=visit(s,b,size);
  b.fixed &= ~(1u<<split);
  if (found) return true;
  const N pOld=b.power[split], sOld=b.sum[split];
  b.power[split]=mul<N>(pOld,N(ps[split]));
  b.sum[split]=add<N>(sOld,b.power[split]);
  ++b.exp[split];
  s.maxExponent=std::max(s.maxExponent,b.exp[split]);
  const bool tailFound=visit(s,b,size);
  --b.exp[split];
  b.power[split]=pOld;
  b.sum[split]=sOld;
  return tailFound;
}

template <class N> bool runPrefix(State& s) {
  Box<N> b;
  for (unsigned i=0;i<6;++i) {
    b.power[i]=s.bases[i];
    b.sum[i]=s.bases[i]+1;
    b.exp[i]=1;
  }
  for (unsigned e=1;e<minExponent;++e) {
    b.power[0] *= seed;
    b.sum[0] += b.power[0];
    ++b.exp[0];
  }
  return visit(s,b,6);
}

bool enumerate(State& s, unsigned i, unsigned start, Wide U, Wide V, Wide L, Wide M,
               Word firstMin, Word firstMax) {
  if (i==6) {
    if (L>=M) return false;
    if (!(++s.prefixes % 1000000)) std::cerr<<"prefixes "<<s.prefixes<<" boxes "<<s.boxes<<" big "<<s.big<<'\n';
    try {
      return runPrefix<Wide>(s);
    } catch (Overflow&) {
      ++s.big;
      return runPrefix<mpz_class>(s);
    }
  }
  for (unsigned j=start;j+7-i<=s.sievePrimes.size();++j) {
    const Word p=s.sievePrimes[j];
    if (p>maxPenultimate || (i==1 && p>firstMax)) break;
    if (i==1 && p<firstMin) continue;
    Wide bestU=U,bestV=V;
    for (unsigned h=j;h<j+7-i;++h) {
      bestU *= s.sievePrimes[h];
      bestV *= s.sievePrimes[h]-1;
    }
    if (bestU<=bestV) break;
    s.bases[i]=p;
    if (enumerate(s,i+1,j+1,U*p,V*(p-1),L*(p+1),M*p,firstMin,firstMax)) return true;
  }
  return false;
}

int main(int argc,char** argv) {
  State s;
    seed = argc > 1 ? std::stoul(argv[1]) : 317;
  minExponent = argc > 2 ? std::stoul(argv[2]) : 1;
  const Word firstMin = argc > 3 ? std::stoul(argv[3]) : 631;
  const Word firstMax = argc > 4 ? std::stoul(argv[4]) : 15490;
  if ((seed != 317 && seed != 313) || minExponent == 0 || minExponent > 3) return 2;
  s.bases[0] = seed;
  Wide a = C * seed, b = D * (seed-1);
  for (unsigned i=0; i<4; ++i) {
    a *= s.sievePrimes[i];
    b *= s.sievePrimes[i]-1;
  }
  if (a >= b) return 3;
  maxPenultimate = (2*b-1)/(b-a);
  if (s.sievePrimes.back() <= maxPenultimate) return 4;
  Wide pow = 1, sig = 1;
  for (unsigned i=0; i<minExponent; ++i) {
    pow *= seed;
    sig += pow;
  }
  std::cerr << "Penultimate prime bound " << maxPenultimate << '\n';
  const bool found=enumerate(s,1,0,C*seed,D*(seed-1),C*sig,D*pow,firstMin,firstMax);
  std::cout<< (found ? "WITNESS" : "No solution") << " with first prime in ["<<firstMin<<", "<<firstMax
           <<"], prefixes "<<s.prefixes<<", exponent boxes "<<s.boxes<<", prime completions "<<s.assign
           <<", single-exponent direct solves "<<s.terminals<<", GMP retries "<<s.big
           <<", largest exponent lower bound "<<s.maxExponent<<'\n';
}
