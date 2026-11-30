Research notes for Erdős Problems 470 and 963

Erdős 470(i) remains open. The artifacts under erdos-470 verify the
fixed-core construction, classify excess 630 for odd multiples of 315,
and record the completed and interrupted searches. These are research
artifacts for this branch. They do not assert the original conjecture.

- FixedGap.lean proves the divisor gap at 630 and proves that a
  multiplier satisfying the fixed-core equation gives an odd weird
  number. Core315Classification.lean verifies the classification and
  the lower bound on excess. SmallExcess.lean proves a weighted
  divisor-sum inequality used to prune multiplier searches.
- excess-630-notes.txt and six-speed-notes.txt describe the exhaustive
  five- and six-prime exclusion with uncapped exponents. The six_shards
  directory contains the 45 completed shard summaries. From erdos-470,
  run python3 summarize_six_shards.py to reproduce six-summary.txt.
- From erdos-470, run python3 five_bases.py and python3 verify_five.py
  for the two independent five-prime checks. The source and build
  instructions for the full six-prime computation are in
  six_speed.cpp and six-speed-notes.txt.
- seed315-notes.txt describes the additional fixed-excess searches.
  The two incomplete branches are identified there. For the broader
  interval search, compile core_scan.cpp and core_seeds.cpp with
  C++17 and GMP, as for six_speed.cpp. Run core_scan 250000000, and
  pass the output of core_seeds 250000000 to interval_scan.py as a
  filename argument.

Erdős 963 remains open. erdos-963/DimensionSeven.txt gives the rank
argument for the threshold f(256) >= 8 and identifies the already
recorded parity reduction. ParityReduction.lean independently checks
that reduction. The rank argument is written out in prose.

To check a Lean file, use Lean 4.33.1 and the Mathlib cache from this
repository's formal-conjectures checkout. From that checkout run
lake env lean /absolute/path/to/the/file.lean. The research Lean files
are standalone and print their axiom dependencies.
