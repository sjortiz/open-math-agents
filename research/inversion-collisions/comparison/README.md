# The collision test does not imply the registered security property

`Independence.lean` proves `collision_test_strictly_weaker` using both
packages. The raw-polynomial identity has exact independent-input collision
probability `2^(-n)`, which is eventually smaller than `n^(-k)` for every
fixed `k`. The identity fails the registered security quantifier because
the projected image is already a preimage. This formally separates the
collision condition from the later predictor exclusions.

Run the script with a built Formal Conjectures checkpoint, the collision
package, and the predictor package as its three positional arguments.
Each proof is recompiled in temporary storage.
