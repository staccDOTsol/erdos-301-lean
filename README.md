# erdos-301-lean

Standalone zero-Mathlib Lean 4.37.1 formalization of Erdos Problem #301:

> Let `f(N)` be the maximum size of a subset `A` of `{1, ..., N}` with no
> distinct `a, b_1, ..., b_k` in `A` (`k >= 2`) satisfying
> `1/a = 1/b_1 + ... + 1/b_k`.

Both files compile cleanly with `lean -DautoImplicit=false <file>.lean`
using zero imports, zero Mathlib, zero `sorry`, and zero `native_decide`.

## Best Formalized Bound: `983/1170 = 0.8401709...` (`Erdos301Box432.lean`, 1,653 lines)

Uses the 24-element multiplicative box
`Box 4x3x2 = {2^i * 3^j * 5^k : 0 <= i < 4, 0 <= j < 3, 0 <= k < 2}` (max 360),
density `4/13`, and 13 kernel-`decide` DPLL hitting-set certificates
(`omit >= 1..13` at `e = 6, 12, 15, 20, 30, 36, 40, 45, 60, 90, 120, 180, 360`;
4,344 total nodes, `sum 1/e = 187/360`), yielding:

`1 - (4/13) * (187/360) = 1 - 187/1170 = 983/1170 = 0.8401709401...`

| Theorem | Statement | Axioms |
| --- | --- | --- |
| `Erdos301Box432.cert_360_ok` | Kernel `decide` check of the 1,695-node DPLL certificate on `Box 4x3x2` (`omit >= 13` of 24 elements). | none (0 axioms) |
| `Erdos301Box432.erdos301_master_bound` | Effective finite-`(U, V, W)` bound from disjoint `Box 4x3x2` blocks and 13 DPLL certificates. | `[propext, Classical.choice, Quot.sound]` |
| `Erdos301Box432.erdos301_upper_lt_16_19` | For all `N` and valid `A` in `{1..N}`, `19 * A.length <= 16 * N + C` (`16/19 = 0.842105...`). | `[propext, Classical.choice, Quot.sound]` |
| `Erdos301Box432.erdos301_upper_bound_983_1170` | For all `epsNum, epsDen > 0`, `1170 * epsDen * A.length <= (983 * epsDen + 1170 * epsNum) * N + C`. | `[propext, Classical.choice, Quot.sound]` |

## Earlier Bound: `232/273 = 0.8498168...` (`Erdos301.lean`, 1,664 lines)

Uses the 18-element box
`Box 3x3x2 = {2^i * 3^j * 5^k : 0 <= i < 3, 0 <= j < 3, 0 <= k < 2}` (max 180),
density `30/91`, and 9 kernel-`decide` DPLL certificates (`omit >= 1..9` at
`e = 6, 12, 15, 20, 30, 45, 60, 90, 180`; 1,374 total nodes, `sum 1/e = 41/90`),
yielding `1 - (30/91) * (41/90) = 232/273 = 0.8498168498...`:

| Theorem | Statement | Axioms |
| --- | --- | --- |
| `Erdos301.erdos301_lower_half` | For all `N`, there exists a valid `A` in `{1..N}` with `2 * A.length >= N` (`A = (N/2, N]`). | `[propext, Classical.choice, Quot.sound]` |
| `Erdos301.erdos301_no_rep_gt_half` | No `a > N/2` has a representation with `k >= 2` distinct terms in `{1..N}`. | `[propext, Classical.choice, Quot.sound]` |
| `Erdos301.erdos301_only_two_term_gt_third` | For `a > N/3`, every valid representation has length exactly 2 (`1/a = 1/b + 1/c`). | `[propext, Classical.choice, Quot.sound]` |
| `Erdos301.erdos301_two_term_param` | Every `1/a = 1/b + 1/c` (`0 < a < b < c`) has `a = y*x*m`, `b = y*x*(x+m)`, `c = y*m*(x+m)` with `gcd(x, m) = 1`, `x < m`. | `[propext, Classical.choice, Quot.sound]` |
| `Erdos301.cert_180_ok` | Kernel `decide` check of the 619-node DPLL certificate on `Box 3x3x2` (`omit >= 9` of 18 elements). | none (0 axioms) |
| `Erdos301.erdos301_upper_lt_17_20` | `20 * A.length <= 17 * N + C`. | `[propext, Classical.choice, Quot.sound]` |
| `Erdos301.erdos301_upper_bound_232_273` | `273 * epsDen * A.length <= (232 * epsDen + 273 * epsNum) * N + C`. | `[propext, Classical.choice, Quot.sound]` |

## Prior Art

`983/1170 (~0.8402)` strictly improves `232/273 (~0.8498)`, Wouter van
Doorn's elementary bound `25/28 (~0.8929)`, and the `17/20 (0.85)` benchmark
(`FC#11078`). `hexagonmath.org` lists an unformalized `(2^4, 3^3, 5^2)` bound
of `163/195 (~0.8359)`, and the full Erdos #301 question
(`f(N) = (1/2 + o(1))N`) remains open.

## Verification

```sh
lean -DautoImplicit=false Erdos301.lean
lean -DautoImplicit=false Erdos301Box432.lean
shasum -a 256 -c SHA256SUMS.txt
```

Author: @staccoverflow
