# erdos-301-lean

Standalone zero-Mathlib Lean 4.37.1 formalization of Erdos Problem #301:

> Let `f(N)` be the maximum size of a subset `A` of `{1, ..., N}` with no
> distinct `a, b_1, ..., b_k` in `A` (`k >= 2`) satisfying
> `1/a = 1/b_1 + ... + 1/b_k`.

## Main Results (`Erdos301.lean`, 1,664 lines, zero imports)

All theorems compile cleanly with `lean -DautoImplicit=false Erdos301.lean`
using zero imports, zero Mathlib, zero `sorry`, and zero `native_decide`:

| Theorem | Statement | Axioms |
| --- | --- | --- |
| `Erdos301.erdos301_lower_half` | For all `N`, there exists a valid `A` in `{1..N}` with `2 * A.length >= N` (`A = (N/2, N]`). | `[propext, Classical.choice, Quot.sound]` |
| `Erdos301.erdos301_no_rep_gt_half` | No `a > N/2` has a representation with `k >= 2` distinct terms in `{1..N}`. | `[propext, Classical.choice, Quot.sound]` |
| `Erdos301.erdos301_only_two_term_gt_third` | For `a > N/3`, every valid representation has length exactly 2 (`1/a = 1/b + 1/c`). | `[propext, Classical.choice, Quot.sound]` |
| `Erdos301.erdos301_two_term_param` | Every `1/a = 1/b + 1/c` (`0 < a < b < c`) has `a = y*x*m`, `b = y*x*(x+m)`, `c = y*m*(x+m)` with `gcd(x, m) = 1`, `x < m`. | `[propext, Classical.choice, Quot.sound]` |
| `Erdos301.cert_180_ok` | Kernel `decide` check of the 619-node DPLL hitting-set certificate on `Box 3x3x2` (`omit >= 9` of 18 elements). | none (0 axioms) |
| `Erdos301.erdos301_master_bound` | Effective finite-`(U, V, W)` bound from disjoint `Box 3x3x2` multiplicative blocks and 9 DPLL certificates (`e in {6, 12, 15, 20, 30, 45, 60, 90, 180}`). | `[propext, Classical.choice, Quot.sound]` |
| `Erdos301.erdos301_upper_lt_17_20` | There exists `C` such that for all `N` and every valid `A` in `{1..N}`, `20 * A.length <= 17 * N + C`. | `[propext, Classical.choice, Quot.sound]` |
| `Erdos301.erdos301_upper_bound_232_273` | For all `epsNum, epsDen > 0`, there exists `C` such that `273 * epsDen * A.length <= (232 * epsDen + 273 * epsNum) * N + C` (density `232/273 = 0.8498168498... < 17/20 = 0.85 < 25/28 = 0.892857...`). | `[propext, Classical.choice, Quot.sound]` |

## Proof Outline

Consider the 18-element multiplicative box
`Box 3x3x2 = {2^i * 3^j * 5^k : 0 <= i < 3, 0 <= j < 3, 0 <= k < 2}` (maximum 180).
Call a positive integer `a` *good* if `v_2(a) % 3 = 0`, `v_3(a) % 3 = 0`, and
`v_5(a) % 2 = 0`. By uniqueness of `(v_2, v_3, v_5)` mod `(3, 3, 2)`, the
scaled blocks `a * Box 3x3x2` over distinct good `a` are pairwise disjoint.

Using a verified proof-carrying DPLL hitting-set checker (`checkCert_sound`),
nine kernel-`decide` certificates establish that any unit-fraction sum-free
set must omit at least `1, 2, 3, 4, 5, 6, 7, 8, 9` elements from
`a * (Box 3x3x2 cap {1..e})` at cutoffs `e = 6, 12, 15, 20, 30, 45, 60, 90, 180`.
The sum of reciprocal cutoffs is `41/90`, and the asymptotic density of good
integers is `(4/15) * (8/7) * (27/26) * (25/24) = 30/91`, yielding the
upper-bound density:

`1 - (30/91) * (41/90) = 1 - 41/273 = 232/273 = 0.8498168498...`

This strictly improves both Wouter van Doorn's elementary bound `25/28`
(`~0.8929`) and the `17/20` (`0.85`) benchmark (`FC#11078`). Note that
`hexagonmath.org` lists an unformalized `(2^4, 3^3, 5^2)` bound of `163/195`
(`~0.8359`), and the full Erdos #301 question (`f(N) = (1/2 + o(1))N`) remains
open.

## Verification

```sh
lean -DautoImplicit=false Erdos301.lean
shasum -a 256 -c SHA256SUMS.txt
```

Author: @staccoverflow
