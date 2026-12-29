# erdos-301-lean

Standalone zero-Mathlib Lean 4.37.1 formalization of Erdos Problem #301:

> Let `f(N)` be the maximum size of a subset `A` of `{1, ..., N}` with no
> distinct `a, b_1, ..., b_k` in `A` (`k >= 2`) satisfying
> `1/a = 1/b_1 + ... + 1/b_k`.

All three files compile cleanly with `lean -DautoImplicit=false <file>.lean`
using zero imports, zero Mathlib, zero `sorry`, and zero `native_decide`.

## Best Formalized Bound: `2021/2418 = 0.8358147...` (`Erdos301Box532.lean`, 1,647 lines)

Uses the 30-element multiplicative box
`Box 5x3x2 = {2^i * 3^j * 5^k : 0 <= i < 5, 0 <= j < 3, 0 <= k < 2}` (max 720),
density `120/403`, and 17 kernel-`decide` DPLL hitting-set certificates
(`omit >= 1..17` at `e = 6, 12, 15, 20, 30, 36, 40, 45, 60, 72, 80, 90, 120, 180, 240, 360, 720`;
22,876 total nodes, `sum 1/e = 397/720`), yielding:

`1 - (120/403) * (397/720) = 1 - 397/2418 = 2021/2418 = 0.8358147229...`

This strictly beats `163/195 = 0.8358974359...` (`2021 * 195 = 394,095 < 394,134 = 163 * 2418`).

| Theorem | Statement | Axioms |
| --- | --- | --- |
| `Erdos301Box532.cert_720_ok` | Kernel `decide` check of the 7,851-node DPLL certificate on `Box 5x3x2` (`omit >= 17` of 30 elements). | none (0 axioms) |
| `Erdos301Box532.erdos301_master_bound` | Effective finite-`(U, V, W)` bound from disjoint `Box 5x3x2` blocks and 17 DPLL certificates. | `[propext, Classical.choice, Quot.sound]` |
| `Erdos301Box532.erdos301_upper_lt_163_195` | For all `N` and valid `A` in `{1..N}`, `195 * A.length <= 163 * N + C`. | `[propext, Classical.choice, Quot.sound]` |
| `Erdos301Box532.erdos301_upper_bound_2021_2418` | For all `epsNum, epsDen > 0`, `2418 * epsDen * A.length <= (2021 * epsDen + 2418 * epsNum) * N + C`. | `[propext, Classical.choice, Quot.sound]` |

Minor copy-paste docstring notes in `Erdos301Box532.lean` (zero impact on proved
theorems; file left untouched to preserve audited SHA256): lines 1517-1518
reference `19 * |A| <= 16 * N + C` and line 1544 references `0.8401709401...`,
while the actual theorem statements prove `195 * A.length <= 163 * N + C` and
`2021/2418 = 0.8358147229...`.

## Earlier Formalized Bounds

- **`983/1170 = 0.8401709...` (`Erdos301Box432.lean`, 1,653 lines):** 24-element
  `Box 4x3x2` (max 360), density `4/13`, 13 kernel-`decide` DPLL certificates
  (4,344 total nodes, `sum 1/e = 187/360`). Proves `cert_360_ok` (0 axioms),
  `erdos301_master_bound`, `erdos301_upper_lt_16_19` (`19 * A.length <= 16 * N + C`),
  and `erdos301_upper_bound_983_1170`.
- **`232/273 = 0.8498168...` (`Erdos301.lean`, 1,664 lines):** 18-element
  `Box 3x3x2` (max 180), density `30/91`, 9 kernel-`decide` DPLL certificates
  (1,374 total nodes, `sum 1/e = 41/90`). Also proves `erdos301_lower_half`,
  `erdos301_no_rep_gt_half`, `erdos301_only_two_term_gt_third`,
  `erdos301_two_term_param`, `cert_180_ok` (0 axioms),
  `erdos301_upper_lt_17_20`, and `erdos301_upper_bound_232_273`.

## Prior Art

`2021/2418 (~0.8358147)` strictly improves `983/1170 (~0.8402)`,
`232/273 (~0.8498)`, Wouter van Doorn's elementary bound `25/28 (~0.8929)`,
the `17/20 (0.85)` benchmark (`FC#11078`), and `hexagonmath.org`'s
unformalized `(2^4, 3^3, 5^2)` bound `163/195 (~0.8358974)`. The full
Erdos #301 question (`f(N) = (1/2 + o(1))N`) remains open.

## Verification

```sh
lean -DautoImplicit=false Erdos301.lean
lean -DautoImplicit=false Erdos301Box432.lean
lean -DautoImplicit=false Erdos301Box532.lean
shasum -a 256 -c SHA256SUMS.txt
```

Author: @staccoverflow
