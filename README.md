> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# erdos-301-lean

Standalone zero-Mathlib Lean 4.37.1 formalization of Erdos Problem #301:

> Let `f(N)` be the maximum size of a subset `A` of `{1, ..., N}` with no
> distinct `a, b_1, ..., b_k` in `A` (`k >= 2`) satisfying
> `1/a = 1/b_1 + ... + 1/b_k`.

All nine files are standalone Lean 4 proofs with no imports, Mathlib,
`sorry`, or `native_decide`. See the verification commands below.

## Hybrid upper bound below 4/5

[Erdos301Hybrid.lean](Erdos301Hybrid.lean) proves for every N

```text
f(N) ≤ (5259982017923633209 / 6586838092800000000) N + 1537
     ≈ 0.79855948238249 N + 1537
```

The coefficient improves both the earlier `1543/1872` here and the
`7681/9360` coefficient of the larger local 4×3×2×2 calculation.
The theorem uses integer arithmetic throughout. The decimal is rounded.

| Theorem in `Erdos301Hybrid` | Consequence |
| --- | --- |
| `erdos301_hybrid_bound` | The exact bound above for every valid list |
| `erdos301_upper_111_139` | `139 f(N) ≤ 111 N + 213643` |
| `erdos301_upper_four_fifths` | `5 f(N) ≤ 4 N + 1341` |
| `erdos301_strict_four_fifths` | `5 f(N) < 4 N` for `N ≥ 450099` |

A mask records which divisors a reciprocal identity touches. Lean checks
the identities, then checks that enough divisors must be absent in each
prefix. The 48 divisors of 2520 give 29 thresholds. The 49 divisors of
151200 up to 140 give another 26. Grouping four tiles lets the proof use
the latter thresholds early and switch to separate tiles later. The
combined packing has 1,680 distinct elements and 1,015 thresholds counted
with multiplicity. Only dilations coprime to 210 are used.

Use the serial command in the verification section for this file. Disabling
asynchronous elaboration limits worker growth across the certificate
dependencies. The command also prints the axiom audit. The four bounds
depend exactly on
`[propext, Classical.choice, Quot.sound]`.

## Previous four-prime bound `7681/9360 = 0.8206197... < 821/1000` (`Erdos301Box4322Full.lean`, 10,630 lines)

Extends `Box 4x3x2x2` (`{2, 3, 5, 7}`, density `7/26`) to `<= 360` with 25
kernel-verified compositional DPLL hitting-set certificates (`omit >= 1..25`,
391,035 total nodes split into 3,388 O(1) chunks, zero `set_option`, zero
warnings, 3,472 theorems, `sum 1/e = 1679/2520`), proving
`cert_252_ok`, `cert_280_ok`, `cert_315_ok`, `cert_360_ok` (`[propext]`),
`erdos301_upper_lt_821_1000`, and `erdos301_upper_bound_7681_9360`
(`7681/9360 = 0.8206196581... < 821/1000`, std-3 axioms).

## Previous four-prime bound `1543/1872 = 0.8242521... < 33/40 = 0.825` (`Erdos301Box4322.lean`, 3,872 lines)

Uses the first 4-prime (`{2, 3, 5, 7}`) 48-element multiplicative box
`Box 4x3x2x2 = {2^i * 3^j * 5^k * 7^l : 0 <= i < 4, 0 <= j < 3, 0 <= k < 2, 0 <= l < 2}` (max 2,520),
density `7/26`, and 21 kernel-verified compositional DPLL hitting-set
certificates (`omit >= 1..21` at `e = 6, 12, 15, 20, 28, 30, 35, 36, 40, 45, 56, 60, 72, 84, 90, 105, 120, 126, 168, 180, 210`;
77,179 total nodes split into 772 O(1) compositional chunks,
**zero `set_option` overrides**, **zero warnings**, 852 theorems, `sum 1/e = 47/72`),
yielding:

`1 - (7/26) * (47/72) = 1543/1872 = 0.8242521368...`

This strictly beats `33/40 = 0.825` (`61,720 < 61,776`),
`1235/1488` (`0.8299731`, improved by `0.00572`),
`83/100`, `292/351`, `0.832`, `2047/2457`, `5/6`, `2021/2418`, `163/195`,
`983/1170`, `16/19`, `232/273`, `17/20`, and `25/28`.

| Theorem | Statement | Axioms |
| --- | --- | --- |
| `Erdos301Box4322.cert_168_ok` | Kernel compositional check on `Box 4x3x2x2 cap {1..168}` (`omit >= 19`). | `[propext]` |
| `Erdos301Box4322.cert_180_ok` | Kernel compositional check on `Box 4x3x2x2 cap {1..180}` (`omit >= 20`). | `[propext]` |
| `Erdos301Box4322.cert_210_ok` | Kernel compositional check on `Box 4x3x2x2 cap {1..210}` (`omit >= 21`). | `[propext]` |
| `Erdos301Box4322.erdos301_master_bound` | Effective finite-`(U, V, W, T)` bound from disjoint `Box 4x3x2x2` blocks and 21 DPLL certificates. | `[propext, Classical.choice, Quot.sound]` |
| `Erdos301Box4322.erdos301_upper_lt_33_40` | For all `N` and valid `A` in `{1..N}`, `40 * A.length <= 33 * N + C`. | `[propext, Classical.choice, Quot.sound]` |
| `Erdos301Box4322.erdos301_upper_bound_1543_1872` | For all `epsNum, epsDen > 0`, `1872 * epsDen * A.length <= (1543 * epsDen + 1872 * epsNum) * N + C`. | `[propext, Classical.choice, Quot.sound]` |

## Earlier Formalized Bounds

- **`1235/1488 = 0.8299731... < 83/100` (`Erdos301Box542.lean`, 3,329 lines):**
  40-element `Box 5x4x2` (max 1,080), density `9/31`, 23 compositional O(1)
  DPLL certificates (202,638 nodes, 825 chunks, `sum 1/e = 253/432`).
  Proves `cert_540_ok`, `cert_720_ok`, `cert_1080_ok` (`[propext]`),
  `erdos301_upper_lt_83_100`, and `erdos301_upper_bound_1235_1488`.
- **`292/351 = 0.8319088... < 0.832` (`Erdos301Box632Full.lean`, 2,231 lines):**
  Full 36-element `Box 6x3x2` (max 1,440), density `80/273`, 21 compositional
  O(1) DPLL certificates (92,168 nodes, 279 chunk `def`s, `sum 1/e = 413/720`).
  Proves `cert_480_ok`, `cert_720_ok`, `cert_1440_ok` (`[propext]`),
  `erdos301_upper_lt_832_1000`, and `erdos301_upper_bound_292_351`.
- **`2047/2457 = 0.8331298... < 5/6` (`Erdos301Box632.lean`, 1,653 lines):**
  `Box 6x3x2 cap {1..360}`, 18 kernel-`decide` DPLL certificates (33,565 nodes,
  `sum 1/e = 41/72`). Proves `cert_240_ok` (0 axioms), `cert_360_ok` (0 axioms),
  `erdos301_upper_lt_5_6`, and `erdos301_upper_bound_2047_2457`.
- **`2021/2418 = 0.8358147...` (`Erdos301Box532.lean`, 1,647 lines):**
  30-element `Box 5x3x2` (max 720), density `120/403`, 17 kernel-`decide` DPLL
  certificates (22,876 nodes, `sum 1/e = 397/720`). Proves `cert_720_ok`
  (0 axioms), `erdos301_upper_lt_163_195`, and `erdos301_upper_bound_2021_2418`.
- **`983/1170 = 0.8401709...` (`Erdos301Box432.lean`, 1,653 lines):**
  24-element `Box 4x3x2` (max 360), density `4/13`, 13 kernel-`decide` DPLL
  certificates (4,344 nodes, `sum 1/e = 187/360`). Proves `cert_360_ok`
  (0 axioms), `erdos301_upper_lt_16_19`, and `erdos301_upper_bound_983_1170`.
- **`232/273 = 0.8498168...` (`Erdos301.lean`, 1,664 lines):**
  18-element `Box 3x3x2` (max 180), density `30/91`, 9 kernel-`decide` DPLL
  certificates (1,374 nodes, `sum 1/e = 41/90`). Also proves
  `erdos301_lower_half`, `erdos301_no_rep_gt_half`,
  `erdos301_only_two_term_gt_third`, `erdos301_two_term_param`,
  `cert_180_ok` (0 axioms), `erdos301_upper_lt_17_20`, and
  `erdos301_upper_bound_232_273`.

## Prior Art

`1543/1872 (~0.8242521)` strictly improves `1235/1488 (~0.8299731)`,
`292/351 (~0.8319088)`, `2047/2457 (~0.8331298)`, `5/6 (~0.8333333)`,
`2021/2418 (~0.8358147)`, `983/1170 (~0.8402)`, `232/273 (~0.8498)`,
Wouter van Doorn's elementary bound `25/28 (~0.8929)`, the `17/20 (0.85)`
benchmark (`FC#11078`), and `hexagonmath.org`'s six-kernel Lean 4 formalization
of `17/20 = 0.85` (distinct from its unformalized `(2^4, 3^3, 5^2)` bound
`163/195 (~0.8358974)`). The full Erdos #301 question
(`f(N) = (1/2 + o(1))N`) remains open.

## Verification

```sh
lean -DautoImplicit=false Erdos301.lean
lean -DautoImplicit=false Erdos301Box432.lean
lean -DautoImplicit=false Erdos301Box532.lean
lean -DautoImplicit=false Erdos301Box632.lean
lean -DautoImplicit=false Erdos301Box632Full.lean
lean -DautoImplicit=false Erdos301Box542.lean
lean -DautoImplicit=false Erdos301Box4322.lean
lean -DautoImplicit=false Erdos301Box4322Full.lean
lean -j1 -DElab.async=false -DautoImplicit=false Erdos301Hybrid.lean
shasum -a 256 -c SHA256SUMS.txt
```

Author: @staccoverflow
