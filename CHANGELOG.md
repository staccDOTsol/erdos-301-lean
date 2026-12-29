# Changelog

## 2026-12-29T13:57Z - Add `Erdos301Box532.lean` (`2021/2418 = 0.8358147... < 163/195`)

- Added `Erdos301Box532.lean` (1,647 lines, 704,103 bytes, SHA256 `3b38ef0fe22a54cb121ca6219023ccaed5570aa9a3bc58720d25b35bca31fe3e`): zero imports, zero Mathlib, zero `sorry`, zero `native_decide`, zero errors, zero warnings.
- Proved `cert_720_ok` (0 axioms, 7,851-node kernel-`decide` DPLL cert on 30-element `Box 5x3x2`, all 17 certs totaling 22,876 nodes) and `7` std-3 theorems including `erdos301_upper_lt_163_195` (`195 * A.length <= 163 * N + C`) and `erdos301_upper_bound_2021_2418` (`2021/2418 = 0.8358147229... < 163/195 = 0.8358974359...`).
- Metric delta: asymptotic upper-bound density tightened from `983/1170 (~0.8401709)` to `2021/2418 (~0.8358147)`, improving past `hexagonmath.org`'s unformalized `163/195 (~0.8358974)`.
- Kept `Erdos301.lean`, `Erdos301Box432.lean`, and `LICENSE` byte-for-byte unchanged.
- Updated `README.md` (noting minor stale docstring comments at `Erdos301Box532.lean` L1517-1518 and L1544) and `SHA256SUMS.txt`.
- Verification: `lean -DautoImplicit=false Erdos301Box532.lean` (exit 0, 0 errors, 0 warnings), independent axiom audit, `shasum -a 256 -c SHA256SUMS.txt`.

## 2026-12-29T09:44Z - Add `Erdos301Box432.lean` (`983/1170 = 0.8401709...`)

- Commit `5199f7f`: added `Erdos301Box432.lean` (1,653 lines, 13 DPLL certs on `Box 4x3x2`, 4,344 total nodes) proving `erdos301_upper_lt_16_19` and `erdos301_upper_bound_983_1170`.
- Verification: exit 0, 0 errors, 0 warnings, `cert_360_ok` 0 axioms, 7 theorems std-3.

## 2026-12-29T09:38Z - Prior-art README credit

- Commit `8278d4b`: credited `FC#11078` (`17/20`) and `hexagonmath.org` (`163/195` unformalized) in `README.md`.

## 2026-12-29T09:38Z - Initial release `Erdos301.lean` (`232/273 = 0.8498168...`)

- Commit `708a63f`: added `Erdos301.lean` (1,664 lines, 9 DPLL certs on `Box 3x3x2`, 1,374 total nodes) proving `erdos301_lower_half`, `erdos301_no_rep_gt_half`, `erdos301_only_two_term_gt_third`, `erdos301_two_term_param`, `cert_180_ok` (0 axioms), `erdos301_upper_lt_17_20`, and `erdos301_upper_bound_232_273`.
