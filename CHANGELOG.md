# Changelog

## 2026-12-29T14:12Z - Add `Erdos301Box632.lean` (`2047/2457 = 0.8331298... < 5/6`)

- Added `Erdos301Box632.lean` (1,653 lines, 1,045,836 bytes, SHA256 `30d64fdfff68746cb06bac3ad8ddef25785f1ab91c174b6d2af54ad0d52087ac`): zero imports, zero Mathlib, zero `sorry`, zero `native_decide`, zero errors, zero warnings.
- Proved `cert_240_ok` (0 axioms, 9,092 nodes), `cert_360_ok` (0 axioms, 8,517 nodes; all 18 certs on 36-element `Box 6x3x2` totaling 33,565 nodes verified) and `7` std-3 theorems including `erdos301_upper_lt_5_6` (`6 * A.length <= 5 * N + C`) and `erdos301_upper_bound_2047_2457` (`2047/2457 = 0.8331298331... < 5/6 = 0.8333333333...`).
- Metric delta: asymptotic upper-bound density tightened from `2021/2418 (~0.8358147)` to `2047/2457 (~0.8331298)`, breaking strictly below `5/6`.
- Kept `Erdos301.lean`, `Erdos301Box432.lean`, `Erdos301Box532.lean`, and `LICENSE` byte-for-byte unchanged.
- Updated `README.md` (noting minor stale docstring at `Erdos301Box632.lean` L1550) and `SHA256SUMS.txt`.
- Verification: `lean -DautoImplicit=false Erdos301Box632.lean` (exit 0, 0 errors, 0 warnings), independent axiom audit, `shasum -a 256 -c SHA256SUMS.txt`.

## 2026-12-29T13:57Z - Add `Erdos301Box532.lean` (`2021/2418 = 0.8358147... < 163/195`)

- Commit `ba65189`: added `Erdos301Box532.lean` (1,647 lines, 17 DPLL certs on `Box 5x3x2`, 22,876 total nodes) proving `cert_720_ok` (0 axioms), `erdos301_upper_lt_163_195`, and `erdos301_upper_bound_2021_2418`.
- Verification: exit 0, 0 errors, 0 warnings, `cert_720_ok` 0 axioms, 7 theorems std-3.

## 2026-12-29T09:44Z - Add `Erdos301Box432.lean` (`983/1170 = 0.8401709...`)

- Commit `5199f7f`: added `Erdos301Box432.lean` (1,653 lines, 13 DPLL certs on `Box 4x3x2`, 4,344 total nodes) proving `erdos301_upper_lt_16_19` and `erdos301_upper_bound_983_1170`.

## 2026-12-29T09:38Z - Prior-art README credit

- Commit `8278d4b`: credited `FC#11078` (`17/20`) and `hexagonmath.org` (`163/195` unformalized) in `README.md`.

## 2026-12-29T09:38Z - Initial release `Erdos301.lean` (`232/273 = 0.8498168...`)

- Commit `708a63f`: added `Erdos301.lean` (1,664 lines, 9 DPLL certs on `Box 3x3x2`, 1,374 total nodes) proving `erdos301_lower_half`, `erdos301_no_rep_gt_half`, `erdos301_only_two_term_gt_third`, `erdos301_two_term_param`, `cert_180_ok` (0 axioms), `erdos301_upper_lt_17_20`, and `erdos301_upper_bound_232_273`.
