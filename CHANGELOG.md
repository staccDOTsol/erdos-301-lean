# Changelog

## 2026-12-30T22:41Z - Add `Erdos301Box4322Full.lean` (`7681/9360 = 0.8206197... < 821/1000`)

- Added `Erdos301Box4322Full.lean` (10,630 lines, 13,548,526 bytes, SHA256 `1c8220fa91d6d80d549e2c49e6d49e8c17d5382fdd51308595145759f43f74c6`): 4-prime (`{2, 3, 5, 7}`) box `Box 4x3x2x2 <= 360` (48 elements, density `7/26`), 25 compositional O(1) DPLL certificates (391,035 nodes, 3,388 chunks, 3,472 theorems, `sum 1/e = 1679/2520`), zero imports, zero Mathlib, zero `set_option`, zero `sorry`, zero `native_decide`, zero errors, zero warnings.
- Proved `cert_252_ok`, `cert_280_ok`, `cert_315_ok`, `cert_360_ok` (`[propext]`) and 7 std-3 theorems including `erdos301_upper_lt_821_1000` and `erdos301_upper_bound_7681_9360` (`7681/9360 ~0.8206197`, improving `1543/1872 ~0.8242521` by `0.0036325`; `Erdos301Hybrid.lean` at `~0.79856 < 4/5` remains the repository best bound).
- Clarified `hexagonmath.org` prior art in `README.md` (six-kernel Lean 4 formalization of `17/20 = 0.85`, distinct from unformalized `163/195`).
- Kept all 8 prior `.lean` files, `.github/FUNDING.yml`, and `LICENSE` byte-for-byte unchanged.
- Updated `README.md` and `SHA256SUMS.txt`.
- Verification: `lean -DautoImplicit=false Erdos301Box4322Full.lean` (exit 0, 0 errors, 0 warnings, 0 `set_option`), independent double-`PASS` axiom audit (`#5942` + `#6139`), `shasum -a 256 -c SHA256SUMS.txt`.

## 2026-12-30 - Hybrid upper bound below 4/5

- Added `Erdos301Hybrid.lean` with a kernel-checked mask verifier, 55 local
  thresholds, two levels of grouping and an explicit finite counting bound.
- Proved `f(N) ≤ (5259982017923633209 / 6586838092800000000) N + 1537`.
  The coefficient is approximately 0.7985594824. A separate estimate proves
  `5 f(N) < 4 N` for every `N ≥ 450099`.
- Checked the standalone file with Lean 4.37.1 and `-DautoImplicit=false`.
  The four final bounds depend exactly on `[propext, Classical.choice, Quot.sound]`.
- Refreshed the README and checksums. All earlier Lean files are unchanged.

## 2026-12-29T16:40Z - Add `Erdos301Box4322.lean` (`1543/1872 = 0.8242521... < 33/40 = 0.825`)

- Added `Erdos301Box4322.lean` (3,872 lines, 2,718,035 bytes, SHA256 `437bff8aafcb17216aafc0ebb4d2ad991ccf656eaea5107958e2172e6a3527c3`): first 4-prime (`{2, 3, 5, 7}`) box `Box 4x3x2x2` (48 elements, density `7/26`), zero imports, zero Mathlib, zero `set_option`, zero `sorry`, zero `native_decide`, zero errors, zero warnings.
- Compositional O(1) certificate proofs across 21 cutoffs `e in {6,12,15,20,28,30,35,36,40,45,56,60,72,84,90,105,120,126,168,180,210}` (77,179 total DPLL nodes, 772 chunks, 852 theorems, `sum 1/e = 47/72`).
- Proved `cert_168_ok`, `cert_180_ok`, `cert_210_ok` (strictly `[propext]`) and 7 std-3 theorems including `erdos301_upper_lt_33_40` (`40 * A.length <= 33 * N + C`) and `erdos301_upper_bound_1543_1872` (`1543/1872 = 0.8242521368... < 33/40 = 0.825`).
- Metric delta: asymptotic upper-bound density tightened from `1235/1488 (~0.8299731)` to `1543/1872 (~0.8242521)` (`-0.00572098`).
- Kept all 6 prior `.lean` files, `.github/FUNDING.yml`, and `LICENSE` byte-for-byte unchanged.
- Updated `README.md` (preserving Line-1 GitHub Sponsors banner) and `SHA256SUMS.txt`.
- Verification: `lean -DautoImplicit=false Erdos301Box4322.lean` (exit 0, 0 errors, 0 warnings, 0 `set_option`), independent double-`PASS` axiom audit (`#5430` + `#5431`), `shasum -a 256 -c SHA256SUMS.txt`.

## 2026-12-29T16:12Z - Add `Erdos301Box542.lean` (`1235/1488 = 0.8299731... < 83/100`)

- Added `Erdos301Box542.lean` (3,329 lines, 6,558,877 bytes, SHA256 `3cc53dd556f7fdb1739e953ea9d9f850523eb0506c493d923c55b23fd129e726`): zero imports, zero Mathlib, zero `set_option`, zero `sorry`, zero `native_decide`, zero errors, zero warnings.
- Compositional O(1) certificate proofs across all 23 cutoffs `e in {6,12,15,20,30,36,40,45,48,60,80,90,108,120,144,180,216,240,270,360,540,720,1080}` on the 40-element box `Box 5x4x2` (202,638 total DPLL nodes, 825 chunks, 904 theorems, `sum 1/e = 253/432`).
- Proved `cert_540_ok`, `cert_720_ok`, `cert_1080_ok` (strictly `[propext]`) and 7 std-3 theorems including `erdos301_upper_lt_83_100` (`100 * A.length <= 83 * N + C`) and `erdos301_upper_bound_1235_1488` (`1235/1488 = 0.8299731183... < 83/100`).
- Metric delta: asymptotic upper-bound density tightened from `292/351 (~0.8319088)` to `1235/1488 (~0.8299731)`.
- Kept `Erdos301.lean`, `Erdos301Box432.lean`, `Erdos301Box532.lean`, `Erdos301Box632.lean`, `Erdos301Box632Full.lean`, `.github/FUNDING.yml`, and `LICENSE` byte-for-byte unchanged.
- Updated `README.md` (preserving Line-1 GitHub Sponsors banner) and `SHA256SUMS.txt`.
- Verification: `lean -DautoImplicit=false Erdos301Box542.lean` (exit 0, 0 errors, 0 warnings, 0 `set_option`), independent double-`PASS` axiom audit, `shasum -a 256 -c SHA256SUMS.txt`.

## 2026-12-29T15:18Z - Add `Erdos301Box632Full.lean` (`292/351 = 0.8319088... < 0.832`)

- Added `Erdos301Box632Full.lean` (2,231 lines, 2,898,625 bytes, SHA256 `611dff6d643ff66063d0a8399f705835ac9c946e75561bd3bc86d81e2b61a287`): zero imports, zero Mathlib, zero `set_option`, zero `sorry`, zero `native_decide`, zero errors, zero warnings.
- Compositional O(1) certificate proofs across all 21 cutoffs `e in {6,12,15,20,30,36,40,45,48,72,80,90,96,144,160,180,240,360,480,720,1440}` (92,168 total DPLL nodes, 279 chunk `def`s, 205 O(1) `checkCert_br_ok`/`checkCert_unit_ok` apply lemmas).
- Proved `cert_480_ok`, `cert_720_ok`, `cert_1440_ok` (strictly `[propext]`) and 7 std-3 theorems including `erdos301_upper_lt_832_1000` (`1000 * A.length <= 832 * N + C`) and `erdos301_upper_bound_292_351` (`292/351 = 0.8319088319... < 0.832`).
- Metric delta: asymptotic upper-bound density tightened from `2047/2457 (~0.8331298)` to `292/351 (~0.8319088)`.
- Kept `Erdos301.lean`, `Erdos301Box432.lean`, `Erdos301Box532.lean`, `Erdos301Box632.lean`, and `LICENSE` byte-for-byte unchanged.
- Updated `README.md` and `SHA256SUMS.txt`.
- Verification: `lean -DautoImplicit=false Erdos301Box632Full.lean` (exit 0, 0 errors, 0 warnings, 0 `set_option`), independent double-`PASS` axiom audit, `shasum -a 256 -c SHA256SUMS.txt`.

## 2026-12-29T14:12Z - Add `Erdos301Box632.lean` (`2047/2457 = 0.8331298... < 5/6`)

- Commit `ea2f77c`: added `Erdos301Box632.lean` (1,653 lines, 18 DPLL certs on `Box 6x3x2 cap {1..360}`, 33,565 total nodes) proving `cert_240_ok` (0 axioms), `cert_360_ok` (0 axioms), `erdos301_upper_lt_5_6`, and `erdos301_upper_bound_2047_2457`.

## 2026-12-29T13:57Z - Add `Erdos301Box532.lean` (`2021/2418 = 0.8358147... < 163/195`)

- Commit `ba65189`: added `Erdos301Box532.lean` (1,647 lines, 17 DPLL certs on `Box 5x3x2`, 22,876 total nodes) proving `cert_720_ok` (0 axioms), `erdos301_upper_lt_163_195`, and `erdos301_upper_bound_2021_2418`.

## 2026-12-29T09:44Z - Add `Erdos301Box432.lean` (`983/1170 = 0.8401709...`)

- Commit `5199f7f`: added `Erdos301Box432.lean` (1,653 lines, 13 DPLL certs on `Box 4x3x2`, 4,344 total nodes) proving `erdos301_upper_lt_16_19` and `erdos301_upper_bound_983_1170`.

## 2026-12-29T09:38Z - Prior-art README credit

- Commit `8278d4b`: credited `FC#11078` (`17/20`) and `hexagonmath.org` (`163/195` unformalized) in `README.md`.

## 2026-12-29T09:38Z - Initial release `Erdos301.lean` (`232/273 = 0.8498168...`)

- Commit `708a63f`: added `Erdos301.lean` (1,664 lines, 9 DPLL certs on `Box 3x3x2`, 1,374 total nodes) proving `erdos301_lower_half`, `erdos301_no_rep_gt_half`, `erdos301_only_two_term_gt_third`, `erdos301_two_term_param`, `cert_180_ok` (0 axioms), `erdos301_upper_lt_17_20`, and `erdos301_upper_bound_232_273`.
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
