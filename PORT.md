# Changes for Lean 4.34.0-rc2

The files of this repository are the work of **Shreya Dhar**, commit 0f10972 of [ShreyaDhar975/sheffield-hamburger-lean](https://github.com/ShreyaDhar975/sheffield-hamburger-lean), written for Lean 4.36.0 and Mathlib v4.36.0.
This branch makes them compile with the older Lean 4.34.0-rc2 and Mathlib a4c8ef0a, which [subcritical-fk-lean](https://github.com/leobon12/subcritical-fk-lean) uses. The changes were made by AI agents in that project. Nothing else is changed; all theorems and definitions are word for word the original ones.

- **All 35 Lean files:** one comment in front, which names the author and the original commit.
- **`Defs`:** in the proof that `symLaw` is a probability measure, `Measure.add_apply` and `Measure.smul_apply` instead of `FunLike.coe_add`, `FunLike.coe_smul`, `Pi.add_apply`, `Pi.smul_apply`.
- **`Proofs/FosterLyapunov`:** `ENNReal.sum_le_tsum` and `ENNReal.tsum_le_tsum` instead of the names without `ENNReal`.
- **`Proofs/Fractions`, `Proofs/Martingales`:** `Nat.cast_le.mpr` instead of `exact_mod_cast`, at six places and at one place.
- **`Proofs/Bottleneck`:** `ENNReal.tsum_le_tsum`, and `Nat.cast_le.mpr` instead of `exact_mod_cast` at six places.
- **`Proofs/BrownianWalk`:** in `prod_factor_bound` the function in `integral_nonneg` is written out.
- **`Proofs/Remarks2`:** in `rmk2_window_sym` two equivalences are turned into equations by `propext`.
- **`Proofs/Subexp`:** `Int.even_coe_nat` instead of `Int.even_natCast`.
- **`Proofs/PaperErrors`:** in `cpois_mean`, `HasSum.congr_fun` instead of `convert`.
- **`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`:** the older versions. The section `[leanOptions]` is left out: the files were compiled without options.
