/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Proofs.Brownian
import SheffieldHamburger.Proofs.BrownianWalk
import SheffieldHamburger.Proofs.BrownianS7
import SheffieldHamburger.Proofs.Fractions2

/-!
# T1 (`brownianlimit`), verbatim, with every input discharged

* tightness: `BM.T1_tight` from the proved L12 `Sheffield.wordlength`;
* limit path: `BM.T1_charFun_bm`;
* walk's finite-dimensional limits: `BM.T1_charFun_walk_proved`, which needs
  - L1 = `Sheffield.pchivariance` (Fractions2.lean),
  - L12 = `Sheffield.wordlength` (Tails.lean),
  - `hEF` = `BM.T1_EF_small`, which needs S7 = `BM.S7_burgerless_proved` (BrownianS7.lean).
-/

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield.Proved

/-- **T1** (`t.brownianlimit`, l.333). As `ε → 0`, `ε A_{t/ε²}` converges in law to
`(B¹_{αt}, B²_t)`, with respect to the `L^∞` metric on every compact interval, where
`α = max{1-2p, 0}`.

Formalization: fix the compact interval `[-T, T]`. Convergence in law in `C([-T,T], ℝ²)` (with
the sup metric, which is the compact-open topology) means convergence of `E[F(·)]` for every
bounded continuous `F`. The limit is the law of `bmLimitPath B α T` for any family `B` of four
independent standard Brownian motions (Mathlib's `IsBrownianReal`) on any probability space.

FAITHFULNESS NOTE: the paper does not say whether "compact interval" includes negative times.
`A_t` is defined for all `t ∈ ℝ`, so we use the two-sided statement on `[-T, T]`, which implies the
one-sided one. We quantify over every realization of Brownian motion instead of fixing a Wiener
measure. The limit law is unique, so this is equivalent given that such a realization exists. -/
theorem _root_.Sheffield.brownianlimit (p : unitInterval) (T : ℝ) (hT : 0 < T)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (F : BoundedContinuousFunction C(Set.Icc (-T) T, ℝ × ℝ) ℝ) :
    (∀ ε, AEStronglyMeasurable (fun X => F (rescaledPath X ε T)) (mu p)) ∧
    Tendsto (fun ε => ∫ X, F (rescaledPath X ε T) ∂(mu p)) (𝓝[>] 0)
      (𝓝 (∫ ω, F (bmLimitPath B (alpha p) T ω) ∂P')) :=
  brownianlimit_of_inputs p T hT P' B hB hind F (fun I L =>
    BM.T1_charFun_walk_proved p T hT (Sheffield.pchivariance p)
      (Sheffield.wordlength p)
      (fun hchi => BM.T1_EF_small p hchi (BM.S7_burgerless_proved p hchi)) I L)

end Sheffield.Proved

