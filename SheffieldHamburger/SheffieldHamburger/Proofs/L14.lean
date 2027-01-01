/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Defs
import SheffieldHamburger.Proofs.InfStacks
import SheffieldHamburger.Proofs.Tails

/-!
# L14, verbatim

The conditional version `zerovariancemeansmaximumdnsmall_of_translateprob` (InfStacks.lean) takes
the statement of `translateprob` as a hypothesis; `translateprob` is proved in Tails.lean.
They could not be imported together until the helper-name clashes were removed.
-/

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal unitInterval

namespace Sheffield.Proved

/-- **L14** (`l.zerovariancemeansmaximumdnsmall`, l.704): if `Var[𝒟_n] = o(n)` then for each fixed
`t > 0`, `n^{-1/2} max{|𝒟_j| : 1 ≤ j < nt}` tends to `0` in probability.

FAITHFULNESS NOTE: the paper's `j < nt⌋` has a stray `⌋`. We read the range as `1 ≤ j < nt`. -/
theorem _root_.Sheffield.zerovariancemeansmaximumdnsmall (p : unitInterval)
    (h : (fun n : ℕ => varD p n) =o[atTop] (fun n : ℕ => (n : ℝ))) (t : ℝ) (ht : 0 < t) :
    TendstoInMeasure (mu p) (fun (n : ℕ) X => (maxAbsD X n t : ℝ) / Real.sqrt n) atTop
      (fun _ => 0) :=
  zerovariancemeansmaximumdnsmall_of_translateprob p (translateprob p) h t ht

end Sheffield.Proved

