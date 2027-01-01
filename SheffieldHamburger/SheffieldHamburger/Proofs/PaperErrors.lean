/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.DefsBlocksMaps

/-!
# Machine-checked falsifications of literal claims of the paper

Each section states a claim *literally as printed in the paper* (as a `def ... : Prop`) and proves
its negation, so that the corrections listed in `NOT_FORMALIZED.md` ("Corrections to the paper")
are themselves machine-checked.

1. L6, "(4)/(5) ⇒ (1)": `#burgers X(-O₁,0) ≥ #burgers E₋₁` is false.
2. l.754, *without* the paper's qualifier: "infinitely divisible, finite variance, mean zero ⇒
   Gaussian" is false (centred Poisson). The paper says "infinitely divisible *with the appropriate
   exponent*", i.e. with the `√n` scaling (a 2-stability condition), and that claim is true. So this
   shows only that the qualifier is essential; it is not an error in the paper.
3. U12: the paper's row `#comp(T) = 1 + #(F matched to C)` fails for the one-edge map.
4. L12: `P(sup |X(1,i)| > a√n) ≤ C₁ e^{-C₂ n}` for all `a > 0`, `n ≥ 1` is false. This is a typo
   in the statement: the paper's proof gives `C₁ e^{-C₂ a}`, which is what `Sheffield.wordlength` proves.
5. L12a constants: skipped (see the report).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield.PaperErrors
open Sheffield

/-! ## (1) L6: `#burgers X(-O₁,0) ≥ #burgers E₋₁` -/

/-- Paper, proof of L6 (l.548): "the number of burgers in `X(-O_1,0)` is at least the number in
`E_{-1}`", for every configuration for which `O₁` and `L₁` exist. -/
def L6BurgerClaim : Prop :=
  ∀ X : Seq, (∃ j, Opred X j) → (∃ j : ℕ, cntW (segment X (-(j : ℤ)) 0) = 1) →
    (Eleft X 1).burgers.length ≤ (window X (-Otime X 1) 0).burgers.length

/-- The counterexample word: `X(-3) = H`, `X(-2) = c`, `X(-1) = C`, `X(0) = c`,
and `H` elsewhere. -/
def cex1 : Seq := fun k =>
  if k = 0 then .order .C else if k = -1 then .burger .C else if k = -2 then .order .C
  else .burger .H

lemma sInf_eq_of {S : Set ℕ} {k : ℕ} (hk : k ∈ S) (hlt : ∀ j < k, j ∉ S) : sInf S = k :=
  le_antisymm (Nat.sInf_le hk) (by
    by_contra h
    push Not at h
    exact hlt _ h (Nat.sInf_mem ⟨k, hk⟩))

lemma cex1_O : Otime cex1 1 = 1 := by
  have : sInf (Set.ofPred (Opred cex1)) = 1 := by
    apply sInf_eq_of
    · show Opred cex1 1
      unfold Opred; decide
    · intro j hj
      have : j = 0 := by omega
      subst this
      show ¬ Opred cex1 0
      unfold Opred; decide
  simp [Otime, Nat.nth_zero, this]

lemma cex1_L : Ltime cex1 1 = 4 := by
  have : sInf {j : ℕ | cntW (segment cex1 (-(j : ℤ)) 0) = 1} = 4 := by
    apply sInf_eq_of
    · show cntW (segment cex1 (-((4 : ℕ) : ℤ)) 0) = 1
      decide
    · intro j hj
      interval_cases j <;> decide
  simp [Ltime, this]

/-- **The paper's L6 step is false**: with `X(-1)X(0) = C c` we get `O₁ = 1` and
`X(-O₁,0) = Cc = ∅` (no burgers), but `L₁ = 4` and `E₋₁ = X(-3,0) = H c C c` reduces to `c H`
(one burger). -/
theorem not_L6BurgerClaim : ¬ L6BurgerClaim := by
  intro h
  have h1 := h cex1 ⟨1, by unfold Opred; decide⟩ ⟨4, by decide⟩
  rw [cex1_O] at h1
  have e : Eleft cex1 1 = reduce [.burger .H, .order .C, .burger .C, .order .C] := by
    unfold Eleft
    rw [cex1_L]
    show reduce _ = _
    decide
  rw [e] at h1
  revert h1
  decide

/-! ## (3) U12: the table row `#comp(T) = 1 + #(F matched to C)` -/

/-- Paper's U12 table, literal rows for the number of components (l.~850):
`#comp(T) = 1 + #(F matched to C)` and `#comp(T') = 1 + #(F matched to H)`. -/
def U12TableLiteral : Prop :=
  ∀ (D : Type) [Fintype D] [DecidableEq D] (M : CombMap D), M.IsPlanar → ∀ (r : D) (T Tt : Finset D),
    M.EdgeClosed T → ∀ w : List Sym, M.EncodesVia r T Tt w →
      M.numComponents T = 1 + matchCount w (.burger .C) .flex ∧
      M.dual.numComponents (Finset.univ \ T) = 1 + matchCount w (.burger .H) .flex

/-- The one-edge map: two darts, `σ = id`, `α = swap`. -/
def oneEdge : CombMap Bool := ⟨1, Equiv.swap true false⟩

lemma card_quot_one (r : Bool → Bool → Prop) (h : r true false) : Nat.card (Quot r) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨Quot.mk _ true⟩⟩
  induction a using Quot.ind with | _ a => ?_
  induction b using Quot.ind with | _ b => ?_
  cases a <;> cases b
  · rfl
  · exact (Quot.sound h).symm
  · exact Quot.sound h
  · rfl

lemma card_quot_two (r : Bool → Bool → Prop) (h : ∀ a b, r a b → a = b) :
    Nat.card (Quot r) = 2 := by
  have e : Quot r ≃ Bool :=
    { toFun := Quot.lift id h
      invFun := Quot.mk r
      left_inv := fun q => by induction q using Quot.ind; rfl
      right_inv := fun b => rfl }
  rw [Nat.card_congr e]
  simp

lemma oneEdge_numVertices : oneEdge.numVertices = 2 := by
  apply card_quot_two
  intro a b hab
  simpa [oneEdge] using hab

lemma oneEdge_planar : oneEdge.IsPlanar := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · apply card_quot_one
    right; decide
  · have h1 : oneEdge.numEdges = 1 := card_quot_one _ (by decide)
    have h2 : oneEdge.numFaces = 1 := card_quot_one _ (by decide)
    rw [oneEdge_numVertices, h1, h2]; norm_num

/-- The word `H F` encodes the one-edge map with `T = ∅` (rooted at dart `true`), via the tree
`Tt = univ`. -/
lemma oneEdge_encodes :
    oneEdge.EncodesVia true (∅ : Finset Bool) Finset.univ [.burger .H, .flex] := by
  refine ⟨by decide, ⟨fun d _ => Finset.mem_univ _, ?_, ?_⟩, by decide, ?_⟩
  · apply card_quot_one
    right; exact ⟨Finset.mem_univ _, by decide⟩
  · rw [oneEdge_numVertices]; decide
  · intro d
    have : oneEdge.flippedAt true Finset.univ [.burger .H, .flex] d := by
      refine ⟨1, by decide, by decide, ?_⟩
      cases d <;> decide
    exact ⟨fun h => absurd h (Finset.notMem_empty d),
      fun h => absurd (iff_of_true (Finset.mem_univ d) this) h⟩

/-- **The paper's U12 table is false as printed**: for the one-edge map, `T = ∅`, the word is
`HF` and `(V, T)` has two components, while the literal row predicts `1 + #(F matched to C) = 1`. -/
theorem not_U12TableLiteral : ¬ U12TableLiteral := by
  intro h
  have := (h Bool oneEdge oneEdge_planar true ∅ Finset.univ (fun d hd => by simp at hd)
    _ oneEdge_encodes).1
  have h2 : oneEdge.numComponents ∅ = 2 := by
    apply card_quot_two
    intro a b hab
    simpa [oneEdge] using hab
  have h3 : matchCount [Sym.burger .H, Sym.flex] (.burger .C) .flex = 0 := by decide
  omega

/-! ## (4) L12: the exponent `e^{-C₂ n}` -/

/-- Paper's L12 as printed (l.687): `P(sup_{i ≤ n} |X(1,i)| > a√n) ≤ C₁ e^{-C₂ n}` for all
`a > 0` and `n ≥ 1`. This is a typo for `C₁ e^{-C₂ a}` (the paper's proof gives that bound, and
it is the one proved in `Sheffield.wordlength`). -/
def L12Literal (p : unitInterval) : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ a : ℝ, 0 < a → ∀ n : ℕ, 1 ≤ n →
    mu p {X | ∃ i ∈ Finset.Icc 1 n, a * Real.sqrt n < ((window X 1 i).length : ℝ)} ≤
      ENNReal.ofReal (C₁ * Real.exp (-C₂ * n))

lemma mu_burger_C (p : unitInterval) : mu p {X | X 1 = .burger .C} = ENNReal.ofReal (1 / 4) := by
  have h : {X : Seq | X 1 = .burger .C} = (fun X : Seq => X 1) ⁻¹' {.burger .C} := rfl
  rw [h, ← Measure.map_apply (measurable_pi_apply 1) (MeasurableSet.of_discrete)]
  unfold mu
  rw [Measure.infinitePi_map_eval]
  simp [symLaw]

/-- **L12 as printed is false** (for every `p`): taking `a` tiny, the event contains
`{X(1) is a burger}`, which has probability `1/4`, independent of `n`; so no bound
`C₁ e^{-C₂ n}` can hold. (The corrected bound `C₁ e^{-C₂ a}` is consistent with this.) -/
theorem not_L12Literal (p : unitInterval) : ¬ L12Literal p := by
  rintro ⟨C₁, C₂, hC₁, hC₂, h⟩
  -- pick n with C₁ e^{-C₂ n} < 1/4
  have ht : Tendsto (fun n : ℕ => C₁ * Real.exp (-C₂ * n)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => Real.exp (-C₂ * n)) atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      exact (tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg (by linarith)
    simpa using this.const_mul C₁
  obtain ⟨n, hn, hn1⟩ := ((ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))).and
    (eventually_ge_atTop 1)).exists
  have hnpos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hsub : {X : Seq | X 1 = .burger .C} ⊆
      {X | ∃ i ∈ Finset.Icc 1 n, (1 / (2 * Real.sqrt n)) * Real.sqrt n <
        ((window X 1 i).length : ℝ)} := by
    intro X hX
    refine ⟨1, by simp [hn1], ?_⟩
    have hX' : X 1 = .burger .C := hX
    have : (window X 1 ((1 : ℕ) : ℤ)).length = 1 := by
      simp [window, segment, reduce, Reduced.length, hX', Reduced.step, Reduced.empty]
    rw [this]
    have : (1 / (2 * Real.sqrt n)) * Real.sqrt n = 1 / 2 := by field_simp
    rw [this]; norm_num
  have h1 := (measure_mono hsub).trans (h (1 / (2 * Real.sqrt n)) (by positivity) n hn1)
  rw [mu_burger_C] at h1
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  linarith

/-! ## (2) l.754: "infinitely divisible, finite variance, mean zero ⇒ Gaussian" -/

/-- A probability measure on `ℝ` is infinitely divisible: for every `n ≥ 1` it is the `n`-fold
additive convolution of some probability measure `ν`. -/
def IsInfDivisible (μ : Measure ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    (fun m : Measure ℝ => ν.conv m)^[n] (Measure.dirac 0) = μ

/-- Paper l.754 **with the qualifier dropped**: a (limit) law which is infinitely divisible, with
finite variance and mean zero is a centred Gaussian. (In `ℝ`; the paper uses `ℝ²`.)

FAITHFULNESS NOTE: this is *weaker* than what the paper says. The paper's sentence is "infinitely
divisible with the appropriate exponent and mean zero, hence a centered Gaussian", where "the
appropriate exponent" refers to the `√n` scaling (the law of `A_t` is the sum of `k` i.i.d. copies
of the law of `A_{t/k}` rescaled by `√k`, a 2-stability condition), and that claim is true.
`not_GaussianClaim` shows only that the qualifier is necessary. -/
def GaussianClaim : Prop :=
  ∀ μ : Measure ℝ, IsProbabilityMeasure μ → IsInfDivisible μ → MemLp id 2 μ →
    ∫ x, x ∂μ = 0 → ∃ v : ℝ≥0, μ = gaussianReal 0 v

/-- The centred Poisson(1) law: `Poisson(1) - 1`. -/
def cpois : Measure ℝ := (poissonMeasure 1).map (fun n : ℕ => (n : ℝ) + -1)

lemma cpois_eq : cpois = (((poissonMeasure 1).map (Nat.cast : ℕ → ℝ)).conv (Measure.dirac (-1))) := by
  rw [Measure.conv_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

instance : IsProbabilityMeasure cpois := by
  unfold cpois
  infer_instance

lemma cpois_atom : cpois {-1} = ENNReal.ofReal (Real.exp (-1)) := by
  unfold cpois
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have : (fun n : ℕ => (n : ℝ) + -1) ⁻¹' {-1} = {0} := by
    ext n; simp
  rw [this, poissonMeasure_singleton]
  simp

lemma cpois_not_gaussian : ¬ ∃ v : ℝ≥0, cpois = gaussianReal 0 v := by
  rintro ⟨v, hv⟩
  have h := cpois_atom
  rw [hv] at h
  by_cases hv0 : v = 0
  · subst hv0
    rw [gaussianReal_zero_var] at h
    have h0 : (Measure.dirac (0 : ℝ)) {-1} = 0 := by simp
    rw [h0] at h
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' h.symm
  · have : gaussianReal 0 v {-1} = 0 := gaussianReal_absolutelyContinuous 0 hv0 (by simp)
    rw [this] at h
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' h.symm

lemma cpois_memLp : MemLp id 2 cpois := by
  unfold cpois
  rw [memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  rw [integrable_poissonMeasure_iff]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((Real.summable_pow_div_factorial 4).mul_left (Real.exp (-1)))
  have h1 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (((n : ℝ) + -1) ^ 2) ≤ 4 ^ n := by
    have : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h3 : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  simp only [NNReal.coe_one, one_pow, Function.comp_apply, Real.norm_eq_abs, abs_pow, sq_abs]
  simp only [id]
  have h4 : (1 / (n.factorial : ℝ)) * ((n : ℝ) + -1) ^ 2 ≤ 4 ^ n / (n.factorial : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right h2 h3.le
  calc _ = Real.exp (-1) * ((1 / (n.factorial : ℝ)) * ((n : ℝ) + -1) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le

lemma cpois_mean : ∫ x, x ∂cpois = 0 := by
  unfold cpois
  rw [integral_map (by fun_prop) (by fun_prop), integral_poissonMeasure]
  have hw : HasSum (fun n : ℕ => Real.exp (-1) / (n.factorial : ℝ)) 1 := by
    simpa using hasSum_one_poissonMeasure 1
  have hm : HasSum (fun n : ℕ => Real.exp (-1) / (n.factorial : ℝ) * n) 1 := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
    apply HasSum.congr_fun hw
    intro n
    rw [Nat.factorial_succ]
    push_cast
    have : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    field_simp
  have := hm.sub hw
  rw [sub_self] at this
  convert this.tsum_eq using 2 with n
  simp only [NNReal.coe_one, one_pow, mul_one, smul_eq_mul]
  ring

lemma iter_prob (ν : Measure ℝ) [IsProbabilityMeasure ν] (k : ℕ) :
    IsProbabilityMeasure ((fun m : Measure ℝ => ν.conv m)^[k] (Measure.dirac 0)) := by
  induction k with
  | zero => simp only [Function.iterate_zero, id]; infer_instance
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    infer_instance

lemma iter_cf (ν : Measure ℝ) [IsProbabilityMeasure ν] (k : ℕ) (t : ℝ) :
    charFun ((fun m : Measure ℝ => ν.conv m)^[k] (Measure.dirac 0)) t = (charFun ν t) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    haveI := iter_prob ν k
    rw [Function.iterate_succ_apply', charFun_conv, ih, pow_succ']

lemma cpois_infDiv : IsInfDivisible cpois := by
  intro n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let ν : Measure ℝ := (((poissonMeasure (n : ℝ≥0)⁻¹).map (Nat.cast : ℕ → ℝ))).conv
    (Measure.dirac (-(1 / (n : ℝ))))
  have hν : IsProbabilityMeasure ν := inferInstance
  refine ⟨ν, hν, ?_⟩
  have := iter_prob ν n
  rw [cpois_eq]
  apply Measure.ext_of_charFun
  ext t
  rw [iter_cf ν]
  simp only [ν, charFun_conv, charFun_map_cast_poissonMeasure, charFun_dirac]
  rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn'
  rw [← Complex.exp_add]
  congr 1
  field_simp

/-- **The statement at l.754 is false**: `Poisson(1) - 1` is infinitely divisible, has mean zero
and finite variance (indeed it is in `L²`; its variance is `1`), but it has an atom, hence is not
a Gaussian (centred, with any variance, degenerate or not). -/
theorem not_GaussianClaim : ¬ GaussianClaim := fun h =>
  cpois_not_gaussian (h cpois inferInstance cpois_infDiv cpois_memLp cpois_mean)

end Sheffield.PaperErrors
