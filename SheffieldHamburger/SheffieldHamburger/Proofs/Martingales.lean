/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Defs

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield.Proved

/-! ## Azuma-type bound (L10) -/

section azuma

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ m₀} {β : ℕ → Ω → ℝ}

lemma mart_incr_zero (hβ : Martingale β ℱ P)
    (hinc : ∀ j, ∀ᵐ ω ∂P, |β (j + 1) ω - β j ω| ≤ 1) (j : ℕ) {g : Ω → ℝ}
    (hg : StronglyMeasurable[ℱ j] g) (hgi : Integrable g P) :
    ∫ ω, g ω * (β (j + 1) ω - β j ω) ∂P = 0 := by
  have hd : Integrable (fun ω => β (j + 1) ω - β j ω) P :=
    (hβ.integrable _).sub (hβ.integrable _)
  have hdb : ∀ᵐ ω ∂P, ‖β (j + 1) ω - β j ω‖ ≤ 1 := by
    filter_upwards [hinc j] with ω h
    simpa using h
  have hgd : Integrable (g * fun ω => β (j + 1) ω - β j ω) P :=
    hgi.mul_bdd hd.aestronglyMeasurable hdb
  have h1 : P[fun ω => β (j + 1) ω - β j ω | ℱ j] =ᵐ[P] 0 := by
    have e1 := hβ.2 j (j + 1) (Nat.le_succ j)
    have e2 : P[β j | ℱ j] = β j :=
      condExp_of_stronglyMeasurable (ℱ.le j) (hβ.1 j) (hβ.integrable j)
    have e3 := condExp_sub (hβ.integrable (j + 1)) (hβ.integrable j) (ℱ j)
    filter_upwards [e3, e1] with ω h3 h1
    show P[β (j + 1) - β j | ℱ j] ω = 0
    rw [h3]
    simp [Pi.sub_apply, h1, e2]
  have h2 := condExp_mul_of_stronglyMeasurable_left hg hgd hd
  have h3 : P[g * fun ω => β (j + 1) ω - β j ω | ℱ j] =ᵐ[P] 0 := by
    filter_upwards [h2, h1] with ω a b
    rw [a]
    simp [b]
  calc ∫ ω, g ω * (β (j + 1) ω - β j ω) ∂P
      = ∫ ω, P[g * fun ω => β (j + 1) ω - β j ω | ℱ j] ω ∂P :=
        (integral_condExp (ℱ.le j)).symm
    _ = 0 := by rw [integral_congr_ae h3]; simp

lemma mart_bound (hβ : Martingale β ℱ P) (h0 : ∀ᵐ ω ∂P, β 0 ω = 0)
    (hinc : ∀ j, ∀ᵐ ω ∂P, |β (j + 1) ω - β j ω| ≤ 1) :
    ∀ j : ℕ, ∀ᵐ ω ∂P, |β j ω| ≤ j := by
  intro j
  induction j with
  | zero => filter_upwards [h0] with ω h; simp [h]
  | succ j ih =>
    filter_upwards [ih, hinc j] with ω h1 h2
    push_cast
    have := abs_sub_abs_le_abs_sub (β (j + 1) ω) (β j ω)
    linarith

lemma exp_le_cosh_add (t d : ℝ) (hd : |d| ≤ 1) :
    Real.exp (t * d) ≤ Real.cosh t + d * Real.sinh t := by
  have h1 : -1 ≤ d := (abs_le.1 hd).1
  have h2 : d ≤ 1 := (abs_le.1 hd).2
  have := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t))
    (show (0:ℝ) ≤ (1 + d) / 2 by linarith) (show (0:ℝ) ≤ (1 - d) / 2 by linarith) (by ring)
  simp only [smul_eq_mul] at this
  have e : (1 + d) / 2 * t + (1 - d) / 2 * (-t) = t * d := by ring
  rw [e] at this
  refine this.trans (le_of_eq ?_)
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

lemma exp_integrable (hβ : Martingale β ℱ P) (h0 : ∀ᵐ ω ∂P, β 0 ω = 0)
    (hinc : ∀ j, ∀ᵐ ω ∂P, |β (j + 1) ω - β j ω| ≤ 1) (t : ℝ) (j : ℕ) :
    Integrable (fun ω => Real.exp (t * β j ω)) P := by
  refine Integrable.of_bound ?_ (Real.exp (|t| * j)) ?_
  · exact (Real.measurable_exp.comp (measurable_const.mul
      (((hβ.1 j).mono (ℱ.le j)).measurable))).aestronglyMeasurable
  · filter_upwards [mart_bound hβ h0 hinc j] with ω h
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    calc t * β j ω ≤ |t * β j ω| := le_abs_self _
      _ = |t| * |β j ω| := abs_mul _ _
      _ ≤ |t| * j := mul_le_mul_of_nonneg_left h (abs_nonneg _)

lemma exp_adapted (hβ : Martingale β ℱ P) (t : ℝ) (j : ℕ) :
    StronglyMeasurable[ℱ j] (fun ω => Real.exp (t * β j ω)) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_stronglyMeasurable (hβ.1 j)

lemma exp_succ (t : ℝ) (j : ℕ) (ω : Ω) :
    Real.exp (t * β (j + 1) ω) =
      Real.exp (t * β j ω) * Real.exp (t * (β (j + 1) ω - β j ω)) := by
  rw [← Real.exp_add]; congr 1; ring

lemma exp_submart (hβ : Martingale β ℱ P) (h0 : ∀ᵐ ω ∂P, β 0 ω = 0)
    (hinc : ∀ j, ∀ᵐ ω ∂P, |β (j + 1) ω - β j ω| ≤ 1) (t : ℝ) :
    Submartingale (fun j ω => Real.exp (t * β j ω)) ℱ P := by
  refine submartingale_of_setIntegral_le_succ (fun j => exp_adapted hβ t j)
    (fun j => exp_integrable hβ h0 hinc t j) ?_
  intro j s hs
  have hs' : MeasurableSet s := ℱ.le j s hs
  set g : Ω → ℝ := s.indicator (fun ω => Real.exp (t * β j ω)) with hg
  have hgm : StronglyMeasurable[ℱ j] g := (exp_adapted hβ t j).indicator hs
  have hgi : Integrable g P := (exp_integrable hβ h0 hinc t j).indicator hs'
  have hK := mart_incr_zero hβ hinc j hgm hgi
  have hd : Integrable (fun ω => β (j + 1) ω - β j ω) P :=
    (hβ.integrable _).sub (hβ.integrable _)
  have hdb : ∀ᵐ ω ∂P, ‖β (j + 1) ω - β j ω‖ ≤ 1 := by
    filter_upwards [hinc j] with ω h
    simpa using h
  have hgd : Integrable (fun ω => g ω * (β (j + 1) ω - β j ω)) P :=
    hgi.mul_bdd hd.aestronglyMeasurable hdb
  have hnext : Integrable (s.indicator fun ω => Real.exp (t * β (j + 1) ω)) P :=
    (exp_integrable hβ h0 hinc t (j + 1)).indicator hs'
  rw [← integral_indicator hs', ← integral_indicator hs']
  have hle : ∫ ω, (g ω + t * (g ω * (β (j + 1) ω - β j ω))) ∂P ≤
      ∫ ω, s.indicator (fun ω => Real.exp (t * β (j + 1) ω)) ω ∂P := by
    refine integral_mono_ae (hgi.add (hgd.const_mul t)) hnext (Filter.Eventually.of_forall ?_)
    intro ω
    by_cases hω : ω ∈ s
    · simp only [hg, Set.indicator_of_mem hω]
      rw [exp_succ t j ω]
      have h1 := Real.add_one_le_exp (t * (β (j + 1) ω - β j ω))
      have h2 := (Real.exp_pos (t * β j ω)).le
      nlinarith
    · simp [hg, Set.indicator_of_notMem hω]
  have heq : ∫ ω, (g ω + t * (g ω * (β (j + 1) ω - β j ω))) ∂P = ∫ ω, g ω ∂P := by
    rw [integral_add hgi (hgd.const_mul t), integral_const_mul, hK]; simp
  rw [heq] at hle
  exact hle

lemma exp_integral_le (hβ : Martingale β ℱ P) (h0 : ∀ᵐ ω ∂P, β 0 ω = 0)
    (hinc : ∀ j, ∀ᵐ ω ∂P, |β (j + 1) ω - β j ω| ≤ 1) (t : ℝ) (n : ℕ) :
    ∫ ω, Real.exp (t * β n ω) ∂P ≤ Real.exp (n * t ^ 2 / 2) := by
  induction n with
  | zero =>
    have : ∫ ω, Real.exp (t * β 0 ω) ∂P = 1 := by
      rw [integral_congr_ae (g := fun _ => (1:ℝ))]
      · simp
      · filter_upwards [h0] with ω h; simp [h]
    simp [this]
  | succ n ih =>
    have hXi := exp_integrable hβ h0 hinc t n
    have hd : Integrable (fun ω => β (n + 1) ω - β n ω) P :=
      (hβ.integrable _).sub (hβ.integrable _)
    have hdb : ∀ᵐ ω ∂P, ‖β (n + 1) ω - β n ω‖ ≤ 1 := by
      filter_upwards [hinc n] with ω h
      simpa using h
    have hgd : Integrable (fun ω => Real.exp (t * β n ω) * (β (n + 1) ω - β n ω)) P :=
      hXi.mul_bdd hd.aestronglyMeasurable hdb
    have hK := mart_incr_zero hβ hinc n (exp_adapted hβ t n) hXi
    have hle : ∫ ω, Real.exp (t * β (n + 1) ω) ∂P ≤
        ∫ ω, (Real.cosh t * Real.exp (t * β n ω) +
          Real.sinh t * (Real.exp (t * β n ω) * (β (n + 1) ω - β n ω))) ∂P := by
      refine integral_mono_ae (exp_integrable hβ h0 hinc t (n + 1))
        ((hXi.const_mul _).add (hgd.const_mul _)) ?_
      filter_upwards [hinc n] with ω h
      rw [exp_succ t n ω]
      have h1 := exp_le_cosh_add t _ h
      have h2 := (Real.exp_pos (t * β n ω)).le
      nlinarith
    rw [integral_add (hXi.const_mul _) (hgd.const_mul _), integral_const_mul, integral_const_mul,
      hK, mul_zero, add_zero] at hle
    have hc := Real.cosh_le_exp_half_sq t
    have hnn : 0 ≤ ∫ ω, Real.exp (t * β n ω) ∂P :=
      integral_nonneg fun ω => (Real.exp_pos _).le
    calc ∫ ω, Real.exp (t * β (n + 1) ω) ∂P
        ≤ Real.cosh t * ∫ ω, Real.exp (t * β n ω) ∂P := hle
      _ ≤ Real.exp (t ^ 2 / 2) * Real.exp (n * t ^ 2 / 2) :=
        mul_le_mul hc ih hnn (Real.exp_pos _).le
      _ = Real.exp ((↑(n + 1) : ℝ) * t ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring

end azuma

/-- **L10** (`l.martingalebound`, l.653, Azuma type). If `β_j` is a martingale with `β_0 = 0` and
increments of magnitude at most `1`, then for real `a > 0` and integer `n > 0`,
`P(max_{1 ≤ j ≤ n} n^{-1/2} β_j ≥ a) ≤ e^{-a + 1/2}`. -/
theorem _root_.Sheffield.martingalebound {Ω : Type*} [m₀ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀} {β : ℕ → Ω → ℝ} (hβ : Martingale β ℱ P)
    (h0 : ∀ᵐ ω ∂P, β 0 ω = 0) (hinc : ∀ j, ∀ᵐ ω ∂P, |β (j + 1) ω - β j ω| ≤ 1)
    (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    P {ω | ∃ j ∈ Finset.Icc 1 n, a ≤ β j ω / Real.sqrt n} ≤
      ENNReal.ofReal (Real.exp (-a + 1 / 2)) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hnR
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hnR.le
  set t : ℝ := a / Real.sqrt n with ht
  have ht0 : 0 ≤ t := (div_pos ha hs).le
  have hsub := exp_submart hβ h0 hinc t
  have hnn : 0 ≤ fun j ω => Real.exp (t * β j ω) := fun j ω => (Real.exp_pos _).le
  set ε : ℝ≥0 := (Real.exp (a ^ 2)).toNNReal with hε
  have hε' : (ε : ℝ) = Real.exp (a ^ 2) := Real.coe_toNNReal _ (Real.exp_pos _).le
  have hmax := maximal_ineq hsub hnn (ε := ε) n
  have hI : ∫ ω in {ω | (ε : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun k => Real.exp (t * β k ω)}, Real.exp (t * β n ω) ∂P ≤ Real.exp (a ^ 2 / 2) := by
    refine (setIntegral_le_integral (exp_integrable hβ h0 hinc t n)
      (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)).trans ?_
    refine (exp_integral_le hβ h0 hinc t n).trans (le_of_eq ?_)
    congr 1
    rw [ht, div_pow, hs2]; field_simp
  have hA : ENNReal.ofReal (Real.exp (a ^ 2)) *
      P {ω | ∃ j ∈ Finset.Icc 1 n, a ≤ β j ω / Real.sqrt n} ≤
      ENNReal.ofReal (Real.exp (a ^ 2 / 2)) := by
    refine le_trans ?_ (hmax.trans (ENNReal.ofReal_le_ofReal hI))
    have hsubset : {ω | ∃ j ∈ Finset.Icc 1 n, a ≤ β j ω / Real.sqrt n} ⊆
        {ω | (ε : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          fun k => Real.exp (t * β k ω)} := by
      rintro ω ⟨j, hj, hjω⟩
      rw [Finset.mem_Icc] at hj
      have h1 : a * Real.sqrt n ≤ β j ω := (le_div_iff₀ hs).1 hjω
      have h2 : a ^ 2 = t * (a * Real.sqrt n) := by
        rw [ht]; field_simp
      have h3 : Real.exp (a ^ 2) ≤ Real.exp (t * β j ω) := by
        rw [Real.exp_le_exp, h2]
        exact mul_le_mul_of_nonneg_left h1 ht0
      show (ε : ℝ) ≤ _
      rw [hε']
      exact h3.trans (Finset.le_sup' (fun k => Real.exp (t * β k ω))
        (Finset.mem_range.2 (by omega)))
    have : ENNReal.ofReal (Real.exp (a ^ 2)) = (ε : ℝ≥0∞) := rfl
    rw [this]
    exact mul_le_mul_right (measure_mono hsubset) _
  have hone : ENNReal.ofReal (Real.exp (-(a ^ 2))) * ENNReal.ofReal (Real.exp (a ^ 2)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  calc P {ω | ∃ j ∈ Finset.Icc 1 n, a ≤ β j ω / Real.sqrt n}
      = (ENNReal.ofReal (Real.exp (-(a ^ 2))) * ENNReal.ofReal (Real.exp (a ^ 2))) *
          P {ω | ∃ j ∈ Finset.Icc 1 n, a ≤ β j ω / Real.sqrt n} := by rw [hone, one_mul]
    _ = ENNReal.ofReal (Real.exp (-(a ^ 2))) * (ENNReal.ofReal (Real.exp (a ^ 2)) *
          P {ω | ∃ j ∈ Finset.Icc 1 n, a ≤ β j ω / Real.sqrt n}) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(a ^ 2))) * ENNReal.ofReal (Real.exp (a ^ 2 / 2)) := by
        gcongr
    _ = ENNReal.ofReal (Real.exp (-(a ^ 2) + a ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    _ ≤ ENNReal.ofReal (Real.exp (-a + 1 / 2)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [sq_nonneg (a - 1)]))

/-! ## Wald's identity (L3) -/

section wald

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P]

lemma wald_core (Z : ℕ → Ω → E) (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z P) (hid : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (T : Ω → ℕ) (hT : ∀ n, MeasurableSet[ltFiltration Z hZ n] {ω | T ω ≤ n})
    (ind : ℕ → Ω → ℝ) (hi : ∀ j ω, ind j ω = if j < T ω then 1 else 0)
    (h : E → ℝ) (hh : Measurable h) (hhi : Integrable (fun ω => h (Z 0 ω)) P) (j : ℕ) :
    Integrable (fun ω => ind j ω * h (Z j ω)) P ∧
    ∫ ω, ind j ω * h (Z j ω) ∂P = (∫ ω, ind j ω ∂P) * ∫ ω, h (Z 0 ω) ∂P := by
  set A : Set Ω := {ω | T ω ≤ j}ᶜ with hA
  have hAm : MeasurableSet[ltFiltration Z hZ j] A := (hT j).compl
  have e : ind j = A.indicator (fun _ => (1:ℝ)) := by
    ext ω; simp [hi, hA, Set.indicator_apply]
  have hindm : Measurable[ltFiltration Z hZ j] (ind j) := by
    rw [e]; exact measurable_const.indicator hAm
  have hindm' : Measurable (ind j) := hindm.mono ((ltFiltration Z hZ).le j) le_rfl
  have hb : ∀ ω, ‖ind j ω‖ ≤ 1 := by
    intro ω; rw [hi]; split_ifs <;> simp
  have hhj : Integrable (fun ω => h (Z j ω)) P := by
    have := (hid j).comp hh
    exact (this.integrable_iff).2 hhi
  have h1 : Indep (ltFiltration Z hZ j) (MeasurableSpace.comap (Z j) inferInstance) P := by
    have := indep_iSup_of_disjoint (fun i => (hZ i).comap_le) hind.iIndep
      (S := ((Finset.range j : Finset ℕ) : Set ℕ)) (T := {j}) (by simp)
    simpa [ltFiltration] using this
  have hI : IndepFun (ind j) (Z j) P :=
    indep_of_indep_of_le_left h1 hindm.comap_le
  have hI2 : IndepFun (ind j) (fun ω => h (Z j ω)) P := hI.comp measurable_id hh
  refine ⟨hhj.bdd_mul hindm'.aestronglyMeasurable (Filter.Eventually.of_forall hb), ?_⟩
  have := hI2.integral_mul_eq_mul_integral hindm'.aestronglyMeasurable
    (hh.comp (hZ j)).aestronglyMeasurable
  have h3 : ∫ ω, h (Z j ω) ∂P = ∫ ω, h (Z 0 ω) ∂P := ((hid j).comp hh).integral_eq
  rw [← h3]
  exact this

end wald

/-- **L3** (`l.finitelystoppedexpectedsum`, l.428, Wald's identity). Let `Z_1, Z_2, …` be i.i.d.
(here `Z i` is `Z_{i+1}`). Let `E[ψ(Z_1)]` be finite. Let `T` be a stopping time of the process
with `E[T] < ∞`, i.e. `{T ≤ n} ∈ σ(Z_1, …, Z_n)`. Then `E[Σ_{j=1}^T ψ(Z_j)]` is well defined and
finite. It equals `E[ψ(Z_1)] E[T]` (eqn::stoppingtotal, l.434).

FAITHFULNESS NOTE: `T` is `ℕ`-valued. Since `E[T] < ∞` forces `T < ∞` a.s., this loses nothing.
We also state the identity from the proof, which is stronger than the lemma's "finite". -/
theorem _root_.Sheffield.wald {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] (Z : ℕ → Ω → E) (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z P) (hid : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (ψ : E → ℝ) (hψ : Measurable ψ) (hψi : Integrable (fun ω => ψ (Z 0 ω)) P)
    (T : Ω → ℕ) (hT : ∀ n, MeasurableSet[ltFiltration Z hZ n] {ω | T ω ≤ n})
    (hET : Integrable (fun ω => (T ω : ℝ)) P) :
    Integrable (fun ω => ∑ j ∈ Finset.range (T ω), ψ (Z j ω)) P ∧
      ∫ ω, ∑ j ∈ Finset.range (T ω), ψ (Z j ω) ∂P =
        (∫ ω, ψ (Z 0 ω) ∂P) * ∫ ω, (T ω : ℝ) ∂P := by
  classical
  have hTm : Measurable T := measurable_of_Iic fun n => (ltFiltration Z hZ).le n _ (hT n)
  obtain ⟨ind, hi⟩ : ∃ ind : ℕ → Ω → ℝ, ∀ j ω, ind j ω = if j < T ω then 1 else 0 :=
    ⟨fun j ω => if j < T ω then 1 else 0, fun _ _ => rfl⟩
  have indm : ∀ j, Measurable (ind j) := by
    intro j
    have : ind j = fun ω => if j < T ω then (1:ℝ) else 0 := funext (hi j)
    rw [this]
    exact Measurable.ite (measurableSet_lt measurable_const hTm) measurable_const measurable_const
  have indb : ∀ j ω, ‖ind j ω‖ ≤ 1 := by
    intro j ω; rw [hi]; split_ifs <;> simp
  have indnn : ∀ j ω, 0 ≤ ind j ω := by
    intro j ω; rw [hi]; split_ifs <;> simp
  have indi : ∀ j, Integrable (ind j) P := fun j =>
    Integrable.of_bound (indm j).aestronglyMeasurable 1 (Filter.Eventually.of_forall (indb j))
  have hsum : ∀ (g : ℕ → ℝ) ω N,
      ∑ j ∈ Finset.range N, ind j ω * g j = ∑ j ∈ Finset.range (min N (T ω)), g j := by
    intro g ω N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hN : N < T ω
      · have : ind N ω = 1 := by rw [hi]; simp [hN]
        rw [this, one_mul, show min (N + 1) (T ω) = N + 1 by omega,
          show min N (T ω) = N by omega, Finset.sum_range_succ]
      · have : ind N ω = 0 := by rw [hi]; simp [hN]
        rw [this, zero_mul, add_zero, show min (N + 1) (T ω) = min N (T ω) by omega]
  have hcψ := fun j => wald_core Z hZ hind hid T hT ind hi ψ hψ hψi j
  have hcN := fun j => wald_core Z hZ hind hid T hT ind hi (fun e => ‖ψ e‖) hψ.norm hψi.norm j
  -- the integral of the truncated stopping time
  have hminm : ∀ N, Measurable fun ω => ((min N (T ω) : ℕ) : ℝ) := fun N =>
    measurable_from_top.comp (measurable_const.min hTm)
  have hmini : ∀ N, Integrable (fun ω => ((min N (T ω) : ℕ) : ℝ)) P := fun N =>
    hET.mono' (hminm N).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast min_le_right _ _)
  have hmin : ∀ N, ∑ j ∈ Finset.range N, ∫ ω, ind j ω ∂P = ∫ ω, ((min N (T ω) : ℕ) : ℝ) ∂P := by
    intro N
    rw [← integral_finsetSum _ (fun j _ => indi j)]
    congr 1; ext ω
    have := hsum (fun _ => 1) ω N
    simpa using this
  have hmin_le : ∀ N, ∫ ω, ((min N (T ω) : ℕ) : ℝ) ∂P ≤ ∫ ω, (T ω : ℝ) ∂P := fun N =>
    integral_mono (hmini N) hET fun ω => Nat.cast_le.mpr (min_le_right N (T ω))
  have hmin_lim : Tendsto (fun N => ∫ ω, ((min N (T ω) : ℕ) : ℝ) ∂P) atTop
      (𝓝 (∫ ω, (T ω : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => (T ω : ℝ))
      (fun N => (hminm N).aestronglyMeasurable) hET ?_ ?_
    · intro N
      exact Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast min_le_right _ _
    · exact Filter.Eventually.of_forall fun ω =>
        tendsto_atTop_of_eventually_const (i₀ := T ω) fun i hi' => by
          rw [min_eq_right hi']
  -- dominating function
  set Cn : ℝ := ∫ ω, ‖ψ (Z 0 ω)‖ ∂P with hCn
  have hCn0 : 0 ≤ Cn := integral_nonneg fun ω => norm_nonneg _
  set GN : ℕ → Ω → ℝ := fun N ω => ∑ j ∈ Finset.range N, ind j ω * ‖ψ (Z j ω)‖ with hGN
  have hGNi : ∀ N, Integrable (GN N) P := fun N =>
    integrable_finsetSum _ fun j _ => (hcN j).1
  have hGNm : ∀ N, Measurable (GN N) := fun N =>
    Finset.measurable_sum _ fun j _ => (indm j).mul (hψ.norm.comp (hZ j))
  have hGNint : ∀ N, ∫ ω, GN N ω ∂P = (∫ ω, ((min N (T ω) : ℕ) : ℝ) ∂P) * Cn := by
    intro N
    rw [hGN]; simp only
    rw [integral_finsetSum _ (fun j _ => (hcN j).1)]
    simp_rw [(hcN _).2]
    rw [← Finset.sum_mul, hmin]
  set G : Ω → ℝ := fun ω => ∑ j ∈ Finset.range (T ω), ‖ψ (Z j ω)‖ with hG
  have hGNeq : ∀ N ω, GN N ω = ∑ j ∈ Finset.range (min N (T ω)), ‖ψ (Z j ω)‖ :=
    fun N ω => hsum (fun j => ‖ψ (Z j ω)‖) ω N
  have hGNle : ∀ N ω, GN N ω ≤ G ω := by
    intro N ω
    rw [hGNeq]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (min_le_right _ _)) fun _ _ _ => norm_nonneg _
  have hGNlim : ∀ ω, Tendsto (fun N => GN N ω) atTop (𝓝 (G ω)) := fun ω =>
    tendsto_atTop_of_eventually_const (i₀ := T ω) fun i hi' => by
      rw [hGNeq, min_eq_right hi']
  have hGNmono : ∀ ω, Monotone fun N => GN N ω := by
    intro ω N M hNM
    simp only [hGN]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) fun j _ _ => ?_
    exact mul_nonneg (indnn j ω) (norm_nonneg _)
  have hGnn : ∀ ω, 0 ≤ G ω := fun ω => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hGm : AEStronglyMeasurable G P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N => (hGNm N).aestronglyMeasurable)
      (Filter.Eventually.of_forall hGNlim)
  have hGint : Integrable G P := by
    refine ⟨hGm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hGnn)]
    have hsup : ∀ ω, ENNReal.ofReal (G ω) = ⨆ N, ENNReal.ofReal (GN N ω) := by
      intro ω
      apply le_antisymm
      · refine le_iSup_of_le (T ω) ?_
        rw [hGNeq, min_self]
      · exact iSup_le fun N => ENNReal.ofReal_le_ofReal (hGNle N ω)
    calc ∫⁻ ω, ENNReal.ofReal (G ω) ∂P
        = ∫⁻ ω, ⨆ N, ENNReal.ofReal (GN N ω) ∂P := by simp_rw [hsup]
      _ = ⨆ N, ∫⁻ ω, ENNReal.ofReal (GN N ω) ∂P :=
          lintegral_iSup (fun N => (hGNm N).ennreal_ofReal)
            (fun N M hNM ω => ENNReal.ofReal_le_ofReal (hGNmono ω hNM))
      _ ≤ ENNReal.ofReal ((∫ ω, (T ω : ℝ) ∂P) * Cn) := by
          refine iSup_le fun N => ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (hGNi N)
            (Filter.Eventually.of_forall fun ω =>
              Finset.sum_nonneg fun j _ => mul_nonneg (indnn j ω) (norm_nonneg _))]
          apply ENNReal.ofReal_le_ofReal
          rw [hGNint]
          exact mul_le_mul_of_nonneg_right (hmin_le N) hCn0
      _ < ∞ := ENNReal.ofReal_lt_top
  set S : Ω → ℝ := fun ω => ∑ j ∈ Finset.range (T ω), ψ (Z j ω) with hS
  set SN : ℕ → Ω → ℝ := fun N ω => ∑ j ∈ Finset.range N, ind j ω * ψ (Z j ω) with hSN
  have hSNeq : ∀ N ω, SN N ω = ∑ j ∈ Finset.range (min N (T ω)), ψ (Z j ω) :=
    fun N ω => hsum (fun j => ψ (Z j ω)) ω N
  have hSNi : ∀ N, Integrable (SN N) P := fun N =>
    integrable_finsetSum _ fun j _ => (hcψ j).1
  have hSNlim : ∀ ω, Tendsto (fun N => SN N ω) atTop (𝓝 (S ω)) := fun ω =>
    tendsto_atTop_of_eventually_const (i₀ := T ω) fun i hi' => by
      rw [hSNeq, min_eq_right hi']
  have hSNle : ∀ N ω, ‖SN N ω‖ ≤ G ω := by
    intro N ω
    rw [hSNeq]
    calc _ ≤ ∑ j ∈ Finset.range (min N (T ω)), ‖ψ (Z j ω)‖ := norm_sum_le _ _
      _ ≤ G ω := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (min_le_right _ _)) fun _ _ _ => norm_nonneg _
  have hSm : AEStronglyMeasurable S P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N => (hSNi N).aestronglyMeasurable)
      (Filter.Eventually.of_forall hSNlim)
  have hSint : Integrable S P :=
    Integrable.mono' hGint hSm (Filter.Eventually.of_forall fun ω => by
      have h := hSNle (T ω) ω
      rw [hSNeq, min_self] at h
      exact h)
  refine ⟨hSint, ?_⟩
  have hSNint : ∀ N, ∫ ω, SN N ω ∂P =
      (∫ ω, ((min N (T ω) : ℕ) : ℝ) ∂P) * ∫ ω, ψ (Z 0 ω) ∂P := by
    intro N
    rw [hSN]; simp only
    rw [integral_finsetSum _ (fun j _ => (hcψ j).1)]
    simp_rw [(hcψ _).2]
    rw [← Finset.sum_mul, hmin]
  have t1 : Tendsto (fun N => ∫ ω, SN N ω ∂P) atTop (𝓝 (∫ ω, S ω ∂P)) :=
    tendsto_integral_of_dominated_convergence G (fun N => (hSNi N).aestronglyMeasurable) hGint
      (fun N => Filter.Eventually.of_forall (hSNle N)) (Filter.Eventually.of_forall hSNlim)
  have t2 : Tendsto (fun N => ∫ ω, SN N ω ∂P) atTop
      (𝓝 ((∫ ω, (T ω : ℝ) ∂P) * ∫ ω, ψ (Z 0 ω) ∂P)) := by
    simp_rw [hSNint]
    exact hmin_lim.mul_const _
  rw [tendsto_nhds_unique t1 t2, mul_comm]

end Sheffield.Proved
