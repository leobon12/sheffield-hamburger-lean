/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Proofs.Generalization

/-!
# R1 on `[0, ∞)`: convergence in law in `C([0,∞), ℝ²)`, uniformly on compact sets

Remark `r.generalization` (l.757) says that the conclusion of T1 holds on `[0, ∞)` for the
dynamics started from an arbitrary stack `S₀` (`p ≤ 1/2`), resp. a well-balanced one
(`p > 1/2`). T1's conclusion is convergence in law "with respect to the `L^∞` metric on any
compact interval". Here this is stated as convergence in law of random elements of
`C(ℝ≥0, ℝ²)` (`ℝ≥0 = [0, ∞)`) with the compact-open topology (uniform convergence on compact
sets): `generalizationGlobal`.

* `rescaledPathFromGlobal S₀ X ε : C(ℝ≥0, ℝ²)` is `t ↦ ε • linInterp (AfromInt S₀ X) (t / ε²)`;
  it restricts to `rescaledPathFrom S₀ X ε T` on `[0, T]` (`resP_rescaledPathFromGlobal`).
* `bmLimitPathPosGlobal B α ω : C(ℝ≥0, ℝ²)` is `t ↦ (B¹_{αt}, B²_t)`; a.s. it restricts to
  `bmLimitPathPos B α T ω` (`ae_resP_bmLimitPathPosGlobal`).

## Route

Same as `GlobalT1.lean` (this file is self-contained and does not import it):
`tendsto_iff_tendsto_resP` says that convergence of probability measures on `C(ℝ≥0, E)` is
equivalent to convergence of the restrictions to every `[0, T]`. The nontrivial direction uses
a pseudometric inducing the (countably generated) compact-convergence uniformity, the Lipschitz
Portmanteau criterion, and `Φ_T f = f ∘ clamp_T → f` uniformly in `f` (`exists_resP_approx`).
The fixed-`T` input is the proved `Sheffield.generalization`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Uniformity
open scoped ENNReal NNReal BoundedContinuousFunction
set_option linter.style.haveILetI false

noncomputable section

namespace Sheffield.Proved

/-! ## Definitions -/

/-- The path space `C([0, ∞), ℝ²)`, with the compact-open topology and its Borel σ-algebra. -/
abbrev PPath := C(ℝ≥0, ℝ × ℝ)

/-- Piecewise linear interpolation is continuous. -/
lemma GR1.continuous_linInterp (a : ℤ → ℝ × ℝ) : Continuous (linInterp a) := by
  rw [continuous_iff_continuousAt]
  intro t0
  obtain ⟨N, hN⟩ := exists_nat_gt |t0|
  have hev : interpSum a N =ᶠ[𝓝 t0] linInterp a := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hN] with t ht
    exact Sheffield.interpSum_eq_linInterp _ _ _ (le_of_lt ht)
  exact (continuous_interpSum _ _).continuousAt.congr hev

/-- The rescaled path `t ↦ ε A_{t/ε²}` on `[0, ∞)` for the dynamics started from `S₀`. -/
def rescaledPathFromGlobal (S₀ : EStack) (X : Seq) (ε : ℝ) : PPath where
  toFun t := ε • linInterp (AfromInt S₀ X) ((t : ℝ) / ε ^ 2)
  continuous_toFun :=
    ((GR1.continuous_linInterp _).comp (NNReal.continuous_coe.div_const _)).const_smul ε

/-- The raw one-sided limit path `t ↦ (B¹_{αt}, B²_t)` on `[0, ∞)`. -/
def bmRawP {Ω' : Type*} (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (α : ℝ) (ω : Ω') (t : ℝ≥0) : ℝ × ℝ :=
  (B 0 (Real.toNNReal (α * t)) ω, B 1 (Real.toNNReal t) ω)

open scoped Classical in
/-- The one-sided limit path `t ↦ (B¹_{αt}, B²_t)` on `[0, ∞)` (as `bmLimitPathPos`, on all of
`[0, ∞)`). Junk value `0` when the path is not continuous (a null event). -/
def bmLimitPathPosGlobal {Ω' : Type*} (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (α : ℝ) (ω : Ω') : PPath :=
  if h : Continuous (bmRawP B α ω) then ⟨bmRawP B α ω, h⟩ else 0

namespace GR1

/-! ## Restriction, clamping, extension -/

/-- The inclusion `[0, T] → [0, ∞)`. -/
def inclT (T : ℝ) : C(Set.Icc (0 : ℝ) T, ℝ≥0) :=
  ⟨fun t => ⟨t.1, t.2.1⟩, continuous_subtype_val.subtype_mk _⟩

/-- Restriction to `[0, T]`. -/
def resP (T : ℝ) (f : PPath) : C(Set.Icc (0 : ℝ) T, ℝ × ℝ) := f.comp (inclT T)

lemma continuous_resP (T : ℝ) : Continuous (resP T) :=
  ContinuousMap.continuous_precomp _

/-- `projIcc 0 T` on `[0, ∞)`. -/
def clampP (T : ℝ) (hT : 0 < T) : C(ℝ≥0, Set.Icc (0 : ℝ) T) :=
  ⟨fun t => Set.projIcc 0 T hT.le t, continuous_projIcc.comp NNReal.continuous_coe⟩

/-- Extension of a path on `[0, T]` to `[0, ∞)` by a constant. -/
def extP (T : ℝ) (hT : 0 < T) : C(C(Set.Icc (0 : ℝ) T, ℝ × ℝ), PPath) :=
  ⟨fun g => g.comp (clampP T hT), ContinuousMap.continuous_precomp _⟩

/-- `Φ_T f = f ∘ clamp_T`. -/
def PhiP (T : ℝ) (hT : 0 < T) (f : PPath) : PPath := extP T hT (resP T f)

lemma PhiP_apply_of_le (T : ℝ) (hT : 0 < T) (f : PPath) {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    PhiP T hT f t = f t := by
  have h : ((Set.projIcc (0 : ℝ) T hT.le t : Set.Icc (0 : ℝ) T) : ℝ) = t := by
    have h0 : (0 : ℝ) ≤ t := t.coe_nonneg
    rw [Set.projIcc_of_mem _ ⟨h0, ht⟩]
  show f (inclT T (Set.projIcc (0 : ℝ) T hT.le t)) = f t
  congr 1
  exact NNReal.eq h

/-- `Φ_T → id` uniformly on `C([0,∞), E)`, for the uniformity of compact convergence. -/
theorem exists_resP_approx {U : Set (PPath × PPath)} (hU : U ∈ 𝓤 PPath) :
    ∃ N : ℝ, ∀ T (hT : 0 < T), N ≤ T → ∀ f : PPath, (f, PhiP T hT f) ∈ U := by
  obtain ⟨K, V, hK, hV, hsub⟩ := (ContinuousMap.mem_compactConvergence_entourage_iff U).1 hU
  obtain ⟨N, hN⟩ := hK.isBounded.subset_closedBall (0 : ℝ≥0)
  refine ⟨N, fun T hT hNT f => hsub ?_⟩
  intro x hx
  have hx' : (x : ℝ) ≤ T := by
    have h1 := hN hx
    rw [Metric.mem_closedBall, NNReal.dist_eq, NNReal.coe_zero, sub_zero] at h1
    exact ((le_abs_self _).trans h1).trans hNT
  show (f x, PhiP T hT f x) ∈ V
  rw [PhiP_apply_of_le T hT f hx']
  exact refl_mem_uniformity hV

/-! ## The projective-limit lemma on `C([0, ∞), E)` -/

lemma abs_integral_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {u v : α → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) {c : ℝ}
    (h : ∀ x, |u x - v x| ≤ c) : |∫ x, u x ∂μ - ∫ x, v x ∂μ| ≤ c := by
  rw [← integral_sub hu hv]
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => u x - v x) (C := c)
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using h x)
  simpa [Real.norm_eq_abs] using this

/-- Convergence in law in `C([0,∞), ℝ²)` (uniformly on compacts) is equivalent to convergence in
law of the restrictions to every `[0, T]`. -/
theorem tendsto_iff_tendsto_resP {γ : Type*} {l : Filter γ} [l.IsCountablyGenerated]
    (ν : γ → ProbabilityMeasure PPath) (νL : ProbabilityMeasure PPath) :
    Tendsto ν l (𝓝 νL) ↔
      ∀ T : ℝ, 0 < T → Tendsto (fun i => (ν i).map (resP T)) l (𝓝 (νL.map (resP T))) := by
  constructor
  · intro h T _
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_resP T)
  intro h
  have hOM : OpensMeasurableSpace PPath := inferInstance
  letI : PseudoMetricSpace PPath := UniformSpace.pseudoMetricSpace PPath
  haveI : OpensMeasurableSpace PPath := hOM
  refine (tendsto_iff_forall_lipschitz_integral_tendsto).2 ?_
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  let F : PPath →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hL.continuous⟩ C hC
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  set η : ℝ := δ / (3 * ((L : ℝ) + 1)) with hη_def
  have hη : 0 < η := by positivity
  have hLη : (L : ℝ) * η ≤ δ / 3 := by
    have e : (L : ℝ) * η = δ / 3 * ((L : ℝ) / ((L : ℝ) + 1)) := by
      rw [hη_def]; field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity)
      ((div_le_one hL1).2 (by linarith))
  obtain ⟨N, hN⟩ := exists_resP_approx (Metric.dist_mem_uniformity hη)
  set T : ℝ := max N 1 with hT_def
  have hT : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hNT : N ≤ T := le_max_left _ _
  let g : C(Set.Icc (0 : ℝ) T, ℝ × ℝ) →ᵇ ℝ := F.compContinuous (extP T hT)
  have hA : ∀ μ : ProbabilityMeasure PPath,
      |∫ x, f x ∂(μ : Measure PPath) -
        ∫ y, g y ∂((μ.map (resP T) : ProbabilityMeasure _) : Measure _)| ≤ L * η := by
    intro μ
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (continuous_resP T).aemeasurable g.continuous.aestronglyMeasurable]
    refine abs_integral_sub_le (F.integrable _)
      ((g.compContinuous ⟨resP T, continuous_resP T⟩).integrable _) (fun x => ?_)
    have h1 := hL.dist_le_mul x (PhiP T hT x)
    have h2 : dist x (PhiP T hT x) < η := hN T hT hNT x
    rw [Real.dist_eq] at h1
    calc |f x - g (resP T x)| = |f x - f (PhiP T hT x)| := rfl
      _ ≤ L * dist x (PhiP T hT x) := h1
      _ ≤ L * η := mul_le_mul_of_nonneg_left h2.le L.coe_nonneg
  have hconv := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (h T hT)) g
  filter_upwards [Metric.tendsto_nhds.1 hconv (δ / 3) (by positivity)] with i hi
  rw [Real.dist_eq] at hi ⊢
  have a1 := hA (ν i)
  have a2 := hA νL
  set a := ∫ x, f x ∂(ν i : Measure PPath)
  set b := ∫ y, g y ∂(((ν i).map (resP T) : ProbabilityMeasure _) : Measure _)
  set c := ∫ y, g y ∂((νL.map (resP T) : ProbabilityMeasure _) : Measure _)
  set d := ∫ x, f x ∂(νL : Measure PPath)
  have t1 := abs_sub_le a b d
  have t2 := abs_sub_le b c d
  have t3 := abs_sub_comm c d
  linarith

/-! ## Consistency with the fixed-interval objects -/

theorem resP_rescaledPathFromGlobal (S₀ : EStack) (X : Seq) {ε : ℝ} (hε : ε ≠ 0) (T : ℝ) :
    resP T (rescaledPathFromGlobal S₀ X ε) = rescaledPathFrom S₀ X ε T := by
  ext1 t
  show ε • linInterp (AfromInt S₀ X) ((t : ℝ) / ε ^ 2) =
    ε • interpSum (AfromInt S₀ X) (⌈T / ε ^ 2⌉₊ + 1) ((t : ℝ) / ε ^ 2)
  have hε2 : 0 < ε ^ 2 := by positivity
  have h1 : |(t : ℝ)| ≤ T := by rw [abs_of_nonneg t.2.1]; exact t.2.2
  rw [Sheffield.interpSum_eq_linInterp]
  rw [abs_div, abs_of_pos hε2]
  calc |(t : ℝ)| / ε ^ 2 ≤ T / ε ^ 2 := by gcongr
    _ ≤ (⌈T / ε ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ ((⌈T / ε ^ 2⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith

theorem measurable_rescaledPathFromGlobal (S₀ : EStack) (ε : ℝ) :
    Measurable fun X : Seq => rescaledPathFromGlobal S₀ X ε := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  show Measurable fun X => ε • linInterp (AfromInt S₀ X) ((t : ℝ) / ε ^ 2)
  unfold linInterp
  exact ((Measurable.const_smul (Gen.measurable_AfromInt S₀ ⌊(t : ℝ) / ε ^ 2⌋)
      (1 - Int.fract ((t : ℝ) / ε ^ 2))).add
    (Measurable.const_smul (Gen.measurable_AfromInt S₀ (⌊(t : ℝ) / ε ^ 2⌋ + 1))
      (Int.fract ((t : ℝ) / ε ^ 2)))).const_smul ε

theorem measurable_rescaledPathFrom (S₀ : EStack) (ε T : ℝ) :
    Measurable fun X : Seq => rescaledPathFrom S₀ X ε T := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  exact (Gen.measurable_interpSumFrom S₀ _ _).const_smul ε

section bm

variable {Ω' : Type*} [MeasurableSpace Ω']

omit [MeasurableSpace Ω'] in
lemma bmRawP_continuous (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (α : ℝ) (ω : Ω')
    (hc : ∀ i, Continuous (B i · ω)) : Continuous (bmRawP B α ω) := by
  unfold bmRawP
  exact ((hc 0).comp (continuous_real_toNNReal.comp
    (continuous_const.mul NNReal.continuous_coe))).prodMk
    ((hc 1).comp (continuous_real_toNNReal.comp NNReal.continuous_coe))

lemma ae_bmRawP_continuous (P' : Measure Ω') (B : Fin 2 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (α : ℝ) :
    ∀ᵐ ω ∂P', Continuous (bmRawP B α ω) := by
  have hc : ∀ᵐ ω ∂P', ∀ i, Continuous (B i · ω) := ae_all_iff.2 fun i => (hB i).cont
  filter_upwards [hc] with ω hω
  exact bmRawP_continuous B α ω hω

omit [MeasurableSpace Ω'] in
lemma bmLimitPathPosGlobal_eq (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (α : ℝ) (ω : Ω')
    (h : Continuous (bmRawP B α ω)) : bmLimitPathPosGlobal B α ω = ⟨bmRawP B α ω, h⟩ := by
  unfold bmLimitPathPosGlobal
  split_ifs
  rfl

theorem aemeasurable_bmLimitPathPosGlobal (P' : Measure Ω') (B : Fin 2 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (α : ℝ) :
    AEMeasurable (bmLimitPathPosGlobal B α) P' := by
  have hae := ae_bmRawP_continuous P' B hB α
  have hN : NullMeasurable (bmLimitPathPosGlobal B α) P' := by
    refine (ContinuousMap.measurable_iff_eval (Z := NullMeasurableSpace Ω' P')
      (g := bmLimitPathPosGlobal B α)).2 fun t => ?_
    have hraw : AEMeasurable (fun ω => bmRawP B α ω t) P' :=
      ((hB 0).aemeasurable _).prodMk ((hB 1).aemeasurable _)
    exact hraw.nullMeasurable.congr (g := fun ω => bmLimitPathPosGlobal B α ω t)
      (hae.mono fun ω h => by
        show bmRawP B α ω t = bmLimitPathPosGlobal B α ω t
        rw [bmLimitPathPosGlobal_eq B α ω h]; rfl)
  exact hN.aemeasurable

/-- A.s., the restriction of the global limit path to `[0, T]` is `bmLimitPathPos B α T`. -/
theorem ae_resP_bmLimitPathPosGlobal (P' : Measure Ω') (B : Fin 2 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (α T : ℝ) :
    ∀ᵐ ω ∂P', resP T (bmLimitPathPosGlobal B α ω) = bmLimitPathPos B α T ω := by
  filter_upwards [ae_bmRawP_continuous P' B hB α] with ω hc
  have hc' : Continuous (Gen.bmRaw0 B α T ω) := hc.comp (inclT T).continuous
  ext1 t
  rw [Gen.bmLimitPathPos_eq B α T ω hc' t, resP, ContinuousMap.comp_apply,
    bmLimitPathPosGlobal_eq B α ω hc]
  rfl

end bm

/-! ## Laws -/

/-- The law of `rescaledPathFromGlobal S₀ · ε` under `mu p`, on `C([0,∞), ℝ²)`. -/
def lawRF (p : unitInterval) (S₀ : EStack) (ε : ℝ) : ProbabilityMeasure PPath :=
  ⟨(mu p).map (fun X => rescaledPathFromGlobal S₀ X ε), inferInstance⟩

/-- The law of `bmLimitPathPosGlobal B α` under `P'`, on `C([0,∞), ℝ²)`. -/
def lawBP {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (α : ℝ) : ProbabilityMeasure PPath :=
  ⟨P'.map (bmLimitPathPosGlobal B α), inferInstance⟩

/-- The law of `rescaledPathFrom S₀ · ε T` (fixed interval). -/
def lawRF0 (p : unitInterval) (S₀ : EStack) (ε T : ℝ) :
    ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ × ℝ) :=
  ⟨(mu p).map (fun X => rescaledPathFrom S₀ X ε T), inferInstance⟩

/-- The law of `bmLimitPathPos B α T` (fixed interval). -/
def lawBP0 {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (α T : ℝ) : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ × ℝ) :=
  ⟨P'.map (bmLimitPathPos B α T), inferInstance⟩

lemma lawRF_map_resP (p : unitInterval) (S₀ : EStack) {ε : ℝ} (hε : ε ≠ 0) (T : ℝ) :
    (lawRF p S₀ ε).map (resP T) = lawRF0 p S₀ ε T := by
  apply ProbabilityMeasure.toMeasure_injective
  show ((mu p).map (fun X => rescaledPathFromGlobal S₀ X ε)).map (resP T) =
    (mu p).map (fun X => rescaledPathFrom S₀ X ε T)
  rw [Measure.map_map (continuous_resP T).measurable (measurable_rescaledPathFromGlobal S₀ ε)]
  congr 1
  funext X
  exact resP_rescaledPathFromGlobal S₀ X hε T

lemma lawBP_map_resP {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (α T : ℝ) : (lawBP P' B α).map (resP T) = lawBP0 P' B α T := by
  apply ProbabilityMeasure.toMeasure_injective
  show (P'.map (bmLimitPathPosGlobal B α)).map (resP T) = P'.map (bmLimitPathPos B α T)
  rw [AEMeasurable.map_map_of_aemeasurable (continuous_resP T).aemeasurable
    (aemeasurable_bmLimitPathPosGlobal P' B hB α)]
  exact Measure.map_congr (ae_resP_bmLimitPathPosGlobal P' B hB α T)

/-- From the fixed-interval conclusion for every `T > 0` to the conclusion on `C([0,∞), ℝ²)`. -/
theorem conclusionGlobal_of_fixed (p : unitInterval) (S₀ : EStack)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hfix : ∀ T : ℝ, 0 < T → ∀ F : BoundedContinuousFunction C(Set.Icc 0 T, ℝ × ℝ) ℝ,
      Tendsto (fun ε => ∫ X, F (rescaledPathFrom S₀ X ε T) ∂(mu p)) (𝓝[>] 0)
        (𝓝 (∫ ω, F (bmLimitPathPos B (alpha p) T ω) ∂P')))
    (F : BoundedContinuousFunction C(ℝ≥0, ℝ × ℝ) ℝ) :
    (∀ ε, AEStronglyMeasurable (fun X => F (rescaledPathFromGlobal S₀ X ε)) (mu p)) ∧
    Tendsto (fun ε => ∫ X, F (rescaledPathFromGlobal S₀ X ε) ∂(mu p)) (𝓝[>] 0)
      (𝓝 (∫ ω, F (bmLimitPathPosGlobal B (alpha p) ω) ∂P')) := by
  refine ⟨fun ε => (F.continuous.measurable.comp
    (measurable_rescaledPathFromGlobal S₀ ε)).aestronglyMeasurable, ?_⟩
  -- fixed-interval convergence of laws
  have hfixL : ∀ T : ℝ, 0 < T → Tendsto (fun ε => lawRF0 p S₀ ε T) (𝓝[>] 0)
      (𝓝 (lawBP0 P' B (alpha p) T)) := by
    intro T hT
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro G
    have e1 : ∀ ε, ∫ x, G x ∂((lawRF0 p S₀ ε T : ProbabilityMeasure _) : Measure _) =
        ∫ X, G (rescaledPathFrom S₀ X ε T) ∂(mu p) := fun ε =>
      integral_map (measurable_rescaledPathFrom S₀ ε T).aemeasurable
        G.continuous.aestronglyMeasurable
    have e2 : ∫ x, G x ∂((lawBP0 P' B (alpha p) T : ProbabilityMeasure _) : Measure _) =
        ∫ ω, G (bmLimitPathPos B (alpha p) T ω) ∂P' :=
      integral_map (Gen.aemeasurable_bmLimitPathPos P' B hB (alpha p) T)
        G.continuous.aestronglyMeasurable
    simp only [e1, e2]
    exact hfix T hT G
  have hlaw : Tendsto (fun ε => lawRF p S₀ ε) (𝓝[>] 0) (𝓝 (lawBP P' B (alpha p))) := by
    refine (tendsto_iff_tendsto_resP _ _).2 fun T hT => ?_
    rw [lawBP_map_resP P' B hB]
    refine (hfixL T hT).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (lawRF_map_resP p S₀ (ne_of_gt hε) T).symm
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlaw) F
  have e1 : ∀ ε, ∫ x, F x ∂((lawRF p S₀ ε : ProbabilityMeasure PPath) : Measure PPath) =
      ∫ X, F (rescaledPathFromGlobal S₀ X ε) ∂(mu p) := fun ε =>
    integral_map (measurable_rescaledPathFromGlobal S₀ ε).aemeasurable
      F.continuous.aestronglyMeasurable
  have e2 : ∫ x, F x ∂((lawBP P' B (alpha p) : ProbabilityMeasure PPath) : Measure PPath) =
      ∫ ω, F (bmLimitPathPosGlobal B (alpha p) ω) ∂P' :=
    integral_map (aemeasurable_bmLimitPathPosGlobal P' B hB (alpha p))
      F.continuous.aestronglyMeasurable
  simp only [e1, e2] at h
  exact h

end GR1

/-- **R1** (`r.generalization`, l.757), in the paper's formulation on `[0, ∞)`. When `p ≤ 1/2`,
for every valid time-zero stack `S₀` (resp. every valid well-balanced `S₀` when `p > 1/2`),
`ε A_{t/ε²}` for the dynamics started from `S₀` converges in law, as `ε → 0+`, to
`(B¹_{αt}, B²_t)` as random elements of `C([0,∞), ℝ²)` with the topology of uniform convergence
on compact sets (`ℝ≥0 = [0, ∞)`): `E[F(·)]` converges for every bounded continuous `F`. -/
theorem generalizationGlobal (p : unitInterval)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') :
    let conclusion : EStack → Prop := fun S₀ =>
      ∀ F : BoundedContinuousFunction C(ℝ≥0, ℝ × ℝ) ℝ,
        (∀ ε, AEStronglyMeasurable (fun X => F (rescaledPathFromGlobal S₀ X ε)) (mu p)) ∧
        Tendsto (fun ε => ∫ X, F (rescaledPathFromGlobal S₀ X ε) ∂(mu p)) (𝓝[>] 0)
          (𝓝 (∫ ω, F (bmLimitPathPosGlobal B (alpha p) ω) ∂P'))
    ((p : ℝ) ≤ 1 / 2 → ∀ S₀ : EStack, S₀.Valid → conclusion S₀) ∧
      (1 / 2 < (p : ℝ) → ∀ S₀ : EStack, S₀.Valid → S₀.WellBalanced → conclusion S₀) := by
  intro conclusion
  refine ⟨fun hp S₀ hS₀ F => GR1.conclusionGlobal_of_fixed p S₀ P' B hB
      (fun T hT G => ((generalization p T hT P' B hB hind).1 hp S₀ hS₀ G).2) F,
    fun hp S₀ hS₀ hwb F => GR1.conclusionGlobal_of_fixed p S₀ P' B hB
      (fun T hT G => ((generalization p T hT P' B hB hind).2 hp S₀ hS₀ hwb G).2) F⟩

/-- **R1, restricted form**, derived from `generalizationGlobal`: the restrictions to every
`[0, T]` converge in law (this is the fixed-interval statement `generalization`, by
`GR1.resP_rescaledPathFromGlobal` and `GR1.ae_resP_bmLimitPathPosGlobal`). -/
theorem generalizationGlobal_restrict (p : unitInterval) (T : ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (S₀ : EStack) (hS₀ : S₀.Valid)
    (hS : (p : ℝ) ≤ 1 / 2 ∨ S₀.WellBalanced)
    (F : BoundedContinuousFunction C(Set.Icc (0 : ℝ) T, ℝ × ℝ) ℝ) :
    Tendsto (fun ε => ∫ X, F (GR1.resP T (rescaledPathFromGlobal S₀ X ε)) ∂(mu p)) (𝓝[>] 0)
      (𝓝 (∫ ω, F (GR1.resP T (bmLimitPathPosGlobal B (alpha p) ω)) ∂P')) := by
  have h := generalizationGlobal p P' B hB hind
  let G := F.compContinuous ⟨GR1.resP T, GR1.continuous_resP T⟩
  rcases le_or_gt (p : ℝ) (1 / 2) with hp | hp
  · exact (h.1 hp S₀ hS₀ G).2
  · exact (h.2 hp S₀ hS₀ (hS.resolve_left (not_le.2 hp)) G).2

/-- The global and restricted formulations are equivalent (for the laws). -/
theorem generalizationGlobal_iff_restrict (p : unitInterval) (S₀ : EStack)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 2 → ℝ≥0 → Ω' → ℝ) :
    Tendsto (fun ε => GR1.lawRF p S₀ ε) (𝓝[>] 0) (𝓝 (GR1.lawBP P' B (alpha p))) ↔
      ∀ T : ℝ, 0 < T → Tendsto (fun ε => (GR1.lawRF p S₀ ε).map (GR1.resP T)) (𝓝[>] 0)
        (𝓝 ((GR1.lawBP P' B (alpha p)).map (GR1.resP T))) :=
  GR1.tendsto_iff_tendsto_resP _ _

end Sheffield.Proved

