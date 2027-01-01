/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Proofs.FinalT1

/-!
# T1 on all of `ℝ`: convergence in law in `C(ℝ, ℝ²)`, uniformly on compact sets

The paper (Theorem `t.brownianlimit`, l.333) says that `ε A_{t/ε²}` converges in law to
`(B¹_{αt}, B²_t)` "with respect to the `L^∞` metric on any compact interval". Here we state
it as convergence in law of random elements of `C(ℝ, ℝ²)` with the compact-open topology,
which is the topology of uniform convergence on compact sets:

* `rescaledPathGlobal X ε : C(ℝ, ℝ × ℝ)` is `t ↦ ε • Apath X (t / ε²)` (it restricts to
  `rescaledPath X ε T` on `[-T, T]`: `restrict_rescaledPathGlobal`);
* `bmLimitPathGlobal B α ω : C(ℝ, ℝ × ℝ)` is the two-sided path built from four independent
  Brownian motions as in `bmLimitPath` (it restricts to `bmLimitPath B α T` a.s.:
  `ae_restrict_bmLimitPathGlobal`);
* `brownianlimitGlobal`: `E[F(rescaledPathGlobal X ε)] → E[F(bmLimitPathGlobal B α ·)]` for every
  bounded continuous `F` on `C(ℝ, ℝ²)` (`tendsto_lawRG` is the same as convergence in
  `ProbabilityMeasure C(ℝ, ℝ²)`);
* `brownianlimitGlobal_restrict`: the restrictions to every `[-T, T]` converge in law.

## Route (planned before writing)

We do not prove tightness in `C(ℝ, ℝ²)`. Instead we use a general "projective limit" lemma
(`tendsto_iff_tendsto_restrict`): for probability measures `ν_i, ν` on `C(ℝ, E)`,
`ν_i → ν` iff for every `T > 0` the push-forwards under restriction to `[-T, T]` converge.

* `⇒`: restriction is continuous (`ContinuousMap.continuous_restrict`).
* `⇐`: the uniformity of compact convergence on `C(ℝ, E)` is countably generated, so it comes
  from a pseudometric `d` (`UniformSpace.pseudoMetricSpace`). By the Portmanteau theorem
  (`tendsto_iff_forall_lipschitz_integral_tendsto`) it suffices to test bounded `d`-Lipschitz
  `f`. Let `Φ_T f = f ∘ clamp_T` (`clamp_T = projIcc (-T) T`). Since `Φ_T f = f` on `[-T, T]`,
  `sup_f d(f, Φ_T f) → 0` as `T → ∞` (`exists_restrict_approx`, from the basis of the
  uniformity). So `|∫ f dν - ∫ f ∘ Φ_T dν| ≤ L·η` uniformly in the measure, and `f ∘ Φ_T` is
  `(f ∘ ext_T) ∘ restrict_T` with `f ∘ ext_T` bounded continuous on `C([-T,T], E)`. An
  `ε/3`-argument finishes.

The fixed-`T` input is exactly the proved `Sheffield.brownianlimit`; all we need besides
is that the laws of the restrictions are the laws in that theorem (`lawRG_map_restrict`,
`lawBG_map_restrict`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Uniformity
open scoped ENNReal NNReal BoundedContinuousFunction
set_option linter.style.haveILetI false

noncomputable section

namespace Sheffield.Proved

/-! ## Definitions -/

/-- The path space `C(ℝ, ℝ²)`, with the compact-open topology (uniform convergence on compact
sets) and its Borel σ-algebra. -/
abbrev GPath := C(ℝ, ℝ × ℝ)

/-- `A_t` is continuous in `t`. -/
lemma continuous_Apath (X : Seq) : Continuous (Apath X) := by
  rw [continuous_iff_continuousAt]
  intro t0
  obtain ⟨N, hN⟩ := exists_nat_gt |t0|
  have hev : interpSum (Aint X) N =ᶠ[𝓝 t0] Apath X := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hN] with t ht
    exact Sheffield.interpSum_eq_linInterp _ _ _ (le_of_lt ht)
  exact (continuous_interpSum _ _).continuousAt.congr hev

/-- The rescaled interpolated walk `t ↦ ε A_{t/ε²}` on all of `ℝ`. -/
def rescaledPathGlobal (X : Seq) (ε : ℝ) : GPath where
  toFun t := ε • Apath X (t / ε ^ 2)
  continuous_toFun := ((continuous_Apath X).comp (continuous_id.div_const _)).const_smul ε

/-- The raw two-sided limit path `t ↦ (B¹_{αt}, B²_t)` for `t ≥ 0` and
`t ↦ (B³_{α|t|}, B⁴_{|t|})` for `t < 0`. -/
def bmRawG {Ω' : Type*} (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (α : ℝ) (ω : Ω') (t : ℝ) : ℝ × ℝ :=
  if 0 ≤ t then (B 0 (Real.toNNReal (α * t)) ω, B 1 (Real.toNNReal t) ω)
  else (B 2 (Real.toNNReal (α * -t)) ω, B 3 (Real.toNNReal (-t)) ω)

open scoped Classical in
/-- The two-sided limit path on all of `ℝ` (as `bmLimitPath`, but on `ℝ`). Junk value `0` when the
path is not continuous (a null event). -/
def bmLimitPathGlobal {Ω' : Type*} (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (α : ℝ) (ω : Ω') : GPath :=
  if h : Continuous (bmRawG B α ω) then ⟨bmRawG B α ω, h⟩ else 0

/-! ## Restriction, clamping, extension -/

/-- Restriction to `[-T, T]`. -/
def resT (T : ℝ) (f : GPath) : C(Set.Icc (-T) T, ℝ × ℝ) := f.restrict (Set.Icc (-T) T)

lemma continuous_resT (T : ℝ) : Continuous (resT T) :=
  ContinuousMap.continuous_restrict _

/-- `projIcc (-T) T` as a continuous map. -/
def clampMap (T : ℝ) (hT : 0 < T) : C(ℝ, Set.Icc (-T) T) :=
  ⟨Set.projIcc (-T) T (by linarith), continuous_projIcc⟩

/-- Extension of a path on `[-T, T]` to `ℝ` by constants. -/
def extT (T : ℝ) (hT : 0 < T) : C(C(Set.Icc (-T) T, ℝ × ℝ), GPath) :=
  ⟨fun g => g.comp (clampMap T hT), ContinuousMap.continuous_precomp _⟩

/-- `Φ_T f = f ∘ clamp_T`. -/
def PhiT (T : ℝ) (hT : 0 < T) (f : GPath) : GPath := extT T hT (resT T f)

lemma PhiT_apply_of_mem (T : ℝ) (hT : 0 < T) (f : GPath) {x : ℝ} (hx : x ∈ Set.Icc (-T) T) :
    PhiT T hT f x = f x := by
  show f ((Set.projIcc (-T) T (by linarith) x : ℝ)) = f x
  rw [Set.projIcc_of_mem _ hx]

/-- `Φ_T → id` uniformly on `C(ℝ, E)`, for the uniformity of compact convergence. -/
theorem exists_restrict_approx {U : Set (GPath × GPath)} (hU : U ∈ 𝓤 GPath) :
    ∃ N : ℝ, ∀ T (hT : 0 < T), N ≤ T → ∀ f : GPath, (f, PhiT T hT f) ∈ U := by
  obtain ⟨K, V, hK, hV, hsub⟩ := (ContinuousMap.mem_compactConvergence_entourage_iff U).1 hU
  obtain ⟨N, hN⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨N, fun T hT hNT f => hsub ?_⟩
  intro x hx
  have hx' : x ∈ Set.Icc (-T) T := by
    have h1 := hN hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
    exact abs_le.1 (h1.trans hNT)
  show (f x, PhiT T hT f x) ∈ V
  rw [PhiT_apply_of_mem T hT f hx']
  exact refl_mem_uniformity hV

/-! ## The projective-limit lemma -/

lemma abs_integral_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {u v : α → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) {c : ℝ}
    (h : ∀ x, |u x - v x| ≤ c) : |∫ x, u x ∂μ - ∫ x, v x ∂μ| ≤ c := by
  rw [← integral_sub hu hv]
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => u x - v x) (C := c)
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using h x)
  simpa [Real.norm_eq_abs] using this

/-- Convergence in law in `C(ℝ, ℝ²)` (uniformly on compacts) is equivalent to convergence in law
of the restrictions to every `[-T, T]`. -/
theorem tendsto_iff_tendsto_restrict {γ : Type*} {l : Filter γ} [l.IsCountablyGenerated]
    (ν : γ → ProbabilityMeasure GPath) (νL : ProbabilityMeasure GPath) :
    Tendsto ν l (𝓝 νL) ↔
      ∀ T : ℝ, 0 < T → Tendsto (fun i => (ν i).map (resT T)) l (𝓝 (νL.map (resT T))) := by
  constructor
  · intro h T _
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_resT T)
  intro h
  have hOM : OpensMeasurableSpace GPath := inferInstance
  letI : PseudoMetricSpace GPath := UniformSpace.pseudoMetricSpace GPath
  haveI : OpensMeasurableSpace GPath := hOM
  refine (tendsto_iff_forall_lipschitz_integral_tendsto).2 ?_
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  let F : GPath →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hL.continuous⟩ C hC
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
  obtain ⟨N, hN⟩ := exists_restrict_approx (Metric.dist_mem_uniformity hη)
  set T : ℝ := max N 1 with hT_def
  have hT : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hNT : N ≤ T := le_max_left _ _
  let g : C(Set.Icc (-T) T, ℝ × ℝ) →ᵇ ℝ := F.compContinuous (extT T hT)
  have hA : ∀ μ : ProbabilityMeasure GPath,
      |∫ x, f x ∂(μ : Measure GPath) -
        ∫ y, g y ∂((μ.map (resT T) : ProbabilityMeasure _) : Measure _)| ≤ L * η := by
    intro μ
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (continuous_resT T).aemeasurable g.continuous.aestronglyMeasurable]
    refine abs_integral_sub_le (F.integrable _)
      ((g.compContinuous ⟨resT T, continuous_resT T⟩).integrable _) (fun x => ?_)
    have h1 := hL.dist_le_mul x (PhiT T hT x)
    have h2 : dist x (PhiT T hT x) < η := hN T hT hNT x
    rw [Real.dist_eq] at h1
    calc |f x - g (resT T x)| = |f x - f (PhiT T hT x)| := rfl
      _ ≤ L * dist x (PhiT T hT x) := h1
      _ ≤ L * η := mul_le_mul_of_nonneg_left h2.le L.coe_nonneg
  have hconv := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (h T hT)) g
  filter_upwards [Metric.tendsto_nhds.1 hconv (δ / 3) (by positivity)] with i hi
  rw [Real.dist_eq] at hi ⊢
  have a1 := hA (ν i)
  have a2 := hA νL
  set a := ∫ x, f x ∂(ν i : Measure GPath)
  set b := ∫ y, g y ∂(((ν i).map (resT T) : ProbabilityMeasure _) : Measure _)
  set c := ∫ y, g y ∂((νL.map (resT T) : ProbabilityMeasure _) : Measure _)
  set d := ∫ x, f x ∂(νL : Measure GPath)
  have t1 := abs_sub_le a b d
  have t2 := abs_sub_le b c d
  have t3 := abs_sub_comm c d
  linarith

/-! ## Consistency with the fixed-interval objects -/

lemma restrict_rescaledPathGlobal (X : Seq) {ε : ℝ} (hε : ε ≠ 0) (T : ℝ) :
    resT T (rescaledPathGlobal X ε) = rescaledPath X ε T :=
  ContinuousMap.ext fun t => (Sheffield.rescaledPath_apply X hε t).symm

theorem measurable_rescaledPathGlobal (ε : ℝ) :
    Measurable fun X : Seq => rescaledPathGlobal X ε := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  show Measurable fun X => ε • linInterp (Aint X) (t / ε ^ 2)
  unfold linInterp
  exact ((Measurable.const_smul (BM.measurable_Aint ⌊t / ε ^ 2⌋) (1 - Int.fract (t / ε ^ 2))).add
    (Measurable.const_smul (BM.measurable_Aint (⌊t / ε ^ 2⌋ + 1)) (Int.fract (t / ε ^ 2)))).const_smul ε

section bm

variable {Ω' : Type*} [MeasurableSpace Ω']

omit [MeasurableSpace Ω'] in
lemma bmRawG_continuous (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (α : ℝ) (ω : Ω')
    (hc : ∀ i, Continuous (B i · ω)) (h0 : ∀ i, B i 0 ω = 0) :
    Continuous (bmRawG B α ω) := by
  unfold bmRawG
  refine Continuous.if_le ?_ ?_ continuous_const continuous_id ?_
  · exact ((hc 0).comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_id))).prodMk
      ((hc 1).comp continuous_real_toNNReal)
  · exact ((hc 2).comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_id.neg))).prodMk
      ((hc 3).comp (continuous_real_toNNReal.comp continuous_id.neg))
  · intro t ht
    rw [← ht]
    simp [h0]

lemma ae_bmRawG_continuous (P' : Measure Ω') (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (α : ℝ) :
    ∀ᵐ ω ∂P', Continuous (bmRawG B α ω) := by
  have hc : ∀ᵐ ω ∂P', ∀ i, Continuous (B i · ω) := ae_all_iff.2 fun i => (hB i).cont
  have h0 : ∀ᵐ ω ∂P', ∀ i, B i 0 ω = 0 :=
    ae_all_iff.2 fun i => (hB i).eval_zero_ae_eq_zero
  filter_upwards [hc, h0] with ω hcω h0ω
  exact bmRawG_continuous B α ω hcω h0ω

omit [MeasurableSpace Ω'] in
lemma bmLimitPathGlobal_eq (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (α : ℝ) (ω : Ω')
    (h : Continuous (bmRawG B α ω)) : bmLimitPathGlobal B α ω = ⟨bmRawG B α ω, h⟩ := by
  unfold bmLimitPathGlobal
  split_ifs
  rfl

theorem aemeasurable_bmLimitPathGlobal (P' : Measure Ω') (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (α : ℝ) :
    AEMeasurable (bmLimitPathGlobal B α) P' := by
  have hae := ae_bmRawG_continuous P' B hB α
  have hN : NullMeasurable (bmLimitPathGlobal B α) P' := by
    refine (ContinuousMap.measurable_iff_eval (Z := NullMeasurableSpace Ω' P')
      (g := bmLimitPathGlobal B α)).2 fun t => ?_
    have hraw : AEMeasurable (fun ω => bmRawG B α ω t) P' := by
      unfold bmRawG
      split_ifs
      · exact ((hB 0).aemeasurable _).prodMk ((hB 1).aemeasurable _)
      · exact ((hB 2).aemeasurable _).prodMk ((hB 3).aemeasurable _)
    exact hraw.nullMeasurable.congr (g := fun ω => bmLimitPathGlobal B α ω t)
      (hae.mono fun ω h => by
        show bmRawG B α ω t = bmLimitPathGlobal B α ω t
        rw [bmLimitPathGlobal_eq B α ω h]; rfl)
  exact hN.aemeasurable

/-- A.s., the restriction of the global limit path to `[-T, T]` is `bmLimitPath B α T`. -/
theorem ae_restrict_bmLimitPathGlobal (P' : Measure Ω') (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (α T : ℝ) :
    ∀ᵐ ω ∂P', resT T (bmLimitPathGlobal B α ω) = bmLimitPath B α T ω := by
  filter_upwards [ae_bmRawG_continuous P' B hB α] with ω hc
  have hraw : BM.bmRaw B α T ω = fun t : Set.Icc (-T) T => bmRawG B α ω (t : ℝ) := by
    funext t
    unfold BM.bmRaw bmRawG
    by_cases h : 0 ≤ (t : ℝ) <;> simp [h]
  have hc' : Continuous (BM.bmRaw B α T ω) := by
    rw [hraw]; exact hc.comp continuous_subtype_val
  ext1 t
  rw [BM.bmLimitPath_eq_bmRaw B α T ω hc' t, hraw, resT, bmLimitPathGlobal_eq B α ω hc]
  rfl

end bm

/-! ## Laws -/

/-- The law of `rescaledPathGlobal · ε` under `mu p`, on `C(ℝ, ℝ²)`. -/
def lawRG (p : unitInterval) (ε : ℝ) : ProbabilityMeasure GPath :=
  ⟨(mu p).map (fun X => rescaledPathGlobal X ε), inferInstance⟩

/-- The law of `bmLimitPathGlobal B α` under `P'`, on `C(ℝ, ℝ²)`. -/
def lawBG {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (α : ℝ) : ProbabilityMeasure GPath :=
  ⟨P'.map (bmLimitPathGlobal B α), inferInstance⟩

lemma lawRG_map_restrict (p : unitInterval) {ε : ℝ} (hε : ε ≠ 0) (T : ℝ) :
    (lawRG p ε).map (resT T) = BM.lawR p ε T := by
  apply ProbabilityMeasure.toMeasure_injective
  show ((mu p).map (fun X => rescaledPathGlobal X ε)).map (resT T) =
    (mu p).map (fun X => rescaledPath X ε T)
  rw [Measure.map_map (continuous_resT T).measurable (measurable_rescaledPathGlobal ε)]
  congr 1
  funext X
  exact restrict_rescaledPathGlobal X hε T

lemma lawBG_map_restrict {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (α T : ℝ) : (lawBG P' B α).map (resT T) = BM.lawB P' B hB α T := by
  apply ProbabilityMeasure.toMeasure_injective
  show (P'.map (bmLimitPathGlobal B α)).map (resT T) = P'.map (bmLimitPath B α T)
  rw [AEMeasurable.map_map_of_aemeasurable (continuous_resT T).aemeasurable
    (aemeasurable_bmLimitPathGlobal P' B hB α)]
  exact Measure.map_congr (ae_restrict_bmLimitPathGlobal P' B hB α T)

/-- The proved fixed-interval T1, as convergence of laws in `ProbabilityMeasure C([-T,T], ℝ²)`. -/
theorem tendsto_lawR (p : unitInterval) (T : ℝ) (hT : 0 < T)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') :
    Tendsto (fun ε => BM.lawR p ε T) (𝓝[>] 0) (𝓝 (BM.lawB P' B hB (alpha p) T)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro F
  have e1 : ∀ ε, ∫ x, F x ∂((BM.lawR p ε T : ProbabilityMeasure (BM.PathSp T)) :
      Measure (BM.PathSp T)) = ∫ X, F (rescaledPath X ε T) ∂(mu p) := fun ε =>
    integral_map (BM.measurable_rescaledPath ε T).aemeasurable F.continuous.aestronglyMeasurable
  have e2 : ∫ x, F x ∂((BM.lawB P' B hB (alpha p) T : ProbabilityMeasure (BM.PathSp T)) :
      Measure (BM.PathSp T)) = ∫ ω, F (bmLimitPath B (alpha p) T ω) ∂P' :=
    integral_map (BM.aemeasurable_bmLimitPath P' B hB (alpha p) T)
      F.continuous.aestronglyMeasurable
  simp only [e1, e2]
  exact (brownianlimit p T hT P' B hB hind F).2

/-! ## T1 on `C(ℝ, ℝ²)` -/

/-- **T1, global form**: the laws of `ε A_{·/ε²}` converge in `ProbabilityMeasure C(ℝ, ℝ²)`
(compact-open topology = uniform convergence on compacts) to the law of the two-sided limit. -/
theorem tendsto_lawRG (p : unitInterval)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') :
    Tendsto (fun ε => lawRG p ε) (𝓝[>] 0) (𝓝 (lawBG P' B (alpha p))) := by
  refine (tendsto_iff_tendsto_restrict _ _).2 fun T hT => ?_
  rw [lawBG_map_restrict P' B hB]
  refine (tendsto_lawR p T hT P' B hB hind).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (lawRG_map_restrict p (ne_of_gt hε) T).symm

/-- **T1** (`t.brownianlimit`, l.333), in the paper's formulation: as `ε → 0+`, `ε A_{t/ε²}`
converges in law to `(B¹_{αt}, B²_t)` (two-sided), as random elements of `C(ℝ, ℝ²)` with the
topology of uniform convergence on compact sets: `E[F(·)]` converges for every bounded
continuous `F`. -/
theorem brownianlimitGlobal (p : unitInterval)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (F : BoundedContinuousFunction C(ℝ, ℝ × ℝ) ℝ) :
    (∀ ε, AEStronglyMeasurable (fun X => F (rescaledPathGlobal X ε)) (mu p)) ∧
    Tendsto (fun ε => ∫ X, F (rescaledPathGlobal X ε) ∂(mu p)) (𝓝[>] 0)
      (𝓝 (∫ ω, F (bmLimitPathGlobal B (alpha p) ω) ∂P')) := by
  refine ⟨fun ε => (F.continuous.measurable.comp
    (measurable_rescaledPathGlobal ε)).aestronglyMeasurable, ?_⟩
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (tendsto_lawRG p P' B hB hind)) F
  have e1 : ∀ ε, ∫ x, F x ∂((lawRG p ε : ProbabilityMeasure GPath) : Measure GPath) =
      ∫ X, F (rescaledPathGlobal X ε) ∂(mu p) := fun ε =>
    integral_map (measurable_rescaledPathGlobal ε).aemeasurable F.continuous.aestronglyMeasurable
  have e2 : ∫ x, F x ∂((lawBG P' B (alpha p) : ProbabilityMeasure GPath) : Measure GPath) =
      ∫ ω, F (bmLimitPathGlobal B (alpha p) ω) ∂P' :=
    integral_map (aemeasurable_bmLimitPathGlobal P' B hB (alpha p))
      F.continuous.aestronglyMeasurable
  simp only [e1, e2] at h
  exact h

/-- **T1, restricted form**, derived from `brownianlimitGlobal`: for every `T > 0` the
restrictions to `[-T, T]` converge in law in `C([-T,T], ℝ²)` (sup metric). By
`restrict_rescaledPathGlobal` and `ae_restrict_bmLimitPathGlobal` this is the fixed-`T`
statement `brownianlimit`; conversely `brownianlimitGlobal` was derived from `brownianlimit`
via `tendsto_iff_tendsto_restrict`. -/
theorem brownianlimitGlobal_restrict (p : unitInterval) (T : ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (F : BoundedContinuousFunction C(Set.Icc (-T) T, ℝ × ℝ) ℝ) :
    Tendsto (fun ε => ∫ X, F ((rescaledPathGlobal X ε).restrict (Set.Icc (-T) T)) ∂(mu p))
      (𝓝[>] 0)
      (𝓝 (∫ ω, F ((bmLimitPathGlobal B (alpha p) ω).restrict (Set.Icc (-T) T)) ∂P')) :=
  (brownianlimitGlobal p P' B hB hind (F.compContinuous ⟨resT T, continuous_resT T⟩)).2

/-- The two formulations are the same statement: the global convergence in law holds iff the
restrictions to every `[-T, T]` converge in law. -/
theorem brownianlimitGlobal_iff_restrict (p : unitInterval)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) :
    Tendsto (fun ε => lawRG p ε) (𝓝[>] 0) (𝓝 (lawBG P' B (alpha p))) ↔
      ∀ T : ℝ, 0 < T → Tendsto (fun ε => (lawRG p ε).map (resT T)) (𝓝[>] 0)
        (𝓝 ((lawBG P' B (alpha p)).map (resT T))) :=
  tendsto_iff_tendsto_restrict _ _

end Sheffield.Proved

