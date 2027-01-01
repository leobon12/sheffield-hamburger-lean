/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Defs
import SheffieldHamburger.Proofs.InfStacks
import SheffieldHamburger.Proofs.VarianceChain
import SheffieldHamburger.Proofs.Tails

/-!
# T1 `brownianlimit`

Plan: `hard_plans.md`, §4 (T1.0-T1.10). Proved here:

* (G1) tightness criterion in `C(X, E)` via Arzelà-Ascoli + Prokhorov
  (`isTightMeasureSet_of_modulus`, `isTightMeasureSet_map_of_modulus`);
* (G2) finite-dimensional laws determine a finite measure on `C(K, E)` (`ext_of_fdd`);
* (G4) independence of functions of disjoint coordinate blocks (`iIndepFun_of_depOn`);
* (G6) a.e.-measurability of `bmLimitPath` (`aemeasurable_bmLimitPath`); T1.0a measurability;
* T1.1 (S4) increment bound `norm_Aint_sub_le`; T1.2 `T1_supBound`, `T1_modulus`;
  T1.3 tightness `T1_tight` (from L12, taken as the hypothesis `L12Stmt`);
* T1.10 assembly `brownianlimit_of_tight_charFun` (identification via `charFunDual`).

* (G5) fdd characteristic functions of the limit `T1_charFun_bm`;
* step (2) `T1_EF_small` from S5 (`numF_le`), stationarity and Cesàro, given S7 as a hypothesis;
* `brownianlimit_of_inputs`: the assembly, given the walk's finite-dimensional limits as `hwalk`.

S7 (`BrownianS7.lean`) and the walk's finite-dimensional limits (`BrownianWalk.lean`) are proved
in their own files, and the verbatim `brownianlimit` is in `FinalT1.lean`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield.Proved.BM

/-! ## (G3) Taylor bound for characteristic functions (T1.6) -/

open Complex in
/-- T1.6(i), with the (harmless) constant `4`. -/
theorem norm_cexp_I_sub_taylor_le (x : ℝ) :
    ‖cexp (x * I) - 1 - x * I + x ^ 2 / 2‖ ≤ 4 * |x| ^ 3 := by
  rcases le_or_gt |x| 1 with hx | hx
  · have hn : ‖(x : ℂ) * I‖ = |x| := by simp
    have h := Complex.exp_bound (x := (x : ℂ) * I) (by rw [hn]; exact hx) (n := 3) (by norm_num)
    have hs : ∑ m ∈ Finset.range 3, ((x : ℂ) * I) ^ m / (m.factorial : ℂ) =
        1 + x * I - x ^ 2 / 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow, I_sq]
      norm_num [Nat.factorial]
      ring
    rw [hs, hn] at h
    have e : cexp (x * I) - 1 - x * I + x ^ 2 / 2 = cexp (x * I) - (1 + x * I - x ^ 2 / 2) := by
      ring
    rw [e]
    refine h.trans ?_
    norm_num [Nat.factorial]
    nlinarith [pow_nonneg (abs_nonneg x) 3]
  · have h1 : ‖cexp (x * I)‖ = 1 := by rw [Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖(x : ℂ) * I‖ = |x| := by simp
    have h3 : ‖(x : ℂ) ^ 2 / 2‖ = x ^ 2 / 2 := by
      rw [norm_div, norm_pow]; simp
    calc ‖cexp (x * I) - 1 - x * I + x ^ 2 / 2‖
        ≤ ‖cexp (x * I)‖ + ‖(1 : ℂ)‖ + ‖(x : ℂ) * I‖ + ‖(x : ℂ) ^ 2 / 2‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ = 2 + |x| + x ^ 2 / 2 := by rw [h1, h2, h3, norm_one]; ring
      _ ≤ 4 * |x| ^ 3 := by
          have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
          rw [hx2]
          nlinarith [hx, sq_nonneg (|x| - 1)]

open Complex in
/-- Second-order expansion of a characteristic function with a third-moment remainder. -/
theorem norm_charFun_sub_quadratic_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h3 : Integrable (fun x => |x| ^ 3) ν) (h0 : ∫ x, x ∂ν = 0) {σ2 : ℝ}
    (h2 : ∫ x, x ^ 2 ∂ν = σ2) (t : ℝ) :
    ‖charFun ν t - ((1 - t ^ 2 * σ2 / 2 : ℝ) : ℂ)‖ ≤ 4 * |t| ^ 3 * ∫ x, |x| ^ 3 ∂ν := by
  have hi1 : Integrable (fun x : ℝ => x) ν := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add h3) (by fun_prop) ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, Pi.add_apply]
    have ha := abs_nonneg x
    rcases le_or_gt |x| 1 with h | h
    · nlinarith [pow_nonneg (abs_nonneg x) 3]
    · have : |x| ≤ |x| ^ 3 := by nlinarith [mul_pos (by linarith : (0:ℝ) < |x| - 1) (by linarith : (0:ℝ) < |x| + 1)]
      linarith
  have hi2 : Integrable (fun x : ℝ => x ^ 2) ν := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add h3) (by fun_prop) ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), ← sq_abs, Pi.add_apply]
    have ha := abs_nonneg x
    rcases le_or_gt |x| 1 with h | h
    · nlinarith [pow_nonneg (abs_nonneg x) 3, mul_le_mul h h ha zero_le_one]
    · have : |x| ^ 2 ≤ |x| ^ 3 := by
        rw [pow_succ |x| 2]; nlinarith [sq_nonneg |x|]
      linarith
  have hce : Integrable (fun x : ℝ => cexp (t * x * Complex.I)) ν := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [show (t : ℂ) * x * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hq : Integrable (fun x : ℝ => (t * x) ^ 2 / 2) ν :=
    (hi2.const_mul (t ^ 2 / 2)).congr (Eventually.of_forall fun x => by dsimp only; ring)
  have hgr : Integrable (fun x : ℝ => (1 - (t * x) ^ 2 / 2 : ℝ)) ν := (integrable_const 1).sub hq
  have hgi : Integrable (fun x : ℝ => (t * x : ℝ)) ν := hi1.const_mul t
  have e1 : ∫ x, (1 - (t * x) ^ 2 / 2 : ℝ) ∂ν = 1 - t ^ 2 * σ2 / 2 := by
    rw [integral_sub (integrable_const 1) hq, integral_const,
      show (fun x : ℝ => (t * x) ^ 2 / 2) = fun x => t ^ 2 / 2 * x ^ 2 by ext; ring,
      integral_const_mul, h2]
    simp only [probReal_univ, one_smul]; ring
  have e2 : ∫ x, (t * x : ℝ) ∂ν = 0 := by rw [integral_const_mul, h0, mul_zero]
  have hgrC : Integrable (fun x : ℝ => (((1 - (t * x) ^ 2 / 2 : ℝ) : ℂ))) ν := hgr.ofReal (𝕜 := ℂ)
  have hgiC : Integrable (fun x : ℝ => ((t * x : ℝ) : ℂ) * Complex.I) ν :=
    (hgi.ofReal (𝕜 := ℂ)).mul_const _
  have hR : Integrable (fun x : ℝ => (((1 - (t * x) ^ 2 / 2 : ℝ) : ℂ) +
      ((t * x : ℝ) : ℂ) * Complex.I)) ν := hgrC.add hgiC
  have key : charFun ν t - ((1 - t ^ 2 * σ2 / 2 : ℝ) : ℂ) =
      ∫ x, (cexp (t * x * Complex.I) - (((1 - (t * x) ^ 2 / 2 : ℝ) : ℂ) +
        ((t * x : ℝ) : ℂ) * Complex.I)) ∂ν := by
    rw [charFun_apply_real, integral_sub hce hR, integral_add hgrC hgiC,
      integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, e1, e2]
    simp
  rw [key]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hb : ∀ x : ℝ, ‖cexp (t * x * Complex.I) - (((1 - (t * x) ^ 2 / 2 : ℝ) : ℂ) +
      ((t * x : ℝ) : ℂ) * Complex.I)‖ ≤ 4 * |t| ^ 3 * |x| ^ 3 := by
    intro x
    have := norm_cexp_I_sub_taylor_le (t * x)
    rw [abs_mul, mul_pow] at this
    calc _ = ‖cexp (((t * x : ℝ) : ℂ) * Complex.I) - 1 - ((t * x : ℝ) : ℂ) * Complex.I +
          ((t * x : ℝ) : ℂ) ^ 2 / 2‖ := by congr 1; push_cast; ring
      _ ≤ _ := this
      _ = _ := by ring
  calc ∫ x, ‖cexp (t * x * Complex.I) - (((1 - (t * x) ^ 2 / 2 : ℝ) : ℂ) +
        ((t * x : ℝ) : ℂ) * Complex.I)‖ ∂ν ≤ ∫ x, 4 * |t| ^ 3 * |x| ^ 3 ∂ν := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (h3.const_mul _) (Eventually.of_forall hb)
    _ = 4 * |t| ^ 3 * ∫ x, |x| ^ 3 ∂ν := integral_const_mul _ _

/-- `|e^{-y} - 1 + y| ≤ y²` for `y ≥ 0`. -/
lemma abs_exp_neg_sub_le {y : ℝ} (hy : 0 ≤ y) : |Real.exp (-y) - (1 - y)| ≤ y ^ 2 := by
  rcases le_or_gt y 1 with h | h
  · have := Real.abs_exp_sub_one_sub_id_le (x := -y) (by rw [abs_neg, abs_of_nonneg hy]; exact h)
    rw [neg_sq, show Real.exp (-y) - 1 - -y = Real.exp (-y) - (1 - y) by ring] at this
    exact this
  · have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    have h2 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [abs_of_nonneg (by linarith)]
    nlinarith

/-! ## (G2) finite-dimensional laws determine a measure on `C(K, E)` (T1.9) -/

section fdd

variable {K E : Type*} [TopologicalSpace K] [SecondCountableTopology K] [LocallyCompactSpace K]
  [TopologicalSpace E] [SecondCountableTopology E] [RegularSpace E] [MeasurableSpace E]
  [BorelSpace E]

lemma measurable_coeFn : Measurable (fun f : C(K, E) => (⇑f : K → E)) :=
  measurable_pi_iff.2 fun x => ContinuousMap.measurable_eval x

lemma comap_coeFn_pi :
    MeasurableSpace.comap (fun f : C(K, E) => (⇑f : K → E)) MeasurableSpace.pi =
      (ContinuousMap.measurableSpace : MeasurableSpace C(K, E)) := by
  rw [show (ContinuousMap.measurableSpace : MeasurableSpace C(K, E)) = borel C(K, E) from rfl,
    ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  congr 1; ext1 x
  rw [MeasurableSpace.comap_comp, BorelSpace.measurable_eq (α := E)]
  rfl

/-- **(G2)**, T1.9: two finite measures on `C(K, E)` with the same finite-dimensional laws are
equal. -/
theorem ext_of_fdd {μ ν : Measure C(K, E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ I : Finset K, μ.map (fun f : C(K, E) => fun t : I => f t) =
      ν.map (fun f : C(K, E) => fun t : I => f t)) : μ = ν := by
  have hc := measurable_coeFn (K := K) (E := E)
  have hmap : μ.map (fun f : C(K, E) => (⇑f : K → E)) = ν.map (fun f : C(K, E) => (⇑f : K → E)) := by
    have hμ : IsProjectiveLimit (μ.map (fun f : C(K, E) => (⇑f : K → E)))
        (fun I : Finset K => μ.map (fun f : C(K, E) => fun t : I => f t)) := by
      intro I
      rw [Measure.map_map (Finset.measurable_restrict _) hc]; rfl
    have hν : IsProjectiveLimit (ν.map (fun f : C(K, E) => (⇑f : K → E)))
        (fun I : Finset K => μ.map (fun f : C(K, E) => fun t : I => f t)) := by
      intro I
      rw [Measure.map_map (Finset.measurable_restrict _) hc]
      change _ = μ.map (fun f : C(K, E) => fun t : I => f t)
      rw [h I]; rfl
    have : ∀ I : Finset K, IsFiniteMeasure (μ.map (fun f : C(K, E) => fun t : I => f t)) :=
      fun I => inferInstance
    exact hμ.unique hν
  ext s hs
  have hs' : MeasurableSet[MeasurableSpace.comap (fun f : C(K, E) => (⇑f : K → E))
      MeasurableSpace.pi] s := by rw [comap_coeFn_pi]; exact hs
  obtain ⟨t, ht, rfl⟩ := hs'
  rw [← Measure.map_apply hc ht, ← Measure.map_apply hc ht, hmap]

end fdd

/-! ## (G4) k-fold independence for disjoint coordinate blocks of `mu p` -/

/-- Product formula for events depending on pairwise disjoint finite coordinate sets. -/
theorem measure_biInter_depOn (p : unitInterval) {ι : Type*} (T : ι → Finset ℤ)
    (hT : Pairwise fun i j => Disjoint (T i) (T j)) (A : ι → Set Seq)
    (hA : ∀ i, IS.DepOn (T i) (A i)) (S : Finset ι) :
    mu p (⋂ i ∈ S, A i) = ∏ i ∈ S, mu p (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S haS ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert haS, ← ih]
    refine IS.indep_inter p (T := S.biUnion T) ?_ (hA a) ?_
    · rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hT (fun h => haS (h ▸ hj))
    · intro X X' hXX'
      simp only [Set.mem_iInter]
      refine forall_congr' fun j => forall_congr' fun hj => hA j X X' fun k hk => ?_
      exact hXX' k (Finset.mem_biUnion.2 ⟨j, hj, hk⟩)

/-- **(G4)**, S3(ii): functions of pairwise disjoint finite coordinate blocks are independent
under `mu p`. -/
theorem iIndepFun_of_depOn (p : unitInterval) {ι : Type*} {β : ι → Type*}
    [m : ∀ i, MeasurableSpace (β i)] (T : ι → Finset ℤ)
    (hT : Pairwise fun i j => Disjoint (T i) (T j)) (g : ∀ i, Seq → β i)
    (hg : ∀ i (X X' : Seq), (∀ k ∈ T i, X k = X' k) → g i X = g i X') :
    iIndepFun g (mu p) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  refine measure_biInter_depOn p T hT (fun i => g i ⁻¹' sets i) (fun i X X' h => ?_) S
  simp only [Set.mem_preimage, hg i X X' h]

/-! ## (G1) tightness criterion in `C(X, E)` (T1.3) -/

section tight

variable {X E : Type*} [PseudoMetricSpace X] [CompactSpace X] [NormedAddCommGroup E]
  [ProperSpace E]

/-- **(G1)**: a family of measures on `C(X, E)` with uniformly small mass outside sup-norm balls
and with a uniform modulus-of-continuity estimate is tight. -/
theorem isTightMeasureSet_of_modulus {ι : Type*} (ν : ι → Measure C(X, E))
    (hbd : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, ∀ i, ν i {f | M < ‖f‖} ≤ ε)
    (hmod : ∀ η : ℝ, 0 < η → ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ i, ν i {f | ∃ s t, dist s t < δ ∧ η < dist (f s) (f t)} ≤ ε) :
    IsTightMeasureSet (Set.range ν) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨M, hM⟩ := hbd (ε / 2) hε2
  obtain ⟨ε', hε'pos, hε'sum⟩ := ENNReal.exists_pos_sum_of_countable hε2.ne' ℕ
  have hδ : ∀ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ i, ν i {f | ∃ s t, dist s t < δ ∧
      1 / ((m : ℝ) + 1) < dist (f s) (f t)} ≤ ε' m :=
    fun m => hmod _ (by positivity) _ (by exact_mod_cast hε'pos m)
  choose δ hδpos hδν using hδ
  let K : Set C(X, E) := {f | ‖f‖ ≤ M} ∩
    ⋂ m : ℕ, {f | ∀ s t, dist s t < δ m → dist (f s) (f t) ≤ 1 / ((m : ℝ) + 1)}
  have hKcl : IsClosed K := by
    refine (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun m => ?_)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  refine ⟨K, ?_, ?_⟩
  · -- compactness by Arzelà-Ascoli
    let Φ := ContinuousMap.isometryEquivBoundedOfCompact X E
    have hA : IsCompact (Φ '' K) := by
      refine BoundedContinuousFunction.arzela_ascoli₂ (Metric.closedBall 0 M)
        (isCompact_closedBall 0 M) _ ?_ ?_ ?_
      · exact (Φ.toHomeomorph.isClosed_image).2 hKcl
      · rintro _ x ⟨g, hg, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (g.norm_coe_le_norm x).trans hg.1
      · intro x
        rw [Metric.equicontinuousAt_iff_right]
        intro e he
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt he
        filter_upwards [Metric.ball_mem_nhds x (hδpos m)] with y hy
        rintro ⟨_, g, hg, rfl⟩
        have := Set.mem_iInter.1 hg.2 m x y (by rw [dist_comm]; exact hy)
        exact this.trans_lt hm
    exact (Φ.toHomeomorph.isCompact_image).1 hA
  · rintro _ ⟨i, rfl⟩
    have hsub : Kᶜ ⊆ {f | M < ‖f‖} ∪ ⋃ m : ℕ, {f | ∃ s t, dist s t < δ m ∧
        1 / ((m : ℝ) + 1) < dist (f s) (f t)} := by
      intro f hf
      simp only [K, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        not_and_or, not_le, not_forall] at hf
      rcases hf with hf | ⟨m, s, t, hst, hlt⟩
      · exact Or.inl hf
      · exact Or.inr (Set.mem_iUnion.2 ⟨m, s, t, hst, hlt⟩)
    calc ν i Kᶜ ≤ ν i ({f | M < ‖f‖} ∪ ⋃ m : ℕ, {f | ∃ s t, dist s t < δ m ∧
          1 / ((m : ℝ) + 1) < dist (f s) (f t)}) := measure_mono hsub
      _ ≤ ε / 2 + ε / 2 := by
          refine (measure_union_le _ _).trans (add_le_add (hM i) ?_)
          refine (measure_iUnion_le _).trans ?_
          exact (ENNReal.tsum_le_tsum fun m => hδν m i).trans hε'sum.le
      _ = ε := ENNReal.add_halves ε

/-- **(G1)**, random-element form: tightness of the laws of `R i`. -/
theorem isTightMeasureSet_map_of_modulus {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    (μ : Measure Ω) (R : ι → Ω → C(X, E)) (hR : ∀ i, Measurable (R i))
    (hbd : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, ∀ i, μ {ω | M < ‖R i ω‖} ≤ ε)
    (hmod : ∀ η : ℝ, 0 < η → ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ i, μ {ω | ∃ s t, dist s t < δ ∧ η < dist (R i ω s) (R i ω t)} ≤ ε) :
    IsTightMeasureSet (Set.range fun i => μ.map (R i)) := by
  refine isTightMeasureSet_of_modulus (fun i => μ.map (R i)) (fun ε hε => ?_)
    (fun η hη ε hε => ?_)
  · obtain ⟨M, hM⟩ := hbd ε hε
    refine ⟨M, fun i => ?_⟩
    rw [Measure.map_apply (hR i) (isOpen_lt continuous_const continuous_norm).measurableSet]
    exact hM i
  · obtain ⟨δ, hδ, h⟩ := hmod η hη ε hε
    refine ⟨δ, hδ, fun i => ?_⟩
    have hopen : IsOpen {f : C(X, E) | ∃ s t, dist s t < δ ∧ η < dist (f s) (f t)} := by
      have : {f : C(X, E) | ∃ s t, dist s t < δ ∧ η < dist (f s) (f t)} =
          ⋃ s, ⋃ t, ⋃ (_ : dist s t < δ), {f | η < dist (f s) (f t)} := by
        ext; simp
      rw [this]
      exact isOpen_iUnion fun s => isOpen_iUnion fun t => isOpen_iUnion fun _ =>
        isOpen_lt continuous_const (by fun_prop)
    rw [Measure.map_apply (hR i) hopen.measurableSet]
    exact h i

end tight

/-! ## T1.0a: measurability of the rescaled path -/

/-- The path space `𝒞 = C([-T,T], ℝ²)`. -/
abbrev PathSp (T : ℝ) := C(Set.Icc (-T) T, ℝ × ℝ)

lemma measurable_walk_Y (g : Sym → ℤ) (j : ℤ) :
    Measurable fun X : Seq => ((walk (fun k => g (Y X k)) j : ℤ) : ℝ) := by
  have hm : ∀ k : ℤ, Measurable fun X : Seq => ((g (Y X k) : ℤ) : ℝ) := fun k =>
    (measurable_of_countable (fun t : Sym => ((g t : ℤ) : ℝ))).comp (Var.measurable_Y k)
  unfold walk
  split_ifs
  · push_cast
    exact Finset.measurable_sum _ fun k _ => hm k
  · push_cast
    exact (Finset.measurable_sum _ fun k _ => hm k).neg

lemma measurable_Aint (j : ℤ) : Measurable fun X : Seq => Aint X j :=
  (measurable_walk_Y (fun s => s.disc) j).prodMk (measurable_walk_Y (fun s => s.cnt) j)

lemma measurable_interpSum (L : ℕ) (t : ℝ) :
    Measurable fun X : Seq => interpSum (Aint X) L t := by
  unfold interpSum
  have hA := measurable_Aint
  refine ((measurable_Aint 0).add ?_).sub ?_
  · exact Finset.measurable_sum _ fun k _ =>
      (((hA ((k : ℤ) + 1)).sub (hA (k : ℤ))).const_smul (clamp01 (t - k)) :)
  · exact Finset.measurable_sum _ fun k _ =>
      (((hA (-(k : ℤ))).sub (hA (-(k : ℤ) - 1))).const_smul (clamp01 (-t - k)) :)

/-- **T1.0a**: `X ↦ rescaledPath X ε T` is measurable. -/
theorem measurable_rescaledPath (ε T : ℝ) : Measurable fun X : Seq => rescaledPath X ε T := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  exact (measurable_interpSum _ _).const_smul ε

/-- **T1.0a**, first conjunct of `brownianlimit`. -/
theorem aestronglyMeasurable_F_rescaledPath (p : unitInterval) (T : ℝ)
    (F : BoundedContinuousFunction (PathSp T) ℝ) (ε : ℝ) :
    AEStronglyMeasurable (fun X => F (rescaledPath X ε T)) (mu p) :=
  (F.continuous.measurable.comp (measurable_rescaledPath ε T)).aestronglyMeasurable

/-! ## (G6) T1.0b: `bmLimitPath` is a.e.-measurable -/

section bm

variable {Ω' : Type*} [MeasurableSpace Ω']

open scoped Classical in
/-- The raw (not necessarily continuous) limit path. -/
def bmRaw (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (α T : ℝ) (ω : Ω') (t : Set.Icc (-T) T) : ℝ × ℝ :=
  if 0 ≤ (t : ℝ) then (B 0 (Real.toNNReal (α * t)) ω, B 1 (Real.toNNReal t) ω)
  else (B 2 (Real.toNNReal (α * -t)) ω, B 3 (Real.toNNReal (-t)) ω)

lemma bmRaw_continuous (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (α T : ℝ) (ω : Ω')
    (hc : ∀ i, Continuous (B i · ω)) (h0 : ∀ i, B i 0 ω = 0) :
    Continuous (bmRaw B α T ω) := by
  unfold bmRaw
  refine Continuous.if_le ?_ ?_ continuous_const continuous_subtype_val ?_
  · exact ((hc 0).comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_subtype_val))).prodMk
      ((hc 1).comp (continuous_real_toNNReal.comp continuous_subtype_val))
  · exact ((hc 2).comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_subtype_val.neg))).prodMk
      ((hc 3).comp (continuous_real_toNNReal.comp continuous_subtype_val.neg))
  · intro t ht
    rw [← ht]
    simp [h0]

open scoped Classical in
lemma bmLimitPath_eq_bmRaw (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (α T : ℝ) (ω : Ω')
    (h : Continuous (bmRaw B α T ω)) (t : Set.Icc (-T) T) :
    bmLimitPath B α T ω t = bmRaw B α T ω t := by
  show (if h : Continuous (bmRaw B α T ω) then (⟨bmRaw B α T ω, h⟩ : PathSp T) else 0) t = _
  rw [dif_pos h]
  rfl

lemma ae_bmRaw_continuous (P' : Measure Ω') (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (α T : ℝ) :
    ∀ᵐ ω ∂P', Continuous (bmRaw B α T ω) := by
  have hc : ∀ᵐ ω ∂P', ∀ i, Continuous (B i · ω) := ae_all_iff.2 fun i => (hB i).cont
  have h0 : ∀ᵐ ω ∂P', ∀ i, B i 0 ω = 0 :=
    ae_all_iff.2 fun i => (hB i).eval_zero_ae_eq_zero
  filter_upwards [hc, h0] with ω hcω h0ω
  exact bmRaw_continuous B α T ω hcω h0ω

/-- **(G6)**, T1.0b: `bmLimitPath` is a.e.-measurable. -/
theorem aemeasurable_bmLimitPath (P' : Measure Ω') (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (α T : ℝ) :
    AEMeasurable (bmLimitPath B α T) P' := by
  have hae := ae_bmRaw_continuous P' B hB α T
  have hN : NullMeasurable (bmLimitPath B α T) P' := by
    refine (ContinuousMap.measurable_iff_eval (Z := NullMeasurableSpace Ω' P')
      (g := bmLimitPath B α T)).2 fun t => ?_
    have hraw : AEMeasurable (fun ω => bmRaw B α T ω t) P' := by
      unfold bmRaw
      split_ifs
      · exact ((hB 0).aemeasurable _).prodMk ((hB 1).aemeasurable _)
      · exact ((hB 2).aemeasurable _).prodMk ((hB 3).aemeasurable _)
    exact (hraw.nullMeasurable.congr
      (hae.mono fun ω h => (bmLimitPath_eq_bmRaw B α T ω h t).symm) :)
  exact hN.aemeasurable

end bm

/-! ## T1.10: assembly (unique cluster point) -/

/-- Restriction of a path to a finite set of times. -/
def resI {T : ℝ} (I : Finset (Set.Icc (-T) T)) (f : PathSp T) : I → ℝ × ℝ := fun t => f t

lemma continuous_resI {T : ℝ} (I : Finset (Set.Icc (-T) T)) : Continuous (resI I) :=
  continuous_pi fun t => continuous_eval_const _

/-- The law of `rescaledPath · ε T` under `mu p`. -/
def lawR (p : unitInterval) (ε T : ℝ) : ProbabilityMeasure (PathSp T) :=
  ⟨(mu p).map (fun X => rescaledPath X ε T),
    inferInstance⟩

/-- The law of `bmLimitPath B α T` under `P'`. -/
def lawB {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P') (α T : ℝ) :
    ProbabilityMeasure (PathSp T) :=
  ⟨P'.map (bmLimitPath B α T), inferInstance⟩

/-! ## Hypotheses supplied by other files (to be discharged in the final assembly) -/

/-- The statement of **L12** `wordlength` (as a hypothesis). -/
def L12Stmt (p : unitInterval) : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ a : ℝ, 0 < a → ∀ n : ℕ, 1 ≤ n →
    mu p {X | ∃ i ∈ Finset.Icc 1 n, a * Real.sqrt n < ((window X 1 i).length : ℝ)} ≤
      ENNReal.ofReal (C₁ * Real.exp (-C₂ * a))

/-- The statement of **L1** `pchivariance` (as a hypothesis). -/
def L1Stmt (p : unitInterval) : Prop :=
  ((p : ℝ) ≤ 1 / 2 → chi p = 2 ∧
      Tendsto (fun n : ℕ => varD p n / n) atTop (𝓝 (1 - 2 * p))) ∧
    (1 / 2 ≤ (p : ℝ) → chi p = 1 / p ∧ Tendsto (fun n : ℕ => varD p n / n) atTop (𝓝 0))

/-! ## T1.1: increments are bounded by reduced-word lengths (S4) -/

lemma walk_add_sub (f : ℤ → ℤ) (a : ℤ) (m : ℕ) :
    walk f (a + m) - walk f a = ∑ k ∈ Finset.Ioc a (a + m), f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Sheffield.walk_sub_walk f (a + 1 + m)
    rw [show a + 1 + (m : ℤ) - 1 = a + m by ring] at h
    have e : Finset.Ioc a (a + ((m + 1 : ℕ) : ℤ)) =
        insert (a + 1 + m) (Finset.Ioc a (a + m)) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; push_cast; omega
    have hn : (a + 1 + (m : ℤ)) ∉ Finset.Ioc a (a + m) := by simp
    rw [e, Finset.sum_insert hn, ← ih, show a + ((m + 1 : ℕ) : ℤ) = a + 1 + m by push_cast; ring]
    linarith

lemma abs_cntW_le (w : List Sym) : |cntW w| ≤ w.length := by
  induction w with
  | nil => simp [cntW]
  | cons s w ih =>
    have hs : |s.cnt| ≤ 1 := by
      rcases s with (_ | _) | (_ | _) | _ <;> simp [Sym.cnt]
    simp only [cntW, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    push_cast
    exact (abs_add_le _ _).trans (by linarith)

lemma abs_cntW_toWord_le (r : Reduced) : |cntW r.toWord| ≤ r.length := by
  have := abs_cntW_le r.toWord
  have e : r.toWord.length = r.length := by simp [Reduced.toWord, Reduced.length]
  rw [e] at this; exact this

lemma Dwalk_add_sub {X : Seq} (hX : VC.NF X) (a : ℤ) (m : ℕ) :
    Dwalk X (a + m) - Dwalk X a = disSeg X (a + 1) (a + m) := by
  have h := VC.disSeg_eq_dsum hX (a + 1) m
  rw [show a + 1 + (m : ℤ) - 1 = a + m by ring] at h
  rw [h]
  unfold Dwalk VC.dsum
  rw [walk_add_sub, Sheffield.Proved.sum_Ioc_eq, VC.list_sum_range]

lemma Cwalk_add_sub (X : Seq) (a : ℤ) (m : ℕ) :
    Cwalk X (a + m) - Cwalk X a = cntW (window X (a + 1) (a + m)).toWord := by
  unfold Cwalk window
  rw [walk_add_sub, Sheffield.Proved.sum_Ioc_eq, Sheffield.Proved.cntW_reduce,
    Sheffield.Proved.segment_eq_segN, show (a + m - (a + 1) + 1).toNat = m by omega,
    Sheffield.Proved.cntW_segN]
  congr 1
  apply List.map_congr_left
  intro i _
  exact Var.cnt_Y X _

/-- **T1.1** (S4): `‖A_{a+m} - A_a‖ ≤ |X(a+1, a+m)|` when `Y` has no unresolved `F`. -/
theorem norm_Aint_sub_le {X : Seq} (hX : VC.NF X) (a : ℤ) (m : ℕ) :
    ‖Aint X (a + m) - Aint X a‖ ≤ (window X (a + 1) (a + m)).length := by
  have hD := Dwalk_add_sub hX a m
  have hC := Cwalk_add_sub X a m
  have h1 : |((Dwalk X (a + m) : ℝ) - Dwalk X a)| ≤ (window X (a + 1) (a + m)).length := by
    rw [← Int.cast_sub, hD]; exact_mod_cast Var.abs_disSeg_le X _ _
  have h2 : |((Cwalk X (a + m) : ℝ) - Cwalk X a)| ≤ (window X (a + 1) (a + m)).length := by
    rw [← Int.cast_sub, hC]; exact_mod_cast abs_cntW_toWord_le _
  simp only [Aint, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  exact max_le h1 h2

lemma norm_Aint_succ_sub_le (X : Seq) (j : ℤ) : ‖Aint X (j + 1) - Aint X j‖ ≤ 1 := by
  have hD := Sheffield.walk_sub_walk (fun k => (Y X k).disc) (j + 1)
  have hC := Sheffield.walk_sub_walk (fun k => (Y X k).cnt) (j + 1)
  rw [add_sub_cancel_right] at hD hC
  have h1 : |((Dwalk X (j + 1) : ℝ) - Dwalk X j)| ≤ 1 := by
    rw [← Int.cast_sub]; unfold Dwalk; rw [hD]
    show |(((Y X (j + 1)).disc : ℤ) : ℝ)| ≤ 1
    generalize Y X (j + 1) = s
    rcases s with (_ | _) | (_ | _) | _ <;> simp [Sym.disc]
  have h2 : |((Cwalk X (j + 1) : ℝ) - Cwalk X j)| ≤ 1 := by
    rw [← Int.cast_sub]; unfold Cwalk; rw [hC]
    show |(((Y X (j + 1)).cnt : ℤ) : ℝ)| ≤ 1
    generalize Y X (j + 1) = s
    rcases s with (_ | _) | (_ | _) | _ <;> simp [Sym.cnt]
  simp only [Aint, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  exact max_le h1 h2

lemma osc_of_window {X : Seq} (hX : VC.NF X) (b : ℤ) (n : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ i ∈ Finset.Icc 1 n, ((window X (b + 1) (b + i)).length : ℝ) ≤ c)
    {j : ℤ} (hj1 : b ≤ j) (hj2 : j ≤ b + n) : ‖Aint X j - Aint X b‖ ≤ c := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = b + i := ⟨(j - b).toNat, by omega⟩
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; simp [hc]
  · exact (norm_Aint_sub_le hX b i).trans (hw i (Finset.mem_Icc.2 ⟨h, by omega⟩))

/-! ## Piecewise-linear interpolation bounds -/

lemma norm_linInterp_sub_le (a : ℤ → ℝ × ℝ) (u : ℝ) (z : ℝ × ℝ) {D : ℝ}
    (h0 : ‖a ⌊u⌋ - z‖ ≤ D) (h1 : ‖a (⌊u⌋ + 1) - z‖ ≤ D) : ‖linInterp a u - z‖ ≤ D := by
  have hf0 := Int.fract_nonneg u
  have hf1 := Int.fract_lt_one u
  have e : linInterp a u - z =
      (1 - Int.fract u) • (a ⌊u⌋ - z) + Int.fract u • (a (⌊u⌋ + 1) - z) := by
    unfold linInterp; module
  rw [e]
  calc _ ≤ ‖(1 - Int.fract u) • (a ⌊u⌋ - z)‖ + ‖Int.fract u • (a (⌊u⌋ + 1) - z)‖ :=
        norm_add_le _ _
    _ = (1 - Int.fract u) * ‖a ⌊u⌋ - z‖ + Int.fract u * ‖a (⌊u⌋ + 1) - z‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hf0]
    _ ≤ (1 - Int.fract u) * D + Int.fract u * D :=
        add_le_add (mul_le_mul_of_nonneg_left h0 (by linarith)) (mul_le_mul_of_nonneg_left h1 hf0)
    _ = D := by ring

lemma norm_linInterp_sub_le_of_step (a : ℤ → ℝ × ℝ) (ha : ∀ j, ‖a (j + 1) - a j‖ ≤ 1)
    {u v : ℝ} (hvu : v ≤ u) (huv : u - v ≤ 1) :
    ‖linInterp a u - linInterp a v‖ ≤ u - v := by
  have h1 : ⌊v⌋ ≤ ⌊u⌋ := Int.floor_mono hvu
  have h2 : ⌊u⌋ < ⌊v⌋ + 2 := by
    rw [Int.floor_lt]; push_cast; linarith [Int.lt_floor_add_one v]
  have hfu : Int.fract u = u - ⌊u⌋ := rfl
  have hfv : Int.fract v = v - ⌊v⌋ := rfl
  rcases (show ⌊u⌋ = ⌊v⌋ ∨ ⌊u⌋ = ⌊v⌋ + 1 by omega) with h | h
  · have e : linInterp a u - linInterp a v = (u - v) • (a (⌊v⌋ + 1) - a ⌊v⌋) := by
      unfold linInterp; rw [h, hfu, hfv, h]; module
    rw [e, norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [ha ⌊v⌋, norm_nonneg (a (⌊v⌋ + 1) - a ⌊v⌋)]
  · have e : linInterp a u - linInterp a v = Int.fract u • (a (⌊v⌋ + 1 + 1) - a (⌊v⌋ + 1)) +
        (1 - Int.fract v) • (a (⌊v⌋ + 1) - a ⌊v⌋) := by
      unfold linInterp; rw [h]; module
    have hf0 := Int.fract_nonneg u
    have hg0 : 0 ≤ 1 - Int.fract v := by linarith [Int.fract_lt_one v]
    rw [e]
    calc _ ≤ ‖Int.fract u • (a (⌊v⌋ + 1 + 1) - a (⌊v⌋ + 1))‖ +
          ‖(1 - Int.fract v) • (a (⌊v⌋ + 1) - a ⌊v⌋)‖ := norm_add_le _ _
      _ = Int.fract u * ‖a (⌊v⌋ + 1 + 1) - a (⌊v⌋ + 1)‖ +
          (1 - Int.fract v) * ‖a (⌊v⌋ + 1) - a ⌊v⌋‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hf0, Real.norm_of_nonneg hg0]
      _ ≤ Int.fract u * 1 + (1 - Int.fract v) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (ha _) hf0) (mul_le_mul_of_nonneg_left (ha _) hg0)
      _ = u - v := by rw [hfu, hfv, h]; push_cast; ring

/-! ## T1.2: sup-norm and modulus-of-continuity bounds for the rescaled path -/

/-- The integer horizon `N = ⌈T/ε²⌉ + 1`. -/
def hor (ε T : ℝ) : ℕ := ⌈T / ε ^ 2⌉₊ + 1

lemma rescaledPath_eq (X : Seq) {ε T : ℝ} (hε : 0 < ε) (t : Set.Icc (-T) T) :
    rescaledPath X ε T t = ε • linInterp (Aint X) ((t : ℝ) / ε ^ 2) :=
  Sheffield.rescaledPath_apply X hε.ne' t

lemma abs_div_le_hor {ε T : ℝ} (hε : 0 < ε) (t : Set.Icc (-T) T) :
    |(t : ℝ) / ε ^ 2| ≤ (hor ε T : ℝ) - 1 := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have h1 : |(t : ℝ)| ≤ T := abs_le.2 ⟨t.2.1, t.2.2⟩
  rw [abs_div, abs_of_pos hε2, hor]
  push_cast
  have := Nat.le_ceil (T / ε ^ 2)
  have : |(t : ℝ)| / ε ^ 2 ≤ T / ε ^ 2 := by gcongr
  linarith

/-- Sup-norm bound (deterministic part of T1.2). -/
theorem norm_rescaledPath_le {X : Seq} (hX : VC.NF X) {ε T : ℝ} (hε : 0 < ε) {c : ℝ}
    (hc : 0 ≤ c)
    (hw : ∀ i ∈ Finset.Icc 1 (2 * hor ε T), ((window X (-(hor ε T : ℤ) + 1)
      (-(hor ε T : ℤ) + i)).length : ℝ) ≤ c) :
    ‖rescaledPath X ε T‖ ≤ 2 * c * ε := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  set N := hor ε T
  have hosc : ∀ j : ℤ, -(N : ℤ) ≤ j → j ≤ N → ‖Aint X j - Aint X (-(N : ℤ))‖ ≤ c := by
    intro j h1 h2
    exact osc_of_window hX (-(N : ℤ)) (2 * N) hc hw h1 (by push_cast; omega)
  set u := (t : ℝ) / ε ^ 2
  have hu := abs_div_le_hor hε t
  rw [abs_le] at hu
  have hfl1 : -(N : ℤ) ≤ ⌊u⌋ := by
    rw [Int.le_floor]; push_cast; linarith
  have hfl2 : ⌊u⌋ + 1 ≤ N := by
    have : ⌊u⌋ ≤ (N : ℤ) - 1 := by
      rw [Int.floor_le_iff]; push_cast; linarith
    omega
  have hL := norm_linInterp_sub_le (Aint X) u (Aint X (-(N : ℤ)))
    (hosc _ hfl1 (by omega)) (hosc _ (by omega) hfl2)
  have h0 : ‖Aint X 0 - Aint X (-(N : ℤ))‖ ≤ c := hosc 0 (by omega) (by omega)
  have hA0 : Aint X 0 = 0 := by
    obtain ⟨h1, h2⟩ := Sheffield.Cwalk_zero_Dwalk_zero X
    simp [Aint, h1, h2]
  rw [hA0, zero_sub, norm_neg] at h0
  rw [rescaledPath_eq X hε t, norm_smul, Real.norm_of_nonneg hε.le]
  have : ‖linInterp (Aint X) u‖ ≤ 2 * c := by
    calc ‖linInterp (Aint X) u‖ = ‖(linInterp (Aint X) u - Aint X (-(N : ℤ))) +
        Aint X (-(N : ℤ))‖ := by rw [sub_add_cancel]
      _ ≤ c + c := (norm_add_le _ _).trans (add_le_add hL h0)
      _ = 2 * c := by ring
  nlinarith

/-- Modulus bound when `δ ≤ ε²` (deterministic: the path has slope `≤ 1/ε`). -/
theorem dist_rescaledPath_le_slope (X : Seq) {ε T : ℝ} (hε : 0 < ε) (s t : Set.Icc (-T) T)
    (hst : dist s t ≤ ε ^ 2) :
    dist (rescaledPath X ε T s) (rescaledPath X ε T t) ≤ dist s t / ε := by
  wlog h : (t : ℝ) ≤ s generalizing s t
  · rw [dist_comm, dist_comm s t]
    exact this t s (by rwa [dist_comm]) (by linarith)
  have hε2 : 0 < ε ^ 2 := by positivity
  have hd : dist s t = (s : ℝ) - t := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
  rw [dist_eq_norm, rescaledPath_eq X hε, rescaledPath_eq X hε, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hε.le]
  have h1 : (t : ℝ) / ε ^ 2 ≤ (s : ℝ) / ε ^ 2 := by gcongr
  have h2 : (s : ℝ) / ε ^ 2 - (t : ℝ) / ε ^ 2 ≤ 1 := by
    rw [← sub_div, div_le_one hε2]; linarith
  have := norm_linInterp_sub_le_of_step (Aint X) (norm_Aint_succ_sub_le X) h1 h2
  calc ε * ‖linInterp (Aint X) (s / ε ^ 2) - linInterp (Aint X) (t / ε ^ 2)‖
      ≤ ε * ((s : ℝ) / ε ^ 2 - (t : ℝ) / ε ^ 2) := by gcongr
    _ = dist s t / ε := by rw [hd]; field_simp

/-- Block length `m = ⌈δ/ε²⌉ + 2`. -/
def blk (ε δ : ℝ) : ℕ := ⌈δ / ε ^ 2⌉₊ + 2

/-- Modulus bound via blocks (deterministic part of T1.2). -/
theorem dist_rescaledPath_le_block {X : Seq} (hX : VC.NF X) {ε T δ : ℝ} (hε : 0 < ε)
    {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ k ∈ Finset.range (2 * hor ε T / blk ε δ + 1), ∀ i ∈ Finset.Icc 1 (2 * blk ε δ),
      ((window X (-(hor ε T : ℤ) + k * blk ε δ + 1)
        (-(hor ε T : ℤ) + k * blk ε δ + i)).length : ℝ) ≤ c)
    (s t : Set.Icc (-T) T) (hst : dist s t < δ) :
    dist (rescaledPath X ε T s) (rescaledPath X ε T t) ≤ 2 * c * ε := by
  wlog h : (t : ℝ) ≤ s generalizing s t
  · rw [dist_comm]
    exact this t s (by rwa [dist_comm]) (by linarith)
  have hε2 : 0 < ε ^ 2 := by positivity
  set N := hor ε T
  set m := blk ε δ
  have hm : 0 < m := by simp [m, blk]
  have hd : dist s t = (s : ℝ) - t := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
  set u := (s : ℝ) / ε ^ 2
  set v := (t : ℝ) / ε ^ 2
  have hvu : v ≤ u := by simp only [u, v]; gcongr
  have huv : u - v < δ / ε ^ 2 := by
    simp only [u, v]; rw [← sub_div]; gcongr; linarith
  have hv := abs_div_le_hor hε t
  have hu := abs_div_le_hor hε s
  rw [abs_le] at hv hu
  set n := ⌊v⌋
  have hn1 : -(N : ℤ) ≤ n := by rw [Int.le_floor]; push_cast; linarith
  have hn2 : n ≤ N := by
    have : n ≤ (N : ℤ) - 1 := by rw [Int.floor_le_iff]; push_cast; linarith
    omega
  set r := (n + N).toNat
  set k := r / m
  have hr : (r : ℤ) = n + N := by simp only [r]; omega
  have hk1 : k * m ≤ r := Nat.div_mul_le_self r m
  have hk2 : r < k * m + m := by
    have := Nat.lt_div_mul_add (a := r) hm; simpa [k] using this
  have hkK : k ∈ Finset.range (2 * N / m + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (by omega)
  set b : ℤ := -(N : ℤ) + k * m
  have hb1 : b ≤ n := by simp only [b]; push_cast at hk1 ⊢; omega
  have hb2 : n < b + m := by simp only [b]; push_cast at hk2 ⊢; omega
  have hfu1 : n ≤ ⌊u⌋ := Int.floor_mono hvu
  have hfu2 : ⌊u⌋ + 1 < n + m := by
    have : ⌊u⌋ < n + 1 + (⌈δ / ε ^ 2⌉₊ : ℤ) := by
      rw [Int.floor_lt]; push_cast
      linarith [Int.lt_floor_add_one v, Nat.le_ceil (δ / ε ^ 2)]
    simp only [m, blk]; push_cast; omega
  have hosc : ∀ j : ℤ, b ≤ j → j ≤ b + (2 * m : ℕ) → ‖Aint X j - Aint X b‖ ≤ c :=
    fun j h1 h2 => osc_of_window hX b (2 * m) hc (hw k hkK) h1 h2
  have hLu := norm_linInterp_sub_le (Aint X) u (Aint X b)
    (hosc _ (by omega) (by push_cast; omega)) (hosc _ (by omega) (by push_cast; omega))
  have hLv := norm_linInterp_sub_le (Aint X) v (Aint X b)
    (hosc _ (by omega) (by push_cast; omega)) (hosc _ (by omega) (by push_cast; omega))
  rw [dist_eq_norm, rescaledPath_eq X hε, rescaledPath_eq X hε, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hε.le]
  have : ‖linInterp (Aint X) u - linInterp (Aint X) v‖ ≤ 2 * c := by
    calc _ = ‖(linInterp (Aint X) u - Aint X b) - (linInterp (Aint X) v - Aint X b)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ c + c := (norm_sub_le _ _).trans (add_le_add hLu hLv)
      _ = 2 * c := by ring
  nlinarith

/-! ## T1.2: probabilistic bounds from L12 -/

lemma measure_le_of_NF (p : unitInterval) {A B : Set Seq}
    (h : ∀ X, VC.NF X → X ∈ A → X ∈ B) : mu p A ≤ mu p B := by
  calc mu p A ≤ mu p (B ∪ {X | ¬ VC.NF X}) := measure_mono fun X hX => by
        by_cases hN : VC.NF X
        · exact Or.inl (h X hN hX)
        · exact Or.inr hN
    _ ≤ mu p B + mu p {X | ¬ VC.NF X} := measure_union_le _ _
    _ = mu p B := by rw [ae_iff.1 (VC.ae_NF p), add_zero]

/-- L12 transported to an arbitrary base point by stationarity. -/
lemma window_tail (p : unitInterval) {C₁ C₂ : ℝ}
    (hL : ∀ a : ℝ, 0 < a → ∀ n : ℕ, 1 ≤ n →
      mu p {X | ∃ i ∈ Finset.Icc 1 n, a * Real.sqrt n < ((window X 1 i).length : ℝ)} ≤
        ENNReal.ofReal (C₁ * Real.exp (-C₂ * a)))
    {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) (b : ℤ) :
    mu p {X | ∃ i ∈ Finset.Icc 1 n, c < ((window X (b + 1) (b + i)).length : ℝ)} ≤
      ENNReal.ofReal (C₁ * Real.exp (-C₂ * (c / Real.sqrt n))) := by
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have e : {X | ∃ i ∈ Finset.Icc 1 n, c < ((window X (b + 1) (b + i)).length : ℝ)} =
      VC.shiftBy b ⁻¹' {X | ∃ i ∈ Finset.Icc 1 n,
        c / Real.sqrt n * Real.sqrt n < ((window X 1 i).length : ℝ)} := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_preimage, VC.window_shiftBy, div_mul_cancel₀ c hsn.ne']
    refine exists_congr fun i => and_congr_right fun _ => ?_
    rw [add_comm (1 : ℤ) b, add_comm (i : ℤ) b]
  rw [e]
  refine (Measure.le_map_apply (VC.mp_shiftBy p b).measurable.aemeasurable _).trans ?_
  rw [(VC.mp_shiftBy p b).map_eq]
  exact hL _ (div_pos hc hsn) n hn

lemma hor_sq_le {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) : (hor ε T : ℝ) * ε ^ 2 ≤ T + 2 * ε ^ 2 := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have h := Nat.ceil_lt_add_one (div_nonneg hT hε2.le)
  have : (hor ε T : ℝ) ≤ T / ε ^ 2 + 2 := by simp only [hor]; push_cast; linarith
  calc (hor ε T : ℝ) * ε ^ 2 ≤ (T / ε ^ 2 + 2) * ε ^ 2 := by gcongr
    _ = T + 2 * ε ^ 2 := by field_simp

/-- **T1.2, sup-norm part**: uniform tail bound for `‖f_ε‖`. -/
theorem T1_supBound (p : unitInterval) (T : ℝ) (hT : 0 < T) (hL12 : L12Stmt p) :
    ∀ ε' : ℝ≥0∞, 0 < ε' → ∃ M : ℝ, ∀ ε : Set.Ioo (0 : ℝ) 1,
      mu p {X | M < ‖rescaledPath X ε T‖} ≤ ε' := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hL⟩ := hL12
  intro ε' hε'
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε'
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  set K := Real.sqrt (2 * T + 4)
  have hK : 0 < K := Real.sqrt_pos.2 (by linarith)
  have hlim : Tendsto (fun M : ℝ => C₁ * Real.exp (-C₂ * (M / (2 * K)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ => -C₂ * (M / (2 * K))) atTop atBot :=
      (tendsto_id.atTop_div_const (by positivity)).const_mul_atTop_of_neg (by linarith)
    have := (Real.tendsto_exp_atBot.comp h1).const_mul C₁
    simpa using this
  obtain ⟨M, hM1, hM2⟩ := ((hlim.eventually (gt_mem_nhds hr0')).and (eventually_gt_atTop 0)).exists
  refine ⟨M, fun ε => ?_⟩
  obtain ⟨ε, hε0, hε1⟩ := ε
  simp only
  set N := hor ε T
  have hN : 1 ≤ 2 * N := by simp only [N, hor]; omega
  set c := M / (2 * ε)
  have hc : 0 < c := by positivity
  have hsub : ∀ X, VC.NF X → X ∈ {X | M < ‖rescaledPath X ε T‖} →
      X ∈ {X | ∃ i ∈ Finset.Icc 1 (2 * N),
        c < ((window X (-(N : ℤ) + 1) (-(N : ℤ) + i)).length : ℝ)} := by
    intro X hX hM
    by_contra hne
    simp only [Set.mem_setOf_eq, not_exists, not_and, not_lt] at hne hM
    have h1 := norm_rescaledPath_le hX hε0 hc.le hne
    have h2 : 2 * c * ε = M := by simp only [c]; field_simp
    linarith
  have hsq : ε * Real.sqrt ((2 * N : ℕ) : ℝ) ≤ K := by
    rw [show ε = Real.sqrt (ε ^ 2) from (Real.sqrt_sq hε0.le).symm, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have := hor_sq_le hε0 hT.le
    push_cast
    nlinarith
  have hsn : 0 < Real.sqrt ((2 * N : ℕ) : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hexp : C₁ * Real.exp (-C₂ * (c / Real.sqrt ((2 * N : ℕ) : ℝ))) ≤
      C₁ * Real.exp (-C₂ * (M / (2 * K))) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁.le
    have : M / (2 * K) ≤ c / Real.sqrt ((2 * N : ℕ) : ℝ) := by
      rw [show c / Real.sqrt ((2 * N : ℕ) : ℝ) = M / (2 * (ε * Real.sqrt ((2 * N : ℕ) : ℝ))) by
        simp only [c]; field_simp]
      exact div_le_div_of_nonneg_left hM2.le (by positivity) (by linarith)
    nlinarith
  calc mu p {X | M < ‖rescaledPath X ε T‖}
      ≤ mu p {X | ∃ i ∈ Finset.Icc 1 (2 * N),
        c < ((window X (-(N : ℤ) + 1) (-(N : ℤ) + i)).length : ℝ)} := measure_le_of_NF p hsub
    _ ≤ ENNReal.ofReal (C₁ * Real.exp (-C₂ * (c / Real.sqrt ((2 * N : ℕ) : ℝ)))) := by
        have := window_tail p hL hc hN (-(N : ℤ))
        convert this using 6
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (hexp.trans hM1.le)
    _ = r := ENNReal.ofReal_coe_nnreal
    _ ≤ ε' := hr.le

/-- **T1.2, modulus part**: uniform modulus-of-continuity tail bound. -/
theorem T1_modulus (p : unitInterval) (T : ℝ) (hT : 0 < T) (hL12 : L12Stmt p) :
    ∀ η : ℝ, 0 < η → ∀ ε' : ℝ≥0∞, 0 < ε' → ∃ δ : ℝ, 0 < δ ∧ ∀ ε : Set.Ioo (0 : ℝ) 1,
      mu p {X | ∃ s t, dist s t < δ ∧
        η < dist (rescaledPath X ε T s) (rescaledPath X ε T t)} ≤ ε' := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hL⟩ := hL12
  intro η hη ε' hε'
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε'
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  set a := C₂ * η / (4 * Real.sqrt 8) with ha_def
  have h8 : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
  have ha : 0 < a := by positivity
  -- the bound as a function of `y = a / √δ`
  have hlim : Tendsto (fun y : ℝ => (2 * T / a ^ 2 * y ^ 2 + 5) * (C₁ * Real.exp (-y)))
      atTop (𝓝 0) := by
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have := ((h2.const_mul (2 * T / a ^ 2 * C₁)).add (h0.const_mul (5 * C₁)))
    simp only [mul_zero, add_zero, pow_zero, one_mul] at this
    refine this.congr fun y => ?_
    ring
  obtain ⟨y, hy1, hy2, hy3⟩ := ((hlim.eventually (gt_mem_nhds hr0')).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop (a / η)))).exists
  set δ := (a / y) ^ 2 with hδ_def
  have hδ : 0 < δ := by positivity
  have hsδ : Real.sqrt δ = a / y := Real.sqrt_sq (by positivity)
  have hδη : Real.sqrt δ ≤ η := by
    rw [hsδ, div_le_iff₀ hy2]
    rw [div_le_iff₀ hη] at hy3
    linarith
  refine ⟨δ, hδ, fun ε => ?_⟩
  obtain ⟨ε, hε0, hε1⟩ := ε
  simp only
  have hε2 : 0 < ε ^ 2 := by positivity
  rcases le_or_gt δ (ε ^ 2) with hδε | hδε
  · -- slope regime: the event is empty
    have hempty : {X | ∃ s t : Set.Icc (-T) T, dist s t < δ ∧
        η < dist (rescaledPath X ε T s) (rescaledPath X ε T t)} = ∅ := by
      ext X
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_lt]
      intro s t hst
      have h1 := dist_rescaledPath_le_slope X hε0 s t (hst.le.trans hδε)
      have hsε : Real.sqrt δ ≤ ε := by
        rw [show ε = Real.sqrt (ε ^ 2) from (Real.sqrt_sq hε0.le).symm]
        exact Real.sqrt_le_sqrt hδε
      have h2 : dist s t / ε ≤ δ / ε := div_le_div_of_nonneg_right hst.le hε0.le
      have h3 : δ / ε ≤ Real.sqrt δ := by
        rw [div_le_iff₀ hε0]
        calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ.le).symm
          _ ≤ Real.sqrt δ * ε := by gcongr
      linarith
    rw [hempty, measure_empty]; exact bot_le
  · -- block regime
    set N := hor ε T
    set m := blk ε δ
    have hm : 1 ≤ 2 * m := by simp only [m, blk]; omega
    set c := η / (4 * ε)
    have hc : 0 < c := by positivity
    set Kc := 2 * N / m + 1
    have hsub : ∀ X, VC.NF X → X ∈ {X | ∃ s t : Set.Icc (-T) T, dist s t < δ ∧
        η < dist (rescaledPath X ε T s) (rescaledPath X ε T t)} →
        X ∈ ⋃ k ∈ Finset.range Kc, {X | ∃ i ∈ Finset.Icc 1 (2 * m),
          c < ((window X (-(N : ℤ) + k * m + 1) (-(N : ℤ) + k * m + i)).length : ℝ)} := by
      intro X hX hbad
      by_contra hne
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_lt] at hne
      obtain ⟨s, t, hst, hlt⟩ := hbad
      have h1 := dist_rescaledPath_le_block hX hε0 hc.le (fun k hk i hi => hne k hk i hi) s t hst
      have h2 : 2 * c * ε = η / 2 := by simp only [c]; field_simp; ring
      linarith
    -- arithmetic of the block count and block length
    have hmle : (m : ℝ) ≤ δ / ε ^ 2 + 3 := by
      have := Nat.ceil_lt_add_one (div_nonneg hδ.le hε2.le)
      simp only [m, blk]; push_cast; linarith
    have hmge : δ / ε ^ 2 ≤ m := by
      have := Nat.le_ceil (δ / ε ^ 2)
      simp only [m, blk]; push_cast; linarith
    have hKc : (Kc : ℝ) ≤ 2 * T / δ + 5 := by
      have h1 : ((2 * N / m : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) / m := Nat.cast_div_le
      have hN := hor_sq_le hε0 hT.le
      have hmpos : (0 : ℝ) < m := by
        have : (0 : ℝ) < δ / ε ^ 2 := by positivity
        linarith
      have h2 : ((2 * N : ℕ) : ℝ) / m ≤ 2 * T / δ + 4 := by
        rw [div_le_iff₀ hmpos]
        push_cast
        have hNe : (N : ℝ) ≤ T / ε ^ 2 + 2 := by
          have : (N : ℝ) * ε ^ 2 / ε ^ 2 ≤ (T + 2 * ε ^ 2) / ε ^ 2 := by gcongr
          rwa [mul_div_assoc, div_self hε2.ne', mul_one, add_div,
            mul_div_assoc, div_self hε2.ne', mul_one] at this
        have hTd : 0 ≤ 2 * T / δ := by positivity
        have : 2 * (T / ε ^ 2 + 2) ≤ (2 * T / δ + 4) * (δ / ε ^ 2) := by
          rw [show (2 * T / δ + 4) * (δ / ε ^ 2) = 2 * T / ε ^ 2 + 4 * δ / ε ^ 2 by
            field_simp]
          have : 4 ≤ 4 * δ / ε ^ 2 := by
            rw [le_div_iff₀ hε2]; linarith
          linarith [show 2 * (T / ε ^ 2) = 2 * T / ε ^ 2 by ring]
        nlinarith
      simp only [Kc]; push_cast; linarith
    have hsq : ε * Real.sqrt ((2 * m : ℕ) : ℝ) ≤ Real.sqrt 8 * Real.sqrt δ := by
      rw [show ε = Real.sqrt (ε ^ 2) from (Real.sqrt_sq hε0.le).symm,
        ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by norm_num)]
      apply Real.sqrt_le_sqrt
      push_cast
      have : ε ^ 2 * (2 * m) ≤ ε ^ 2 * (2 * (δ / ε ^ 2 + 3)) := by gcongr
      rw [show ε ^ 2 * (2 * (δ / ε ^ 2 + 3)) = 2 * δ + 6 * ε ^ 2 by field_simp; ring] at this
      linarith
    have hsn : 0 < Real.sqrt ((2 * m : ℕ) : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    have hexp : C₁ * Real.exp (-C₂ * (c / Real.sqrt ((2 * m : ℕ) : ℝ))) ≤ C₁ * Real.exp (-y) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁.le
      have h1 : c / Real.sqrt ((2 * m : ℕ) : ℝ) =
          η / (4 * (ε * Real.sqrt ((2 * m : ℕ) : ℝ))) := by simp only [c]; field_simp
      have h2 : η / (4 * (Real.sqrt 8 * Real.sqrt δ)) ≤ c / Real.sqrt ((2 * m : ℕ) : ℝ) := by
        rw [h1]; exact div_le_div_of_nonneg_left hη.le (by positivity) (by linarith)
      have h3 : C₂ * (η / (4 * (Real.sqrt 8 * Real.sqrt δ))) = y := by
        rw [hsδ, ha_def]; field_simp
      nlinarith
    have hδy : 2 * T / δ = 2 * T / a ^ 2 * y ^ 2 := by
      rw [hδ_def]; field_simp
    calc mu p {X | ∃ s t : Set.Icc (-T) T, dist s t < δ ∧
          η < dist (rescaledPath X ε T s) (rescaledPath X ε T t)}
        ≤ mu p (⋃ k ∈ Finset.range Kc, {X | ∃ i ∈ Finset.Icc 1 (2 * m),
          c < ((window X (-(N : ℤ) + k * m + 1) (-(N : ℤ) + k * m + i)).length : ℝ)}) :=
          measure_le_of_NF p hsub
      _ ≤ ∑ k ∈ Finset.range Kc, mu p {X | ∃ i ∈ Finset.Icc 1 (2 * m),
          c < ((window X (-(N : ℤ) + k * m + 1) (-(N : ℤ) + k * m + i)).length : ℝ)} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range Kc,
          ENNReal.ofReal (C₁ * Real.exp (-C₂ * (c / Real.sqrt ((2 * m : ℕ) : ℝ)))) :=
          Finset.sum_le_sum fun k _ => window_tail p hL hc hm (-(N : ℤ) + k * m)
      _ = ENNReal.ofReal (Kc * (C₁ * Real.exp (-C₂ * (c / Real.sqrt ((2 * m : ℕ) : ℝ))))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (Kc : ℝ)),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((2 * T / a ^ 2 * y ^ 2 + 5) * (C₁ * Real.exp (-y))) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← hδy]
          exact mul_le_mul hKc hexp (by positivity) (by positivity)
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hy1.le
      _ = r := ENNReal.ofReal_coe_nnreal
      _ ≤ ε' := hr.le

/-- **T1.3**: the laws `ν_ε`, `ε ∈ (0,1)`, are tight (needs only L12). -/
theorem T1_tight (p : unitInterval) (T : ℝ) (hT : 0 < T) (hL12 : L12Stmt p) :
    ∃ s ∈ 𝓝[>] (0 : ℝ),
      IsTightMeasureSet ((fun ε => (mu p).map (fun X => rescaledPath X ε T)) '' s) := by
  refine ⟨Set.Ioo 0 1, Ioo_mem_nhdsGT one_pos, ?_⟩
  have h := isTightMeasureSet_map_of_modulus (mu p)
    (fun (ε : Set.Ioo (0 : ℝ) 1) (X : Seq) => rescaledPath X ε T)
    (fun ε => measurable_rescaledPath _ _) (T1_supBound p T hT hL12) (T1_modulus p T hT hL12)
  convert h using 1
  ext μ
  simp

/-! ## Step (2): `E #F(X(1,n)) = o(√n)` when `χ = 2` (S5-S7) -- NOT PROVED -/

/-- `#F(X(a,b))`: the number of (unmatched) flexible orders in the reduced word `X(a,b)`. -/
def numF (X : Seq) (a b : ℤ) : ℕ := (window X a b).toWord.count .flex

/-! ### S5: every unmatched `F` of `X(1,n)` sees an empty burger stack -/

lemma count_flex_toWord (r : Reduced) :
    r.toWord.count .flex = (r.orders.map Demand.toSym).count .flex := by
  rw [Reduced.toWord, List.count_append]
  have : (r.burgers.map Sym.burger).count .flex = 0 := List.count_eq_zero.2 (by simp)
  omega

lemma count_flex_step (r : Reduced) (s : Sym) :
    (r.step s).toWord.count .flex ≤ r.toWord.count .flex + if r.burgers = [] then 1 else 0 := by
  rw [count_flex_toWord, count_flex_toWord]
  cases s with
  | burger b => simp [Reduced.step]
  | order b =>
    simp only [Reduced.step, Reduced.fill]
    split
    · simp
    · simp [List.count_append, Demand.toSym]
  | flex =>
    simp only [Reduced.step, Reduced.fill]
    split
    · simp
    · rename_i h
      have hb : r.burgers = [] := by
        rcases hr : r.burgers with _ | ⟨y, l⟩
        · rfl
        · have := Sheffield.Proved.extractLast_none _ _ (hr ▸ h) y (by simp)
          simp [Demand.fills] at this
      simp [hb, List.count_append, Demand.toSym]

/-- **S5** (list form). -/
theorem count_flex_reduce_le (w : List Sym) :
    (reduce w).toWord.count .flex ≤
      ∑ k ∈ Finset.range w.length, if (reduce (w.take k)).burgers = [] then 1 else 0 := by
  induction w using List.reverseRecOn with
  | nil => simp [reduce, Reduced.empty, Reduced.toWord]
  | append_singleton w s ih =>
    have hr : reduce (w ++ [s]) = (reduce w).step s := by simp [reduce, List.foldl_append]
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ, hr,
      List.take_append_of_le_length le_rfl, List.take_length]
    have hcongr : ∑ k ∈ Finset.range w.length,
        (if (reduce ((w ++ [s]).take k)).burgers = [] then 1 else 0) =
        ∑ k ∈ Finset.range w.length, (if (reduce (w.take k)).burgers = [] then 1 else 0) :=
      Finset.sum_congr rfl fun k hk => by
        rw [List.take_append_of_le_length (by simp at hk; omega)]
    rw [hcongr]
    exact (count_flex_step _ _).trans (by omega)

lemma take_segment_one (X : Seq) {k n : ℕ} (hk : k ≤ n) :
    (segment X 1 n).take k = segment X 1 k := by
  rw [Sheffield.Proved.segment_eq_range, Sheffield.Proved.segment_eq_range,
    show ((n : ℤ) - 1 + 1).toNat = n by omega, show ((k : ℤ) - 1 + 1).toNat = k by omega,
    ← List.map_take, List.take_range, min_eq_left hk]

/-- **S5**: `#F(X(1,n)) ≤ #{0 ≤ k < n : X(1,k) has no burger}`. -/
theorem numF_le (X : Seq) (n : ℕ) :
    numF X 1 n ≤ ∑ k ∈ Finset.range n, if (window X 1 k).burgers = [] then 1 else 0 := by
  have h := count_flex_reduce_le (segment X 1 n)
  rw [Sheffield.Proved.segment_length, show ((n : ℤ) - 1 + 1).toNat = n by omega] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
  rw [take_segment_one X (by simp at hk; omega)]
  rfl

/-! ### S6 (upper-bound form) and Cesàro -/

lemma depOn_window_burgers (a b : ℤ) :
    IS.DepOn (Finset.Icc a b) {X | (window X a b).burgers = []} := by
  intro X X' h
  simp only [Set.mem_setOf_eq]
  rw [Sheffield.Proved.window_congr (X' := X') (fun k h1 h2 => h k (Finset.mem_Icc.2 ⟨h1, h2⟩))
    le_rfl]

lemma measure_window_burgers_le (p : unitInterval) (k : ℕ) :
    (mu p).real {X | (window X 1 k).burgers = []} ≤
      (mu p).real {X | (window X (-(k : ℤ)) (-1)).burgers = []} := by
  have e : {X | (window X 1 k).burgers = []} =
      VC.shiftBy ((k : ℤ) + 1) ⁻¹' {X | (window X (-(k : ℤ)) (-1)).burgers = []} := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_preimage, VC.window_shiftBy]
    rw [show -(k : ℤ) + (k + 1) = 1 by ring, show (-1 : ℤ) + (k + 1) = k by ring]
  rw [e, measureReal_def, measureReal_def,
    (VC.mp_shiftBy p _).measure_preimage (depOn_window_burgers _ _).measurableSet.nullMeasurableSet]

lemma sum_inv_sqrt_succ_le (n : ℕ) :
    ∑ k ∈ Finset.range n, 1 / Real.sqrt ((k : ℝ) + 1) ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have ha := Real.sqrt_nonneg (n : ℝ)
    have hb : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hab : Real.sqrt ((n : ℝ) + 1) ^ 2 = Real.sqrt n ^ 2 + 1 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have key : 1 / Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt ((n : ℝ) + 1) - 2 * Real.sqrt n := by
      rw [div_le_iff₀ hb]
      nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n)]
    push_cast
    linarith

/-- Cesàro: `√k q_k → 0` (with `0 ≤ q ≤ 1`) implies `(Σ_{k<n} q_k)/√n → 0`. -/
theorem cesaro_sqrt {q : ℕ → ℝ} (hq0 : ∀ k, 0 ≤ q k) (hq1 : ∀ k, q k ≤ 1)
    (h : Tendsto (fun k : ℕ => Real.sqrt k * q k) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, q k) / Real.sqrt n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 h (ε / 8) (by positivity)
  set K := max K₀ 1
  have hq : ∀ k, q k ≤ (if k < K then 1 else 0) + ε / 4 * (1 / Real.sqrt ((k : ℝ) + 1)) := by
    intro k
    have hpos : 0 ≤ ε / 4 * (1 / Real.sqrt ((k : ℝ) + 1)) := by positivity
    by_cases hk : k < K
    · rw [if_pos hk]; linarith [hq1 k]
    · rw [if_neg hk, zero_add]
      have hk1 : 1 ≤ k := by omega
      have h1 := hK₀ k (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hq0 k; positivity)] at h1
      have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast hk1)
      have hs1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
      have h2 : Real.sqrt ((k : ℝ) + 1) ≤ 2 * Real.sqrt k := by
        rw [show (2 : ℝ) * Real.sqrt k = Real.sqrt (4 * k) by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
        have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        exact Real.sqrt_le_sqrt (by linarith)
      rw [show ε / 4 * (1 / Real.sqrt ((k : ℝ) + 1)) = ε / (4 * Real.sqrt ((k : ℝ) + 1)) by
        field_simp, le_div_iff₀ (by positivity)]
      nlinarith [hq0 k]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (K : ℝ) * 2 / ε < Real.sqrt N := by
    obtain ⟨N, hN⟩ := exists_nat_gt (((K : ℝ) * 2 / ε) ^ 2)
    refine ⟨N, ?_⟩
    rw [Real.lt_sqrt (by positivity)]
    exact hN
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hNn : Real.sqrt N ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast le_of_max_le_left hn)
  have hS0 : 0 ≤ ∑ k ∈ Finset.range n, q k := Finset.sum_nonneg fun k _ => hq0 k
  have hS : ∑ k ∈ Finset.range n, q k ≤ K + ε / 4 * (2 * Real.sqrt n) := by
    calc ∑ k ∈ Finset.range n, q k
        ≤ ∑ k ∈ Finset.range n, ((if k < K then 1 else 0) +
          ε / 4 * (1 / Real.sqrt ((k : ℝ) + 1))) := Finset.sum_le_sum fun k _ => hq k
      _ = ((Finset.range n).filter (· < K)).card +
          ε / 4 * ∑ k ∈ Finset.range n, 1 / Real.sqrt ((k : ℝ) + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
      _ ≤ K + ε / 4 * (2 * Real.sqrt n) := by
          gcongr
          · have : (Finset.range n).filter (· < K) ⊆ Finset.range K := by
              intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; exact hk.2
            exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range K).le
          · exact sum_inv_sqrt_succ_le n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hS0 hsn.le), div_lt_iff₀ hsn]
  have : (K : ℝ) * 2 / ε < Real.sqrt n := hN.trans_le hNn
  rw [div_lt_iff₀ hε] at this
  nlinarith

/-- **Step (2)** (`hard_plans.md` S5-S7): if `χ = 2` then `E #F(X(1,n)) = o(√n)`.
Proved from S5 (`numF_le`), stationarity, Cesàro (`cesaro_sqrt`) and `S7_burgerless`. -/
theorem T1_EF_small (p : unitInterval) (hchi : chi p = 2)
    (hS7 : Tendsto (fun k : ℕ => Real.sqrt k *
      (mu p).real {X | (window X (-(k : ℤ)) (-1)).burgers = []}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∫ X, (numF X 1 n : ℝ) ∂(mu p)) / Real.sqrt n) atTop (𝓝 0) := by
  set q : ℕ → ℝ := fun k => (mu p).real {X | (window X (-(k : ℤ)) (-1)).burgers = []}
  have hc := cesaro_sqrt (q := q) (fun k => measureReal_nonneg)
    (fun k => measureReal_le_one) hS7
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hc
  · exact div_nonneg (integral_nonneg fun X => by positivity) (Real.sqrt_nonneg _)
  · refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hmeas : ∀ k : ℕ, MeasurableSet {X : Seq | (window X 1 (k : ℤ)).burgers = []} := fun k =>
      (depOn_window_burgers _ _).measurableSet
    calc ∫ X, (numF X 1 n : ℝ) ∂(mu p)
        ≤ ∫ X, ∑ k ∈ Finset.range n,
            ({X : Seq | (window X 1 k).burgers = []}.indicator (fun _ => (1 : ℝ)) X) ∂(mu p) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun X => by positivity)
            (integrable_finsetSum _ fun k _ => (integrable_const 1).indicator (hmeas k))
            (Eventually.of_forall fun X => ?_)
          have := numF_le X n
          simp only [Set.indicator_apply, Set.mem_setOf_eq]
          exact_mod_cast this
      _ = ∑ k ∈ Finset.range n, (mu p).real {X : Seq | (window X 1 k).burgers = []} := by
          rw [integral_finsetSum _ fun k _ => (integrable_const 1).indicator (hmeas k)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_indicator_const _ (hmeas k), smul_eq_mul, mul_one]
      _ ≤ ∑ k ∈ Finset.range n, q k :=
          Finset.sum_le_sum fun k _ => measure_window_burgers_le p k

/-! ## T1.10 via characteristic functions of the fdds -/

/-- **T1.10** (characteristic-function form). Tightness along `l` plus pointwise convergence of
the characteristic functions (`charFunDual`) of all finite-dimensional laws implies
convergence in `ProbabilityMeasure (PathSp T)`. No Lévy continuity theorem is needed: the
limit is identified by uniqueness (`Measure.ext_of_charFunDual`). -/
theorem tendsto_of_tight_of_charFunDual {T : ℝ} {γ : Type*} {l : Filter γ}
    (ν : γ → ProbabilityMeasure (PathSp T)) (νinf : ProbabilityMeasure (PathSp T))
    (htight : ∃ s ∈ l, IsTightMeasureSet ((fun g => (ν g : Measure (PathSp T))) '' s))
    (hcf : ∀ (I : Finset (Set.Icc (-T) T)) (L : StrongDual ℝ (I → ℝ × ℝ)),
      Tendsto (fun g => charFunDual ((ν g : Measure (PathSp T)).map (resI I)) L) l
        (𝓝 (charFunDual ((νinf : Measure (PathSp T)).map (resI I)) L))) :
    Tendsto ν l (𝓝 νinf) := by
  obtain ⟨s, hs, ht⟩ := htight
  have ht' : IsTightMeasureSet
      {((μ : ProbabilityMeasure (PathSp T)) : Measure (PathSp T)) | μ ∈ ν '' s} := by
    convert ht using 1
    ext x; simp
  have hK := isCompact_closure_of_isTightMeasureSet ht'
  refine hK.tendsto_nhds_of_unique_mapClusterPt
    (mem_of_superset hs fun g hg => subset_closure (Set.mem_image_of_mem ν hg)) ?_
  intro x _ hx
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_fdd
  intro I
  apply Measure.ext_of_charFunDual
  funext L
  -- the bounded continuous test function `f ↦ exp(i L(f|_I))` on path space
  let g : BoundedContinuousFunction (PathSp T) ℂ :=
    (BoundedContinuousFunction.probCharDual L).compContinuous ⟨resI I, continuous_resI I⟩
  let G : ProbabilityMeasure (PathSp T) → ℂ := fun μ => ∫ f, g f ∂(μ : Measure (PathSp T))
  have hGc : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro μ
    have := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ
      (μs := (id : ProbabilityMeasure (PathSp T) → ProbabilityMeasure (PathSp T))) (μ := μ)
      (F := 𝓝 μ)).1 tendsto_id g
    exact this
  have hG : ∀ μ : ProbabilityMeasure (PathSp T),
      G μ = charFunDual ((μ : Measure (PathSp T)).map (resI I)) L := by
    intro μ
    rw [charFunDual, integral_map (continuous_resI I).measurable.aemeasurable
      (BoundedContinuousFunction.continuous _).aestronglyMeasurable]
    rfl
  have h1 := hx.continuousAt_comp hGc.continuousAt
  have hlim : Tendsto (G ∘ ν) l (𝓝 (G νinf)) := by
    have := hcf I L
    simp only [← hG] at this
    exact this
  have h2 := eq_of_nhds_neBot (h1.clusterPt.mono hlim)
  rw [hG, hG] at h2
  exact h2

/-- **T1.10 + T1.0c**, characteristic-function form. -/
theorem brownianlimit_of_tight_charFun (p : unitInterval) (T : ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (F : BoundedContinuousFunction C(Set.Icc (-T) T, ℝ × ℝ) ℝ)
    (htight : ∃ s ∈ 𝓝[>] (0 : ℝ),
      IsTightMeasureSet ((fun ε => (mu p).map (fun X => rescaledPath X ε T)) '' s))
    (hcf : ∀ (I : Finset (Set.Icc (-T) T)) (L : StrongDual ℝ (I → ℝ × ℝ)),
      Tendsto (fun ε => charFunDual ((mu p).map (fun X => resI I (rescaledPath X ε T))) L)
        (𝓝[>] 0)
        (𝓝 (charFunDual (P'.map (fun ω => resI I (bmLimitPath B (alpha p) T ω))) L))) :
    (∀ ε, AEStronglyMeasurable (fun X => F (rescaledPath X ε T)) (mu p)) ∧
    Tendsto (fun ε => ∫ X, F (rescaledPath X ε T) ∂(mu p)) (𝓝[>] 0)
      (𝓝 (∫ ω, F (bmLimitPath B (alpha p) T ω) ∂P')) := by
  refine ⟨aestronglyMeasurable_F_rescaledPath p T F, ?_⟩
  have hconv := tendsto_of_tight_of_charFunDual (fun ε => lawR p ε T)
    (lawB P' B hB (alpha p) T) htight (fun I L => by
      have h := hcf I L
      have e1 : ∀ ε, ((mu p).map (fun X => rescaledPath X ε T)).map (resI I) =
          (mu p).map (fun X => resI I (rescaledPath X ε T)) := fun ε =>
        Measure.map_map (continuous_resI I).measurable (measurable_rescaledPath ε T)
      have e2 : (P'.map (bmLimitPath B (alpha p) T)).map (resI I) =
          P'.map (fun ω => resI I (bmLimitPath B (alpha p) T ω)) :=
        AEMeasurable.map_map_of_aemeasurable (continuous_resI I).measurable.aemeasurable
          (aemeasurable_bmLimitPath P' B hB (alpha p) T)
      show Tendsto (fun ε => charFunDual (((mu p).map (fun X => rescaledPath X ε T)).map
        (resI I)) L) _ (𝓝 (charFunDual ((P'.map (bmLimitPath B (alpha p) T)).map (resI I)) L))
      simp only [e1, e2]
      exact h)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hconv
  have h := hconv F
  have e1 : ∀ ε, ∫ x, F x ∂((lawR p ε T : ProbabilityMeasure (PathSp T)) : Measure (PathSp T)) =
      ∫ X, F (rescaledPath X ε T) ∂(mu p) := fun ε =>
    integral_map (measurable_rescaledPath ε T).aemeasurable F.continuous.aestronglyMeasurable
  have e2 : ∫ x, F x ∂((lawB P' B hB (alpha p) T : ProbabilityMeasure (PathSp T)) :
      Measure (PathSp T)) = ∫ ω, F (bmLimitPath B (alpha p) T ω) ∂P' :=
    integral_map (aemeasurable_bmLimitPath P' B hB (alpha p) T) F.continuous.aestronglyMeasurable
  simp only [e1, e2] at h
  exact h

/-! ## The Gaussian limit of the fdds -/

/-- Covariance kernel of a two-sided Brownian motion built from independent halves. -/
def covK (s t : ℝ) : ℝ :=
  if 0 ≤ s ∧ 0 ≤ t then min s t else if s ≤ 0 ∧ t ≤ 0 then min (-s) (-t) else 0

open scoped Classical in
/-- The characteristic function of the fdd law of `(B¹_{αt}, B²_t)_{t ∈ I}`, evaluated at a
continuous linear form `L`: `exp(-Var(L)/2)`, with `L(x) = Σ_t (a_t x_t.1 + b_t x_t.2)`. -/
def gaussCF {T : ℝ} (α : ℝ) (I : Finset (Set.Icc (-T) T)) (L : StrongDual ℝ (I → ℝ × ℝ)) : ℂ :=
  Complex.exp (-((1 / 2 : ℝ) * ∑ s : I, ∑ t : I,
    (α * L (Pi.single s (1, 0)) * L (Pi.single t (1, 0)) +
      L (Pi.single s (0, 1)) * L (Pi.single t (0, 1))) *
      covK ((s : Set.Icc (-T) T) : ℝ) ((t : Set.Icc (-T) T) : ℝ) : ℝ))

/-! ### (G5) proof of `T1_charFun_bm` -/

/-- The characteristic function at `1` of a finite linear combination of a pre-Brownian motion. -/
theorem charFun_linComb_brownian {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P') {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (τ : ι → ℝ≥0) :
    charFun (P'.map (fun ω => ∑ j, c j * W (τ j) ω)) 1 =
      Complex.exp (-((∑ j, ∑ k, c j * c k * ((min (τ j) (τ k) : ℝ≥0) : ℝ)) / 2 : ℝ)) := by
  have hP := hW.isGaussianProcess.isProbabilityMeasure
  have hG : HasGaussianLaw (fun ω => ∑ j, c j * W (τ j) ω) P' := by
    have := ((hW.isGaussianProcess.comp_right τ).smul c).hasGaussianLaw_fun_sum
      (I := Finset.univ)
    simpa [smul_eq_mul] using this
  have hmem : ∀ j, MemLp (fun ω => c j * W (τ j) ω) 2 P' := fun j =>
    ((hW.isGaussianProcess.hasGaussianLaw_eval (τ j)).memLp_two).const_mul (c j)
  have hmean : P'[fun ω => ∑ j, c j * W (τ j) ω] = 0 := by
    rw [integral_finsetSum _ fun j _ => (hmem j).integrable one_le_two]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, hW.integral_eval, mul_zero]
  have hvar : Var[fun ω => ∑ j, c j * W (τ j) ω; P'] =
      ∑ j, ∑ k, c j * c k * ((min (τ j) (τ k) : ℝ≥0) : ℝ) := by
    rw [variance_fun_sum hmem]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hW.covariance_fun_eval]
    ring
  rw [hG.map_eq_gaussianReal, charFun_gaussianReal, hmean, Real.coe_toNNReal _
    (variance_nonneg _ _), hvar]
  congr 1
  push_cast
  ring

open scoped Classical in
/-- Coefficient of `B i` at the time `bmTime α i s` in `L(f|_I)`. -/
def bmCoef {T : ℝ} {I : Finset (Set.Icc (-T) T)} (L : StrongDual ℝ (I → ℝ × ℝ)) (i : Fin 4)
    (s : I) : ℝ :=
  ![if 0 ≤ ((s : Set.Icc (-T) T) : ℝ) then L (Pi.single s (1, 0)) else 0,
    if 0 ≤ ((s : Set.Icc (-T) T) : ℝ) then L (Pi.single s (0, 1)) else 0,
    if 0 ≤ ((s : Set.Icc (-T) T) : ℝ) then 0 else L (Pi.single s (1, 0)),
    if 0 ≤ ((s : Set.Icc (-T) T) : ℝ) then 0 else L (Pi.single s (0, 1))] i

/-- The Brownian time attached to `s` in the `i`-th motion. -/
def bmTime {T : ℝ} {I : Finset (Set.Icc (-T) T)} (α : ℝ) (i : Fin 4) (s : I) : ℝ≥0 :=
  ![Real.toNNReal (α * ((s : Set.Icc (-T) T) : ℝ)), Real.toNNReal ((s : Set.Icc (-T) T) : ℝ),
    Real.toNNReal (α * -((s : Set.Icc (-T) T) : ℝ)), Real.toNNReal (-((s : Set.Icc (-T) T) : ℝ))] i

lemma strongDual_pi_apply {I : Type*} [Fintype I] [DecidableEq I]
    (L : StrongDual ℝ (I → ℝ × ℝ)) (x : I → ℝ × ℝ) :
    L x = ∑ s, ((x s).1 * L (Pi.single s (1, 0)) + (x s).2 * L (Pi.single s (0, 1))) := by
  have hx : x = ∑ s, ((x s).1 • (Pi.single s ((1, 0) : ℝ × ℝ) : I → ℝ × ℝ) +
      (x s).2 • (Pi.single s ((0, 1) : ℝ × ℝ) : I → ℝ × ℝ)) := by
    funext j
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
    simp only [smul_ite, smul_zero, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp
  conv_lhs => rw [hx]
  simp only [map_sum, map_add, map_smul, smul_eq_mul]

lemma covK_termwise {α : ℝ} (hα : 0 ≤ α) (x y a a' b b' : ℝ) :
    (if 0 ≤ x then a else 0) * (if 0 ≤ y then a' else 0) *
        ((min (Real.toNNReal (α * x)) (Real.toNNReal (α * y)) : ℝ≥0) : ℝ) +
      (if 0 ≤ x then b else 0) * (if 0 ≤ y then b' else 0) *
        ((min (Real.toNNReal x) (Real.toNNReal y) : ℝ≥0) : ℝ) +
      (if 0 ≤ x then 0 else a) * (if 0 ≤ y then 0 else a') *
        ((min (Real.toNNReal (α * -x)) (Real.toNNReal (α * -y)) : ℝ≥0) : ℝ) +
      (if 0 ≤ x then 0 else b) * (if 0 ≤ y then 0 else b') *
        ((min (Real.toNNReal (-x)) (Real.toNNReal (-y)) : ℝ≥0) : ℝ) =
      (α * a * a' + b * b') * covK x y := by
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · have hc : covK x y = min x y := by unfold covK; rw [if_pos ⟨hx, hy⟩]
    rw [hc]
    simp only [hx, hy, if_true, NNReal.coe_min, Real.coe_toNNReal _ (mul_nonneg hα hx),
      Real.coe_toNNReal _ (mul_nonneg hα hy), Real.coe_toNNReal _ hx, Real.coe_toNNReal _ hy,
      ← mul_min_of_nonneg _ _ hα]
    ring
  · have hc : covK x y = 0 := by
      unfold covK
      split_ifs with h1 h2
      · exact absurd h1.2 (by linarith)
      · have : x = 0 := le_antisymm h2.1 hx
        rw [this, neg_zero]; exact min_eq_left (by linarith)
      · rfl
    have h : ¬ 0 ≤ y := by linarith
    rw [hc]; simp [hx, h]
  · have hc : covK x y = 0 := by
      unfold covK
      split_ifs with h1 h2
      · exact absurd h1.1 (by linarith)
      · have : y = 0 := le_antisymm h2.2 hy
        rw [this, neg_zero]; exact min_eq_right (by linarith)
      · rfl
    have h : ¬ 0 ≤ x := by linarith
    rw [hc]; simp [hy, h]
  · have h1 : ¬ 0 ≤ x := by linarith
    have h2 : ¬ 0 ≤ y := by linarith
    have hc : covK x y = min (-x) (-y) := by
      unfold covK; rw [if_neg (fun h => h1 h.1), if_pos ⟨hx.le, hy.le⟩]
    rw [hc]
    simp only [h1, h2, if_false, NNReal.coe_min,
      Real.coe_toNNReal _ (mul_nonneg hα (by linarith : (0:ℝ) ≤ -x)),
      Real.coe_toNNReal _ (mul_nonneg hα (by linarith : (0:ℝ) ≤ -y)),
      Real.coe_toNNReal _ (by linarith : (0:ℝ) ≤ -x),
      Real.coe_toNNReal _ (by linarith : (0:ℝ) ≤ -y), ← mul_min_of_nonneg _ _ hα]
    ring

/-- **T1.8 / (G5)**: the fdd characteristic functions of `bmLimitPath`. -/
theorem T1_charFun_bm (T : ℝ) {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') {α : ℝ} (hα : 0 ≤ α)
    (I : Finset (Set.Icc (-T) T)) (L : StrongDual ℝ (I → ℝ × ℝ)) :
    charFunDual (P'.map (fun ω => resI I (bmLimitPath B α T ω))) L = gaussCF α I L := by
  set Ys : Fin 4 → Ω' → ℝ := fun i ω => ∑ s, bmCoef L i s * B i (bmTime α i s) ω with hYs
  have hf : AEMeasurable (fun ω => resI I (bmLimitPath B α T ω)) P' :=
    (continuous_resI I).measurable.comp_aemeasurable (aemeasurable_bmLimitPath P' B hB α T)
  -- (a) the linear form of the path is a.s. a sum of four independent pieces
  have hae : (fun ω => L (resI I (bmLimitPath B α T ω))) =ᵐ[P'] fun ω => ∑ i, Ys i ω := by
    filter_upwards [ae_bmRaw_continuous P' B hB α T] with ω hω
    rw [strongDual_pi_apply]
    simp only [hYs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs : resI I (bmLimitPath B α T ω) s = bmRaw B α T ω s :=
      bmLimitPath_eq_bmRaw B α T ω hω s
    rw [hs, Fin.sum_univ_four]
    simp only [bmCoef, bmTime, bmRaw, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    split_ifs <;> simp <;> ring
  -- (b) rewrite the characteristic function
  have hL : charFunDual (P'.map (fun ω => resI I (bmLimitPath B α T ω))) L =
      charFun (P'.map fun ω => ∑ i, Ys i ω) 1 := by
    rw [charFunDual_eq_charFun_map_one, AEMeasurable.map_map_of_aemeasurable
      L.continuous.measurable.aemeasurable hf]
    exact congrArg (fun μ => charFun μ 1) (Measure.map_congr hae)
  -- (c) independence and Gaussian factors
  have hYind : iIndepFun Ys P' := by
    have := hind.comp (fun i (f : ℝ≥0 → ℝ) => ∑ s, bmCoef L i s * f (bmTime α i s))
      (fun i => Finset.measurable_sum _ fun s _ =>
        (measurable_pi_apply _).const_mul _)
    exact this
  have hYm : ∀ i, AEMeasurable (Ys i) P' := fun i =>
    (Finset.aemeasurable_sum Finset.univ fun s _ =>
      ((hB i).aemeasurable (bmTime α i s)).const_mul (bmCoef L i s)).congr
      (ae_of_all _ fun ω => by simp [hYs, Finset.sum_apply])
  have key : ∑ i : Fin 4, ∑ s, ∑ t, bmCoef L i s * bmCoef L i t *
      ((min (bmTime α i s) (bmTime α i t) : ℝ≥0) : ℝ) =
      ∑ s : I, ∑ t : I, (α * L (Pi.single s (1, 0)) * L (Pi.single t (1, 0)) +
        L (Pi.single s (0, 1)) * L (Pi.single t (0, 1))) *
        covK ((s : Set.Icc (-T) T) : ℝ) ((t : Set.Icc (-T) T) : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fin.sum_univ_four]
    simp only [bmCoef, bmTime, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    exact covK_termwise hα _ _ _ _ _ _
  rw [hL, hYind.charFun_map_fun_sum_eq_prod hYm, Finset.prod_apply]
  simp only [hYs, charFun_linComb_brownian (hB _).toIsPreBrownianReal]
  rw [← Complex.exp_sum, gaussCF]
  congr 1
  rw [← key]
  push_cast
  rw [Finset.sum_neg_distrib, ← Finset.sum_div]
  ring

lemma alpha_nonneg (p : ℝ) : 0 ≤ alpha p := le_max_right _ _

end Sheffield.Proved.BM

namespace Sheffield.Proved

/-- **T1** `brownianlimit`, assembled from its inputs: tightness `BM.T1_tight` (proved from the
proved L12 `wordlength`), measurability, the limit-path characteristic function `BM.T1_charFun_bm`
and the walk's finite-dimensional limits `hwalk`. The verbatim theorem is in `FinalT1.lean`,
where `hwalk` is discharged by `BrownianWalk.T1_charFun_walk_proved`. -/
theorem brownianlimit_of_inputs (p : unitInterval) (T : ℝ) (hT : 0 < T)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (F : BoundedContinuousFunction C(Set.Icc (-T) T, ℝ × ℝ) ℝ)
    (hwalk : ∀ (I : Finset (Set.Icc (-T) T)) (L : StrongDual ℝ (I → ℝ × ℝ)),
      Tendsto (fun ε => charFunDual ((mu p).map (fun X => BM.resI I (rescaledPath X ε T))) L)
        (𝓝[>] 0) (𝓝 (BM.gaussCF (alpha p) I L))) :
    (∀ ε, AEStronglyMeasurable (fun X => F (rescaledPath X ε T)) (mu p)) ∧
    Tendsto (fun ε => ∫ X, F (rescaledPath X ε T) ∂(mu p)) (𝓝[>] 0)
      (𝓝 (∫ ω, F (bmLimitPath B (alpha p) T ω) ∂P')) :=
  BM.brownianlimit_of_tight_charFun p T P' B hB F (BM.T1_tight p T hT (Sheffield.wordlength p))
    (fun I L => by
      rw [BM.T1_charFun_bm T P' B hB hind (BM.alpha_nonneg _) I L]
      exact hwalk I L)

end Sheffield.Proved
