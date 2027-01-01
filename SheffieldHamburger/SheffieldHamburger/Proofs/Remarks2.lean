/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Proofs.Remarks

/-!
# Further claims of the paper (Section 4 and smaller claims), part 2

The theorems are `Sheffield.X`; helper lemmas are in namespace `Sheffield.Proved`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal
open Function Equiv Relation

noncomputable section

namespace Sheffield.Proved

open Sheffield Sheffield.CombMap Sheffield.Proved.MapAux

/-! ## l.620: variance bounds -/

lemma rmk2_posF_zero : posFiltration 0 = ⊥ := by
  apply le_antisymm _ bot_le
  show (⨆ j ∈ Finset.Icc (1 : ℤ) ((0 : ℕ) : ℤ),
    MeasurableSpace.comap (fun X : Seq => X j) inferInstance) ≤ ⊥
  refine iSup₂_le fun j hj => ?_
  simp only [Finset.mem_Icc, Nat.cast_zero] at hj
  exact absurd hj (by omega)

/-- A martingale with increments bounded by `2` and constant start has
`E[(M_k - M_0)^2] ≤ 4k` (orthogonality of increments). -/
lemma rmk2_mart_sq_le {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ P)
    (C : ℝ) (hbd : ∀ k, ∀ᵐ x ∂P, |M k x| ≤ C)
    (hinc : ∀ k, ∀ᵐ x ∂P, |M (k + 1) x - M k x| ≤ 2) (c : ℝ) (h0 : M 0 =ᵐ[P] fun _ => c) :
    ∀ k : ℕ, ∫ x, (M k x - c) ^ 2 ∂P ≤ 4 * k := by
  have hsm : ∀ k, AEStronglyMeasurable (M k) P := fun k =>
    ((hM.1 k).mono (ℱ.le k)).aestronglyMeasurable
  have hint : ∀ k, Integrable (M k) P := fun k => hM.integrable k
  have hbdint : ∀ (F : Ω → ℝ) (D : ℝ), AEStronglyMeasurable F P → (∀ᵐ x ∂P, |F x| ≤ D) →
      Integrable F P := fun F D hF hD =>
    Integrable.of_bound hF D (hD.mono fun x hx => by rwa [Real.norm_eq_abs])
  intro k
  induction k with
  | zero =>
    have : (fun x => (M 0 x - c) ^ 2) =ᵐ[P] fun _ => 0 := h0.mono fun x hx => by simp [hx]
    rw [integral_congr_ae this]; simp
  | succ k ih =>
    set g : Ω → ℝ := fun x => M k x - c with hg
    set Δ : Ω → ℝ := fun x => M (k + 1) x - M k x with hΔ
    have hgsm : StronglyMeasurable[ℱ k] g := (hM.1 k).sub stronglyMeasurable_const
    have hgb : ∀ᵐ x ∂P, |g x| ≤ C + |c| := (hbd k).mono fun x hx => by
      simp only [hg]; exact (abs_sub _ _).trans (by linarith)
    have hgi : Integrable g P := hbdint g _ ((hsm k).sub aestronglyMeasurable_const) hgb
    have hgM : ∀ j, Integrable (g * M j) P := fun j =>
      hbdint _ ((C + |c|) * C) ((hsm k).sub aestronglyMeasurable_const |>.mul (hsm j))
        (by filter_upwards [hgb, hbd j] with x h1 h2
            rw [Pi.mul_apply, abs_mul]
            exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith [abs_nonneg (g x)]))
    have hcross : ∫ x, g x * Δ x ∂P = 0 := by
      have e1 : ∫ x, g x * M (k + 1) x ∂P = ∫ x, g x * M k x ∂P := by
        have h1 := integral_condExp (μ := P) (f := g * M (k + 1)) (ℱ.le k)
        have h2 := condExp_mul_of_stronglyMeasurable_left (m := ℱ k) (μ := P) hgsm (hgM (k + 1))
          (hint (k + 1))
        have h3 := hM.condExp_ae_eq (Nat.le_succ k)
        show ∫ x, (g * M (k + 1)) x ∂P = ∫ x, (g * M k) x ∂P
        rw [← h1, integral_congr_ae (h2.trans (h3.mono fun x hx => by
          simp only [Pi.mul_apply]; rw [hx]))]
        rfl
      have : (fun x => g x * Δ x) = fun x => g x * M (k + 1) x - g x * M k x := by
        funext x; simp only [hΔ]; ring
      rw [this]
      show ∫ x, (g * M (k + 1)) x - (g * M k) x ∂P = 0
      rw [integral_sub (hgM (k + 1)) (hgM k)]
      show ∫ x, g x * M (k + 1) x ∂P - ∫ x, g x * M k x ∂P = 0
      rw [e1, sub_self]
    have hΔb : ∀ᵐ x ∂P, Δ x ^ 2 ≤ 4 := (hinc k).mono fun x hx => by
      simp only [hΔ]
      have := abs_nonneg (M (k + 1) x - M k x)
      nlinarith [sq_abs (M (k + 1) x - M k x)]
    have hΔi : Integrable (fun x => Δ x ^ 2) P :=
      hbdint _ 4 (((hsm (k + 1)).sub (hsm k)).pow 2) (hΔb.mono fun x hx => by
        rw [abs_of_nonneg (sq_nonneg _)]; exact hx)
    have hg2 : Integrable (fun x => g x ^ 2) P :=
      hbdint _ ((C + |c|) ^ 2) (((hsm k).sub aestronglyMeasurable_const).pow 2)
        (hgb.mono fun x hx => by
          rw [abs_of_nonneg (sq_nonneg _)]
          nlinarith [abs_nonneg (g x), sq_abs (g x)])
    have hgΔ : Integrable (fun x => g x * Δ x) P := by
      have : (fun x => g x * Δ x) = g * M (k + 1) - g * M k := by
        funext x; simp only [hΔ, Pi.sub_apply, Pi.mul_apply]; ring
      rw [this]; exact (hgM (k + 1)).sub (hgM k)
    have hexp : (fun x => (M (k + 1) x - c) ^ 2) =
        fun x => (g x ^ 2 + 2 * (g x * Δ x)) + Δ x ^ 2 := by
      funext x; simp only [hg, hΔ]; ring
    have hA : Integrable (fun x => g x ^ 2 + 2 * (g x * Δ x)) P := hg2.add (hgΔ.const_mul 2)
    have hB : Integrable (fun x => 2 * (g x * Δ x)) P := hgΔ.const_mul 2
    rw [hexp, integral_add hA hΔi, integral_add hg2 hB, integral_const_mul, hcross]
    have h4 : ∫ x, Δ x ^ 2 ∂P ≤ 4 := by
      calc ∫ x, Δ x ^ 2 ∂P ≤ ∫ _x, (4 : ℝ) ∂P := integral_mono_ae hΔi (integrable_const _) hΔb
        _ = 4 := by simp
    push_cast
    have : ∫ x, g x ^ 2 ∂P ≤ 4 * k := ih
    linarith

/-- **l.620**: for a fixed valid initial stack `S₀` and `N`, `Var[𝒞_N] = N` and
`Var[𝒟_N] ≤ 4N`. -/
theorem _root_.Sheffield.variance_C_D (p : unitInterval) (S₀ : EStack) (hS₀ : S₀.Valid) (N : ℕ) :
    variance (fun X => (S₀.Cfrom X N : ℝ)) (mu p) = N ∧
      variance (fun X => (S₀.Dfrom X N : ℝ)) (mu p) ≤ 4 * N := by
  constructor
  · have hfun : (fun X => (S₀.Cfrom X N : ℝ)) =
        fun X => (∑ k ∈ Finset.Ioc (0 : ℤ) N, (((X k).cnt : ℤ) : ℝ)) + (S₀.tip.2 : ℝ) := by
      funext X
      have h := Gen.Cfrom_eq S₀ hS₀ X N
      rw [← rmk_Cwalk_eq]
      have : S₀.Cfrom X N = Cwalk X N + S₀.tip.2 := by omega
      rw [this]; push_cast; ring
    have hm : Measurable fun X : Seq => ∑ k ∈ Finset.Ioc (0 : ℤ) N, (((X k).cnt : ℤ) : ℝ) :=
      Finset.measurable_sum _ fun k _ =>
        (Measurable.of_discrete (f := fun s : Sym => ((s.cnt : ℤ) : ℝ))).comp (measurable_pi_apply k)
    rw [hfun, variance_add_const hm.aestronglyMeasurable]
    have := rmk_variance_Cwalk p N
    rw [show (fun X => (Cwalk X N : ℝ)) =
      fun X => ∑ k ∈ Finset.Ioc (0 : ℤ) N, (((X k).cnt : ℤ) : ℝ) from funext fun X =>
        rmk_Cwalk_eq X N] at this
    exact this
  · set f : Seq → ℝ := fun X => (S₀.Dfrom X N : ℝ) with hf
    obtain ⟨hmart, hinc, hN⟩ := condexpbound p S₀ hS₀ N
    set M : ℕ → Seq → ℝ := fun k => (mu p)[f | posFiltration k] with hMdef
    have hfm : Measurable f := (Dfrom_meas S₀ N).mono (posFiltration.le N) le_rfl
    set R : ℝ≥0 := ⟨|(S₀.tip.1 : ℝ)| + N, by positivity⟩ with hR
    have hbd : ∀ k, ∀ᵐ x ∂(mu p), |M k x| ≤ (R : ℝ) := fun k =>
      ae_bdd_condExp_of_ae_bdd (ae_of_all _ fun X => Dfrom_abs_le hS₀ X N)
    have h0 : M 0 =ᵐ[mu p] fun _ => ∫ X, f X ∂(mu p) := by
      refine Eventually.of_forall fun X => ?_
      show (mu p)[f | posFiltration 0] X = _
      rw [rmk2_posF_zero, condExp_bot']
      simp
    have key := rmk2_mart_sq_le posFiltration M hmart R hbd hinc _ h0 N
    rw [variance_eq_integral hfm.aemeasurable]
    have : (fun X => (f X - ∫ X, f X ∂(mu p)) ^ 2) =ᵐ[mu p]
        fun X => (M N X - ∫ X, f X ∂(mu p)) ^ 2 := hN.mono fun X hX => by
      show (f X - _) ^ 2 = ((mu p)[fun X => (S₀.Dfrom X N : ℝ) | posFiltration N] X - _) ^ 2
      rw [hX]
    rw [integral_congr_ae this]
    exact key

/-! ## The DFS structure of the tour of a spanning tree -/

section DFS2

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)

/-- The open tree edges at time `t`: first visits `q < t` of a `T`-edge whose second visit is at
time `≥ t` (the hamburgers on the stack). -/
def rmkOpen (T : Finset D) (r : D) (t : ℕ) : Finset ℕ :=
  (Finset.range t).filter (fun q => q < pt M T r q ∧ (M.tour T)^[q] r ∈ T ∧ t ≤ pt M T r q)

/-- The vertex of `M` at time `s`. -/
def rmkVq (T : Finset D) (r : D) (s : ℕ) : QV M := Quot.mk _ ((M.tour T)^[s] r)

variable (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T) (r : D)
include hM hT

lemma rmk2_basic :
    (∀ i, pt M T r i < Fintype.card D) ∧
    (∀ i, (M.tour T)^[pt M T r i] r = M.α ((M.tour T)^[i] r)) ∧
    (∀ i < Fintype.card D, pt M T r (pt M T r i) = i) ∧ (∀ i, pt M T r i ≠ i) ∧
    (∀ x, M.α x ∈ T ↔ x ∈ T) :=
  ⟨fun i => pt_lt M hM T hT r i, fun i => (partner_spec (tour_seqFacts M hM T hT r) i).2,
    fun i hi => pt_pt M hM T hT r hi, fun i => partner_ne (tour_seqFacts M hM T hT r),
    rmk_memT_alpha hM.2.1 hT.1⟩

lemma rmk2_open_notT (t : ℕ) (ht : t < Fintype.card D) (h : (M.tour T)^[t] r ∉ T) :
    rmkOpen M T r (t + 1) = rmkOpen M T r t := by
  obtain ⟨hpN, hpd, hpp, hpne, hmem⟩ := rmk2_basic M hM T hT r
  ext q
  simp only [rmkOpen, Finset.mem_filter, Finset.mem_range]
  have hpq : ∀ q, (M.tour T)^[q] r ∈ T → pt M T r q ≠ t := fun q hq he => by
    apply h; rw [← he, hpd]; exact (hmem _).2 hq
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have : q ≠ t := fun e => h (e ▸ h3)
    exact ⟨by omega, h2, h3, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have := hpq q h3
    exact ⟨by omega, h2, h3, by omega⟩

lemma rmk2_open_H (t : ℕ) (ht : t < Fintype.card D) (h : (M.tour T)^[t] r ∈ T)
    (hlt : t < pt M T r t) : rmkOpen M T r (t + 1) = insert t (rmkOpen M T r t) := by
  obtain ⟨hpN, hpd, hpp, hpne, hmem⟩ := rmk2_basic M hM T hT r
  ext q
  simp only [rmkOpen, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases Nat.lt_or_ge q t with hq | hq
    · exact Or.inr ⟨hq, h2, h3, by omega⟩
    · exact Or.inl (by omega)
  · rintro (rfl | ⟨h1, h2, h3, h4⟩)
    · exact ⟨by omega, hlt, h, by omega⟩
    · have : pt M T r q ≠ t := fun e => by
        have := hpp q (by omega); rw [e] at this; omega
      exact ⟨by omega, h2, h3, by omega⟩

lemma rmk2_open_h (t : ℕ) (ht : t < Fintype.card D) (h : (M.tour T)^[t] r ∈ T)
    (hlt : pt M T r t < t) : rmkOpen M T r (t + 1) = rmkOpen M T r (pt M T r t) := by
  obtain ⟨hpN, hpd, hpp, hpne, hmem⟩ := rmk2_basic M hM T hT r
  set q0 := pt M T r t with hq0
  have hq0T : (M.tour T)^[q0] r ∈ T := by rw [hq0, hpd]; exact (hmem _).2 h
  have hpq0 : pt M T r q0 = t := hpp t ht
  ext q
  simp only [rmkOpen, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h2, h3, by omega⟩
    by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with hlt' | heq
    · have hqt : q ≠ t := fun e => by rw [e] at h2; omega
      have := noncross_tree M hM T hT r q0 q (hpN t) hlt' (by omega) hq0T h3
      omega
    · rw [← heq] at h4; omega
  · rintro ⟨h1, h2, h3, h4⟩
    have hne : pt M T r q ≠ q0 := fun e => by
      have := hpp q (by have := hpN q0; omega); rw [e, hpq0] at this; omega
    have := noncross_tree M hM T hT r q q0 (by have := hpN q0; omega) h1 (by omega) h3 hq0T
    exact ⟨by omega, h2, h3, by omega⟩

lemma rmk2_vq_step (t : ℕ) :
    ((M.tour T)^[t] r ∉ T → rmkVq M T r (t + 1) = rmkVq M T r t) ∧
      ((M.tour T)^[t] r ∈ T → rmkVq M T r (t + 1) = rmkVq M T r (pt M T r t)) := by
  obtain ⟨hpN, hpd, hpp, hpne, hmem⟩ := rmk2_basic M hM T hT r
  have hs : (M.tour T)^[t + 1] r = M.tour T ((M.tour T)^[t] r) := Function.iterate_succ_apply' _ _ _
  constructor
  · intro h
    unfold rmkVq; rw [hs]; simp only [tour, if_neg h]
    exact (Quot.sound (r := fun a b : D => M.σ a = b) rfl).symm
  · intro h
    unfold rmkVq; rw [hs, hpd]; simp only [tour, if_pos h]
    exact (Quot.sound (r := fun a b : D => M.σ a = b) rfl).symm

/-- The stack-top invariant. -/
def RmkInv (t : ℕ) : Prop :=
  (rmkOpen M T r t = ∅ ∧ rmkVq M T r t = rmkVq M T r 0) ∨
    ∃ q ∈ rmkOpen M T r t, (∀ q' ∈ rmkOpen M T r t, q' ≤ q) ∧
      rmkVq M T r t = rmkVq M T r (q + 1)

omit hM hT in
lemma rmk2_inv_congr {t t' : ℕ} (ho : rmkOpen M T r t = rmkOpen M T r t')
    (hv : rmkVq M T r t = rmkVq M T r t') (h : RmkInv M T r t') : RmkInv M T r t := by
  unfold RmkInv at *
  rw [ho, hv]; exact h

lemma rmk2_inv : ∀ t ≤ Fintype.card D, RmkInv M T r t := by
  obtain ⟨hpN, hpd, hpp, hpne, hmem⟩ := rmk2_basic M hM T hT r
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro htN
    rcases t with _ | t
    · left; exact ⟨by simp [rmkOpen], rfl⟩
    · have ht : t < Fintype.card D := by omega
      obtain ⟨hs1, hs2⟩ := rmk2_vq_step M hM T hT r t
      by_cases hT' : (M.tour T)^[t] r ∈ T
      · rcases Nat.lt_or_gt_of_ne (hpne t) with hlt | hlt
        · exact rmk2_inv_congr M T r (rmk2_open_h M hM T hT r t ht hT' hlt) (hs2 hT')
            (ih _ (by omega) (by omega))
        · right
          refine ⟨t, ?_, ?_, rfl⟩
          · rw [rmk2_open_H M hM T hT r t ht hT' hlt]; exact Finset.mem_insert_self _ _
          · intro q' hq'
            simp only [rmkOpen, Finset.mem_filter, Finset.mem_range] at hq'
            omega
      · exact rmk2_inv_congr M T r (rmk2_open_notT M hM T hT r t ht hT') (hs1 hT')
          (ih _ (by omega) (by omega))

open Classical in
/-- The vertex counting of the tour (new vertices exactly at hamburger steps). -/
lemma rmk2_vcount : ∀ k ≤ Fintype.card D,
    ((Finset.range (k + 1)).image (rmkVq M T r)).card =
      1 + ((Finset.range k).filter
        (fun i => i < pt M T r i ∧ (M.tour T)^[i] r ∈ T)).card := by
  classical
  obtain ⟨hpN, hpd, hpp, hpne, hmem⟩ := rmk2_basic M hM T hT r
  have hS := tour_seqFacts M hM T hT r
  haveI : Fintype (QV M) := Fintype.ofFinite _
  refine rmk_dfs_count (rmkVq M T r) (Fintype.card D) _ (fun i hi hPi => ?_) ?_
  · obtain ⟨hs1, hs2⟩ := rmk2_vq_step M hM T hT r i
    by_cases h : (M.tour T)^[i] r ∈ T
    · have hlt : pt M T r i < i := by
        rcases Nat.lt_or_gt_of_ne (hpne i) with h1 | h1
        · exact h1
        · exact absurd ⟨h1, h⟩ hPi
      exact Finset.mem_image.2 ⟨pt M T r i, by simp; omega, (hs2 h).symm⟩
    · exact Finset.mem_image.2 ⟨i, by simp, (hs1 h).symm⟩
  · have hall : (Finset.range (Fintype.card D + 1)).image (rmkVq M T r) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro v
      induction v using Quot.ind with
      | mk x =>
        obtain ⟨i, hi, hx⟩ := hS.surj x
        exact Finset.mem_image.2 ⟨i, by simp; omega, by unfold rmkVq; rw [hx]⟩
    rw [hall, Finset.card_univ, ← Nat.card_eq_fintype_card]
    have hhalf := darts_half hS (pt M T r) hpd hpN hpp hpne T (fun x hx => hT.1 x hx)
    have hV : Nat.card (QV M) = M.numVertices := rfl
    rw [hV, ← hT.2.2, hhalf]
    have : ((Finset.range (Fintype.card D)).filter
        (fun k => (M.tour T)^[k] r ∈ T ∧ k < pt M T r k)) =
        (Finset.range (Fintype.card D)).filter
        (fun i => i < pt M T r i ∧ (M.tour T)^[i] r ∈ T) := by
      ext i; simp [and_comm]
    rw [this]; omega

open Classical in
lemma rmk2_vnew (q : ℕ) (hq : q < Fintype.card D) (hP : q < pt M T r q ∧ (M.tour T)^[q] r ∈ T) :
    rmkVq M T r (q + 1) ∉ (Finset.range (q + 1)).image (rmkVq M T r) := by
  classical
  intro hmem
  have h1 := rmk2_vcount M hM T hT r (q + 1) (by omega)
  have h2 := rmk2_vcount M hM T hT r q (by omega)
  have hB : (Finset.range (q + 1 + 1)).image (rmkVq M T r) =
      (Finset.range (q + 1)).image (rmkVq M T r) := by
    rw [Finset.range_add_one (n := q + 1), Finset.image_insert, Finset.insert_eq_of_mem hmem]
  have hf : ((Finset.range (q + 1)).filter
        (fun i => i < pt M T r i ∧ (M.tour T)^[i] r ∈ T)).card =
      ((Finset.range q).filter (fun i => i < pt M T r i ∧ (M.tour T)^[i] r ∈ T)).card + 1 := by
    rw [Finset.range_add_one, Finset.filter_insert]
    simp only [hP, and_self, if_true]
    rw [Finset.card_insert_of_notMem (by simp)]
  rw [hB] at h1
  omega

lemma rmk2_vinj (q q' : ℕ) (hq : q < Fintype.card D) (hq' : q' < Fintype.card D)
    (hP : q < pt M T r q ∧ (M.tour T)^[q] r ∈ T) (hP' : q' < pt M T r q' ∧ (M.tour T)^[q'] r ∈ T)
    (h : rmkVq M T r (q + 1) = rmkVq M T r (q' + 1)) : q = q' := by
  classical
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact rmk2_vnew M hM T hT r q' hq' hP' (Finset.mem_image.2 ⟨q + 1, Finset.mem_range.2 (by omega), h⟩)
  · exact rmk2_vnew M hM T hT r q hq hP (Finset.mem_image.2 ⟨q' + 1, Finset.mem_range.2 (by omega), h.symm⟩)

lemma rmk2_vne0 (q : ℕ) (hq : q < Fintype.card D) (hP : q < pt M T r q ∧ (M.tour T)^[q] r ∈ T) :
    rmkVq M T r (q + 1) ≠ rmkVq M T r 0 := by
  classical
  intro h
  exact rmk2_vnew M hM T hT r q hq hP (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), h.symm⟩)

/-- The DFS subtree property: the tour is at the vertex first reached at time `q + 1` only
during `[q + 1, pt q]`. -/
lemma rmk2_subtree (q : ℕ) (hq : q < Fintype.card D)
    (hP : q < pt M T r q ∧ (M.tour T)^[q] r ∈ T) (s : ℕ) (hs : s ≤ Fintype.card D)
    (h : rmkVq M T r s = rmkVq M T r (q + 1)) : q < s ∧ s ≤ pt M T r q := by
  rcases rmk2_inv M hM T hT r s hs with ⟨-, h0⟩ | ⟨q', hq', -, hv⟩
  · exact absurd (h.symm.trans h0) (rmk2_vne0 M hM T hT r q hq hP)
  · simp only [rmkOpen, Finset.mem_filter, Finset.mem_range] at hq'
    have := rmk2_vinj M hM T hT r q' q (by omega) hq ⟨hq'.2.1, hq'.2.2.1⟩ hP (hv.symm.trans h)
    subst this
    exact ⟨hq'.1, hq'.2.2.2⟩

lemma rmk2_cover (s : ℕ) (hs : s ≤ Fintype.card D) :
    rmkVq M T r s = rmkVq M T r 0 ∨ ∃ q, q < s ∧ (q < pt M T r q ∧ (M.tour T)^[q] r ∈ T) ∧
      rmkVq M T r s = rmkVq M T r (q + 1) := by
  rcases rmk2_inv M hM T hT r s hs with ⟨-, h0⟩ | ⟨q', hq', -, hv⟩
  · exact Or.inl h0
  · simp only [rmkOpen, Finset.mem_filter, Finset.mem_range] at hq'
    exact Or.inr ⟨q', hq'.1, ⟨hq'.2.1, hq'.2.2.1⟩, hv⟩

end DFS2

/-! ## Explored region: vertex images and darts -/

section Explore2

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)

/-- The face vertex of `Q` at time `s` (the `F`-endpoint of the `Q`-edge crossed at time `s`). -/
def rmkWF (T : Finset D) (r : D) (s : ℕ) : QF M := Quot.mk _ (M.σ⁻¹ ((M.tour T)^[s] r))

open Classical in
lemma rmk2_Vimg (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T) (r : D)
    (k : ℕ) (hk1 : 1 ≤ k) :
    rmkEV M T '' M.exploredVerts T r k =
      Sum.inl '' ((Finset.range (k + 1)).image (rmkVq M T r) : Set (QV M)) ∪
        Sum.inr '' ((Finset.range (k + 1)).image (rmkWF M T r) : Set (QF M)) := by
  have hinv := hM.2.1
  have hfp := hM.1
  have hTe := hT.1
  have hS := tour_seqFacts M hM T hT r
  set N := Fintype.card D with hN
  set d : ℕ → D := fun i => M.tourDart T r i with hd
  have hdd : ∀ i, M.tourDart T r i = d i := fun i => rfl
  have hsucc : ∀ i, d (i + 1) = M.tour T (d i) := fun i => rmk_tourDart_succ M T r i
  set pp : ℕ → ℕ := pt M T r with hpp
  have hpN : ∀ i, pp i < N := fun i => pt_lt M hM T hT r i
  have hpd : ∀ i, d (pp i) = M.α (d i) := fun i => (partner_spec hS i).2
  have hppp : ∀ i < N, pp (pp i) = i := fun i hi => pt_pt M hM T hT r hi
  have hpne : ∀ i, pp i ≠ i := fun i => partner_ne hS
  have hdinj : ∀ i j, i < N → j < N → d i = d j → i = j := hS.inj
  have hmemα : ∀ x, M.α x ∈ T ↔ x ∈ T := rmk_memT_alpha hinv hTe
  -- the three families of classes
  let wV : ℕ → QV M := fun j => Quot.mk _ (d j)
  let wF : ℕ → QF M := fun j => Quot.mk _ (M.σ⁻¹ (d j))
  have hVσ : ∀ e : D, (Quot.mk _ (M.σ e) : QV M) = Quot.mk _ e := fun e =>
    (Quot.sound (r := fun a b : D => M.σ a = b) (rfl : M.σ e = M.σ e)).symm
  have hVσi : ∀ e : D, (Quot.mk _ (M.σ⁻¹ e) : QV M) = Quot.mk _ e := fun e => by
    rw [← hVσ (M.σ⁻¹ e)]; simp
  have htourT : ∀ i, d i ∈ T → d (i + 1) = M.σ (M.α (d i)) := fun i h => by
    rw [hsucc]; simp [tour, h]
  have htourN : ∀ i, d i ∉ T → d (i + 1) = M.σ (d i) := fun i h => by
    rw [hsucc]; simp [tour, h]
  have hFT : ∀ i, d i ∈ T → wF (i + 1) = wF i := by
    intro i h
    show (Quot.mk _ (M.σ⁻¹ (d (i + 1))) : QF M) = Quot.mk _ (M.σ⁻¹ (d i))
    rw [htourT i h, show M.σ⁻¹ (M.σ (M.α (d i))) = M.α (d i) by simp]
    exact Quot.sound (r := fun a b : D => (M.σ⁻¹ * M.α) a = b) (by simp [Perm.mul_apply, hinv])
  have hFN : ∀ i, d i ∉ T → wF (i + 1) = Quot.mk _ (d i) := by
    intro i h
    show (Quot.mk _ (M.σ⁻¹ (d (i + 1))) : QF M) = _
    rw [htourN i h]; simp
  show rmkEV M T '' M.exploredVerts T r k =
      Sum.inl '' ((Finset.range (k + 1)).image wV : Set (QV M)) ∪
        Sum.inr '' ((Finset.range (k + 1)).image wF : Set (QF M))
  ext v
  simp only [Set.mem_image, Set.mem_union, Finset.coe_image, Finset.coe_range, Set.mem_Iio]
  constructor
  · rintro ⟨_, ⟨y, rfl, hy⟩, rfl⟩
    obtain ⟨i, hi, hyi⟩ := (rmk_inExplored_iff M hinv T hTe r k y).1 hy
    rcases (rmk_diag_eq_iff M hinv T hTe _ y).1 hyi with rfl | rfl | rfl
    · rw [rmk_EV_G]
      by_cases h : d i ∈ T
      · rw [if_pos h]; exact Or.inl ⟨_, ⟨i, by omega, rfl⟩, rfl⟩
      · rw [if_neg h]; exact Or.inr ⟨_, ⟨i + 1, by omega, hFN i h⟩, rfl⟩
    · rw [rmk_EV_R]; exact Or.inr ⟨_, ⟨i, by omega, rfl⟩, rfl⟩
    · rw [rmk_EV_L, hVσi, ← hsucc]; exact Or.inl ⟨_, ⟨i + 1, by omega, rfl⟩, rfl⟩
  · have hmk : ∀ i < k, ∀ y, rmkDiag M T y = d i → ∃ x, x ∈ M.exploredVerts T r k ∧
        rmkEV M T x = rmkEV M T (Quot.mk _ y) := fun i hi y hy =>
      ⟨_, ⟨y, rfl, (rmk_inExplored_iff M hinv T hTe r k y).2 ⟨i, hi, hy⟩⟩, rfl⟩
    rintro (⟨_, ⟨j, hj, rfl⟩, rfl⟩ | ⟨_, ⟨j, hj, rfl⟩, rfl⟩)
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · by_cases h : d 0 ∈ T
        · obtain ⟨x, hx, hxe⟩ := hmk 0 (by omega) (Sum.inr (d 0)) rfl
          exact ⟨x, hx, by rw [hxe, rmk_EV_G, if_pos h]⟩
        · obtain ⟨x, hx, hxe⟩ := hmk 0 (by omega) (Sum.inl (Sum.inl (M.σ⁻¹ (d 1))))
            (by rw [hsucc]; exact rmk_diag_L_next M hinv T hTe _)
          refine ⟨x, hx, ?_⟩
          rw [hxe, rmk_EV_L, hVσi, htourN 0 h, hVσ]
      · obtain ⟨x, hx, hxe⟩ := hmk (j - 1) (by omega) (Sum.inl (Sum.inl (M.σ⁻¹ (d j))))
          (by rw [show j = j - 1 + 1 by omega, hsucc, Nat.sub_add_cancel hj0]
              exact rmk_diag_L_next M hinv T hTe _)
        exact ⟨x, hx, by rw [hxe, rmk_EV_L, hVσi]⟩
    · rcases Nat.lt_or_ge j k with hjk | hjk
      · obtain ⟨x, hx, hxe⟩ := hmk j hjk (Sum.inl (Sum.inr (M.σ⁻¹ (d j)))) (by simp [rmkDiag])
        exact ⟨x, hx, by rw [hxe, rmk_EV_R]⟩
      · have hjk' : j = (k - 1) + 1 := by omega
        by_cases h : d (k - 1) ∈ T
        · obtain ⟨x, hx, hxe⟩ := hmk (k - 1) (by omega) (Sum.inl (Sum.inr (M.σ⁻¹ (d (k - 1)))))
            (by simp [rmkDiag])
          refine ⟨x, hx, ?_⟩
          rw [hxe, rmk_EV_R, hjk']
          exact congrArg Sum.inr (hFT (k - 1) h).symm
        · obtain ⟨x, hx, hxe⟩ := hmk (k - 1) (by omega) (Sum.inr (d (k - 1))) rfl
          refine ⟨x, hx, ?_⟩
          rw [hxe, rmk_EV_G, if_neg h, hjk']
          exact congrArg Sum.inr (hFN (k - 1) h).symm

end Explore2

/-! ## Small facts, the dual side -/

section Facts2

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)

lemma rmk2_alpha_inv (hinv : ∀ d, M.α (M.α d) = d) : M.α⁻¹ = M.α := by
  ext x; rw [Equiv.Perm.inv_eq_iff_eq, hinv]

lemma rmk2_QF_iff (hinv : ∀ d, M.α (M.α d) = d) (x y : D) :
    (Quot.mk _ (M.σ⁻¹ x) : QF M) = Quot.mk _ (M.σ⁻¹ y) ↔
      (Quot.mk _ x : QV M.dual) = Quot.mk _ y := by
  have e : M.σ * (M.σ⁻¹ * M.α) * M.σ⁻¹ = (M.σ * M.α)⁻¹ := by
    rw [mul_inv_rev, rmk2_alpha_inv M hinv, ← mul_assoc, mul_inv_cancel, one_mul]
  have key : (M.σ⁻¹ * M.α).SameCycle (M.σ⁻¹ x) (M.σ⁻¹ y) ↔ (M.σ * M.α).SameCycle x y := by
    rw [← Equiv.Perm.sameCycle_conj (g := M.σ), e, Equiv.Perm.sameCycle_inv]
  constructor
  · intro h
    have h1 := Quot.eqvGen_exact h
    rw [← rmk_sameCycle_iff, key] at h1
    exact Quot.eqvGen_sound ((rmk_sameCycle_iff (M.σ * M.α) _ _).1 h1)
  · intro h
    have h1 : EqvGen (fun a b : D => (M.σ * M.α) a = b) x y := Quot.eqvGen_exact h
    rw [← rmk_sameCycle_iff, ← key] at h1
    exact Quot.eqvGen_sound ((rmk_sameCycle_iff _ _ _).1 h1)

variable (T : Finset D) (r : D)

lemma rmk2_iter_succ (s : ℕ) :
    (M.tour T)^[s + 1] r = M.tour T ((M.tour T)^[s] r) := Function.iterate_succ_apply' _ _ _

lemma rmk2_vq_sigma (e : D) : (Quot.mk _ (M.σ e) : QV M) = Quot.mk _ e :=
  (Quot.sound (r := fun a b : D => M.σ a = b) rfl).symm

lemma rmk2_vq_sigmaInv (e : D) : (Quot.mk _ (M.σ⁻¹ e) : QV M) = Quot.mk _ e := by
  rw [← rmk2_vq_sigma M (M.σ⁻¹ e)]; simp

lemma rmk2_wF_succN (t : ℕ) (h : (M.tour T)^[t] r ∉ T) :
    rmkWF M T r (t + 1) = Quot.mk _ ((M.tour T)^[t] r) := by
  unfold rmkWF
  rw [rmk2_iter_succ, show M.tour T ((M.tour T)^[t] r) = M.σ ((M.tour T)^[t] r) by simp [tour, h]]
  congr 1; simp

lemma rmk2_wF_succT (hinv : ∀ d, M.α (M.α d) = d) (t : ℕ) (h : (M.tour T)^[t] r ∈ T) :
    rmkWF M T r (t + 1) = rmkWF M T r t := by
  unfold rmkWF
  rw [rmk2_iter_succ,
    show M.tour T ((M.tour T)^[t] r) = M.σ (M.α ((M.tour T)^[t] r)) by simp [tour, h], show M.σ⁻¹ (M.σ (M.α ((M.tour T)^[t] r))) = M.α ((M.tour T)^[t] r) by simp]
  exact Quot.sound (r := fun a b : D => (M.σ⁻¹ * M.α) a = b) (by simp [Perm.mul_apply, hinv])

lemma rmk2_QF_alpha (x : D) :
    (Quot.mk _ (M.σ⁻¹ (M.α x)) : QF M) = Quot.mk _ x :=
  (Quot.sound (r := fun a b : D => (M.σ⁻¹ * M.α) a = b) rfl).symm

end Facts2

section DualSide

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
variable (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T) (r : D)
include hM hT

lemma rmk2_wF_eq_iff (s s' : ℕ) :
    rmkWF M T r s = rmkWF M T r s' ↔
      rmkVq M.dual (Finset.univ \ T) r s = rmkVq M.dual (Finset.univ \ T) r s' := by
  unfold rmkWF rmkVq
  rw [dual_tour M hM.2.1 T]
  exact rmk2_QF_iff M hM.2.1 _ _

lemma rmk2_dualP (q : ℕ) (hP : q < pt M T r q ∧ (M.tour T)^[q] r ∉ T) :
    q < pt M.dual (Finset.univ \ T) r q ∧
      (M.dual.tour (Finset.univ \ T))^[q] r ∈ Finset.univ \ T := by
  rw [pt_dual M hM.2.1 T r, dual_tour M hM.2.1 T]
  exact ⟨hP.1, by simpa using hP.2⟩

lemma rmk2_Fsubtree (q : ℕ) (hq : q < Fintype.card D)
    (hP : q < pt M T r q ∧ (M.tour T)^[q] r ∉ T) (s : ℕ) (hs : s ≤ Fintype.card D)
    (h : rmkWF M T r s = rmkWF M T r (q + 1)) : q < s ∧ s ≤ pt M T r q := by
  have := rmk2_subtree M.dual (dual_isPlanar M hM) (Finset.univ \ T) (dual_spanningTree M hM T hT)
    r q hq (rmk2_dualP M hM T hT r q hP) s hs ((rmk2_wF_eq_iff M hM T hT r s (q + 1)).1 h)
  rwa [pt_dual M hM.2.1 T r] at this

lemma rmk2_Finj (q q' : ℕ) (hq : q < Fintype.card D) (hq' : q' < Fintype.card D)
    (hP : q < pt M T r q ∧ (M.tour T)^[q] r ∉ T) (hP' : q' < pt M T r q' ∧ (M.tour T)^[q'] r ∉ T)
    (h : rmkWF M T r (q + 1) = rmkWF M T r (q' + 1)) : q = q' :=
  rmk2_vinj M.dual (dual_isPlanar M hM) (Finset.univ \ T) (dual_spanningTree M hM T hT) r q q' hq
    hq' (rmk2_dualP M hM T hT r q hP) (rmk2_dualP M hM T hT r q' hP')
    ((rmk2_wF_eq_iff M hM T hT r _ _).1 h)

lemma rmk2_Fne0 (q : ℕ) (hq : q < Fintype.card D) (hP : q < pt M T r q ∧ (M.tour T)^[q] r ∉ T) :
    rmkWF M T r (q + 1) ≠ rmkWF M T r 0 := fun h =>
  rmk2_vne0 M.dual (dual_isPlanar M hM) (Finset.univ \ T) (dual_spanningTree M hM T hT) r q hq
    (rmk2_dualP M hM T hT r q hP) ((rmk2_wF_eq_iff M hM T hT r _ _).1 h)

lemma rmk2_Fnew (q : ℕ) (hq : q < Fintype.card D) (hP : q < pt M T r q ∧ (M.tour T)^[q] r ∉ T)
    (t : ℕ) (ht : t ≤ q) : rmkWF M T r (q + 1) ≠ rmkWF M T r t := by
  classical
  intro h
  exact rmk2_vnew M.dual (dual_isPlanar M hM) (Finset.univ \ T) (dual_spanningTree M hM T hT) r q
    hq (rmk2_dualP M hM T hT r q hP)
    (Finset.mem_image.2 ⟨t, Finset.mem_range.2 (by omega),
      ((rmk2_wF_eq_iff M hM T hT r _ _).1 h).symm⟩)

lemma rmk2_Vnew' (q : ℕ) (hq : q < Fintype.card D) (hP : q < pt M T r q ∧ (M.tour T)^[q] r ∈ T)
    (t : ℕ) (ht : t ≤ q) : rmkVq M T r (q + 1) ≠ rmkVq M T r t := by
  classical
  intro h
  exact rmk2_vnew M hM T hT r q hq hP (Finset.mem_image.2 ⟨t, Finset.mem_range.2 (by omega), h.symm⟩)

lemma rmk2_Fcover (s : ℕ) (hs : s ≤ Fintype.card D) :
    rmkWF M T r s = rmkWF M T r 0 ∨ ∃ q, q < s ∧ (q < pt M T r q ∧ (M.tour T)^[q] r ∉ T) ∧
      rmkWF M T r s = rmkWF M T r (q + 1) := by
  rcases rmk2_cover M.dual (dual_isPlanar M hM) (Finset.univ \ T) (dual_spanningTree M hM T hT) r s
    hs with h | ⟨q, hq, hP, h⟩
  · exact Or.inl ((rmk2_wF_eq_iff M hM T hT r _ _).2 h)
  · rw [pt_dual M hM.2.1 T r, dual_tour M hM.2.1 T] at hP
    exact Or.inr ⟨q, hq, ⟨hP.1, by simpa using hP.2⟩, (rmk2_wF_eq_iff M hM T hT r _ _).2 h⟩

lemma rmk2_burger_iff (i : ℕ) (hi : i < Fintype.card D) :
    (∃ b, (M.mullinWord r T)[i]? = some (.burger b)) ↔ i < pt M T r i := by
  rw [mullinWord_eq M hM r T hT, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.some.injEq, symAt]
  constructor
  · rintro ⟨b, hb⟩
    by_contra h; rw [if_neg h] at hb; cases hb
  · intro h; exact ⟨_, by rw [if_pos h]⟩

lemma rmk2_finMatch (i j : ℕ) (h : FinMatch (M.mullinWord r T) i j) :
    j < Fintype.card D ∧ i < j ∧ pt M T r i = j :=
  ((mullin_final M hM r T hT).2.2 i j).1 h

end DualSide

/-! ## (b) Burgers, vertices and the explored region -/

section Explore3

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
variable (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T) (r : D)
include hM hT

lemma rmk2_inExplored_mono {k k' : ℕ} (hk : k ≤ k') {x : (D ⊕ D) ⊕ D}
    (h : M.InExplored T r k x) : M.InExplored T r k' x := by
  rw [rmk_inExplored_iff M hM.2.1 T hT.1] at h ⊢
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, by omega, h⟩

lemma rmk2_allV (q : ℕ) (hq : q < Fintype.card D)
    (hP : q < pt M T r q ∧ (M.tour T)^[q] r ∈ T) (x : (D ⊕ D) ⊕ D)
    (hx : rmkEV M T (Quot.mk _ x) = Sum.inl (rmkVq M T r (q + 1))) :
    M.InExplored T r (pt M T r q + 1) x := by
  have hinv := hM.2.1
  have hTe := hT.1
  have hS := tour_seqFacts M hM T hT r
  rw [rmk_inExplored_iff M hinv T hTe]
  rcases x with (e | e) | d
  · rw [rmk_EV_L] at hx
    have he := Sum.inl_injective hx
    obtain ⟨s, hs, hds⟩ := hS.surj (M.σ e)
    have hds' : (M.tour T)^[s] r = M.σ e := hds
    have hvs : rmkVq M T r s = rmkVq M T r (q + 1) := by
      unfold rmkVq; rw [hds', rmk2_vq_sigma]; exact he
    obtain ⟨h1, h2⟩ := rmk2_subtree M hM T hT r q hq hP s hs.le hvs
    refine ⟨s - 1, by omega, ?_⟩
    have hs1 : s = (s - 1) + 1 := by omega
    have : e = M.σ⁻¹ (M.tour T (M.tourDart T r (s - 1))) := by
      rw [← rmk_tourDart_succ, ← hs1]
      show e = M.σ⁻¹ ((M.tour T)^[s] r)
      rw [hds']; simp
    rw [this]; exact rmk_diag_L_next M hinv T hTe _
  · rw [rmk_EV_R] at hx; cases hx
  · rw [rmk_EV_G] at hx
    by_cases hd : d ∈ T
    · rw [if_pos hd] at hx
      have he := Sum.inl_injective hx
      obtain ⟨s, hs, hds⟩ := hS.surj d
      have hds' : (M.tour T)^[s] r = d := hds
      have hvs : rmkVq M T r s = rmkVq M T r (q + 1) := by
        unfold rmkVq; rw [hds']; exact he
      obtain ⟨h1, h2⟩ := rmk2_subtree M hM T hT r q hq hP s hs.le hvs
      exact ⟨s, by omega, hds'.symm⟩
    · rw [if_neg hd] at hx; cases hx

lemma rmk2_allF (q : ℕ) (hq : q < Fintype.card D)
    (hP : q < pt M T r q ∧ (M.tour T)^[q] r ∉ T) (x : (D ⊕ D) ⊕ D)
    (hx : rmkEV M T (Quot.mk _ x) = Sum.inr (rmkWF M T r (q + 1))) :
    M.InExplored T r (pt M T r q + 1) x := by
  have hinv := hM.2.1
  have hTe := hT.1
  have hS := tour_seqFacts M hM T hT r
  rw [rmk_inExplored_iff M hinv T hTe]
  rcases x with (e | e) | d
  · rw [rmk_EV_L] at hx; cases hx
  · rw [rmk_EV_R] at hx
    have he := Sum.inr_injective hx
    obtain ⟨s, hs, hds⟩ := hS.surj (M.σ e)
    have hds' : (M.tour T)^[s] r = M.σ e := hds
    have hvs : rmkWF M T r s = rmkWF M T r (q + 1) := by
      unfold rmkWF; rw [hds', show M.σ⁻¹ (M.σ e) = e by simp]; exact he
    obtain ⟨h1, h2⟩ := rmk2_Fsubtree M hM T hT r q hq hP s hs.le hvs
    exact ⟨s, by omega, hds'.symm⟩
  · rw [rmk_EV_G] at hx
    by_cases hd : d ∈ T
    · rw [if_pos hd] at hx; cases hx
    · rw [if_neg hd] at hx
      have he := Sum.inr_injective hx
      obtain ⟨t, ht, hdt⟩ := hS.surj d
      have hdt' : (M.tour T)^[t] r = d := hdt
      have hvs : rmkWF M T r (t + 1) = rmkWF M T r (q + 1) := by
        rw [rmk2_wF_succN M T r t (by rw [hdt']; exact hd), hdt']; exact he
      obtain ⟨h1, h2⟩ := rmk2_Fsubtree M hM T hT r q hq hP (t + 1) (by omega) hvs
      exact ⟨t, by omega, hdt'.symm⟩

lemma rmk2_EV_burger (i : ℕ) :
    rmkEV M T (M.burgerVert T r i) = if (M.tour T)^[i] r ∈ T then
      Sum.inl (rmkVq M T r (i + 1)) else Sum.inr (rmkWF M T r (i + 1)) := by
  unfold burgerVert
  by_cases h : M.tourDart T r i ∈ T
  · have h' : (M.tour T)^[i] r ∈ T := h
    rw [if_pos h, if_pos h', rmk_EV_L, rmk2_vq_sigmaInv]; rfl
  · have h' : (M.tour T)^[i] r ∉ T := h
    rw [if_neg h, if_neg h', rmk_EV_R]; rfl

end Explore3

/-- **l.814, burgers and vertices.** With `T` a spanning tree and `w` its Mullin word: a burger
produced at step `i` is added the first time its vertex is part of `U_k` (it is a vertex of
`U_{i+1}` but not of `U_i`), and if it is ordered at step `j` (`FinMatch w i j`), then this is the
first time its vertex lies in the interior of `U_k` (it is interior to `U_{j+1}` but not to
`U_j`). Brute-force checked for all tree-rooted planar maps with at most 4 edges. -/
theorem _root_.Sheffield.explored_add_order {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T) (r : D) (i : ℕ)
    (hi : i < Fintype.card D) (hb : ∃ b, (M.mullinWord r T)[i]? = some (.burger b)) :
    (M.burgerVert T r i ∈ M.exploredVerts T r (i + 1) ∧
        M.burgerVert T r i ∉ M.exploredVerts T r i) ∧
      ∀ j, FinMatch (M.mullinWord r T) i j →
        M.burgerVert T r i ∈ M.exploredInterior T r (j + 1) ∧
          M.burgerVert T r i ∉ M.exploredInterior T r j := by
  classical
  have hinv := hM.2.1
  have hTe := hT.1
  have hS := tour_seqFacts M hM T hT r
  have hlt : i < pt M T r i := (rmk2_burger_iff M hM T hT r i hi).1 hb
  have hEVb := rmk2_EV_burger M hM T hT r i
  have hmem : M.burgerVert T r i ∈ M.exploredVerts T r (i + 1) := by
    by_cases h : (M.tour T)^[i] r ∈ T
    · refine ⟨Sum.inl (Sum.inl (M.σ⁻¹ (M.tourDart T r (i + 1)))), ?_, ?_⟩
      · have h' : M.tourDart T r i ∈ T := h
        unfold burgerVert; rw [if_pos h']
      · rw [rmk_inExplored_iff M hinv T hTe]
        exact ⟨i, by omega, by rw [rmk_tourDart_succ]; exact rmk_diag_L_next M hinv T hTe _⟩
    · refine ⟨Sum.inr (M.tourDart T r i), ?_, ?_⟩
      · have h' : M.tourDart T r i ∉ T := h
        unfold burgerVert
        rw [if_neg h']
        have : M.σ⁻¹ (M.tourDart T r (i + 1)) = M.tourDart T r i := by
          rw [rmk_tourDart_succ]; simp [tour, h, CombMap.tourDart]
        rw [this]
        exact (Quot.sound (r := fun x y : (D ⊕ D) ⊕ D => (M.tri T).σ x = y)
          (show (M.tri T).σ (Sum.inl (Sum.inr (M.tourDart T r i))) = Sum.inr (M.tourDart T r i) by
            rw [rmk_tri_σ_R, if_neg h'])).symm
      · rw [rmk_inExplored_iff M hinv T hTe]; exact ⟨i, by omega, rfl⟩
  refine ⟨⟨hmem, ?_⟩, fun j hj => ?_⟩
  · intro hv
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · obtain ⟨x, -, hx⟩ := hv
      rw [rmk_inExplored_iff M hinv T hTe] at hx
      obtain ⟨t, ht, -⟩ := hx; omega
    · have hv' : rmkEV M T (M.burgerVert T r i) ∈ rmkEV M T '' M.exploredVerts T r i := ⟨_, hv, rfl⟩
      rw [rmk2_Vimg M hM T hT r i hi0, hEVb] at hv'
      by_cases h : (M.tour T)^[i] r ∈ T
      · rw [if_pos h] at hv'
        rcases hv' with ⟨a, ha, hae⟩ | ⟨a, ha, hae⟩
        · obtain ⟨t, ht, hta⟩ := Finset.mem_image.1 ha
          rw [Finset.mem_range] at ht
          have := Sum.inl_injective hae
          exact rmk2_Vnew' M hM T hT r i hi ⟨hlt, h⟩ t (by omega) (this.symm.trans hta.symm)
        · cases hae
      · rw [if_neg h] at hv'
        rcases hv' with ⟨a, ha, hae⟩ | ⟨a, ha, hae⟩
        · cases hae
        · obtain ⟨t, ht, hta⟩ := Finset.mem_image.1 ha
          rw [Finset.mem_range] at ht
          have := Sum.inr_injective hae
          exact rmk2_Fnew M hM T hT r i hi ⟨hlt, h⟩ t (by omega) (this.symm.trans hta.symm)
  · obtain ⟨hjN, hij, hpj⟩ := rmk2_finMatch M hM T hT r i j hj
    have hpd : (M.tour T)^[j] r = M.α ((M.tour T)^[i] r) := by
      rw [← hpj]; exact (partner_spec hS i).2
    have hnotj : ∀ x, rmkDiag M T x = (M.tour T)^[j] r → ¬ M.InExplored T r j x := by
      intro x hx hin
      rw [rmk_inExplored_iff M hinv T hTe] at hin
      obtain ⟨t, ht, hxt⟩ := hin
      have := hS.inj t j (by omega) hjN (hxt.symm.trans hx)
      omega
    constructor
    · refine ⟨?_, fun x hx => ?_⟩
      · obtain ⟨x, hx1, hx2⟩ := hmem
        exact ⟨x, hx1, rmk2_inExplored_mono M hM T hT r (by omega) hx2⟩
      · have hx' : rmkEV M T (Quot.mk _ x) = rmkEV M T (M.burgerVert T r i) := by rw [hx]
        rw [hEVb] at hx'
        by_cases h : (M.tour T)^[i] r ∈ T
        · rw [if_pos h] at hx'
          have := rmk2_allV M hM T hT r i hi ⟨hlt, h⟩ x hx'
          rwa [hpj] at this
        · rw [if_neg h] at hx'
          have := rmk2_allF M hM T hT r i hi ⟨hlt, h⟩ x hx'
          rwa [hpj] at this
    · rintro ⟨-, hall⟩
      by_cases h : (M.tour T)^[i] r ∈ T
      · have hjT : (M.tour T)^[j] r ∈ T := by rw [hpd]; exact hTe _ h
        apply hnotj (Sum.inr ((M.tour T)^[j] r)) rfl
        apply hall
        apply (rmkEV M T).injective
        rw [hEVb, if_pos h, rmk_EV_G, if_pos hjT]
        congr 1
        unfold rmkVq
        rw [rmk2_iter_succ, show M.tour T ((M.tour T)^[i] r) = M.σ (M.α ((M.tour T)^[i] r)) by
          simp [tour, h], rmk2_vq_sigma, hpd]
      · apply hnotj (Sum.inl (Sum.inr (M.σ⁻¹ ((M.tour T)^[j] r)))) (by simp [rmkDiag])
        apply hall
        apply (rmkEV M T).injective
        rw [hEVb, if_neg h, rmk_EV_R]
        congr 1
        rw [rmk2_wF_succN M T r i h, hpd, rmk2_QF_alpha]

/-! ## (b) Boundary of the explored region -/

lemma rmk2_take_map {α : Type*} (f : ℕ → α) (N k : ℕ) (hk : k ≤ N) :
    ((List.range N).map f).take k = (List.range k).map f := by
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    simp

lemma rmk2_stack_map (w : List Sym) :
    (matchRun w).stack.map Prod.snd = (reduce w).burgers := by
  have h := toR_run w 0 MState.init
  show (toR (matchRun w)).burgers = _
  unfold matchRun reduce
  rw [h]; rfl

/-- **l.814, boundary of `U_k` = stack.** Let `T` be a spanning tree, `w` the Mullin word and
`N = 2n`. Then:
1. the burger vertices of different burger positions are different, and differ from the root and
   the dual root (every vertex of `T` other than the root is one hamburger, every vertex of `T'`
   other than the dual root is one cheeseburger);
2. for `1 ≤ k < N`, the boundary vertices of `U_k` other than the root and the dual root are
   exactly the vertices of the burgers on the stack at time `k`, i.e. of the burgers of the reduced
   word `X(1,k)` (the stack of `matchRun`, whose burger list is the burger stack of `reduce`).

FAITHFULNESS NOTE: the paper says "outer boundary vertices"; since `U_k` is a disk
(`explored_simply_connected`) all boundary vertices are outer. The stack is identified through
`matchRun`, which tracks positions; `(matchRun w).stack.map Prod.snd = (reduce w).burgers` is
part of the statement. Brute-force checked for all tree-rooted planar maps with at most 4 edges. -/
theorem _root_.Sheffield.explored_boundary_eq_stack {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T) (r : D) :
    (∀ i j, i < Fintype.card D → j < Fintype.card D →
        (∃ b, (M.mullinWord r T)[i]? = some (.burger b)) →
        (∃ b, (M.mullinWord r T)[j]? = some (.burger b)) →
        M.burgerVert T r i = M.burgerVert T r j → i = j) ∧
      (∀ i, i < Fintype.card D → (∃ b, (M.mullinWord r T)[i]? = some (.burger b)) →
        M.burgerVert T r i ≠ M.rootVert T r ∧ M.burgerVert T r i ≠ M.dualRootVert T r) ∧
      (∀ k, ((matchRun ((M.mullinWord r T).take k)).stack.map Prod.snd =
        (reduce ((M.mullinWord r T).take k)).burgers)) ∧
      ∀ k, 1 ≤ k → k < Fintype.card D →
        M.exploredBoundary T r k = {M.rootVert T r, M.dualRootVert T r} ∪
          {v | ∃ q ∈ (matchRun ((M.mullinWord r T).take k)).stack, M.burgerVert T r q.1 = v} := by
  classical
  have hinv := hM.2.1
  have hTe := hT.1
  have hS := tour_seqFacts M hM T hT r
  set N := Fintype.card D with hN
  have hEVroot : rmkEV M T (M.rootVert T r) = Sum.inl (rmkVq M T r 0) := by
    unfold rootVert; rw [rmk_EV_L, rmk2_vq_sigmaInv]; rfl
  have hEVdroot : rmkEV M T (M.dualRootVert T r) = Sum.inr (rmkWF M T r 0) := by
    unfold dualRootVert; rw [rmk_EV_R]; rfl
  have hEVb := rmk2_EV_burger M hM T hT r
  refine ⟨?_, ?_, fun k => rmk2_stack_map _, ?_⟩
  · intro i j hi hj hbi hbj h
    have hi' := (rmk2_burger_iff M hM T hT r i hi).1 hbi
    have hj' := (rmk2_burger_iff M hM T hT r j hj).1 hbj
    have h' := congrArg (rmkEV M T) h
    rw [hEVb, hEVb] at h'
    by_cases h1 : (M.tour T)^[i] r ∈ T <;> by_cases h2 : (M.tour T)^[j] r ∈ T <;>
      simp only [h1, h2, if_true, if_false, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h'
    · exact rmk2_vinj M hM T hT r i j hi hj ⟨hi', h1⟩ ⟨hj', h2⟩ h'
    · exact rmk2_Finj M hM T hT r i j hi hj ⟨hi', h1⟩ ⟨hj', h2⟩ h'
  · intro i hi hbi
    have hi' := (rmk2_burger_iff M hM T hT r i hi).1 hbi
    constructor
    · intro h
      have h' := congrArg (rmkEV M T) h
      rw [hEVb, hEVroot] at h'
      by_cases h1 : (M.tour T)^[i] r ∈ T <;>
        simp only [h1, if_true, if_false, reduceCtorEq, Sum.inl.injEq] at h'
      exact rmk2_vne0 M hM T hT r i hi ⟨hi', h1⟩ h'
    · intro h
      have h' := congrArg (rmkEV M T) h
      rw [hEVb, hEVdroot] at h'
      by_cases h1 : (M.tour T)^[i] r ∈ T <;>
        simp only [h1, if_true, if_false, reduceCtorEq, Sum.inr.injEq] at h'
      exact rmk2_Fne0 M hM T hT r i hi ⟨hi', h1⟩ h'
  · intro k hk1 hkN
    have hstack : ∀ q : ℕ × Burger, q ∈ (matchRun ((M.mullinWord r T).take k)).stack ↔
        q.1 < k ∧ k ≤ pt M T r q.1 ∧ q.2 = tyAt M T r q.1 := by
      rw [mullinWord_eq M hM r T hT, rmk2_take_map _ _ _ hkN.le]
      exact (mullin_inv M hM r T hT k hkN.le).2.2.1
    have hVk : ∀ v, v ∈ M.exploredVerts T r k ↔ rmkEV M T v ∈
        Sum.inl '' ((Finset.range (k + 1)).image (rmkVq M T r) : Set (QV M)) ∪
          Sum.inr '' ((Finset.range (k + 1)).image (rmkWF M T r) : Set (QF M)) := by
      intro v
      rw [← rmk2_Vimg M hM T hT r k hk1]
      exact ((rmkEV M T).injective.mem_set_image).symm
    -- burger vertices of open positions are boundary vertices
    have hopen : ∀ q, q < k → k ≤ pt M T r q → M.burgerVert T r q ∈ M.exploredBoundary T r k := by
      intro q hqk hkq
      have hqN : q < N := by omega
      have hqp : q < pt M T r q := by omega
      have hb := (rmk2_burger_iff M hM T hT r q hqN).2 hqp
      have hfm : FinMatch (M.mullinWord r T) q (pt M T r q) :=
        ((mullin_final M hM r T hT).2.2 q (pt M T r q)).2 ⟨pt_lt M hM T hT r q, hqp, rfl⟩
      obtain ⟨⟨hmem, -⟩, hB⟩ := explored_add_order M hM T hT r q hqN hb
      have hnot := (hB _ hfm).2
      obtain ⟨x, hx1, hx2⟩ := hmem
      have hv : M.burgerVert T r q ∈ M.exploredVerts T r k :=
        ⟨x, hx1, rmk2_inExplored_mono M hM T hT r (by omega) hx2⟩
      refine ⟨hv, ?_⟩
      by_contra hall
      push Not at hall
      apply hnot
      exact ⟨⟨x, hx1, rmk2_inExplored_mono M hM T hT r (by omega) hx2⟩,
        fun y hy => rmk2_inExplored_mono M hM T hT r hkq (hall y hy)⟩
    have hdinj : ∀ i j, i < N → j < N → (M.tour T)^[i] r = (M.tour T)^[j] r → i = j := hS.inj
    have hnotk : ∀ (m : ℕ), k ≤ m → m < N → ∀ x, rmkDiag M T x = (M.tour T)^[m] r →
        ¬ M.InExplored T r k x := by
      intro m hkm hmN x hx hin
      rw [rmk_inExplored_iff M hinv T hTe] at hin
      obtain ⟨t, ht, hxt⟩ := hin
      have := hdinj t m (by omega) hmN (hxt.symm.trans hx)
      omega
    ext v
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hv, x, hx, hnx⟩
      rcases (hVk v).1 hv with ⟨a, ha, hav⟩ | ⟨b, hb, hbv⟩
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
        rw [Finset.mem_range] at hs
        rcases rmk2_cover M hM T hT r s (by omega) with h0 | ⟨q, hqs, hP, hq⟩
        · left; left
          apply (rmkEV M T).injective
          rw [hEVroot, ← hav, h0]
        · by_cases hkq : k ≤ pt M T r q
          · right
            refine ⟨(q, tyAt M T r q), (hstack _).2 ⟨by simp; omega, hkq, rfl⟩, ?_⟩
            apply (rmkEV M T).injective
            rw [hEVb, if_pos hP.2, ← hav, hq]
          · exfalso; apply hnx
            have hx' : rmkEV M T (Quot.mk _ x) = Sum.inl (rmkVq M T r (q + 1)) := by
              rw [hx, ← hav, hq]
            exact rmk2_inExplored_mono M hM T hT r (by omega)
              (rmk2_allV M hM T hT r q (by omega) hP x hx')
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hb
        rw [Finset.mem_range] at hs
        rcases rmk2_Fcover M hM T hT r s (by omega) with h0 | ⟨q, hqs, hP, hq⟩
        · left; right
          apply (rmkEV M T).injective
          rw [hEVdroot, ← hbv, h0]
        · by_cases hkq : k ≤ pt M T r q
          · right
            refine ⟨(q, tyAt M T r q), (hstack _).2 ⟨by simp; omega, hkq, rfl⟩, ?_⟩
            apply (rmkEV M T).injective
            rw [hEVb, if_neg hP.2, ← hbv, hq]
          · exfalso; apply hnx
            have hx' : rmkEV M T (Quot.mk _ x) = Sum.inr (rmkWF M T r (q + 1)) := by
              rw [hx, ← hbv, hq]
            exact rmk2_inExplored_mono M hM T hT r (by omega)
              (rmk2_allF M hM T hT r q (by omega) hP x hx')
    · rintro ((rfl | rfl) | ⟨q, hq, rfl⟩)
      · refine ⟨(hVk _).2 (Or.inl ⟨rmkVq M T r 0, Finset.mem_image.2 ⟨0, by simp, rfl⟩,
          hEVroot.symm⟩), Sum.inl (Sum.inl (M.σ⁻¹ r)), rfl, ?_⟩
        intro hin
        rw [rmk_inExplored_iff M hinv T hTe] at hin
        obtain ⟨t, ht, hdt⟩ := hin
        rcases (rmk_diag_eq_iff M hinv T hTe _ _).1 hdt with h | h | h
        · cases h
        · cases h
        · have h1 := M.σ⁻¹.injective (Sum.inl_injective (Sum.inl_injective h))
          have h2 : (M.tour T)^[t + 1] r = (M.tour T)^[0] r := by
            rw [rmk2_iter_succ]; exact h1.symm
          have := hdinj (t + 1) 0 (by omega) (by omega) h2
          omega
      · have hN1 : 1 ≤ N := by omega
        set m := N - 1 with hm
        have hmN : m + 1 = N := by omega
        have hdN : (M.tour T)^[m + 1] r = r := by
          rw [hmN]
          have := hS.per 0
          simpa using this
        refine ⟨(hVk _).2 (Or.inr ⟨rmkWF M T r 0, Finset.mem_image.2 ⟨0, by simp, rfl⟩,
          hEVdroot.symm⟩), ?_⟩
        by_cases hdm : (M.tour T)^[m] r ∈ T
        · refine ⟨Sum.inl (Sum.inr (M.σ⁻¹ ((M.tour T)^[m] r))), ?_,
            hnotk m (by omega) (by omega) _ (by simp [rmkDiag])⟩
          apply (rmkEV M T).injective
          rw [rmk_EV_R, hEVdroot]
          congr 1
          show rmkWF M T r m = rmkWF M T r 0
          rw [← rmk2_wF_succT M T r hinv m hdm]
          unfold rmkWF; rw [hdN]; rfl
        · refine ⟨Sum.inr ((M.tour T)^[m] r), ?_, hnotk m (by omega) (by omega) _ rfl⟩
          apply (rmkEV M T).injective
          rw [rmk_EV_G, if_neg hdm, hEVdroot]
          congr 1
          rw [← rmk2_wF_succN M T r m hdm]
          unfold rmkWF; rw [hdN]; rfl
      · obtain ⟨h1, h2, -⟩ := (hstack q).1 hq
        exact hopen q.1 h1 h2

/-! ## l.810: tree distances -/

section Dist

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
variable (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T) (r : D)
include hM hT

lemma rmk2_open_max (t : ℕ) (q : ℕ) (hq : q ∈ rmkOpen M T r t)
    (hmax : ∀ q' ∈ rmkOpen M T r t, q' ≤ q) : rmkOpen M T r t = rmkOpen M T r (q + 1) := by
  have hq' := hq
  simp only [rmkOpen, Finset.mem_filter, Finset.mem_range] at hq'
  ext q'
  constructor
  · intro h
    have hle := hmax q' h
    simp only [rmkOpen, Finset.mem_filter, Finset.mem_range] at h ⊢
    exact ⟨by omega, h.2.1, h.2.2.1, by omega⟩
  · intro h
    simp only [rmkOpen, Finset.mem_filter, Finset.mem_range] at h ⊢
    refine ⟨by omega, h.2.1, h.2.2.1, ?_⟩
    rcases Nat.lt_or_ge q' q with hlt | hge
    · have := noncross_tree M hM T hT r q' q (by have := pt_lt M hM T hT r q; omega) hlt
        (by omega) h.2.2.1 hq'.2.2.1
      omega
    · have : q' = q := by omega
      subst this; exact hq'.2.2.2

lemma rmk2_depth_wd (t t' : ℕ) (ht : t ≤ Fintype.card D) (ht' : t' ≤ Fintype.card D)
    (h : rmkVq M T r t = rmkVq M T r t') : (rmkOpen M T r t).card = (rmkOpen M T r t').card := by
  have key : ∀ t, t ≤ Fintype.card D →
      (rmkOpen M T r t = ∅ ∧ rmkVq M T r t = rmkVq M T r 0) ∨
        ∃ q, q < Fintype.card D ∧ (q < pt M T r q ∧ (M.tour T)^[q] r ∈ T) ∧
          rmkOpen M T r t = rmkOpen M T r (q + 1) ∧ rmkVq M T r t = rmkVq M T r (q + 1) := by
    intro t ht
    rcases rmk2_inv M hM T hT r t ht with h0 | ⟨q, hq, hmax, hv⟩
    · exact Or.inl h0
    · have hq' := hq
      simp only [rmkOpen, Finset.mem_filter, Finset.mem_range] at hq'
      exact Or.inr ⟨q, by omega, ⟨hq'.2.1, hq'.2.2.1⟩, rmk2_open_max M hM T hT r t q hq hmax, hv⟩
  rcases key t ht with ⟨h1, h2⟩ | ⟨q, hqN, hP, h1, h2⟩ <;>
    rcases key t' ht' with ⟨h1', h2'⟩ | ⟨q', hqN', hP', h1', h2'⟩
  · rw [h1, h1']
  · exact absurd (h2'.symm.trans (h.symm.trans h2)) (rmk2_vne0 M hM T hT r q' hqN' hP')
  · exact absurd (h2.symm.trans (h.trans h2')) (rmk2_vne0 M hM T hT r q hqN hP)
  · have := rmk2_vinj M hM T hT r q q' hqN hqN' hP hP' (h2.symm.trans (h.trans h2'))
    subst this
    rw [h1, h1']

lemma rmk2_open_card_H (t : ℕ) (ht : t < Fintype.card D) (h : (M.tour T)^[t] r ∈ T)
    (hlt : t < pt M T r t) : (rmkOpen M T r (t + 1)).card = (rmkOpen M T r t).card + 1 := by
  rw [rmk2_open_H M hM T hT r t ht h hlt, Finset.card_insert_of_notMem]
  simp [rmkOpen]

/-- Upper bound: a walk of length `#open` from the root. -/
lemma rmk2_walk : ∀ t ≤ Fintype.card D, ∃ p : (M.edgeGraph T).Walk (Quot.mk _ r)
    (Quot.mk _ ((M.tour T)^[t] r)), p.length = (rmkOpen M T r t).card := by
  obtain ⟨hpN, hpd, hpp, hpne, hmem⟩ := rmk2_basic M hM T hT r
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro htN
    rcases t with _ | t
    · exact ⟨SimpleGraph.Walk.nil, by simp [rmkOpen]⟩
    · have ht : t < Fintype.card D := by omega
      obtain ⟨hs1, hs2⟩ := rmk2_vq_step M hM T hT r t
      by_cases hT' : (M.tour T)^[t] r ∈ T
      · rcases Nat.lt_or_gt_of_ne (hpne t) with hlt | hlt
        · obtain ⟨p, hp⟩ := ih (pt M T r t) (by omega) (by omega)
          refine ⟨p.copy rfl (show (Quot.mk _ ((M.tour T)^[pt M T r t] r) : QV M) =
            Quot.mk _ ((M.tour T)^[t + 1] r) from (hs2 hT').symm), ?_⟩
          simp only [SimpleGraph.Walk.length_copy]
          rw [hp, rmk2_open_h M hM T hT r t ht hT' hlt]
        · obtain ⟨p, hp⟩ := ih t (by omega) (by omega)
          have hadj : (M.edgeGraph T).Adj (Quot.mk _ ((M.tour T)^[t] r))
              (Quot.mk _ ((M.tour T)^[t + 1] r)) := by
            rw [CombMap.edgeGraph, SimpleGraph.fromRel_adj]
            refine ⟨fun e => rmk2_Vnew' M hM T hT r t ht ⟨hlt, hT'⟩ t le_rfl e.symm, Or.inl
              ⟨_, hT', rfl, ?_⟩⟩
            rw [rmk2_iter_succ, show M.tour T ((M.tour T)^[t] r) = M.σ (M.α ((M.tour T)^[t] r))
              by simp [tour, hT'], rmk2_vq_sigma]
          refine ⟨p.concat hadj, ?_⟩
          rw [SimpleGraph.Walk.length_concat, hp, rmk2_open_card_H M hM T hT r t ht hT' hlt]
      · obtain ⟨p, hp⟩ := ih t (by omega) (by omega)
        refine ⟨p.copy rfl (show (Quot.mk _ ((M.tour T)^[t] r) : QV M) =
          Quot.mk _ ((M.tour T)^[t + 1] r) from (hs1 hT').symm), ?_⟩
        simp only [SimpleGraph.Walk.length_copy]
        rw [hp, rmk2_open_notT M hM T hT r t ht hT']

omit hM hT in
lemma rmk2_walk_lb {V : Type*} (G : SimpleGraph V) (f : V → ℕ)
    (hf : ∀ u w, G.Adj u w → f w ≤ f u + 1) {a b : V} (p : G.Walk a b) :
    f b ≤ f a + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have := hf _ _ h
    omega

lemma rmk2_dist (i : ℕ) (hi : i ≤ Fintype.card D) :
    (M.edgeGraph T).dist (Quot.mk _ r) (Quot.mk _ ((M.tour T)^[i] r)) =
      (rmkOpen M T r i).card := by
  classical
  obtain ⟨hpN, hpd, hpp, hpne, hmem⟩ := rmk2_basic M hM T hT r
  have hS := tour_seqFacts M hM T hT r
  have hsurj : ∀ v : QV M, ∃ t, t < Fintype.card D ∧ rmkVq M T r t = v := by
    intro v
    induction v using Quot.ind with
    | mk x =>
      obtain ⟨t, ht, hx⟩ := hS.surj x
      exact ⟨t, ht, by unfold rmkVq; rw [← hx]⟩
  choose tv htv htv' using hsurj
  set f : QV M → ℕ := fun v => (rmkOpen M T r (tv v)).card with hf
  have hfv : ∀ t ≤ Fintype.card D, f (rmkVq M T r t) = (rmkOpen M T r t).card := fun t ht =>
    rmk2_depth_wd M hM T hT r _ t (htv _).le ht (htv' _)
  have hstepf : ∀ d ∈ T, f (Quot.mk _ (M.α d)) ≤ f (Quot.mk _ d) + 1 ∧
      f (Quot.mk _ d) ≤ f (Quot.mk _ (M.α d)) + 1 := by
    intro d hd
    obtain ⟨s, hs, hds⟩ := hS.surj d
    have hds' : (M.tour T)^[s] r = d := hds
    have hdT : (M.tour T)^[s] r ∈ T := by rw [hds']; exact hd
    obtain ⟨-, hs2⟩ := rmk2_vq_step M hM T hT r s
    rcases Nat.lt_or_gt_of_ne (hpne s) with hlt | hlt
    · -- second visit: q = pt s is the first visit
      set q := pt M T r s
      have hqT : (M.tour T)^[q] r ∈ T := by rw [hpd]; exact (hmem _).2 hdT
      have hqq : pt M T r q = s := hpp s hs
      have hqlt : q < pt M T r q := by omega
      have e1 : (Quot.mk _ (M.α d) : QV M) = rmkVq M T r q := by
        unfold rmkVq; rw [hpd, hds']
      have e2 : (Quot.mk _ d : QV M) = rmkVq M T r (q + 1) := by
        obtain ⟨-, hq2⟩ := rmk2_vq_step M hM T hT r q
        rw [hq2 hqT, hqq]; unfold rmkVq; rw [hds']
      rw [e1, e2, hfv _ (by omega), hfv _ (by omega),
        rmk2_open_card_H M hM T hT r q (hpN s) hqT hqlt]
      omega
    · have e1 : (Quot.mk _ d : QV M) = rmkVq M T r s := by unfold rmkVq; rw [hds']
      have e2 : (Quot.mk _ (M.α d) : QV M) = rmkVq M T r (s + 1) := by
        rw [hs2 hdT]; unfold rmkVq; rw [hpd, hds']
      rw [e1, e2, hfv _ (by omega), hfv _ (by omega),
        rmk2_open_card_H M hM T hT r s hs hdT hlt]
      omega
  have hadj : ∀ u w, (M.edgeGraph T).Adj u w → f w ≤ f u + 1 := by
    intro u w h
    rw [CombMap.edgeGraph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with ⟨d, hd, rfl, rfl⟩ | ⟨d, hd, rfl, rfl⟩
    · exact (hstepf d hd).1
    · exact (hstepf d hd).2
  obtain ⟨p, hp⟩ := rmk2_walk M hM T hT r i hi
  apply le_antisymm
  · exact hp ▸ SimpleGraph.dist_le p
  · obtain ⟨p', hp'⟩ := p.reachable.exists_walk_length_eq_dist
    have := rmk2_walk_lb _ f hadj p'
    have h0 : f (Quot.mk _ r) = 0 := by
      have := hfv 0 (Nat.zero_le _)
      rw [show (rmkOpen M T r 0) = ∅ by simp [rmkOpen]] at this
      simpa [rmkVq] using this
    have hi' := hfv i hi
    simp only [rmkVq] at hi'
    rw [← hi', ← hp']
    omega

/-- Counting the walk of the word: `∑ ±1` over positions of an `α`-closed dart set `X`. -/
lemma rmk2_sum_open (X : Finset D) (hX : ∀ x, M.α x ∈ X ↔ x ∈ X) (i : ℕ)
    (hi : i ≤ Fintype.card D) :
    ∑ q ∈ Finset.range i, (if (M.tour T)^[q] r ∈ X then (if q < pt M T r q then (1 : ℤ) else -1)
      else 0) = (((Finset.range i).filter (fun q => q < pt M T r q ∧ (M.tour T)^[q] r ∈ X ∧
        i ≤ pt M T r q)).card : ℤ) := by
  classical
  obtain ⟨hpN, hpd, hpp, hpne, hmem⟩ := rmk2_basic M hM T hT r
  set A := (Finset.range i).filter (fun q => q < pt M T r q ∧ (M.tour T)^[q] r ∈ X)
  set B := (Finset.range i).filter (fun q => pt M T r q < q ∧ (M.tour T)^[q] r ∈ X)
  have hg : ∀ q ∈ Finset.range i,
      (if (M.tour T)^[q] r ∈ X then (if q < pt M T r q then (1 : ℤ) else -1) else 0) =
      (if q < pt M T r q ∧ (M.tour T)^[q] r ∈ X then 1 else 0) -
        (if pt M T r q < q ∧ (M.tour T)^[q] r ∈ X then 1 else 0) := by
    intro q _
    have := hpne q
    by_cases h1 : (M.tour T)^[q] r ∈ X <;> by_cases h2 : q < pt M T r q <;>
      simp [h1, h2] <;> omega
  rw [Finset.sum_congr rfl hg, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  show (A.card : ℤ) - (B.card : ℤ) = _
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun q => i ≤ pt M T r q)
  have hO : A.filter (fun q => i ≤ pt M T r q) = (Finset.range i).filter
      (fun q => q < pt M T r q ∧ (M.tour T)^[q] r ∈ X ∧ i ≤ pt M T r q) := by
    simp only [A, Finset.filter_filter, and_assoc]
  have hAB : (A.filter (fun q => ¬ i ≤ pt M T r q)).card = B.card := by
    apply Finset.card_bij (fun q _ => pt M T r q)
    · intro q hq
      simp only [A, B, Finset.mem_filter, Finset.mem_range] at hq ⊢
      refine ⟨by omega, by rw [hpp q (by omega)]; omega, ?_⟩
      rw [hpd]; exact (hX _).2 hq.1.2.2
    · intro q hq q' hq' h
      simp only [A, Finset.mem_filter, Finset.mem_range] at hq hq'
      have := congrArg (pt M T r) h
      rwa [hpp q (by omega), hpp q' (by omega)] at this
    · intro b hb
      simp only [A, B, Finset.mem_filter, Finset.mem_range] at hb ⊢
      refine ⟨pt M T r b, ⟨⟨by omega, by rw [hpp b (by omega)]; omega, ?_⟩, by
        rw [hpp b (by omega)]; omega⟩, hpp b (by omega)⟩
      rw [hpd]; exact (hX _).2 hb.2.2
  rw [← hO]
  push_cast
  omega

end Dist

/-- **l.810, the lattice walk.** Let `T` be a spanning tree and `d_i = tour^i r`. Let `d_1(e_i)` be
the number of `T`-edges between the vertex of `d_i` and the root (the vertex of `r`), and
`d_2(e_i)` the number of `T'`-edges between the dual vertex (face) of `d_i` and the dual root (the
face of `r`). Then `(d_1(e_i), d_2(e_i))` is the walk whose steps are recorded by the Mullin word:
`H`/`h` move the first coordinate up/down, `C`/`c` the second.

FAITHFULNESS NOTE: the paper defines the word *from* this walk; we defined `mullinWord` by first
and second visits (`DefsBlocksMaps.lean`), and this theorem states that the two definitions agree. The
tree distance is the graph distance in `T` (resp. in `T'` on the dual map). The `Q`-edge `e_i` has
`V`-endpoint the vertex of `d_i` and `F`-endpoint the face of `d_i` in the dual map. Brute-force
checked for all tree-rooted planar maps with at most 4 edges. -/
theorem _root_.Sheffield.tree_distance_walk {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T) (r : D) (i : ℕ)
    (hi : i ≤ Fintype.card D) :
    ((M.edgeGraph T).dist (Quot.mk _ r) (Quot.mk _ ((M.tour T)^[i] r)) : ℤ) =
        (((M.mullinWord r T).take i).map Sym.hVal).sum ∧
      ((M.dual.edgeGraph (Finset.univ \ T)).dist (Quot.mk _ r) (Quot.mk _ ((M.tour T)^[i] r)) : ℤ) =
        (((M.mullinWord r T).take i).map Sym.cVal).sum := by
  classical
  have hinv := hM.2.1
  have hmem := rmk_memT_alpha hinv hT.1
  rw [mullinWord_eq M hM r T hT, rmk2_take_map _ _ _ hi, List.map_map, List.map_map,
    VC.list_sum_range, VC.list_sum_range]
  have hH : ∀ q, (Sym.hVal ∘ symAt M T r) q = if (M.tour T)^[q] r ∈ T then
      (if q < pt M T r q then (1 : ℤ) else -1) else 0 := by
    intro q
    simp only [Function.comp, symAt, tyAt]
    by_cases h1 : (M.tour T)^[q] r ∈ T <;> by_cases h2 : q < pt M T r q <;> simp [h1, h2, Sym.hVal]
  have hC : ∀ q, (Sym.cVal ∘ symAt M T r) q = if (M.tour T)^[q] r ∈ Finset.univ \ T then
      (if q < pt M T r q then (1 : ℤ) else -1) else 0 := by
    intro q
    simp only [Function.comp, symAt, tyAt]
    by_cases h1 : (M.tour T)^[q] r ∈ T <;> by_cases h2 : q < pt M T r q <;> simp [h1, h2, Sym.cVal]
  simp only [hH, hC]
  rw [rmk2_sum_open M hM T hT r T hmem i hi,
    rmk2_sum_open M hM T hT r (Finset.univ \ T) (fun x => by simp [hmem]) i hi]
  constructor
  · rw [rmk2_dist M hM T hT r i hi]; rfl
  · have := rmk2_dist M.dual (dual_isPlanar M hM) (Finset.univ \ T) (dual_spanningTree M hM T hT)
      r i hi
    rw [dual_tour M hinv T] at this
    rw [this]
    unfold rmkOpen
    rw [dual_tour M hinv T, show pt M.dual (Finset.univ \ T) r = pt M T r from
      funext (pt_dual M hinv T r)]

/-! ## `p = 1`: the stack is i.i.d. fair (l.329, l.347) -/

section POneWords

/-- Flip the burger types at the word positions where `g` holds. -/
def rmkFlipW (g : ℕ → Bool) (w : List Sym) : List Sym :=
  w.zipIdx.map (fun q => if g q.2 then q.1.swap else q.1)

/-- A word whose orders are all flexible. -/
def rmkFO (w : List Sym) : Prop := ∀ s ∈ w, s.isBurger = true ∨ s = .flex

/-- Flip a stack entry. -/
def rmkPsi (g : ℕ → Bool) (q : ℕ × Burger) : ℕ × Burger := (q.1, if g q.1 then q.2.swap else q.2)

/-- Flip all stack entries of a state. -/
def rmkPhi (g : ℕ → Bool) (st : MState) : MState := ⟨st.orders, st.stack.map (rmkPsi g), st.pairs⟩

lemma rmk2_sym_swap_swap (s : Sym) : s.swap.swap = s := by
  rcases s with (_ | _) | (_ | _) | _ <;> rfl

lemma rmk2_burger_swap_swap (b : Burger) : b.swap.swap = b := by cases b <;> rfl

lemma rmk2_step_comm (g : ℕ → Bool) (st : MState) (s : Sym) (k : ℕ)
    (hs : s.isBurger = true ∨ s = .flex) :
    (rmkPhi g st).step (if g k then s.swap else s, k) = rmkPhi g (st.step (s, k)) := by
  rcases hs with hs | rfl
  · rcases s with b | b | _
    · by_cases hg : g k
      · simp [hg, MState.step, rmkPhi, rmkPsi, Sym.swap]
      · simp [hg, MState.step, rmkPhi, rmkPsi]
    · simp [Sym.isBurger] at hs
    · simp [Sym.isBurger] at hs
  · have hsw : (if g k then Sym.flex.swap else Sym.flex) = Sym.flex := by split_ifs <;> rfl
    rw [hsw]
    show (rmkPhi g st).fill k .flex = rmkPhi g (st.fill k .flex)
    unfold MState.fill rmkPhi
    simp only
    rw [extractLast_map]
    have hP : (fun a : ℕ × Burger => Demand.flex.fills (rmkPsi g a).2) =
        fun a => Demand.flex.fills a.2 := by funext a; rfl
    rw [hP]
    rcases h : extractLast (fun q : ℕ × Burger => Demand.flex.fills q.2) st.stack with _ | ⟨⟨j, b⟩, l'⟩
    · rfl
    · rfl

lemma rmk2_foldl_comm (g : ℕ → Bool) (L : List (Sym × ℕ))
    (hL : ∀ q ∈ L, q.1.isBurger = true ∨ q.1 = .flex) : ∀ st : MState,
    (L.map (fun q => (if g q.2 then q.1.swap else q.1, q.2))).foldl MState.step (rmkPhi g st) =
      rmkPhi g (L.foldl MState.step st) := by
  induction L with
  | nil => intro st; rfl
  | cons q L ih =>
    intro st
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, rmk2_step_comm g st q.1 q.2 (hL q (by simp))]
    exact ih (fun q' hq' => hL q' (by simp [hq'])) _

lemma rmk2_zipIdx_flip (g : ℕ → Bool) (w : List Sym) :
    (rmkFlipW g w).zipIdx = w.zipIdx.map (fun q => (if g q.2 then q.1.swap else q.1, q.2)) := by
  apply List.ext_getElem
  · simp [rmkFlipW]
  · intro i h1 h2
    simp [rmkFlipW, List.getElem_zipIdx]

lemma rmk2_matchRun_flip (g : ℕ → Bool) (w : List Sym) (hw : rmkFO w) :
    matchRun (rmkFlipW g w) = rmkPhi g (matchRun w) := by
  unfold matchRun
  rw [rmk2_zipIdx_flip]
  have : rmkPhi g MState.init = MState.init := rfl
  conv_lhs => rw [← this]
  refine rmk2_foldl_comm g _ (fun q hq => ?_) _
  have := List.fst_mem_of_mem_zipIdx hq
  exact hw _ this

lemma rmk2_flipW_flipW (g : ℕ → Bool) (w : List Sym) : rmkFlipW g (rmkFlipW g w) = w := by
  apply List.ext_getElem
  · simp [rmkFlipW]
  · intro i h1 h2
    simp only [rmkFlipW, List.getElem_map, List.getElem_zipIdx, List.length_map,
      List.length_zipIdx]
    by_cases hg : g i <;> simp [hg, rmk2_sym_swap_swap]

lemma rmk2_FO_flip (g : ℕ → Bool) (w : List Sym) (hw : rmkFO w) : rmkFO (rmkFlipW g w) := by
  intro s hs
  simp only [rmkFlipW, List.mem_map] at hs
  obtain ⟨q, hq, rfl⟩ := hs
  have := hw _ (List.fst_mem_of_mem_zipIdx hq)
  split_ifs
  · rcases this with h | h
    · rcases q with ⟨(b | b | _), k⟩ <;> simp_all [Sym.isBurger, Sym.swap]
    · right; rw [h]; rfl
  · exact this

end POneWords

section POneEvents

/-- The stack, read from the top. -/
def rmkSt (w : List Sym) : List (ℕ × Burger) := (matchRun w).stack.reverse

/-- The flip set for `ε` on the stack slots in `s`. -/
def rmkG (s : Finset ℕ) (ε : ℕ → Bool) (w : List Sym) : ℕ → Bool := fun k =>
  decide (∃ i ∈ s, ε i = true ∧ ((rmkSt w)[i]?).map Prod.fst = some k)

open Classical in
/-- The slot flip on words. -/
def rmkFl (s : Finset ℕ) (ε : ℕ → Bool) (w : List Sym) : List Sym :=
  if rmkFO w then rmkFlipW (rmkG s ε w) w else w

/-- The event "the stack slots in `s` carry the types `β`". -/
def rmkEv (s : Finset ℕ) (β : ℕ → Burger) (w : List Sym) : Prop :=
  ∀ i ∈ s, ((rmkSt w)[i]?).map Prod.snd = some (β i)

/-- Flip `β` where `ε` holds. -/
def rmkXor (ε : ℕ → Bool) (β : ℕ → Burger) : ℕ → Burger := fun i =>
  if ε i then (β i).swap else β i

lemma rmk2_St_flip (g : ℕ → Bool) (w : List Sym) (hw : rmkFO w) :
    rmkSt (rmkFlipW g w) = (rmkSt w).map (rmkPsi g) := by
  unfold rmkSt
  rw [rmk2_matchRun_flip g w hw]
  simp [rmkPhi, List.map_reverse]

lemma rmk2_G_flip (s : Finset ℕ) (ε : ℕ → Bool) (g : ℕ → Bool) (w : List Sym) (hw : rmkFO w) :
    rmkG s ε (rmkFlipW g w) = rmkG s ε w := by
  funext k
  unfold rmkG
  rw [rmk2_St_flip g w hw]
  congr 1
  apply propext
  apply exists_congr; intro i
  simp only [List.getElem?_map, Option.map_map]
  rfl

lemma rmk2_Fl_Fl (s : Finset ℕ) (ε : ℕ → Bool) (w : List Sym) :
    rmkFl s ε (rmkFl s ε w) = w := by
  classical
  unfold rmkFl
  by_cases hw : rmkFO w
  · rw [if_pos hw, if_pos (rmk2_FO_flip _ w hw), rmk2_G_flip s ε _ w hw, rmk2_flipW_flipW]
  · rw [if_neg hw, if_neg hw]

lemma rmk2_FO_Fl (s : Finset ℕ) (ε : ℕ → Bool) (w : List Sym) :
    rmkFO (rmkFl s ε w) ↔ rmkFO w := by
  classical
  unfold rmkFl
  by_cases hw : rmkFO w
  · rw [if_pos hw]; exact ⟨fun _ => hw, fun _ => rmk2_FO_flip _ w hw⟩
  · rw [if_neg hw]

lemma rmk2_nodup_getElem? {α : Type*} {l : List α} (hl : l.Nodup) {i j : ℕ} {x : α}
    (hi : l[i]? = some x) (hj : l[j]? = some x) : i = j := by
  rw [List.getElem?_eq_some_iff] at hi hj
  obtain ⟨hi1, hi2⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  exact (hl.getElem_inj_iff).1 (hi2.trans hj2.symm)

lemma rmk2_Ev_Fl (s : Finset ℕ) (ε : ℕ → Bool) (β : ℕ → Burger) (w : List Sym) (hw : rmkFO w) :
    rmkEv s β (rmkFl s ε w) ↔ rmkEv s (rmkXor ε β) w := by
  classical
  have hnd : ((rmkSt w).map Prod.fst).Nodup := by
    unfold rmkSt; rw [List.map_reverse]; exact List.nodup_reverse.2 (stack_nodup w)
  unfold rmkFl rmkEv
  rw [if_pos hw, rmk2_St_flip _ w hw]
  apply forall₂_congr
  intro i hi
  simp only [List.getElem?_map, Option.map_map]
  rcases hq : (rmkSt w)[i]? with _ | ⟨k, b⟩
  · simp
  · have hG : rmkG s ε w k = ε i := by
      unfold rmkG
      by_cases he : ε i = true
      · rw [he]; simp only [decide_eq_true_eq]
        exact ⟨i, hi, he, by rw [hq]; rfl⟩
      · have : ε i = false := by simpa using he
        rw [this]
        simp only [decide_eq_false_iff_not, not_exists, not_and]
        intro i' hi' he' hk
        have h1 : ((rmkSt w).map Prod.fst)[i']? = some k := by
          rw [List.getElem?_map]; exact hk
        have h2 : ((rmkSt w).map Prod.fst)[i]? = some k := by
          rw [List.getElem?_map, hq]; rfl
        have := rmk2_nodup_getElem? hnd h1 h2
        subst this; rw [this] at he'; cases he'
    simp only [Option.map_some, Function.comp, rmkPsi, Option.some.injEq, rmkXor]
    rw [hG]
    cases ε i
    · simp
    · simp only [if_true]
      constructor
      · intro h; rw [← h, rmk2_burger_swap_swap]
      · intro h; rw [h, rmk2_burger_swap_swap]

end POneEvents

section POneMeasure

/-- The discrete measurable structure on words. -/
def rmk2ListMS : MeasurableSpace (List Sym) := ⊤

attribute [local instance] rmk2ListMS

lemma rmk2ListDMS : @DiscreteMeasurableSpace (List Sym) rmk2ListMS := ⟨fun _ => trivial⟩

attribute [local instance] rmk2ListDMS

/-- Flip the types of `X` at the positions `a + k` with `g k`. -/
def rmkFM (a : ℤ) (g : ℕ → Bool) (X : Seq) : Seq :=
  fun j => (if 0 ≤ j - a ∧ g (j - a).toNat = true then Sym.swap else id) (X j)

lemma rmk2_segN_eq (X : Seq) (a : ℤ) (L : ℕ) :
    segN X a L = (List.range L).map (fun i : ℕ => X (a + (i : ℤ))) := by
  induction L with
  | zero => rfl
  | succ L ih => rw [segN_succ_right, ih, List.range_succ, List.map_append]; rfl

lemma rmk2_seg_FM (a : ℤ) (g : ℕ → Bool) (L : ℕ) (X : Seq) :
    segN (rmkFM a g X) a L = rmkFlipW g (segN X a L) := by
  rw [rmk2_segN_eq, rmk2_segN_eq]
  apply List.ext_getElem
  · simp [rmkFlipW]
  · intro i h1 h2
    simp only [rmkFlipW, List.getElem_map, List.getElem_range, List.getElem_zipIdx, rmkFM]
    have : a + (i : ℤ) - a = i := by ring
    rw [this]
    simp only [Nat.cast_nonneg, true_and, Int.toNat_natCast]
    by_cases hg : g i = true <;> simp [hg]

lemma rmk2_mp_FM (p : unitInterval) (a : ℤ) (g : ℕ → Bool) :
    MeasurePreserving (rmkFM a g) (mu p) (mu p) := by
  have hf : ∀ j : ℤ, Measurable (if 0 ≤ j - a ∧ g (j - a).toNat = true then Sym.swap else id) :=
    fun j => Measurable.of_discrete
  refine ⟨measurable_pi_iff.2 fun j => (hf j).comp (measurable_pi_apply j), ?_⟩
  unfold mu rmkFM
  rw [Measure.infinitePi_map_pi (μ := fun _ : ℤ => symLaw p) hf]
  congr 1
  funext j
  split_ifs
  · exact symLaw_map_swap p
  · exact Measure.map_id

lemma rmk2_meas_seg (a : ℤ) (L : ℕ) : Measurable (fun X : Seq => segN X a L) :=
  Var.measurable_segN id Var.measurable_coord a L id

lemma rmk2_seg_singleton (p : unitInterval) (s : Finset ℕ) (ε : ℕ → Bool) (a : ℤ) (L : ℕ)
    (w : List Sym) :
    (mu p) {X | segN X a L = rmkFl s ε w} = (mu p) {X | segN X a L = w} := by
  classical
  by_cases hw : rmkFO w
  · have hFl : rmkFl s ε w = rmkFlipW (rmkG s ε w) w := by unfold rmkFl; rw [if_pos hw]
    rw [hFl]
    set g := rmkG s ε w with hg
    have hset : {X : Seq | segN X a L = rmkFlipW (rmkG s ε w) w} =
        rmkFM a (rmkG s ε w) ⁻¹' {X | segN X a L = w} := by
      ext X
      simp only [Set.mem_setOf_eq, Set.mem_preimage, rmk2_seg_FM]
      constructor
      · intro h; rw [h, rmk2_flipW_flipW]
      · intro h
        have := congrArg (rmkFlipW g) h
        rwa [rmk2_flipW_flipW] at this
    rw [hset, (rmk2_mp_FM p a g).measure_preimage]
    exact ((rmk2_meas_seg a L) (measurableSet_singleton w)).nullMeasurableSet
  · unfold rmkFl; rw [if_neg hw]

lemma rmk2_window_flip (p : unitInterval) (s : Finset ℕ) (ε : ℕ → Bool) (β : ℕ → Burger)
    (a : ℤ) (L : ℕ) :
    (mu p) {X | rmkFO (segN X a L) ∧ rmkEv s β (segN X a L)} =
      (mu p) {X | rmkFO (segN X a L) ∧ rmkEv s (rmkXor ε β) (segN X a L)} := by
  classical
  set ν : Measure (List Sym) := (mu p).map (fun X => segN X a L) with hν
  have hm := rmk2_meas_seg a L
  have hFlm : Measurable (rmkFl s ε) := Measurable.of_discrete
  have hinv : ν.map (rmkFl s ε) = ν := by
    rw [Measure.ext_iff_singleton]
    intro w
    rw [Measure.map_apply hFlm (measurableSet_singleton w)]
    have : rmkFl s ε ⁻¹' {w} = {rmkFl s ε w} := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h; rw [← h, rmk2_Fl_Fl]
      · intro h; rw [h, rmk2_Fl_Fl]
    rw [this, hν, Measure.map_apply hm (measurableSet_singleton _),
      Measure.map_apply hm (measurableSet_singleton _)]
    exact rmk2_seg_singleton p s ε a L w
  have e1 : (mu p) {X | rmkFO (segN X a L) ∧ rmkEv s β (segN X a L)} =
      ν {w | rmkFO w ∧ rmkEv s β w} := by
    rw [hν, Measure.map_apply hm (MeasurableSet.of_discrete)]; rfl
  have e2 : (mu p) {X | rmkFO (segN X a L) ∧ rmkEv s (rmkXor ε β) (segN X a L)} =
      ν {w | rmkFO w ∧ rmkEv s (rmkXor ε β) w} := by
    rw [hν, Measure.map_apply hm (MeasurableSet.of_discrete)]; rfl
  rw [e1, e2]
  conv_lhs => rw [← hinv]
  rw [Measure.map_apply hFlm (MeasurableSet.of_discrete)]
  refine congrArg ν (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨h1, h2⟩
    have hw := (rmk2_FO_Fl s ε w).1 h1
    exact ⟨hw, (rmk2_Ev_Fl s ε β w hw).1 h2⟩
  · rintro ⟨hw, h2⟩
    exact ⟨(rmk2_FO_Fl s ε w).2 hw, (rmk2_Ev_Fl s ε β w hw).2 h2⟩

lemma rmk2_FO_ae (p : unitInterval) (hp : (p : ℝ) = 1) (a : ℤ) (L : ℕ) :
    ∀ᵐ X ∂(mu p), rmkFO (segN X a L) := by
  have h0 : ∀ (k : ℤ) (b : Burger), (mu p) {X : Seq | X k = .order b} = 0 := by
    intro k b
    have : {X : Seq | X k = .order b} = (fun X : Seq => X k) ⁻¹' {.order b} := rfl
    rw [this, ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton _),
      rmk_map_eval, symLaw_singleton]
    simp [symWeight, hp]
  have hall : ∀ᵐ X ∂(mu p), ∀ k : ℤ, ∀ b : Burger, X k ≠ .order b := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro b
    rw [ae_iff]
    simpa using h0 k b
  filter_upwards [hall] with X hX
  intro s hs
  rw [rmk2_segN_eq] at hs
  simp only [List.mem_map, List.mem_range] at hs
  obtain ⟨i, -, rfl⟩ := hs
  rcases hX' : X (a + i) with b | b | _
  · left; rfl
  · exact absurd hX' (hX _ b)
  · right; rfl

lemma rmk2_window_sym (p : unitInterval) (hp : (p : ℝ) = 1) (s : Finset ℕ) (β β' : ℕ → Burger)
    (a : ℤ) (L : ℕ) :
    (mu p) {X | rmkEv s β (segN X a L)} = (mu p) {X | rmkEv s β' (segN X a L)} := by
  classical
  have hae := rmk2_FO_ae p hp a L
  have c1 : (mu p) {X | rmkEv s β (segN X a L)} =
      (mu p) {X | rmkFO (segN X a L) ∧ rmkEv s β (segN X a L)} :=
    measure_congr (hae.mono fun X hX => propext ⟨fun h => ⟨hX, h⟩, fun h => h.2⟩)
  have c2 : (mu p) {X | rmkEv s β' (segN X a L)} =
      (mu p) {X | rmkFO (segN X a L) ∧ rmkEv s β' (segN X a L)} :=
    measure_congr (hae.mono fun X hX => propext ⟨fun h => ⟨hX, h⟩, fun h => h.2⟩)
  have hx : rmkXor (fun i => decide (β' i ≠ β i)) β = β' := by
    funext i
    unfold rmkXor
    by_cases h : β' i = β i
    · simp [h]
    · simp only [h, ne_eq, not_false_eq_true, decide_true, if_true]
      cases hb : β i <;> cases hb' : β' i <;> simp_all [Burger.swap]
  rw [c1, c2, rmk2_window_flip p s (fun i => decide (β' i ≠ β i)) β a L, hx]

end POneMeasure

section POneLimit

/-- The `i`-th burger from the top of `X(n - M, n)`. -/
def rmkE (n : ℤ) (M : ℕ) (X : Seq) (i : ℕ) : Option Burger :=
  (window X (n - M) n).burgers.reverse[i]?

lemma rmk2_E_eq (n : ℤ) (M : ℕ) (X : Seq) (i : ℕ) :
    rmkE n M X i = ((rmkSt (segN X (n - M) (M + 1)))[i]?).map Prod.snd := by
  unfold rmkE window rmkSt
  have hseg : segment X (n - M) n = segN X (n - M) (M + 1) := by
    rw [segment_eq_segN]; congr 1; omega
  rw [hseg, ← rmk2_stack_map, ← List.map_reverse, List.getElem?_map]

lemma rmk2_E_mono (n : ℤ) (X : Seq) (i : ℕ) {M M' : ℕ} (h : M ≤ M') {b : Burger}
    (hb : rmkE n M X i = some b) : rmkE n M' X i = some b := by
  have hsuf : ∀ d : ℕ, (window X (n - M) n).burgers <:+ (window X (n - ((M + d : ℕ) : ℤ)) n).burgers := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      refine ih.trans ?_
      have := (window_stacks_monotone X (n - ((M + d : ℕ) : ℤ)) n).1
      rwa [show n - ((M + d : ℕ) : ℤ) - 1 = n - ((M + (d + 1) : ℕ) : ℤ) by push_cast; ring] at this
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hp := (hsuf d).reverse
  unfold rmkE at hb ⊢
  rw [List.getElem?_eq_some_iff] at hb ⊢
  obtain ⟨hi, hb⟩ := hb
  exact ⟨lt_of_lt_of_le hi hp.length_le, by rw [← hp.getElem hi]; exact hb⟩

open Classical in
/-- A measurable version of the `i`-th element of `X(-∞, n)`. -/
def rmkGs (n : ℤ) (X : Seq) (i : ℕ) : Burger :=
  if h : ∃ M, (rmkE n M X i).isSome then (rmkE n (Nat.find h) X i).getD .C else .C

lemma rmk2_Gs_of (n : ℤ) (X : Seq) (i M : ℕ) (b : Burger) (hb : rmkE n M X i = some b) :
    rmkGs n X i = b := by
  classical
  have h : ∃ M, (rmkE n M X i).isSome := ⟨M, by rw [hb]; rfl⟩
  unfold rmkGs
  rw [dif_pos h]
  obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.1 (Nat.find_spec h)
  rw [hb0]
  have h1 := rmk2_E_mono n X i (le_max_left (Nat.find h) M) hb0
  have h2 := rmk2_E_mono n X i (le_max_right (Nat.find h) M) hb
  rw [h1] at h2
  exact Option.some_injective _ h2

lemma rmk2_Gs_set (n : ℤ) (i : ℕ) (b : Burger) :
    {X | rmkGs n X i = b} = (⋃ M : ℕ, {X | rmkE n M X i = some b}) ∪
      (if b = .C then {X | ∀ M, rmkE n M X i = none} else ∅) := by
  classical
  ext X
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_iUnion]
  constructor
  · intro hG
    by_cases h : ∃ M, (rmkE n M X i).isSome
    · obtain ⟨M, hM⟩ := h
      obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.1 hM
      left
      exact ⟨M, by rw [hb0, ← hG, rmk2_Gs_of n X i M b0 hb0]⟩
    · push Not at h
      have hn : ∀ M, rmkE n M X i = none := fun M => by simpa using h M
      have : rmkGs n X i = .C := by
        unfold rmkGs; rw [dif_neg (by push Not; exact h)]
      right
      have hbC : b = .C := hG.symm.trans this
      rw [if_pos hbC]
      exact hn
  · rintro (⟨M, hM⟩ | h)
    · exact rmk2_Gs_of n X i M b hM
    · split_ifs at h with hb
      · subst hb
        unfold rmkGs
        rw [dif_neg]
        push Not
        intro M; simp [h M]
      · exact absurd h (Set.notMem_empty _)

lemma rmk2_meas_E (n : ℤ) (M i : ℕ) (b : Burger) : MeasurableSet {X | rmkE n M X i = some b} := by
  classical
  have := BM.measurable_window_fun (β := Bool) (n - M) n
    (fun r => decide (r.burgers.reverse[i]? = some b))
  have hs : {X | rmkE n M X i = some b} =
      (fun X => decide ((window X (n - M) n).burgers.reverse[i]? = some b)) ⁻¹' {true} := by
    ext X; simp [rmkE]
  rw [hs]; exact this (measurableSet_singleton _)

lemma rmk2_meas_Gs (n : ℤ) : Measurable (fun X i => rmkGs n X i) := by
  refine measurable_pi_iff.2 fun i => measurable_to_countable' fun b => ?_
  have : (fun X => rmkGs n X i) ⁻¹' {b} = {X | rmkGs n X i = b} := rfl
  rw [this, rmk2_Gs_set]
  refine (MeasurableSet.iUnion fun M => rmk2_meas_E n M i b).union ?_
  split_ifs
  · have : {X : Seq | ∀ M, rmkE n M X i = none} = ⋂ M, {X | rmkE n M X i = some .C}ᶜ ∩
        {X | rmkE n M X i = some .H}ᶜ := by
      ext X
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_compl_iff]
      constructor
      · intro h M; simp [h M]
      · intro h M
        rcases hE : rmkE n M X i with _ | b
        · rfl
        · cases b
          · exact absurd hE (h M).1
          · exact absurd hE (h M).2
    rw [this]
    exact MeasurableSet.iInter fun M => (rmk2_meas_E n M i _).compl.inter (rmk2_meas_E n M i _).compl
  · exact MeasurableSet.empty

lemma rmk2_Gs_ae (p : unitInterval) (n : ℤ) :
    ∀ᵐ X ∂(mu p), ∀ i, (∃ M, rmkE n M X i = some (rmkGs n X i)) ∧ rmkGs n X i = pastStackSeq X n i := by
  filter_upwards [pastStack_limit p] with X hX
  intro i
  obtain ⟨m0, hm0⟩ := Filter.eventually_atBot.1 (hX n i)
  have hM : rmkE n (n - m0).toNat X i = some (pastStackSeq X n i) := by
    unfold rmkE; exact hm0 _ (by omega)
  have hG := rmk2_Gs_of n X i _ _ hM
  exact ⟨⟨_, by rw [hG]; exact hM⟩, hG⟩

end POneLimit

section POneFinal

lemma rmk2_meas_Gs_eq (n : ℤ) (s : Finset ℕ) (β : ℕ → Burger) :
    MeasurableSet {X : Seq | ∀ i ∈ s, rmkGs n X i = β i} := by
  have : {X : Seq | ∀ i ∈ s, rmkGs n X i = β i} =
      ⋂ i ∈ (s : Set ℕ), {X | rmkGs n X i = β i} := by ext X; simp
  rw [this]
  exact MeasurableSet.biInter s.countable_toSet fun i _ =>
    ((measurable_pi_apply i).comp (rmk2_meas_Gs n)) (measurableSet_singleton (β i))

lemma rmk2_A_eq (p : unitInterval) (hp : (p : ℝ) = 1) (n : ℤ) (s : Finset ℕ)
    (β β' : ℕ → Burger) :
    (mu p) {X | ∀ i ∈ s, rmkGs n X i = β i} = (mu p) {X | ∀ i ∈ s, rmkGs n X i = β' i} := by
  classical
  have hlim : ∀ β : ℕ → Burger, Tendsto (fun M : ℕ =>
      (mu p) {X | rmkEv s β (segN X (n - M) (M + 1))}) atTop
      (𝓝 ((mu p) {X | ∀ i ∈ s, rmkGs n X i = β i})) := by
    intro β
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      (rmk2_meas_Gs_eq n s β) (fun M => ?_) ?_
    · have := Var.measurable_segN id Var.measurable_coord (n - M) (M + 1)
        (fun w => decide (rmkEv s β w))
      have hs : {X : Seq | rmkEv s β (segN X (n - M) (M + 1))} =
          (fun X => decide (rmkEv s β (segN (id X) (n - M) (M + 1)))) ⁻¹' {true} := by
        ext X; simp
      rw [hs]; exact this (measurableSet_singleton _)
    · filter_upwards [rmk2_Gs_ae p n] with X hX
      choose Mi hMi using fun i => (hX i).1
      refine Filter.eventually_atTop.2 ⟨s.sup Mi, fun M hM => ?_⟩
      have hE : ∀ i ∈ s, rmkE n M X i = some (rmkGs n X i) := fun i hi =>
        rmk2_E_mono n X i ((Finset.le_sup hi).trans hM) (hMi i)
      show rmkEv s β (segN X (n - M) (M + 1)) ↔ ∀ i ∈ s, rmkGs n X i = β i
      unfold rmkEv
      apply forall₂_congr
      intro i hi
      rw [← rmk2_E_eq, hE i hi, Option.some_inj]
  exact tendsto_nhds_unique (hlim β) ((hlim β').congr fun M =>
    (rmk2_window_sym p hp s β β' (n - M) (M + 1)).symm)

lemma rmk2_card_burger : Fintype.card Burger = 2 := rfl
lemma rmk2_A_val (p : unitInterval) (hp : (p : ℝ) = 1) (n : ℤ) (s : Finset ℕ)
    (β : ℕ → Burger) :
    (mu p) {X | ∀ i ∈ s, rmkGs n X i = β i} = ((2 : ℝ≥0∞) ^ s.card)⁻¹ := by
  classical
  set q := (mu p) {X | ∀ i ∈ s, rmkGs n X i = β i} with hq
  let ext : (s → Burger) → ℕ → Burger := fun γ i => if h : i ∈ s then γ ⟨i, h⟩ else .C
  let A : (s → Burger) → Set Seq := fun γ => {X | ∀ i ∈ s, rmkGs n X i = ext γ i}
  have hA : ∀ γ, (mu p) (A γ) = q := fun γ => (rmk2_A_eq p hp n s (ext γ) β)
  have hunion : (⋃ γ, A γ) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro X
    refine Set.mem_iUnion.2 ⟨fun i => rmkGs n X i, fun i hi => ?_⟩
    simp [ext, hi]
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro γ γ' hne
    rw [Function.onFun, Set.disjoint_left]
    intro X h1 h2
    apply hne
    funext ⟨i, hi⟩
    have e1 := h1 i hi
    have e2 := h2 i hi
    simp only [ext, dif_pos hi] at e1 e2
    exact e1.symm.trans e2
  have hsum := measure_iUnion (μ := mu p) hdisj (fun γ => rmk2_meas_Gs_eq n s (ext γ))
  rw [hunion, measure_univ, tsum_fintype] at hsum
  simp only [hA, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
    rmk2_card_burger, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
  have h2 : (2 : ℝ≥0∞) ^ s.card ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2' : (2 : ℝ≥0∞) ^ s.card ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  calc q = ((2 : ℝ≥0∞) ^ s.card)⁻¹ * ((2 : ℝ≥0∞) ^ s.card * q) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h2 h2', one_mul]
    _ = _ := by rw [← hsum, mul_one]

instance rmk2_fair_prob : IsProbabilityMeasure fairBurgerLaw := by
  constructor
  simp [fairBurgerLaw, ENNReal.inv_two_add_inv_two]

lemma rmk2_fair_singleton (b : Burger) : fairBurgerLaw {b} = 2⁻¹ := by
  cases b <;> simp [fairBurgerLaw, Measure.dirac_apply']

end POneFinal

/-- **l.329, l.347**: when `p = 1`, for each fixed `n` the burger stack `X(-∞,n)` (read from the
top) is an i.i.d. sequence of fair `C`/`H` symbols. -/
theorem _root_.Sheffield.p_one_stack_iid (p : unitInterval) (hp : (p : ℝ) = 1) (n : ℤ) :
    (mu p).map (fun X => pastStackSeq X n) = Measure.infinitePi (fun _ : ℕ => fairBurgerLaw) := by
  classical
  have hae : (fun X => pastStackSeq X n) =ᵐ[mu p] (fun X i => rmkGs n X i) :=
    (rmk2_Gs_ae p n).mono fun X hX => funext fun i => (hX i).2.symm
  rw [Measure.map_congr hae]
  set ν := (mu p).map (fun X i => rmkGs n X i) with hν
  have hGm := rmk2_meas_Gs n
  apply Measure.eq_infinitePi
  intro s t ht
  have hres : ν.map (s.restrict) = Measure.pi (fun _ : s => fairBurgerLaw) := by
    rw [Measure.ext_iff_singleton]
    intro γ
    rw [Measure.map_apply (Finset.measurable_restrict s) (measurableSet_singleton γ), hν,
      Measure.map_apply hGm ((Finset.measurable_restrict s) (measurableSet_singleton γ)),
      ← Set.univ_pi_singleton, Measure.pi_pi]
    simp only [rmk2_fair_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [← ENNReal.inv_pow]
    let β : ℕ → Burger := fun i => if h : i ∈ s then γ ⟨i, h⟩ else .C
    rw [← rmk2_A_val p hp n s β]
    congr 1
    ext X
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_singleton_iff, Set.mem_setOf_eq,
      Finset.restrict, β]
    constructor
    · intro h i hi; rw [dif_pos hi]; exact h ⟨i, hi⟩
    · intro h i; have := h i.1 i.2; rwa [dif_pos i.2] at this
  have hset : Set.pi (s : Set ℕ) t = s.restrict ⁻¹' Set.univ.pi (fun i : s => t i) := by
    ext x; simp [Finset.restrict]
  rw [hset, ← Measure.map_apply (Finset.measurable_restrict s)
    (MeasurableSet.univ_pi fun i => ht i), hres, Measure.pi_pi]
  exact Finset.prod_coe_sort s (fun i => fairBurgerLaw (t i))

end Sheffield.Proved
