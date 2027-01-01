/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Proofs.Tightness

/-!
# S7: `χ = 2 ⇒ √k · μ(X(-k,-1) has no burger) → 0`

Proof of `BM.S7_burgerless` (Brownian.lean), following `hard_plans.md` §0 S2, S7.

* **S2** (local bound). For a past event `A` (depending on `X(-1..-m)`) the increments
  `ξ_m, …, ξ_{m+ℓ-1}` are fair `±1` coins independent of `A` (proved from `integral_mul_xi`), so
  `μ(A, S_{m+ℓ} - S_m = 2j - ℓ) = μ(A) · C(ℓ,j)/2^ℓ ≤ μ(A)/√ℓ` (`ℓ C(ℓ,j)² ≤ 4^ℓ`).
* **Conditioning** at `m = ⌊k/2⌋`, summing over the value of `S_m`:
  `μ(𝔄_m, S_k = c) ≤ μ(𝔄_m)/√(k-m) ≤ 2/√(m(k-m)) ≤ 6/k`.
* **Event inclusion.** On `E_k := {X(-k,-1) has no burger}` every suffix window has no burger
  (`burgers_suffix_reduce_append`), so `𝔄_k` holds; a.s. `E_k = {k < J}`.
* **Assembly.** `μ(E_k) ≤ ⌊δ√k⌋ · 6/k + (-tailC k)/(δ√k - 1)` and `tailC → 0` (`χ = 2`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield.Proved.BM
open Sheffield Sheffield.Proved Sheffield.Proved.Var Sheffield.Proved.Tight

/-! ## Combinatorics: `ℓ · C(ℓ,j)² ≤ 4^ℓ` -/

lemma s7_cb_sq (n : ℕ) : (2 * n + 1) * (Nat.centralBinom n) ^ 2 ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have key : (n + 1) ^ 2 * ((2 * (n + 1) + 1) * Nat.centralBinom (n + 1) ^ 2) ≤
        (n + 1) ^ 2 * 16 ^ (n + 1) := by
      calc (n + 1) ^ 2 * ((2 * (n + 1) + 1) * Nat.centralBinom (n + 1) ^ 2)
          = (2 * n + 3) * ((n + 1) * Nat.centralBinom (n + 1)) ^ 2 := by ring
        _ = (2 * n + 3) * (2 * (2 * n + 1) * Nat.centralBinom n) ^ 2 := by rw [h]
        _ = 4 * (2 * n + 3) * (2 * n + 1) * ((2 * n + 1) * Nat.centralBinom n ^ 2) := by ring
        _ ≤ 4 * (2 * n + 3) * (2 * n + 1) * 16 ^ n := Nat.mul_le_mul_left _ ih
        _ ≤ 16 * (n + 1) ^ 2 * 16 ^ n := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

lemma s7_choose_sq_le (ℓ j : ℕ) : ℓ * (ℓ.choose j) ^ 2 ≤ 4 ^ ℓ := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' ℓ
  · have h1 : (2 * n).choose j ≤ Nat.centralBinom n := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have := Nat.choose_le_middle j (2 * n)
      rwa [show 2 * n / 2 = n by omega] at this
    calc 2 * n * ((2 * n).choose j) ^ 2 ≤ (2 * n + 1) * (Nat.centralBinom n) ^ 2 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h1 2)
      _ ≤ 16 ^ n := s7_cb_sq n
      _ = 4 ^ (2 * n) := by rw [pow_mul]; norm_num
  · have h1 : (2 * n + 1).choose j ≤ (2 * n + 1).choose n := by
      have := Nat.choose_le_middle j (2 * n + 1)
      rwa [show (2 * n + 1) / 2 = n by omega] at this
    have h2 : Nat.centralBinom (n + 1) = 2 * (2 * n + 1).choose n := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1) = (2 * n + 1) + 1 by ring,
        Nat.choose_succ_succ, Nat.choose_symm_half]
      ring
    have h3 := s7_cb_sq (n + 1)
    have : 4 * ((2 * n + 1) * ((2 * n + 1).choose j) ^ 2) ≤ 4 * 4 ^ (2 * n + 1) := by
      calc 4 * ((2 * n + 1) * ((2 * n + 1).choose j) ^ 2)
          ≤ 4 * ((2 * n + 1) * ((2 * n + 1).choose n) ^ 2) := by gcongr
        _ = (2 * n + 1) * (Nat.centralBinom (n + 1)) ^ 2 := by rw [h2]; ring
        _ ≤ (2 * (n + 1) + 1) * Nat.centralBinom (n + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 16 ^ (n + 1) := h3
        _ = 4 * 4 ^ (2 * n + 1) := by
          rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul]; ring
    exact Nat.le_of_mul_le_mul_left this (by norm_num)

lemma s7_choose_div_le (ℓ j : ℕ) (hℓ : 1 ≤ ℓ) :
    ((ℓ.choose j : ℕ) : ℝ) / 2 ^ ℓ ≤ 1 / Real.sqrt ℓ := by
  have hN := s7_choose_sq_le ℓ j
  have hR : (ℓ : ℝ) * ((ℓ.choose j : ℕ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ ℓ) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).2 hN
    push_cast at this
    rw [← pow_mul, mul_comm ℓ 2, pow_mul]; norm_num; exact this
  have hs : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 (by exact_mod_cast hℓ)
  have hsq : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt (by positivity)
  have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
  rw [le_div_iff₀ hs]
  have ha0 : 0 ≤ ((ℓ.choose j : ℕ) : ℝ) / 2 ^ ℓ := by positivity
  have : (((ℓ.choose j : ℕ) : ℝ) / 2 ^ ℓ * Real.sqrt ℓ) ^ 2 ≤ 1 := by
    rw [mul_pow, hsq, div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith
  nlinarith [mul_nonneg ha0 hs.le]

/-! ## S2: the increments after time `m` are fair coins independent of the past -/

lemma s7_half (p : unitInterval) {n : ℕ} {B : Seq → Prop} (hB : DepPast n B) (e : ℤ)
    (he : e = 1 ∨ e = -1) :
    (mu p).real {X | B X ∧ xi n X = e} = (mu p).real {X | B X} / 2 := by
  classical
  have hd1 : DepPast (n + 1) (fun X => B X ∧ xi n X = 1) :=
    DepPast.comp₂ (hB.mono (Nat.le_succ n)) (xi_dep n) (fun b x => b ∧ x = 1)
  have hd2 : DepPast (n + 1) (fun X => B X ∧ xi n X = -1) :=
    DepPast.comp₂ (hB.mono (Nat.le_succ n)) (xi_dep n) (fun b x => b ∧ x = -1)
  have hI := integral_mul_xi p n (ite_dep hB)
  have e1 : (fun X => (if B X then (1 : ℝ) else 0) * (xi n X : ℝ)) = fun X =>
      (if B X ∧ xi n X = 1 then (1 : ℝ) else 0) - (if B X ∧ xi n X = -1 then (1 : ℝ) else 0) := by
    funext X
    by_cases hb : B X <;> rcases xi_cases n X with h | h <;> simp [hb, h]
  have e2 : (fun X => if B X then (1 : ℝ) else 0) = fun X =>
      (if B X ∧ xi n X = 1 then (1 : ℝ) else 0) + (if B X ∧ xi n X = -1 then (1 : ℝ) else 0) := by
    funext X
    by_cases hb : B X <;> rcases xi_cases n X with h | h <;> simp [hb, h]
  have i1 := DepPast.integrable p (ite_dep hd1)
  have i2 := DepPast.integrable p (ite_dep hd2)
  rw [e1, integral_sub i1 i2, integral_ind p hd1.measurableSet,
    integral_ind p hd2.measurableSet] at hI
  have hB' := integral_ind p hB.measurableSet
  rw [e2, integral_add i1 i2, integral_ind p hd1.measurableSet,
    integral_ind p hd2.measurableSet] at hB'
  rcases he with rfl | rfl <;> linarith

lemma s7_walk_form (m ℓ : ℕ) (X : Seq) : ∃ j ≤ ℓ, Sw (m + ℓ) X - Sw m X = 2 * (j : ℤ) - ℓ := by
  induction ℓ with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ ℓ ih =>
    obtain ⟨j, hj, h⟩ := ih
    rw [show m + (ℓ + 1) = m + ℓ + 1 by ring, Sw_succ]
    rcases xi_cases (m + ℓ) X with h' | h'
    · exact ⟨j + 1, by omega, by rw [h']; push_cast; omega⟩
    · exact ⟨j, by omega, by rw [h']; push_cast; omega⟩

lemma s7_D_dep (m ℓ : ℕ) {A : Seq → Prop} (hA : DepPast m A) (c : ℤ) :
    DepPast (m + ℓ) (fun X => A X ∧ Sw (m + ℓ) X - Sw m X = c) :=
  DepPast.comp₂ (hA.mono (by omega))
    (DepPast.comp₂ (Sw_dep (m + ℓ)) ((Sw_dep m).mono (by omega)) (fun a b => a - b))
    (fun a d => a ∧ d = c)

lemma s7_law (p : unitInterval) (m : ℕ) {A : Seq → Prop} (hA : DepPast m A) (ℓ : ℕ) :
    ∀ j : ℕ, (mu p).real {X | A X ∧ Sw (m + ℓ) X - Sw m X = 2 * (j : ℤ) - ℓ} =
      (mu p).real {X | A X} * (((ℓ.choose j : ℕ) : ℝ) / 2 ^ ℓ) := by
  induction ℓ with
  | zero =>
    intro j
    rcases j with _ | j
    · simp
    · have : {X | A X ∧ Sw (m + 0) X - Sw m X = 2 * ((j + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)} = ∅ := by
        ext X; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _; simp; omega
      rw [this]; simp
  | succ ℓ ih =>
    intro j
    have hS : ∀ X, Sw (m + (ℓ + 1)) X - Sw m X = Sw (m + ℓ) X - Sw m X + xi (m + ℓ) X := by
      intro X; rw [show m + (ℓ + 1) = m + ℓ + 1 by ring, Sw_succ]; ring
    rcases j with _ | j
    · have e : {X | A X ∧ Sw (m + (ℓ + 1)) X - Sw m X = 2 * ((0 : ℕ) : ℤ) - ((ℓ + 1 : ℕ) : ℤ)} =
          {X | (A X ∧ Sw (m + ℓ) X - Sw m X = 2 * ((0 : ℕ) : ℤ) - (ℓ : ℤ)) ∧
            xi (m + ℓ) X = -1} := by
        ext X
        simp only [Set.mem_setOf_eq, hS]
        obtain ⟨i, _, hw⟩ := s7_walk_form m ℓ X
        rcases xi_cases (m + ℓ) X with h | h <;> rw [h] <;> constructor <;>
          rintro ⟨h1, h2⟩ <;> first | omega | exact ⟨⟨h1, by omega⟩, rfl⟩ | exact ⟨h1.1, by omega⟩
      rw [e, s7_half p (s7_D_dep m ℓ hA _) _ (Or.inr rfl), ih 0]
      simp only [Nat.choose_zero_right, Nat.cast_one]
      rw [pow_succ]; ring
    · have e : {X | A X ∧ Sw (m + (ℓ + 1)) X - Sw m X =
            2 * ((j + 1 : ℕ) : ℤ) - ((ℓ + 1 : ℕ) : ℤ)} =
          {X | (A X ∧ Sw (m + ℓ) X - Sw m X = 2 * ((j + 1 : ℕ) : ℤ) - (ℓ : ℤ)) ∧
            xi (m + ℓ) X = -1} ∪
          {X | (A X ∧ Sw (m + ℓ) X - Sw m X = 2 * (j : ℤ) - (ℓ : ℤ)) ∧ xi (m + ℓ) X = 1} := by
        ext X
        simp only [Set.mem_setOf_eq, Set.mem_union, hS]
        rcases xi_cases (m + ℓ) X with h | h <;> rw [h] <;> constructor
        · rintro ⟨h1, h2⟩; right; exact ⟨⟨h1, by push_cast at h2 ⊢; omega⟩, rfl⟩
        · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, _⟩)
          · exact absurd h3 (by norm_num)
          · exact ⟨h1, by push_cast at h2 ⊢; omega⟩
        · rintro ⟨h1, h2⟩; left; exact ⟨⟨h1, by push_cast at h2 ⊢; omega⟩, rfl⟩
        · rintro (⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, h3⟩)
          · exact ⟨h1, by push_cast at h2 ⊢; omega⟩
          · exact absurd h3 (by norm_num)
      have hdisj : Disjoint
          {X | (A X ∧ Sw (m + ℓ) X - Sw m X = 2 * ((j + 1 : ℕ) : ℤ) - (ℓ : ℤ)) ∧
            xi (m + ℓ) X = -1}
          {X | (A X ∧ Sw (m + ℓ) X - Sw m X = 2 * (j : ℤ) - (ℓ : ℤ)) ∧ xi (m + ℓ) X = 1} := by
        rw [Set.disjoint_left]
        rintro X ⟨_, h1⟩ ⟨_, h2⟩
        rw [h1] at h2; exact absurd h2 (by norm_num)
      have hm2 : MeasurableSet
          {X | (A X ∧ Sw (m + ℓ) X - Sw m X = 2 * (j : ℤ) - (ℓ : ℤ)) ∧ xi (m + ℓ) X = 1} :=
        (DepPast.comp₂ ((s7_D_dep m ℓ hA (2 * (j : ℤ) - (ℓ : ℤ))).mono (Nat.le_succ _))
          (xi_dep (m + ℓ)) (fun b x => b ∧ x = 1)).measurableSet
      rw [e, measureReal_union hdisj hm2, s7_half p (s7_D_dep m ℓ hA _) _ (Or.inr rfl),
        s7_half p (s7_D_dep m ℓ hA _) _ (Or.inl rfl), ih (j + 1), ih j, Nat.choose_succ_succ]
      push_cast
      rw [pow_succ]; ring

/-- **S2** in the form needed: `μ(A, S_{m+ℓ} - S_m = c) ≤ μ(A)/√ℓ` for a past event `A`. -/
lemma s7_loc (p : unitInterval) (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) {A : Seq → Prop} (hA : DepPast m A)
    (c : ℤ) :
    (mu p).real {X | A X ∧ Sw (m + ℓ) X - Sw m X = c} ≤ (mu p).real {X | A X} / Real.sqrt ℓ := by
  by_cases hc : ∃ j : ℕ, c = 2 * (j : ℤ) - ℓ
  · obtain ⟨j, rfl⟩ := hc
    rw [s7_law p m hA ℓ j]
    calc (mu p).real {X | A X} * (((ℓ.choose j : ℕ) : ℝ) / 2 ^ ℓ)
        ≤ (mu p).real {X | A X} * (1 / Real.sqrt ℓ) :=
          mul_le_mul_of_nonneg_left (s7_choose_div_le ℓ j hℓ) measureReal_nonneg
      _ = _ := by ring
  · have : {X | A X ∧ Sw (m + ℓ) X - Sw m X = c} = ∅ := by
      ext X
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h
      obtain ⟨i, _, hw⟩ := s7_walk_form m ℓ X
      exact hc ⟨i, by rw [← h, hw]⟩
    rw [this, measureReal_empty]; positivity

/-- Conditioning on the past up to `m`: `μ(𝔄_m, S_{m+ℓ} = c) ≤ μ(𝔄_m)/√ℓ`. -/
lemma s7_cond (p : unitInterval) (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) (c : ℤ) :
    (mu p).real {X | Ak m X ∧ Sw (m + ℓ) X = c} ≤ Pk p m / Real.sqrt ℓ := by
  have hdg : ∀ s : ℤ, DepPast m (fun X => Ak m X ∧ Sw m X = s) := fun s =>
    DepPast.comp₂ (Ak_dep m) (Sw_dep m) (fun a b => a ∧ b = s)
  have hsub : {X | Ak m X ∧ Sw (m + ℓ) X = c} ⊆ ⋃ s ∈ Finset.Icc (-(m : ℤ)) 0,
      {X | (Ak m X ∧ Sw m X = s) ∧ Sw (m + ℓ) X - Sw m X = c - s} := by
    rintro X ⟨hA, hS⟩
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_setOf_eq, exists_prop]
    obtain ⟨i, _, hw⟩ := s7_walk_form 0 m X
    rw [zero_add, Sw_zero] at hw
    have := hA m le_rfl
    exact ⟨Sw m X, ⟨by omega, this⟩, ⟨hA, rfl⟩, by omega⟩
  calc (mu p).real {X | Ak m X ∧ Sw (m + ℓ) X = c}
      ≤ (mu p).real (⋃ s ∈ Finset.Icc (-(m : ℤ)) 0,
          {X | (Ak m X ∧ Sw m X = s) ∧ Sw (m + ℓ) X - Sw m X = c - s}) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ s ∈ Finset.Icc (-(m : ℤ)) 0,
          (mu p).real {X | (Ak m X ∧ Sw m X = s) ∧ Sw (m + ℓ) X - Sw m X = c - s} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ Finset.Icc (-(m : ℤ)) 0, (mu p).real {X | Ak m X ∧ Sw m X = s} / Real.sqrt ℓ :=
        Finset.sum_le_sum fun s _ => s7_loc p m ℓ hℓ (hdg s) (c - s)
    _ = (mu p).real (⋃ s ∈ Finset.Icc (-(m : ℤ)) 0, {X | Ak m X ∧ Sw m X = s}) /
          Real.sqrt ℓ := by
        rw [measureReal_biUnion_finset, Finset.sum_div]
        · intro s _ t _ hst
          rw [Function.onFun, Set.disjoint_left]
          rintro X ⟨_, h1⟩ ⟨_, h2⟩
          exact hst (h1.symm.trans h2)
        · intro s _; exact (hdg s).measurableSet
    _ ≤ Pk p m / Real.sqrt ℓ := by
        refine div_le_div_of_nonneg_right (measureReal_mono ?_ (measure_ne_top _ _)) (Real.sqrt_nonneg _)
        intro X hX
        simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop] at hX
        obtain ⟨_, _, h, _⟩ := hX
        exact h

/-! ## The event `E_k = {X(-k,-1) has no burger}` -/

/-- `E_k`: the window `X(-k,-1)` contains no burger. -/
def Ek (k : ℕ) (X : Seq) : Prop := (window X (-(k : ℤ)) (-1)).burgers = []

lemma Ek_dep (k : ℕ) : DepPast k (Ek k) := by
  intro X X' h
  unfold Ek
  rw [window_P, window_P, segP_dep k X X' h]

lemma s7_segP_append (X : Seq) (j d : ℕ) : ∃ w, segP (j + d) X = w ++ segP j X := by
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨X (-(((j + d : ℕ) : ℤ) + 1)) :: w, ?_⟩
    rw [show j + (d + 1) = j + d + 1 by ring, segP_succ, hw]; rfl

lemma Ek_Apre {k : ℕ} {X : Seq} (h : Ek k X) : Apre k X := by
  intro j hj1 hjk
  obtain ⟨w, hw⟩ := s7_segP_append X j (k - j)
  have hs := Sheffield.burgers_suffix_reduce_append w (segP j X)
  rw [← hw, show j + (k - j) = k by omega, ← window_P X k] at hs
  unfold Ek at h
  rw [h] at hs
  exact List.suffix_nil.mp hs

lemma Ek_Ak {k : ℕ} {X : Seq} (h : Ek k X) : Ak k X := by
  have hA := Ek_Apre h
  exact fun j hj => Apre_Sw_nonpos (fun i h1 h2 => hA i h1 (h2.trans hj))

open scoped Classical in
lemma s7_int_eq (p : unitInterval) (k : ℕ) :
    ∫ X, (if Ek k X then (1 : ℝ) else 0) * (-(Sw k X : ℝ)) ∂(mu p) = - tailC p k := by
  unfold tailC
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_Jfin p] with X hX
  show (if Ek k X then (1 : ℝ) else 0) * (-(Sw k X : ℝ)) =
    -(if k < Jtime X then (couSeg X (-(k : ℤ)) (-1) : ℝ) else 0)
  rw [couSeg_eq_Sw]
  by_cases hE : Ek k X
  · have : k < Jtime X := (lt_J_iff hX k).2 (Ek_Apre hE)
    simp [hE, this]
  · have : ¬ k < Jtime X := fun h => hE (L16_1 h).2.2
    simp [hE, this]

open scoped Classical in
lemma s7_f_nonneg (k : ℕ) (X : Seq) : 0 ≤ (if Ek k X then (1 : ℝ) else 0) * (-(Sw k X : ℝ)) := by
  by_cases hE : Ek k X
  · have := Ek_Ak hE k le_rfl
    have : (Sw k X : ℝ) ≤ 0 := by exact_mod_cast this
    simp [hE]; linarith
  · simp [hE]

lemma s7_tailC_nonpos (p : unitInterval) (k : ℕ) : 0 ≤ - tailC p k := by
  classical
  rw [← s7_int_eq]
  exact integral_nonneg fun X => s7_f_nonneg k X

/-- Markov: `μ(E_k, -S_k > t) ≤ -tailC k / t`. -/
lemma s7_second (p : unitInterval) (k : ℕ) (t : ℝ) (ht : 0 < t) :
    (mu p).real {X | Ek k X ∧ t < -(Sw k X : ℝ)} ≤ - tailC p k / t := by
  classical
  have hfd : DepPast k (fun X => (if Ek k X then (1 : ℝ) else 0) * (-(Sw k X : ℝ))) :=
    DepPast.comp₂ (ite_dep (Ek_dep k)) (Sw_dep k) (fun a b => a * (-(b : ℝ)))
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := mu p)
    (Eventually.of_forall fun X => s7_f_nonneg k X) (DepPast.integrable p hfd) t
  rw [s7_int_eq] at hM
  have hsub : {X | Ek k X ∧ t < -(Sw k X : ℝ)} ⊆
      {X | t ≤ (if Ek k X then (1 : ℝ) else 0) * (-(Sw k X : ℝ))} := by
    rintro X ⟨hE, hlt⟩
    simp only [Set.mem_setOf_eq, if_pos hE, one_mul]
    exact hlt.le
  rw [le_div_iff₀ ht]
  have := measureReal_mono (μ := mu p) hsub (measure_ne_top _ _)
  nlinarith

/-! ## Assembly -/

lemma s7_key (p : unitInterval) (k : ℕ) (hk : 2 ≤ k) (δ : ℝ) (hδ : 0 < δ)
    (h2 : 2 ≤ δ * Real.sqrt k) :
    Real.sqrt k * (mu p).real {X | Ek k X} ≤ 6 * δ + 2 * (- tailC p k) / δ := by
  set m := k / 2 with hm
  set ℓ := k - m with hl
  have hm1 : 1 ≤ m := by omega
  have hℓ1 : 1 ≤ ℓ := by omega
  have hmk : m + ℓ = k := by omega
  set N := ⌊δ * Real.sqrt k⌋₊ with hN
  have hS1 : (mu p).real {X | Ek k X ∧ 1 - (Sw k X : ℝ) ≤ δ * Real.sqrt k} ≤
      N * (Pk p m / Real.sqrt ℓ) := by
    calc (mu p).real {X | Ek k X ∧ 1 - (Sw k X : ℝ) ≤ δ * Real.sqrt k}
        ≤ (mu p).real (⋃ y ∈ Finset.range N, {X | Ak m X ∧ Sw (m + ℓ) X = -(y : ℤ)}) := by
          refine measureReal_mono ?_ (measure_ne_top _ _)
          rintro X ⟨hE, hle⟩
          simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_setOf_eq]
          have hA := Ek_Ak hE
          have hs := hA k le_rfl
          have hc : (((-Sw k X).toNat : ℕ) : ℤ) = -Sw k X := Int.toNat_of_nonneg (by omega)
          have hcR : (((-Sw k X).toNat : ℕ) : ℝ) = -(Sw k X : ℝ) := by exact_mod_cast hc
          refine ⟨(-Sw k X).toNat, ?_, Ak_mono (by omega) hA, ?_⟩
          · rw [Nat.lt_iff_add_one_le]
            apply Nat.le_floor
            push_cast
            linarith
          · rw [hmk, hc]; ring
      _ ≤ ∑ y ∈ Finset.range N, (mu p).real {X | Ak m X ∧ Sw (m + ℓ) X = -(y : ℤ)} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ y ∈ Finset.range N, Pk p m / Real.sqrt ℓ :=
          Finset.sum_le_sum fun y _ => s7_cond p m ℓ hℓ1 _
      _ = N * (Pk p m / Real.sqrt ℓ) := by simp
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < k))
  have hS2 : (mu p).real {X | Ek k X ∧ δ * Real.sqrt k < 1 - (Sw k X : ℝ)} ≤
      - tailC p k / (δ * Real.sqrt k - 1) := by
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (s7_second p k _ (by linarith))
    rintro X ⟨hE, hlt⟩
    exact ⟨hE, by linarith⟩
  have hcover : (mu p).real {X | Ek k X} ≤
      (mu p).real {X | Ek k X ∧ 1 - (Sw k X : ℝ) ≤ δ * Real.sqrt k} +
      (mu p).real {X | Ek k X ∧ δ * Real.sqrt k < 1 - (Sw k X : ℝ)} := by
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    intro X hX
    by_cases h : 1 - (Sw k X : ℝ) ≤ δ * Real.sqrt k
    · exact Or.inl ⟨hX, h⟩
    · exact Or.inr ⟨hX, lt_of_not_ge h⟩
  -- arithmetic
  have hNle : (N : ℝ) ≤ δ * Real.sqrt k := Nat.floor_le (by positivity)
  have hP : Pk p m ≤ 2 / Real.sqrt m := S1d p m hm1
  have hP0 : 0 ≤ Pk p m := Pk_nonneg p m
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm1)
  have hsl : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 (by exact_mod_cast hℓ1)
  have hkk : Real.sqrt k ^ 2 = k := Real.sq_sqrt (by positivity)
  have hk3 : (k : ℝ) ≤ 3 * (Real.sqrt m * Real.sqrt ℓ) := by
    have h1 : (k : ℝ) - 1 ≤ 2 * m := by
      have : k ≤ 2 * m + 1 := by omega
      have : (k : ℝ) ≤ 2 * m + 1 := by exact_mod_cast this
      linarith
    have h2' : (k : ℝ) ≤ 2 * ℓ := by
      have : k ≤ 2 * ℓ := by omega
      exact_mod_cast this
    have h3 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hsq : ((k : ℝ) / 3) ^ 2 ≤ (m : ℝ) * ℓ := by
      nlinarith [mul_le_mul h1 h2' (by linarith) (by positivity)]
    rw [← Real.sqrt_mul (by positivity)]
    have := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at this
    linarith
  have hT0 := s7_tailC_nonpos p k
  have hT1 : Real.sqrt k * (N * (Pk p m / Real.sqrt ℓ)) ≤ 6 * δ := by
    calc Real.sqrt k * (N * (Pk p m / Real.sqrt ℓ))
        ≤ Real.sqrt k * ((δ * Real.sqrt k) * ((2 / Real.sqrt m) / Real.sqrt ℓ)) := by
          gcongr
      _ = 2 * δ * Real.sqrt k ^ 2 / (Real.sqrt m * Real.sqrt ℓ) := by
          field_simp
      _ ≤ 6 * δ := by
          rw [hkk, div_le_iff₀ (by positivity)]
          nlinarith
  have hT2 : Real.sqrt k * (- tailC p k / (δ * Real.sqrt k - 1)) ≤ 2 * (- tailC p k) / δ := by
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) hδ]
    nlinarith
  calc Real.sqrt k * (mu p).real {X | Ek k X}
      ≤ Real.sqrt k * (N * (Pk p m / Real.sqrt ℓ) + - tailC p k / (δ * Real.sqrt k - 1)) :=
        mul_le_mul_of_nonneg_left (hcover.trans (add_le_add hS1 hS2)) hsk.le
    _ ≤ 6 * δ + 2 * (- tailC p k) / δ := by rw [mul_add]; linarith

/-- **S7** (`hard_plans.md` §0): if `χ = 2` then `√k · μ(X(-k,-1) has no burger) → 0`.
Statement verbatim from `BM.S7_burgerless` (Brownian.lean). -/
theorem S7_burgerless_proved (p : unitInterval) (hchi : chi p = 2) :
    Tendsto (fun k : ℕ => Real.sqrt k *
      (mu p).real {X | (window X (-(k : ℤ)) (-1)).burgers = []}) atTop (𝓝 0) := by
  have hC := (Sheffield.chi_eq_two_iff p).1 hchi
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / 12 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 hC) (ε * δ / 4) (by positivity)
  obtain ⟨N2, hN2⟩ := exists_nat_gt ((2 / δ) ^ 2)
  refine ⟨max (max N1 N2) 2, fun k hk => ?_⟩
  have hk2 : 2 ≤ k := le_of_max_le_right hk
  have hkN1 : N1 ≤ k := le_of_max_le_left (le_of_max_le_left hk)
  have hkN2 : N2 ≤ k := le_of_max_le_right (le_of_max_le_left hk)
  have hsq : 2 ≤ δ * Real.sqrt k := by
    have h1 : (2 / δ) ^ 2 < (k : ℝ) := hN2.trans_le (by exact_mod_cast hkN2)
    have h2 : 2 / δ < Real.sqrt k := by
      rw [Real.lt_sqrt (by positivity)]; exact h1
    rw [div_lt_iff₀ hδ] at h2
    linarith
  have hkey := s7_key p k hk2 δ hδ hsq
  have ht := hN1 k hkN1
  rw [Real.dist_eq, sub_zero] at ht
  have ht' : - tailC p k < ε * δ / 4 := by
    have := neg_abs_le (tailC p k); have := abs_lt.1 ht; linarith
  have hpos : 0 ≤ Real.sqrt k * (mu p).real {X | (window X (-(k : ℤ)) (-1)).burgers = []} :=
    mul_nonneg (Real.sqrt_nonneg _) measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos]
  have h3 : 2 * (- tailC p k) / δ < ε / 2 := by
    rw [div_lt_iff₀ hδ]; nlinarith
  calc Real.sqrt k * (mu p).real {X | (window X (-(k : ℤ)) (-1)).burgers = []}
      ≤ 6 * δ + 2 * (- tailC p k) / δ := hkey
    _ < ε := by rw [hδdef] at h3 ⊢; linarith

end Sheffield.Proved.BM
