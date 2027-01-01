/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Proofs.Brownian

/-!
# T1.4-T1.7: fdd convergence of the walk (characteristic-function form)

Proof of `BM.T1_charFun_walk` (Brownian.lean), under the name `T1_charFun_walk_proved`, with the
same hypotheses `L1Stmt p`, `L12Stmt p` and `hEF` (step (2), i.e. S7).

Route (a repaired version of `hard_plans.md` T1.4-T1.7, avoiding any sorting of the times):
* the linear form is `L(f|_I) = Σ_s ⟪θ_s, f(s)⟫`; replace `f(s)` by `ε A_{n_s}`, `n_s = ⌊s/ε²⌋`
  (error `≤ ε` per time);
* fix a mesh `h`; let `m = ⌊h/ε²⌋` and replace `A_{n_s}` by `A_{j_s m}`, `j_s = ⌊n_s/m⌋`
  (`L¹` error `≤ C √(ε² m) ≤ C√h`, from L12);
* `A_{jm} = Σ_{i ∈ [-K,K)} ι(j,i) Δ_i` with `Δ_i` the increment over the block `(im, (i+1)m]`;
* replace each `Δ_i` by a local increment `G_i` (a function of `X` on the block): for `p ≤ 1/2`
  `G = (dis, cou)` of the reduced block word (error `≤ #F`, `o(√m)` by `hEF`); for `p > 1/2`
  `G = (0, cou)` (error `|𝒟|`, `o(√m)` by L1);
* the `G_i` are independent with the law of `G_0`; Taylor expansion of each factor plus the
  product bound gives `exp(-h Σ_i q(c_i)/2)` up to `C√h`, and `h Σ_i q(c_i)` is within `C h` of
  the covariance form of `gaussCF`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield.Proved.BM
open Sheffield Sheffield.Proved

/-! ## 1. Elementary lemmas -/

lemma norm_prod_sub_prod_le' {ι : Type*} (s : Finset ι) (u v : ι → ℂ)
    (hu : ∀ i ∈ s, ‖u i‖ ≤ 1) (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) :
    ‖∏ i ∈ s, u i - ∏ i ∈ s, v i‖ ≤ ∑ i ∈ s, ‖u i - v i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hu' : ∀ i ∈ s, ‖u i‖ ≤ 1 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' : ∀ i ∈ s, ‖v i‖ ≤ 1 := fun i hi => hv i (Finset.mem_insert_of_mem hi)
    have h1 : ‖∏ i ∈ s, u i‖ ≤ 1 :=
      (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hu')
    have hva : ‖v a‖ ≤ 1 := hv a (Finset.mem_insert_self a s)
    have e : u a * ∏ i ∈ s, u i - v a * ∏ i ∈ s, v i =
        (u a - v a) * ∏ i ∈ s, u i + v a * (∏ i ∈ s, u i - ∏ i ∈ s, v i) := by ring
    rw [e]
    calc _ ≤ ‖u a - v a‖ * ‖∏ i ∈ s, u i‖ + ‖v a‖ * ‖∏ i ∈ s, u i - ∏ i ∈ s, v i‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ ‖u a - v a‖ * 1 + 1 * ∑ i ∈ s, ‖u i - v i‖ :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
            (mul_le_mul hva (ih hu' hv') (norm_nonneg _) zero_le_one)
      _ = _ := by ring

lemma abs_exp_sub_exp_le {a b B : ℝ} (ha : a ≤ B) (hb : b ≤ B) :
    |Real.exp a - Real.exp b| ≤ Real.exp B * |a - b| := by
  wlog h : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this hb ha (by linarith)
  have h1 : Real.exp a = Real.exp b * Real.exp (-(b - a)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by linarith [Real.add_one_le_exp (-(b - a))]
  have h3 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.2 h
  have h4 : Real.exp b ≤ Real.exp B := Real.exp_le_exp.2 hb
  have hb0 := Real.exp_pos b
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  calc -(Real.exp a - Real.exp b) = Real.exp b * (1 - Real.exp (-(b - a))) := by rw [h1]; ring
    _ ≤ Real.exp b * (b - a) := mul_le_mul_of_nonneg_left (by linarith) hb0.le
    _ ≤ Real.exp B * (b - a) := mul_le_mul_of_nonneg_right h4 (by linarith)
    _ = Real.exp B * -(a - b) := by ring

lemma norm_cexp_sub_cexp_le (x y : ℝ) :
    ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ |x - y| := by
  have e : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
      Complex.exp (y * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)

/-! ### The covariance kernel -/

lemma covK_eq (x y : ℝ) : covK x y = max (min x y) 0 + max (-max x y) 0 := by
  unfold covK
  by_cases h1 : 0 ≤ x ∧ 0 ≤ y
  · rw [if_pos h1]; obtain ⟨hx, hy⟩ := h1
    simp only [min_def, max_def]; split_ifs <;> linarith
  · rw [if_neg h1]
    by_cases h2 : x ≤ 0 ∧ y ≤ 0
    · rw [if_pos h2]; obtain ⟨hx, hy⟩ := h2
      simp only [min_def, max_def]; split_ifs <;> linarith
    · rw [if_neg h2]
      rw [not_and_or, not_le, not_le] at h1 h2
      simp only [min_def, max_def]
      split_ifs <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

lemma covK_smul {h : ℝ} (hh : 0 ≤ h) (x y : ℝ) : covK (h * x) (h * y) = h * covK x y := by
  have hm : ∀ z : ℝ, max (h * z) 0 = h * max z 0 := fun z => by
    rw [mul_max_of_nonneg _ _ hh, mul_zero]
  rw [covK_eq, covK_eq, ← mul_min_of_nonneg _ _ hh, ← mul_max_of_nonneg _ _ hh, hm,
    show -(h * max x y) = h * -max x y by ring, hm]; ring

lemma covK_lip (x y x' y' : ℝ) : |covK x y - covK x' y'| ≤ 2 * (|x - x'| + |y - y'|) := by
  rw [covK_eq, covK_eq]
  have h1 : |max (min x y) 0 - max (min x' y') 0| ≤ |x - x'| + |y - y'| :=
    (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))))
  have h2 : |max (-max x y) 0 - max (-max x' y') 0| ≤ |x - x'| + |y - y'| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show -max x y - -max x' y' = -(max x y - max x' y') by ring, abs_neg]
    exact (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
  calc _ = |(max (min x y) 0 - max (min x' y') 0) + (max (-max x y) 0 - max (-max x' y') 0)| := by
        ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- The block coefficient `ι(j,i) = 1[0 ≤ i < j] - 1[j ≤ i < 0]`, so that
`a_{jm} = Σ_i ι(j,i) (a_{(i+1)m} - a_{im})` when `a_0 = 0`. -/
def iota (j i : ℤ) : ℝ := (if 0 ≤ i ∧ i < j then 1 else 0) - (if j ≤ i ∧ i < 0 then 1 else 0)

lemma abs_iota_le (j i : ℤ) : |iota j i| ≤ 1 := by
  unfold iota; split_ifs with h1 h2 <;> norm_num

lemma iota_mul (j j' i : ℤ) : iota j i * iota j' i =
    (if 0 ≤ i ∧ i < j ∧ i < j' then 1 else 0) + (if j ≤ i ∧ j' ≤ i ∧ i < 0 then 1 else 0) := by
  unfold iota
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma sum_boole_Ico_eq (K a b : ℤ) (P : ℤ → Prop) [DecidablePred P]
    (hP : ∀ i, P i ↔ a ≤ i ∧ i < b) (ha : -K ≤ a) (hb : b ≤ K) :
    ∑ i ∈ Finset.Ico (-K) K, (if P i then (1 : ℝ) else 0) = max ((b : ℝ) - a) 0 := by
  rw [Finset.sum_boole]
  have e : (Finset.Ico (-K) K).filter P = Finset.Ico a b := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Ico, hP]; omega
  rw [e, Int.card_Ico]
  have : (((b - a).toNat : ℕ) : ℤ) = max (b - a) 0 := Int.toNat_eq_max _
  have h2 : (((b - a).toNat : ℕ) : ℝ) = (((b - a).toNat : ℤ) : ℝ) := rfl
  rw [h2, this]; push_cast; rfl

lemma sum_iota_mul (K j j' : ℤ) (hj : -K ≤ j ∧ j ≤ K) (hj' : -K ≤ j' ∧ j' ≤ K) :
    ∑ i ∈ Finset.Ico (-K) K, iota j i * iota j' i = covK j j' := by
  simp only [iota_mul]
  rw [Finset.sum_add_distrib,
    sum_boole_Ico_eq K 0 (min j j') _ (fun i => by rw [lt_min_iff]) (by omega)
      (by rcases hj with ⟨-, h⟩; exact (min_le_left _ _).trans h),
    sum_boole_Ico_eq K (max j j') 0 _ (fun i => by rw [max_le_iff]; tauto)
      (by rcases hj with ⟨h, -⟩; exact h.trans (le_max_left _ _)) (by omega),
    covK_eq]
  push_cast
  congr 1
  · ring_nf
  · ring_nf

lemma iota_zero (i : ℤ) : iota 0 i = 0 := by
  unfold iota; split_ifs <;> first | (exfalso; omega) | norm_num

/-- Telescoping: `a_{jm} = Σ_{i ∈ [-K,K)} ι(j,i) • (a_{(i+1)m} - a_{im})` when `a_0 = 0`. -/
lemma telescope_iota {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℤ → E) (h0 : a 0 = 0)
    (m K : ℤ) {j : ℤ} (hj : -K ≤ j ∧ j ≤ K) :
    a (j * m) = ∑ i ∈ Finset.Ico (-K) K, iota j i • (a ((i + 1) * m) - a (i * m)) := by
  have hz : ∑ i ∈ Finset.Ico (-K) K, iota 0 i • (a ((i + 1) * m) - a (i * m)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [iota_zero, zero_smul]
  rcases le_or_gt 0 j with hj0 | hj0
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n := ⟨j.toNat, by omega⟩
    clear hj0
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, h0]; exact hz.symm
    | succ n ih =>
      have ih' := ih ⟨by omega, by omega⟩
      have hd : ∀ i, iota ((n + 1 : ℕ) : ℤ) i = iota n i + if i = n then 1 else 0 := by
        intro i; unfold iota; push_cast
        split_ifs <;> first | (exfalso; omega) | norm_num
      simp only [hd, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul]
      rw [← ih', Finset.sum_ite_eq' (Finset.Ico (-K) K) (n : ℤ), if_pos (by simp; omega)]
      push_cast; abel
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = -(n : ℤ) := ⟨(-j).toNat, by omega⟩
    clear hj0
    induction n with
    | zero => simp only [Nat.cast_zero, neg_zero, zero_mul, h0]; exact hz.symm
    | succ n ih =>
      have ih' := ih ⟨by omega, by omega⟩
      have hd : ∀ i, iota (-((n + 1 : ℕ) : ℤ)) i =
          iota (-(n : ℤ)) i - if i = -((n : ℤ) + 1) then 1 else 0 := by
        intro i; unfold iota; push_cast
        split_ifs <;> first | (exfalso; omega) | norm_num
      simp only [hd, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
      rw [← ih', Finset.sum_ite_eq' (Finset.Ico (-K) K) (-((n : ℤ) + 1)),
        if_pos (by simp; omega), show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring]
      push_cast; abel

/-! ## 2. Moments of `|X(1,n)|` from L12 -/

variable (p : unitInterval)

lemma measurable_window_fun {β : Type*} [MeasurableSpace β] (a b : ℤ) (f : Reduced → β) :
    Measurable fun X => f (window X a b) :=
  Var.measurable_segN id Var.measurable_coord a _ (fun w => f (reduce w))

/-- `|X(a,b)|` as a real number. -/
abbrev wl (X : Seq) (a b : ℤ) : ℝ := ((window X a b).length : ℝ)

lemma measurable_wl (a b : ℤ) : Measurable fun X => wl X a b :=
  measurable_window_fun a b (fun r => (r.length : ℝ))

lemma length_eq_toWord (r : Reduced) : r.length = r.toWord.length := by
  simp [Reduced.toWord, Reduced.length]

lemma toWord_length_le (X : Seq) (a b : ℤ) :
    (window X a b).toWord.length ≤ 2 * (b - a + 1).toNat := by
  rw [window_toWord_eq_unmatched]
  have hs : (segIdx a b).length = (b - a + 1).toNat := by simp [segIdx]
  simp only [List.length_append, List.length_map]
  calc _ ≤ (segIdx a b).length + (segIdx a b).length :=
        add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)
    _ = _ := by rw [hs]; ring

lemma wl_le (X : Seq) (n : ℕ) : wl X 1 n ≤ 2 * n := by
  have h := toWord_length_le X 1 n
  rw [← length_eq_toWord, show ((n : ℤ) - 1 + 1).toNat = n by omega] at h
  exact_mod_cast h

lemma wl_nonneg (X : Seq) (a b : ℤ) : 0 ≤ wl X a b := Nat.cast_nonneg _

/-- Moments of `|X(1,n)|` from L12: `E|X(1,n)|^q ≤ M √n^q`. -/
theorem window_moment (hL12 : L12Stmt p) (q : ℕ) (hq : 1 ≤ q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∫ X, wl X 1 n ^ q ∂(mu p) ≤ M * Real.sqrt n ^ q := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hL⟩ := hL12
  set C := max C₁ 1 with hC
  have hC1 : 1 ≤ C := le_max_right _ _
  set f : ℕ → ℝ := fun k => ((k : ℝ) + 1) ^ q * Real.exp (-C₂ * k) with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by positivity
  have hfs : Summable f := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul q hC₂)
    refine (h.mul_left (Real.exp C₂)).congr fun k => ?_
    simp only [hf]; push_cast
    rw [mul_left_comm, ← Real.exp_add, show C₂ + -C₂ * ((k : ℝ) + 1) = -C₂ * k by ring]
  refine ⟨C * ∑' k, f k, mul_nonneg (by linarith) (tsum_nonneg hf0), fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ X, wl X 1 0 = 0 := by
      intro X; simp [wl, window, segment, reduce, Reduced.empty, Reduced.length]
    simp only [Nat.cast_zero, h0, zero_pow (by omega : q ≠ 0), integral_zero, Real.sqrt_zero,
      mul_zero, le_refl]
  set b := Real.sqrt n with hb
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb0 : 0 < b := Real.sqrt_pos.2 (by linarith)
  have hb1 : 1 ≤ b := by rw [hb, show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hn1
  have hbn : b ≤ n := by
    rw [hb, Real.sqrt_le_left (by linarith)]; nlinarith
  have hmeasS : ∀ k : ℕ, MeasurableSet {X : Seq | (k : ℝ) * b < wl X 1 n} :=
    fun k => measurableSet_lt measurable_const (measurable_wl 1 n)
  -- pointwise layer-cake bound
  have hpt : ∀ X, wl X 1 n ^ q ≤ b ^ q * ∑ k ∈ Finset.range (2 * n + 1),
      ((k : ℝ) + 1) ^ q * ({X : Seq | (k : ℝ) * b < wl X 1 n}.indicator 1 X) := by
    intro X
    have hZ0 := wl_nonneg X 1 n
    have hZn := wl_le X n
    have hsum0 : 0 ≤ ∑ k ∈ Finset.range (2 * n + 1),
        ((k : ℝ) + 1) ^ q * ({X : Seq | (k : ℝ) * b < wl X 1 n}.indicator 1 X) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (by positivity)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    rcases eq_or_lt_of_le hZ0 with hZ | hZ
    · rw [← hZ, zero_pow (by omega : q ≠ 0)]; positivity
    set c := ⌈wl X 1 n / b⌉₊ with hc
    have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.2 (by
      rw [hc]; exact (Nat.ceil_pos.2 (div_pos hZ hb0)).ne')
    set k0 := c - 1 with hk0
    have hk0r : (k0 : ℝ) + 1 = c := by rw [hk0, Nat.cast_sub hc1]; push_cast; ring
    have hup : wl X 1 n ≤ ((k0 : ℝ) + 1) * b := by
      rw [hk0r, ← div_le_iff₀ hb0]; exact Nat.le_ceil _
    have hlo : (k0 : ℝ) * b < wl X 1 n := by
      have h1 : (c : ℝ) < wl X 1 n / b + 1 := Nat.ceil_lt_add_one (div_nonneg hZ0 hb0.le)
      have h2 : (k0 : ℝ) < wl X 1 n / b := by linarith
      rwa [lt_div_iff₀ hb0] at h2
    have hrng : k0 < 2 * n + 1 := by
      have h1 : (k0 : ℝ) * b < 2 * n * b := by nlinarith
      have h2 : (k0 : ℝ) < 2 * n := lt_of_mul_lt_mul_right h1 hb0.le
      have : k0 < 2 * n := by exact_mod_cast h2
      omega
    have hind : ({X : Seq | (k0 : ℝ) * b < wl X 1 n}.indicator 1 X : ℝ) = 1 := by
      rw [Set.indicator_of_mem (by exact hlo)]; rfl
    calc wl X 1 n ^ q ≤ (((k0 : ℝ) + 1) * b) ^ q := pow_le_pow_left₀ hZ0 hup q
      _ = b ^ q * (((k0 : ℝ) + 1) ^ q *
          ({X : Seq | (k0 : ℝ) * b < wl X 1 n}.indicator 1 X)) := by
            rw [hind, mul_one, mul_pow, mul_comm]
      _ ≤ _ := by
          gcongr
          exact Finset.single_le_sum (f := fun k : ℕ => ((k : ℝ) + 1) ^ q *
            ({X : Seq | (k : ℝ) * b < wl X 1 n}.indicator 1 X))
            (fun k _ => mul_nonneg (by positivity)
              (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (Finset.mem_range.2 hrng)
  -- tail bound
  have hμ : ∀ k : ℕ, (mu p).real {X : Seq | (k : ℝ) * b < wl X 1 n} ≤ C * Real.exp (-C₂ * k) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      exact measureReal_le_one.trans hC1
    · have hsub : {X : Seq | (k : ℝ) * b < wl X 1 n} ⊆
          {X | ∃ i ∈ Finset.Icc 1 n, (k : ℝ) * Real.sqrt n < ((window X 1 i).length : ℝ)} :=
        fun X hX => ⟨n, Finset.mem_Icc.2 ⟨hn, le_rfl⟩, hX⟩
      have h1 := hL k (by exact_mod_cast hk) n hn
      calc (mu p).real {X : Seq | (k : ℝ) * b < wl X 1 n}
          ≤ (mu p).real {X | ∃ i ∈ Finset.Icc 1 n,
              (k : ℝ) * Real.sqrt n < ((window X 1 i).length : ℝ)} :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ C₁ * Real.exp (-C₂ * k) := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
        _ ≤ C * Real.exp (-C₂ * k) := by gcongr; exact le_max_left _ _
  have hint : ∀ k : ℕ, Integrable ({X : Seq | (k : ℝ) * b < wl X 1 n}.indicator 1) (mu p) :=
    fun k => (integrable_const (1 : ℝ)).indicator (hmeasS k)
  calc ∫ X, wl X 1 n ^ q ∂(mu p)
      ≤ ∫ X, b ^ q * ∑ k ∈ Finset.range (2 * n + 1),
          ((k : ℝ) + 1) ^ q * ({X : Seq | (k : ℝ) * b < wl X 1 n}.indicator 1 X) ∂(mu p) := by
        refine integral_mono ?_ ?_ hpt
        · exact VC.intB p ((measurable_wl 1 n).pow_const q) ((2 * n) ^ q) fun X => by
            rw [abs_of_nonneg (by have := wl_nonneg X 1 n; positivity)]
            exact pow_le_pow_left₀ (wl_nonneg X 1 n) (wl_le X n) q
        · exact (integrable_finsetSum _ fun k _ => (hint k).const_mul _).const_mul _
    _ = b ^ q * ∑ k ∈ Finset.range (2 * n + 1),
          ((k : ℝ) + 1) ^ q * (mu p).real {X : Seq | (k : ℝ) * b < wl X 1 n} := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ => (hint k).const_mul _]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul, integral_indicator_one (hmeasS k)]
    _ ≤ b ^ q * ∑ k ∈ Finset.range (2 * n + 1), C * f k := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
        calc ((k : ℝ) + 1) ^ q * (mu p).real {X : Seq | (k : ℝ) * b < wl X 1 n}
            ≤ ((k : ℝ) + 1) ^ q * (C * Real.exp (-C₂ * k)) :=
              mul_le_mul_of_nonneg_left (hμ k) (by positivity)
          _ = C * f k := by rw [hf]; ring
    _ ≤ b ^ q * (C * ∑' k, f k) := by
        rw [← Finset.mul_sum]
        gcongr
        exact hfs.sum_le_tsum _ fun k _ => hf0 k
    _ = (C * ∑' k, f k) * b ^ q := by ring

lemma integral_window_shift (a : ℤ) (n : ℕ) (g : Reduced → ℝ) :
    ∫ X, g (window X (a + 1) (a + n)) ∂(mu p) = ∫ X, g (window X 1 n) ∂(mu p) := by
  have h := VC.integral_comp_mp (VC.mp_shiftBy p a)
    (measurable_window_fun 1 n g).aestronglyMeasurable
  simp only [VC.window_shiftBy] at h
  rw [← h]
  congr 1; funext X; rw [add_comm (1 : ℤ) a, add_comm (n : ℤ) a]

/-! ## 3. Local increments (T1.4) -/

/-- The local increment of a reduced word: `(dis, cou)` for `p ≤ 1/2`, `(0, cou)` otherwise. -/
def Gw (r : Reduced) : ℝ × ℝ :=
  ((if (p : ℝ) ≤ 1 / 2 then (discW r.toWord : ℝ) else 0), (cntW r.toWord : ℝ))

/-- The true increment `A_{a+m} - A_a` (valid on `NF`). -/
def Dinc (X : Seq) (a : ℤ) (m : ℕ) : ℝ × ℝ :=
  ((disSeg X (a + 1) (a + m) : ℝ), (cntW (window X (a + 1) (a + m)).toWord : ℝ))

lemma Aint_sub_eq_Dinc {X : Seq} (hX : VC.NF X) (a : ℤ) (m : ℕ) :
    Aint X (a + m) - Aint X a = Dinc X a m := by
  have hD := Dwalk_add_sub hX a m
  have hC := Cwalk_add_sub X a m
  simp only [Aint, Dinc, Prod.mk_sub_mk]
  rw [← Int.cast_sub, ← Int.cast_sub, hD, hC]

lemma disSeg_shiftBy' (i : ℤ) (X : Seq) (a b : ℤ) :
    disSeg (VC.shiftBy i X) a b = disSeg X (a + i) (b + i) := by
  unfold disSeg
  have : Y (VC.shiftBy i X) = VC.shiftBy i (Y X) := funext fun k => VC.Y_shiftBy i X k
  rw [this, VC.segment_shiftBy]

lemma Dinc_shift (X : Seq) (a : ℤ) (m : ℕ) : Dinc (VC.shiftBy a X) 0 m = Dinc X a m := by
  simp only [Dinc, disSeg_shiftBy', VC.window_shiftBy, zero_add]
  rw [add_comm (1 : ℤ) a, add_comm (m : ℤ) a]

lemma measurable_Dinc (a : ℤ) (m : ℕ) : Measurable fun X => Dinc X a m :=
  ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (Var.measurable_disSeg _ _)).prodMk
    (measurable_window_fun _ _ (fun r => (cntW r.toWord : ℝ)))

lemma measurable_Gw (a b : ℤ) : Measurable fun X => Gw p (window X a b) :=
  measurable_window_fun a b (Gw p)

lemma abs_discW_le (w : List Sym) : |discW w| ≤ w.length := by
  induction w with
  | nil => simp [discW]
  | cons s w ih =>
    simp only [discW, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    push_cast
    exact (abs_add_le _ _).trans (by linarith [VC.abs_disc_le s])

lemma norm_Gw_le (r : Reduced) : ‖Gw p r‖ ≤ r.length := by
  have h1 : |(discW r.toWord : ℝ)| ≤ r.length := by
    have := abs_discW_le r.toWord; rw [← length_eq_toWord] at this; exact_mod_cast this
  have h2 : |(cntW r.toWord : ℝ)| ≤ r.length := by
    have := abs_cntW_toWord_le r; exact_mod_cast this
  simp only [Gw, Prod.norm_def, Real.norm_eq_abs]
  refine max_le ?_ h2
  split_ifs
  · exact h1
  · simp

lemma norm_Dinc_le (X : Seq) (a : ℤ) (m : ℕ) : ‖Dinc X a m‖ ≤ wl X (a + 1) (a + m) := by
  have h1 : |(disSeg X (a + 1) (a + m) : ℝ)| ≤ wl X (a + 1) (a + m) := by
    have := Var.abs_disSeg_le X (a + 1) (a + m)
    show _ ≤ (((window X (a + 1) (a + m)).length : ℤ) : ℝ); exact_mod_cast this
  have h2 : |(cntW (window X (a + 1) (a + m)).toWord : ℝ)| ≤ wl X (a + 1) (a + m) := by
    have := abs_cntW_toWord_le (window X (a + 1) (a + m))
    show _ ≤ (((window X (a + 1) (a + m)).length : ℤ) : ℝ); exact_mod_cast this
  simp only [Dinc, Prod.norm_def, Real.norm_eq_abs]
  exact max_le h1 h2

lemma Gw_window_congr {X X' : Seq} {a b : ℤ} (h : ∀ k ∈ Finset.Icc a b, X k = X' k) :
    Gw p (window X a b) = Gw p (window X' a b) := by
  rw [window_congr (X' := X') (fun k h1 h2 => h k (Finset.mem_Icc.2 ⟨h1, h2⟩)) le_rfl]

/-- T1.4(ii): `|dis(Y(a,b)) - dis(X(a,b))| ≤ #F(X(a,b))`. -/
lemma abs_disSeg_sub_le (X : Seq) (a b : ℤ) :
    |disSeg X a b - discW (window X a b).toWord| ≤ numF X a b := by
  have key : ∀ l : List ℤ, |discW (l.map (Y X)) - discW (l.map X)| ≤ (l.map X).count .flex := by
    intro l
    induction l with
    | nil => simp [discW]
    | cons k l ih =>
      simp only [discW, List.map_cons, List.sum_cons] at ih ⊢
      rw [List.count_cons]
      have hk : |(Y X k).disc - (X k).disc| ≤ if (X k == Sym.flex) = true then 1 else 0 := by
        by_cases hf : X k = .flex
        · rw [if_pos (by simp [hf]), hf]
          simpa [Sym.disc] using VC.abs_disc_le (Y X k)
        · rw [if_neg (by simpa using hf), Y_of_ne_flex X k hf]; simp
      calc _ = |((Y X k).disc - (X k).disc) + (((l.map (Y X)).map Sym.disc).sum -
            ((l.map X).map Sym.disc).sum)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by push_cast; linarith)
  unfold disSeg numF
  rw [reduce_segment_Y, window_toWord_eq_unmatched, ← List.map_append, ← List.map_append]
  exact_mod_cast key _

lemma cntW_map_swap' (l : List Sym) : cntW (l.map Sym.swap) = cntW l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [cntW, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, cnt_swap]

lemma Gw_swap (X : Seq) (a b : ℤ) :
    Gw p (window (swapSeq X) a b) = (-(Gw p (window X a b)).1, (Gw p (window X a b)).2) := by
  simp only [Gw, Var.window_swap, Var.toWord_swapR, Var.discW_map_swap, cntW_map_swap']
  split_ifs <;> simp

/-- Odd functionals of the local increment have mean zero (swap symmetry). -/
lemma integral_Gw_odd (a b : ℤ) (F : ℝ × ℝ → ℝ) (hF : ∀ x y, F (-x, y) = -F (x, y)) :
    ∫ X, F (Gw p (window X a b)) ∂(mu p) = 0 := by
  have := (Var.mp_swap p).integral_comp Var.measurableEmbedding_swap
    (fun X => F (Gw p (window X a b)))
  simp only [Gw_swap, hF, integral_neg] at this
  linarith

/-! ### The count coordinate: `E 𝒞_m = 0`, `E 𝒞_m² = m` -/

lemma cnt_sq (s : Sym) : ((s.cnt : ℤ) : ℝ) ^ 2 = 1 := by
  rcases s with (_ | _) | (_ | _) | _ <;> simp [Sym.cnt]

lemma integral_Wk (m : ℕ) : ∫ X, Wk m X ∂(mu p) = 0 := by
  induction m with
  | zero => simp [Wk_zero]
  | succ m ih =>
    have hcnt : Integrable (fun X : Seq => ((X ((m : ℤ) + 1)).cnt : ℝ)) (mu p) :=
      VC.intB p ((measurable_of_countable (fun s : Sym => (s.cnt : ℝ))).comp
        (measurable_pi_apply _)) 1 fun X => by
          rw [← sq_le_one_iff_abs_le_one, cnt_sq]
    simp_rw [Wk_succ]
    rw [integral_add (Wk_int p m) hcnt, ih, integral_cnt_coord, add_zero]

lemma integral_Wk_sq (m : ℕ) : ∫ X, Wk m X ^ 2 ∂(mu p) = m := by
  induction m with
  | zero => simp [Wk_zero]
  | succ m ih =>
    set c : Seq → ℝ := fun X => ((X ((m : ℤ) + 1)).cnt : ℝ) with hc
    have hcm : Measurable c :=
      (measurable_of_countable (fun s : Sym => (s.cnt : ℝ))).comp (measurable_pi_apply _)
    have hWm : Measurable (Wk m) := (Wk_meas m).mono (posFiltration.le m) le_rfl
    have hbd : ∀ X, |Wk m X| ≤ m := Wk_abs_le m
    have hI : IndepFun c (Wk m) (mu p) := by
      rw [IndepFun_iff_Indep]
      refine indep_of_indep_of_le_right
        (indep_of_indep_of_le_left (indep_coord p ((m : ℤ) + 1)) ?_) ?_
      · have : c = (fun s : Sym => (s.cnt : ℝ)) ∘ (fun X : Seq => X ((m : ℤ) + 1)) := rfl
        rw [this, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_of_countable _).comap_le
      · exact ((Wk_meas m).mono (posF_le_Hc m) le_rfl).comap_le
    have hprod : ∫ X, c X * Wk m X ∂(mu p) = 0 := by
      have := hI.integral_mul_eq_mul_integral hcm.aestronglyMeasurable hWm.aestronglyMeasurable
      simp only [Pi.mul_apply] at this
      rw [this, hc, integral_cnt_coord, zero_mul]
    have hW2 : Integrable (fun X => Wk m X ^ 2) (mu p) :=
      VC.intB p (hWm.pow_const 2) ((m : ℝ) ^ 2) fun X => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd X) 2
    have hcW : Integrable (fun X => 2 * (c X * Wk m X)) (mu p) :=
      (VC.intB p (hcm.mul hWm) m fun X => by
        simp only [Pi.mul_apply]
        rw [abs_mul]
        have h1 : |c X| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; exact (cnt_sq _).le
        calc |c X| * |Wk m X| ≤ 1 * m := mul_le_mul h1 (hbd X) (abs_nonneg _) zero_le_one
          _ = m := one_mul _).const_mul 2
    have e : ∀ X, Wk (m + 1) X ^ 2 = (Wk m X ^ 2 + 2 * (c X * Wk m X)) + 1 := by
      intro X; rw [Wk_succ]
      have := cnt_sq (X ((m : ℤ) + 1))
      simp only [hc]; nlinarith [this]
    simp_rw [e]
    rw [integral_add (f := fun X => Wk m X ^ 2 + 2 * (c X * Wk m X)) (hW2.add hcW)
      (integrable_const _), integral_add hW2 hcW, integral_const_mul, hprod, ih]
    simp

lemma cntW_window_eq_Wk (X : Seq) (m : ℕ) : (cntW (window X 1 m).toWord : ℝ) = Wk m X := by
  simp only [window, cntW_reduce, Wk]

/-! ## 4. Moments of the local increment and the error term (T1.5) -/

lemma norm_Gw_le' (X : Seq) (a b : ℤ) : ‖Gw p (window X a b)‖ ≤ wl X a b := norm_Gw_le p _

lemma wl_le' (X : Seq) (a : ℤ) (m : ℕ) : wl X (a + 1) (a + m) ≤ 2 * m := by
  have h := toWord_length_le X (a + 1) (a + m)
  rw [← length_eq_toWord, show (a + (m : ℤ) - (a + 1) + 1).toNat = m by omega] at h
  exact_mod_cast h

lemma numF_le_wl (X : Seq) (a b : ℤ) : (numF X a b : ℝ) ≤ wl X a b := by
  unfold numF
  show ((window X a b).toWord.count Sym.flex : ℝ) ≤ ((window X a b).length : ℝ)
  rw [length_eq_toWord]
  exact_mod_cast List.count_le_length

lemma measurable_numF (a b : ℤ) : Measurable fun X => (numF X a b : ℝ) :=
  measurable_window_fun a b (fun r => ((r.toWord.count Sym.flex : ℕ) : ℝ))

lemma Gw_moment (hL12 : L12Stmt p) (q : ℕ) (hq : 1 ≤ q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, ∫ X, ‖Gw p (window X 1 m)‖ ^ q ∂(mu p) ≤ M * Real.sqrt m ^ q := by
  obtain ⟨M, hM0, hM⟩ := window_moment p hL12 q hq
  refine ⟨M, hM0, fun m => (integral_mono ?_ ?_ fun X => ?_).trans (hM m)⟩
  · exact VC.intB p ((measurable_Gw p 1 m).norm.pow_const q) ((2 * m) ^ q) fun X => by
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_Gw_le' p X 1 m).trans (wl_le X m)) q
  · exact VC.intB p ((measurable_wl 1 m).pow_const q) ((2 * m) ^ q) fun X => by
      rw [abs_of_nonneg (by have := wl_nonneg X 1 m; positivity)]
      exact pow_le_pow_left₀ (wl_nonneg X 1 m) (wl_le X m) q
  · exact pow_le_pow_left₀ (norm_nonneg _) (norm_Gw_le' p X 1 m) q

/-- `e(m) = E‖Δ_m - G_m‖`, the `L¹` error of the local increment. -/
def errG (m : ℕ) : ℝ := ∫ X, ‖Dinc X 0 m - Gw p (window X (0 + 1) (0 + m))‖ ∂(mu p)

lemma measurable_errG_fun (a : ℤ) (m : ℕ) :
    Measurable fun X => ‖Dinc X a m - Gw p (window X (a + 1) (a + m))‖ :=
  ((measurable_Dinc a m).sub (measurable_Gw p _ _)).norm

lemma errG_bdd (X : Seq) (a : ℤ) (m : ℕ) :
    ‖Dinc X a m - Gw p (window X (a + 1) (a + m))‖ ≤ 2 * (2 * m) := by
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_Dinc_le X a m, norm_Gw_le' p X (a + 1) (a + m), wl_le' X a m]

lemma integrable_errG_fun (a : ℤ) (m : ℕ) :
    Integrable (fun X => ‖Dinc X a m - Gw p (window X (a + 1) (a + m))‖) (mu p) :=
  VC.intB p (measurable_errG_fun p a m) (2 * (2 * m)) fun X => by
    rw [abs_of_nonneg (norm_nonneg _)]; exact errG_bdd p X a m

lemma integral_block_err (a : ℤ) (m : ℕ) :
    ∫ X, ‖Aint X (a + m) - Aint X a - Gw p (window X (a + 1) (a + m))‖ ∂(mu p) = errG p m := by
  have h1 : (fun X => ‖Aint X (a + m) - Aint X a - Gw p (window X (a + 1) (a + m))‖) =ᵐ[mu p]
      fun X => ‖Dinc X a m - Gw p (window X (a + 1) (a + m))‖ := by
    filter_upwards [VC.ae_NF p] with X hX
    rw [Aint_sub_eq_Dinc hX]
  rw [integral_congr_ae h1, errG]
  have h2 := VC.integral_comp_mp (VC.mp_shiftBy p a)
    (measurable_errG_fun p 0 m).aestronglyMeasurable
  rw [← h2]
  congr 1; funext X
  rw [Dinc_shift, VC.window_shiftBy, show (0 : ℤ) + 1 + a = a + 1 by ring,
    show (0 : ℤ) + (m : ℤ) + a = a + m by ring]

lemma varD_eq_int (m : ℕ) : varD p m = ∫ X, (disSeg X 1 m : ℝ) ^ 2 ∂(mu p) := by
  have hD : (fun X => (Dwalk X m : ℝ)) = fun X => (VC.dsum X 1 m : ℝ) := by
    funext X; rw [VC.Dwalk_eq_dsum]
  have hm : MemLp (fun X => (VC.dsum X 1 m : ℝ)) 2 (mu p) :=
    MemLp.of_bound (VC.measurable_dsumR 1 m).aestronglyMeasurable m
      (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact VC.abs_dsum_le_R X 1 m)
  unfold varD
  rw [show ((m : ℕ) : ℤ) = (m : ℤ) from rfl, hD, variance_eq_sub hm, VC.integral_dsum,
    zero_pow two_ne_zero, sub_zero]
  refine integral_congr_ae ?_
  filter_upwards [VC.ae_NF p] with X hX
  have := VC.disSeg_eq_dsum hX 1 m
  rw [show (1 : ℤ) + m - 1 = m by ring] at this
  simp only [Pi.pow_apply, this]

lemma aux_FZ {F Z t : ℝ} (hF : 0 ≤ F) (hFZ : F ≤ Z) (ht : 0 < t) :
    F * Z ≤ t * F + Z ^ 3 / t := by
  rcases le_or_gt Z t with h | h
  · have : 0 ≤ Z ^ 3 / t := div_nonneg (pow_nonneg (hF.trans hFZ) 3) ht.le
    nlinarith
  · have hZ : 0 < Z := ht.trans h
    have h1 : Z ^ 2 ≤ Z ^ 3 / t := by
      rw [le_div_iff₀ ht]
      have := mul_le_mul_of_nonneg_left h.le (sq_nonneg Z)
      nlinarith
    have h2 : F * Z ≤ Z * Z := mul_le_mul_of_nonneg_right hFZ hZ.le
    have h3 : 0 ≤ t * F := mul_nonneg ht.le hF
    nlinarith

lemma abs_sq_sub_sq_le (X : Seq) (m : ℕ) :
    |(disSeg X 1 m : ℝ) ^ 2 - (discW (window X 1 m).toWord : ℝ) ^ 2| ≤
      2 * ((numF X 1 m : ℝ) * wl X 1 m) := by
  have hD : |(disSeg X 1 m : ℝ)| ≤ wl X 1 m := by
    have := Var.abs_disSeg_le X 1 m
    show _ ≤ (((window X 1 m).length : ℤ) : ℝ); exact_mod_cast this
  have hDl : |(discW (window X 1 m).toWord : ℝ)| ≤ wl X 1 m := by
    have := abs_discW_le (window X 1 m).toWord
    rw [← length_eq_toWord] at this
    show _ ≤ (((window X 1 m).length : ℤ) : ℝ); exact_mod_cast this
  have hF : |(disSeg X 1 m : ℝ) - discW (window X 1 m).toWord| ≤ numF X 1 m := by
    have := abs_disSeg_sub_le X 1 m; exact_mod_cast this
  rw [sq_sub_sq, abs_mul, mul_comm]
  calc |(disSeg X 1 m : ℝ) - discW (window X 1 m).toWord| *
        |(disSeg X 1 m : ℝ) + discW (window X 1 m).toWord|
      ≤ (numF X 1 m : ℝ) * (2 * wl X 1 m) := by
        refine mul_le_mul hF ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
          (Nat.cast_nonneg _)
    _ = _ := by ring

/-- T1.5: `E G_1²/m → α`. -/
theorem tendsto_varG (hL1 : L1Stmt p) (hL12 : L12Stmt p)
    (hEF : chi p = 2 → Tendsto (fun n : ℕ => (∫ X, (numF X 1 n : ℝ) ∂(mu p)) / Real.sqrt n)
      atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => (∫ X, (Gw p (window X 1 m)).1 ^ 2 ∂(mu p)) / m) atTop
      (𝓝 (alpha p)) := by
  by_cases hp : (p : ℝ) ≤ 1 / 2
  · have hα : alpha p = 1 - 2 * p := max_eq_left (by linarith)
    obtain ⟨hchi, hV⟩ := hL1.1 hp
    have hF := hEF hchi
    obtain ⟨M₃, hM₃0, hM₃⟩ := window_moment p hL12 3 (by norm_num)
    have hG1 : ∀ m : ℕ, ∫ X, (Gw p (window X 1 m)).1 ^ 2 ∂(mu p) =
        ∫ X, (discW (window X 1 m).toWord : ℝ) ^ 2 ∂(mu p) := fun m => by
      simp only [Gw, if_pos hp]
    have hdiff : Tendsto (fun m : ℕ => (varD p m -
        ∫ X, (Gw p (window X 1 m)).1 ^ 2 ∂(mu p)) / m) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      set K := 8 * M₃ / η + 1 with hKdef
      have hK : 0 < K := by positivity
      have hKη : η * K = 8 * M₃ + η := by rw [hKdef]; field_simp
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hF (η / (4 * K)) (by positivity)
      refine ⟨max N 1, fun m hm => ?_⟩
      have hm1 : 1 ≤ m := le_of_max_le_right hm
      have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
      have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hmr
      have hss : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hmr.le
      have hFm : (∫ X, (numF X 1 m : ℝ) ∂(mu p)) / Real.sqrt m < η / (4 * K) := by
        have := hN m (le_of_max_le_left hm)
        rw [Real.dist_eq, sub_zero] at this
        exact (le_abs_self _).trans_lt this
      have hintD : Integrable (fun X => (disSeg X 1 m : ℝ) ^ 2) (mu p) :=
        VC.intB p (((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
          (Var.measurable_disSeg 1 m)).pow_const 2) ((2 * m) ^ 2) fun X => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have := Var.abs_disSeg_le X 1 m
          have h2 : |(disSeg X 1 m : ℝ)| ≤ 2 * m := by
            have h3 : |(disSeg X 1 m : ℝ)| ≤ wl X 1 m := by
              show _ ≤ (((window X 1 m).length : ℤ) : ℝ); exact_mod_cast this
            linarith [wl_le X m]
          exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hintDl : Integrable (fun X => (discW (window X 1 m).toWord : ℝ) ^ 2) (mu p) :=
        VC.intB p (measurable_window_fun 1 m (fun r => (discW r.toWord : ℝ) ^ 2)) ((2 * m) ^ 2)
          fun X => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have := abs_discW_le (window X 1 m).toWord
          rw [← length_eq_toWord] at this
          have h2 : |(discW (window X 1 m).toWord : ℝ)| ≤ 2 * m := by
            have h3 : |(discW (window X 1 m).toWord : ℝ)| ≤ wl X 1 m := by
              show _ ≤ (((window X 1 m).length : ℤ) : ℝ); exact_mod_cast this
            linarith [wl_le X m]
          exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hintF : Integrable (fun X => (numF X 1 m : ℝ)) (mu p) :=
        VC.intB p (measurable_numF 1 m) (2 * m) fun X => by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]
          exact (numF_le_wl X 1 m).trans (wl_le X m)
      have hintZ : Integrable (fun X => wl X 1 m ^ 3) (mu p) :=
        VC.intB p ((measurable_wl 1 m).pow_const 3) ((2 * m) ^ 3) fun X => by
          rw [abs_of_nonneg (by have := wl_nonneg X 1 m; positivity)]
          exact pow_le_pow_left₀ (wl_nonneg X 1 m) (wl_le X m) 3
      have ht : 0 < K * Real.sqrt m := by positivity
      have hbound : |varD p m - ∫ X, (Gw p (window X 1 m)).1 ^ 2 ∂(mu p)| ≤
          2 * (K * Real.sqrt m) * (∫ X, (numF X 1 m : ℝ) ∂(mu p)) +
            2 * (M₃ * Real.sqrt m ^ 3) / (K * Real.sqrt m) := by
        rw [hG1, varD_eq_int, ← integral_sub hintD hintDl]
        refine (abs_integral_le_integral_abs).trans ?_
        calc ∫ X, |(disSeg X 1 m : ℝ) ^ 2 - (discW (window X 1 m).toWord : ℝ) ^ 2| ∂(mu p)
            ≤ ∫ X, (2 * (K * Real.sqrt m) * (numF X 1 m : ℝ) +
                2 / (K * Real.sqrt m) * wl X 1 m ^ 3) ∂(mu p) := by
              refine integral_mono (hintD.sub hintDl).abs
                ((hintF.const_mul _).add (hintZ.const_mul _)) fun X => ?_
              refine (abs_sq_sub_sq_le X m).trans ?_
              have := aux_FZ (Nat.cast_nonneg (numF X 1 m)) (numF_le_wl X 1 m) ht
              calc 2 * ((numF X 1 m : ℝ) * wl X 1 m)
                  ≤ 2 * (K * Real.sqrt m * (numF X 1 m : ℝ) + wl X 1 m ^ 3 / (K * Real.sqrt m)) := by
                    linarith
                _ = _ := by ring
          _ = 2 * (K * Real.sqrt m) * (∫ X, (numF X 1 m : ℝ) ∂(mu p)) +
                2 / (K * Real.sqrt m) * ∫ X, wl X 1 m ^ 3 ∂(mu p) := by
              rw [integral_add (hintF.const_mul _) (hintZ.const_mul _), integral_const_mul,
                integral_const_mul]
          _ ≤ _ := by
              have h5 := mul_le_mul_of_nonneg_left (hM₃ m)
                (by positivity : (0 : ℝ) ≤ 2 / (K * Real.sqrt m))
              have e : 2 / (K * Real.sqrt m) * (M₃ * Real.sqrt m ^ 3) =
                  2 * (M₃ * Real.sqrt m ^ 3) / (K * Real.sqrt m) := by ring
              linarith
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hmr, div_lt_iff₀ hmr]
      refine hbound.trans_lt ?_
      have hs3 : Real.sqrt m ^ 3 = m * Real.sqrt m := by
        rw [show Real.sqrt m ^ 3 = (Real.sqrt m * Real.sqrt m) * Real.sqrt m by ring, hss]
      have e1 : 2 * (M₃ * Real.sqrt m ^ 3) / (K * Real.sqrt m) = 2 * M₃ / K * m := by
        rw [hs3, show 2 * (M₃ * ((m : ℝ) * Real.sqrt m)) / (K * Real.sqrt m) =
          2 * M₃ / K * m * (Real.sqrt m / Real.sqrt m) by ring, div_self hsm.ne', mul_one]
      rw [e1]
      have hA : (∫ X, (numF X 1 m : ℝ) ∂(mu p)) * (4 * K) < η * Real.sqrt m := by
        rw [div_lt_div_iff₀ hsm (by positivity)] at hFm; linarith
      have hT1 : 2 * (K * Real.sqrt m) * (∫ X, (numF X 1 m : ℝ) ∂(mu p)) < η * m / 2 := by
        have := mul_lt_mul_of_pos_left hA (by positivity : (0 : ℝ) < Real.sqrt m / 2)
        nlinarith [hss]
      have h2 : 2 * M₃ / K < η / 2 := by
        rw [div_lt_iff₀ hK]; nlinarith
      have hT2 : 2 * M₃ / K * m < η / 2 * m := mul_lt_mul_of_pos_right h2 hmr
      linarith
    rw [hα]
    have := hV.sub hdiff
    rw [sub_zero] at this
    refine this.congr fun m => ?_
    ring
  · have hp' : 1 / 2 ≤ (p : ℝ) := by linarith
    have hα : alpha p = 0 := max_eq_right (by linarith)
    rw [hα]
    refine tendsto_const_nhds.congr fun m => ?_
    simp only [Gw, if_neg hp]
    simp

/-- T1.5 / T1.4(ii): `e(m) = o(√m)`. -/
theorem tendsto_errG (hL1 : L1Stmt p)
    (hEF : chi p = 2 → Tendsto (fun n : ℕ => (∫ X, (numF X 1 n : ℝ) ∂(mu p)) / Real.sqrt n)
      atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => errG p m / Real.sqrt m) atTop (𝓝 0) := by
  have hnn : ∀ m, 0 ≤ errG p m := fun m => integral_nonneg fun X => norm_nonneg _
  by_cases hp : (p : ℝ) ≤ 1 / 2
  · have hF := hEF (hL1.1 hp).1
    refine squeeze_zero (fun m => div_nonneg (hnn m) (Real.sqrt_nonneg _)) (fun m => ?_) hF
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    refine integral_mono (integrable_errG_fun p 0 m) ?_ fun X => ?_
    · exact VC.intB p (measurable_numF 1 m) (2 * m) fun X => by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact (numF_le_wl X 1 m).trans (wl_le X m)
    · have e : Dinc X 0 m - Gw p (window X (0 + 1) (0 + m)) =
          ((disSeg X 1 m : ℝ) - discW (window X 1 m).toWord, 0) := by
        simp only [Dinc, Gw, if_pos hp, zero_add, Prod.mk_sub_mk, sub_self]
      rw [e]
      simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs]
      rw [max_eq_left (abs_nonneg _)]
      exact_mod_cast abs_disSeg_sub_le X 1 m
  · have hp' : 1 / 2 ≤ (p : ℝ) := by linarith
    have hV := (hL1.2 hp').2
    have e : ∀ (X : Seq) (m : ℕ), Dinc X 0 m - Gw p (window X (0 + 1) (0 + m)) =
        ((disSeg X 1 m : ℝ), 0) := by
      intro X m; simp only [Dinc, Gw, if_neg hp, zero_add, Prod.mk_sub_mk, sub_self, sub_zero]
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hV (η ^ 2) (by positivity)
    refine ⟨max N 1, fun m hm => ?_⟩
    have hm1 : 1 ≤ m := le_of_max_le_right hm
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
    have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hmr
    have hss : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hmr.le
    have hvm : varD p m / m < η ^ 2 := by
      have := hN m (le_of_max_le_left hm)
      rw [Real.dist_eq, sub_zero] at this
      exact (le_abs_self _).trans_lt this
    have hpos : 0 < 2 * η * Real.sqrt m := by positivity
    have hpt : ∀ X, ‖Dinc X 0 m - Gw p (window X (0 + 1) (0 + m))‖ ≤
        η * Real.sqrt m / 2 + (disSeg X 1 m : ℝ) ^ 2 / (2 * η * Real.sqrt m) := by
      intro X
      rw [e]
      simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs]
      rw [max_eq_left (abs_nonneg _), add_div' _ _ _ hpos.ne', le_div_iff₀ hpos]
      nlinarith [sq_nonneg (|(disSeg X 1 m : ℝ)| - η * Real.sqrt m), sq_abs (disSeg X 1 m : ℝ)]
    have hD2 : Integrable (fun X => (disSeg X 1 m : ℝ) ^ 2) (mu p) :=
      VC.intB p (((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
        (Var.measurable_disSeg 1 m)).pow_const 2) ((2 * m) ^ 2) fun X => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have := Var.abs_disSeg_le X 1 m
        have h2 : |(disSeg X 1 m : ℝ)| ≤ 2 * m := by
          have h3 : |(disSeg X 1 m : ℝ)| ≤ wl X 1 m := by
            show _ ≤ (((window X 1 m).length : ℤ) : ℝ); exact_mod_cast this
          linarith [wl_le X m]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hbound : errG p m ≤ η * Real.sqrt m / 2 + varD p m / (2 * η * Real.sqrt m) := by
      calc errG p m ≤ ∫ X, (η * Real.sqrt m / 2 +
            (disSeg X 1 m : ℝ) ^ 2 / (2 * η * Real.sqrt m)) ∂(mu p) :=
            integral_mono (integrable_errG_fun p 0 m) ((integrable_const _).add
              (hD2.div_const _)) hpt
        _ = _ := by
            rw [integral_add (integrable_const _) (hD2.div_const _), integral_const,
              integral_div, ← varD_eq_int]
            simp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hnn m) hsm.le), div_lt_iff₀ hsm]
    have hvm' : varD p m < η ^ 2 * m := by rwa [div_lt_iff₀ hmr] at hvm
    have : varD p m / (2 * η * Real.sqrt m) < η * Real.sqrt m / 2 := by
      rw [div_lt_iff₀ hpos]
      nlinarith
    linarith

/-! ## 5. The block argument (T1.6-T1.7) -/

/-- Pairing with a coefficient vector. -/
def ip (c x : ℝ × ℝ) : ℝ := x.1 * c.1 + x.2 * c.2

/-- `ℓ¹` norm of a coefficient vector. -/
def n1 (c : ℝ × ℝ) : ℝ := |c.1| + |c.2|

lemma n1_nonneg (c : ℝ × ℝ) : 0 ≤ n1 c := by unfold n1; positivity

lemma abs_ip_le (c x : ℝ × ℝ) : |ip c x| ≤ n1 c * ‖x‖ := by
  have h1 : |x.1| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le x
  have h2 : |x.2| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le x
  unfold ip n1
  calc |x.1 * c.1 + x.2 * c.2| ≤ |x.1| * |c.1| + |x.2| * |c.2| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ ‖x‖ * |c.1| + ‖x‖ * |c.2| := by gcongr
    _ = _ := by ring

lemma ip_sub (c x y : ℝ × ℝ) : ip c (x - y) = ip c x - ip c y := by
  simp only [ip, Prod.fst_sub, Prod.snd_sub]; ring

lemma ip_smul (c x : ℝ × ℝ) (r : ℝ) : ip c (r • x) = r * ip c x := by
  simp only [ip, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma ip_smul_left (c x : ℝ × ℝ) (r : ℝ) : ip (r • c) x = r * ip c x := by
  simp only [ip, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma ip_sum_right {ι : Type*} (s : Finset ι) (c : ℝ × ℝ) (x : ι → ℝ × ℝ) :
    ip c (∑ i ∈ s, x i) = ∑ i ∈ s, ip c (x i) := by
  simp only [ip, Prod.fst_sum, Prod.snd_sum, Finset.sum_mul, ← Finset.sum_add_distrib]

lemma ip_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℝ × ℝ) (x : ℝ × ℝ) :
    ip (∑ i ∈ s, c i) x = ∑ i ∈ s, ip (c i) x := by
  simp only [ip, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

lemma n1_sum_le {ι : Type*} (s : Finset ι) (c : ι → ℝ × ℝ) :
    n1 (∑ i ∈ s, c i) ≤ ∑ i ∈ s, n1 (c i) := by
  unfold n1
  simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_add_distrib]
  exact add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)

lemma n1_smul (c : ℝ × ℝ) (r : ℝ) : n1 (r • c) = |r| * n1 c := by
  simp only [n1, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]; ring

lemma sq_fst_le_n1 (c : ℝ × ℝ) : c.1 ^ 2 ≤ n1 c ^ 2 := by
  unfold n1; rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)) 2

lemma sq_snd_le_n1 (c : ℝ × ℝ) : c.2 ^ 2 ≤ n1 c ^ 2 := by
  unfold n1; rw [← sq_abs c.2]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left (abs_nonneg _)) 2

lemma measurable_ip {f : Seq → ℝ × ℝ} (hf : Measurable f) (c : ℝ × ℝ) :
    Measurable fun X => ip c (f X) :=
  (hf.fst.mul_const _).add (hf.snd.mul_const _)

lemma norm_Gw_le_2m (X : Seq) (m : ℕ) : ‖Gw p (window X 1 m)‖ ≤ 2 * m :=
  (norm_Gw_le' p X 1 m).trans (wl_le X m)

lemma norm_Aint_add_sub_le (X : Seq) (a : ℤ) (r : ℕ) : ‖Aint X (a + r) - Aint X a‖ ≤ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := norm_Aint_succ_sub_le X (a + r)
    have e : Aint X (a + ((r + 1 : ℕ) : ℤ)) - Aint X a =
        (Aint X (a + r + 1) - Aint X (a + r)) + (Aint X (a + r) - Aint X a) := by
      rw [show a + ((r + 1 : ℕ) : ℤ) = a + r + 1 by push_cast; ring]; abel
    rw [e]
    calc _ ≤ 1 + (r : ℝ) := (norm_add_le _ _).trans (add_le_add h ih)
      _ = ((r + 1 : ℕ) : ℝ) := by push_cast; ring

lemma integrable_norm_Aint_sub (a : ℤ) (r : ℕ) :
    Integrable (fun X => ‖Aint X (a + r) - Aint X a‖) (mu p) :=
  VC.intB p ((measurable_Aint _).sub (measurable_Aint _)).norm r fun X => by
    rw [abs_of_nonneg (norm_nonneg _)]; exact norm_Aint_add_sub_le X a r

/-- `L¹` increment bound from L12 (T1.1 and stationarity): `E‖A_{a+r} - A_a‖ ≤ M₁ √r`. -/
theorem increment_L1 (hL12 : L12Stmt p) : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ (a : ℤ) (r : ℕ),
    ∫ X, ‖Aint X (a + r) - Aint X a‖ ∂(mu p) ≤ M₁ * Real.sqrt r := by
  obtain ⟨M, hM0, hM⟩ := window_moment p hL12 1 le_rfl
  refine ⟨M, hM0, fun a r => ?_⟩
  have h1 : ∫ X, ‖Aint X (a + r) - Aint X a‖ ∂(mu p) ≤ ∫ X, wl X (a + 1) (a + r) ∂(mu p) := by
    refine integral_mono_ae (integrable_norm_Aint_sub p a r) ?_ ?_
    · exact VC.intB p (measurable_wl _ _) (2 * r) fun X => by
        rw [abs_of_nonneg (wl_nonneg _ _ _)]; exact wl_le' X a r
    · filter_upwards [VC.ae_NF p] with X hX
      exact norm_Aint_sub_le hX a r
  have h2 : ∫ X, wl X (a + 1) (a + r) ∂(mu p) = ∫ X, wl X 1 r ∂(mu p) :=
    integral_window_shift p a r (fun w => (w.length : ℝ))
  have h3 := hM r
  simp only [pow_one] at h3
  linarith

lemma integrable_cexp {f : Seq → ℝ} (hf : Measurable f) :
    Integrable (fun X => Complex.exp ((f X : ℂ) * Complex.I)) (mu p) :=
  Integrable.of_bound (((Complex.measurable_ofReal.comp hf).mul_const _).cexp).aestronglyMeasurable 1
    (Eventually.of_forall fun X => (Complex.norm_exp_ofReal_mul_I _).le)

lemma norm_integral_cexp_sub_le {f g : Seq → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfg : Integrable (fun X => |f X - g X|) (mu p)) :
    ‖∫ X, Complex.exp ((f X : ℂ) * Complex.I) ∂(mu p) -
      ∫ X, Complex.exp ((g X : ℂ) * Complex.I) ∂(mu p)‖ ≤ ∫ X, |f X - g X| ∂(mu p) := by
  rw [← integral_sub (integrable_cexp p hf) (integrable_cexp p hg)]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _) hfg
    (Eventually.of_forall fun X => norm_cexp_sub_cexp_le _ _))

lemma integral_shift_C (a : ℤ) {g : Seq → ℂ} (hg : Measurable g) :
    ∫ X, g (VC.shiftBy a X) ∂(mu p) = ∫ X, g X ∂(mu p) := by
  rw [← integral_map (VC.mp_shiftBy p a).measurable.aemeasurable hg.aestronglyMeasurable,
    (VC.mp_shiftBy p a).map_eq]

/-! ### Independence of the block increments (T1.4(iii)) -/

lemma measurable_W (m : ℕ) (c : ℝ × ℝ) : Measurable fun X => ip c (Gw p (window X 1 m)) :=
  measurable_window_fun 1 m (fun r => ip c (Gw p r))

/-- The block variable `ε ⟪c_i, G_i⟫`. -/
def blockW (m : ℕ) (ε : ℝ) (c : ℤ → ℝ × ℝ) (i : ℤ) (X : Seq) : ℝ :=
  ε * ip (c i) (Gw p (window X (i * m + 1) (i * m + m)))

lemma measurable_blockW (m : ℕ) (ε : ℝ) (c : ℤ → ℝ × ℝ) (i : ℤ) :
    Measurable (blockW p m ε c i) :=
  (measurable_ip (measurable_Gw p _ _) (c i)).const_mul ε

lemma blockW_shift (m : ℕ) (ε : ℝ) (c : ℤ → ℝ × ℝ) (i : ℤ) (X : Seq) :
    blockW p m ε c i X = ε * ip (c i) (Gw p (window (VC.shiftBy (i * m) X) 1 m)) := by
  rw [blockW, VC.window_shiftBy, show (1 : ℤ) + i * m = i * m + 1 by ring,
    show (m : ℤ) + i * m = i * m + m by ring]

lemma charFun_blockW (m : ℕ) (ε : ℝ) (c : ℤ → ℝ × ℝ) (i : ℤ) :
    charFun ((mu p).map (blockW p m ε c i)) 1 =
      charFun ((mu p).map (fun X => ip (c i) (Gw p (window X 1 m)))) ε := by
  have hcont : ∀ t : ℝ, Continuous fun x : ℝ => Complex.exp (t * x * Complex.I) := fun t => by
    fun_prop
  have hW := measurable_W p m (c i)
  rw [charFun_apply_real, charFun_apply_real,
    integral_map (measurable_blockW p m ε c i).aemeasurable (hcont 1).aestronglyMeasurable,
    integral_map hW.aemeasurable (hcont ε).aestronglyMeasurable]
  have hg : Measurable fun Y => Complex.exp ((ε : ℂ) * ((ip (c i) (Gw p (window Y 1 m)) : ℝ) : ℂ) *
      Complex.I) := (hcont ε).measurable.comp hW
  rw [← integral_shift_C p (i * m) hg]
  congr 1; funext X
  rw [blockW_shift, Complex.ofReal_one, one_mul, Complex.ofReal_mul]

/-- The characteristic function of a sum of block local increments factorises. -/
theorem integral_cexp_blocks (m : ℕ) (S : Finset ℤ) (ε : ℝ) (c : ℤ → ℝ × ℝ) :
    ∫ X, Complex.exp (((∑ i ∈ S, ε * ip (c i) (Gw p (window X (i * m + 1) (i * m + m))) : ℝ) :
      ℂ) * Complex.I) ∂(mu p) =
      ∏ i ∈ S, charFun ((mu p).map (fun X => ip (c i) (Gw p (window X 1 m)))) ε := by
  have hind : iIndepFun (fun (i : S) => blockW p m ε c i) (mu p) := by
    refine iIndepFun_of_depOn p (fun i : S => Finset.Icc ((i : ℤ) * m + 1) ((i : ℤ) * m + m))
      ?_ _ ?_
    · intro i j hij
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2
      have hne : (i : ℤ) ≠ j := fun h => hij (Subtype.ext h)
      have hm0 : (0 : ℤ) ≤ m := Nat.cast_nonneg m
      rcases lt_or_gt_of_ne hne with h | h
      · have : (i : ℤ) * m + m ≤ (j : ℤ) * m := by nlinarith
        linarith
      · have : (j : ℤ) * m + m ≤ (i : ℤ) * m := by nlinarith
        linarith
    · intro i X X' h
      simp only [blockW]
      rw [Gw_window_congr p h]
  have h1 := congrFun (hind.charFun_map_fun_sum_eq_prod
    (fun (i : S) => (measurable_blockW p m ε c (i : ℤ)).aemeasurable)) 1
  have hcont : Continuous fun x : ℝ => Complex.exp (((1 : ℝ) : ℂ) * x * Complex.I) := by fun_prop
  have hsm : Measurable fun X => ∑ i : S, blockW p m ε c i X :=
    Finset.measurable_sum _ fun i _ => measurable_blockW p m ε c i
  have hL : ∫ X, Complex.exp (((∑ i ∈ S, ε * ip (c i) (Gw p (window X (i * m + 1) (i * m + m))) :
      ℝ) : ℂ) * Complex.I) ∂(mu p) = charFun ((mu p).map fun X => ∑ i : S, blockW p m ε c i X) 1 := by
    rw [charFun_apply_real, integral_map hsm.aemeasurable hcont.aestronglyMeasurable]
    congr 1; funext X
    rw [Complex.ofReal_one, one_mul, Finset.sum_coe_sort S (fun i => blockW p m ε c i X)]
    rfl
  rw [hL, h1, Finset.prod_apply]
  refine (Finset.prod_coe_sort S (fun i => charFun ((mu p).map (blockW p m ε c i)) 1)).trans ?_
  exact Finset.prod_congr rfl fun i _ => charFun_blockW p m ε c i

/-! ### Moments of `⟪c, G⟫` and the Taylor bound for one factor (T1.6) -/

lemma integrable_Gw_fun (m : ℕ) (F : ℝ × ℝ → ℝ) (C : ℝ) (hF : ∀ X, |F (Gw p (window X 1 m))| ≤ C) :
    Integrable (fun X => F (Gw p (window X 1 m))) (mu p) :=
  VC.intB p (measurable_window_fun 1 m (fun r => F (Gw p r))) C hF

lemma abs_fst_Gw_le (X : Seq) (m : ℕ) : |(Gw p (window X 1 m)).1| ≤ 2 * m := by
  rw [← Real.norm_eq_abs]; exact (norm_fst_le _).trans (norm_Gw_le_2m p X m)

lemma abs_snd_Gw_le (X : Seq) (m : ℕ) : |(Gw p (window X 1 m)).2| ≤ 2 * m := by
  rw [← Real.norm_eq_abs]; exact (norm_snd_le _).trans (norm_Gw_le_2m p X m)

lemma integral_Gw_fst (m : ℕ) : ∫ X, (Gw p (window X 1 m)).1 ∂(mu p) = 0 :=
  integral_Gw_odd p 1 m (fun x => x.1) (fun x y => rfl)

lemma integral_Gw_fst_snd (m : ℕ) :
    ∫ X, (Gw p (window X 1 m)).1 * (Gw p (window X 1 m)).2 ∂(mu p) = 0 :=
  integral_Gw_odd p 1 m (fun x => x.1 * x.2) (fun x y => by simp only; ring)

lemma integral_Gw_snd (m : ℕ) : ∫ X, (Gw p (window X 1 m)).2 ∂(mu p) = 0 := by
  show ∫ X, (cntW (window X 1 m).toWord : ℝ) ∂(mu p) = 0
  simp_rw [cntW_window_eq_Wk]
  exact integral_Wk p m

lemma integral_Gw_snd_sq (m : ℕ) : ∫ X, (Gw p (window X 1 m)).2 ^ 2 ∂(mu p) = m := by
  show ∫ X, (cntW (window X 1 m).toWord : ℝ) ^ 2 ∂(mu p) = m
  simp_rw [cntW_window_eq_Wk]
  exact integral_Wk_sq p m

lemma integral_ip (m : ℕ) (c : ℝ × ℝ) : ∫ X, ip c (Gw p (window X 1 m)) ∂(mu p) = 0 := by
  have h1 := integrable_Gw_fun p m (fun x => x.1 * c.1) (2 * m * |c.1|) fun X => by
    simp only [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_fst_Gw_le p X m) (abs_nonneg _)
  have h2 := integrable_Gw_fun p m (fun x => x.2 * c.2) (2 * m * |c.2|) fun X => by
    simp only [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_snd_Gw_le p X m) (abs_nonneg _)
  simp only [ip]
  rw [integral_add h1 h2, integral_mul_const, integral_mul_const, integral_Gw_fst,
    integral_Gw_snd]
  ring

lemma integral_ip_sq (m : ℕ) (c : ℝ × ℝ) :
    ∫ X, ip c (Gw p (window X 1 m)) ^ 2 ∂(mu p) =
      c.1 ^ 2 * ∫ X, (Gw p (window X 1 m)).1 ^ 2 ∂(mu p) + c.2 ^ 2 * m := by
  have e : ∀ X, ip c (Gw p (window X 1 m)) ^ 2 =
      c.1 ^ 2 * (Gw p (window X 1 m)).1 ^ 2 +
        (2 * c.1 * c.2) * ((Gw p (window X 1 m)).1 * (Gw p (window X 1 m)).2) +
        c.2 ^ 2 * (Gw p (window X 1 m)).2 ^ 2 := fun X => by unfold ip; ring
  have i1 := integrable_Gw_fun p m (fun x => x.1 ^ 2) ((2 * m) ^ 2) fun X => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_fst_Gw_le p X m) 2
  have i2 := integrable_Gw_fun p m (fun x => x.1 * x.2) (2 * m * (2 * m)) fun X => by
    rw [abs_mul]
    exact mul_le_mul (abs_fst_Gw_le p X m) (abs_snd_Gw_le p X m) (abs_nonneg _) (by positivity)
  have i3 := integrable_Gw_fun p m (fun x => x.2 ^ 2) ((2 * m) ^ 2) fun X => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_snd_Gw_le p X m) 2
  simp_rw [e]
  rw [integral_add (f := fun X => c.1 ^ 2 * (Gw p (window X 1 m)).1 ^ 2 +
      2 * c.1 * c.2 * ((Gw p (window X 1 m)).1 * (Gw p (window X 1 m)).2))
      ((i1.const_mul _).add (i2.const_mul _)) (i3.const_mul _),
    integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_Gw_fst_snd, integral_Gw_snd_sq]
  ring

lemma integral_abs_ip_pow_le (m q : ℕ) (c : ℝ × ℝ) :
    ∫ X, |ip c (Gw p (window X 1 m))| ^ q ∂(mu p) ≤
      n1 c ^ q * ∫ X, ‖Gw p (window X 1 m)‖ ^ q ∂(mu p) := by
  rw [← integral_const_mul]
  refine integral_mono ?_ ?_ fun X => ?_
  · exact integrable_Gw_fun p m (fun x => |ip c x| ^ q) ((n1 c * (2 * m)) ^ q) fun X => by
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_ip_le c _).trans
        (mul_le_mul_of_nonneg_left (norm_Gw_le_2m p X m) (n1_nonneg c))) q
  · exact (integrable_Gw_fun p m (fun x => ‖x‖ ^ q) ((2 * m) ^ q) fun X => by
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_Gw_le_2m p X m) q).const_mul _
  · simp only
    rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_ip_le _ _) q

/-- T1.6 for one factor: `‖φ_W(ε) - e^{-ε²σ²/2}‖ ≤ 4|ε|³ E|W|³ + (ε²σ²/2)²`. -/
theorem charFun_factor_bound (m : ℕ) (c : ℝ × ℝ) (ε : ℝ) :
    ‖charFun ((mu p).map (fun X => ip c (Gw p (window X 1 m)))) ε -
      ((Real.exp (-(ε ^ 2 * (∫ X, ip c (Gw p (window X 1 m)) ^ 2 ∂(mu p)) / 2)) : ℝ) : ℂ)‖ ≤
      4 * |ε| ^ 3 * (∫ X, |ip c (Gw p (window X 1 m))| ^ 3 ∂(mu p)) +
        (ε ^ 2 * (∫ X, ip c (Gw p (window X 1 m)) ^ 2 ∂(mu p)) / 2) ^ 2 := by
  set W : Seq → ℝ := fun X => ip c (Gw p (window X 1 m)) with hWdef
  have hWm : Measurable W := measurable_W p m c
  have hWb : ∀ X, |W X| ≤ n1 c * (2 * m) := fun X =>
    (abs_ip_le c _).trans (mul_le_mul_of_nonneg_left (norm_Gw_le_2m p X m) (n1_nonneg c))
  set σ2 := ∫ X, W X ^ 2 ∂(mu p) with hσ2
  have h3 : Integrable (fun x : ℝ => |x| ^ 3) ((mu p).map W) := by
    rw [integrable_map_measure (g := fun x : ℝ => |x| ^ 3)
      (continuous_abs.pow 3).aestronglyMeasurable hWm.aemeasurable]
    exact VC.intB p (hWm.abs.pow_const 3) ((n1 c * (2 * m)) ^ 3) fun X => by
      simp only [Function.comp]
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hWb X) 3
  have h0 : ∫ x, x ∂((mu p).map W) = 0 := by
    rw [integral_map (f := fun x : ℝ => x) hWm.aemeasurable aestronglyMeasurable_id]
    exact integral_ip p m c
  have h2 : ∫ x, x ^ 2 ∂((mu p).map W) = σ2 :=
    integral_map hWm.aemeasurable (continuous_pow 2).aestronglyMeasurable
  have h3' : ∫ x, |x| ^ 3 ∂((mu p).map W) = ∫ X, |W X| ^ 3 ∂(mu p) :=
    integral_map hWm.aemeasurable (continuous_abs.pow 3).aestronglyMeasurable
  have hA := norm_charFun_sub_quadratic_le h3 h0 h2 ε
  rw [h3'] at hA
  have hσ : 0 ≤ σ2 := integral_nonneg fun X => sq_nonneg _
  have hB : ‖((1 - ε ^ 2 * σ2 / 2 : ℝ) : ℂ) - ((Real.exp (-(ε ^ 2 * σ2 / 2)) : ℝ) : ℂ)‖ ≤
      (ε ^ 2 * σ2 / 2) ^ 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact abs_exp_neg_sub_le (by positivity)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hA hB)

/-- The product of the block factors versus `exp(-Σ ε²σ_i²/2)`. -/
theorem prod_factor_bound {M₂ M₃ : ℝ}
    (hM₂ : ∀ m : ℕ, ∫ X, ‖Gw p (window X 1 m)‖ ^ 2 ∂(mu p) ≤ M₂ * Real.sqrt m ^ 2)
    (hM₃ : ∀ m : ℕ, ∫ X, ‖Gw p (window X 1 m)‖ ^ 3 ∂(mu p) ≤ M₃ * Real.sqrt m ^ 3)
    (m : ℕ) (S : Finset ℤ) (c : ℤ → ℝ × ℝ) (ε Θ : ℝ) (hc : ∀ i ∈ S, n1 (c i) ≤ Θ) :
    ‖∏ i ∈ S, charFun ((mu p).map (fun X => ip (c i) (Gw p (window X 1 m)))) ε -
      ((Real.exp (-(∑ i ∈ S, ε ^ 2 * (∫ X, ip (c i) (Gw p (window X 1 m)) ^ 2 ∂(mu p)) / 2)) :
        ℝ) : ℂ)‖ ≤
      S.card * (4 * |ε| ^ 3 * (Θ ^ 3 * (M₃ * Real.sqrt m ^ 3)) +
        (ε ^ 2 * (Θ ^ 2 * (M₂ * Real.sqrt m ^ 2)) / 2) ^ 2) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum, Complex.ofReal_prod]
  refine (norm_prod_sub_prod_le' S _ _ (fun i _ => norm_charFun_le_one _) (fun i _ => ?_)).trans ?_
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)
    have := integral_nonneg (μ := mu p)
      (f := fun X => ip (c i) (Gw p (window X 1 m)) ^ 2) fun X => sq_nonneg _
    positivity
  · calc _ ≤ ∑ i ∈ S, (4 * |ε| ^ 3 * (Θ ^ 3 * (M₃ * Real.sqrt m ^ 3)) +
          (ε ^ 2 * (Θ ^ 2 * (M₂ * Real.sqrt m ^ 2)) / 2) ^ 2) := by
          refine Finset.sum_le_sum fun i hi => (charFun_factor_bound p m (c i) ε).trans ?_
          have hn := hc i hi
          have hn0 := n1_nonneg (c i)
          have hΘ : 0 ≤ Θ := hn0.trans hn
          have e3 := integral_abs_ip_pow_le p m 3 (c i)
          have e2 := integral_abs_ip_pow_le p m 2 (c i)
          simp only [sq_abs] at e2
          have hG2 : 0 ≤ ∫ X, ‖Gw p (window X 1 m)‖ ^ 2 ∂(mu p) :=
            integral_nonneg fun X => by positivity
          have hG3 : 0 ≤ ∫ X, ‖Gw p (window X 1 m)‖ ^ 3 ∂(mu p) :=
            integral_nonneg fun X => by positivity
          have hσ0 : 0 ≤ ∫ X, ip (c i) (Gw p (window X 1 m)) ^ 2 ∂(mu p) :=
            integral_nonneg fun X => sq_nonneg _
          have b3 : ∫ X, |ip (c i) (Gw p (window X 1 m))| ^ 3 ∂(mu p) ≤
              Θ ^ 3 * (M₃ * Real.sqrt m ^ 3) :=
            e3.trans (mul_le_mul (pow_le_pow_left₀ hn0 hn 3) (hM₃ m) hG3 (by positivity))
          have b2 : ∫ X, ip (c i) (Gw p (window X 1 m)) ^ 2 ∂(mu p) ≤
              Θ ^ 2 * (M₂ * Real.sqrt m ^ 2) :=
            e2.trans (mul_le_mul (pow_le_pow_left₀ hn0 hn 2) (hM₂ m) hG2 (by positivity))
          have b2' : ε ^ 2 * (∫ X, ip (c i) (Gw p (window X 1 m)) ^ 2 ∂(mu p)) / 2 ≤
              ε ^ 2 * (Θ ^ 2 * (M₂ * Real.sqrt m ^ 2)) / 2 := by gcongr
          have b2'' := pow_le_pow_left₀ (by positivity) b2' 2
          have b3' := mul_le_mul_of_nonneg_left b3 (by positivity : (0 : ℝ) ≤ 4 * |ε| ^ 3)
          linarith
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

lemma integrable_errG_fun' (i : ℤ) (m : ℕ) :
    Integrable (fun X => ‖Aint X (i * m + m) - Aint X (i * m) -
      Gw p (window X (i * m + 1) (i * m + m))‖) (mu p) :=
  VC.intB p (((measurable_Aint _).sub (measurable_Aint _)).sub (measurable_Gw p _ _)).norm
    (m + 2 * m) fun X => by
    rw [abs_of_nonneg (norm_nonneg _)]
    refine (norm_sub_le _ _).trans (add_le_add (norm_Aint_add_sub_le X _ m) ?_)
    exact (norm_Gw_le' p X _ _).trans (wl_le' X _ m)

/-! ### The covariance bookkeeping -/

section main

variable {T : ℝ} (I : Finset (Set.Icc (-T) T)) (L : StrongDual ℝ (I → ℝ × ℝ))

open scoped Classical in
/-- The coefficient vector of the time `s` in `L`. -/
def th (s : I) : ℝ × ℝ := (L (Pi.single s (1, 0)), L (Pi.single s (0, 1)))

/-- `Θ = Σ_s ‖θ_s‖₁`. -/
def Th : ℝ := ∑ s, n1 (th I L s)

lemma Th_nonneg : 0 ≤ Th I L := Finset.sum_nonneg fun s _ => n1_nonneg _

open scoped Classical in
lemma L_resI (f : PathSp T) : L (resI I f) = ∑ s, ip (th I L s) (f s) := by
  rw [strongDual_pi_apply]; rfl

/-- The linear form of the rescaled path. -/
def Uf (ε : ℝ) (X : Seq) : ℝ := ∑ s, ip (th I L s) (rescaledPath X ε T s)

lemma measurable_Uf (ε : ℝ) : Measurable (Uf I L ε) := by
  unfold Uf
  exact Finset.measurable_sum _ fun s _ => measurable_ip
    ((continuous_eval_const _).measurable.comp (measurable_rescaledPath ε T)) _

lemma charFunDual_eq_Uf (ε : ℝ) :
    charFunDual ((mu p).map (fun X => resI I (rescaledPath X ε T))) L =
      ∫ X, Complex.exp ((Uf I L ε X : ℂ) * Complex.I) ∂(mu p) := by
  have hm : Measurable fun X => resI I (rescaledPath X ε T) :=
    (continuous_resI I).measurable.comp (measurable_rescaledPath ε T)
  rw [charFunDual_apply, integral_map hm.aemeasurable
    (by fun_prop : Continuous fun v : I → ℝ × ℝ =>
      Complex.exp ((L v : ℂ) * Complex.I)).aestronglyMeasurable]
  congr 1; funext X
  rw [L_resI]; rfl

lemma norm_rescaledPath_sub_le (X : Seq) {ε : ℝ} (hε : 0 < ε) (s : Set.Icc (-T) T) :
    ‖rescaledPath X ε T s - ε • Aint X ⌊(s : ℝ) / ε ^ 2⌋‖ ≤ ε := by
  rw [rescaledPath_eq X hε s, ← smul_sub, norm_smul, Real.norm_of_nonneg hε.le]
  set u := (s : ℝ) / ε ^ 2
  have e : linInterp (Aint X) u - Aint X ⌊u⌋ =
      Int.fract u • (Aint X (⌊u⌋ + 1) - Aint X ⌊u⌋) := by
    unfold linInterp; module
  have h1 : ‖linInterp (Aint X) u - Aint X ⌊u⌋‖ ≤ 1 := by
    rw [e, norm_smul, Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_one₀ (Int.fract_lt_one _).le (norm_nonneg _) (norm_Aint_succ_sub_le X _)
  exact mul_le_of_le_one_right hε.le h1

/-- The block index `j_s = ⌊n_s/m⌋` of the time `s`, with `n_s = ⌊s/ε²⌋`. -/
def jt (ε : ℝ) (m : ℕ) (s : I) : ℤ := ⌊((s : Set.Icc (-T) T) : ℝ) / ε ^ 2⌋ / m

/-- The block coefficients `c_i = Σ_s ι(j_s, i) θ_s`. -/
def cco (ε : ℝ) (m : ℕ) (i : ℤ) : ℝ × ℝ := ∑ s, iota (jt I ε m s) i • th I L s

lemma n1_cco_le (ε : ℝ) (m : ℕ) (i : ℤ) : n1 (cco I L ε m i) ≤ Th I L := by
  refine (n1_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [n1_smul]
  exact mul_le_of_le_one_left (n1_nonneg _) (abs_iota_le _ _)

/-- The approximating sum of block local increments. -/
def U3 (ε : ℝ) (m K : ℕ) (X : Seq) : ℝ :=
  ∑ i ∈ Finset.Ico (-(K : ℤ)) K, ε * ip (cco I L ε m i) (Gw p (window X (i * m + 1) (i * m + m)))

lemma measurable_U3 (ε : ℝ) (m K : ℕ) : Measurable (U3 p I L ε m K) := by
  unfold U3
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_ip (measurable_Gw p _ _) _).const_mul ε

lemma floor_eq_jt (ε : ℝ) (m : ℕ) (hm : 1 ≤ m) (s : I) :
    ⌊((s : Set.Icc (-T) T) : ℝ) / ε ^ 2⌋ =
      jt I ε m s * m + ((⌊((s : Set.Icc (-T) T) : ℝ) / ε ^ 2⌋ % m).toNat : ℤ) := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have h1 := Int.emod_def (⌊((s : Set.Icc (-T) T) : ℝ) / ε ^ 2⌋) m
  have h2 := Int.emod_nonneg (⌊((s : Set.Icc (-T) T) : ℝ) / ε ^ 2⌋) hmz.ne'
  rw [Int.toNat_of_nonneg h2]
  unfold jt
  linarith

lemma rem_le (ε : ℝ) (m : ℕ) (hm : 1 ≤ m) (s : I) :
    (⌊((s : Set.Icc (-T) T) : ℝ) / ε ^ 2⌋ % m).toNat ≤ m := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have := Int.emod_lt_of_pos (⌊((s : Set.Icc (-T) T) : ℝ) / ε ^ 2⌋) hmz
  omega

/-- Steps (1)-(3) of the reduction: the characteristic function of the path versus that of the
sum of block local increments. -/
theorem step_approx {M₁ : ℝ}
    (hM₁ : ∀ (a : ℤ) (r : ℕ), ∫ X, ‖Aint X (a + r) - Aint X a‖ ∂(mu p) ≤ M₁ * Real.sqrt r)
    (hM₁0 : 0 ≤ M₁) {ε : ℝ} (hε : 0 < ε) (m : ℕ) (hm1 : 1 ≤ m) (K : ℕ)
    (hjK : ∀ s : I, -(K : ℤ) ≤ jt I ε m s ∧ jt I ε m s ≤ K) :
    ‖charFunDual ((mu p).map (fun X => resI I (rescaledPath X ε T))) L -
      ∫ X, Complex.exp ((U3 p I L ε m K X : ℂ) * Complex.I) ∂(mu p)‖ ≤
      ε * Th I L + ε * (Th I L * (M₁ * Real.sqrt m)) + ε * (2 * K * Th I L * errG p m) := by
  set S := Finset.Ico (-(K : ℤ)) K with hS
  set j := jt I ε m with hj
  set c := cco I L ε m with hc
  set r : I → ℕ := fun s => (⌊((s : Set.Icc (-T) T) : ℝ) / ε ^ 2⌋ % m).toNat with hr
  have hnr : ∀ s : I, ⌊((s : Set.Icc (-T) T) : ℝ) / ε ^ 2⌋ = j s * m + r s :=
    floor_eq_jt I ε m hm1
  -- the pointwise error terms
  set F2 : I → Seq → ℝ := fun s X => n1 (th I L s) * ‖Aint X (j s * m + r s) - Aint X (j s * m)‖
    with hF2
  set F3 : ℤ → Seq → ℝ := fun i X => n1 (c i) *
    ‖Aint X (i * m + m) - Aint X (i * m) - Gw p (window X (i * m + 1) (i * m + m))‖ with hF3
  set R : Seq → ℝ := fun X => ε * Th I L + ε * ∑ s, F2 s X + ε * ∑ i ∈ S, F3 i X with hR
  have hpt : ∀ X, |Uf I L ε X - U3 p I L ε m K X| ≤ R X := by
    intro X
    have hA0 : Aint X 0 = 0 := by
      obtain ⟨h1, h2⟩ := Sheffield.Cwalk_zero_Dwalk_zero X
      simp [Aint, h1, h2]
    have htel : ∀ s, Aint X (j s * m) =
        ∑ i ∈ S, iota (j s) i • (Aint X (i * m + m) - Aint X (i * m)) := by
      intro s
      have := telescope_iota (Aint X) hA0 (m : ℤ) K (hjK s)
      simpa only [add_mul, one_mul] using this
    have hstar : ∑ s, ip (th I L s) (Aint X (j s * m)) =
        ∑ i ∈ S, ip (c i) (Aint X (i * m + m) - Aint X (i * m)) := by
      simp only [htel, ip_sum_right, ip_smul, hc, cco, ip_sum_left, ip_smul_left]
      exact Finset.sum_comm
    have e1 : ∑ s, ip (th I L s) (rescaledPath X ε T s - ε • Aint X (j s * m + r s)) =
        Uf I L ε X - ε * ∑ s, ip (th I L s) (Aint X (j s * m + r s)) := by
      simp only [ip_sub, ip_smul, Finset.sum_sub_distrib, Finset.mul_sum, Uf]
    have e2 : ∑ s, ip (th I L s) (Aint X (j s * m + r s) - Aint X (j s * m)) =
        ∑ s, ip (th I L s) (Aint X (j s * m + r s)) -
          ∑ s, ip (th I L s) (Aint X (j s * m)) := by
      simp only [ip_sub, Finset.sum_sub_distrib]
    have e3 : ∑ i ∈ S, ip (c i) (Aint X (i * m + m) - Aint X (i * m) -
          Gw p (window X (i * m + 1) (i * m + m))) =
        ∑ i ∈ S, ip (c i) (Aint X (i * m + m) - Aint X (i * m)) -
          ∑ i ∈ S, ip (c i) (Gw p (window X (i * m + 1) (i * m + m))) := by
      simp only [ip_sub, Finset.sum_sub_distrib]
    have e4 : U3 p I L ε m K X = ε * ∑ i ∈ S, ip (c i) (Gw p (window X (i * m + 1) (i * m + m))) := by
      simp only [U3, Finset.mul_sum, hS, hc]
    have hdec : Uf I L ε X - U3 p I L ε m K X =
        ∑ s, ip (th I L s) (rescaledPath X ε T s - ε • Aint X (j s * m + r s)) +
        ε * ∑ s, ip (th I L s) (Aint X (j s * m + r s) - Aint X (j s * m)) +
        ε * ∑ i ∈ S, ip (c i) (Aint X (i * m + m) - Aint X (i * m) -
          Gw p (window X (i * m + 1) (i * m + m))) := by
      rw [e1, e2, e3, e4, hstar]; ring
    rw [hdec]
    have b1 : |∑ s, ip (th I L s) (rescaledPath X ε T s - ε • Aint X (j s * m + r s))| ≤
        ε * Th I L := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Th, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => (abs_ip_le _ _).trans ?_
      have := norm_rescaledPath_sub_le X hε (s : Set.Icc (-T) T)
      rw [hnr s] at this
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left this (n1_nonneg _)
    have b2 : |∑ s, ip (th I L s) (Aint X (j s * m + r s) - Aint X (j s * m))| ≤
        ∑ s, F2 s X :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => abs_ip_le _ _)
    have b3 : |∑ i ∈ S, ip (c i) (Aint X (i * m + m) - Aint X (i * m) -
          Gw p (window X (i * m + 1) (i * m + m)))| ≤ ∑ i ∈ S, F3 i X :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_ip_le _ _)
    calc _ ≤ |∑ s, ip (th I L s) (rescaledPath X ε T s - ε • Aint X (j s * m + r s))| +
          |ε * ∑ s, ip (th I L s) (Aint X (j s * m + r s) - Aint X (j s * m))| +
          |ε * ∑ i ∈ S, ip (c i) (Aint X (i * m + m) - Aint X (i * m) -
            Gw p (window X (i * m + 1) (i * m + m)))| := abs_add_three _ _ _
      _ ≤ R X := by
          rw [abs_mul, abs_mul, abs_of_pos hε]
          simp only [hR]
          have := mul_le_mul_of_nonneg_left b2 hε.le
          have := mul_le_mul_of_nonneg_left b3 hε.le
          linarith
  -- integrability
  have hF2i : ∀ s, Integrable (F2 s) (mu p) := fun s =>
    (integrable_norm_Aint_sub p (j s * m) (r s)).const_mul _
  have hF3i : ∀ i, Integrable (F3 i) (mu p) := fun i =>
    (integrable_errG_fun' p i m).const_mul _
  have hRi : Integrable R (mu p) :=
    ((integrable_const _).add ((integrable_finsetSum _ fun s _ => hF2i s).const_mul ε)).add
      ((integrable_finsetSum _ fun i _ => hF3i i).const_mul ε)
  have hUi : Integrable (fun X => |Uf I L ε X - U3 p I L ε m K X|) (mu p) :=
    hRi.mono' ((measurable_Uf I L ε).sub (measurable_U3 p I L ε m K)).abs.aestronglyMeasurable
      (Eventually.of_forall fun X => by rw [Real.norm_eq_abs, abs_abs]; exact hpt X)
  rw [charFunDual_eq_Uf p I L ε]
  refine (norm_integral_cexp_sub_le p (measurable_Uf I L ε) (measurable_U3 p I L ε m K) hUi).trans ?_
  refine (integral_mono hUi hRi hpt).trans ?_
  have hRval : ∫ X, R X ∂(mu p) = ε * Th I L + ε * ∑ s, ∫ X, F2 s X ∂(mu p) +
      ε * ∑ i ∈ S, ∫ X, F3 i X ∂(mu p) := by
    simp only [hR]
    rw [integral_add (f := fun X => ε * Th I L + ε * ∑ s, F2 s X) ((integrable_const _).add ((integrable_finsetSum _ fun s _ => hF2i s).const_mul ε))
      ((integrable_finsetSum _ fun i _ => hF3i i).const_mul ε),
      integral_add (integrable_const _) ((integrable_finsetSum _ fun s _ => hF2i s).const_mul ε),
      integral_const, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun s _ => hF2i s, integral_finsetSum _ fun i _ => hF3i i]
    simp
  rw [hRval]
  · have h2 : ∑ s, ∫ X, F2 s X ∂(mu p) ≤ Th I L * (M₁ * Real.sqrt m) := by
      rw [Th, Finset.sum_mul]
      refine Finset.sum_le_sum fun s _ => ?_
      simp only [hF2]
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ((hM₁ _ _).trans ?_) (n1_nonneg _)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast rem_le I ε m hm1 s))
        hM₁0
    have h3 : ∑ i ∈ S, ∫ X, F3 i X ∂(mu p) ≤ 2 * K * Th I L * errG p m := by
      have hcard : (S.card : ℝ) = 2 * K := by
        rw [hS, Int.card_Ico, show ((K : ℤ) - -(K : ℤ)).toNat = 2 * K by omega]; push_cast; ring
      calc ∑ i ∈ S, ∫ X, F3 i X ∂(mu p) ≤ ∑ _i ∈ S, Th I L * errG p m := by
            refine Finset.sum_le_sum fun i _ => ?_
            simp only [hF3]
            rw [integral_const_mul, integral_block_err]
            exact mul_le_mul_of_nonneg_right (n1_cco_le I L ε m i)
              (integral_nonneg fun X => norm_nonneg _)
        _ = 2 * K * Th I L * errG p m := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    have := mul_le_mul_of_nonneg_left h2 hε.le
    have := mul_le_mul_of_nonneg_left h3 hε.le
    linarith

end main

/-! ## 6. The covariance identity and assembly -/

section main2

variable {T : ℝ} (I : Finset (Set.Icc (-T) T)) (L : StrongDual ℝ (I → ℝ × ℝ))

/-- The weights `w_{st} = α a_s a_t + b_s b_t`. -/
def wst (α : ℝ) (s t : I) : ℝ := α * (th I L s).1 * (th I L t).1 + (th I L s).2 * (th I L t).2

/-- The target variance `V = Σ_{s,t} w_{st} covK(s,t)`. -/
def Vt (α : ℝ) : ℝ := ∑ s : I, ∑ t : I,
  wst I L α s t * covK ((s : Set.Icc (-T) T) : ℝ) ((t : Set.Icc (-T) T) : ℝ)

/-- `Σ_{s,t} |w_{st}|`. -/
def Wt (α : ℝ) : ℝ := ∑ s : I, ∑ t : I, |wst I L α s t|

lemma Wt_nonneg (α : ℝ) : 0 ≤ Wt I L α :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma gaussCF_eq (α : ℝ) :
    gaussCF α I L = ((Real.exp (-((1 / 2 : ℝ) * Vt I L α)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp, Complex.ofReal_neg]
  rfl

lemma Vh_identity (ε : ℝ) (m K : ℕ) (hjK : ∀ s : I, -(K : ℤ) ≤ jt I ε m s ∧ jt I ε m s ≤ K)
    (h α : ℝ) (hh : 0 ≤ h) :
    h * ∑ i ∈ Finset.Ico (-(K : ℤ)) K, (α * (cco I L ε m i).1 ^ 2 + (cco I L ε m i).2 ^ 2) =
      ∑ s : I, ∑ t : I, wst I L α s t * covK (h * jt I ε m s) (h * jt I ε m t) := by
  have e1 : ∀ i, α * (cco I L ε m i).1 ^ 2 + (cco I L ε m i).2 ^ 2 =
      ∑ s, ∑ t, wst I L α s t * (iota (jt I ε m s) i * iota (jt I ε m t) i) := by
    intro i
    simp only [cco, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [wst]; ring
  simp only [e1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, sum_iota_mul (K : ℤ) _ _ (hjK s) (hjK t), covK_smul hh]
  ring

lemma Vh_sub_Vt_le (ε : ℝ) (m : ℕ) (h α : ℝ)
    (hjs : ∀ s : I, |h * (jt I ε m s : ℝ) - ((s : Set.Icc (-T) T) : ℝ)| ≤ 2 * h) :
    |∑ s : I, ∑ t : I, wst I L α s t * covK (h * jt I ε m s) (h * jt I ε m t) - Vt I L α| ≤
      8 * h * Wt I L α := by
  unfold Vt Wt
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [← mul_sub, abs_mul]
  have h1 := covK_lip (h * jt I ε m s) (h * jt I ε m t) ((s : Set.Icc (-T) T) : ℝ)
    ((t : Set.Icc (-T) T) : ℝ)
  have h2 := hjs s
  have h3 := hjs t
  refine (mul_le_mul_of_nonneg_left (show _ ≤ 8 * h by linarith) (abs_nonneg _)).trans
    (le_of_eq (by ring))

/-- Deterministic bounds on the block indices for small `ε`. -/
lemma jt_bounds (hT : 0 < T) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (K : ℕ)
    (hK : 2 * (T + 1) / h + 1 ≤ K) (hε2 : ε ^ 2 * (K + 2) ≤ h / 2) (hε1 : ε ≤ 1) (s : I) :
    (-(K : ℤ) ≤ jt I ε ⌊h / ε ^ 2⌋₊ s ∧ jt I ε ⌊h / ε ^ 2⌋₊ s ≤ K) ∧
      |h * (jt I ε ⌊h / ε ^ 2⌋₊ s : ℝ) - ((s : Set.Icc (-T) T) : ℝ)| ≤ 2 * h := by
  set m := ⌊h / ε ^ 2⌋₊ with hm
  have he2 : 0 < ε ^ 2 := by positivity
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hε2' : ε ^ 2 ≤ h / 4 := by nlinarith
  have hεsq1 : ε ^ 2 ≤ 1 := by nlinarith
  have hm1 : (m : ℝ) ≤ h / ε ^ 2 := Nat.floor_le (by positivity)
  have hm2 : h / ε ^ 2 < m + 1 := Nat.lt_floor_add_one _
  have hmpos : 1 ≤ m := by
    rw [hm]; apply Nat.le_floor; rw [Nat.cast_one, le_div_iff₀ he2]; linarith
  have hM1 : ε ^ 2 * m ≤ h := by rw [le_div_iff₀ he2] at hm1; linarith
  have hM2 : h - ε ^ 2 < ε ^ 2 * m := by rw [div_lt_iff₀ he2] at hm2; linarith
  set x := ((s : Set.Icc (-T) T) : ℝ) with hx
  have hxT : |x| ≤ T := abs_le.2 ⟨(s : Set.Icc (-T) T).2.1, (s : Set.Icc (-T) T).2.2⟩
  have hn1 : (⌊x / ε ^ 2⌋ : ℝ) ≤ x / ε ^ 2 := Int.floor_le _
  have hn2 : x / ε ^ 2 < ⌊x / ε ^ 2⌋ + 1 := Int.lt_floor_add_one _
  have hnε1 : (⌊x / ε ^ 2⌋ : ℝ) * ε ^ 2 ≤ x := by rwa [le_div_iff₀ he2] at hn1
  have hnε2 : x < (⌊x / ε ^ 2⌋ + 1) * ε ^ 2 := by rwa [div_lt_iff₀ he2] at hn2
  have hjn : jt I ε m s * (m : ℤ) ≤ ⌊x / ε ^ 2⌋ ∧ ⌊x / ε ^ 2⌋ < (jt I ε m s + 1) * m := by
    have hmz : (0 : ℤ) < m := by exact_mod_cast hmpos
    have h1 := Int.emod_def ⌊x / ε ^ 2⌋ m
    have h2 := Int.emod_nonneg ⌊x / ε ^ 2⌋ hmz.ne'
    have h3 := Int.emod_lt_of_pos ⌊x / ε ^ 2⌋ hmz
    have : jt I ε m s = ⌊x / ε ^ 2⌋ / m := rfl
    rw [this]
    constructor <;> nlinarith
  have hJ1 : (jt I ε m s : ℝ) * m ≤ ⌊x / ε ^ 2⌋ := by exact_mod_cast hjn.1
  have hJ2 : (⌊x / ε ^ 2⌋ : ℝ) < (jt I ε m s + 1) * m := by exact_mod_cast hjn.2
  set J := (jt I ε m s : ℝ) with hJ
  have hA : J * (ε ^ 2 * m) ≤ x := by
    have := mul_le_mul_of_nonneg_right hJ1 he2.le
    nlinarith
  have hB : x - ε ^ 2 < (J + 1) * (ε ^ 2 * m) := by
    have := mul_lt_mul_of_pos_right hJ2 he2
    nlinarith
  have hKh : T + 1 + h / 2 ≤ (K : ℝ) * (h / 2) := by
    have := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ h / 2)
    have e : (2 * (T + 1) / h + 1) * (h / 2) = T + 1 + h / 2 := by
      field_simp
    linarith
  have hK1 : (1 : ℝ) ≤ K := by
    have : 0 ≤ 2 * (T + 1) / h := by positivity
    linarith
  have hJK1 : J ≤ K := by
    by_contra hc
    push_neg at hc
    have hJpos : 0 < J := lt_of_le_of_lt hK0 hc
    have h1 : J * (h / 2) < J * (ε ^ 2 * m) := mul_lt_mul_of_pos_left (by linarith) hJpos
    have h3 : (K : ℝ) * (h / 2) < J * (h / 2) := mul_lt_mul_of_pos_right hc (by linarith)
    have := le_abs_self x
    linarith
  have hJK2 : -(K : ℝ) ≤ J := by
    by_contra hc
    push_neg at hc
    have hJneg : J + 1 < 0 := by linarith
    have h1 : (J + 1) * (ε ^ 2 * m) < (J + 1) * (h / 2) :=
      mul_lt_mul_of_neg_left (by linarith) hJneg
    have h3 : (J + 1) * (h / 2) < (-(K : ℝ) + 1) * (h / 2) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have := neg_abs_le x
    nlinarith
  have habsJ : |J| ≤ K := abs_le.2 ⟨hJK2, hJK1⟩
  have hdiff : |J * (h - ε ^ 2 * m)| ≤ K * ε ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ h - ε ^ 2 * m)]
    exact mul_le_mul habsJ (by linarith) (by linarith) hK0
  have hd1 := (abs_le.1 hdiff).1
  have hd2 := (abs_le.1 hdiff).2
  have hup : h * J - x ≤ 2 * h := by nlinarith
  have hlo : -(2 * h) ≤ h * J - x := by nlinarith
  rw [hJ] at hJK1 hJK2
  refine ⟨⟨by exact_mod_cast hJK2, by exact_mod_cast hJK1⟩, abs_le.2 ⟨hlo, hup⟩⟩

/-- The constant of the main estimate. -/
def Cst (M₁ M₂ M₃ α : ℝ) : ℝ :=
  Th I L + Th I L * M₁ + 1 + (4 * T + 8) * (4 * Th I L ^ 3 * M₃ + Th I L ^ 4 * M₂ ^ 2 / 4) +
    Real.exp (|Vt I L α| / 2) / 2 * (1 + 8 * Wt I L α)

set_option maxHeartbeats 800000 in
/-- **Main estimate** for a fixed mesh `h` (T1.7, before `k → ∞`). -/
theorem fixed_h_bound {M₁ M₂ M₃ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂) (hM₃0 : 0 ≤ M₃)
    (hM₁ : ∀ (a : ℤ) (r : ℕ), ∫ X, ‖Aint X (a + r) - Aint X a‖ ∂(mu p) ≤ M₁ * Real.sqrt r)
    (hM₂ : ∀ m : ℕ, ∫ X, ‖Gw p (window X 1 m)‖ ^ 2 ∂(mu p) ≤ M₂ * Real.sqrt m ^ 2)
    (hM₃ : ∀ m : ℕ, ∫ X, ‖Gw p (window X 1 m)‖ ^ 3 ∂(mu p) ≤ M₃ * Real.sqrt m ^ 3)
    {h ε : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hε : 0 < ε) (K : ℕ)
    (hK : (K : ℝ) * h ≤ 2 * T + 4) (m : ℕ) (hm1 : 1 ≤ m) (hεm : ε ^ 2 * m ≤ h)
    (hεh : ε ≤ Real.sqrt h)
    (hjK : ∀ s : I, -(K : ℤ) ≤ jt I ε m s ∧ jt I ε m s ≤ K)
    (hjs : ∀ s : I, |h * (jt I ε m s : ℝ) - ((s : Set.Icc (-T) T) : ℝ)| ≤ 2 * h)
    (hE3 : ε * (2 * K * Th I L * errG p m) ≤ Real.sqrt h)
    (hvar : 2 * K * Th I L ^ 2 * (|ε ^ 2 * ∫ X, (Gw p (window X 1 m)).1 ^ 2 ∂(mu p) -
      h * alpha p| + |ε ^ 2 * m - h|) ≤ Real.sqrt h) :
    ‖charFunDual ((mu p).map (fun X => resI I (rescaledPath X ε T))) L - gaussCF (alpha p) I L‖ ≤
      Cst I L M₁ M₂ M₃ (alpha p) * Real.sqrt h := by
  set S := Finset.Ico (-(K : ℤ)) K with hS
  set c := cco I L ε m with hc
  set Θ := Th I L with hΘ
  have hΘ0 : 0 ≤ Θ := Th_nonneg I L
  set vG := ∫ X, (Gw p (window X 1 m)).1 ^ 2 ∂(mu p) with hvG
  have hcard : (S.card : ℝ) = 2 * K := by
    rw [hS, Int.card_Ico, show ((K : ℤ) - -(K : ℤ)).toNat = 2 * K by omega]; push_cast; ring
  have hsh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
  have hsh0 : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hs1 : Real.sqrt h ≤ 1 := by
    have := Real.sqrt_le_sqrt hh1; rwa [Real.sqrt_one] at this
  have hhs : h ≤ Real.sqrt h := by nlinarith
  have hsm : ε * Real.sqrt m ≤ Real.sqrt h := by
    have : Real.sqrt (ε ^ 2 * m) ≤ Real.sqrt h := Real.sqrt_le_sqrt hεm
    rwa [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le] at this
  have hsm0 : 0 ≤ ε * Real.sqrt m := by positivity
  -- (A) the `L¹` reduction
  have hA := step_approx p I L hM₁ hM₁0 hε m hm1 K hjK
  have hA' : ε * Θ + ε * (Θ * (M₁ * Real.sqrt m)) + ε * (2 * K * Θ * errG p m) ≤
      (Θ + Θ * M₁ + 1) * Real.sqrt h := by
    have h1 : ε * Θ ≤ Real.sqrt h * Θ := mul_le_mul_of_nonneg_right hεh hΘ0
    have h2 : Θ * M₁ * (ε * Real.sqrt m) ≤ Θ * M₁ * Real.sqrt h :=
      mul_le_mul_of_nonneg_left hsm (by positivity)
    have e : ε * (Θ * (M₁ * Real.sqrt m)) = Θ * M₁ * (ε * Real.sqrt m) := by ring
    nlinarith
  -- (B) factorisation
  have hB : ∫ X, Complex.exp ((U3 p I L ε m K X : ℂ) * Complex.I) ∂(mu p) =
      ∏ i ∈ S, charFun ((mu p).map (fun X => ip (c i) (Gw p (window X 1 m)))) ε :=
    integral_cexp_blocks p m S ε c
  -- (C) Taylor
  have hC := prod_factor_bound p hM₂ hM₃ m S c ε Θ (fun i _ => n1_cco_le I L ε m i)
  have hC' : (S.card : ℝ) * (4 * |ε| ^ 3 * (Θ ^ 3 * (M₃ * Real.sqrt m ^ 3)) +
        (ε ^ 2 * (Θ ^ 2 * (M₂ * Real.sqrt m ^ 2)) / 2) ^ 2) ≤
      (4 * T + 8) * (4 * Θ ^ 3 * M₃ + Θ ^ 4 * M₂ ^ 2 / 4) * Real.sqrt h := by
    rw [hcard, abs_of_pos hε]
    set y := ε * Real.sqrt m with hy
    have ey : 4 * ε ^ 3 * (Θ ^ 3 * (M₃ * Real.sqrt m ^ 3)) +
        (ε ^ 2 * (Θ ^ 2 * (M₂ * Real.sqrt m ^ 2)) / 2) ^ 2 =
        4 * Θ ^ 3 * M₃ * y ^ 3 + Θ ^ 4 * M₂ ^ 2 / 4 * y ^ 4 := by rw [hy]; ring
    rw [ey]
    have hy3 : y ^ 3 ≤ h * Real.sqrt h := by
      have := pow_le_pow_left₀ hsm0 hsm 3
      calc y ^ 3 ≤ Real.sqrt h ^ 3 := this
        _ = (Real.sqrt h * Real.sqrt h) * Real.sqrt h := by ring
        _ = h * Real.sqrt h := by rw [hsh]
    have hy4 : y ^ 4 ≤ h * Real.sqrt h := by
      have := pow_le_pow_left₀ hsm0 hsm 4
      calc y ^ 4 ≤ Real.sqrt h ^ 4 := this
        _ = (Real.sqrt h * Real.sqrt h) * (Real.sqrt h * Real.sqrt h) := by ring
        _ = h * h := by rw [hsh]
        _ ≤ h * Real.sqrt h := mul_le_mul_of_nonneg_left hhs hh.le
    have hc1 : 0 ≤ 4 * Θ ^ 3 * M₃ := by positivity
    have hc2 : 0 ≤ Θ ^ 4 * M₂ ^ 2 / 4 := by positivity
    have hsum : 4 * Θ ^ 3 * M₃ * y ^ 3 + Θ ^ 4 * M₂ ^ 2 / 4 * y ^ 4 ≤
        (4 * Θ ^ 3 * M₃ + Θ ^ 4 * M₂ ^ 2 / 4) * (h * Real.sqrt h) := by
      have := mul_le_mul_of_nonneg_left hy3 hc1
      have := mul_le_mul_of_nonneg_left hy4 hc2
      nlinarith
    have hKh : 2 * (K : ℝ) * h ≤ 4 * T + 8 := by linarith
    have hpos : 0 ≤ (4 * Θ ^ 3 * M₃ + Θ ^ 4 * M₂ ^ 2 / 4) * Real.sqrt h := by positivity
    calc 2 * (K : ℝ) * (4 * Θ ^ 3 * M₃ * y ^ 3 + Θ ^ 4 * M₂ ^ 2 / 4 * y ^ 4)
        ≤ 2 * K * ((4 * Θ ^ 3 * M₃ + Θ ^ 4 * M₂ ^ 2 / 4) * (h * Real.sqrt h)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2 * K * h) * ((4 * Θ ^ 3 * M₃ + Θ ^ 4 * M₂ ^ 2 / 4) * Real.sqrt h) := by ring
      _ ≤ (4 * T + 8) * ((4 * Θ ^ 3 * M₃ + Θ ^ 4 * M₂ ^ 2 / 4) * Real.sqrt h) :=
          mul_le_mul_of_nonneg_right hKh hpos
      _ = _ := by ring
  -- (D) the variance
  set x := ∑ i ∈ S, ε ^ 2 * ∫ X, ip (c i) (Gw p (window X 1 m)) ^ 2 ∂(mu p) with hx
  have hx0 : 0 ≤ x := Finset.sum_nonneg fun i _ =>
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hsum2 : ∑ i ∈ S, ε ^ 2 * (∫ X, ip (c i) (Gw p (window X 1 m)) ^ 2 ∂(mu p)) / 2 = x / 2 := by
    rw [hx, Finset.sum_div]
  set Vh := h * ∑ i ∈ S, (alpha p * (c i).1 ^ 2 + (c i).2 ^ 2) with hVh
  have hxVh : |x - Vh| ≤ Real.sqrt h := by
    have e : x - Vh = ∑ i ∈ S, ((c i).1 ^ 2 * (ε ^ 2 * vG - h * alpha p) +
        (c i).2 ^ 2 * (ε ^ 2 * m - h)) := by
      rw [hx, hVh, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_ip_sq]; ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ S, |(c i).1 ^ 2 * (ε ^ 2 * vG - h * alpha p) + (c i).2 ^ 2 * (ε ^ 2 * m - h)|
        ≤ ∑ _i ∈ S, Θ ^ 2 * (|ε ^ 2 * vG - h * alpha p| + |ε ^ 2 * m - h|) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := (sq_fst_le_n1 (c i)).trans
            (pow_le_pow_left₀ (n1_nonneg _) (n1_cco_le I L ε m i) 2)
          have h2 := (sq_snd_le_n1 (c i)).trans
            (pow_le_pow_left₀ (n1_nonneg _) (n1_cco_le I L ε m i) 2)
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (c i).1),
            abs_of_nonneg (sq_nonneg (c i).2)]
          have ha := abs_nonneg (ε ^ 2 * vG - h * alpha p)
          have hb := abs_nonneg (ε ^ 2 * (m : ℝ) - h)
          nlinarith
      _ = 2 * K * Θ ^ 2 * (|ε ^ 2 * vG - h * alpha p| + |ε ^ 2 * m - h|) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ Real.sqrt h := hvar
  have hVhVt : |Vh - Vt I L (alpha p)| ≤ 8 * h * Wt I L (alpha p) := by
    rw [hVh, hS, hc, Vh_identity I L ε m K hjK h (alpha p) hh.le]
    exact Vh_sub_Vt_le I L ε m h (alpha p) hjs
  have hW0 := Wt_nonneg I L (alpha p)
  have hD : ‖((Real.exp (-(∑ i ∈ S, ε ^ 2 * (∫ X, ip (c i) (Gw p (window X 1 m)) ^ 2 ∂(mu p)) /
      2)) : ℝ) : ℂ) - gaussCF (alpha p) I L‖ ≤
      Real.exp (|Vt I L (alpha p)| / 2) / 2 * (1 + 8 * Wt I L (alpha p)) * Real.sqrt h := by
    rw [gaussCF_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hsum2]
    have hB1 : -(x / 2) ≤ |Vt I L (alpha p)| / 2 := by
      have := abs_nonneg (Vt I L (alpha p)); linarith
    have hB2 : -((1 / 2 : ℝ) * Vt I L (alpha p)) ≤ |Vt I L (alpha p)| / 2 := by
      have := neg_abs_le (Vt I L (alpha p)); linarith
    refine (abs_exp_sub_exp_le hB1 hB2).trans ?_
    have h7 : |-(x / 2) - -((1 / 2 : ℝ) * Vt I L (alpha p))| ≤
        (Real.sqrt h + 8 * h * Wt I L (alpha p)) / 2 := by
      rw [show -(x / 2) - -((1 / 2 : ℝ) * Vt I L (alpha p)) =
        -((x - Vh) + (Vh - Vt I L (alpha p))) / 2 by ring, abs_div, abs_neg, abs_two]
      exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hxVh hVhVt))
        two_pos.le
    have h8 : 8 * h * Wt I L (alpha p) ≤ 8 * Wt I L (alpha p) * Real.sqrt h := by
      have := mul_le_mul_of_nonneg_left hhs (by positivity : (0 : ℝ) ≤ 8 * Wt I L (alpha p))
      linarith
    have hE0 := Real.exp_pos (|Vt I L (alpha p)| / 2)
    calc Real.exp (|Vt I L (alpha p)| / 2) * |-(x / 2) - -((1 / 2 : ℝ) * Vt I L (alpha p))|
        ≤ Real.exp (|Vt I L (alpha p)| / 2) * ((Real.sqrt h + 8 * h * Wt I L (alpha p)) / 2) :=
          mul_le_mul_of_nonneg_left h7 hE0.le
      _ ≤ Real.exp (|Vt I L (alpha p)| / 2) *
          ((Real.sqrt h + 8 * Wt I L (alpha p) * Real.sqrt h) / 2) := by gcongr
      _ = _ := by ring
  -- assembly
  set Φ := charFunDual ((mu p).map (fun X => resI I (rescaledPath X ε T))) L
  set E3 := ∫ X, Complex.exp ((U3 p I L ε m K X : ℂ) * Complex.I) ∂(mu p)
  set Ex : ℂ := ((Real.exp (-(∑ i ∈ S, ε ^ 2 * (∫ X, ip (c i) (Gw p (window X 1 m)) ^ 2 ∂(mu p)) /
      2)) : ℝ) : ℂ)
  have hC2 : ‖E3 - Ex‖ ≤ (4 * T + 8) * (4 * Θ ^ 3 * M₃ + Θ ^ 4 * M₂ ^ 2 / 4) * Real.sqrt h := by
    rw [hB]; exact hC.trans hC'
  calc ‖Φ - gaussCF (alpha p) I L‖ ≤ ‖Φ - E3‖ + ‖E3 - gaussCF (alpha p) I L‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖Φ - E3‖ + (‖E3 - Ex‖ + ‖Ex - gaussCF (alpha p) I L‖) := by
        gcongr; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (Θ + Θ * M₁ + 1) * Real.sqrt h +
        ((4 * T + 8) * (4 * Θ ^ 3 * M₃ + Θ ^ 4 * M₂ ^ 2 / 4) * Real.sqrt h +
          Real.exp (|Vt I L (alpha p)| / 2) / 2 * (1 + 8 * Wt I L (alpha p)) * Real.sqrt h) :=
        add_le_add (hA.trans hA') (add_le_add hC2 hD)
    _ = _ := by simp only [Cst, hΘ]; ring

end main2

/-! ## 7. Letting `ε → 0`, then the mesh `h → 0` -/

section final

variable {T : ℝ} (I : Finset (Set.Icc (-T) T)) (L : StrongDual ℝ (I → ℝ × ℝ))

lemma tendsto_sq_nhdsGT : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact pow_pos (Set.mem_Ioi.1 hε) 2

set_option maxHeartbeats 800000 in
theorem eventually_bound (hT : 0 < T) (hL1 : L1Stmt p) (hL12 : L12Stmt p)
    (hEF : chi p = 2 → Tendsto (fun n : ℕ => (∫ X, (numF X 1 n : ℝ) ∂(mu p)) / Real.sqrt n)
      atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖charFunDual ((mu p).map (fun X => resI I (rescaledPath X ε T))) L -
        gaussCF (alpha p) I L‖ ≤ C * Real.sqrt h := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := increment_L1 p hL12
  obtain ⟨M₂, hM₂0, hM₂⟩ := Gw_moment p hL12 2 (by norm_num)
  obtain ⟨M₃, hM₃0, hM₃⟩ := Gw_moment p hL12 3 (by norm_num)
  refine ⟨Cst I L M₁ M₂ M₃ (alpha p), fun h hh hh1 => ?_⟩
  set K : ℕ := ⌈2 * (T + 1) / h⌉₊ + 1 with hKdef
  have hK1 : 2 * (T + 1) / h + 1 ≤ K := by
    rw [hKdef]; push_cast; linarith [Nat.le_ceil (2 * (T + 1) / h)]
  have hK2 : (K : ℝ) * h ≤ 2 * T + 4 := by
    have h1 : (K : ℝ) < 2 * (T + 1) / h + 2 := by
      rw [hKdef]; push_cast
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * (T + 1) / h)]
    have h2 : (K : ℝ) * h < (2 * (T + 1) / h + 2) * h := mul_lt_mul_of_pos_right h1 hh
    have e : (2 * (T + 1) / h + 2) * h = 2 * (T + 1) + 2 * h := by
      field_simp
    linarith
  set Θ := Th I L with hΘ
  have hΘ0 : 0 ≤ Θ := Th_nonneg I L
  set mf : ℝ → ℕ := fun ε => ⌊h / ε ^ 2⌋₊ with hmf
  have hdiv : Tendsto (fun ε : ℝ => h / ε ^ 2) (𝓝[>] 0) atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp tendsto_sq_nhdsGT).const_mul_atTop hh
    refine this.congr fun ε => ?_
    simp [div_eq_mul_inv]
  have hmt : Tendsto mf (𝓝[>] 0) atTop := tendsto_nat_floor_atTop.comp hdiv
  have hsq0 : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝 0) :=
    tendsto_sq_nhdsGT.mono_right nhdsWithin_le_nhds
  have hεm_t : Tendsto (fun ε : ℝ => ε ^ 2 * (mf ε : ℝ)) (𝓝[>] 0) (𝓝 h) := by
    have hlo : Tendsto (fun ε : ℝ => h - ε ^ 2) (𝓝[>] 0) (𝓝 h) := by
      simpa using (tendsto_const_nhds (x := h)).sub hsq0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have he : 0 < ε ^ 2 := pow_pos hε 2
      have := Nat.lt_floor_add_one (h / ε ^ 2)
      rw [div_lt_iff₀ he] at this
      simp only [hmf]; nlinarith
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have he : 0 < ε ^ 2 := pow_pos hε 2
      have := Nat.floor_le (div_nonneg hh.le he.le) (a := h / ε ^ 2)
      rw [le_div_iff₀ he] at this
      simp only [hmf]; linarith
  have hE := (tendsto_errG p hL1 hEF).comp hmt
  have hVG := (tendsto_varG p hL1 hL12 hEF).comp hmt
  have hprod := hεm_t.mul hVG
  have hvar_t : Tendsto (fun ε : ℝ =>
      |ε ^ 2 * (mf ε : ℝ) * ((∫ X, (Gw p (window X 1 (mf ε))).1 ^ 2 ∂(mu p)) / (mf ε : ℝ)) -
        h * alpha p| + |ε ^ 2 * (mf ε : ℝ) - h|) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (hprod.sub (tendsto_const_nhds (x := h * alpha p))).abs
    have h2 := (hεm_t.sub (tendsto_const_nhds (x := h))).abs
    have := h1.add h2
    rw [sub_self, sub_self, abs_zero, add_zero] at this
    exact this
  set δ := min (min (Real.sqrt h) 1) (Real.sqrt (h / (2 * (K + 2)))) with hδ
  have hδ0 : 0 < δ :=
    lt_min (lt_min (Real.sqrt_pos.2 hh) one_pos) (Real.sqrt_pos.2 (by positivity))
  have ev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 δ := Ioo_mem_nhdsGT hδ0
  have ev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      errG p (mf ε) / Real.sqrt (mf ε) < 1 / (2 * K * Θ + 1) :=
    hE.eventually (gt_mem_nhds (by positivity))
  have ev3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |ε ^ 2 * (mf ε : ℝ) * ((∫ X, (Gw p (window X 1 (mf ε))).1 ^ 2 ∂(mu p)) / (mf ε : ℝ)) -
        h * alpha p| + |ε ^ 2 * (mf ε : ℝ) - h| < Real.sqrt h / (2 * K * Θ ^ 2 + 1) :=
    hvar_t.eventually (gt_mem_nhds (by positivity))
  have ev4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 ≤ mf ε := hmt.eventually (eventually_ge_atTop 1)
  filter_upwards [ev1, ev2, ev3, ev4] with ε hεI h2 h3 h4
  obtain ⟨hε0, hεδ⟩ := hεI
  have hεsq : ε ≤ Real.sqrt h := hεδ.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε1 : ε ≤ 1 := hεδ.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε2 : ε ^ 2 * (K + 2) ≤ h / 2 := by
    have h5 : ε ≤ Real.sqrt (h / (2 * (K + 2))) := hεδ.le.trans (min_le_right _ _)
    have h6 : ε ^ 2 ≤ h / (2 * (K + 2)) := by
      have := pow_le_pow_left₀ hε0.le h5 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [le_div_iff₀ (by positivity)] at h6
    nlinarith
  have he : 0 < ε ^ 2 := pow_pos hε0 2
  have hεm : ε ^ 2 * (mf ε : ℝ) ≤ h := by
    have := Nat.floor_le (div_nonneg hh.le he.le) (a := h / ε ^ 2)
    rw [le_div_iff₀ he] at this
    simp only [hmf]; linarith
  have hm0 : (0 : ℝ) < mf ε := by exact_mod_cast h4
  have hsm : 0 < Real.sqrt (mf ε) := Real.sqrt_pos.2 hm0
  have hsmh : ε * Real.sqrt (mf ε) ≤ Real.sqrt h := by
    have : Real.sqrt (ε ^ 2 * mf ε) ≤ Real.sqrt h := Real.sqrt_le_sqrt hεm
    rwa [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε0.le] at this
  have hjb := fun s => jt_bounds I hT hh hε0 K hK1 hε2 hε1 s
  refine fixed_h_bound p I L hM₁0 hM₂0 hM₃0 hM₁ hM₂ hM₃ hh hh1 hε0 K hK2 (mf ε) h4 hεm hεsq
    (fun s => (hjb s).1) (fun s => (hjb s).2) ?_ ?_
  · -- the block error term
    set q := errG p (mf ε) / Real.sqrt (mf ε) with hq
    have hq0 : 0 ≤ q := div_nonneg (integral_nonneg fun _ => norm_nonneg _) hsm.le
    have e : ε * (2 * K * Θ * errG p (mf ε)) = (2 * K * Θ * q) * (ε * Real.sqrt (mf ε)) := by
      rw [hq]; field_simp
    rw [e]
    have hKq : 2 * K * Θ * q ≤ 1 := by
      rw [lt_div_iff₀ (by positivity)] at h2
      nlinarith
    have hKq0 : 0 ≤ 2 * K * Θ * q := by positivity
    calc (2 * K * Θ * q) * (ε * Real.sqrt (mf ε)) ≤ 1 * Real.sqrt h :=
          mul_le_mul hKq hsmh (by positivity) zero_le_one
      _ = Real.sqrt h := one_mul _
  · -- the variance term
    have e : ε ^ 2 * (mf ε : ℝ) * ((∫ X, (Gw p (window X 1 (mf ε))).1 ^ 2 ∂(mu p)) / (mf ε : ℝ)) =
        ε ^ 2 * ∫ X, (Gw p (window X 1 (mf ε))).1 ^ 2 ∂(mu p) := by
      field_simp
    rw [e] at h3
    have hpos : 0 < 2 * K * Θ ^ 2 + 1 := by positivity
    have h3' := h3.le
    rw [le_div_iff₀ hpos] at h3'
    have hnn : 0 ≤ |ε ^ 2 * ∫ X, (Gw p (window X 1 (mf ε))).1 ^ 2 ∂(mu p) - h * alpha p| +
        |ε ^ 2 * (mf ε : ℝ) - h| := by positivity
    nlinarith

end final

end Sheffield.Proved.BM

namespace Sheffield.Proved.BM

/-- **T1.4-T1.7** (`BM.T1_charFun_walk`, verbatim statement): fdd convergence of the walk in
characteristic-function form, from L1, L12 and step (2) (`hEF`). -/
theorem T1_charFun_walk_proved (p : unitInterval) (T : ℝ) (hT : 0 < T)
    (hL1 : L1Stmt p) (hL12 : L12Stmt p)
    (hEF : chi p = 2 → Tendsto (fun n : ℕ => (∫ X, (numF X 1 n : ℝ) ∂(mu p)) / Real.sqrt n)
      atTop (𝓝 0))
    (I : Finset (Set.Icc (-T) T)) (L : StrongDual ℝ (I → ℝ × ℝ)) :
    Tendsto (fun ε => charFunDual ((mu p).map (fun X => resI I (rescaledPath X ε T))) L)
      (𝓝[>] 0) (𝓝 (gaussCF (alpha p) I L)) := by
  obtain ⟨C, hC⟩ := eventually_bound p I L hT hL1 hL12 hEF
  rw [Metric.tendsto_nhds]
  intro η hη
  set C' := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hC'0 : 0 < C' := by linarith
  set h := min 1 ((η / (2 * C')) ^ 2) with hhdef
  have hh : 0 < h := lt_min one_pos (by positivity)
  have hh1 : h ≤ 1 := min_le_left _ _
  have hsh : Real.sqrt h ≤ η / (2 * C') := by
    rw [Real.sqrt_le_left (by positivity)]
    exact min_le_right _ _
  filter_upwards [hC h hh hh1] with ε hε
  rw [dist_eq_norm]
  have hs0 := Real.sqrt_nonneg h
  calc _ ≤ C * Real.sqrt h := hε
    _ ≤ C' * Real.sqrt h := mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
    _ ≤ C' * (η / (2 * C')) := mul_le_mul_of_nonneg_left hsh hC'0.le
    _ = η / 2 := by first | (field_simp; done) | (field_simp; ring)
    _ < η := by linarith

end Sheffield.Proved.BM

