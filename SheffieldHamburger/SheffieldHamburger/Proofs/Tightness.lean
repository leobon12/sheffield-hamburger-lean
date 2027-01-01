/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Defs
import SheffieldHamburger.Proofs.L14
import SheffieldHamburger.Proofs.VarianceChain

/-!
# L16 `distightness`

Proof of `distightness` (L16) following the elementary route of
`hard_plans.md`, §0 S1 and §1 (L16.1-L16.7). The hypothesis `χ ≠ 2` is not used.

* **S1** (killed walk moments). With `S_j = Var.Sw j`, `Z_n = 1 - S_n`, `𝔄_n = {S_j ≤ 0, j ≤ n}`:
  `E[Z_n 1_𝔄] = 1`, `E[Z_n² 1_𝔄] = 1 + Σ_{j<n} μ(𝔄_j)`, `E[Z_n³ 1_𝔄] = 1 + 3n`; hence
  `Σ_{j<n} μ(𝔄_j) ≤ 2√n`, `μ(𝔄_n) ≤ 2/√n` and `E[Z_n 1_𝔄 1{Z_n > x}] ≤ (1+3n)/x²`.
  (Cauchy-Schwarz is replaced by the pointwise AM-GM `z² ≤ (a z + z³/a)/2`.)
* **L16.1, L16.7**: `tailD n ≤ 2η + M √n q_n + 4/M²`.
* **L16.2-L16.6**: windows `[k-n, k-1]` with no burgers are record times; second moment of the
  number of records `≤ 8n`; L14 controls the bad event; hence `√n q_n → 0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield.Proved.Tight
open Sheffield Sheffield.Proved Sheffield.Proved.Var

/-! ## S1: moments of the simple random walk killed at `0` -/

/-- `𝔄_n = {S_j ≤ 0 for all j ≤ n}`. -/
def Ak (n : ℕ) (X : Seq) : Prop := ∀ j ≤ n, Sw j X ≤ 0

/-- `Z_n = 1 - S_n`. -/
def Zr (n : ℕ) (X : Seq) : ℝ := 1 - (Sw n X : ℝ)

open scoped Classical in
/-- `1_{𝔄_n}`. -/
def ind (n : ℕ) (X : Seq) : ℝ := if Ak n X then 1 else 0

/-- `μ(𝔄_n)`. -/
def Pk (p : unitInterval) (n : ℕ) : ℝ := (mu p).real {X | Ak n X}

/-- `E[Z_n^k 1_{𝔄_n}]`. -/
def mom (p : unitInterval) (k n : ℕ) : ℝ := ∫ X, Zr n X ^ k * ind n X ∂(mu p)

lemma Ak_dep (n : ℕ) : DepPast n (Ak n) := by
  intro X X' hX
  unfold Ak
  exact propext (forall_congr' fun j => forall_congr' fun hj => by
    rw [(Sw_dep j).mono hj X X' hX])

lemma Zr_dep (n : ℕ) : DepPast n (Zr n) := (Sw_dep n).comp (fun z : ℤ => 1 - (z : ℝ))

lemma ind_dep (n : ℕ) : DepPast n (ind n) := by
  classical
  exact ite_dep (Ak_dep n)

lemma mom_dep (k n : ℕ) : DepPast n (fun X => Zr n X ^ k * ind n X) :=
  DepPast.comp₂ (Zr_dep n) (ind_dep n) (fun a b => a ^ k * b)

lemma measurableSet_Ak (n : ℕ) : MeasurableSet {X | Ak n X} := (Ak_dep n).measurableSet

lemma Ak_zero (X : Seq) : Ak 0 X := fun j hj => by
  rw [show j = 0 by omega, Sw_zero]

lemma Ak_succ (n : ℕ) (X : Seq) : Ak (n + 1) X ↔ Ak n X ∧ Sw (n + 1) X ≤ 0 := by
  constructor
  · intro h; exact ⟨fun j hj => h j (by omega), h _ le_rfl⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_or_eq_of_le hj with h | h
    · exact h1 j (by omega)
    · rw [h]; exact h2

lemma Ak_mono {n m : ℕ} (h : n ≤ m) {X : Seq} (hX : Ak m X) : Ak n X :=
  fun j hj => hX j (hj.trans h)

lemma Zr_succ (n : ℕ) (X : Seq) : Zr (n + 1) X = Zr n X - (xi n X : ℝ) := by
  simp only [Zr, Sw_succ]; push_cast; ring

lemma one_le_Zr {n : ℕ} {X : Seq} (h : Ak n X) : 1 ≤ Zr n X := by
  have h1 := h n le_rfl
  have h2 : (Sw n X : ℝ) ≤ 0 := by exact_mod_cast h1
  simp only [Zr]; linarith

lemma ind_cases (n : ℕ) (X : Seq) : ind n X = 0 ∨ (ind n X = 1 ∧ 1 ≤ Zr n X) := by
  classical
  unfold ind
  by_cases h : Ak n X
  · rw [if_pos h]; exact Or.inr ⟨rfl, one_le_Zr h⟩
  · rw [if_neg h]; exact Or.inl rfl

lemma xi_sq (n : ℕ) (X : Seq) : (xi n X : ℝ) ^ 2 = 1 := by
  rcases xi_cases n X with h | h <;> simp [h]

lemma pow_mul_ind_succ (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (X : Seq) :
    Zr (n + 1) X ^ k * ind (n + 1) X = Zr (n + 1) X ^ k * ind n X := by
  classical
  unfold ind
  by_cases h1 : Ak (n + 1) X
  · rw [if_pos h1, if_pos (Ak_mono (Nat.le_succ n) h1)]
  · rw [if_neg h1]
    by_cases h0 : Ak n X
    · rw [if_pos h0]
      have hS : ¬ Sw (n + 1) X ≤ 0 := fun h => h1 ((Ak_succ n X).2 ⟨h0, h⟩)
      have hn := h0 n le_rfl
      have hS1 : Sw (n + 1) X = 1 := by
        rw [Sw_succ] at hS ⊢
        rcases xi_cases n X with h | h <;> rw [h] at hS ⊢ <;> omega
      have hz : Zr (n + 1) X = 0 := by simp [Zr, hS1]
      rw [hz, zero_pow (by omega)]; ring
    · rw [if_neg h0]

lemma integrable_mul_xi (p : unitInterval) {n : ℕ} {G : Seq → ℝ} (hG : DepPast n G) :
    Integrable (fun X => G X * (xi n X : ℝ)) (mu p) :=
  DepPast.integrable p (DepPast.comp₂ (hG.mono (Nat.le_succ n)) (xi_dep n)
    (fun a (b : ℤ) => a * (b : ℝ)))

lemma mom_succ (p : unitInterval) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    mom p k (n + 1) = ∫ X, (Zr n X - (xi n X : ℝ)) ^ k * ind n X ∂(mu p) := by
  unfold mom
  congr 1; funext X
  rw [pow_mul_ind_succ k hk, Zr_succ]

lemma integral_ind_eq (p : unitInterval) (n : ℕ) : ∫ X, ind n X ∂(mu p) = Pk p n := by
  classical
  exact integral_ind p (measurableSet_Ak n)

lemma mom_zero (p : unitInterval) (k : ℕ) : mom p k 0 = 1 := by
  classical
  unfold mom
  have : ∀ X, Zr 0 X ^ k * ind 0 X = 1 := fun X => by
    simp [Zr, ind, Sw_zero, if_pos (Ak_zero X)]
  simp_rw [this]; simp

lemma mom1_succ (p : unitInterval) (n : ℕ) : mom p 1 (n + 1) = mom p 1 n := by
  rw [mom_succ p 1 le_rfl]
  have e : ∀ X, (Zr n X - (xi n X : ℝ)) ^ 1 * ind n X =
      Zr n X ^ 1 * ind n X - ind n X * (xi n X : ℝ) := fun X => by ring
  simp_rw [e]
  rw [integral_sub (DepPast.integrable p (mom_dep 1 n)) (integrable_mul_xi p (ind_dep n)),
    integral_mul_xi p n (ind_dep n), sub_zero]
  rfl

lemma mom2_succ (p : unitInterval) (n : ℕ) : mom p 2 (n + 1) = mom p 2 n + Pk p n := by
  rw [mom_succ p 2 (by norm_num)]
  have e : ∀ X, (Zr n X - (xi n X : ℝ)) ^ 2 * ind n X =
      Zr n X ^ 2 * ind n X + ind n X - (2 * Zr n X * ind n X) * (xi n X : ℝ) := fun X => by
    linear_combination (ind n X) * xi_sq n X
  simp_rw [e]
  have hd : DepPast n (fun X => 2 * Zr n X * ind n X) :=
    DepPast.comp₂ (Zr_dep n) (ind_dep n) (fun a b => 2 * a * b)
  have hA : Integrable (fun X => Zr n X ^ 2 * ind n X + ind n X) (mu p) :=
    (DepPast.integrable p (mom_dep 2 n)).add (DepPast.integrable p (ind_dep n))
  rw [integral_sub hA (integrable_mul_xi p hd), integral_mul_xi p n hd, sub_zero,
    integral_add (DepPast.integrable p (mom_dep 2 n)) (DepPast.integrable p (ind_dep n)),
    integral_ind_eq]
  rfl

lemma mom3_succ (p : unitInterval) (n : ℕ) : mom p 3 (n + 1) = mom p 3 n + 3 * mom p 1 n := by
  rw [mom_succ p 3 (by norm_num)]
  have e : ∀ X, (Zr n X - (xi n X : ℝ)) ^ 3 * ind n X =
      Zr n X ^ 3 * ind n X + 3 * (Zr n X ^ 1 * ind n X) -
        ((3 * Zr n X ^ 2 + 1) * ind n X) * (xi n X : ℝ) := fun X => by
    linear_combination (3 * Zr n X - (xi n X : ℝ)) * (ind n X) * xi_sq n X
  simp_rw [e]
  have hd : DepPast n (fun X => (3 * Zr n X ^ 2 + 1) * ind n X) :=
    DepPast.comp₂ (Zr_dep n) (ind_dep n) (fun a b => (3 * a ^ 2 + 1) * b)
  have hA : Integrable (fun X => Zr n X ^ 3 * ind n X + 3 * (Zr n X ^ 1 * ind n X)) (mu p) :=
    (DepPast.integrable p (mom_dep 3 n)).add ((DepPast.integrable p (mom_dep 1 n)).const_mul 3)
  rw [integral_sub hA (integrable_mul_xi p hd), integral_mul_xi p n hd, sub_zero,
    integral_add (DepPast.integrable p (mom_dep 3 n))
      ((DepPast.integrable p (mom_dep 1 n)).const_mul 3), integral_const_mul]
  rfl

/-- **S1(a)**: `E[Z_n 1_{𝔄_n}] = 1`. -/
theorem S1a (p : unitInterval) (n : ℕ) : mom p 1 n = 1 := by
  induction n with
  | zero => exact mom_zero p 1
  | succ n ih => rw [mom1_succ, ih]

/-- **S1(b)**: `E[Z_n² 1_{𝔄_n}] = 1 + Σ_{j<n} μ(𝔄_j)`. -/
theorem S1b (p : unitInterval) (n : ℕ) :
    mom p 2 n = 1 + ∑ j ∈ Finset.range n, Pk p j := by
  induction n with
  | zero => simp [mom_zero]
  | succ n ih => rw [mom2_succ, ih, Finset.sum_range_succ]; ring

/-- **S1(c)**: `E[Z_n³ 1_{𝔄_n}] = 1 + 3n`. -/
theorem S1c (p : unitInterval) (n : ℕ) : mom p 3 n = 1 + 3 * n := by
  induction n with
  | zero => simp [mom_zero]
  | succ n ih => rw [mom3_succ, ih, S1a]; push_cast; ring

lemma Pk_nonneg (p : unitInterval) (n : ℕ) : 0 ≤ Pk p n := measureReal_nonneg

lemma Pk_anti (p : unitInterval) {n m : ℕ} (h : n ≤ m) : Pk p m ≤ Pk p n :=
  measureReal_mono (fun X hX => Ak_mono h hX)

lemma mom2_le (p : unitInterval) (n : ℕ) : mom p 2 n ≤ Real.sqrt (1 + 3 * n) := by
  set a := Real.sqrt (1 + 3 * n) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = 1 + 3 * n := Real.sq_sqrt (by positivity)
  have hpt : ∀ X, Zr n X ^ 2 * ind n X ≤
      (a * (Zr n X ^ 1 * ind n X) + (Zr n X ^ 3 * ind n X) / a) / 2 := by
    intro X
    rcases ind_cases n X with h | ⟨h, hz⟩
    · rw [h]; simp
    · rw [h]
      have key : (a * (Zr n X ^ 1 * 1) + (Zr n X ^ 3 * 1) / a) / 2 - Zr n X ^ 2 * 1 =
          Zr n X * (Zr n X - a) ^ 2 / (2 * a) := by
        field_simp; ring
      have : 0 ≤ Zr n X * (Zr n X - a) ^ 2 / (2 * a) := by
        apply div_nonneg _ (by positivity)
        exact mul_nonneg (by linarith) (sq_nonneg _)
      linarith
  have hI1 := DepPast.integrable p (mom_dep 1 n)
  have hI3 := DepPast.integrable p (mom_dep 3 n)
  calc mom p 2 n ≤ ∫ X, (a * (Zr n X ^ 1 * ind n X) + (Zr n X ^ 3 * ind n X) / a) / 2 ∂(mu p) :=
        integral_mono (DepPast.integrable p (mom_dep 2 n))
          (((hI1.const_mul a).add (hI3.div_const a)).div_const 2) hpt
    _ = (a * mom p 1 n + mom p 3 n / a) / 2 := by
        rw [integral_div, integral_add (hI1.const_mul a) (hI3.div_const a), integral_const_mul,
          integral_div]
        rfl
    _ = a := by
        rw [S1a, S1c, ← ha2]; field_simp; ring

lemma sqrt_bound (n : ℕ) : Real.sqrt (1 + 3 * n) ≤ 1 + 2 * Real.sqrt n := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have h0 := Real.sqrt_nonneg (n : ℝ)
  nlinarith

/-- `Σ_{j<n} μ(𝔄_j) ≤ 2√n`. -/
theorem sum_Pk_le (p : unitInterval) (n : ℕ) :
    ∑ j ∈ Finset.range n, Pk p j ≤ 2 * Real.sqrt n := by
  have := mom2_le p n
  rw [S1b] at this
  linarith [sqrt_bound n]

/-- **S1(d)**: `μ(𝔄_n) ≤ 2/√n` for `n ≥ 1`. -/
theorem S1d (p : unitInterval) (n : ℕ) (hn : 1 ≤ n) : Pk p n ≤ 2 / Real.sqrt n := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h1 : (n : ℝ) * Pk p n ≤ ∑ j ∈ Finset.range n, Pk p j := by
    have := Finset.card_nsmul_le_sum (Finset.range n) (Pk p) (Pk p n)
      (fun j hj => Pk_anti p (by simp at hj; omega))
    simpa using this
  have h2 := sum_Pk_le p n
  have hsq := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [le_div_iff₀ hs]
  have : Real.sqrt n * (Real.sqrt n * Pk p n) ≤ Real.sqrt n * 2 := by
    nlinarith [Pk_nonneg p n]
  nlinarith [Pk_nonneg p n]

open scoped Classical in
/-- **S1(e)**: `E[Z_n 1_{𝔄_n} 1{Z_n > x}] ≤ (1+3n)/x²` for `x > 0`. -/
theorem S1e (p : unitInterval) (n : ℕ) (x : ℝ) (hx : 0 < x) :
    ∫ X, Zr n X * ind n X * (if x < Zr n X then 1 else 0) ∂(mu p) ≤ (1 + 3 * n) / x ^ 2 := by
  have hd : DepPast n (fun X => Zr n X * ind n X * (if x < Zr n X then 1 else 0)) :=
    DepPast.comp₂ (Zr_dep n) (ind_dep n) (fun a b => a * b * (if x < a then 1 else 0))
  have hpt : ∀ X, Zr n X * ind n X * (if x < Zr n X then 1 else 0) ≤
      (Zr n X ^ 3 * ind n X) / x ^ 2 := by
    intro X
    rcases ind_cases n X with h | ⟨h, hz⟩
    · rw [h]; simp
    · rw [h]
      split_ifs with hxz
      · rw [le_div_iff₀ (by positivity)]
        have : x ^ 2 ≤ Zr n X ^ 2 := by nlinarith
        nlinarith
      · simp only [mul_zero, mul_one]; positivity
  calc _ ≤ ∫ X, (Zr n X ^ 3 * ind n X) / x ^ 2 ∂(mu p) :=
        integral_mono (DepPast.integrable p hd)
          ((DepPast.integrable p (mom_dep 3 n)).div_const _) hpt
    _ = (1 + 3 * n) / x ^ 2 := by rw [integral_div]; exact congrArg (· / x ^ 2) (S1c p n)

/-! ## L16.1 and L16.7: reduction to `√n q_n → 0` -/

lemma lt_J_Apre {X : Seq} {n : ℕ} (h : n < Jtime X) : Apre n X := by
  intro j hj1 hjn
  have := Nat.notMem_of_lt_sInf (lt_of_le_of_lt hjn h)
  simp only [Jset, Set.mem_setOf_eq, not_and, not_not] at this
  rw [← window_P]; exact this hj1

/-- **L16.1**: on `{J > n}`, `𝔄_n` holds, `|𝒟(-n,-1)| ≤ Z_n`, and `X(-n,-1)` has no burger. -/
theorem L16_1 {X : Seq} {n : ℕ} (h : n < Jtime X) :
    Ak n X ∧ |(disSeg X (-(n : ℤ)) (-1) : ℝ)| ≤ Zr n X ∧
      (window X (-(n : ℤ)) (-1)).burgers = [] := by
  have hA := lt_J_Apre h
  have hB : (window X (-(n : ℤ)) (-1)).burgers = [] := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [window_P]; rfl
    · rw [window_P]; exact hA n hn le_rfl
  refine ⟨fun j hj => Apre_Sw_nonpos (fun i h1 h2 => hA i h1 (h2.trans hj)), ?_, hB⟩
  have h1 := abs_disSeg_le X (-(n : ℤ)) (-1)
  have h2 := Sw_eq_reduce n X
  rw [← window_P, hB] at h2
  rw [length_eq, hB] at h1
  simp only [List.length_nil, Nat.cast_zero, add_zero, zero_sub, Nat.cast_add] at h1 h2
  have hZ : |disSeg X (-(n : ℤ)) (-1)| ≤ 1 - Sw n X := by linarith
  have : ((|disSeg X (-(n : ℤ)) (-1)| : ℤ) : ℝ) ≤ ((1 - Sw n X : ℤ) : ℝ) := by exact_mod_cast hZ
  simpa [Zr] using this

/-- The event of `q_n`: `{J > n, |𝒟(-n,-1)| > η√n}`. -/
def qset (η : ℝ) (n : ℕ) : Set Seq :=
  {X | n < Jtime X ∧ η * Real.sqrt n < |(disSeg X (-(n : ℤ)) (-1) : ℝ)|}

/-- `q_n = μ(J > n, |𝒟(-n,-1)| > η√n)`. -/
def q (p : unitInterval) (η : ℝ) (n : ℕ) : ℝ := (mu p).real (qset η n)

lemma measurable_absDis (a b : ℤ) : Measurable fun X => |(disSeg X a b : ℝ)| :=
  (measurable_of_countable (fun z : ℤ => |(z : ℝ)|)).comp (measurable_disSeg a b)

lemma measurableSet_qset (η : ℝ) (n : ℕ) : MeasurableSet (qset η n) :=
  (measurable_Jtime measurableSet_Ioi).inter
    (measurableSet_lt measurable_const (measurable_absDis _ _))

lemma q_nonneg (p : unitInterval) (η : ℝ) (n : ℕ) : 0 ≤ q p η n := measureReal_nonneg

open scoped Classical in
lemma integrable_ind_set (p : unitInterval) {s : Set Seq} (hs : MeasurableSet s) :
    Integrable (fun X => if X ∈ s then (1 : ℝ) else 0) (mu p) := by
  classical
  have : (fun X => if X ∈ s then (1 : ℝ) else 0) = s.indicator (fun _ => 1) := by
    funext X; simp [Set.indicator_apply]
  rw [this]; exact (integrable_const 1).indicator hs

open scoped Classical in
lemma integral_ind_set (p : unitInterval) {s : Set Seq} (hs : MeasurableSet s) :
    ∫ X, (if X ∈ s then (1 : ℝ) else 0) ∂(mu p) = (mu p).real s := by
  classical
  have : (fun X => if X ∈ s then (1 : ℝ) else 0) = s.indicator (fun _ => 1) := by
    funext X; simp [Set.indicator_apply]
  rw [this, integral_indicator_const _ hs, smul_eq_mul, mul_one]

open scoped Classical in
/-- **L16.7** (one `n`): `tailD n ≤ 2η + M√n q_n + 4/M²`. -/
theorem L16_7 (p : unitInterval) (η M : ℝ) (hη : 0 < η) (hM : 0 < M) (n : ℕ) (hn : 1 ≤ n) :
    tailD p n ≤ 2 * η + M * Real.sqrt n * q p η n + 4 / M ^ 2 := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsq := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  set x := M * Real.sqrt n with hx
  have hx0 : 0 < x := by positivity
  let f : Seq → ℝ := fun X =>
    if n < Jtime X then |(disSeg X (-(n : ℤ)) (-1) : ℝ)| else 0
  let g1 : Seq → ℝ := fun X => η * Real.sqrt n * ind n X
  let g2 : Seq → ℝ := fun X => x * (if X ∈ qset η n then 1 else 0)
  let g3 : Seq → ℝ := fun X => Zr n X * ind n X * (if x < Zr n X then 1 else 0)
  have hd3 : DepPast n g3 :=
    DepPast.comp₂ (Zr_dep n) (ind_dep n) (fun a b => a * b * (if x < a then 1 else 0))
  have hI1 : Integrable g1 (mu p) := (DepPast.integrable p (ind_dep n)).const_mul _
  have hIq := integrable_ind_set p (measurableSet_qset η n)
  have hI2 : Integrable g2 (mu p) := hIq.const_mul _
  have hI3 : Integrable g3 (mu p) := DepPast.integrable p hd3
  have hpt : ∀ X, f X ≤ g1 X + g2 X + g3 X := by
    intro X
    simp only [f, g1, g2, g3]
    have hg1 : 0 ≤ η * Real.sqrt n * ind n X := by
      rcases ind_cases n X with h | ⟨h, _⟩ <;> rw [h] <;> positivity
    have hg2 : 0 ≤ x * (if X ∈ qset η n then (1 : ℝ) else 0) := by
      split_ifs <;> positivity
    have hg3 : 0 ≤ Zr n X * ind n X * (if x < Zr n X then (1 : ℝ) else 0) := by
      rcases ind_cases n X with h | ⟨h, hz⟩
      · rw [h]; simp
      · rw [h]; split_ifs <;> nlinarith
    by_cases hJ : n < Jtime X
    · rw [if_pos hJ]
      obtain ⟨hA, hD, -⟩ := L16_1 hJ
      have hind : ind n X = 1 := by simp [ind, hA]
      rw [hind] at hg1 hg3 ⊢
      by_cases h1 : |(disSeg X (-(n : ℤ)) (-1) : ℝ)| ≤ η * Real.sqrt n
      · linarith
      · push_neg at h1
        by_cases h2 : |(disSeg X (-(n : ℤ)) (-1) : ℝ)| ≤ x
        · have hq : X ∈ qset η n := ⟨hJ, h1⟩
          have : x * (if X ∈ qset η n then (1 : ℝ) else 0) = x := by rw [if_pos hq, mul_one]
          linarith
        · push_neg at h2
          have : Zr n X * 1 * (if x < Zr n X then (1 : ℝ) else 0) = Zr n X := by
            rw [if_pos (lt_of_lt_of_le h2 hD)]; ring
          linarith
    · rw [if_neg hJ]; linarith
  have h12 : Integrable (fun X => g1 X + g2 X) (mu p) := hI1.add hI2
  have h123 : Integrable (fun X => g1 X + g2 X + g3 X) (mu p) := h12.add hI3
  have hf : Integrable f (mu p) := by
    refine Integrable.mono' h123 ?_ (Eventually.of_forall fun X => ?_)
    · exact (Measurable.ite (measurable_Jtime measurableSet_Ioi) (measurable_absDis _ _)
        measurable_const).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [f]; split_ifs <;> positivity)]
      exact hpt X
  have hmain : tailD p n ≤ ∫ X, g1 X ∂(mu p) + ∫ X, g2 X ∂(mu p) + ∫ X, g3 X ∂(mu p) := by
    rw [← integral_add hI1 hI2, ← integral_add h12 hI3]
    exact integral_mono hf h123 hpt
  have e1 : ∫ X, g1 X ∂(mu p) = η * Real.sqrt n * Pk p n := by
    simp only [g1]; rw [integral_const_mul, integral_ind_eq]
  have e2 : ∫ X, g2 X ∂(mu p) = x * q p η n := by
    simp only [g2]; rw [integral_const_mul, integral_ind_set p (measurableSet_qset η n)]; rfl
  have e3 : ∫ X, g3 X ∂(mu p) ≤ (1 + 3 * n) / x ^ 2 := S1e p n x hx0
  have b1 : η * Real.sqrt n * Pk p n ≤ 2 * η := by
    have := S1d p n hn
    rw [le_div_iff₀ hs] at this
    nlinarith
  have b3 : (1 + 3 * n) / x ^ 2 ≤ 4 / M ^ 2 := by
    rw [hx, mul_pow, hsq, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg M]
  rw [e1, e2] at hmain
  linarith

/-- **L16.7** (limit): if `√n q_n → 0` for every `η > 0` then `tailD → 0`. -/
theorem tailD_tendsto_of_q (p : unitInterval)
    (hq : ∀ η > 0, Tendsto (fun n : ℕ => Real.sqrt n * q p η n) atTop (𝓝 0)) :
    Tendsto (tailD p) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := ε / 4 with hη
  set M := 16 / ε + 1 with hM
  have hη0 : 0 < η := by positivity
  have hM0 : 0 < M := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hq η hη0) (ε / (4 * M)) (by positivity)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have h1 := L16_7 p η M hη0 hM0 n hn1
  have h2 := hN n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (q_nonneg p η n))]
    at h2
  have h0 : 0 ≤ tailD p n := by
    unfold tailD
    exact integral_nonneg fun X => by dsimp only; split_ifs <;> positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  have h3 : M * Real.sqrt n * q p η n < ε / 4 := by
    rw [mul_assoc]
    calc M * (Real.sqrt n * q p η n) < M * (ε / (4 * M)) := by gcongr
      _ = ε / 4 := by field_simp
  have h4 : 4 / M ^ 2 < ε / 4 := by
    have h16 : 0 < 16 / ε := by positivity
    have hM1 : 1 ≤ M := by rw [hM]; linarith
    have hMe : 16 / ε < M := by rw [hM]; linarith
    calc 4 / M ^ 2 ≤ 4 / M := by
          apply div_le_div_of_nonneg_left (by norm_num) hM0; nlinarith
      _ < ε / 4 := by
          rw [div_lt_iff₀ hM0]
          rw [div_lt_iff₀ hε] at hMe
          nlinarith
  linarith

/-! ## L16.2-L16.6: windows, records and the bad event -/

lemma segN_shiftBy (s : ℤ) (X : Seq) (a : ℤ) (k : ℕ) :
    segN (VC.shiftBy s X) a k = segN X (a + s) k := by
  unfold segN VC.shiftBy
  apply List.map_congr_left
  intro i _
  congr 1; ring

lemma segN_congr {X X' : Seq} {a : ℤ} {k : ℕ} (h : ∀ t : ℕ, t < k → X (a + t) = X' (a + t)) :
    segN X a k = segN X' a k := by
  induction k with
  | zero => simp [segN]
  | succ k ih =>
    rw [segN_succ_right, segN_succ_right, ih (fun t ht => h t (by omega)), h k (by omega)]

/-- `Rec_m`: `𝒞_m ≤ 𝒞_i` for all `0 ≤ i < m`, i.e. `\cou X(i+1..m) ≤ 0`. -/
def Rec (m : ℕ) (X : Seq) : Prop := ∀ i < m, cntW (segN X ((i : ℤ) + 1) (m - i)) ≤ 0

/-- `Rec'_{m,m'}`: the part of `Rec_{m'}` that only looks at `X(m+1..m')`. -/
def Rec2 (m m' : ℕ) (X : Seq) : Prop :=
  ∀ i, m ≤ i → i < m' → cntW (segN X ((i : ℤ) + 1) (m' - i)) ≤ 0

lemma Rec_sub_Rec2 (m m' : ℕ) (X : Seq) (h : Rec m' X) : Rec2 m m' X :=
  fun i _ hi => h i hi

lemma Sw_shiftBy (s : ℤ) (j : ℕ) (X : Seq) :
    Sw j (VC.shiftBy s X) = cntW (segN X (-(j : ℤ) + s) j) := by
  rw [Sw_eq_cntW]
  show cntW (segN (VC.shiftBy s X) (-(j : ℤ)) j) = _
  rw [segN_shiftBy]

lemma Rec_iff (m : ℕ) (X : Seq) : Rec m X ↔ Ak m (VC.shiftBy ((m : ℤ) + 1) X) := by
  constructor
  · intro h j hj
    rw [Sw_shiftBy]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [segN, cntW]
    · have := h (m - j) (by omega)
      rw [show m - (m - j) = j by omega] at this
      convert this using 3
      omega
  · intro h i hi
    have := h (m - i) (by omega)
    rw [Sw_shiftBy] at this
    convert this using 3
    omega

lemma Rec2_iff (m m' : ℕ) (hm : m ≤ m') (X : Seq) :
    Rec2 m m' X ↔ Rec (m' - m) (VC.shiftBy (m : ℤ) X) := by
  constructor
  · intro h i hi
    rw [segN_shiftBy]
    have := h (i + m) (by omega) (by omega)
    convert this using 3
    · push_cast; ring
    · omega
  · intro h i hi1 hi2
    have := h (i - m) (by omega)
    rw [segN_shiftBy] at this
    convert this using 3
    · push_cast [hi1]; ring
    · omega

lemma Rec_depOn (m : ℕ) : IS.DepOn (Finset.Icc (1 : ℤ) m) {X | Rec m X} := by
  intro X X' hX
  simp only [Set.mem_setOf_eq, Rec]
  have : ∀ i < m, segN X ((i : ℤ) + 1) (m - i) = segN X' ((i : ℤ) + 1) (m - i) :=
    fun i hi => segN_congr fun t ht => hX _ (by simp only [Finset.mem_Icc]; omega)
  exact forall_congr' fun i => forall_congr' fun hi => by rw [this i hi]

lemma Rec2_depOn (m m' : ℕ) :
    IS.DepOn (Finset.Icc ((m : ℤ) + 1) m') {X | Rec2 m m' X} := by
  intro X X' hX
  simp only [Set.mem_setOf_eq, Rec2]
  have : ∀ i, m ≤ i → i < m' →
      segN X ((i : ℤ) + 1) (m' - i) = segN X' ((i : ℤ) + 1) (m' - i) :=
    fun i hi1 hi2 => segN_congr fun t ht => hX _ (by simp only [Finset.mem_Icc]; omega)
  exact forall_congr' fun i => forall_congr' fun hi1 => forall_congr' fun hi2 => by
    rw [this i hi1 hi2]

lemma measurableSet_Rec (m : ℕ) : MeasurableSet {X | Rec m X} := (Rec_depOn m).measurableSet

lemma measure_Rec (p : unitInterval) (m : ℕ) : (mu p).real {X | Rec m X} = Pk p m := by
  have : {X | Rec m X} = VC.shiftBy ((m : ℤ) + 1) ⁻¹' {X | Ak m X} := by
    ext X; exact Rec_iff m X
  rw [this, (VC.mp_shiftBy p _).measureReal_preimage (measurableSet_Ak m).nullMeasurableSet]
  rfl

lemma measure_Rec2 (p : unitInterval) {m m' : ℕ} (hm : m ≤ m') :
    (mu p).real {X | Rec2 m m' X} = Pk p (m' - m) := by
  have : {X | Rec2 m m' X} = VC.shiftBy (m : ℤ) ⁻¹' {X | Rec (m' - m) X} := by
    ext X; exact Rec2_iff m m' hm X
  rw [this, (VC.mp_shiftBy p _).measureReal_preimage (measurableSet_Rec _).nullMeasurableSet,
    measure_Rec]

/-- **L16.4** (pair bound): for `m ≤ m'`, `μ(Rec_m ∩ Rec_{m'}) ≤ μ(𝔄_m) μ(𝔄_{m'-m})`. -/
theorem measure_Rec_inter (p : unitInterval) {m m' : ℕ} (hm : m ≤ m') :
    (mu p).real ({X | Rec m X} ∩ {X | Rec m' X}) ≤ Pk p m * Pk p (m' - m) := by
  have hdis : Disjoint (Finset.Icc (1 : ℤ) m) (Finset.Icc ((m : ℤ) + 1) m') := by
    rw [Finset.disjoint_left]; intro a ha hb
    simp only [Finset.mem_Icc] at ha hb; omega
  have hind := IS.indep_inter p hdis (Rec_depOn m) (Rec2_depOn m m')
  calc (mu p).real ({X | Rec m X} ∩ {X | Rec m' X})
      ≤ (mu p).real ({X | Rec m X} ∩ {X | Rec2 m m' X}) :=
        measureReal_mono (Set.inter_subset_inter_right _ fun X hX => Rec_sub_Rec2 m m' X hX)
    _ = (mu p).real {X | Rec m X} * (mu p).real {X | Rec2 m m' X} := by
        simp only [measureReal_def, hind, ENNReal.toReal_mul]
    _ = Pk p m * Pk p (m' - m) := by rw [measure_Rec, measure_Rec2 p hm]

open scoped Classical in
/-- `1_{Rec_m}`. -/
def ri (m : ℕ) (X : Seq) : ℝ := if Rec m X then 1 else 0

/-- `R_n = Σ_{m<n} 1_{Rec_m}`. -/
def RR (n : ℕ) (X : Seq) : ℝ := ∑ m ∈ Finset.range n, ri m X

open scoped Classical in
lemma ri_eq (m : ℕ) (X : Seq) : ri m X = if X ∈ {X | Rec m X} then 1 else 0 := by
  classical
  simp only [ri, Set.mem_setOf_eq]

lemma ite_mul_ite (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℝ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

open scoped Classical in
lemma integral_ri_mul (p : unitInterval) (m : ℕ) {s : Set Seq} (hs : MeasurableSet s) :
    ∫ X, ri m X * (if X ∈ s then (1 : ℝ) else 0) ∂(mu p) = (mu p).real ({X | Rec m X} ∩ s) := by
  classical
  have : ∀ X, ri m X * (if X ∈ s then (1 : ℝ) else 0) =
      if X ∈ {X | Rec m X} ∩ s then 1 else 0 := fun X => by
    rw [ri_eq, ite_mul_ite]; rfl
  simp_rw [this]
  convert integral_ind_set p ((measurableSet_Rec m).inter hs)

open scoped Classical in
lemma integrable_ri_mul (p : unitInterval) (m : ℕ) {s : Set Seq} (hs : MeasurableSet s) :
    Integrable (fun X => ri m X * (if X ∈ s then (1 : ℝ) else 0)) (mu p) := by
  classical
  have : (fun X => ri m X * (if X ∈ s then (1 : ℝ) else 0)) =
      fun X => if X ∈ {X | Rec m X} ∩ s then 1 else 0 := funext fun X => by
    rw [ri_eq, ite_mul_ite]; rfl
  rw [this]
  convert integrable_ind_set p ((measurableSet_Rec m).inter hs)

lemma sum_ite_sub_le (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (m n : ℕ) :
    ∑ m' ∈ Finset.range n, (if m ≤ m' then f (m' - m) else 0) ≤ ∑ d ∈ Finset.range n, f d := by
  rw [← Finset.sum_filter]
  have : (Finset.range n).filter (fun m' => m ≤ m') = Finset.Ico m n := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.sub_le n m))
    (fun d _ _ => hf d)

open scoped Classical in
/-- **L16.4**: `E[R_n²] ≤ 8n`. -/
theorem L16_4 (p : unitInterval) (n : ℕ) :
    Integrable (fun X => RR n X ^ 2) (mu p) ∧ ∫ X, RR n X ^ 2 ∂(mu p) ≤ 8 * n := by
  classical
  have hsq : ∀ X, RR n X ^ 2 = ∑ m ∈ Finset.range n, ∑ m' ∈ Finset.range n,
      ri m X * (if X ∈ {X | Rec m' X} then (1 : ℝ) else 0) := by
    intro X
    rw [sq, RR, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
    rw [ri_eq m']
  have hI : ∀ m m', Integrable
      (fun X => ri m X * (if X ∈ {X | Rec m' X} then (1 : ℝ) else 0)) (mu p) :=
    fun m m' => integrable_ri_mul p m (measurableSet_Rec m')
  simp_rw [hsq]
  refine ⟨integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun m' _ => hI m m', ?_⟩
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun m' _ => hI m m']
  simp_rw [integral_finsetSum _ fun m' _ => hI _ m', integral_ri_mul p _ (measurableSet_Rec _)]
  set a : ℕ → ℕ → ℝ := fun m m' => (mu p).real ({X | Rec m X} ∩ {X | Rec m' X}) with ha
  have hsymm : ∀ m m', a m m' = a m' m := fun m m' => by simp only [ha, Set.inter_comm]
  have hle : ∀ m m', a m m' ≤ (if m ≤ m' then a m m' else 0) + (if m' ≤ m then a m' m else 0) := by
    intro m m'
    have h0 : 0 ≤ a m m' := measureReal_nonneg
    have h0' : 0 ≤ a m' m := measureReal_nonneg
    by_cases h : m ≤ m'
    · rw [if_pos h]; split_ifs <;> linarith
    · rw [if_neg h, if_pos (by omega), hsymm]; linarith
  have hS := sum_Pk_le p n
  have hS0 : 0 ≤ ∑ j ∈ Finset.range n, Pk p j := Finset.sum_nonneg fun j _ => Pk_nonneg p j
  have hsqrt := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  calc ∑ m ∈ Finset.range n, ∑ m' ∈ Finset.range n, a m m'
      ≤ ∑ m ∈ Finset.range n, ∑ m' ∈ Finset.range n,
          ((if m ≤ m' then a m m' else 0) + (if m' ≤ m then a m' m else 0)) :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun m' _ => hle m m'
    _ = 2 * ∑ m ∈ Finset.range n, ∑ m' ∈ Finset.range n, (if m ≤ m' then a m m' else 0) := by
        simp_rw [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun m m' => if m' ≤ m then a m' m else 0)]
        ring
    _ ≤ 2 * ∑ m ∈ Finset.range n, ∑ m' ∈ Finset.range n,
          (if m ≤ m' then Pk p m * Pk p (m' - m) else 0) := by
        gcongr with m _ m' _
        split_ifs with h
        · exact measure_Rec_inter p h
        · exact le_rfl
    _ = 2 * ∑ m ∈ Finset.range n, Pk p m * ∑ m' ∈ Finset.range n,
          (if m ≤ m' then Pk p (m' - m) else 0) := by
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m' _ => ?_
        split_ifs <;> simp
    _ ≤ 2 * ∑ m ∈ Finset.range n, Pk p m * ∑ j ∈ Finset.range n, Pk p j := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ =>
          mul_le_mul_of_nonneg_left (sum_ite_sub_le (Pk p) (Pk_nonneg p) m n) (Pk_nonneg p m))
          (by norm_num)
    _ = 2 * (∑ j ∈ Finset.range n, Pk p j) ^ 2 := by rw [← Finset.sum_mul]; ring
    _ ≤ 2 * (2 * Real.sqrt n) ^ 2 := by gcongr
    _ = 8 * n := by rw [mul_pow, hsqrt]; ring

/-- The window event `E_k = {X(k-n,k-1)` has no burger`, |𝒟(k-n,k-1)| > η√n}`. -/
def Eset (η : ℝ) (n : ℕ) (k : ℤ) : Set Seq :=
  {X | (window X (k - n) (k - 1)).burgers = [] ∧
    η * Real.sqrt n < |(disSeg X (k - n) (k - 1) : ℝ)|}

lemma disSeg_shiftBy (i : ℤ) (X : Seq) (a b : ℤ) :
    disSeg (VC.shiftBy i X) a b = disSeg X (a + i) (b + i) := by
  unfold disSeg
  have : Y (VC.shiftBy i X) = VC.shiftBy i (Y X) := funext fun k => VC.Y_shiftBy i X k
  rw [this, VC.segment_shiftBy]

lemma measurableSet_Eset (η : ℝ) (n : ℕ) (k : ℤ) : MeasurableSet (Eset η n k) := by
  simp only [Eset, Set.setOf_and]
  refine MeasurableSet.inter ?_ (measurableSet_lt measurable_const (measurable_absDis _ _))
  exact measurableSet_setOfPred.2
    (measurable_segN id measurable_coord _ _ (fun w => (reduce w).burgers = []))

lemma Eset_shift (η : ℝ) (n : ℕ) (k : ℤ) :
    VC.shiftBy k ⁻¹' Eset η n 0 = Eset η n k := by
  ext X
  simp only [Eset, Set.mem_preimage, Set.mem_setOf_eq, VC.window_shiftBy, disSeg_shiftBy]
  rw [show (0 : ℤ) - n + k = k - n by ring, show (0 : ℤ) - 1 + k = k - 1 by ring]

/-- **L16.2**: `μ(E_k) = μ(E_0)`, and `q_n ≤ μ(E_0)`. -/
theorem L16_2 (p : unitInterval) (η : ℝ) (n : ℕ) (k : ℤ) :
    (mu p).real (Eset η n k) = (mu p).real (Eset η n 0) ∧ q p η n ≤ (mu p).real (Eset η n 0) := by
  refine ⟨?_, ?_⟩
  · rw [← Eset_shift, (VC.mp_shiftBy p k).measureReal_preimage
      (measurableSet_Eset η n 0).nullMeasurableSet]
  · refine measureReal_mono fun X hX => ?_
    obtain ⟨hJ, hD⟩ := hX
    obtain ⟨-, -, hB⟩ := L16_1 hJ
    refine ⟨?_, ?_⟩
    · rw [zero_sub, zero_sub]; exact hB
    · rw [zero_sub, zero_sub]; exact hD

lemma cntW_nonpos_of_suffix {u v : List Sym} (h : (reduce (u ++ v)).burgers = []) :
    cntW v ≤ 0 := by
  have h1 := burgers_suffix_reduce_append u v
  rw [h, List.suffix_nil] at h1
  rw [← cntW_reduce, cnt_toWord, h1]; simp

/-- **L16.3**: for `1 ≤ k ≤ n`, `E_k ⊆ G_k ⊆ Rec_{k-1}`. -/
theorem L16_3 {η : ℝ} {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {X : Seq}
    (hX : X ∈ Eset η n k) : Rec (k - 1) X := by
  obtain ⟨hB, -⟩ := hX
  intro i hi
  have hw : window X ((k : ℤ) - n) ((k : ℤ) - 1) =
      reduce (segN X ((k : ℤ) - n) ((n - k + 1 + i) + (k - 1 - i))) := by
    rw [window, segment_eq_segN']
    congr 2; omega
  rw [hw, segN_add] at hB
  have := cntW_nonpos_of_suffix hB
  rwa [show (k : ℤ) - n + ((n - k + 1 + i : ℕ) : ℤ) = (i : ℤ) + 1 by omega] at this

/-- The bad event `max_{1 ≤ j < 3n} |𝒟(-n, j-n-1)| > η√n/2`. -/
def Bad (η : ℝ) (n : ℕ) : Set Seq :=
  {X | ∃ j ∈ Finset.Ico 1 (3 * n), η * Real.sqrt n / 2 < |(VC.dsum X (-(n : ℤ)) j : ℝ)|}

lemma measurableSet_Bad (η : ℝ) (n : ℕ) : MeasurableSet (Bad η n) := by
  have : Bad η n = ⋃ j ∈ Finset.Ico 1 (3 * n),
      {X | η * Real.sqrt n / 2 < |(VC.dsum X (-(n : ℤ)) j : ℝ)|} := by
    ext X; simp [Bad]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun j _ => measurableSet_lt measurable_const
    ((measurable_of_countable (fun z : ℤ => |(z : ℝ)|)).comp (VC.measurable_dsum _ _))

/-- **L16.5** (inclusion): if `Y` has no unresolved `F`, `E_k ⊆ Bad_n` for `1 ≤ k ≤ n`. -/
theorem L16_5a {η : ℝ} {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {X : Seq} (hNF : VC.NF X)
    (hX : X ∈ Eset η n k) : X ∈ Bad η n := by
  obtain ⟨-, hD⟩ := hX
  have h1 := VC.disSeg_eq_dsum hNF ((k : ℤ) - n) n
  rw [show (k : ℤ) - n + n - 1 = k - 1 by ring] at h1
  have h2 := VC.dsum_split X (-(n : ℤ)) k n
  rw [show -(n : ℤ) + k = k - n by ring] at h2
  rw [h1] at hD
  by_contra hc
  simp only [Bad, Set.mem_setOf_eq, not_exists, not_and, not_lt] at hc
  have c1 := hc k (by simp only [Finset.mem_Ico]; omega)
  have c2 := hc (k + n) (by simp only [Finset.mem_Ico]; omega)
  have e : (VC.dsum X ((k : ℤ) - n) n : ℝ) =
      (VC.dsum X (-(n : ℤ)) (k + n) : ℝ) - (VC.dsum X (-(n : ℤ)) k : ℝ) := by
    rw [h2]; push_cast; ring
  rw [e] at hD
  have := abs_sub (VC.dsum X (-(n : ℤ)) (k + n) : ℝ) (VC.dsum X (-(n : ℤ)) k : ℝ)
  linarith

/-- `Bad_n` is contained in the event of L14 for the shifted word. -/
lemma Bad_sub (η : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    Bad η n ⊆ VC.shiftBy (-((n : ℤ) + 1)) ⁻¹'
      {X | ENNReal.ofReal (η / 2) ≤ edist ((maxAbsD X n 3 : ℝ) / Real.sqrt n) 0} := by
  intro X ⟨j, hj, hlt⟩
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  simp only [Set.mem_preimage, Set.mem_setOf_eq, edist_dist, Real.dist_eq, sub_zero]
  refine ENNReal.ofReal_le_ofReal ?_
  set X' := VC.shiftBy (-((n : ℤ) + 1)) X
  have hD : Dwalk X' j = VC.dsum X (-(n : ℤ)) j := by
    rw [VC.Dwalk_eq_dsum, VC.dsum_shiftBy]; congr 1; ring
  have hceil : ⌈(n : ℝ) * 3⌉₊ = 3 * n := by
    rw [show (n : ℝ) * 3 = ((3 * n : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
  have hle : (Dwalk X' j).natAbs ≤ maxAbsD X' n 3 := by
    unfold maxAbsD
    rw [hceil]
    exact Finset.le_sup (f := fun j : ℕ => (Dwalk X' j).natAbs) hj
  have hle' : |(VC.dsum X (-(n : ℤ)) j : ℝ)| ≤ (maxAbsD X' n 3 : ℝ) := by
    rw [← hD]
    have : (((Dwalk X' j).natAbs : ℕ) : ℝ) ≤ (maxAbsD X' n 3 : ℝ) := by exact_mod_cast hle
    rwa [Nat.cast_natAbs, Int.cast_abs] at this
  rw [abs_of_nonneg (by positivity), le_div_iff₀ hs]
  linarith

/-- **L16.5** (limit): `μ(Bad_n) → 0`, by L14. -/
theorem L16_5b (p : unitInterval)
    (hvar : (fun n : ℕ => varD p n) =o[atTop] (fun n : ℕ => (n : ℝ))) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => (mu p).real (Bad η n)) atTop (𝓝 0) := by
  have hL := zerovariancemeansmaximumdnsmall p hvar 3 (by norm_num) (ENNReal.ofReal (η / 2))
    (ENNReal.ofReal_pos.2 (by positivity))
  have hE : Tendsto (fun n => mu p (Bad η n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL
      (Eventually.of_forall fun n => bot_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    calc mu p (Bad η n) ≤ mu p (VC.shiftBy (-((n : ℤ) + 1)) ⁻¹'
          {X | ENNReal.ofReal (η / 2) ≤ edist ((maxAbsD X n 3 : ℝ) / Real.sqrt n) 0}) := measure_mono (Bad_sub η n hn)
      _ ≤ (mu p).map (VC.shiftBy (-((n : ℤ) + 1)))
          {X | ENNReal.ofReal (η / 2) ≤ edist ((maxAbsD X n 3 : ℝ) / Real.sqrt n) 0} :=
          Measure.le_map_apply (VC.mp_shiftBy p _).measurable.aemeasurable _
      _ = _ := by rw [(VC.mp_shiftBy p _).map_eq]
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE
  simp only [ENNReal.toReal_zero] at this
  exact this

open scoped Classical in
/-- **L16.6** (one `n`): `√n q_n ≤ 4s + μ(Bad_n)/(2s)` for every `s > 0`. -/
theorem L16_6 (p : unitInterval) (η : ℝ) (n : ℕ) (hn : 1 ≤ n) (s : ℝ) (hs0 : 0 < s) :
    Real.sqrt n * q p η n ≤ 4 * s + (mu p).real (Bad η n) / (2 * s) := by
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsq := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  set t := s / Real.sqrt n with ht
  have ht0 : 0 < t := by positivity
  set B := Bad η n
  have hB := measurableSet_Bad η n
  set b : Seq → ℝ := fun X => if X ∈ B then 1 else 0
  -- step 1: `n q ≤ Σ_{m<n} μ(Rec_m ∩ B)`
  have step1 : (n : ℝ) * q p η n ≤ ∑ m ∈ Finset.range n, (mu p).real ({X | Rec m X} ∩ B) := by
    have hq := (L16_2 p η n 0).2
    calc (n : ℝ) * q p η n ≤ ∑ m ∈ Finset.range n, (mu p).real (Eset η n 0) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg n)
      _ = ∑ m ∈ Finset.range n, (mu p).real (Eset η n ((m + 1 : ℕ) : ℤ)) :=
          Finset.sum_congr rfl fun m _ => ((L16_2 p η n _).1).symm
      _ ≤ _ := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm' : m + 1 ≤ n := by simp at hm; omega
          refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
          filter_upwards [VC.ae_NF p] with X hNF hX
          refine ⟨?_, L16_5a (by omega) hm' hNF hX⟩
          have := L16_3 (by omega) hm' hX
          simpa using this
  -- step 2: the sum is `E[R_n 1_B]`
  have hIb : ∀ m, Integrable (fun X => ri m X * b X) (mu p) :=
    fun m => integrable_ri_mul p m hB
  have step2 : ∑ m ∈ Finset.range n, (mu p).real ({X | Rec m X} ∩ B) =
      ∫ X, RR n X * b X ∂(mu p) := by
    simp only [RR, Finset.sum_mul]
    rw [integral_finsetSum _ fun m _ => hIb m]
    exact Finset.sum_congr rfl fun m _ => (integral_ri_mul p m hB).symm
  -- step 3: AM-GM
  obtain ⟨hR2, hR2le⟩ := L16_4 p n
  have hbI : Integrable b (mu p) := integrable_ind_set p hB
  have hRb : Integrable (fun X => RR n X * b X) (mu p) := by
    have : (fun X => RR n X * b X) = fun X => ∑ m ∈ Finset.range n, ri m X * b X := by
      funext X; simp only [RR, Finset.sum_mul]
    rw [this]; exact integrable_finsetSum _ fun m _ => hIb m
  have hpt : ∀ X, RR n X * b X ≤ (t * RR n X ^ 2 + b X / t) / 2 := by
    intro X
    have hb : b X = 0 ∨ b X = 1 := by simp only [b]; split_ifs <;> simp
    have key : (t * RR n X ^ 2 + b X / t) / 2 - RR n X * b X =
        ((t * RR n X - b X) ^ 2 + (b X - b X ^ 2)) / (2 * t) := by
      field_simp; ring
    have : 0 ≤ ((t * RR n X - b X) ^ 2 + (b X - b X ^ 2)) / (2 * t) := by
      apply div_nonneg _ (by positivity)
      rcases hb with h | h <;> rw [h] <;> nlinarith [sq_nonneg (t * RR n X - b X)]
    linarith
  have step3 : ∫ X, RR n X * b X ∂(mu p) ≤ (t * (8 * n) + (mu p).real B / t) / 2 := by
    calc ∫ X, RR n X * b X ∂(mu p) ≤ ∫ X, (t * RR n X ^ 2 + b X / t) / 2 ∂(mu p) :=
          integral_mono hRb (((hR2.const_mul t).add (hbI.div_const t)).div_const 2) hpt
      _ = (t * ∫ X, RR n X ^ 2 ∂(mu p) + (mu p).real B / t) / 2 := by
          rw [integral_div, integral_add (hR2.const_mul t) (hbI.div_const t), integral_const_mul,
            integral_div, integral_ind_set p hB]
      _ ≤ _ := by gcongr
  -- step 4: divide by `√n`
  have hall : (n : ℝ) * q p η n ≤ (t * (8 * n) + (mu p).real B / t) / 2 := by
    rw [step2] at step1; linarith
  have e : (t * (8 * n) + (mu p).real B / t) / 2 =
      Real.sqrt n * (4 * s + (mu p).real B / (2 * s)) := by
    rw [ht]
    generalize hr : Real.sqrt n = r at hsq hsn ⊢
    rw [← hsq]; field_simp; ring
  have e2 : (n : ℝ) * q p η n = Real.sqrt n * (Real.sqrt n * q p η n) := by
    rw [← mul_assoc, ← sq, hsq]
  rw [e, e2] at hall
  exact le_of_mul_le_mul_left hall hsn

/-- **L16.6** (limit): `√n q_n → 0`. -/
theorem sqrt_q_tendsto (p : unitInterval)
    (hvar : (fun n : ℕ => varD p n) =o[atTop] (fun n : ℕ => (n : ℝ))) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => Real.sqrt n * q p η n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set s := ε / 8 with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (L16_5b p hvar η hη) (ε * s) (by positivity)
  refine ⟨max N 1, fun n hn => ?_⟩
  have h1 := L16_6 p η n (le_of_max_le_right hn) s hs0
  have h2 := hN n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (q_nonneg p η n))]
  have : (mu p).real (Bad η n) / (2 * s) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

end Sheffield.Proved.Tight

namespace Sheffield.Proved

/-- **L16′**: `Var 𝒟_n = o(n)` alone implies `tailD → 0`. -/
theorem distightness' (p : unitInterval)
    (hvar : (fun n : ℕ => varD p n) =o[atTop] (fun n : ℕ => (n : ℝ))) :
    Tendsto (tailD p) atTop (𝓝 0) :=
  Tight.tailD_tendsto_of_q p (fun η hη => Tight.sqrt_q_tendsto p hvar η hη)

/-- **L16** (`l.distightness`, l.713): if `χ ≠ 2` and `Var[𝒟_n] = o(n)` then
`E[|𝒟(-n,-1)| 1_{J>n}] → 0`. -/
theorem _root_.Sheffield.distightness (p : unitInterval) (h : chi p ≠ 2)
    (hvar : (fun n : ℕ => varD p n) =o[atTop] (fun n : ℕ => (n : ℝ))) :
    Tendsto (tailD p) atTop (𝓝 0) :=
  distightness' p hvar

end Sheffield.Proved

