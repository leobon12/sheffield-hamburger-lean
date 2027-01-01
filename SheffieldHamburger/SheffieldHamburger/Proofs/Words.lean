/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Proofs.Reduction

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield.Proved
open Sheffield

/-! ## Walks (D1 a,b) -/

/-- **D1, part (a)** (`andef`, l.323): `𝒞_0 = 𝒟_0 = 0`. -/
theorem _root_.Sheffield.Cwalk_zero_Dwalk_zero (X : Seq) : Cwalk X 0 = 0 ∧ Dwalk X 0 = 0 := by
  simp [Cwalk, Dwalk, walk]

/-- **D1, part (b)** (`andef`, l.323): `walk f n - walk f (n-1) = f n` for all `n ∈ ℤ`. In
particular `𝒞_n - 𝒞_{n-1} = \cou(Y(n))` and `𝒟_n - 𝒟_{n-1} = \dis(Y(n))`. -/
theorem _root_.Sheffield.walk_sub_walk (f : ℤ → ℤ) (n : ℤ) : walk f n - walk f (n - 1) = f n := by
  rcases lt_trichotomy n 0 with h | h | h
  · have h1 : ¬ 0 ≤ n := by omega
    have h2 : ¬ 0 ≤ n - 1 := by omega
    have e : Finset.Ioc (n-1) 0 = insert n (Finset.Ioc n 0) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hn : n ∉ Finset.Ioc n 0 := by simp
    unfold walk
    rw [if_neg h1, if_neg h2, e, Finset.sum_insert hn]; ring
  · subst h
    have e : Finset.Ioc (-1 : ℤ) 0 = {0} := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    simp [walk, e]
  · have h1 : 0 ≤ n := by omega
    have h2 : 0 ≤ n - 1 := by omega
    have e : Finset.Ioc 0 n = insert n (Finset.Ioc 0 (n-1)) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hn : n ∉ Finset.Ioc 0 (n-1) := by simp
    unfold walk
    rw [if_pos h1, if_pos h2, e, Finset.sum_insert hn]; ring

lemma sum_Ioc_eq (f : ℤ → ℤ) (lo : ℤ) : ∀ m : ℕ,
    ∑ k ∈ Finset.Ioc lo (lo + m), f k = ((List.range m).map fun i : ℕ => f (lo + 1 + i)).sum := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have e : Finset.Ioc lo (lo + ((m+1 : ℕ):ℤ)) = insert (lo + 1 + m) (Finset.Ioc lo (lo + m)) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; push_cast; omega
    have hn : (lo + 1 + (m:ℤ)) ∉ Finset.Ioc lo (lo + m) := by simp
    rw [e, Finset.sum_insert hn, ih, List.range_succ, List.map_append, List.sum_append]
    simp [add_comm]

/-! ## Weighted sums preserved by reduction -/

def sumW (f : Sym → ℤ) (w : List Sym) : ℤ := (w.map f).sum

lemma sumW_toWord (f : Sym → ℤ) (r : Reduced) :
    sumW f r.toWord = (r.orders.map fun o => f o.toSym).sum +
      (r.burgers.map fun b => f (.burger b)).sum := by
  simp [sumW, Reduced.toWord, List.map_map, Function.comp_def]

lemma sumW_fill (f : Sym → ℤ) (r : Reduced) (o : Demand)
    (hf : ∀ b, o.fills b = true → f (.burger b) + f o.toSym = 0) :
    sumW f (r.fill o).toWord = sumW f r.toWord + f o.toSym := by
  unfold Reduced.fill
  rcases hx : extractLast o.fills r.burgers with _ | ⟨y, s'⟩
  · simp only []
    rw [sumW_toWord, sumW_toWord]
    simp
    ring
  · obtain ⟨l1, l2, hb, hl', hfx, -⟩ := extractLast_spec _ _ _ _ hx
    have := hf y hfx
    simp only []
    rw [sumW_toWord, sumW_toWord]
    simp only [hl', hb, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    linarith

lemma sumW_step (f : Sym → ℤ) (S : Sym → Prop)
    (hf : ∀ (o : Demand) (b : Burger), S o.toSym → o.fills b = true →
      f (.burger b) + f o.toSym = 0)
    (r : Reduced) (x : Sym) (hx : S x) :
    sumW f (r.step x).toWord = sumW f r.toWord + f x := by
  cases x with
  | burger b =>
    simp only [Reduced.step]
    rw [sumW_toWord, sumW_toWord]
    simp
    ring
  | order b =>
    exact sumW_fill f r (.ord b) (fun c hc => hf (.ord b) c hx hc)
  | flex =>
    exact sumW_fill f r .flex (fun c hc => hf .flex c hx hc)

lemma sumW_reduce (f : Sym → ℤ) (S : Sym → Prop)
    (hf : ∀ (o : Demand) (b : Burger), S o.toSym → o.fills b = true →
      f (.burger b) + f o.toSym = 0) (w : List Sym) (hw : ∀ x ∈ w, S x) :
    sumW f (reduce w).toWord = sumW f w := by
  induction w using List.reverseRecOn with
  | nil => simp [reduce, Reduced.empty, Reduced.toWord, sumW]
  | append_singleton w x ih =>
    rw [reduce_snoc, sumW_step f S hf _ x (hw x (by simp)), ih (fun y hy => hw y (by simp [hy]))]
    simp [sumW]

lemma hf_cnt (o : Demand) (b : Burger) (_ : True) (_ : o.fills b = true) :
    Sym.cnt (.burger b) + Sym.cnt o.toSym = 0 := by
  cases o <;> simp [Sym.cnt, Demand.toSym]

lemma hf_disc (o : Demand) (b : Burger) (h1 : o.toSym ≠ .flex) (h2 : o.fills b = true) :
    Sym.disc (.burger b) + Sym.disc o.toSym = 0 := by
  cases o with
  | flex => exact absurd rfl h1
  | ord c =>
    simp only [Demand.fills, beq_iff_eq] at h2
    subst h2
    cases c <;> simp [Sym.disc, Demand.toSym]

lemma hf_hVal (o : Demand) (b : Burger) (h1 : o.toSym ≠ .flex) (h2 : o.fills b = true) :
    Sym.hVal (.burger b) + Sym.hVal o.toSym = 0 := by
  cases o with
  | flex => exact absurd rfl h1
  | ord c =>
    simp only [Demand.fills, beq_iff_eq] at h2
    subst h2
    cases c <;> simp [Sym.hVal, Demand.toSym]

lemma hf_cVal (o : Demand) (b : Burger) (h1 : o.toSym ≠ .flex) (h2 : o.fills b = true) :
    Sym.cVal (.burger b) + Sym.cVal o.toSym = 0 := by
  cases o with
  | flex => exact absurd rfl h1
  | ord c =>
    simp only [Demand.fills, beq_iff_eq] at h2
    subst h2
    cases c <;> simp [Sym.cVal, Demand.toSym]

lemma cntW_reduce (w : List Sym) : cntW (reduce w).toWord = cntW w :=
  sumW_reduce Sym.cnt (fun _ => True) hf_cnt w (fun _ _ => trivial)

lemma discW_reduce (w : List Sym) (hw : Sym.flex ∉ w) : discW (reduce w).toWord = discW w :=
  sumW_reduce Sym.disc (fun x => x ≠ .flex) hf_disc w (fun x hx h => hw (h ▸ hx))

/-! ## Segments -/

lemma segment_eq_segN (X : Seq) (a b : ℤ) : segment X a b = segN X a (b - a + 1).toNat := rfl

lemma segment_length (X : Seq) (a b : ℤ) : (segment X a b).length = (b - a + 1).toNat := by
  simp [segment]

lemma cntW_segN (Z : Seq) (a : ℤ) (m : ℕ) :
    cntW (segN Z a m) = ((List.range m).map fun i : ℕ => (Z (a + i)).cnt).sum := by
  induction m with
  | zero => simp [cntW, segN]
  | succ m ih =>
    rw [segN_succ_right, List.range_succ, List.map_append, List.sum_append, ← ih]
    simp [cntW]

lemma discW_segN (Z : Seq) (a : ℤ) (m : ℕ) :
    discW (segN Z a m) = ((List.range m).map fun i : ℕ => (Z (a + i)).disc).sum := by
  induction m with
  | zero => simp [discW, segN]
  | succ m ih =>
    rw [segN_succ_right, List.range_succ, List.map_append, List.sum_append, ← ih]
    simp [discW]

lemma mem_segN (Z : Seq) (a : ℤ) (m : ℕ) (z : Sym) :
    z ∈ segN Z a m ↔ ∃ i : ℕ, i < m ∧ Z (a + i) = z := by
  simp [segN]

/-- **D1, part (c)** (l.323): `𝒞_n = \cou(Y(1,n))` for `n ≥ 0` and `𝒞_n = -\cou(Y(n+1,0))` for
`n < 0`. -/
theorem _root_.Sheffield.Cwalk_eq_couSeg (X : Seq) (n : ℤ) :
    Cwalk X n = if 0 ≤ n then couSeg X 1 n else -couSeg X (n + 1) 0 := by
  unfold couSeg Cwalk walk
  split_ifs with h
  · rw [cntW_reduce]
    have := sum_Ioc_eq (fun k => (Y X k).cnt) 0 n.toNat
    rw [show (0:ℤ) + (n.toNat : ℤ) = n by omega] at this
    rw [this, segment_eq_segN, cntW_segN, show (n - 1 + 1).toNat = n.toNat by omega]
    simp [add_comm]
  · rw [cntW_reduce]
    have := sum_Ioc_eq (fun k => (Y X k).cnt) n (-n).toNat
    rw [show n + ((-n).toNat : ℤ) = 0 by omega] at this
    rw [this, segment_eq_segN, cntW_segN, show ((0:ℤ) - (n + 1) + 1).toNat = (-n).toNat by omega]
    try simp [add_assoc]

/-- **D1, part (d)** (l.323): `𝒟_n = \dis(Y(1,n))` for `n ≥ 0` and `𝒟_n = -\dis(Y(n+1,0))` for
`n < 0`.

FAITHFULNESS NOTE: `\dis` is only defined on `F`-free words. `Y` contains an `F` only at an
unmatched flexible order (the junk value of `Y`, a `μ`-null event by P2). So we assume that `Y`
has no `F` in the relevant range. -/
theorem _root_.Sheffield.Dwalk_eq_disSeg (X : Seq) (n : ℤ)
    (hY : ∀ k, min 1 (n + 1) ≤ k → k ≤ max n 0 → Y X k ≠ .flex) :
    Dwalk X n = if 0 ≤ n then disSeg X 1 n else -disSeg X (n + 1) 0 := by
  unfold disSeg Dwalk walk
  split_ifs with h
  · rw [discW_reduce]
    · have := sum_Ioc_eq (fun k => (Y X k).disc) 0 n.toNat
      rw [show (0:ℤ) + (n.toNat : ℤ) = n by omega] at this
      rw [this, segment_eq_segN, discW_segN, show (n - 1 + 1).toNat = n.toNat by omega]
      simp [add_comm]
    · rw [segment_eq_segN, mem_segN]
      rintro ⟨i, hi, he⟩
      exact hY (1 + i) (by omega) (by omega) he
  · rw [discW_reduce]
    · have := sum_Ioc_eq (fun k => (Y X k).disc) n (-n).toNat
      rw [show n + ((-n).toNat : ℤ) = 0 by omega] at this
      rw [this, segment_eq_segN, discW_segN, show ((0:ℤ) - (n + 1) + 1).toNat = (-n).toNat by omega]
      try simp [add_assoc]
    · rw [segment_eq_segN, mem_segN]
      rintro ⟨i, hi, he⟩
      exact hY (n + 1 + i) (by omega) (by omega) he

/-! ## Interpolation -/

lemma clamp_eq_one {x : ℝ} (h : 1 ≤ x) : clamp01 x = 1 := by
  unfold clamp01; rw [min_eq_right h]; simp

lemma clamp_eq_zero {x : ℝ} (h : x ≤ 0) : clamp01 x = 0 := by
  unfold clamp01; rw [min_eq_left (le_trans h zero_le_one), max_eq_left h]

lemma clamp_eq_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01 x = x := by
  unfold clamp01; rw [min_eq_left h1, max_eq_right h0]

lemma sum_clamp {E : Type*} [AddCommGroup E] [Module ℝ E] (b : ℤ → E) (L m : ℕ) (u : ℝ)
    (hm : (m:ℝ) ≤ u) (hu : u < m + 1) (hL : u ≤ L) :
    ∑ k ∈ Finset.range L, clamp01 (u - k) • (b ((k:ℤ)+1) - b k) =
      (b m - b 0) + (u - m) • (b ((m:ℤ)+1) - b m) := by
  have hmL : m ≤ L := by
    by_contra h
    push_neg at h
    have : (L:ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith
  have tel : ∀ n : ℕ, ∑ k ∈ Finset.range n, (b ((k:ℤ)+1) - b k) = b n - b 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; abel
  rw [← Finset.sum_range_add_sum_Ico _ hmL]
  have h1 : ∑ k ∈ Finset.range m, clamp01 (u - k) • (b ((k:ℤ)+1) - b k) =
      ∑ k ∈ Finset.range m, (b ((k:ℤ)+1) - b k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have : (k:ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.1 hk
    rw [clamp_eq_one (by linarith), one_smul]
  rw [h1, tel]
  by_cases hmeq : m = L
  · subst hmeq
    have : u = m := le_antisymm hL hm
    simp [this]
  · have hlt : m < L := lt_of_le_of_ne hmL hmeq
    rw [Finset.sum_eq_single m]
    · rw [clamp_eq_self (by linarith) (by linarith)]
    · intro k hk hkm
      have hk' := Finset.mem_Ico.1 hk
      have : (m:ℝ) + 1 ≤ k := by exact_mod_cast (show m + 1 ≤ k by omega)
      rw [clamp_eq_zero (by linarith), zero_smul]
    · intro h
      exact absurd (Finset.mem_Ico.2 ⟨le_rfl, hlt⟩) h

/-- The piecewise linear interpolation agrees with its finite-sum formula on `[-L, L]`. -/
theorem _root_.Sheffield.interpSum_eq_linInterp (a : ℤ → ℝ × ℝ) (L : ℕ) (t : ℝ) (ht : |t| ≤ L) :
    interpSum a L t = linInterp a t := by
  unfold interpSum linInterp
  rcases le_or_gt 0 t with h0 | h0
  · have hz : ∑ k ∈ Finset.range L, clamp01 (-t - k) • (a (-(k:ℤ)) - a (-(k:ℤ) - 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      rw [clamp_eq_zero (by linarith), zero_smul]
    rw [hz, sub_zero]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊t⌋₊ := ⟨_, rfl⟩
    have hm1 : (m:ℝ) ≤ t := hm ▸ Nat.floor_le h0
    have hm2 : t < m + 1 := hm ▸ Nat.lt_floor_add_one t
    have hfl : ⌊t⌋ = (m:ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨hm1, hm2⟩
    have hfr : Int.fract t = t - m := by rw [Int.fract, hfl]; simp
    have := sum_clamp a L m t hm1 hm2 (by rwa [abs_of_nonneg h0] at ht)
    rw [this, hfr, hfl]
    module
  · have hz : ∑ k ∈ Finset.range L, clamp01 (t - k) • (a ((k:ℤ)+1) - a k) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      rw [clamp_eq_zero (by linarith), zero_smul]
    rw [hz, add_zero]
    have hs : -t ≤ L := by rw [abs_of_neg h0] at ht; exact ht
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊-t⌋₊ := ⟨_, rfl⟩
    have hm1 : (m:ℝ) ≤ -t := hm ▸ Nat.floor_le (by linarith)
    have hm2 : -t < m + 1 := hm ▸ Nat.lt_floor_add_one (-t)
    have key := sum_clamp (fun j : ℤ => a (-j)) L m (-t) hm1 hm2 hs
    have e : ∑ k ∈ Finset.range L, clamp01 (-t - k) • (a (-(k:ℤ)) - a (-(k:ℤ) - 1)) =
        -∑ k ∈ Finset.range L, clamp01 (-t - k) •
          ((fun j : ℤ => a (-j)) ((k:ℤ)+1) - (fun j : ℤ => a (-j)) k) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      have h1 : a (-((k:ℤ)+1)) = a (-(k:ℤ) - 1) := by congr 1; ring
      simp only [h1, ← smul_neg, neg_sub]
    rw [e, key]
    rcases eq_or_lt_of_le hm1 with heq | hlt
    · have hfl : ⌊t⌋ = -(m:ℤ) := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have hfr : Int.fract t = 0 := by rw [Int.fract, hfl]; push_cast; linarith
      rw [hfr, hfl]
      have : (-t - m : ℝ) = 0 := by linarith
      simp only [this, zero_smul, neg_zero, sub_zero, sub_neg_eq_add, zero_add]
      simp
    · have hfl : ⌊t⌋ = -(m:ℤ) - 1 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have hfr : Int.fract t = t + m + 1 := by rw [Int.fract, hfl]; push_cast; ring
      have h2 : a (-(m:ℤ) - 1 + 1) = a (-(m:ℤ)) := by congr 1; ring
      have h3 : a (-((m:ℤ)+1)) = a (-(m:ℤ) - 1) := by congr 1; ring
      rw [hfr, hfl, h2, neg_zero]
      simp only [h3]
      module

/-- `rescaledPath X ε T` really is `t ↦ ε A_{t/ε²}` on `[-T, T]`. -/
theorem _root_.Sheffield.rescaledPath_apply (X : Seq) {ε T : ℝ} (hε : ε ≠ 0) (t : Set.Icc (-T) T) :
    rescaledPath X ε T t = ε • Apath X ((t : ℝ) / ε ^ 2) := by
  show ε • interpSum (Aint X) (⌈T / ε ^ 2⌉₊ + 1) ((t:ℝ) / ε ^ 2) = _
  have hε2 : 0 < ε^2 := by positivity
  rw [Apath, interpSum_eq_linInterp]
  rw [abs_div, abs_of_pos hε2, div_le_iff₀ hε2]
  have h1 : |(t:ℝ)| ≤ T := abs_le.2 ⟨t.2.1, t.2.2⟩
  have h2 : T / ε^2 ≤ ⌈T/ε^2⌉₊ := Nat.le_ceil _
  have h3 : T ≤ (⌈T/ε^2⌉₊ : ℝ) * ε^2 := (div_le_iff₀ hε2).1 h2
  push_cast
  nlinarith

/-! ## Measure preservation -/

lemma symLaw_map_swap (p : unitInterval) : (symLaw p).map Sym.swap = symLaw p := by
  have hm : Measurable Sym.swap := Measurable.of_discrete
  unfold symLaw
  rw [Measure.map_add _ _ hm, Measure.map_add _ _ hm, Measure.map_add _ _ hm,
    Measure.map_add _ _ hm]
  simp only [Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, Sym.swap, Burger.swap]
  abel

/-- Symmetry: the H/C swap preserves `μ`. -/
theorem _root_.Sheffield.measurePreserving_swapSeq (p : unitInterval) :
    MeasurePreserving swapSeq (mu p) (mu p) := by
  have hm : Measurable Sym.swap := Measurable.of_discrete
  refine ⟨measurable_pi_iff.2 (fun n => hm.comp (measurable_pi_apply n)), ?_⟩
  unfold mu
  have := Measure.infinitePi_map_pi (μ := fun _ : ℤ => symLaw p) (f := fun _ => Sym.swap)
    (fun _ => hm)
  simp only [symLaw_map_swap] at this
  exact this

/-- Stationarity: the shift preserves `μ`. -/
theorem _root_.Sheffield.measurePreserving_shiftSeq (p : unitInterval) :
    MeasurePreserving shiftSeq (mu p) (mu p) := by
  refine ⟨measurable_pi_iff.2 (fun n => measurable_pi_apply (n+1)), ?_⟩
  unfold mu
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => symLaw p)
    (f := fun n : ℤ => n + 1) (add_left_injective 1)

/-! ## Matching -/

lemma flatMap_single {α β : Type*} (f : α → β) (l : List α) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, ih]

lemma segment_eq_range (X : Seq) (a b : ℤ) :
    segment X a b = (List.range (b - a + 1).toNat).map (fun i : ℕ => X (a + i)) := by
  unfold segment
  simp [flatMap_single]

lemma pairs_lt (w : List Sym) : ∀ pr ∈ (matchRun w).pairs, pr.1 < pr.2 ∧ pr.2 < w.length := by
  induction w using List.reverseRecOn with
  | nil => intro pr h; simp [matchRun, MState.init] at h
  | append_singleton w x ih =>
    intro pr hpr
    rw [matchRun_snoc] at hpr
    have hBd := Bd_matchRun w
    have key : ∀ o : Demand, pr ∈ ((matchRun w).fill w.length o).pairs →
        pr.1 < pr.2 ∧ pr.2 < w.length + 1 := by
      intro o ho
      rcases fillM_cases (matchRun w) w.length o with ⟨e, -⟩ | ⟨j, b, l1, l2, hb, e, -, -⟩
      · rw [e] at ho
        have ho' : pr ∈ (matchRun w).pairs := ho
        have := ih pr ho'
        exact ⟨this.1, by omega⟩
      · rw [e] at ho
        have ho' : pr ∈ (matchRun w).pairs ++ [(j, w.length)] := ho
        rcases List.mem_append.1 ho' with ho | ho
        · have := ih pr ho
          exact ⟨this.1, by omega⟩
        · simp only [List.mem_singleton] at ho
          subst ho
          have hj : (j, b) ∈ (matchRun w).stack := by rw [hb]; simp
          exact ⟨hBd.2.1 _ hj, by simp⟩
    simp only [List.length_append, List.length_singleton]
    cases x with
    | burger b =>
      have hpr' : pr ∈ (matchRun w).pairs := hpr
      have := ih pr hpr'
      exact ⟨this.1, by omega⟩
    | order b => exact key (.ord b) hpr
    | flex => exact key .flex hpr

lemma finMatch_unique_left (w : List Sym) :
    ∀ {i i' j : ℕ}, FinMatch w i j → FinMatch w i' j → i = i' := by
  induction w using List.reverseRecOn with
  | nil => intro i i' j h; simp [FinMatch, matchRun, MState.init] at h
  | append_singleton w x ih =>
    intro i i' j h h'
    unfold FinMatch at h h' ih
    rw [matchRun_snoc] at h h'
    have hBd := Bd_matchRun w
    rcases step_pairs (matchRun w) x w.length with e | ⟨j0, e⟩
    · rw [e] at h h'; exact ih h h'
    · rw [e] at h h'
      rcases List.mem_append.1 h with h1 | h1 <;> rcases List.mem_append.1 h' with h2 | h2
      · exact ih h1 h2
      · simp only [List.mem_singleton, Prod.mk.injEq] at h2
        have := (hBd.1 _ h1).2
        simp only [] at this
        omega
      · simp only [List.mem_singleton, Prod.mk.injEq] at h1
        have := (hBd.1 _ h2).2
        simp only [] at this
        omega
      · simp only [List.mem_singleton, Prod.mk.injEq] at h1 h2
        omega

/-- **U2, part (c')**: matches are unique from the order side. -/
theorem _root_.Sheffield.isMatch_unique_left (X : Seq) {m m' n : ℤ} (h : IsMatch X m n) (h' : IsMatch X m' n) :
    m = m' := by
  have h1 := h.1
  have h2 := h'.1
  have e1 := (isMatch_iff_finMatch X (m' := min m m') (n' := n) (min_le_left _ _) h1 le_rfl).1 h
  have e2 := (isMatch_iff_finMatch X (m' := min m m') (n' := n) (min_le_right _ _) h2 le_rfl).1 h'
  have := finMatch_unique_left _ e1 e2
  omega

lemma segN_congr (X X' : Seq) (a : ℤ) (k : ℕ) (h : ∀ i : ℕ, i < k → X (a + i) = X' (a + i)) :
    segN X a k = segN X' a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [segN_succ_right, segN_succ_right, ih (fun i hi => h i (by omega)), h k (by omega)]

lemma window_congr {X X' : Seq} {m n : ℤ} (h : ∀ k, m ≤ k → k ≤ n → X k = X' k) {n' : ℤ}
    (hn' : n' ≤ n) : window X m n' = window X' m n' := by
  unfold window
  rw [segment_eq_segN, segment_eq_segN,
    segN_congr X X' m _ (fun i hi => h _ (by omega) (by omega))]

/-- **U2, part (b)** (l.249): the match relation on `[m,n]` does not depend on `X(k)` for `k < m`
or `k > n`. -/
theorem _root_.Sheffield.isMatch_congr {X X' : Seq} {m n : ℤ} (h : ∀ k, m ≤ k → k ≤ n → X k = X' k) :
    IsMatch X m n ↔ IsMatch X' m n := by
  have key : ∀ {X X' : Seq}, (∀ k, m ≤ k → k ≤ n → X k = X' k) →
      IsMatch X m n → IsMatch X' m n := by
    intro X X' h ⟨hmn, b, hb, h1, h2⟩
    refine ⟨hmn, b, ?_, ?_, ?_⟩
    · rw [← h m le_rfl hmn.le]; exact hb
    · rw [← window_congr h le_rfl]; exact h1
    · intro n' h3 h4
      rw [← window_congr h h4.le]; exact h2 n' h3 h4
  exact ⟨key h, key (fun k a b => (h k a b).symm)⟩

lemma finMatched_iff (X : Seq) (a b k : ℤ) (hk : a ≤ k) (hkb : k ≤ b) :
    FinMatched (segment X a b) (k - a).toNat ↔ ∃ l, a ≤ l ∧ l ≤ b ∧ Matched X k l := by
  have hlen := segment_length X a b
  constructor
  · rintro ⟨j, hj | hj⟩
    · have h1 := pairs_lt _ _ hj
      simp only [] at h1
      rw [hlen] at h1
      have hlt : k < a + j := by omega
      refine ⟨a + j, by omega, by omega, Or.inl ?_⟩
      refine (isMatch_iff_finMatch X (m' := a) (n' := b) hk hlt (by omega)).2 ?_
      rw [show (a + (j:ℤ) - a).toNat = j by omega]
      exact hj
    · have h1 := pairs_lt _ _ hj
      simp only [] at h1
      rw [hlen] at h1
      have hlt : a + j < k := by omega
      refine ⟨a + j, by omega, by omega, Or.inr ?_⟩
      refine (isMatch_iff_finMatch X (m' := a) (n' := b) (by omega) hlt hkb).2 ?_
      rw [show (a + (j:ℤ) - a).toNat = j by omega]
      exact hj
  · rintro ⟨l, hal, hlb, h | h⟩
    · exact ⟨_, Or.inl ((isMatch_iff_finMatch X (m' := a) (n' := b) hk h.1 hlb).1 h)⟩
    · exact ⟨_, Or.inr ((isMatch_iff_finMatch X (m' := a) (n' := b) hal h.1 hkb).1 h)⟩

lemma zipIdx_range_map (g : ℕ → Sym) (n : ℕ) :
    ((List.range n).map g).zipIdx = (List.range n).map (fun i => (g i, i)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_zipIdx]

lemma zipIdx_filter_map (w : List Sym) (g : ℕ → Sym) (n : ℕ) (hw : w = (List.range n).map g)
    (p : Sym × ℕ → Bool) :
    ((w.zipIdx.filter p).map Prod.fst) = ((List.range n).filter (fun i => p (g i, i))).map g := by
  subst hw
  rw [zipIdx_range_map, List.filter_map, List.map_map]
  rfl

lemma segIdx_filter_map (a b : ℤ) (p : ℤ → Bool) (h : ℤ → Sym) :
    ((segIdx a b).filter p).map h =
      ((List.range (b - a + 1).toNat).filter (fun i : ℕ => p (a + i))).map
        (fun i : ℕ => h (a + i)) := by
  have e : segIdx a b = (List.range (b - a + 1).toNat).map (fun i : ℕ => a + (i:ℤ)) := by
    unfold segIdx
    simp [flatMap_single]
  rw [e, List.filter_map, List.map_map]
  rfl

open scoped Classical in
/-- **P3** (`p.finiteunmatched`, l.290). `X(a,b)` consists of the orders `X(k)`, `k ∈ [a,b]`,
with `φ(k) ∉ [a,b]`, followed by the burgers `X(k)`, `k ∈ [a,b]`, with `φ(k) ∉ [a,b]`. Each
group is listed in order of appearance. -/
theorem _root_.Sheffield.window_toWord_eq_unmatched (X : Seq) (a b : ℤ) :
    (window X a b).toWord =
      ((segIdx a b).filter fun k =>
          !(X k).isBurger && decide (¬ ∃ l, a ≤ l ∧ l ≤ b ∧ Matched X k l)).map X ++
      ((segIdx a b).filter fun k =>
          (X k).isBurger && decide (¬ ∃ l, a ≤ l ∧ l ≤ b ∧ Matched X k l)).map X := by
  have h := reduce_toWord_eq_unmatched (segment X a b)
  refine h.trans ?_
  rw [zipIdx_filter_map (segment X a b) (fun i : ℕ => X (a + i)) (b - a + 1).toNat (segment_eq_range _ _ _),
    zipIdx_filter_map (segment X a b) (fun i : ℕ => X (a + i)) (b - a + 1).toNat (segment_eq_range _ _ _),
    segIdx_filter_map, segIdx_filter_map]
  have e1 : (List.range (b - a + 1).toNat).filter (fun i : ℕ =>
      (!(X (a + i)).isBurger && decide (¬ FinMatched (segment X a b) i))) =
      (List.range (b - a + 1).toNat).filter (fun i : ℕ =>
      (!(X (a + i)).isBurger && decide (¬ ∃ l, a ≤ l ∧ l ≤ b ∧ Matched X (a + i) l))) := by
    apply List.filter_congr
    intro i hi
    have hi' := List.mem_range.1 hi
    have hiff := finMatched_iff X a b (a + i) (by omega) (by omega)
    rw [show (a + (i:ℤ) - a).toNat = i by omega] at hiff
    simp only [hiff]
  have e2 : (List.range (b - a + 1).toNat).filter (fun i : ℕ =>
      ((X (a + i)).isBurger && decide (¬ FinMatched (segment X a b) i))) =
      (List.range (b - a + 1).toNat).filter (fun i : ℕ =>
      ((X (a + i)).isBurger && decide (¬ ∃ l, a ≤ l ∧ l ≤ b ∧ Matched X (a + i) l))) := by
    apply List.filter_congr
    intro i hi
    have hi' := List.mem_range.1 hi
    have hiff := finMatched_iff X a b (a + i) (by omega) (by omega)
    rw [show (a + (i:ℤ) - a).toNat = i by omega] at hiff
    simp only [hiff]
  simp only []
  rw [e1, e2]

/-! ## `Y` and matching -/

lemma Y_of_ne_flex (X : Seq) (k : ℤ) (h : X k ≠ .flex) : Y X k = X k := by
  unfold Y
  cases hx : X k <;> simp_all

lemma Y_flex_none (X : Seq) (k : ℤ) (hk : X k = .flex) (h : ¬ ∃ n, Matched X k n) :
    Y X k = .flex := by
  simp [Y, hk, phi, h]

lemma flex_match_left {X : Seq} {k n : ℤ} (hk : X k = .flex) (h : Matched X k n) :
    IsMatch X n k := by
  rcases h with h | h
  · obtain ⟨_, b', hb', _⟩ := h
    rw [hk] at hb'
    cases hb'
  · exact h

lemma Y_flex_some (X : Seq) (k m : ℤ) (b : Burger) (hk : X k = .flex) (hm : IsMatch X m k)
    (hb : X m = .burger b) : Y X k = .order b := by
  have hex : ∃ n, Matched X k n := ⟨m, Or.inr hm⟩
  have hn : IsMatch X hex.choose k := flex_match_left hk hex.choose_spec
  have := isMatch_unique_left X hn hm
  simp [Y, hk, phi, hex, this, hb]

lemma isBurger_Y (X : Seq) (k : ℤ) : (Y X k).isBurger = (X k).isBurger := by
  rcases hx : X k with b | b | _
  · rw [Y_of_ne_flex X k (by simp [hx]), hx]
  · rw [Y_of_ne_flex X k (by simp [hx]), hx]
  · by_cases hex : ∃ n, Matched X k n
    · obtain ⟨n, hn⟩ := hex
      have h1 := flex_match_left hx hn
      obtain ⟨b, hb⟩ : ∃ b, X n = .burger b := by
        obtain ⟨_, b, hb, _⟩ := h1
        exact ⟨b, hb⟩
      rw [Y_flex_some X k n b hx h1 hb]
      rfl
    · rw [Y_flex_none X k hx hex]

lemma isMatch_iff_Sf (X : Seq) (a m : ℤ) (t : ℕ) (hm : a ≤ m) (hmt : m < a + t) :
    IsMatch X m (a + t) ↔ ((m - a).toNat, t) ∈ (Sf X a (t+1)).pairs := by
  rw [isMatch_iff_finMatch X (m' := a) (n' := a + t) hm hmt le_rfl]
  have e : (a + (t:ℤ) - a + 1).toNat = t + 1 := by omega
  have e2 : (a + (t:ℤ) - a).toNat = t := by omega
  unfold FinMatch Sf
  rw [segment_eq_segN, e, e2]

lemma step_flex (s : MState) (N : ℕ) : s.step (.flex, N) = s.fill N .flex := rfl
lemma step_ord (s : MState) (N : ℕ) (b : Burger) : s.step (.order b, N) = s.fill N (.ord b) := rfl

lemma fill_sp (s s' : MState) (hs : s.stack = s'.stack ∧ s.pairs = s'.pairs) (N : ℕ)
    (o : Demand) :
    (s.fill N o).stack = (s'.fill N o).stack ∧ (s.fill N o).pairs = (s'.fill N o).pairs := by
  unfold MState.fill
  rw [hs.1]
  rcases extractLast (fun q : ℕ × Burger => o.fills q.2) s'.stack with _ | ⟨⟨j, _⟩, st'⟩
  · simp [hs.2, hs.1]
  · simp [hs.2]

lemma fill_top (s : MState) (N : ℕ) (o : Demand) (l1 : List (ℕ × Burger)) (j : ℕ) (b : Burger)
    (hs : s.stack = l1 ++ [(j, b)]) (ho : o.fills b = true) :
    s.fill N o = ⟨s.orders, l1, s.pairs ++ [(j, N)]⟩ := by
  unfold MState.fill
  rw [hs, extractLast_concat]
  simp [ho]

lemma fill_empty (s : MState) (N : ℕ) (o : Demand) (hs : s.stack = []) :
    s.fill N o = ⟨s.orders ++ [(N, o)], [], s.pairs⟩ := by
  unfold MState.fill
  rw [hs]
  simp [extractLast]

lemma Ypairs (X : Seq) (a : ℤ) : ∀ t : ℕ,
    (Sf (Y X) a t).stack = (Sf X a t).stack ∧ (Sf (Y X) a t).pairs = (Sf X a t).pairs := by
  intro t
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    rw [Sf_succ, Sf_succ]
    rcases hx : X (a + t) with b | c | _
    · rw [Y_of_ne_flex X _ (by rw [hx]; simp), hx]
      simp [MState.step, ih.1, ih.2]
    · rw [Y_of_ne_flex X _ (by rw [hx]; simp), hx]
      exact fill_sp _ _ ih t (.ord c)
    · by_cases hex : ∃ n, Matched X (a + t) n
      swap
      · rw [Y_flex_none X _ hx hex]
        exact fill_sp _ _ ih t .flex
      obtain ⟨n, hn⟩ := hex
      have hmk := flex_match_left hx hn
      obtain ⟨b, hb⟩ : ∃ b, X n = .burger b := by
        obtain ⟨_, b, hb, _⟩ := hmk
        exact ⟨b, hb⟩
      rw [Y_flex_some X _ n b hx hmk hb, step_flex, step_ord]
      have hlt : n < a + t := hmk.1
      by_cases han : a ≤ n
      · have hpair : ((n - a).toNat, t) ∈ (Sf X a (t+1)).pairs :=
          (isMatch_iff_Sf X a n t han hlt).1 hmk
        rw [Sf_succ, hx, step_flex] at hpair
        rcases fillM_cases (Sf X a t) t .flex with ⟨e, -⟩ | ⟨j, b', l1, l2, hb', e, -, hl2⟩
        · exfalso
          rw [e] at hpair
          have hp' : ((n - a).toNat, t) ∈ (Sf X a t).pairs := hpair
          have := ((Bd_Sf X a t).1 _ hp').2
          simp only [] at this
          omega
        · rw [e] at hpair
          have hl2' : l2 = [] := by
            cases l2 with
            | nil => rfl
            | cons q l2' =>
              have := hl2 q (by simp)
              simp [Demand.fills] at this
          subst hl2'
          have hp' : ((n - a).toNat, t) ∈ (Sf X a t).pairs ++ [(j, t)] := hpair
          rcases List.mem_append.1 hp' with h1 | h1
          · exfalso
            have := ((Bd_Sf X a t).1 _ h1).2
            simp only [] at this
            omega
          · simp only [List.mem_singleton, Prod.mk.injEq] at h1
            have hjt : j < t := (Bd_Sf X a t).2.1 (j, b') (by rw [hb']; simp)
            have hmem : (j, b') ∈ (matchRun (segN X a t)).stack := by
              show (j, b') ∈ (Sf X a t).stack
              rw [hb']; simp
            have hget := stack_getElem (segN X a t) j b' hmem
            rw [segN_getElem X a t j hjt] at hget
            have hXn : X n = .burger b' := by
              have : a + (j:ℤ) = n := by omega
              rw [← this]
              exact Option.some.inj hget
            have hbb : b' = b := by
              rw [hb] at hXn
              exact (Sym.burger.inj hXn).symm
            subst hbb
            have hs1 : (Sf X a t).stack = l1 ++ [(j, b')] := by rw [hb']
            have hs2 : (Sf (Y X) a t).stack = l1 ++ [(j, b')] := by rw [ih.1, hs1]
            rw [fill_top _ t .flex l1 j b' hs1 (by simp [Demand.fills]),
              fill_top _ t (.ord b') l1 j b' hs2 (by simp [Demand.fills])]
            exact ⟨rfl, by simp [ih.2]⟩
      · have hstk : (Sf X a t).stack = [] := by
          rcases fillM_cases (Sf X a t) t .flex with ⟨e, h1⟩ | ⟨j, b', l1, l2, hb', e, -, -⟩
          · rcases hl : (Sf X a t).stack with _ | ⟨q, l⟩
            · rfl
            · exfalso
              have := h1 q (by rw [hl]; simp)
              simp [Demand.fills] at this
          · exfalso
            have hmem : (j, t) ∈ (Sf X a (t+1)).pairs := by
              rw [Sf_succ, hx, step_flex, e]; simp
            have hjt : j < t := (Bd_Sf X a t).2.1 (j, b') (by rw [hb']; simp)
            have h2 := (isMatch_iff_Sf X a (a + j) t (by omega) (by omega)).2
              (by rw [show (a + (j:ℤ) - a).toNat = j by omega]; exact hmem)
            have := isMatch_unique_left X h2 hmk
            omega
        rw [fill_empty _ t _ hstk, fill_empty _ t (.ord b) (ih.1.trans hstk)]
        exact ⟨rfl, ih.2⟩

lemma Y_finMatched (X : Seq) (a b : ℤ) (i : ℕ) :
    FinMatched (segment (Y X) a b) i ↔ FinMatched (segment X a b) i := by
  have h := (Ypairs X a (b - a + 1).toNat).2
  have h' : (matchRun (segment (Y X) a b)).pairs = (matchRun (segment X a b)).pairs := h
  unfold FinMatched FinMatch
  rw [h']

open scoped Classical in
/-- **D1, part (e)** (l.318): `Y(a,b)` is `X(a,b)` with each `F` replaced by the corresponding
`c` or `h`. This is stated using the unmatched-symbol description of P3. -/
theorem _root_.Sheffield.reduce_segment_Y (X : Seq) (a b : ℤ) :
    (reduce (segment (Y X) a b)).toWord =
      ((segIdx a b).filter fun k =>
          !(X k).isBurger && decide (¬ ∃ l, a ≤ l ∧ l ≤ b ∧ Matched X k l)).map (Y X) ++
      ((segIdx a b).filter fun k =>
          (X k).isBurger && decide (¬ ∃ l, a ≤ l ∧ l ≤ b ∧ Matched X k l)).map (Y X) := by
  have h := reduce_toWord_eq_unmatched (segment (Y X) a b)
  refine h.trans ?_
  rw [zipIdx_filter_map (segment (Y X) a b) (fun i : ℕ => Y X (a + i)) (b - a + 1).toNat (segment_eq_range _ _ _),
    zipIdx_filter_map (segment (Y X) a b) (fun i : ℕ => Y X (a + i)) (b - a + 1).toNat (segment_eq_range _ _ _),
    segIdx_filter_map, segIdx_filter_map]
  have e1 : (List.range (b - a + 1).toNat).filter (fun i : ℕ =>
      (!(Y X (a + i)).isBurger && decide (¬ FinMatched (segment (Y X) a b) i))) =
      (List.range (b - a + 1).toNat).filter (fun i : ℕ =>
      (!(X (a + i)).isBurger && decide (¬ ∃ l, a ≤ l ∧ l ≤ b ∧ Matched X (a + i) l))) := by
    apply List.filter_congr
    intro i hi
    have hi' := List.mem_range.1 hi
    have hiff := finMatched_iff X a b (a + i) (by omega) (by omega)
    rw [show (a + (i:ℤ) - a).toNat = i by omega] at hiff
    simp only [isBurger_Y, Y_finMatched, hiff]
  have e2 : (List.range (b - a + 1).toNat).filter (fun i : ℕ =>
      ((Y X (a + i)).isBurger && decide (¬ FinMatched (segment (Y X) a b) i))) =
      (List.range (b - a + 1).toNat).filter (fun i : ℕ =>
      ((X (a + i)).isBurger && decide (¬ ∃ l, a ≤ l ∧ l ≤ b ∧ Matched X (a + i) l))) := by
    apply List.filter_congr
    intro i hi
    have hi' := List.mem_range.1 hi
    have hiff := finMatched_iff X a b (a + i) (by omega) (by omega)
    rw [show (a + (i:ℤ) - a).toNat = i by omega] at hiff
    simp only [isBurger_Y, Y_finMatched, hiff]
  simp only []
  rw [e1, e2]

/-! ## V1 -/

/-- **V1, list form** (e.diswordlength, l.381). Suppose `v` reduces to a word with no burger,
and `x :: v` reduces to a word with a burger. Then `x` is a burger `b`, and the reduced word is
`k` orders of the opposite type followed by `b`. -/
theorem _root_.Sheffield.first_burger_word (x : Sym) (v : List Sym) (hv : (reduce v).burgers = [])
    (hx : (reduce (x :: v)).burgers ≠ []) :
    ∃ (b : Burger) (k : ℕ), x = .burger b ∧
      reduce (x :: v) = ⟨List.replicate k (.ord b.swap), [b]⟩ := by
  rw [← stepLeft_reduce] at hx ⊢
  generalize reduce v = r at hv hx ⊢
  obtain ⟨os, bs⟩ := r
  simp only [] at hv
  subst hv
  cases x with
  | burger b =>
    rcases hxe : extractFirst (fun o : Demand => o.fills b) os with _ | ⟨o, os'⟩
    · have hall := extractFirst_none _ _ hxe
      refine ⟨b, os.length, rfl, ?_⟩
      simp only [Reduced.stepLeft, hxe]
      have : os = List.replicate os.length (Demand.ord b.swap) := by
        rw [List.eq_replicate_iff]
        refine ⟨rfl, fun y hy => ?_⟩
        have := hall y hy
        cases y with
        | flex => simp [Demand.fills] at this
        | ord c => cases b <;> cases c <;> simp_all [Demand.fills, Burger.swap]
      rw [← this]
    · simp [Reduced.stepLeft, hxe] at hx
  | order c => simp [Reduced.stepLeft] at hx
  | flex => simp [Reduced.stepLeft] at hx

lemma segment_cons (X : Seq) (a b : ℤ) (h : a ≤ b) :
    segment X a b = X a :: segment X (a + 1) b := by
  rw [segment_eq_segN, segment_eq_segN,
    show (b - a + 1).toNat = (b - (a + 1) + 1).toNat + 1 by omega, segN_succ_left]

lemma noflex_map (X : Seq) (l : List ℤ) (hl : Sym.flex ∉ l.map X) : l.map (Y X) = l.map X :=
  List.map_congr_left (fun k hk => Y_of_ne_flex X k (fun hf => hl (List.mem_map.2 ⟨k, hk, hf⟩)))

lemma YW (X : Seq) (a b : ℤ) (h : Sym.flex ∉ (window X a b).toWord) :
    (reduce (segment (Y X) a b)).toWord = (window X a b).toWord := by
  rw [reduce_segment_Y]
  rw [window_toWord_eq_unmatched] at h ⊢
  simp only [List.mem_append, not_or] at h
  rw [noflex_map X _ h.1, noflex_map X _ h.2]

/-- **V1** (e.diswordlength, l.381): `|X(-J,-1)| = |𝒟(-J,-1)| = 2 - 𝒞(-J,-1)` on the event that
`J` is finite. -/
theorem _root_.Sheffield.diswordlength (X : Seq)
    (hJ : ∃ j : ℕ, 1 ≤ j ∧ (window X (-(j : ℤ)) (-1)).burgers ≠ []) :
    ((window X (-(Jtime X : ℤ)) (-1)).length : ℤ) = |disSeg X (-(Jtime X : ℤ)) (-1)| ∧
    ((window X (-(Jtime X : ℤ)) (-1)).length : ℤ) = 2 - couSeg X (-(Jtime X : ℤ)) (-1) := by
  have hmem : Jtime X ∈ {j : ℕ | 1 ≤ j ∧ (window X (-(j : ℤ)) (-1)).burgers ≠ []} :=
    Nat.sInf_mem hJ
  obtain ⟨J, hJd⟩ : ∃ J, J = Jtime X := ⟨_, rfl⟩
  rw [← hJd] at hmem ⊢
  obtain ⟨hJ1, hJb⟩ := hmem
  obtain ⟨J', hJ'⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  have hmin : (window X (-(J' : ℤ)) (-1)).burgers = [] := by
    by_cases h0 : J' = 0
    · subst h0
      have : segment X (-((0:ℕ):ℤ)) (-1) = [] := by
        rw [segment_eq_range]; simp
      have h2 : window X (-((0:ℕ):ℤ)) (-1) = Reduced.empty := by
        unfold window; rw [this]; rfl
      rw [h2]; rfl
    · have hlt : J' < sInf {j : ℕ | 1 ≤ j ∧ (window X (-(j : ℤ)) (-1)).burgers ≠ []} := by
        have : J' < J := by omega
        rw [hJd] at this
        exact this
      have := Nat.notMem_of_lt_sInf hlt
      simp only [Set.mem_setOf_eq, not_and, not_not] at this
      exact this (by omega)
  have hseg : segment X (-(J:ℤ)) (-1) = X (-(J:ℤ)) :: segment X (-(J':ℤ)) (-1) := by
    rw [segment_cons X _ _ (by omega)]
    have : -(J:ℤ) + 1 = -(J':ℤ) := by rw [hJ']; push_cast; ring
    rw [this]
  have hx : (reduce (X (-(J:ℤ)) :: segment X (-(J':ℤ)) (-1))).burgers ≠ [] := by
    unfold window at hJb
    rwa [hseg] at hJb
  obtain ⟨b, k, hxb, hred⟩ := first_burger_word _ _ hmin hx
  have hW : window X (-(J:ℤ)) (-1) = ⟨List.replicate k (.ord b.swap), [b]⟩ := by
    unfold window
    rw [hseg]
    exact hred
  have hnf : Sym.flex ∉ (window X (-(J:ℤ)) (-1)).toWord := by
    rw [hW]
    simp [Reduced.toWord, List.mem_replicate, Demand.toSym]
  have hYW := YW X (-(J:ℤ)) (-1) hnf
  unfold disSeg couSeg
  rw [hYW, hW]
  cases b <;> constructor <;>
    simp [discW, cntW, Reduced.toWord, Reduced.length, Burger.swap, Sym.disc, Sym.cnt,
      Demand.toSym, List.sum_replicate] <;>
    first
    | omega
    | (rw [abs_of_nonneg (by omega)])
    | (rw [abs_of_nonpos (by omega)]; omega)

/-! ## U4 -/

lemma mem_toWord_flex (r : Reduced) : Sym.flex ∈ r.toWord ↔ Demand.flex ∈ r.orders := by
  constructor
  · intro h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨d, hd, he⟩ := List.mem_map.1 h
      cases d with
      | ord c => simp [Demand.toSym] at he
      | flex => exact hd
    · obtain ⟨b, -, he⟩ := List.mem_map.1 h
      cases he
  · intro h
    exact List.mem_append_left _ (List.mem_map.2 ⟨.flex, h, rfl⟩)

lemma orders_cnt (os : List Demand) :
    (os.map fun d => Sym.cnt d.toSym).sum = -(os.length : ℤ) := by
  induction os with
  | nil => simp
  | cons d os ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons]
    cases d <;> simp [Sym.cnt, Demand.toSym] <;> omega

lemma burgers_cnt (bs : List Burger) :
    (bs.map fun b => Sym.cnt (.burger b)).sum = bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons]
    simp [Sym.cnt] <;> omega

lemma step_orders_flex (r : Reduced) (x : Sym) (h : Demand.flex ∈ (r.step x).orders) :
    Demand.flex ∈ r.orders ∨ (x = .flex ∧ r.step x = ⟨r.orders ++ [.flex], []⟩) := by
  cases x with
  | burger b => left; simpa [Reduced.step] using h
  | order c =>
    left
    rcases fill_cases r (.ord c) with ⟨h1, -⟩ | ⟨y, l1, l2, hb, h1, -, -⟩
    · have h' : Demand.flex ∈ r.orders ++ [.ord c] := by
        have : (r.step (.order c)) = r.fill (.ord c) := rfl
        rw [this, h1] at h
        exact h
      rcases List.mem_append.1 h' with h'' | h''
      · exact h''
      · simp at h''
    · have : (r.step (.order c)) = r.fill (.ord c) := rfl
      rw [this, h1] at h
      exact h
  | flex =>
    rcases fill_cases r .flex with ⟨h1, h2⟩ | ⟨y, l1, l2, hb, h1, -, -⟩
    · right
      refine ⟨rfl, ?_⟩
      have : (r.step .flex) = r.fill .flex := rfl
      rw [this, h1]
      have hb : r.burgers = [] := by
        rcases hh : r.burgers with _ | ⟨y, l⟩
        · rfl
        · have := h2 y (by rw [hh]; simp)
          simp [Demand.fills] at this
      rw [hb]
    · left
      have : (r.step .flex) = r.fill .flex := rfl
      rw [this, h1] at h
      exact h

lemma flex_neg_prefix : ∀ w : List Sym, Sym.flex ∈ (reduce w).toWord →
    ∃ j ≤ w.length, cntW (w.take j) < 0 := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro h; simp [reduce, Reduced.empty, Reduced.toWord] at h
  | append_singleton w x ih =>
    intro h
    rw [reduce_snoc, mem_toWord_flex] at h
    by_cases hold : Sym.flex ∈ (reduce w).toWord
    · obtain ⟨j, hj, hc⟩ := ih hold
      refine ⟨j, by simp; omega, ?_⟩
      rwa [List.take_append_of_le_length hj]
    · rw [mem_toWord_flex] at hold
      refine ⟨(w ++ [x]).length, le_rfl, ?_⟩
      rw [List.take_length, ← cntW_reduce (w ++ [x]), reduce_snoc]
      rcases step_orders_flex _ _ h with h1 | ⟨-, he⟩
      · exact absurd h1 hold
      · rw [he]
        show sumW Sym.cnt _ < 0
        rw [sumW_toWord]
        rw [List.map_append, List.sum_append, orders_cnt]
        simp [Demand.toSym, Sym.cnt] <;> omega

lemma segment_one_natCast (X : Seq) (K : ℕ) : segment X 1 (K:ℤ) = segN X 1 K := by
  rw [segment_eq_segN]; congr 1; omega

lemma take_segN (X : Seq) (a : ℤ) (K j : ℕ) (h : j ≤ K) :
    (segN X a K).take j = segN X a j := by
  have := segN_add X a j (K - j)
  rw [show j + (K - j) = K by omega] at this
  rw [this, List.take_left' (segN_length X a j)]

lemma segment_succ_natCast (X : Seq) (K : ℕ) : segment X 1 ((K:ℤ) + 1) = segN X 1 (K + 1) := by
  have := segment_one_natCast X (K + 1)
  push_cast at this
  exact this

/-- **U4(a)** (l.465): `E` contains no `F`. This is deterministic on the event `K < ∞`. -/
theorem _root_.Sheffield.excursion_no_flex (X : Seq) (hK : ∃ k : ℕ, cntW (segment X 1 (k + 1)) < 0) :
    Sym.flex ∉ (excursion X).toWord := by
  intro h
  unfold excursion window at h
  rw [segment_one_natCast] at h
  obtain ⟨j, hj, hc⟩ := flex_neg_prefix _ h
  rw [segN_length] at hj
  rw [take_segN X 1 _ j hj] at hc
  have hKmem : Ktime X ∈ {k : ℕ | cntW (segment X 1 (k + 1)) < 0} := Nat.sInf_mem hK
  cases j with
  | zero => simp [segN, cntW] at hc
  | succ j =>
    have hjmem : j ∈ {k : ℕ | cntW (segment X 1 (k + 1)) < 0} := by
      show cntW (segment X 1 ((j:ℤ) + 1)) < 0
      rw [segment_succ_natCast]
      exact hc
    have := Nat.sInf_le hjmem
    have h2 : Ktime X ≤ j := this
    omega

lemma orders_mem_step (r : Reduced) (x : Sym) :
    ∀ d ∈ (r.step x).orders, d ∈ r.orders ∨ d.toSym = x := by
  intro d hd
  have key : ∀ o : Demand, x = o.toSym → r.step x = r.fill o →
      d ∈ (r.fill o).orders → d ∈ r.orders ∨ d.toSym = x := by
    intro o ho _ hd
    rcases fill_cases r o with ⟨h1, -⟩ | ⟨y, l1, l2, hb, h1, -, -⟩
    · rw [h1] at hd
      have hd' : d ∈ r.orders ++ [o] := hd
      rcases List.mem_append.1 hd' with h | h
      · exact Or.inl h
      · simp at h; right; rw [h, ho]
    · rw [h1] at hd
      exact Or.inl hd
  cases x with
  | burger b => left; simpa [Reduced.step] using hd
  | order c => exact key (.ord c) rfl rfl hd
  | flex => exact key .flex rfl rfl hd

lemma orders_subset (w : List Sym) : ∀ d ∈ (reduce w).orders, d.toSym ∈ w := by
  induction w using List.reverseRecOn with
  | nil => intro d hd; simp [reduce, Reduced.empty] at hd
  | append_singleton w x ih =>
    intro d hd
    rw [reduce_snoc] at hd
    rcases orders_mem_step _ _ d hd with h | h
    · simp [ih d h]
    · simp [h]

lemma ae_not_order (p : unitInterval) (hp : (p:ℝ) = 1) :
    ∀ᵐ X ∂(mu p), ∀ k : ℤ, ∀ b : Burger, X k ≠ .order b := by
  rw [ae_all_iff]
  intro k
  rw [ae_all_iff]
  intro b
  have hmeas : MeasurableSet {s : Sym | s = .order b} := MeasurableSet.of_discrete
  have h0 : mu p {X | X k = .order b} = 0 := by
    have hmap := Measure.infinitePi_map_eval (fun _ : ℤ => symLaw p) k
    calc mu p {X | X k = .order b}
        = (mu p).map (fun X : Seq => X k) {s : Sym | s = .order b} := by
          rw [Measure.map_apply (measurable_pi_apply k) hmeas]; rfl
      _ = symLaw p {s : Sym | s = .order b} := by unfold mu; rw [hmap]
      _ = 0 := by
          cases b <;> simp [symLaw, Measure.dirac_apply' _ hmeas, hp]
  rw [ae_iff]
  simpa using h0

lemma cnt_ge (x : Sym) : -1 ≤ x.cnt := by cases x <;> simp [Sym.cnt]

/-- **U4(b)** (l.467): if `p = 1` then `E = ∅` a.s. -/
theorem _root_.Sheffield.excursion_empty_of_p_one (p : unitInterval) (hp : (p : ℝ) = 1) :
    ∀ᵐ X ∂(mu p), excursion X = Reduced.empty := by
  filter_upwards [ae_not_order p hp] with X hX
  by_cases hK : ∃ k : ℕ, cntW (segment X 1 (k + 1)) < 0
  · have hnf := excursion_no_flex X hK
    have hmem : Ktime X ∈ {k : ℕ | cntW (segment X 1 (k + 1)) < 0} := Nat.sInf_mem hK
    obtain ⟨K, hKd⟩ : ∃ K, K = Ktime X := ⟨_, rfl⟩
    have hexc : excursion X = reduce (segN X 1 K) := by
      unfold excursion window
      rw [← hKd, segment_one_natCast]
    rw [← hKd] at hmem
    have hmin : ∀ k < K, ¬ cntW (segment X 1 (k + 1)) < 0 := by
      intro k hk
      have hlt : k < Ktime X := by rw [← hKd]; exact hk
      have : k < sInf {k : ℕ | cntW (segment X 1 (k + 1)) < 0} := hlt
      exact Nat.notMem_of_lt_sInf this
    have hcnt : cntW (segN X 1 K) = 0 := by
      have h1 : cntW (segN X 1 K) ≤ 0 := by
        have hm : cntW (segment X 1 ((K:ℤ) + 1)) < 0 := hmem
        rw [segment_succ_natCast, segN_succ_right] at hm
        have e : cntW (segN X 1 K ++ [X (1 + K)]) = cntW (segN X 1 K) + Sym.cnt (X (1 + K)) := by
          simp [cntW]
        have := cnt_ge (X (1 + K))
        omega
      have h2 : 0 ≤ cntW (segN X 1 K) := by
        cases K with
        | zero => simp [segN, cntW]
        | succ K' =>
          have := hmin K' (by omega)
          rw [segment_succ_natCast] at this
          omega
      omega
    have hords : (reduce (segN X 1 K)).orders = [] := by
      rcases hh : (reduce (segN X 1 K)).orders with _ | ⟨d, os⟩
      · rfl
      · exfalso
        have hd : d ∈ (reduce (segN X 1 K)).orders := by rw [hh]; simp
        have := orders_subset _ d hd
        rw [mem_segN] at this
        obtain ⟨i, hi, he⟩ := this
        cases d with
        | ord c => exact hX _ c (by simpa [Demand.toSym] using he)
        | flex =>
          apply hnf
          rw [hexc, mem_toWord_flex]
          exact hd
    have hbs : (reduce (segN X 1 K)).burgers = [] := by
      have e1 := cntW_reduce (segN X 1 K)
      rw [hcnt] at e1
      have e2 : cntW (reduce (segN X 1 K)).toWord = sumW Sym.cnt (reduce (segN X 1 K)).toWord := rfl
      rw [e2, sumW_toWord, hords, burgers_cnt] at e1
      simp only [List.map_nil, List.sum_nil, zero_add] at e1
      exact List.length_eq_zero_iff.1 (by omega)
    rw [hexc]
    cases hr : reduce (segN X 1 K) with
    | mk os bs =>
      rw [hr] at hords hbs
      simp only [] at hords hbs
      subst hords hbs
      rfl
  · have hK0 : Ktime X = 0 := by
      unfold Ktime
      have : {k : ℕ | cntW (segment X 1 (k + 1)) < 0} = ∅ := by
        ext k
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hK ⟨k, h⟩
      rw [this]
      exact Nat.sInf_empty
    unfold excursion window
    rw [hK0, segment_one_natCast]
    rfl

/-! ## U10a -/

lemma sumW_hVal (w : List Sym) (hw : Sym.flex ∉ w) :
    sumW Sym.hVal (reduce w).toWord = sumW Sym.hVal w :=
  sumW_reduce Sym.hVal (fun x => x ≠ .flex) hf_hVal w (fun x hx h => hw (h ▸ hx))

lemma sumW_cVal (w : List Sym) (hw : Sym.flex ∉ w) :
    sumW Sym.cVal (reduce w).toWord = sumW Sym.cVal w :=
  sumW_reduce Sym.cVal (fun x => x ≠ .flex) hf_cVal w (fun x hx h => hw (h ▸ hx))

lemma burgers_hVal_nonneg (bs : List Burger) :
    0 ≤ (bs.map fun b => Sym.hVal (.burger b)).sum :=
  List.sum_nonneg (fun z hz => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz
    cases b <;> simp [Sym.hVal])

lemma burgers_cVal_nonneg (bs : List Burger) :
    0 ≤ (bs.map fun b => Sym.cVal (.burger b)).sum :=
  List.sum_nonneg (fun z hz => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz
    cases b <;> simp [Sym.cVal])

lemma orders_nil_of_nonneg : ∀ w : List Sym, Sym.flex ∉ w →
    (∀ k ≤ w.length, 0 ≤ ((w.take k).map Sym.hVal).sum ∧ 0 ≤ ((w.take k).map Sym.cVal).sum) →
    (reduce w).orders = [] := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro _ _; rfl
  | append_singleton w x ih =>
    intro hf hp
    have hf' : Sym.flex ∉ w := fun h => hf (by simp [h])
    have ihw := ih hf' (fun k hk => by
      have := hp k (by simp; omega)
      rwa [List.take_append_of_le_length hk] at this)
    rw [reduce_snoc]
    have hx : x ≠ Sym.flex := fun h => hf (by simp [h])
    cases x with
    | burger b => simpa [Reduced.step] using ihw
    | flex => exact absurd rfl hx
    | order c =>
      rcases fill_cases (reduce w) (.ord c) with ⟨h1, h2⟩ | ⟨y, l1, l2, hb, h1, -, -⟩
      · exfalso
        have hk := hp (w ++ [Sym.order c]).length le_rfl
        rw [List.take_length] at hk
        have hs : (reduce w).step (.order c) =
            ⟨(reduce w).orders ++ [.ord c], (reduce w).burgers⟩ := h1
        have e1 : sumW Sym.hVal (reduce (w ++ [Sym.order c])).toWord =
            sumW Sym.hVal (w ++ [Sym.order c]) := sumW_hVal _ hf
        have e2 : sumW Sym.cVal (reduce (w ++ [Sym.order c])).toWord =
            sumW Sym.cVal (w ++ [Sym.order c]) := sumW_cVal _ hf
        rw [reduce_snoc, hs, sumW_toWord] at e1 e2
        have hk1 : 0 ≤ sumW Sym.hVal (w ++ [Sym.order c]) := hk.1
        have hk2 : 0 ≤ sumW Sym.cVal (w ++ [Sym.order c]) := hk.2
        rw [ihw] at e1 e2
        cases c with
        | H =>
          have hz : ((reduce w).burgers.map fun b => Sym.hVal (.burger b)).sum = 0 :=
            List.sum_eq_zero (by
              intro z hz
              obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
              have := h2 y hy
              cases y <;> simp_all [Demand.fills, Sym.hVal])
          rw [hz] at e1
          simp [Sym.hVal, Demand.toSym] at e1
          omega
        | C =>
          have hz : ((reduce w).burgers.map fun b => Sym.cVal (.burger b)).sum = 0 :=
            List.sum_eq_zero (by
              intro z hz
              obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
              have := h2 y hy
              cases y <;> simp_all [Demand.fills, Sym.cVal])
          rw [hz] at e2
          simp [Sym.cVal, Demand.toSym] at e2
          omega
      · have : (reduce w).step (.order c) = ⟨(reduce w).orders, l1 ++ l2⟩ := h1
        rw [this]
        exact ihw

lemma burgers_nil_of (bs : List Burger) (h1 : (bs.map fun b => Sym.hVal (.burger b)).sum = 0)
    (h2 : (bs.map fun b => Sym.cVal (.burger b)).sum = 0) : bs = [] := by
  rcases bs with _ | ⟨y, bs⟩
  · rfl
  · exfalso
    cases y with
    | H =>
      have := List.single_le_sum (l := ((Burger.H :: bs).map fun b => Sym.hVal (.burger b)))
        (fun z hz => by
          obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz
          cases b <;> simp [Sym.hVal]) (Sym.hVal (.burger .H)) (by simp)
      rw [h1] at this
      simp [Sym.hVal] at this
    | C =>
      have := List.single_le_sum (l := ((Burger.C :: bs).map fun b => Sym.cVal (.burger b)))
        (fun z hz => by
          obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz
          cases b <;> simp [Sym.cVal]) (Sym.cVal (.burger .C)) (by simp)
      rw [h2] at this
      simp [Sym.cVal] at this

/-- **U10a** (l.810-812). For a word `W` in `{C, H, c, h}`, `W̄ = ∅` iff the associated lattice walk
(`H`/`h` move the first coordinate, `C`/`c` the second) is an excursion in `ℤ²_{≥0}` from `0` to
`0`. -/
theorem _root_.Sheffield.reduce_eq_empty_iff_quadrant (w : List Sym) (hw : Sym.flex ∉ w) :
    reduce w = Reduced.empty ↔
      (∀ k ≤ w.length, 0 ≤ ((w.take k).map Sym.hVal).sum ∧ 0 ≤ ((w.take k).map Sym.cVal).sum) ∧
        (w.map Sym.hVal).sum = 0 ∧ (w.map Sym.cVal).sum = 0 := by
  constructor
  · intro h
    have hsub : ∀ k ≤ w.length, (reduce (w.take k)).orders = [] := by
      intro k hk
      have := orders_prefix_reduce_append (w.take k) (w.drop k)
      rw [List.take_append_drop, h] at this
      exact List.prefix_nil.1 this
    refine ⟨fun k hk => ?_, ?_, ?_⟩
    · have hfk : Sym.flex ∉ w.take k := fun hh => hw (List.mem_of_mem_take hh)
      have e1 := sumW_hVal (w.take k) hfk
      have e2 := sumW_cVal (w.take k) hfk
      rw [sumW_toWord, hsub k hk] at e1 e2
      have n1 := burgers_hVal_nonneg (reduce (w.take k)).burgers
      have n2 := burgers_cVal_nonneg (reduce (w.take k)).burgers
      simp only [List.map_nil, List.sum_nil, zero_add] at e1 e2
      exact ⟨by show 0 ≤ sumW _ _; omega, by show 0 ≤ sumW _ _; omega⟩
    · have e1 := sumW_hVal w hw
      rw [h] at e1
      have : sumW Sym.hVal Reduced.empty.toWord = 0 := by
        simp [sumW, Reduced.empty, Reduced.toWord]
      show sumW _ _ = 0
      omega
    · have e1 := sumW_cVal w hw
      rw [h] at e1
      have : sumW Sym.cVal Reduced.empty.toWord = 0 := by
        simp [sumW, Reduced.empty, Reduced.toWord]
      show sumW _ _ = 0
      omega
  · rintro ⟨hp, hh, hc⟩
    have ho := orders_nil_of_nonneg w hw (fun k hk => hp k hk)
    have e1 := sumW_hVal w hw
    have e2 := sumW_cVal w hw
    have hh' : sumW Sym.hVal w = 0 := hh
    have hc' : sumW Sym.cVal w = 0 := hc
    rw [hh', sumW_toWord] at e1
    rw [hc', sumW_toWord] at e2
    generalize reduce w = r at e1 e2 ho ⊢
    obtain ⟨os, bs⟩ := r
    simp only [] at ho
    subst ho
    simp only [List.map_nil, List.sum_nil, zero_add] at e1 e2
    have := burgers_nil_of bs e1 e2
    subst this
    rfl

/-! ## Dyck words -/

lemma filterMap_take (s : Sym → Option DyckStep) : ∀ (w : List Sym) (i : ℕ),
    ∃ k ≤ w.length, (w.filterMap s).take i = (w.take k).filterMap s := by
  intro w
  induction w with
  | nil => intro i; exact ⟨0, le_rfl, by simp⟩
  | cons x w ih =>
    intro i
    cases hx : s x with
    | none =>
      obtain ⟨k, hk, e⟩ := ih i
      exact ⟨k + 1, by simp; omega, by simp [List.filterMap_cons, hx, e]⟩
    | some d =>
      cases i with
      | zero => exact ⟨0, by simp, by simp⟩
      | succ i =>
        obtain ⟨k, hk, e⟩ := ih i
        exact ⟨k + 1, by simp; omega, by simp [List.filterMap_cons, hx, e]⟩

lemma filterMap_take' (s : Sym → Option DyckStep) (w : List Sym) (k : ℕ) :
    ∃ i, (w.take k).filterMap s = (w.filterMap s).take i := by
  refine ⟨((w.take k).filterMap s).length, ?_⟩
  have h : w.filterMap s = (w.take k).filterMap s ++ (w.drop k).filterMap s := by
    rw [← List.filterMap_append, List.take_append_drop]
  rw [h, List.take_left' rfl]

lemma sum_eq_count (s : Sym → Option DyckStep) (val : Sym → ℤ)
    (hU : ∀ x, s x = some .U → val x = 1) (hD : ∀ x, s x = some .D → val x = -1)
    (hN : ∀ x, s x = none → val x = 0) :
    ∀ v : List Sym, (v.map val).sum =
      ((v.filterMap s).count .U : ℤ) - ((v.filterMap s).count .D : ℤ) := by
  intro v
  induction v with
  | nil => simp
  | cons x v ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases hx : s x with
    | none => simp [List.filterMap_cons, hx, hN x hx]
    | some d =>
      cases d with
      | U => simp [List.filterMap_cons, hx, hU x hx, List.count_cons]; ring
      | D => simp [List.filterMap_cons, hx, hD x hx, List.count_cons]; ring

lemma dyck_iff (s : Sym → Option DyckStep) (val : Sym → ℤ)
    (hU : ∀ x, s x = some .U → val x = 1) (hD : ∀ x, s x = some .D → val x = -1)
    (hN : ∀ x, s x = none → val x = 0) (w : List Sym) :
    (∃ d : DyckWord, d.toList = w.filterMap s) ↔
      (∀ k ≤ w.length, 0 ≤ ((w.take k).map val).sum) ∧ (w.map val).sum = 0 := by
  have hse := sum_eq_count s val hU hD hN
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨fun k hk => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := filterMap_take' s w k
      rw [hse, hi, ← hd]
      have := d.count_D_le_count_U i
      omega
    · rw [hse, ← hd, d.count_U_eq_count_D]
      simp
  · rintro ⟨h1, h2⟩
    refine ⟨⟨w.filterMap s, ?_, ?_⟩, rfl⟩
    · rw [hse] at h2
      omega
    · intro i
      obtain ⟨k, hk, e⟩ := filterMap_take s w i
      rw [e]
      have := h1 k hk
      rw [hse] at this
      omega

/-- **U10a** (l.810-812). For a word `W` in `{C, H, c, h}`, `W̄ = ∅` iff its `{H, h}` projection and
its `{C, c}` projection are both Dyck words. -/
theorem _root_.Sheffield.reduce_eq_empty_iff_dyck (w : List Sym) (hw : Sym.flex ∉ w) :
    reduce w = Reduced.empty ↔
      (∃ d : DyckWord, d.toList = w.filterMap Sym.hStep) ∧
        ∃ d : DyckWord, d.toList = w.filterMap Sym.cStep := by
  have hH := dyck_iff Sym.hStep Sym.hVal
    (fun x hx => by rcases x with (_ | _) | (_ | _) | _ <;> simp_all [Sym.hStep, Sym.hVal])
    (fun x hx => by rcases x with (_ | _) | (_ | _) | _ <;> simp_all [Sym.hStep, Sym.hVal])
    (fun x hx => by rcases x with (_ | _) | (_ | _) | _ <;> simp_all [Sym.hStep, Sym.hVal]) w
  have hC := dyck_iff Sym.cStep Sym.cVal
    (fun x hx => by rcases x with (_ | _) | (_ | _) | _ <;> simp_all [Sym.cStep, Sym.cVal])
    (fun x hx => by rcases x with (_ | _) | (_ | _) | _ <;> simp_all [Sym.cStep, Sym.cVal])
    (fun x hx => by rcases x with (_ | _) | (_ | _) | _ <;> simp_all [Sym.cStep, Sym.cVal]) w
  rw [reduce_eq_empty_iff_quadrant w hw, hH, hC]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun k hk => (h1 k hk).1, h2⟩, ⟨fun k hk => (h1 k hk).2, h3⟩⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    exact ⟨fun k hk => ⟨a k hk, c k hk⟩, b, d⟩

end Sheffield.Proved
