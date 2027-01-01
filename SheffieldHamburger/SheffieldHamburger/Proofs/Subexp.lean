/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Proofs.Words
import SheffieldHamburger.Proofs.InfStacks
import SheffieldHamburger.Proofs.Tails

/-!
# U14 `logprobtozero` and U15 `infinite_volume_limit`

## U14 (subexponential return probability)
Let `u_M := μ{X(1,M) = ∅}`. The upper bound `log u_M ≤ 0` is trivial. For the lower bound
(`subexp_lower`): for a word `w` with `reduce w = (o, β)`, the word
`P(w) ++ w ++ Q(w) ++ R` reduces to `∅` (`reduce_complete`), where `P(w)` is the burger word filling
`o` in reverse order, `Q(w)` reverses `β` with orders (typed or `F`, whichever is likelier) and
`R = (C c)^k` (or `(C F)^k`) is a padding. Every symbol of `P, Q, R` has weight `≥ 1/6`. Summing
over the words with `|o| = ℓ₁`, `|β| = ℓ₂` (`core1`), pigeonholing over `(ℓ₁, ℓ₂) ∈ [0,L]²`
(`core2`) and using `wordlength` (L12) to get `μ{|X(1,n)| ≤ a√n} ≥ 1/2` (`half_good`), with
`n = M - 2⌈a√M⌉` we get `u_M ≥ 288^{-(⌈a√M⌉+1)} ≥ exp(-K√M)`.

DEVIATION FROM `hard_plans.md` §6: the supermultiplicativity step U14.1 is not needed: the padding
word `R` (a power of a two-letter word reducing to `∅`) bridges the even gap directly, and the parity
`|w| ≡ |reduce w| (mod 2)` (`parity_reduce`) makes the gap even.

## U15 (infinite-volume limit)
See the section header below.

`Easy2.lean` cannot be imported together with `Tails.lean` (both declare
`Sheffield.Proved.cntW_append`), so the cylinder-probability lemmas of `Easy2.lean` are copied
here into the namespace `Sheffield.Proved.SE`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield.Proved.SE
open Sheffield Sheffield.Proved

/-! ### Cylinder probabilities (copied from `Easy2.lean`) -/

def segSet (N : ℕ) : Finset ℤ := (Finset.range N).image (fun i : ℕ => (1 : ℤ) + i)

lemma ev_eq (N : ℕ) (w : List Sym) (hw : w.length = N) :
    {X : Seq | segN X 1 N = w} =
      Set.pi (segSet N : Set ℤ) (fun j => {w.getD (j - 1).toNat Sym.flex}) := by
  ext X
  simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe, segSet, Finset.mem_image,
    Finset.mem_range, Set.mem_singleton_iff]
  constructor
  · intro h j ⟨i, hi, hij⟩
    subst hij
    have := segN_getElem X 1 N i hi
    rw [h] at this
    have e : (1 + (i : ℤ) - 1).toNat = i := by omega
    rw [e]
    simp [List.getD_eq_getElem?_getD, this]
  · intro h
    apply List.ext_getElem?
    intro i
    by_cases hi : i < N
    · rw [segN_getElem X 1 N i hi]
      have := h (1 + (i : ℤ)) ⟨i, hi, rfl⟩
      have e : (1 + (i : ℤ) - 1).toNat = i := by omega
      rw [e] at this
      rw [this]
      have hi' : i < w.length := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    · rw [List.getElem?_eq_none (by rw [segN_length]; omega), List.getElem?_eq_none (by omega)]

lemma measurableSet_ev (N : ℕ) (w : List Sym) : MeasurableSet {X : Seq | segN X 1 N = w} := by
  by_cases hw : w.length = N
  · rw [ev_eq N w hw]
    exact MeasurableSet.pi (Finset.countable_toSet _) (fun j _ => measurableSet_singleton _)
  · have : {X : Seq | segN X 1 N = w} = ∅ := by
      ext X
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      apply hw
      rw [← h, segN_length]
    rw [this]; exact MeasurableSet.empty

lemma prod_range_getD {M : Type*} [CommMonoid M] (g : Sym → M) (w : List Sym) :
    ∏ i ∈ Finset.range w.length, g (w.getD i Sym.flex) = (w.map g).prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, Finset.prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.map_cons, List.prod_cons]
    exact mul_comm _ _

lemma mu_segN (p : unitInterval) (N : ℕ) (w : List Sym) (hw : w.length = N) :
    mu p {X | segN X 1 N = w} = (w.map fun s => symLaw p {s}).prod := by
  rw [ev_eq N w hw]
  unfold mu
  rw [Measure.infinitePi_pi (μ := fun _ : ℤ => symLaw p) (s := segSet N)
    (t := fun j => {w.getD (j - 1).toNat Sym.flex}) (fun j _ => measurableSet_singleton _)]
  unfold segSet
  rw [Finset.prod_image (fun a _ b _ h => by simpa using h)]
  subst hw
  have e : ∀ i : ℕ, (1 + (i : ℤ) - 1).toNat = i := fun i => by omega
  simp only [e]
  exact prod_range_getD (fun s => symLaw p {s}) w

lemma symWeight_nonneg (p : unitInterval) (s : Sym) : 0 ≤ symWeight (p : ℝ) s := by
  have h1 : (p : ℝ) ≤ 1 := p.2.2
  have h0 : (0 : ℝ) ≤ p := p.2.1
  cases s <;> simp only [symWeight] <;> linarith

lemma symLaw_singleton (p : unitInterval) (s : Sym) :
    symLaw p {s} = ENNReal.ofReal (symWeight (p : ℝ) s) := by
  cases s with
  | burger b => cases b <;> simp [symLaw, symWeight, Measure.dirac_apply, Set.indicator]
  | order b => cases b <;> simp [symLaw, symWeight, Measure.dirac_apply, Set.indicator]
  | flex => simp [symLaw, symWeight, Measure.dirac_apply, Set.indicator]

lemma prod_symLaw (p : unitInterval) (w : List Sym) :
    (w.map fun s => symLaw p {s}).prod =
      ENNReal.ofReal ((w.map (symWeight (p : ℝ))).prod) := by
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, symLaw_singleton,
      ENNReal.ofReal_mul (symWeight_nonneg p s)]

/-! ### U14.2: completing a word to one reducing to `∅` -/

/-- A burger filling a demand. -/
def fillB : Demand → Burger
  | .ord b => b
  | .flex => .C

lemma fills_fillB (d : Demand) : d.fills (fillB d) = true := by
  cases d <;> simp [fillB, Demand.fills]

/-- The likelier of the two orders that consume a burger `b`. -/
def ordD (p : ℝ) (b : Burger) : Demand := if p / 2 ≤ (1 - p) / 4 then .ord b else .flex

lemma ordD_fills (p : ℝ) (b : Burger) : (ordD p b).fills b = true := by
  unfold ordD; split_ifs <;> simp [Demand.fills]

/-- `P(w)`: burgers filling the orders of `r` in reverse order. -/
def Pw (r : Reduced) : List Sym := r.orders.reverse.map (fun d => Sym.burger (fillB d))
/-- `Q(w)`: orders consuming the burgers of `r` from the top. -/
def Qw (p : ℝ) (r : Reduced) : List Sym := r.burgers.reverse.map (fun b => (ordD p b).toSym)
/-- Padding `(C o)^k`. -/
def Rw (p : ℝ) : ℕ → List Sym
  | 0 => []
  | k + 1 => Sym.burger .C :: (ordD p .C).toSym :: Rw p k

lemma toG_cons (x : Sym) (l : List Sym) : toG (x :: l) = gs x * toG l := toG_append [x] l

lemma toG_Pw (os : List Demand) :
    toG (os.reverse.map (fun d => Sym.burger (fillB d))) * PO os = 1 := by
  induction os with
  | nil => simp [toG_nil, PO]
  | cons d os ih =>
    rw [List.reverse_cons, List.map_append, toG_append, PO_cons, List.map_singleton]
    calc toG (os.reverse.map (fun d => Sym.burger (fillB d))) * toG [Sym.burger (fillB d)] *
          (gs d.toSym * PO os)
        = toG (os.reverse.map (fun d => Sym.burger (fillB d))) *
          (gs (Sym.burger (fillB d)) * gs d.toSym) * PO os := by simp only [gs, mul_assoc]
      _ = 1 := by rw [gs_cancel _ _ (fills_fillB d), mul_one, ih]

lemma toG_Qw (p : ℝ) (bs : List Burger) :
    PB bs * toG (bs.reverse.map (fun b => (ordD p b).toSym)) = 1 := by
  induction bs with
  | nil => simp [toG_nil, PB]
  | cons b bs ih =>
    rw [List.reverse_cons, List.map_append, toG_append, PB_cons, List.map_singleton]
    calc gs (.burger b) * PB bs * (toG (bs.reverse.map (fun b => (ordD p b).toSym)) *
          toG [(ordD p b).toSym])
        = gs (.burger b) * (PB bs * toG (bs.reverse.map (fun b => (ordD p b).toSym))) *
          gs (ordD p b).toSym := by simp only [gs, mul_assoc]
      _ = 1 := by rw [ih, mul_one, gs_cancel _ _ (ordD_fills p b)]

lemma toG_Rw (p : ℝ) : ∀ k, toG (Rw p k) = 1
  | 0 => toG_nil
  | k + 1 => by
    rw [Rw, toG_cons, toG_cons, toG_Rw p k, mul_one, gs_cancel _ _ (ordD_fills p .C)]

lemma toG_empty : toG Reduced.empty.toWord = 1 := by
  simp [Reduced.empty, Reduced.toWord, toG_nil]

/-- **U14.2**: `reduce (P(w) ++ w ++ Q(w) ++ R) = ∅`. -/
theorem reduce_complete (p : ℝ) (w : List Sym) (k : ℕ) :
    reduce (Pw (reduce w) ++ w ++ Qw p (reduce w) ++ Rw p k) = Reduced.empty := by
  apply toG_toWord_inj
  rw [toG_reduce, toG_empty, toG_append, toG_append, toG_append, toG_Rw, mul_one]
  have hw : toG w = PO (reduce w).orders * PB (reduce w).burgers := by
    rw [← toG_reduce w, toG_toWord]
  rw [hw]
  calc toG (Pw (reduce w)) * (PO (reduce w).orders * PB (reduce w).burgers) *
        toG (Qw p (reduce w))
      = (toG (Pw (reduce w)) * PO (reduce w).orders) *
        (PB (reduce w).burgers * toG (Qw p (reduce w))) := by simp only [mul_assoc]
    _ = 1 := by rw [Pw, Qw, toG_Pw, toG_Qw, one_mul]

lemma Pw_length (r : Reduced) : (Pw r).length = r.orders.length := by simp [Pw]
lemma Qw_length (p : ℝ) (r : Reduced) : (Qw p r).length = r.burgers.length := by simp [Qw]
lemma Rw_length (p : ℝ) : ∀ k, (Rw p k).length = 2 * k
  | 0 => rfl
  | k + 1 => by rw [Rw, List.length_cons, List.length_cons, Rw_length p k]; ring

/-! ### Parity -/

lemma parity_cnt (w : List Sym) : Even ((w.length : ℤ) + cntW w) := by
  induction w with
  | nil => simp [cntW]
  | cons x w ih =>
    rw [cntW_cons, List.length_cons]
    obtain ⟨j, hj⟩ := ih
    have : x.cnt = 1 ∨ x.cnt = -1 := by cases x <;> simp [Sym.cnt]
    rcases this with h | h <;> rw [h]
    · exact ⟨j + 1, by push_cast; omega⟩
    · exact ⟨j, by push_cast; omega⟩

lemma parity_reduce (w : List Sym) :
    Even (w.length + (reduce w).orders.length + (reduce w).burgers.length) := by
  have h1 := parity_cnt w
  have h2 := parity_cnt (reduce w).toWord
  rw [cntW_reduce] at h2
  have hl : ((reduce w).toWord.length : ℤ) =
      (reduce w).orders.length + (reduce w).burgers.length := by simp [Reduced.toWord]
  rw [hl] at h2
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have : Even ((w.length + (reduce w).orders.length + (reduce w).burgers.length : ℕ) : ℤ) :=
    ⟨a + b - cntW w, by push_cast; linarith⟩
  exact (Int.even_coe_nat _).1 this

/-! ### Weights -/

/-- The `μ`-weight of a finite word. -/
def W (p : unitInterval) (u : List Sym) : ℝ := (u.map (symWeight (p : ℝ))).prod

lemma W_append (p : unitInterval) (u v : List Sym) : W p (u ++ v) = W p u * W p v := by
  simp [W, List.map_append, List.prod_append]

lemma W_nonneg (p : unitInterval) (u : List Sym) : 0 ≤ W p u := by
  unfold W
  apply List.prod_nonneg
  intro x hx
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
  exact symWeight_nonneg p s

lemma W_ge (p : unitInterval) (u : List Sym) (h : ∀ s ∈ u, (1 / 6 : ℝ) ≤ symWeight (p : ℝ) s) :
    (1 / 6 : ℝ) ^ u.length ≤ W p u := by
  induction u with
  | nil => simp [W]
  | cons s u ih =>
    have h1 := h s (by simp)
    have h2 := ih (fun t ht => h t (by simp [ht]))
    have hW : W p (s :: u) = symWeight (p : ℝ) s * W p u := by simp [W]
    rw [hW, List.length_cons, pow_succ, mul_comm]
    exact mul_le_mul h1 h2 (by positivity) (symWeight_nonneg p s)

lemma wt_burger (p : ℝ) (b : Burger) : (1 / 6 : ℝ) ≤ symWeight p (.burger b) := by
  simp only [symWeight]; norm_num

lemma wt_ordD (p : unitInterval) (b : Burger) :
    (1 / 6 : ℝ) ≤ symWeight (p : ℝ) (ordD (p : ℝ) b).toSym := by
  have h0 : (0 : ℝ) ≤ p := p.2.1
  have h1 : (p : ℝ) ≤ 1 := p.2.2
  unfold ordD
  split_ifs with h
  · simp only [Demand.toSym, symWeight]; linarith
  · push_neg at h; simp only [Demand.toSym, symWeight]; linarith

lemma wt_Pw (p : unitInterval) (r : Reduced) : ∀ s ∈ Pw r, (1 / 6 : ℝ) ≤ symWeight (p : ℝ) s := by
  intro s hs
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hs
  exact wt_burger _ _

lemma wt_Qw (p : unitInterval) (r : Reduced) :
    ∀ s ∈ Qw (p : ℝ) r, (1 / 6 : ℝ) ≤ symWeight (p : ℝ) s := by
  intro s hs
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hs
  exact wt_ordD p b

lemma wt_Rw (p : unitInterval) : ∀ k, ∀ s ∈ Rw (p : ℝ) k, (1 / 6 : ℝ) ≤ symWeight (p : ℝ) s
  | 0 => by simp [Rw]
  | k + 1 => by
    intro s hs
    simp only [Rw, List.mem_cons] at hs
    rcases hs with rfl | rfl | hs
    · exact wt_burger _ _
    · exact wt_ordD p _
    · exact wt_Rw p k s hs

lemma mu_seg (p : unitInterval) (N : ℕ) (u : List Sym) (hu : u.length = N) :
    mu p {X | segN X 1 N = u} = ENNReal.ofReal (W p u) := by
  rw [mu_segN p N u hu, prod_symLaw]; rfl

/-! ### U14.3: the lower bound -/

/-- Summing the cylinder identity over the words with `|o| = ℓ₁`, `|β| = ℓ₂`. -/
theorem core1 (p : unitInterval) (n l₁ l₂ k : ℕ) :
    ENNReal.ofReal ((1 / 6 : ℝ) ^ (l₁ + l₂ + 2 * k)) *
      mu p {X | (reduce (segN X 1 n)).orders.length = l₁ ∧
        (reduce (segN X 1 n)).burgers.length = l₂}
    ≤ mu p {X | reduce (segN X 1 (l₁ + n + l₂ + 2 * k)) = Reduced.empty} := by
  classical
  set G : Set (List Sym) := {w | w.length = n ∧ (reduce w).orders.length = l₁ ∧
    (reduce w).burgers.length = l₂} with hGdef
  set full : List Sym → List Sym := fun w => Pw (reduce w) ++ w ++ Qw p (reduce w) ++ Rw p k
    with hfull
  set M := l₁ + n + l₂ + 2 * k with hM
  set c := (1 / 6 : ℝ) ^ (l₁ + l₂ + 2 * k) with hc
  have hG : G.Countable := Set.to_countable _
  have hlen : ∀ w ∈ G, (full w).length = M := by
    rintro w ⟨h1, h2, h3⟩
    simp only [hfull, List.length_append, Pw_length, Qw_length, Rw_length, h1, h2, h3, hM]
  have hE1 : {X : Seq | (reduce (segN X 1 n)).orders.length = l₁ ∧
      (reduce (segN X 1 n)).burgers.length = l₂} = ⋃ w ∈ G, {X | segN X 1 n = w} := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, hGdef]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, ⟨segN_length X 1 n, h1, h2⟩, rfl⟩
    · rintro ⟨w, ⟨-, h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
  have hsub : (⋃ w ∈ G, {X : Seq | segN X 1 M = full w}) ⊆
      {X | reduce (segN X 1 M) = Reduced.empty} := by
    intro X hX
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop] at hX ⊢
    obtain ⟨w, -, hw⟩ := hX
    rw [hw]; exact reduce_complete p w k
  have key : ∀ v ∈ G, ((full v).drop l₁).take n = v := by
    rintro v ⟨h1, h2, h3⟩
    have : full v = Pw (reduce v) ++ (v ++ (Qw p (reduce v) ++ Rw p k)) := by
      simp [hfull, List.append_assoc]
    rw [this, List.drop_left' (by rw [Pw_length, h2]), List.take_left' h1]
  have hdisj : G.PairwiseDisjoint (fun w => {X : Seq | segN X 1 M = full w}) := by
    intro w hw w' hw' hne
    rw [Function.onFun, Set.disjoint_left]
    intro X h h'
    apply hne
    simp only [Set.mem_setOf_eq] at h h'
    rw [← key w hw, ← key w' hw', ← h, ← h']
  have hpt : ∀ w ∈ G, ENNReal.ofReal c * mu p {X | segN X 1 n = w} ≤
      mu p {X | segN X 1 M = full w} := by
    intro w hw
    have hw' := hw
    obtain ⟨h1, h2, h3⟩ := hw'
    rw [mu_seg p n w h1, mu_seg p _ _ (hlen w hw), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hP := W_ge p _ (wt_Pw p (reduce w))
    have hQ := W_ge p _ (wt_Qw p (reduce w))
    have hR := W_ge p _ (wt_Rw p k)
    rw [Pw_length, h2] at hP
    rw [Qw_length, h3] at hQ
    rw [Rw_length] at hR
    have e : c * W p w = (1 / 6 : ℝ) ^ l₁ * W p w * (1 / 6 : ℝ) ^ l₂ * (1 / 6 : ℝ) ^ (2 * k) := by
      rw [hc, pow_add, pow_add]; ring
    have hP0 := W_nonneg p (Pw (reduce w))
    have hw0 := W_nonneg p w
    have hQ0 := W_nonneg p (Qw p (reduce w))
    have hfw : W p (full w) = W p (Pw (reduce w)) * W p w * W p (Qw p (reduce w)) *
        W p (Rw p k) := by
      simp only [hfull, W_append]
    rw [e, hfw]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hP hw0) hQ (by positivity)
      (mul_nonneg hP0 hw0)) hR (by positivity) (mul_nonneg (mul_nonneg hP0 hw0) hQ0)
  calc ENNReal.ofReal c * mu p {X : Seq | (reduce (segN X 1 n)).orders.length = l₁ ∧
        (reduce (segN X 1 n)).burgers.length = l₂}
      = ENNReal.ofReal c * mu p (⋃ w ∈ G, {X | segN X 1 n = w}) := by rw [hE1]
    _ ≤ ENNReal.ofReal c * ∑' w : G, mu p {X | segN X 1 n = w} := by
        gcongr; exact measure_biUnion_le _ hG _
    _ = ∑' w : G, ENNReal.ofReal c * mu p {X | segN X 1 n = w} := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' w : G, mu p {X | segN X 1 M = full w} :=
        ENNReal.tsum_le_tsum (fun w => hpt w w.2)
    _ = mu p (⋃ w ∈ G, {X | segN X 1 M = full w}) :=
        (measure_biUnion hG hdisj (fun w _ => measurableSet_ev _ _)).symm
    _ ≤ _ := measure_mono hsub

/-- Pigeonhole over `(ℓ₁, ℓ₂) ∈ [0, L]²`. -/
theorem core2 (p : unitInterval) (n L : ℕ) (hn : Even n) :
    ENNReal.ofReal ((1 / 6 : ℝ) ^ (2 * L)) * mu p {X | (reduce (segN X 1 n)).length ≤ L}
      ≤ ((L : ℝ≥0∞) + 1) ^ 2 * mu p {X | reduce (segN X 1 (n + 2 * L)) = Reduced.empty} := by
  set T := Finset.range (L + 1) ×ˢ Finset.range (L + 1) with hT
  set E₁ : ℕ × ℕ → Set Seq := fun l => {X | (reduce (segN X 1 n)).orders.length = l.1 ∧
    (reduce (segN X 1 n)).burgers.length = l.2} with hE₁
  set U := mu p {X | reduce (segN X 1 (n + 2 * L)) = Reduced.empty}
  set c := (1 / 6 : ℝ) ^ (2 * L)
  have hcov : {X : Seq | (reduce (segN X 1 n)).length ≤ L} ⊆ ⋃ l ∈ T, E₁ l := by
    intro X hX
    simp only [Set.mem_setOf_eq, Reduced.length] at hX
    simp only [Set.mem_iUnion, exists_prop, hT, hE₁, Finset.mem_product, Finset.mem_range,
      Set.mem_setOf_eq]
    exact ⟨(_, _), ⟨by omega, by omega⟩, rfl, rfl⟩
  have hbound : ∀ l ∈ T, ENNReal.ofReal c * mu p (E₁ l) ≤ U := by
    rintro ⟨l₁, l₂⟩ hl
    simp only [hT, Finset.mem_product, Finset.mem_range] at hl
    by_cases hpar : Even (l₁ + l₂)
    · obtain ⟨j, hj⟩ := hpar
      have h := core1 p n l₁ l₂ (L - j)
      have e1 : l₁ + l₂ + 2 * (L - j) = 2 * L := by omega
      have e2 : l₁ + n + l₂ + 2 * (L - j) = n + 2 * L := by omega
      rw [e1, e2] at h
      exact h
    · have : E₁ (l₁, l₂) = ∅ := by
        ext X
        simp only [hE₁, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        have h := parity_reduce (segN X 1 n)
        rw [segN_length, h1, h2, add_assoc] at h
        exact hpar ((Nat.even_add.1 h).1 hn)
      rw [this, measure_empty, mul_zero]; simp
  calc ENNReal.ofReal c * mu p {X | (reduce (segN X 1 n)).length ≤ L}
      ≤ ENNReal.ofReal c * ∑ l ∈ T, mu p (E₁ l) := by
        gcongr; exact (measure_mono hcov).trans (measure_biUnion_finset_le T E₁)
    _ = ∑ l ∈ T, ENNReal.ofReal c * mu p (E₁ l) := Finset.mul_sum _ _ _
    _ ≤ ∑ _l ∈ T, U := Finset.sum_le_sum hbound
    _ = ((L : ℝ≥0∞) + 1) ^ 2 * U := by
        rw [Finset.sum_const, nsmul_eq_mul, hT, Finset.card_product, Finset.card_range]
        push_cast; ring

lemma window_nat (X : Seq) (n : ℕ) : window X 1 (n : ℤ) = reduce (segN X 1 n) := by
  rw [window, segment_one_natCast]

/-- From `wordlength` (L12): `μ{|X(1,n)| ≤ L} ≥ 1/2` once `L ≥ a√n`. -/
theorem half_good (p : unitInterval) : ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, 1 ≤ n → ∀ L : ℕ,
    a * Real.sqrt n ≤ L → (2 : ℝ≥0∞)⁻¹ ≤ mu p {X | (reduce (segN X 1 n)).length ≤ L} := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hW⟩ := wordlength p
  set a := max 1 (Real.log (2 * C₁) / C₂) with ha_def
  have ha : 0 < a := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hsmall : C₁ * Real.exp (-C₂ * a) ≤ 1 / 2 := by
    have h1 : Real.log (2 * C₁) ≤ C₂ * a := by
      have := le_max_right 1 (Real.log (2 * C₁) / C₂)
      rw [← ha_def, div_le_iff₀ hC₂] at this; linarith
    have h2 : Real.exp (-C₂ * a) ≤ Real.exp (-Real.log (2 * C₁)) :=
      Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity)] at h2
    calc C₁ * Real.exp (-C₂ * a) ≤ C₁ * (2 * C₁)⁻¹ := by gcongr
      _ = 1 / 2 := by field_simp
  refine ⟨a, ha, fun n hn L hL => ?_⟩
  have hbad := hW a ha n hn
  have hcov : (Set.univ : Set Seq) ⊆
      {X | ∃ i ∈ Finset.Icc 1 n, a * Real.sqrt n < ((window X 1 i).length : ℝ)} ∪
        {X | (reduce (segN X 1 n)).length ≤ L} := by
    intro X _
    by_cases h : (reduce (segN X 1 n)).length ≤ L
    · exact Or.inr h
    · left
      refine ⟨n, Finset.mem_Icc.2 ⟨hn, le_rfl⟩, ?_⟩
      rw [window_nat]
      push_neg at h
      calc a * Real.sqrt n ≤ L := hL
        _ < _ := by exact_mod_cast h
  have hhalf : ENNReal.ofReal (C₁ * Real.exp (-C₂ * a)) ≤ 2⁻¹ := by
    calc ENNReal.ofReal (C₁ * Real.exp (-C₂ * a)) ≤ ENNReal.ofReal (1 / 2) :=
          ENNReal.ofReal_le_ofReal hsmall
      _ = 2⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h1 : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ ≤ 2⁻¹ + mu p {X | (reduce (segN X 1 n)).length ≤ L} := by
    rw [ENNReal.inv_two_add_inv_two]
    calc (1 : ℝ≥0∞) = mu p Set.univ := measure_univ.symm
      _ ≤ _ := (measure_mono hcov).trans (measure_union_le _ _)
      _ ≤ _ := by gcongr; exact hbad.trans hhalf
  exact ENNReal.le_of_add_le_add_left (by simp) h1

/-- **U14.3**: `μ{X(1,2m) = ∅} ≥ exp(-K √(2m))` for large `m`. -/
theorem subexp_lower (p : unitInterval) : ∃ K : ℝ, 0 < K ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    Real.exp (-K * Real.sqrt (2 * m)) ≤
      (mu p {X | window X 1 (2 * (m : ℤ)) = Reduced.empty}).toReal := by
  obtain ⟨a, ha, hhalf⟩ := half_good p
  have hlog : 0 < Real.log 288 := Real.log_pos (by norm_num)
  refine ⟨(a + 2) * Real.log 288, by positivity, ⌈(2 * a + 2) ^ 2⌉₊ + 1, fun m hm => ?_⟩
  set x := Real.sqrt (2 * (m : ℝ)) with hx
  have hm' : ((⌈(2 * a + 2) ^ 2⌉₊ : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hm
  have hceil := Nat.le_ceil ((2 * a + 2) ^ 2)
  have hx2 : x ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
  have hxa : 2 * a + 2 ≤ x := (Real.le_sqrt' (by positivity)).2 (by linarith)
  have hx1 : 1 ≤ x := by linarith
  set J := ⌈a * x⌉₊ with hJdef
  have hJ : (J : ℝ) < a * x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hJm : J < m := by
    have : a * x + 1 < (m : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hxa) (by positivity : (0 : ℝ) ≤ x)]
    exact_mod_cast hJ.trans this
  set n := 2 * m - 2 * J with hn
  have hn1 : 1 ≤ n := by omega
  have hne : Even n := ⟨m - J, by omega⟩
  have hL : a * Real.sqrt (n : ℝ) ≤ J := by
    calc a * Real.sqrt n ≤ a * x := by
          gcongr
          have : n ≤ 2 * m := by omega
          exact Real.sqrt_le_sqrt (by exact_mod_cast this)
      _ ≤ J := Nat.le_ceil _
  have h2 := core2 p n J hne
  have hhalf' := hhalf n hn1 J hL
  rw [show n + 2 * J = 2 * m by omega] at h2
  have hset : {X : Seq | window X 1 (2 * (m : ℤ)) = Reduced.empty} =
      {X | reduce (segN X 1 (2 * m)) = Reduced.empty} := by
    ext X; simp only [Set.mem_setOf_eq]
    rw [show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, window_nat]
  rw [hset]
  set u := mu p {X | reduce (segN X 1 (2 * m)) = Reduced.empty}
  have h3 : ENNReal.ofReal ((1 / 6 : ℝ) ^ (2 * J)) * 2⁻¹ ≤ ((J : ℝ≥0∞) + 1) ^ 2 * u :=
    le_trans (by gcongr) h2
  have hfin : ((J : ℝ≥0∞) + 1) ^ 2 * u ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  have h4 := ENNReal.toReal_mono hfin h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_pow, ENNReal.toReal_add (by simp)
    (by simp), ENNReal.toReal_natCast, ENNReal.toReal_one] at h4
  have hpos : (0 : ℝ) < ((J : ℝ) + 1) ^ 2 := by positivity
  have h5 : (1 / 6 : ℝ) ^ (2 * J) * 2⁻¹ / ((J + 1) ^ 2) ≤ u.toReal := by
    rw [div_le_iff₀ hpos]; linarith [h4]
  refine le_trans ?_ h5
  have hJ2 : ((J : ℝ) + 1) ^ 2 ≤ 4 ^ J := by
    have h6 : J + 1 ≤ 2 ^ J := Nat.lt_two_pow_self
    have h7 : ((J : ℝ) + 1) ≤ 2 ^ J := by exact_mod_cast h6
    calc ((J : ℝ) + 1) ^ 2 ≤ (2 ^ J) ^ 2 := by gcongr
      _ = 4 ^ J := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hA : (1 / 288 : ℝ) ^ (J + 1) ≤ (1 / 6 : ℝ) ^ (2 * J) * 2⁻¹ / ((J + 1) ^ 2) := by
    rw [le_div_iff₀ hpos]
    calc (1 / 288 : ℝ) ^ (J + 1) * ((J : ℝ) + 1) ^ 2 ≤ (1 / 288) ^ (J + 1) * 4 ^ J := by gcongr
      _ = ((1 / 288) * 4 : ℝ) ^ J * (1 / 288) := by rw [mul_pow, pow_succ]; ring
      _ ≤ (1 / 36 : ℝ) ^ J * (1 / 2) := by gcongr <;> norm_num
      _ = (1 / 6 : ℝ) ^ (2 * J) * 2⁻¹ := by rw [pow_mul]; norm_num
  have hB : Real.exp (-((a + 2) * Real.log 288) * x) ≤ (1 / 288 : ℝ) ^ (J + 1) := by
    rw [show (1 / 288 : ℝ) = Real.exp (-Real.log 288) by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 288)]; norm_num,
      ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have : ((J + 1 : ℕ) : ℝ) ≤ (a + 2) * x := by push_cast; nlinarith
    nlinarith
  exact hB.trans hA

/-- **U14.4**: `n⁻¹ log μ{X(1,n) = ∅} → 0`, along even `n` (see `Sheffield.logprobtozero`). -/
theorem logprobtozero_aux (p : unitInterval) :
    Tendsto (fun m : ℕ =>
        Real.log (mu p {X | window X 1 (2 * m) = Reduced.empty}).toReal / (2 * m : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨K, hK, m₀, hlow⟩ := subexp_lower p
  have hsq : Tendsto (fun m : ℕ => Real.sqrt (2 * (m : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hlim : Tendsto (fun m : ℕ => -K * (Real.sqrt (2 * (m : ℝ)))⁻¹) atTop (𝓝 0) := by
    simpa using hsq.inv_tendsto_atTop.const_mul (-K)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (max m₀ 1)] with m hm
    have hm1 : 1 ≤ m := le_of_max_le_right hm
    have h := hlow m (le_of_max_le_left hm)
    have hlog : -K * Real.sqrt (2 * m) ≤
        Real.log (mu p {X | window X 1 (2 * (m : ℤ)) = Reduced.empty}).toReal := by
      rw [← Real.log_exp (-K * Real.sqrt (2 * m))]
      exact Real.log_le_log (Real.exp_pos _) h
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hx : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.2 (by positivity)
    have hx2 : Real.sqrt (2 * (m : ℝ)) ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
    rw [← div_eq_mul_inv, div_le_div_iff₀ hx (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hlog hx.le]
  · filter_upwards with m
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply Real.log_nonpos ENNReal.toReal_nonneg
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

/-! ## U15: the infinite-volume limit

Let `S ⊆ [-R, R]`, `r := 2R + 1`, `A := {X : X(i) = v(i), i ∈ S}`, `A_k := {X(k+i) = v(i), i ∈ S}`,
`E_N := {X(1,N) = ∅}`, `u_N := μ(E_N)` and `Z_k := 1_{A_k} - μ(A)`, `F_N := Σ_{k=1}^N Z_k`.

* **U15.1** (`lhs_bound`): the Lean left-hand side minus `μ(A)` equals `∫_{E_N} F_N / (N u_N)`, so it
  is at most `η + μ(|F_N| ≥ ηN) / u_N` in absolute value.
* **U15.2** (`total_tail`): the `Z_k` with `k` in a fixed residue class mod `r` depend on pairwise
  disjoint windows, hence are independent (`iIndepFun_of_depOn`); they are bounded, hence
  `1/4`-sub-Gaussian (Hoeffding's lemma). Hoeffding's inequality per class (`class_tail`) and a
  union bound give `μ(|F_N| ≥ tN) ≤ 2r·exp(-(2t²/r²)N)`.
* **U15.3** (`infinite_volume_limit`): with `u_N ≥ exp(-K√N)` (U14.3) the error term is
  `2r·exp(-(2η²/r²)N + K√N) → 0`.
-/

open Sheffield.Proved.IS

section U15

variable (p : unitInterval)

lemma depOn_biInter {ι : Type*} (W : ι → Finset ℤ) (B : ι → Set Seq)
    (hB : ∀ i, DepOn (W i) (B i)) (J : Finset ι) : DepOn (J.biUnion W) (⋂ i ∈ J, B i) := by
  intro X X' h
  simp only [Set.mem_iInter]
  exact forall₂_congr fun i hi => hB i X X' (fun j hj => h j (Finset.mem_biUnion.2 ⟨i, hi, hj⟩))

lemma measure_biInter_depOn {ι : Type*} (W : ι → Finset ℤ) (hW : Pairwise (Function.onFun Disjoint W))
    (B : ι → Set Seq) (hB : ∀ i, DepOn (W i) (B i)) (J : Finset ι) :
    mu p (⋂ i ∈ J, B i) = ∏ i ∈ J, mu p (B i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert hj, ← ih]
    refine indep_inter p ?_ (hB j) (depOn_biInter W B hB J)
    rw [Finset.disjoint_biUnion_right]
    intro i hi
    exact hW (by rintro rfl; exact hj hi)

/-- Functions of pairwise disjoint coordinate windows are independent. -/
lemma iIndepFun_of_depOn {ι : Type*} (W : ι → Finset ℤ) (hW : Pairwise (Function.onFun Disjoint W))
    (f : ι → Seq → ℝ) (hf : ∀ i X X', (∀ j ∈ W i, X j = X' j) → f i X = f i X') :
    iIndepFun f (mu p) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro J sets _
  exact measure_biInter_depOn p W hW (fun i => f i ⁻¹' sets i)
    (fun i X X' h => by simp only [Set.mem_preimage, hf i X X' h]) J

/-- The cylinder event `{X(k+i) = v(i), i ∈ S}`. -/
def Acyl (S : Finset ℤ) (v : ℤ → Sym) (k : ℤ) : Set Seq := {X | ∀ i ∈ S, X (k + i) = v i}

lemma depOn_Ak (S : Finset ℤ) (v : ℤ → Sym) (k : ℤ) : DepOn (S.image (k + ·)) (Acyl S v k) := by
  intro X X' h
  simp only [Acyl, Set.mem_setOf_eq]
  refine forall₂_congr fun i hi => ?_
  rw [h (k + i) (Finset.mem_image_of_mem _ hi)]

lemma measurableSet_Ak (S : Finset ℤ) (v : ℤ → Sym) (k : ℤ) : MeasurableSet (Acyl S v k) :=
  (depOn_Ak S v k).measurableSet

lemma mu_Ak (S : Finset ℤ) (v : ℤ → Sym) (k : ℤ) :
    mu p (Acyl S v k) = mu p {X | ∀ i ∈ S, X i = v i} := by
  have h1 : Acyl S v k = shiftBy k ⁻¹' {X | ∀ i ∈ S, X i = v i} := by
    ext X; simp [Acyl, shiftBy, add_comm]
  have h2 : {X : Seq | ∀ i ∈ S, X i = v i} = Acyl S v 0 := by ext X; simp [Acyl]
  rw [h1, (mp_shiftBy p k).measure_preimage]
  rw [h2]; exact (measurableSet_Ak S v 0).nullMeasurableSet

/-- The centred indicator `Z_k = 1_{A_k} - a`. -/
def Zc (S : Finset ℤ) (v : ℤ → Sym) (a : ℝ) (k : ℤ) (X : Seq) : ℝ :=
  (Acyl S v k).indicator (fun _ => (1 : ℝ)) X - a

lemma Zk_congr (S : Finset ℤ) (v : ℤ → Sym) (a : ℝ) (k : ℤ) (X X' : Seq)
    (h : ∀ j ∈ S.image (k + ·), X j = X' j) : Zc S v a k X = Zc S v a k X' := by
  have := depOn_Ak S v k X X' h
  unfold Zc
  by_cases hX : X ∈ Acyl S v k
  · rw [Set.indicator_of_mem hX, Set.indicator_of_mem (this.1 hX)]
  · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem (fun h' => hX (this.2 h'))]

lemma measurable_Zk (S : Finset ℤ) (v : ℤ → Sym) (a : ℝ) (k : ℤ) : Measurable (Zc S v a k) :=
  (measurable_const.indicator (measurableSet_Ak S v k)).sub measurable_const

lemma subG_Zk (S : Finset ℤ) (v : ℤ → Sym) (k : ℤ) :
    HasSubgaussianMGF (Zc S v (mu p {X | ∀ i ∈ S, X i = v i}).toReal k) (1 / 4) (mu p) := by
  have h := hasSubgaussianMGF_of_mem_Icc (μ := mu p)
    (X := (Acyl S v k).indicator (fun _ => (1 : ℝ))) (a := 0) (b := 1)
    (measurable_const.indicator (measurableSet_Ak S v k)).aemeasurable
    (ae_of_all _ fun X => by by_cases hX : X ∈ Acyl S v k <;> simp [hX])
  have hint : ∫ X, (Acyl S v k).indicator (fun _ => (1 : ℝ)) X ∂(mu p) =
      (mu p {X | ∀ i ∈ S, X i = v i}).toReal := by
    rw [integral_indicator_const _ (measurableSet_Ak S v k), smul_eq_mul, mul_one,
      measureReal_def, mu_Ak]
  have hc0 : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4 := by
    rw [sub_zero, nnnorm_one]; norm_num
  rw [hint, hc0] at h
  exact h

/-- **U15.2, one residue class**: Hoeffding's inequality. -/
lemma class_tail (g : ℤ → Seq → ℝ) (R : ℕ)
    (hg : ∀ (k : ℤ) (X X' : Seq), (∀ j ∈ Finset.Icc (k - R) (k + R), X j = X' j) → g k X = g k X')
    (hsub : ∀ k, HasSubgaussianMGF (g k) (1 / 4) (mu p)) (N : ℕ) (c : ℤ) {ε : ℝ}
    (hε : 0 < ε) :
    (mu p).real {X | ε ≤ ∑ k ∈ (Finset.Icc (1 : ℤ) N).filter (fun k => k % (2 * R + 1 : ℤ) = c),
      g k X} ≤ Real.exp (-2 * ε ^ 2 / N) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = 2 * R + 1 := ⟨_, rfl⟩
  rw [← hr]
  have hind : iIndepFun (fun i : {k : ℤ // k % r = c} => g i.val) (mu p) := by
    refine iIndepFun_of_depOn p (fun i : {k : ℤ // k % r = c} => Finset.Icc (i.val - R) (i.val + R))
      ?_ (fun i : {k : ℤ // k % r = c} => g i.val) (fun i X X' h => hg i.val X X' h)
    intro i j hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    apply hij
    simp only [Finset.mem_Icc] at hx hx'
    have hd : r ∣ i.val - j.val := Int.ModEq.dvd (j.2.trans i.2.symm)
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    exact Subtype.ext (by omega)
  set s : Finset {k : ℤ // k % r = c} := (Finset.Icc (1 : ℤ) N).subtype (fun k => k % r = c)
    with hs
  have hsum : ∀ X, ∑ k ∈ (Finset.Icc (1 : ℤ) N).filter (fun k => k % r = c), g k X =
      ∑ i ∈ s, g i.val X := fun X => (Finset.sum_subtype_eq_sum_filter (fun k => g k X)).symm
  simp_rw [hsum]
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (c := fun _ => (1 / 4 : ℝ≥0)) (s := s)
    (fun i _ => hsub i.val) hε.le
  by_cases hs0 : s.card = 0
  · rw [Finset.card_eq_zero] at hs0
    have : {X : Seq | ε ≤ ∑ i ∈ s, g i.val X} = ∅ := by
      ext X; simp only [hs0, Finset.sum_empty, Set.mem_setOf_eq, Set.mem_empty_iff_false,
        iff_false, not_le]; exact hε
    rw [this, measureReal_empty]; exact (Real.exp_pos _).le
  · refine hH.trans (Real.exp_le_exp.2 ?_)
    have hcard : (s.card : ℝ) ≤ N := by
      have h1 : s.card ≤ (Finset.Icc (1 : ℤ) N).card := by
        rw [hs, Finset.card_subtype]; exact Finset.card_filter_le _ _
      have h2 : (Finset.Icc (1 : ℤ) N).card = N := by simp
      exact_mod_cast h2 ▸ h1
    have hpos : (0 : ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero hs0
    simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_natCast]
    push_cast
    have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hpos hcard
    rw [div_le_div_iff₀ (by linarith) hNpos]
    nlinarith [sq_nonneg ε]

/-- **U15.2**: Hoeffding by residue classes. -/
lemma total_tail (g : ℤ → Seq → ℝ) (R : ℕ)
    (hg : ∀ (k : ℤ) (X X' : Seq), (∀ j ∈ Finset.Icc (k - R) (k + R), X j = X' j) → g k X = g k X')
    (hsub : ∀ k, HasSubgaussianMGF (g k) (1 / 4) (mu p))
    (hsub' : ∀ k, HasSubgaussianMGF (fun X => -g k X) (1 / 4) (mu p))
    (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    (mu p).real {X | t * N ≤ |∑ k ∈ Finset.Icc (1 : ℤ) N, g k X|} ≤
      2 * (2 * R + 1) * Real.exp (-(2 * t ^ 2 / (2 * R + 1) ^ 2) * N) := by
  classical
  set r : ℤ := 2 * R + 1 with hr
  set ε : ℝ := t * N / (2 * R + 1) with hεdef
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hε : 0 < ε := by positivity
  set T := Finset.Ico (0 : ℤ) r with hT
  set Bp : ℤ → Set Seq := fun c => {X | ε ≤ ∑ k ∈ (Finset.Icc (1 : ℤ) N).filter
    (fun k => k % (2 * R + 1 : ℤ) = c), g k X} with hBp
  set Bm : ℤ → Set Seq := fun c => {X | ε ≤ ∑ k ∈ (Finset.Icc (1 : ℤ) N).filter
    (fun k => k % (2 * R + 1 : ℤ) = c), (fun X => -g k X) X} with hBm
  have hsub_set : {X | t * N ≤ |∑ k ∈ Finset.Icc (1 : ℤ) N, g k X|} ⊆ ⋃ c ∈ T, (Bp c ∪ Bm c) := by
    intro X hX
    by_contra hne
    simp only [Set.mem_iUnion, not_exists, Set.mem_union, not_or, hBp, hBm, Set.mem_setOf_eq,
      not_le, exists_prop, not_and] at hne
    simp only [Set.mem_setOf_eq] at hX
    have hmaps : ∀ k ∈ Finset.Icc (1 : ℤ) N, k % r ∈ T := fun k _ =>
      Finset.mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have hsplit := Finset.sum_fiberwise_of_maps_to hmaps (fun k => g k X)
    have hTne : T.Nonempty := ⟨0, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
    have hlt : |∑ k ∈ Finset.Icc (1 : ℤ) N, g k X| < t * N := by
      rw [← hsplit]
      calc |∑ c ∈ T, ∑ k ∈ (Finset.Icc (1 : ℤ) N).filter (fun k => k % r = c), g k X|
          ≤ ∑ c ∈ T, |∑ k ∈ (Finset.Icc (1 : ℤ) N).filter (fun k => k % r = c), g k X| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _c ∈ T, ε := by
            apply Finset.sum_lt_sum_of_nonempty hTne
            intro c hc
            obtain ⟨h1, h2⟩ := hne c hc
            rw [Finset.sum_neg_distrib] at h2
            exact abs_lt.2 ⟨by linarith, h1⟩
        _ = t * N := by
            rw [Finset.sum_const, nsmul_eq_mul, hT, Int.card_Ico, sub_zero, hεdef]
            have : ((r.toNat : ℕ) : ℝ) = 2 * R + 1 := by
              rw [hr]; push_cast
              have : ((2 * (R : ℤ) + 1).toNat : ℤ) = 2 * R + 1 := Int.toNat_of_nonneg (by omega)
              exact_mod_cast this
            rw [this]; field_simp
    linarith
  have hb : ∀ c ∈ T, (mu p).real (Bp c ∪ Bm c) ≤ 2 * Real.exp (-2 * ε ^ 2 / N) := by
    intro c _
    refine (measureReal_union_le _ _).trans ?_
    have h1 := class_tail p g R hg hsub N c hε
    have h2 := class_tail p (fun k X => -g k X) R
      (fun k X X' h => by simp only [hg k X X' h]) hsub' N c hε
    rw [two_mul]; exact add_le_add h1 h2
  calc (mu p).real {X | t * N ≤ |∑ k ∈ Finset.Icc (1 : ℤ) N, g k X|}
      ≤ (mu p).real (⋃ c ∈ T, (Bp c ∪ Bm c)) := measureReal_mono hsub_set (measure_ne_top _ _)
    _ ≤ ∑ c ∈ T, (mu p).real (Bp c ∪ Bm c) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ T, 2 * Real.exp (-2 * ε ^ 2 / N) := Finset.sum_le_sum hb
    _ = 2 * (2 * R + 1) * Real.exp (-(2 * t ^ 2 / (2 * R + 1) ^ 2) * N) := by
        rw [Finset.sum_const, nsmul_eq_mul, hT, Int.card_Ico, sub_zero]
        have : ((r.toNat : ℕ) : ℝ) = 2 * R + 1 := by
          rw [hr]
          have : ((2 * (R : ℤ) + 1).toNat : ℤ) = 2 * R + 1 := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        rw [this]
        have he : -2 * ε ^ 2 / N = -(2 * t ^ 2 / (2 * R + 1) ^ 2) * N := by
          rw [hεdef]; field_simp
        rw [he]; ring

/-- **U15.1**: the left-hand side as a conditional expectation, and its deviation bound. -/
lemma lhs_bound (S : Finset ℤ) (v : ℤ → Sym) (N : ℕ) (hN : 1 ≤ N)
    (hu : 0 < (mu p {X | window X 1 (N : ℤ) = Reduced.empty}).toReal) {η : ℝ} (hη : 0 < η) :
    |(∑ k ∈ Finset.Icc (1 : ℤ) N, (ProbabilityTheory.cond (mu p)
        {X | window X 1 (N : ℤ) = Reduced.empty} {X | ∀ i ∈ S, X (k + i) = v i}).toReal) /
        (N : ℝ) - (mu p {X | ∀ i ∈ S, X i = v i}).toReal|
      ≤ η + (mu p).real {X | η * N ≤ |∑ k ∈ Finset.Icc (1 : ℤ) N,
          Zc S v (mu p {X | ∀ i ∈ S, X i = v i}).toReal k X|} /
        (mu p {X | window X 1 (N : ℤ) = Reduced.empty}).toReal := by
  set E := {X : Seq | window X 1 (N : ℤ) = Reduced.empty} with hEdef
  set a := (mu p {X : Seq | ∀ i ∈ S, X i = v i}).toReal with ha
  set u := (mu p E).toReal with hudef
  set F : Seq → ℝ := fun X => ∑ k ∈ Finset.Icc (1 : ℤ) N, Zc S v a k X with hF
  set B := {X | η * N ≤ |F X|} with hB
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hE : MeasurableSet E := by
    have : DepOn (Finset.Icc 1 (N : ℤ)) E := by
      intro X X' h
      simp only [hEdef, Set.mem_setOf_eq]
      rw [window_congr (fun k h1 h2 => h k (Finset.mem_Icc.2 ⟨h1, h2⟩)) le_rfl]
    exact this.measurableSet
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have ha1 : a ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hZb : ∀ k X, |Zc S v a k X| ≤ 1 := by
    intro k X; unfold Zc
    by_cases hX : X ∈ Acyl S v k
    · rw [Set.indicator_of_mem hX, abs_le]; constructor <;> linarith
    · rw [Set.indicator_of_notMem hX, abs_le]; constructor <;> linarith
  have hFm : Measurable F := Finset.measurable_sum _ (fun k _ => measurable_Zk S v a k)
  have hBm : MeasurableSet B := measurableSet_le measurable_const (continuous_abs.measurable.comp hFm)
  have hint : ∀ k, Integrable (Zc S v a k) ((mu p).restrict E) := fun k =>
    Integrable.of_bound (measurable_Zk S v a k).aestronglyMeasurable 1
      (ae_of_all _ fun X => by rw [Real.norm_eq_abs]; exact hZb k X)
  have hk : ∀ k, ∫ X in E, Zc S v a k X ∂(mu p) = (mu p (E ∩ Acyl S v k)).toReal - a * u := by
    intro k
    unfold Zc
    rw [integral_sub ((integrable_const 1).indicator (measurableSet_Ak S v k))
      (integrable_const a), integral_indicator_const _ (measurableSet_Ak S v k), setIntegral_const,
      measureReal_restrict_apply (measurableSet_Ak S v k), smul_eq_mul, smul_eq_mul, mul_one,
      Set.inter_comm, measureReal_def, measureReal_def, mul_comm]
  have hcond : ∀ k, (ProbabilityTheory.cond (mu p) E {X | ∀ i ∈ S, X (k + i) = v i}).toReal =
      (mu p (E ∩ Acyl S v k)).toReal / u := by
    intro k
    rw [cond_apply hE, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]; rfl
  have hcard : ((Finset.Icc (1 : ℤ) N).card : ℝ) = N := by simp
  have hLHS : (∑ k ∈ Finset.Icc (1 : ℤ) N,
      (ProbabilityTheory.cond (mu p) E {X | ∀ i ∈ S, X (k + i) = v i}).toReal) / N - a =
      (∫ X in E, F X ∂(mu p)) / (N * u) := by
    simp_rw [hcond]
    rw [hF, integral_finsetSum _ (fun k _ => hint k)]
    simp_rw [hk]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.sum_div]
    field_simp
  have hpt : ∀ X, |F X| ≤ η * N + N * B.indicator (fun _ => (1 : ℝ)) X := by
    intro X
    by_cases hX : X ∈ B
    · rw [Set.indicator_of_mem hX, mul_one]
      have : |F X| ≤ N := by
        calc |F X| ≤ ∑ k ∈ Finset.Icc (1 : ℤ) N, |Zc S v a k X| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.Icc (1 : ℤ) N, (1 : ℝ) := Finset.sum_le_sum (fun k _ => hZb k X)
          _ = N := by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_one]
      nlinarith
    · rw [Set.indicator_of_notMem hX, mul_zero, add_zero]
      simp only [hB, Set.mem_setOf_eq, not_le] at hX; exact hX.le
  have hFint : Integrable F ((mu p).restrict E) := integrable_finsetSum _ (fun k _ => hint k)
  have hind : Integrable (fun X => (N : ℝ) * B.indicator (fun _ => (1 : ℝ)) X) ((mu p).restrict E) :=
    ((integrable_const (1 : ℝ)).indicator hBm).const_mul _
  have hD : |∫ X in E, F X ∂(mu p)| ≤ η * N * u + N * (mu p).real B := by
    calc |∫ X in E, F X ∂(mu p)| ≤ ∫ X in E, |F X| ∂(mu p) := abs_integral_le_integral_abs
      _ ≤ ∫ X in E, (η * N + N * B.indicator (fun _ => (1 : ℝ)) X) ∂(mu p) :=
          integral_mono hFint.abs ((integrable_const _).add hind) hpt
      _ = η * N * u + N * (mu p).real (B ∩ E) := by
          rw [integral_add (integrable_const _) hind, setIntegral_const, integral_const_mul,
            integral_indicator_const _ hBm, measureReal_restrict_apply hBm,
            smul_eq_mul, smul_eq_mul, mul_one, measureReal_def]
          ring
      _ ≤ η * N * u + N * (mu p).real B := by
          gcongr <;> first | exact Set.inter_subset_left | exact measure_ne_top _ _
  rw [hLHS, abs_div, abs_of_pos (by positivity : (0 : ℝ) < N * u), div_le_iff₀ (by positivity)]
  have : (mu p).real B / u * (N * u) = N * (mu p).real B := by field_simp
  nlinarith [this]

lemma exp_tail (c K δ : ℝ) (hc : 0 < c) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → Real.exp (-c * (2 * m) + K * Real.sqrt (2 * m)) < δ := by
  have hlim : Tendsto (fun m : ℕ => Real.exp (-(c * m))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc))
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
  set q := K / c with hqdef
  refine ⟨max m₂ ⌈2 * q ^ 2⌉₊, fun m hm => ?_⟩
  have hq : 0 < q := div_pos hK hc
  have hKq : K = q * c := by rw [hqdef]; field_simp
  have hm' : 2 * q ^ 2 ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hm)
  set x := Real.sqrt (2 * (m : ℝ)) with hx
  have hx2 : x ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
  have hxq : 2 * q ≤ x := (Real.le_sqrt' (by positivity)).2 (by nlinarith)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hle : -c * (2 * m) + K * x ≤ -(c * m) := by
    rw [hKq]
    nlinarith [mul_le_mul_of_nonneg_left hxq (by positivity : 0 ≤ c * x)]
  calc Real.exp (-c * (2 * m) + K * x) ≤ Real.exp (-(c * m)) := Real.exp_le_exp.2 hle
    _ < δ := hm₂ m (le_of_max_le_left hm)

end U15

end Sheffield.Proved.SE

namespace Sheffield.Proved

open Sheffield.Proved.SE

/-- **U14** (e.logprobtozero, l.883): `n⁻¹ log μ{X(1,n) = ∅} → 0`, along even `n`.

FAITHFULNESS NOTE: for odd `n` the event is empty (a word reducing to `∅` has even length), so
`log 0 = -∞` and the paper's limit only makes sense along even `n`. We write `n = 2m`. -/
theorem _root_.Sheffield.logprobtozero (p : unitInterval) :
    Tendsto (fun m : ℕ =>
        Real.log (mu p {X | window X 1 (2 * m) = Reduced.empty}).toReal / (2 * m : ℝ))
      atTop (𝓝 0) :=
  logprobtozero_aux p

/-- **U15** (l.892). Sample `X(1)…X(N)` conditioned on `X(1,N) = ∅`, pick `k` uniformly in
`{1, …, N}`, and recenter at `k`. As `N → ∞` (along even `N`), the law of the recentered sequence
converges locally to `μ`: for every finite window `S ⊆ ℤ` and every pattern `v`, the probability
that `X(k+i) = v(i)` for all `i ∈ S` tends to `μ{X(i) = v(i), i ∈ S}`.

FAITHFULNESS NOTE: the paper does not say what the recentered sequence is outside `[1,N]`. We keep
the `μ`-samples there (the conditioning only involves `X(1), …, X(N)`). This affects only a
fraction `O(|S|/N)` of the `k`, so it does not change the limit. Convergence in law of a
`Θ^ℤ`-valued process is expressed through cylinder events (local convergence). -/
theorem _root_.Sheffield.infinite_volume_limit (p : unitInterval) (S : Finset ℤ) (v : ℤ → Sym) :
    Tendsto (fun m : ℕ =>
        (∑ k ∈ Finset.Icc (1 : ℤ) (2 * m),
          (ProbabilityTheory.cond (mu p) {X | window X 1 (2 * m) = Reduced.empty}
            {X | ∀ i ∈ S, X (k + i) = v i}).toReal) / (2 * m : ℝ))
      atTop (𝓝 (mu p {X | ∀ i ∈ S, X i = v i}).toReal) := by
  set a := (mu p {X : Seq | ∀ i ∈ S, X i = v i}).toReal with ha
  obtain ⟨K, hK, m₀, hlow⟩ := subexp_lower p
  set R : ℕ := S.sup Int.natAbs with hRdef
  have hR : ∀ i ∈ S, |i| ≤ R := fun i hi => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.le_sup (f := Int.natAbs) hi
  have hg : ∀ (k : ℤ) (X X' : Seq), (∀ j ∈ Finset.Icc (k - R) (k + R), X j = X' j) →
      Zc S v a k X = Zc S v a k X' := by
    intro k X X' h
    apply Zk_congr
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    have := hR i hi
    rw [abs_le] at this
    exact h _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hsub : ∀ k, HasSubgaussianMGF (Zc S v a k) (1 / 4) (mu p) := fun k => subG_Zk p S v k
  have hsub' : ∀ k, HasSubgaussianMGF (fun X => -Zc S v a k X) (1 / 4) (mu p) :=
    fun k => (subG_Zk p S v k).neg
  set r : ℝ := 2 * R + 1 with hr
  have hr0 : 0 < r := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := ε / 2 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨m₁, hm₁⟩ := exp_tail (2 * η ^ 2 / r ^ 2) K (ε / (4 * r)) (by positivity) hK
    (by positivity)
  refine ⟨max (max m₀ m₁) 1, fun m hm => ?_⟩
  have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)
  have hm1 : m₁ ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm)
  have hm2 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hlow' := hlow m hm0
  set u := (mu p {X : Seq | window X 1 (2 * (m : ℤ)) = Reduced.empty}).toReal with hu
  have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hlow'
  have hb := lhs_bound p S v (2 * m) (by omega) (by push_cast; exact hu0) hη
  have ht := total_tail p (Zc S v a) R hg hsub hsub' (2 * m) (by omega) hη
  push_cast at hb ht
  rw [Real.dist_eq]
  set μB := (mu p).real {X | η * (2 * m) ≤ |∑ k ∈ Finset.Icc (1 : ℤ) (2 * m), Zc S v a k X|}
  have hμB : 0 ≤ μB := measureReal_nonneg
  have h1 : μB / u ≤ 2 * r * Real.exp (-(2 * η ^ 2 / r ^ 2) * (2 * m)) /
      Real.exp (-K * Real.sqrt (2 * m)) :=
    div_le_div₀ (by positivity) ht (Real.exp_pos _) hlow'
  have h2 : 2 * r * Real.exp (-(2 * η ^ 2 / r ^ 2) * (2 * m)) /
      Real.exp (-K * Real.sqrt (2 * m)) =
      2 * r * Real.exp (-(2 * η ^ 2 / r ^ 2) * (2 * m) + K * Real.sqrt (2 * m)) := by
    rw [mul_div_assoc, ← Real.exp_sub]; ring_nf
  have h3 := hm₁ m hm1
  have h4 : 2 * r * Real.exp (-(2 * η ^ 2 / r ^ 2) * (2 * m) + K * Real.sqrt (2 * m)) < ε / 2 := by
    calc 2 * r * Real.exp (-(2 * η ^ 2 / r ^ 2) * (2 * m) + K * Real.sqrt (2 * m))
        < 2 * r * (ε / (4 * r)) := by gcongr
      _ = ε / 2 := by field_simp; ring
  calc |_ - a| ≤ η + μB / u := hb
    _ < ε := by rw [hηdef]; linarith

end Sheffield.Proved
