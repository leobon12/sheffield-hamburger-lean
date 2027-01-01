/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Proofs.FinalT1

/-!
# R1 `generalization`

Plan: `hard_plans.md`, §5, with the following simplifications.

* **Factorisation through the reduced word** (`run_reduce`): for every embedded stack `S` and
  word `u`, `S.run u = pushes (S.run ord(u)) bur(u)`, where `reduce u = (ord(u), bur(u))`.
  Hence the `𝒟`-displacements of two runs on the same word differ only through the orders
  `ord(u)`, i.e. through the orders of `u` that reach the initial stack.
* **R1.1/R1.2 (`p ≤ 1/2`).** Typed orders move `𝒟` by a stack-independent amount, so two runs
  differ by at most `2 #F(ord(u)) ≤ 2 numF X 1 n` (`eat_diff`), and `E numF = o(√n)` (T1).
* **R1.3/R1.4 (`p > 1/2`).** Localisation (`eat_loc`) plus `monotonicity` (L8) on stacks cut
  below depth `L` give `|Δ(S) - Δ(S')| ≤ h` when the top `L` burgers of both stacks have
  `h`-close `dx`-sums and enough burgers of each type (`sandwich`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield.Proved.Gen
open Sheffield Sheffield.Proved

/-! ## 1. The stack dynamics factors through the reduced word -/

/-- Push a list of burgers (first element first). -/
def pushes (S : EStack) (bs : List Burger) : EStack := S.run (bs.map Sym.burger)

lemma pushes_nil (S : EStack) : pushes S [] = S := rfl
lemma pushes_cons (S : EStack) (b : Burger) (l : List Burger) :
    pushes S (b :: l) = pushes (S.push b) l := rfl

lemma pushes_append (S : EStack) (l₁ l₂ : List Burger) :
    pushes S (l₁ ++ l₂) = pushes (pushes S l₁) l₂ := by
  unfold pushes; rw [List.map_append, run_append]

lemma pushes_tip1 (S : EStack) (l : List Burger) :
    (pushes S l).tip.1 = S.tip.1 + Frac2.dxs l := by
  induction l generalizing S with
  | nil => simp [pushes_nil, Frac2.dxs]
  | cons b l ih =>
    rw [pushes_cons, ih, Frac2.dxs_cons]
    simp only [EStack.push]; ring

lemma consume_push_pos (S : EStack) (b : Burger) (P : Burger → Bool) (h : P b = true) :
    (S.push b).consume P = S := by
  have hex : ∃ k, P ((S.push b).stack k) = true := ⟨0, h⟩
  unfold EStack.consume
  rw [dif_pos hex]
  have h0 : Nat.find hex = 0 := (Nat.find_eq_zero hex).2 h
  rw [h0]
  obtain ⟨s, t⟩ := S
  simp only [EStack.push, EStack.mk.injEq]
  refine ⟨?_, ?_⟩
  · funext i; simp [EStack.removeAt]
  · ext <;> simp

lemma consume_push_neg (S : EStack) (b : Burger) (P : Burger → Bool) (h : P b = false) :
    (S.push b).consume P = (S.consume P).push b := by
  by_cases hex : ∃ k, P (S.stack k) = true
  · have hex' : ∃ k, P ((S.push b).stack k) = true := by
      obtain ⟨k, hk⟩ := hex; exact ⟨k + 1, hk⟩
    obtain ⟨m, hm1, hm2, hm3⟩ := consume_eq S P hex
    obtain ⟨m', hm1', hm2', hm3'⟩ := consume_eq (S.push b) P hex'
    have hm' : m' = m + 1 := by
      rcases m' with _ | m'
      · exact absurd hm1' (by simp [EStack.push, h])
      · have e1 : P (S.stack m') = true := hm1'
        have e2 : ∀ i < m', P (S.stack i) = false := fun i hi => hm2' (i + 1) (by omega)
        rcases lt_trichotomy m' m with h1 | h1 | h1
        · rw [hm2 m' h1] at e1; exact absurd e1 (by simp)
        · rw [h1]
        · rw [e2 m h1] at hm1; exact absurd hm1 (by simp)
    rw [hm3', hm3, hm']
    obtain ⟨s, t⟩ := S
    simp only [consAt, EStack.push, EStack.mk.injEq]
    refine ⟨?_, ?_⟩
    · funext i
      rcases i with _ | i
      · simp [EStack.removeAt]
      · simp only [EStack.removeAt, Nat.add_lt_add_iff_right]
        try (split_ifs <;> rfl)
    · ext <;> (try simp) <;> (try ring)
  · have hex' : ¬ ∃ k, P ((S.push b).stack k) = true := by
      rintro ⟨k, hk⟩
      rcases k with _ | k
      · simp [EStack.push, h] at hk
      · exact hex ⟨k, hk⟩
    unfold EStack.consume
    rw [dif_neg hex', dif_neg hex]

lemma consume_pushes_none (P : Burger → Bool) :
    ∀ (l : List Burger) (S : EStack), (∀ x ∈ l, P x = false) →
      (pushes S l).consume P = pushes (S.consume P) l
  | [], _, _ => rfl
  | b :: l, S, h => by
    rw [pushes_cons, consume_pushes_none P l _ (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      consume_push_neg S b P (h b List.mem_cons_self), pushes_cons]

lemma consume_pushes_some (P : Burger → Bool) (S : EStack) (l₁ l₂ : List Burger) (y : Burger)
    (hy : P y = true) (h2 : ∀ x ∈ l₂, P x = false) :
    (pushes S (l₁ ++ y :: l₂)).consume P = pushes S (l₁ ++ l₂) := by
  rw [pushes_append, pushes_cons, consume_pushes_none P l₂ _ h2, consume_push_pos _ _ _ hy,
    pushes_append]

/-- **The stack dynamics factors through the reduced word.** -/
theorem run_reduce (S : EStack) (u : List Sym) :
    S.run u = pushes (S.run ((reduce u).orders.map Demand.toSym)) (reduce u).burgers := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u x ih =>
    rw [IS.run_snoc, ih, reduce_append_single]
    rcases step_cases x with ⟨b, rfl⟩ | ⟨o, rfl⟩
    · show (pushes _ (reduce u).burgers).push b = pushes _ ((reduce u).burgers ++ [b])
      rw [pushes_append]; rfl
    · rw [IS.step_toSym_stack, step_toSym]
      rcases he : extractLast o.fills (reduce u).burgers with _ | ⟨y, l'⟩
      · simp only [Reduced.fill, he]
        rw [consume_pushes_none _ _ _ (extractLast_none _ _ he), List.map_append,
          List.map_cons, List.map_nil, IS.run_snoc, IS.step_toSym_stack]
      · obtain ⟨l1, l2, hl, hl', hy, h2⟩ := extractLast_spec _ _ _ _ he
        simp only [Reduced.fill, he]
        rw [hl, consume_pushes_some _ _ _ _ _ hy h2, hl']

/-- `𝒟`-displacement of a run. -/
def disp (S : EStack) (u : List Sym) : ℤ := (S.run u).tip.1 - S.tip.1

lemma disp_reduce (S : EStack) (u : List Sym) :
    disp S u = disp S ((reduce u).orders.map Demand.toSym) + Frac2.dxs (reduce u).burgers := by
  unfold disp
  rw [run_reduce S u, pushes_tip1]; ring

/-! ## 2. Comparing two runs: flexible orders (R1.1) -/

lemma disp_cons (T : EStack) (x : Sym) (l : List Sym) :
    disp T (x :: l) = ((T.step x).tip.1 - T.tip.1) + disp (T.step x) l := by
  simp only [disp, run_cons]; ring

lemma consAt_tip1 (S : EStack) (m : ℕ) : (consAt S m).tip.1 = S.tip.1 - (S.stack m).dx := rfl

lemma eat_diff (os : List Demand) : ∀ (S S' : EStack), S.Valid → S'.Valid →
    |disp S (os.map Demand.toSym) - disp S' (os.map Demand.toSym)| ≤
      2 * (os.count .flex : ℤ) := by
  induction os with
  | nil => intro S S' _ _; simp [disp, EStack.run]
  | cons o os ih =>
    intro S S' hS hS'
    obtain ⟨m, hm1, -, hm3⟩ := step_demand hS o
    obtain ⟨m', hm1', -, hm3'⟩ := step_demand hS' o
    have ih' := ih _ _ (step_valid hS o.toSym) (step_valid hS' o.toSym)
    rw [List.map_cons, disp_cons, disp_cons]
    rw [hm3, hm3'] at ih' ⊢
    rw [consAt_tip1, consAt_tip1]
    cases o with
    | ord c =>
      have e1 : S.stack m = c := (by simpa [Demand.fills] using hm1 : c = S.stack m).symm
      have e2 : S'.stack m' = c := (by simpa [Demand.fills] using hm1' : c = S'.stack m').symm
      rw [e1, e2]
      have : (Demand.ord c :: os).count .flex = os.count .flex := by
        simp [List.count_cons]
      rw [this]
      have e : S.tip.1 - c.dx - S.tip.1 + disp (consAt S m) (os.map Demand.toSym) -
          (S'.tip.1 - c.dx - S'.tip.1 + disp (consAt S' m') (os.map Demand.toSym)) =
          disp (consAt S m) (os.map Demand.toSym) - disp (consAt S' m') (os.map Demand.toSym) := by
        ring
      rw [e]; exact ih'
    | flex =>
      have : (Demand.flex :: os).count .flex = os.count .flex + 1 := by
        simp [List.count_cons]
      rw [this]
      have d1 := abs_le.1 (le_of_eq (Frac2.abs_dx (S.stack m)))
      have d2 := abs_le.1 (le_of_eq (Frac2.abs_dx (S'.stack m')))
      rw [abs_le] at ih' ⊢
      push_cast
      constructor <;> linarith [ih'.1, ih'.2, d1.1, d1.2, d2.1, d2.2]

/-- Orders of a prefix are a prefix of the orders. -/
lemma orders_prefix_step (r : Reduced) (x : Sym) : r.orders <+: (r.step x).orders := by
  rcases step_cases x with ⟨b, rfl⟩ | ⟨o, rfl⟩
  · exact List.prefix_refl _
  · rw [step_toSym]
    unfold Reduced.fill
    rcases extractLast o.fills r.burgers with _ | ⟨y, l'⟩
    · exact List.prefix_append _ _
    · exact List.prefix_refl _

lemma orders_prefix_append (u v : List Sym) : (reduce u).orders <+: (reduce (u ++ v)).orders := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v x ih =>
    rw [← List.append_assoc, reduce_append_single]
    exact ih.trans (orders_prefix_step _ _)

lemma orders_prefix_take (w : List Sym) (j : ℕ) :
    (reduce (w.take j)).orders <+: (reduce w).orders := by
  have := orders_prefix_append (w.take j) (w.drop j)
  rwa [List.take_append_drop] at this

/-! ## 3. Localisation and the sandwich (R1.3, R1.4) -/

/-- `dx`-sum of the top `k` burgers. -/
def Tsum (s : ℕ → Burger) (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, (s i).dx

/-- Number of burgers of type `c` among the top `L`. -/
def cnt (s : ℕ → Burger) (L : ℕ) (c : Burger) : ℕ :=
  ((Finset.range L).filter (fun i => s i = c)).card

lemma Tsum_succ (s : ℕ → Burger) (k : ℕ) : Tsum s (k + 1) = Tsum s k + (s k).dx := by
  simp [Tsum, Finset.sum_range_succ]

lemma cnt_succ (s : ℕ → Burger) (L : ℕ) (c : Burger) :
    cnt s (L + 1) c = cnt s L c + if s L = c then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma cnt_congr {s t : ℕ → Burger} {L : ℕ} (h : ∀ i < L, s i = t i) (c : Burger) :
    cnt s L c = cnt t L c := by
  unfold cnt
  congr 1
  exact Finset.filter_congr fun i hi => by rw [h i (Finset.mem_range.1 hi)]

lemma cnt_two (s : ℕ → Burger) (L : ℕ) (c : Burger) :
    2 * (cnt s L c : ℤ) = L + c.dx * Tsum s L := by
  induction L with
  | zero => simp [cnt, Tsum]
  | succ L ih =>
    rw [cnt_succ, Tsum_succ]
    push_cast
    rcases hc : c with _ | _ <;> rcases hs : s L with _ | _ <;>
      simp only [hc, hs] at ih ⊢ <;> simp [Burger.dx] at ih ⊢ <;> linarith

lemma cnt_ge (s : ℕ → Burger) (L : ℕ) (c : Burger) :
    (L : ℤ) - |Tsum s L| ≤ 2 * (cnt s L c : ℤ) := by
  rw [cnt_two]
  have h1 : |c.dx * Tsum s L| = |Tsum s L| := by rw [abs_mul, Frac2.abs_dx, one_mul]
  have h2 := neg_abs_le (c.dx * Tsum s L)
  linarith

lemma cnt_removeAt (s : ℕ → Burger) (m L : ℕ) (hm : m < L) (c : Burger) :
    cnt s L c ≤ cnt (EStack.removeAt s m) (L - 1) c + 1 := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have key : ∀ L' ≥ m, cnt s (L' + 1) c ≤ cnt (EStack.removeAt s m) L' c + 1 := by
    intro L' hL'
    induction L', hL' using Nat.le_induction with
    | base =>
      rw [cnt_succ, cnt_congr (t := EStack.removeAt s m) (fun i hi => by
        simp [EStack.removeAt, hi])]
      split_ifs <;> omega
    | succ L' hmL ih =>
      rw [cnt_succ, cnt_succ (EStack.removeAt s m)]
      have : EStack.removeAt s m L' = s (L' + 1) := by
        simp [EStack.removeAt, show ¬ L' < m by omega]
      rw [this]
      split_ifs <;> omega
  exact key L' (by omega)

/-- **Localisation.** A run of demands only sees the top `L` burgers of the stack, as long as
the top `L` burgers contain at least as many burgers of each type as there are demands. -/
lemma eat_loc : ∀ (os : List Demand) (S S' : EStack) (L : ℕ), S.tip = S'.tip →
    (∀ i < L, S.stack i = S'.stack i) → (∀ c, os.length ≤ cnt S.stack L c) →
    (S.run (os.map Demand.toSym)).tip = (S'.run (os.map Demand.toSym)).tip
  | [], _, _, _, ht, _, _ => ht
  | o :: os, S, S', L, ht, hag, hc => by
    have hex : ∃ k < L, o.fills (S.stack k) = true := by
      have hc1 : ∀ c, 1 ≤ cnt S.stack L c := fun c => by
        have := hc c; simp only [List.length_cons] at this; omega
      cases o with
      | ord c =>
        obtain ⟨k, hk⟩ := Finset.card_pos.1 (hc1 c)
        rw [Finset.mem_filter, Finset.mem_range] at hk
        exact ⟨k, hk.1, by rw [hk.2]; simp [Demand.fills]⟩
      | flex =>
        obtain ⟨k, hk⟩ := Finset.card_pos.1 (hc1 .C)
        rw [Finset.mem_filter, Finset.mem_range] at hk
        exact ⟨k, hk.1, rfl⟩
    obtain ⟨k, hkL, hk⟩ := hex
    obtain ⟨m, hm1, hm2, hm3⟩ := consume_eq S o.fills ⟨k, hk⟩
    have hmk : m ≤ k := by
      by_contra h; push_neg at h; rw [hm2 k h] at hk; exact absurd hk (by simp)
    have hk' : o.fills (S'.stack k) = true := by rw [← hag k hkL]; exact hk
    obtain ⟨m', hm1', hm2', hm3'⟩ := consume_eq S' o.fills ⟨k, hk'⟩
    have hmk' : m' ≤ k := by
      by_contra h; push_neg at h; rw [hm2' k h] at hk'; exact absurd hk' (by simp)
    have hmm : m' = m := by
      rcases lt_trichotomy m' m with h | h | h
      · have := hm2 m' h; rw [hag m' (by omega)] at this; rw [this] at hm1'
        exact absurd hm1' (by simp)
      · exact h
      · have := hm2' m h; rw [← hag m (by omega)] at this; rw [this] at hm1
        exact absurd hm1 (by simp)
    subst hmm
    rw [List.map_cons, run_cons, run_cons, IS.step_toSym_stack, IS.step_toSym_stack, hm3, hm3']
    apply eat_loc os _ _ (L - 1)
    · show (S.tip.1 - (S.stack m').dx, S.tip.2 - 1) = (S'.tip.1 - (S'.stack m').dx, S'.tip.2 - 1)
      rw [ht, hag m' (by omega)]
    · intro i hi
      show EStack.removeAt S.stack m' i = EStack.removeAt S'.stack m' i
      unfold EStack.removeAt
      split_ifs <;> apply hag <;> omega
    · intro c
      have h1 := hc c
      have h2 := cnt_removeAt S.stack m' L (by omega) c
      simp only [List.length_cons] at h1
      show os.length ≤ cnt (EStack.removeAt S.stack m') (L - 1) c
      omega

/-- The stack `S` with everything below depth `L` replaced by an alternating stack. -/
def cut (S : EStack) (L : ℕ) : EStack :=
  ⟨fun i => if i < L then S.stack i else (EStack.alternating .C).stack (i - L), S.tip⟩

lemma cut_valid {S : EStack} (hS : S.Valid) (L : ℕ) : (cut S L).Valid := by
  refine ⟨fun b N => ?_, hS.2⟩
  obtain ⟨k, hk, hkb⟩ := (alt_valid .C).1 b N
  refine ⟨L + k, by omega, ?_⟩
  show (if L + k < L then _ else _) = b
  rw [if_neg (by omega), Nat.add_sub_cancel_left]; exact hkb

lemma Tsum_cut (S : EStack) (L k : ℕ) :
    Tsum (cut S L).stack k =
      Tsum S.stack (min k L) + Tsum (EStack.alternating .C).stack (k - L) := by
  induction k with
  | zero => simp [Tsum]
  | succ k ih =>
    rw [Tsum_succ, ih]
    by_cases hk : k < L
    · rw [min_eq_left (by omega : k + 1 ≤ L), min_eq_left hk.le, show k + 1 - L = 0 by omega,
        show k - L = 0 by omega, Tsum_succ]
      simp [cut, hk]; ring
    · rw [min_eq_right (by omega : L ≤ k + 1), min_eq_right (by omega : L ≤ k),
        show k + 1 - L = (k - L) + 1 by omega, Tsum_succ]
      simp only [cut, hk, if_false]; ring

lemma pathX_eq_Tsum (S : EStack) (k : ℕ) : S.pathX k = S.tip.1 - Tsum S.stack k := rfl

lemma sandwich_le (S S' : EStack) (hS : S.Valid) (hS' : S'.Valid) (htip : S.tip = S'.tip)
    (L : ℕ) (h : ℤ) (hh : Even h) (hT : ∀ k ≤ L, Tsum S'.stack k - Tsum S.stack k ≤ h)
    (os : List Demand) (hc : ∀ c, os.length ≤ cnt S.stack L c)
    (hc' : ∀ c, os.length ≤ cnt S'.stack L c) :
    (S.run (os.map Demand.toSym)).tip.1 ≤ (S'.run (os.map Demand.toSym)).tip.1 + h := by
  have e1 := eat_loc os S (cut S L) L rfl (fun i hi => by simp [cut, hi]) hc
  have e2 := eat_loc os S' (cut S' L) L rfl (fun i hi => by simp [cut, hi]) hc'
  have hle : (cut S L).le ((cut S' L).translate (h, 0)) := by
    refine ⟨?_, fun k => ?_⟩
    · show S.tip.2 = (S'.tip + (h, 0)).2
      rw [htip]; simp
    · rw [translate_pathX, pathX_eq_Tsum, pathX_eq_Tsum, Tsum_cut, Tsum_cut]
      show S.tip.1 - _ ≤ S'.tip.1 - _ + h
      rw [htip]
      have := hT (min k L) (min_le_right _ _)
      linarith
  have hm := (monotonicity _ _ (cut_valid hS L)
    (translate_valid (cut_valid hS' L) (h, 0) (by simpa using hh)) hle
    (os.map Demand.toSym)).2 0
  rw [run_translate, translate_pathX, pathX_zero, pathX_zero] at hm
  rw [e1, e2]; exact hm

/-- **The sandwich (R1.4).** -/
lemma sandwich (S S' : EStack) (hS : S.Valid) (hS' : S'.Valid) (htip : S.tip = S'.tip)
    (L : ℕ) (h : ℤ) (hh : Even h) (hT : ∀ k ≤ L, |Tsum S'.stack k - Tsum S.stack k| ≤ h)
    (os : List Demand) (hc : ∀ c, os.length ≤ cnt S.stack L c)
    (hc' : ∀ c, os.length ≤ cnt S'.stack L c) :
    |disp S (os.map Demand.toSym) - disp S' (os.map Demand.toSym)| ≤ h := by
  have a1 := sandwich_le S S' hS hS' htip L h hh (fun k hk => (abs_le.1 (hT k hk)).2) os hc hc'
  have a2 := sandwich_le S' S hS' hS htip.symm L h hh
    (fun k hk => by have := (abs_le.1 (hT k hk)).1; linarith) os hc' hc
  unfold disp
  rw [htip, abs_le]
  constructor <;> linarith

/-! ## 4. The stationary walk is a run (via `bridge`) -/

/-- The stack with top `X(-M, 0)` and alternating below. -/
def Sst (X : Seq) (M : ℕ) : EStack := IS.topStack (window X (-(M : ℤ)) 0).burgers

lemma Sst_valid (X : Seq) (M : ℕ) : (Sst X M).Valid := IS.topStack_valid _

lemma disp_stat (X : Seq) (M n : ℕ) (hG : X ∈ IS.Gset 0 M n) (j : ℕ) (hj : j ≤ n) :
    disp (Sst X M) (segment X 1 j) = Dwalk X j := by
  have h := (IS.bridge X 0 (0 - (M : ℤ)) (by omega) n hG _ (IS.topStack_agree _) j hj).2
  simp only [zero_sub, zero_add, IS.Dwalk_zero, sub_zero] at h
  unfold disp Sst
  exact h

lemma Dfrom_disp (S₀ : EStack) (X : Seq) (j : ℕ) :
    S₀.Dfrom X j - S₀.tip.1 = disp S₀ (segment X 1 j) := rfl

lemma count_map_toSym (os : List Demand) :
    (os.map Demand.toSym).count .flex = os.count .flex := by
  induction os with
  | nil => rfl
  | cons o os ih => cases o <;> simp [List.count_cons, Demand.toSym, ih]

lemma numF_eq (X : Seq) (n : ℕ) :
    BM.numF X 1 n = (reduce (segment X 1 n)).orders.count .flex := by
  rw [BM.numF, BM.count_flex_toWord, count_map_toSym]; rfl

lemma orders_seg_prefix (X : Seq) {j n : ℕ} (hj : j ≤ n) :
    (reduce (segment X 1 j)).orders <+: (reduce (segment X 1 n)).orders := by
  have := orders_prefix_take (segment X 1 n) j
  rwa [← segment_take X hj] at this

/-- **R1.1, deterministic.** -/
theorem devB (S₀ : EStack) (hS₀ : S₀.Valid) (X : Seq) (M n : ℕ) (hG : X ∈ IS.Gset 0 M n)
    (j : ℕ) (hj : j ≤ n) :
    |S₀.Dfrom X j - S₀.tip.1 - Dwalk X j| ≤ 2 * (BM.numF X 1 n : ℤ) := by
  rw [← disp_stat X M n hG j hj, Dfrom_disp, disp_reduce, disp_reduce (Sst X M)]
  have h1 := eat_diff (reduce (segment X 1 j)).orders S₀ (Sst X M) hS₀ (Sst_valid X M)
  have h2 : (reduce (segment X 1 j)).orders.count .flex ≤
      (reduce (segment X 1 n)).orders.count .flex :=
    (orders_seg_prefix X hj).sublist.count_le _
  rw [numF_eq]
  set os := (reduce (segment X 1 j)).orders
  set bs := (reduce (segment X 1 j)).burgers
  have e : disp S₀ (os.map Demand.toSym) + Frac2.dxs bs -
      (disp (Sst X M) (os.map Demand.toSym) + Frac2.dxs bs) =
      disp S₀ (os.map Demand.toSym) - disp (Sst X M) (os.map Demand.toSym) := by ring
  rw [e]
  have h2' : (2 : ℤ) * (os.count .flex : ℤ) ≤
      2 * ((reduce (segment X 1 n)).orders.count .flex : ℤ) := by
    have : (os.count .flex : ℤ) ≤ ((reduce (segment X 1 n)).orders.count .flex : ℤ) := by
      exact_mod_cast h2
    linarith
  exact h1.trans h2'

lemma disp_translate (S : EStack) (v : ℤ × ℤ) (u : List Sym) :
    disp (S.translate v) u = disp S u := by
  unfold disp; rw [run_translate]
  show ((S.run u).tip + v).1 - (S.tip + v).1 = _
  simp

/-- **R1.4, deterministic.** -/
theorem devC (S₀ : EStack) (hS₀ : S₀.Valid) (X : Seq) (M n L : ℕ) (h : ℤ) (hh : Even h)
    (hG : X ∈ IS.Gset 0 M n)
    (hT : ∀ k ≤ L, |Tsum (Sst X M).stack k - Tsum S₀.stack k| ≤ h)
    (hc : ∀ c, (window X 1 n).orders.length ≤ cnt S₀.stack L c)
    (hc' : ∀ c, (window X 1 n).orders.length ≤ cnt (Sst X M).stack L c) (j : ℕ) (hj : j ≤ n) :
    |S₀.Dfrom X j - S₀.tip.1 - Dwalk X j| ≤ h := by
  set S' := (Sst X M).translate S₀.tip with hS'def
  have hS' : S'.Valid := translate_valid (Sst_valid X M) _ hS₀.2
  have htip : S₀.tip = S'.tip := by
    show S₀.tip = (Sst X M).tip + S₀.tip
    have : (Sst X M).tip = 0 := rfl
    rw [this, zero_add]
  rw [← disp_stat X M n hG j hj, Dfrom_disp, ← disp_translate (Sst X M) S₀.tip, disp_reduce,
    disp_reduce S']
  set os := (reduce (segment X 1 j)).orders
  have hlen : os.length ≤ (window X 1 n).orders.length := (orders_seg_prefix X hj).length_le
  have hs := sandwich S₀ S' hS₀ hS' htip L h hh hT os (fun c => hlen.trans (hc c))
    (fun c => hlen.trans (hc' c))
  have e : (disp S₀ (os.map Demand.toSym) + Frac2.dxs (reduce (segment X 1 j)).burgers) -
      (disp S' (os.map Demand.toSym) + Frac2.dxs (reduce (segment X 1 j)).burgers) =
      disp S₀ (os.map Demand.toSym) - disp S' (os.map Demand.toSym) := by ring
  rw [e]; exact hs

/-! ## 5. Balance bounds -/

lemma Tsum_Sst (X : Seq) (M k : ℕ) (hps : Frac2.PS X)
    (hk : k ≤ (window X (-(M : ℤ)) 0).burgers.length) :
    Tsum (Sst X M).stack k = Frac2.Tz X k := by
  rw [← Frac2.topsum_eq hps M k hk]
  unfold Frac2.topsum Tsum
  rw [← Frac2.dxs_map_range]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi : i < (window X (-(M : ℤ)) 0).burgers.length := by simp at h1; omega
    simp [Sst, IS.topStack, hi]

lemma abs_Tsum_le (s : ℕ → Burger) (k : ℕ) : |Tsum s k| ≤ k := by
  unfold Tsum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp [Frac2.abs_dx]

lemma Tsum_eq_cnt (s : ℕ → Burger) (k : ℕ) : (Tsum s k : ℝ) = 2 * (cnt s k .H : ℝ) - k := by
  have h := cnt_two s k .H
  have hd : Burger.H.dx = 1 := rfl
  rw [hd, one_mul] at h
  have h' : ((2 * (cnt s k .H : ℤ) : ℤ) : ℝ) = (((k : ℤ) + Tsum s k : ℤ) : ℝ) := by
    rw [h]
  push_cast at h'
  linarith

lemma wb_bound {S : EStack} (hS : S.WellBalanced) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∀ k : ℕ, |(Tsum S.stack k : ℝ)| ≤ η * k + K := by
  have h2 : Tendsto (fun k : ℕ => 2 * ((cnt S.stack k .H : ℝ) / k) - 1) atTop (𝓝 0) := by
    have := (hS.const_mul 2).sub_const 1
    norm_num at this
    exact this
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((h2.eventually (Metric.ball_mem_nhds 0 hη)).and (eventually_gt_atTop 0))
  refine ⟨K, fun k => ?_⟩
  by_cases hk : K ≤ k
  · obtain ⟨h1, h2'⟩ := hK k hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast h2'
    rw [Real.dist_eq, sub_zero] at h1
    have e : (Tsum S.stack k : ℝ) = (2 * ((cnt S.stack k .H : ℝ) / k) - 1) * k := by
      rw [Tsum_eq_cnt]; field_simp
    rw [e, abs_mul, abs_of_pos hkpos]
    have : (0 : ℝ) ≤ K := by positivity
    nlinarith
  · push_neg at hk
    have hT : |(Tsum S.stack k : ℝ)| ≤ k := by exact_mod_cast abs_Tsum_le S.stack k
    have : (k : ℝ) ≤ K := by exact_mod_cast hk.le
    have : 0 ≤ η * k := by positivity
    linarith

lemma cnt_ge_of_bal (s : ℕ → Burger) (L : ℕ) (η K A : ℝ) (hη : η ≤ 1 / 4) (hη0 : 0 ≤ η)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hb : |(Tsum s L : ℝ)| ≤ η * L + K) (hL : 3 * A + 2 * K ≤ L)
    (c : Burger) : A ≤ cnt s L c := by
  have h := cnt_ge s L c
  have h' : (L : ℝ) - |(Tsum s L : ℝ)| ≤ 2 * (cnt s L c : ℝ) := by
    have : (((L : ℤ) - |Tsum s L| : ℤ) : ℝ) ≤ ((2 * (cnt s L c : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast h
    push_cast at this; exact this
  have hL0 : (0 : ℝ) ≤ L := by positivity
  nlinarith

/-! ## 6. The deviation event, and the two probabilistic estimates -/

/-- The deviation event `sup_{j ≤ n} |Δ_j(S₀) - 𝒟_j| > δ √n`. -/
def DevSet (S₀ : EStack) (δ : ℝ) (n : ℕ) : Set Seq :=
  {X | ∃ j ≤ n, δ * Real.sqrt n < |((S₀.Dfrom X j - S₀.tip.1 - Dwalk X j : ℤ) : ℝ)|}

/-- `sup_{j ≤ n} |Δ_j(S₀) - 𝒟_j| = o_P(√n)`. -/
def Dsmall (p : unitInterval) (S₀ : EStack) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => mu p (DevSet S₀ δ n)) atTop (𝓝 0)

/-- The almost sure good set. -/
def Good (p : unitInterval) : Set Seq :=
  {X | (∀ m : ℤ, ∃ n, phi X m = some n ∧ phi X n = some m) ∧ Frac2.PS X ∧
    (∀ i, ∃ M : ℕ, i < (window X (-(M : ℤ)) 0).burgers.length) ∧
    ∀ ℓ, Frac2.Tm p ℓ X = Frac2.Tz X ℓ}

lemma good_null (p : unitInterval) : mu p (Good p)ᶜ = 0 := by
  have : ∀ᵐ X ∂(mu p), X ∈ Good p := by
    filter_upwards [allmatched p, Frac2.ae_PS p, Frac2.ae_grow p, Frac2.ae_Tm p]
      with X h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  exact ae_iff.1 this

lemma good_M (X : Seq) (hX : ∀ m : ℤ, ∃ n, phi X m = some n ∧ phi X n = some m)
    (hgrow : ∀ i, ∃ M : ℕ, i < (window X (-(M : ℤ)) 0).burgers.length) (n L : ℕ) :
    ∃ M : ℕ, X ∈ IS.Gset 0 M n ∧ L ≤ (window X (-(M : ℤ)) 0).burgers.length := by
  obtain ⟨M₁, h1⟩ := IS.exists_Gset X hX 0 n
  obtain ⟨M₂, h2⟩ := hgrow L
  refine ⟨max M₁ M₂, IS.Gset_mono 0 n (le_max_left _ _) h1, ?_⟩
  have hmono : (window X (-(M₂ : ℤ)) 0).burgers.length ≤
      (window X (-((max M₁ M₂ : ℕ) : ℤ)) 0).burgers.length := by
    rw [Frac2.window_L0, Frac2.window_L0]
    exact Frac.burgers_mono_pre _ (by omega)
  omega

lemma measurable_numF (n : ℕ) : Measurable fun X : Seq => (BM.numF X 1 n : ℝ) :=
  BM.measurable_window_fun (β := ℝ) 1 n (fun r : Reduced => ((r.toWord.count Sym.flex : ℕ) : ℝ))

lemma numF_le_n (X : Seq) (n : ℕ) : BM.numF X 1 n ≤ n := by
  unfold BM.numF
  refine List.count_le_length.trans ?_
  have h1 : (window X 1 n).toWord.length = (window X 1 n).length := by
    simp [Reduced.toWord, Reduced.length]
  rw [h1]; exact Frac2.window_len_le X n

/-- **R1.2**: for `p ≤ 1/2` the deviation is `o_P(√n)` for every valid `S₀`. -/
theorem dsmall_B (p : unitInterval) (hp : (p : ℝ) ≤ 1 / 2) (S₀ : EStack) (hS₀ : S₀.Valid) :
    Dsmall p S₀ := by
  intro δ hδ
  have hchi : chi p = 2 := ((pchivariance p).1 hp).1
  have hEF := BM.T1_EF_small p hchi (BM.S7_burgerless_proved p hchi)
  have hbound : ∀ n : ℕ, 1 ≤ n → mu p (DevSet S₀ δ n) ≤
      ENNReal.ofReal ((2 / δ) * ((∫ X, (BM.numF X 1 n : ℝ) ∂(mu p)) / Real.sqrt n)) := by
    intro n hn
    have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    set c := δ * Real.sqrt n / 2 with hcdef
    have hc : 0 < c := by positivity
    have hsub : DevSet S₀ δ n ⊆ {X | c ≤ (BM.numF X 1 n : ℝ)} ∪ (Good p)ᶜ := by
      intro X hX
      by_cases hg : X ∈ Good p
      · left
        obtain ⟨j, hj, hlt⟩ := hX
        obtain ⟨M, hM⟩ := IS.exists_Gset X hg.1 0 n
        have key := devB S₀ hS₀ X M n hM j hj
        have : ((|S₀.Dfrom X j - S₀.tip.1 - Dwalk X j| : ℤ) : ℝ) ≤
            ((2 * (BM.numF X 1 n : ℤ) : ℤ) : ℝ) := by exact_mod_cast key
        push_cast at this hlt
        show c ≤ _
        rw [hcdef]; linarith
      · right; exact hg
    have hint : Integrable (fun X => (BM.numF X 1 n : ℝ)) (mu p) :=
      (MemLp.of_bound (p := 1) (measurable_numF n).aestronglyMeasurable (n : ℝ)
        (Eventually.of_forall fun X => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact_mod_cast numF_le_n X n)).integrable le_rfl
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun X => (Nat.cast_nonneg _ : (0 : ℝ) ≤ (BM.numF X 1 n : ℝ)))
      hint c
    have hreal : (mu p).real {X | c ≤ (BM.numF X 1 n : ℝ)} ≤
        (2 / δ) * ((∫ X, (BM.numF X 1 n : ℝ) ∂(mu p)) / Real.sqrt n) := by
      have e : (2 / δ) * ((∫ X, (BM.numF X 1 n : ℝ) ∂(mu p)) / Real.sqrt n) =
          (∫ X, (BM.numF X 1 n : ℝ) ∂(mu p)) / c := by
        rw [hcdef]; field_simp
      rw [e, le_div_iff₀ hc]; linarith
    calc mu p (DevSet S₀ δ n) ≤ mu p ({X | c ≤ (BM.numF X 1 n : ℝ)} ∪ (Good p)ᶜ) :=
          measure_mono hsub
      _ ≤ mu p {X | c ≤ (BM.numF X 1 n : ℝ)} + mu p (Good p)ᶜ := measure_union_le _ _
      _ = ENNReal.ofReal ((mu p).real {X | c ≤ (BM.numF X 1 n : ℝ)}) := by
          rw [good_null, add_zero, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal ((2 / δ) *
      ((∫ X, (BM.numF X 1 n : ℝ) ∂(mu p)) / Real.sqrt n))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hEF.const_mul (2 / δ))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) (eventually_atTop.2 ⟨1, hbound⟩)

/-- **R1.3 + R1.4**: for `p > 1/2` the deviation is `o_P(√n)` for every valid well-balanced
`S₀`. -/
theorem dsmall_C (p : unitInterval) (hp : 1 / 2 < (p : ℝ)) (S₀ : EStack) (hS₀ : S₀.Valid)
    (hwb : S₀.WellBalanced) : Dsmall p S₀ := by
  intro δ hδ
  have hp0 : (0 : ℝ) < p := by linarith
  have hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞ := by
    have hchi : chi p = 1 / p := ((pchivariance p).2 hp.le).1
    refine (expEfinite p ?_).1
    rw [hchi, div_lt_iff₀ hp0]; linarith
  obtain ⟨C₁, C₂, hC₁, hC₂, hW⟩ := wordlength p
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    by_cases hε' : ε = ⊤
    · exact ⟨1, one_pos, by rw [hε']; exact le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hε', by rw [ENNReal.ofReal_toReal hε']⟩
  obtain ⟨a, ha, haC⟩ : ∃ a : ℝ, 0 < a ∧ C₁ * Real.exp (-C₂ * a) ≤ r / 2 := by
    have ht : Tendsto (fun a : ℝ => C₁ * Real.exp (-C₂ * a)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun a : ℝ => C₂ * a) atTop atTop := tendsto_id.const_mul_atTop hC₂
      have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
      have h3 := h2.const_mul C₁
      rw [mul_zero] at h3
      refine h3.congr fun a => ?_
      simp only [Function.comp, neg_mul]
    obtain ⟨a, ha⟩ := ((ht.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < r / 2))).and
      (eventually_gt_atTop 0)).exists
    exact ⟨a, ha.2, ha.1⟩
  set η : ℝ := min (1 / 4) (δ / (12 * a)) with hηdef
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hηa : η * (12 * a) ≤ δ := by
    have := min_le_right (1 / 4 : ℝ) (δ / (12 * a))
    rw [← hηdef] at this
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨K₀, hK₀⟩ := wb_bound hwb hη0
  have hB := Frac2.tendsto_Bad p hE hη0
  obtain ⟨K, hKB, hKK₀⟩ : ∃ K : ℕ, (mu p).real (Frac2.Bad p η K) ≤ r / 2 ∧ K₀ ≤ K := by
    obtain ⟨K, hK⟩ := ((hB.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < r / 2))).and
      (eventually_ge_atTop K₀)).exists
    exact ⟨K, hK.1, hK.2⟩
  have hK0R : (K₀ : ℝ) ≤ K := by exact_mod_cast hKK₀
  have hS₀b : ∀ k : ℕ, |(Tsum S₀.stack k : ℝ)| ≤ η * k + K := fun k =>
    (hK₀ k).trans (by linarith)
  set c0 : ℝ := 2 * (η * (2 * K + 1) + K + 1) with hc0
  have hc0pos : 0 ≤ c0 := by positivity
  rw [eventually_atTop]
  refine ⟨⌈(2 * c0 / δ) ^ 2⌉₊ + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnR : (2 * c0 / δ) ^ 2 ≤ (n : ℝ) := by
    have := Nat.le_ceil ((2 * c0 / δ) ^ 2)
    have : ((⌈(2 * c0 / δ) ^ 2⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : _ ≤ n)
    linarith
  have hsq : 2 * c0 / δ ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hnR
  have hc0le : c0 ≤ δ * Real.sqrt n / 2 := by
    rw [div_le_iff₀ hδ] at hsq; linarith
  set A : ℝ := a * Real.sqrt n with hA
  have hA0 : 0 ≤ A := by positivity
  set L : ℕ := ⌈3 * A + 2 * K⌉₊ with hLdef
  set h : ℤ := 2 * (⌈η * L + K⌉₊ : ℤ) with hhdef
  have hh : Even h := ⟨_, two_mul _⟩
  have hLge : 3 * A + 2 * K ≤ (L : ℝ) := Nat.le_ceil _
  have hLle : (L : ℝ) ≤ 3 * A + 2 * K + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hhR : (h : ℝ) = 2 * (⌈η * L + K⌉₊ : ℝ) := by rw [hhdef]; push_cast; ring
  have hhge : 2 * (η * L + K) ≤ (h : ℝ) := by
    rw [hhR]; have := Nat.le_ceil (η * L + K); linarith
  have hhle : (h : ℝ) ≤ δ * Real.sqrt n := by
    have h1 : (⌈η * L + K⌉₊ : ℝ) ≤ η * L + K + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : η * L ≤ η * (3 * A + 2 * K + 1) := mul_le_mul_of_nonneg_left hLle hη0.le
    have h3 : 6 * η * A ≤ δ * Real.sqrt n / 2 := by
      rw [hA]
      have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
      nlinarith
    rw [hhR]
    nlinarith
  have hsub : DevSet S₀ δ n ⊆
      {X | ∃ i ∈ Finset.Icc 1 n, a * Real.sqrt n < ((window X 1 i).length : ℝ)} ∪
        Frac2.Bad p η K ∪ (Good p)ᶜ := by
    intro X hX
    by_contra hcon
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_setOf_eq,
      not_exists, not_and, not_lt] at hcon
    obtain ⟨⟨hW', hBad⟩, hGood⟩ := hcon
    obtain ⟨hm, hps, hgrow, hTm⟩ := hGood
    have hbal := Frac2.bal_of_not_bad p hTm hBad
    obtain ⟨M, hG, hLM⟩ := good_M X hm hgrow n L
    have hwin : ((window X 1 n).length : ℝ) ≤ A := hW' n (Finset.mem_Icc.2 ⟨hn1, le_rfl⟩)
    have hord : ((window X 1 n).orders.length : ℝ) ≤ A := by
      have : (window X 1 n).orders.length ≤ (window X 1 n).length := by
        unfold Reduced.length; omega
      have : ((window X 1 n).orders.length : ℝ) ≤ (window X 1 n).length := by exact_mod_cast this
      linarith
    have hSstb : ∀ k ≤ L, |(Tsum (Sst X M).stack k : ℝ)| ≤ η * k + K := by
      intro k hk
      rw [Tsum_Sst X M k hps (by omega)]
      exact hbal k
    obtain ⟨j, hj, hlt⟩ := hX
    have key := devC S₀ hS₀ X M n L h hh hG (fun k hk => by
        have h1 := hSstb k hk
        have h2 := hS₀b k
        have hk' : (k : ℝ) ≤ L := by exact_mod_cast hk
        have : |((Tsum (Sst X M).stack k - Tsum S₀.stack k : ℤ) : ℝ)| ≤ (h : ℝ) := by
          push_cast
          calc _ ≤ |(Tsum (Sst X M).stack k : ℝ)| + |(Tsum S₀.stack k : ℝ)| := abs_sub _ _
            _ ≤ 2 * (η * L + K) := by nlinarith
            _ ≤ h := hhge
        exact_mod_cast this)
      (fun c => by
        have := cnt_ge_of_bal S₀.stack L η K A hη4 hη0.le (by positivity) hA0
          (hS₀b L) hLge c
        exact_mod_cast hord.trans this)
      (fun c => by
        have := cnt_ge_of_bal (Sst X M).stack L η K A hη4 hη0.le (by positivity) hA0
          (hSstb L le_rfl) hLge c
        exact_mod_cast hord.trans this) j hj
    have : ((|S₀.Dfrom X j - S₀.tip.1 - Dwalk X j| : ℤ) : ℝ) ≤ h := by exact_mod_cast key
    rw [Int.cast_abs] at this
    linarith
  have hBm : mu p (Frac2.Bad p η K) ≤ ENNReal.ofReal (r / 2) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (mu p) _)]
    exact ENNReal.ofReal_le_ofReal hKB
  calc mu p (DevSet S₀ δ n)
      ≤ mu p ({X | ∃ i ∈ Finset.Icc 1 n, a * Real.sqrt n < ((window X 1 i).length : ℝ)} ∪
          Frac2.Bad p η K ∪ (Good p)ᶜ) := measure_mono hsub
    _ ≤ mu p {X | ∃ i ∈ Finset.Icc 1 n, a * Real.sqrt n < ((window X 1 i).length : ℝ)} +
          mu p (Frac2.Bad p η K) + mu p (Good p)ᶜ :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (C₁ * Real.exp (-C₂ * a)) + ENNReal.ofReal (r / 2) + 0 := by
        rw [good_null]
        exact add_le_add_left (add_le_add (hW a ha n hn1) hBm) _
    _ ≤ ENNReal.ofReal r := by
        rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ε := hrε

/-! ## 7. The one-sided path space and the comparison of the two paths -/

/-- The one-sided path space `C([0,T], ℝ²)`. -/
abbrev PathSp0 (T : ℝ) := C(Set.Icc (0 : ℝ) T, ℝ × ℝ)

/-- `[0, T] ⊆ [-T, T]`. -/
def incl {T : ℝ} (t : Set.Icc (0 : ℝ) T) : Set.Icc (-T) T :=
  ⟨t.1, by constructor <;> linarith [t.2.1, t.2.2]⟩

lemma incl_injective {T : ℝ} : Function.Injective (@incl T) := by
  intro s t h
  have : ((incl s : Set.Icc (-T) T) : ℝ) = ((incl t : Set.Icc (-T) T) : ℝ) := by rw [h]
  exact Subtype.ext this

/-- `incl` as a continuous map. -/
def inclCM (T : ℝ) : C(Set.Icc (0 : ℝ) T, Set.Icc (-T) T) :=
  ⟨incl, continuous_subtype_val.subtype_mk _⟩

/-- Restriction of a two-sided path to `[0, T]`. -/
def restr (T : ℝ) (f : BM.PathSp T) : PathSp0 T := f.comp (inclCM T)

lemma continuous_restr (T : ℝ) : Continuous (restr T) := ContinuousMap.continuous_precomp _

/-- The restricted stationary path. -/
def Zp (ε T : ℝ) (X : Seq) : PathSp0 T := restr T (rescaledPath X ε T)

lemma measurable_Zp (ε T : ℝ) : Measurable (Zp ε T) :=
  (continuous_restr T).measurable.comp (BM.measurable_rescaledPath ε T)

lemma interpSum_sub (a b : ℤ → ℝ × ℝ) (L : ℕ) (t : ℝ) :
    interpSum a L t - interpSum b L t = interpSum (a - b) L t := by
  unfold interpSum
  simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  abel

lemma Cfrom_eq (S₀ : EStack) (hS₀ : S₀.Valid) (X : Seq) (j : ℕ) :
    S₀.Cfrom X j - S₀.tip.2 = Cwalk X j := by
  unfold EStack.Cfrom
  rw [Sheffield.Proved.run_tip2 hS₀]
  have h := BM.Cwalk_add_sub X 0 j
  simp only [zero_add] at h
  rw [(Sheffield.Cwalk_zero_Dwalk_zero X).1, sub_zero] at h
  rw [h]
  unfold window
  rw [Sheffield.Proved.cntW_reduce]
  ring

lemma Adiff (S₀ : EStack) (hS₀ : S₀.Valid) (X : Seq) (j : ℕ) :
    (AfromInt S₀ X - Aint X) j = (((S₀.Dfrom X j - S₀.tip.1 - Dwalk X j : ℤ) : ℝ), 0) := by
  simp only [Pi.sub_apply, AfromInt, Aint, if_pos (Int.natCast_nonneg j), Int.toNat_natCast]
  rw [Cfrom_eq S₀ hS₀ X j]
  ext <;> simp [Prod.fst_sub, Prod.snd_sub]

/-- **R1.0, deterministic**: the two paths are uniformly close. -/
lemma norm_Yp_sub_Zp_le (S₀ : EStack) (hS₀ : S₀.Valid) (X : Seq) {ε T : ℝ} (hε : 0 < ε)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j ≤ BM.hor ε T, |((S₀.Dfrom X j - S₀.tip.1 - Dwalk X j : ℤ) : ℝ)| ≤ c) :
    ‖rescaledPathFrom S₀ X ε T - Zp ε T X‖ ≤ ε * c := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [ContinuousMap.sub_apply]
  show ‖ε • interpSum (AfromInt S₀ X) (⌈T / ε ^ 2⌉₊ + 1) ((t : ℝ) / ε ^ 2) -
    ε • interpSum (Aint X) (⌈T / ε ^ 2⌉₊ + 1) ((incl t : ℝ) / ε ^ 2)‖ ≤ ε * c
  have hti : ((incl t : Set.Icc (-T) T) : ℝ) = t := rfl
  rw [hti, ← smul_sub, interpSum_sub, norm_smul, Real.norm_of_nonneg hε.le]
  set u := (t : ℝ) / ε ^ 2 with hu
  have hε2 : 0 < ε ^ 2 := by positivity
  have hu0 : 0 ≤ u := div_nonneg t.2.1 hε2.le
  have huT : u ≤ (⌈T / ε ^ 2⌉₊ : ℝ) :=
    (div_le_div_of_nonneg_right t.2.2 hε2.le).trans (Nat.le_ceil _)
  rw [Sheffield.interpSum_eq_linInterp _ _ _ (by
    rw [abs_of_nonneg hu0]; push_cast; linarith)]
  have hfl0 : 0 ≤ ⌊u⌋ := Int.floor_nonneg.2 hu0
  have hfl1 : ⌊u⌋ + 1 ≤ ((BM.hor ε T : ℕ) : ℤ) := by
    have h1 : (⌊u⌋ : ℝ) ≤ (⌈T / ε ^ 2⌉₊ : ℝ) := (Int.floor_le u).trans huT
    have h2 : ⌊u⌋ ≤ ((⌈T / ε ^ 2⌉₊ : ℕ) : ℤ) := by exact_mod_cast h1
    unfold BM.hor; push_cast; omega
  have hb : ∀ i : ℤ, 0 ≤ i → i ≤ BM.hor ε T → ‖(AfromInt S₀ X - Aint X) i - 0‖ ≤ c := by
    intro i hi0 hi1
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    rw [sub_zero, Adiff S₀ hS₀ X k]
    simp only [Prod.norm_def, Real.norm_eq_abs, norm_zero]
    exact max_le (h k (by exact_mod_cast hi1)) hc
  have := BM.norm_linInterp_sub_le (AfromInt S₀ X - Aint X) u 0 (hb _ hfl0 (by omega))
    (hb _ (by omega) hfl1)
  rw [sub_zero] at this
  exact mul_le_mul_of_nonneg_left this hε.le

lemma tendsto_hor (T : ℝ) (hT : 0 < T) : Tendsto (fun ε => BM.hor ε T) (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]
  intro N
  have hpos : 0 < Real.sqrt (T / (N + 1)) := Real.sqrt_pos.2 (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
  have hε0 := hε.1
  have h1 : ε ^ 2 < T / (N + 1) := by
    have := (Real.lt_sqrt hε0.le).1 hε.2; exact this
  have h2 : (N : ℝ) + 1 < T / ε ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at h1
    linarith
  have h3 : T / ε ^ 2 ≤ (⌈T / ε ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have h4 : (N : ℝ) < (⌈T / ε ^ 2⌉₊ : ℝ) := by linarith
  have h5 : N < ⌈T / ε ^ 2⌉₊ := by exact_mod_cast h4
  unfold BM.hor; omega

/-- **R1.0**: `Dsmall` makes the two paths close in probability. -/
theorem tendstoInMeasure_diff (p : unitInterval) (S₀ : EStack) (hS₀ : S₀.Valid) (T : ℝ)
    (hT : 0 < T) (hD : Dsmall p S₀) :
    TendstoInMeasure (mu p) (fun ε X => rescaledPathFrom S₀ X ε T - Zp ε T X) (𝓝[>] 0)
      (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist]
  intro η hη
  set δ := η / Real.sqrt (T + 2) with hδdef
  have hT2 : 0 < Real.sqrt (T + 2) := Real.sqrt_pos.2 (by linarith)
  have hδ : 0 < δ := by positivity
  have h1 := (hD δ hδ).comp (tendsto_hor T hT)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  apply measure_mono
  intro X hX
  simp only [Set.mem_setOf_eq, dist_zero_right] at hX
  by_contra hc
  simp only [Function.comp, DevSet, Set.mem_setOf_eq, not_exists, not_and, not_lt] at hc
  have hb := norm_Yp_sub_Zp_le S₀ hS₀ X hε.1 (c := δ * Real.sqrt (BM.hor ε T))
    (by positivity) hc
  have hh := BM.hor_sq_le hε.1 hT.le
  have e1 : ε * Real.sqrt (BM.hor ε T) = Real.sqrt ((BM.hor ε T : ℝ) * ε ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hε.1.le]; ring
  have e2 : Real.sqrt ((BM.hor ε T : ℝ) * ε ^ 2) < Real.sqrt (T + 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith [hε.2, hε.1])
  have e3 : ε * (δ * Real.sqrt (BM.hor ε T)) < η := by
    have : ε * (δ * Real.sqrt (BM.hor ε T)) = δ * (ε * Real.sqrt (BM.hor ε T)) := by ring
    rw [this, e1]
    calc δ * Real.sqrt ((BM.hor ε T : ℝ) * ε ^ 2) < δ * Real.sqrt (T + 2) :=
          mul_lt_mul_of_pos_left e2 hδ
      _ = η := by rw [hδdef]; field_simp
  linarith

/-! ## 8. Measurability of the path from `S₀` -/

lemma meas_seg (g : List Sym → ℝ) (j : ℕ) : Measurable fun X : Seq => g (segment X 1 j) := by
  have := Var.measurable_segN id Var.measurable_coord 1 (((j : ℤ) - 1 + 1).toNat) g
  exact this

lemma measurable_AfromInt (S₀ : EStack) (j : ℤ) : Measurable fun X => AfromInt S₀ X j := by
  unfold AfromInt
  split_ifs
  · have h1 : Measurable fun X : Seq =>
        ((((S₀.run (segment X 1 (j.toNat : ℕ))).tip.1 - S₀.tip.1 : ℤ)) : ℝ) :=
      meas_seg (fun w => ((((S₀.run w).tip.1 - S₀.tip.1 : ℤ)) : ℝ)) j.toNat
    have h2 : Measurable fun X : Seq =>
        ((((S₀.run (segment X 1 (j.toNat : ℕ))).tip.2 - S₀.tip.2 : ℤ)) : ℝ) :=
      meas_seg (fun w => ((((S₀.run w).tip.2 - S₀.tip.2 : ℤ)) : ℝ)) j.toNat
    exact h1.prodMk h2
  · exact measurable_const

lemma measurable_interpSumFrom (S₀ : EStack) (L : ℕ) (t : ℝ) :
    Measurable fun X : Seq => interpSum (AfromInt S₀ X) L t := by
  unfold interpSum
  have hA := measurable_AfromInt S₀
  refine ((hA 0).add ?_).sub ?_
  · exact Finset.measurable_sum _ fun k _ =>
      (((hA ((k : ℤ) + 1)).sub (hA (k : ℤ))).const_smul (clamp01 (t - k)) :)
  · exact Finset.measurable_sum _ fun k _ =>
      (((hA (-(k : ℤ))).sub (hA (-(k : ℤ) - 1))).const_smul (clamp01 (-t - k)) :)

lemma measurable_Yp (S₀ : EStack) (ε T : ℝ) :
    Measurable fun X : Seq => rescaledPathFrom S₀ X ε T := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  exact (measurable_interpSumFrom _ _ _).const_smul ε

/-! ## 9. Weak convergence of the restricted stationary path -/

lemma isTight_map {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [T2Space F]
    {f : E → F} (hf : Continuous f) {S : Set (Measure E)} (hS : IsTightMeasureSet S) :
    IsTightMeasureSet ((fun μ => μ.map f) '' S) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hS ⊢
  intro ε hε
  obtain ⟨K, hK, hKS⟩ := hS ε hε
  refine ⟨f '' K, hK.image hf, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  rw [Measure.map_apply hf.measurable (hK.image hf).isClosed.measurableSet.compl]
  refine (measure_mono ?_).trans (hKS μ hμ)
  intro x hx hxK
  exact hx ⟨x, hxK, rfl⟩

/-- Restriction of a one-sided path to a finite set of times. -/
def resI0 {T : ℝ} (I : Finset (Set.Icc (0 : ℝ) T)) (f : PathSp0 T) : I → ℝ × ℝ := fun t => f t

lemma continuous_resI0 {T : ℝ} (I : Finset (Set.Icc (0 : ℝ) T)) : Continuous (resI0 I) :=
  continuous_pi fun t => continuous_eval_const _

/-- T1.10 (characteristic-function form) on `C([0,T], ℝ²)`; a copy of
`BM.tendsto_of_tight_of_charFunDual`. -/
theorem tendsto_of_tight_of_charFunDual0 {T : ℝ} {γ : Type*} {l : Filter γ}
    (ν : γ → ProbabilityMeasure (PathSp0 T)) (νinf : ProbabilityMeasure (PathSp0 T))
    (htight : ∃ s ∈ l, IsTightMeasureSet ((fun g => (ν g : Measure (PathSp0 T))) '' s))
    (hcf : ∀ (I : Finset (Set.Icc (0 : ℝ) T)) (L : StrongDual ℝ (I → ℝ × ℝ)),
      Tendsto (fun g => charFunDual ((ν g : Measure (PathSp0 T)).map (resI0 I)) L) l
        (𝓝 (charFunDual ((νinf : Measure (PathSp0 T)).map (resI0 I)) L))) :
    Tendsto ν l (𝓝 νinf) := by
  obtain ⟨s, hs, ht⟩ := htight
  have ht' : IsTightMeasureSet
      {((μ : ProbabilityMeasure (PathSp0 T)) : Measure (PathSp0 T)) | μ ∈ ν '' s} := by
    convert ht using 1
    ext x; simp
  have hK := isCompact_closure_of_isTightMeasureSet ht'
  refine hK.tendsto_nhds_of_unique_mapClusterPt
    (mem_of_superset hs fun g hg => subset_closure (Set.mem_image_of_mem ν hg)) ?_
  intro x _ hx
  apply ProbabilityMeasure.toMeasure_injective
  apply BM.ext_of_fdd
  intro I
  apply Measure.ext_of_charFunDual
  funext L
  let g : BoundedContinuousFunction (PathSp0 T) ℂ :=
    (BoundedContinuousFunction.probCharDual L).compContinuous ⟨resI0 I, continuous_resI0 I⟩
  let G : ProbabilityMeasure (PathSp0 T) → ℂ := fun μ => ∫ f, g f ∂(μ : Measure (PathSp0 T))
  have hGc : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro μ
    have := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ
      (μs := (id : ProbabilityMeasure (PathSp0 T) → ProbabilityMeasure (PathSp0 T))) (μ := μ)
      (F := 𝓝 μ)).1 tendsto_id g
    exact this
  have hG : ∀ μ : ProbabilityMeasure (PathSp0 T),
      G μ = charFunDual ((μ : Measure (PathSp0 T)).map (resI0 I)) L := by
    intro μ
    rw [charFunDual, integral_map (continuous_resI0 I).measurable.aemeasurable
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

section bm0

variable {Ω' : Type*} [MeasurableSpace Ω']

/-- The raw one-sided limit path. -/
def bmRaw0 (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (α T : ℝ) (ω : Ω') (t : Set.Icc (0 : ℝ) T) : ℝ × ℝ :=
  (B 0 (Real.toNNReal (α * t)) ω, B 1 (Real.toNNReal t) ω)

lemma bmRaw0_continuous (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (α T : ℝ) (ω : Ω')
    (hc : ∀ i, Continuous (B i · ω)) : Continuous (bmRaw0 B α T ω) := by
  unfold bmRaw0
  exact ((hc 0).comp (continuous_real_toNNReal.comp
    (continuous_const.mul continuous_subtype_val))).prodMk
    ((hc 1).comp (continuous_real_toNNReal.comp continuous_subtype_val))

open scoped Classical in
lemma bmLimitPathPos_eq (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (α T : ℝ) (ω : Ω')
    (h : Continuous (bmRaw0 B α T ω)) (t : Set.Icc (0 : ℝ) T) :
    bmLimitPathPos B α T ω t = bmRaw0 B α T ω t := by
  show (if h : Continuous (bmRaw0 B α T ω) then (⟨bmRaw0 B α T ω, h⟩ : PathSp0 T) else 0) t = _
  rw [dif_pos h]
  rfl

lemma ae_bmRaw0_continuous (P' : Measure Ω') (B : Fin 2 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (α T : ℝ) :
    ∀ᵐ ω ∂P', Continuous (bmRaw0 B α T ω) := by
  have hc : ∀ᵐ ω ∂P', ∀ i, Continuous (B i · ω) := ae_all_iff.2 fun i => (hB i).cont
  filter_upwards [hc] with ω hω
  exact bmRaw0_continuous B α T ω hω

theorem aemeasurable_bmLimitPathPos (P' : Measure Ω') (B : Fin 2 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (α T : ℝ) :
    AEMeasurable (bmLimitPathPos B α T) P' := by
  have hae := ae_bmRaw0_continuous P' B hB α T
  have hN : NullMeasurable (bmLimitPathPos B α T) P' := by
    refine (ContinuousMap.measurable_iff_eval (Z := NullMeasurableSpace Ω' P')
      (g := bmLimitPathPos B α T)).2 fun t => ?_
    have hraw : AEMeasurable (fun ω => bmRaw0 B α T ω t) P' :=
      ((hB 0).aemeasurable _).prodMk ((hB 1).aemeasurable _)
    exact (hraw.nullMeasurable.congr
      (hae.mono fun ω h => (bmLimitPathPos_eq B α T ω h t).symm) :)
  exact hN.aemeasurable

open scoped Classical in
/-- Characteristic function of the fdd law of the one-sided limit. -/
def gaussCF0 {T : ℝ} (α : ℝ) (I : Finset (Set.Icc (0 : ℝ) T))
    (L : StrongDual ℝ (I → ℝ × ℝ)) : ℂ :=
  Complex.exp (-((1 / 2 : ℝ) * ∑ s : I, ∑ t : I,
    (α * L (Pi.single s (1, 0)) * L (Pi.single t (1, 0)) +
      L (Pi.single s (0, 1)) * L (Pi.single t (0, 1))) *
      min ((s : Set.Icc (0 : ℝ) T) : ℝ) ((t : Set.Icc (0 : ℝ) T) : ℝ) : ℝ))

open scoped Classical in
/-- Coefficient of `B i` at the time `bmTime0 α i s`. -/
def bmCoef0 {T : ℝ} {I : Finset (Set.Icc (0 : ℝ) T)} (L : StrongDual ℝ (I → ℝ × ℝ)) (i : Fin 2)
    (s : I) : ℝ :=
  ![L (Pi.single s (1, 0)), L (Pi.single s (0, 1))] i

/-- The Brownian time attached to `s` in the `i`-th motion. -/
def bmTime0 {T : ℝ} {I : Finset (Set.Icc (0 : ℝ) T)} (α : ℝ) (i : Fin 2) (s : I) : ℝ≥0 :=
  ![Real.toNNReal (α * ((s : Set.Icc (0 : ℝ) T) : ℝ)),
    Real.toNNReal ((s : Set.Icc (0 : ℝ) T) : ℝ)] i

/-- The fdd characteristic functions of `bmLimitPathPos` (copy of `BM.T1_charFun_bm`). -/
theorem charFun_bm0 (T : ℝ) (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') {α : ℝ} (hα : 0 ≤ α)
    (I : Finset (Set.Icc (0 : ℝ) T)) (L : StrongDual ℝ (I → ℝ × ℝ)) :
    charFunDual (P'.map (fun ω => resI0 I (bmLimitPathPos B α T ω))) L = gaussCF0 α I L := by
  set Ys : Fin 2 → Ω' → ℝ := fun i ω => ∑ s, bmCoef0 L i s * B i (bmTime0 α i s) ω with hYs
  have hf : AEMeasurable (fun ω => resI0 I (bmLimitPathPos B α T ω)) P' :=
    (continuous_resI0 I).measurable.comp_aemeasurable (aemeasurable_bmLimitPathPos P' B hB α T)
  have hae : (fun ω => L (resI0 I (bmLimitPathPos B α T ω))) =ᵐ[P'] fun ω => ∑ i, Ys i ω := by
    filter_upwards [ae_bmRaw0_continuous P' B hB α T] with ω hω
    rw [BM.strongDual_pi_apply]
    simp only [hYs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs : resI0 I (bmLimitPathPos B α T ω) s = bmRaw0 B α T ω s :=
      bmLimitPathPos_eq B α T ω hω s
    rw [hs, Fin.sum_univ_two]
    simp only [bmCoef0, bmTime0, bmRaw0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    ring
  have hL : charFunDual (P'.map (fun ω => resI0 I (bmLimitPathPos B α T ω))) L =
      charFun (P'.map fun ω => ∑ i, Ys i ω) 1 := by
    rw [charFunDual_eq_charFun_map_one, AEMeasurable.map_map_of_aemeasurable
      L.continuous.measurable.aemeasurable hf]
    exact congrArg (fun μ => charFun μ 1) (Measure.map_congr hae)
  have hYind : iIndepFun Ys P' := by
    have := hind.comp (fun i (f : ℝ≥0 → ℝ) => ∑ s, bmCoef0 L i s * f (bmTime0 α i s))
      (fun i => Finset.measurable_sum _ fun s _ =>
        (measurable_pi_apply _).const_mul _)
    exact this
  have hYm : ∀ i, AEMeasurable (Ys i) P' := fun i =>
    (Finset.aemeasurable_sum Finset.univ fun s _ =>
      ((hB i).aemeasurable (bmTime0 α i s)).const_mul (bmCoef0 L i s)).congr
      (ae_of_all _ fun ω => by simp [hYs, Finset.sum_apply])
  have key : ∑ i : Fin 2, ∑ s, ∑ t, bmCoef0 L i s * bmCoef0 L i t *
      ((min (bmTime0 α i s) (bmTime0 α i t) : ℝ≥0) : ℝ) =
      ∑ s : I, ∑ t : I, (α * L (Pi.single s (1, 0)) * L (Pi.single t (1, 0)) +
        L (Pi.single s (0, 1)) * L (Pi.single t (0, 1))) *
        min ((s : Set.Icc (0 : ℝ) T) : ℝ) ((t : Set.Icc (0 : ℝ) T) : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fin.sum_univ_two]
    simp only [bmCoef0, bmTime0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hs0 : (0 : ℝ) ≤ ((s : Set.Icc (0 : ℝ) T) : ℝ) := (s : Set.Icc (0 : ℝ) T).2.1
    have ht0 : (0 : ℝ) ≤ ((t : Set.Icc (0 : ℝ) T) : ℝ) := (t : Set.Icc (0 : ℝ) T).2.1
    rw [NNReal.coe_min, NNReal.coe_min, Real.coe_toNNReal _ (mul_nonneg hα hs0),
      Real.coe_toNNReal _ (mul_nonneg hα ht0), Real.coe_toNNReal _ hs0,
      Real.coe_toNNReal _ ht0, ← mul_min_of_nonneg _ _ hα]
    ring
  rw [hL, hYind.charFun_map_fun_sum_eq_prod hYm, Finset.prod_apply]
  simp only [hYs, BM.charFun_linComb_brownian (hB _).toIsPreBrownianReal]
  rw [← Complex.exp_sum, gaussCF0]
  congr 1
  rw [← key]
  push_cast
  rw [Finset.sum_neg_distrib, ← Finset.sum_div]
  ring

end bm0

/-! ### Reindexing `[0,T]`-fdds as `[-T,T]`-fdds -/

/-- The image of `I` in `[-T, T]`. -/
def Iim {T : ℝ} (I : Finset (Set.Icc (0 : ℝ) T)) : Finset (Set.Icc (-T) T) :=
  I.map ⟨incl, incl_injective⟩

/-- The bijection `I ≃ Iim I`. -/
def eI {T : ℝ} (I : Finset (Set.Icc (0 : ℝ) T)) (s : I) : Iim I :=
  ⟨incl s, Finset.mem_map_of_mem _ s.2⟩

lemma eI_bij {T : ℝ} (I : Finset (Set.Icc (0 : ℝ) T)) : Function.Bijective (eI I) := by
  constructor
  · intro s t h
    apply Subtype.ext
    apply incl_injective
    exact congrArg (fun x : Iim I => (x : Set.Icc (-T) T)) h
  · rintro ⟨s', hs'⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hs'
    exact ⟨⟨s, hs⟩, rfl⟩

/-- Reindexing a finite-dimensional vector. -/
def Phi {T : ℝ} (I : Finset (Set.Icc (0 : ℝ) T)) : ((Iim I) → ℝ × ℝ) →L[ℝ] (I → ℝ × ℝ) :=
  ContinuousLinearMap.pi fun s => ContinuousLinearMap.proj (eI I s)

lemma Phi_apply {T : ℝ} (I : Finset (Set.Icc (0 : ℝ) T)) (g : Iim I → ℝ × ℝ) (s : I) :
    Phi I g s = g (eI I s) := rfl

lemma Phi_single {T : ℝ} (I : Finset (Set.Icc (0 : ℝ) T)) [DecidableEq I] [DecidableEq (Iim I)]
    (s : I) (v : ℝ × ℝ) : Phi I (Pi.single (eI I s) v) = Pi.single s v := by
  funext u
  rw [Phi_apply]
  by_cases h : u = s
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne]
    intro h'; exact h ((eI_bij I).1 h')

lemma gaussCF_reindex {T : ℝ} (α : ℝ) (I : Finset (Set.Icc (0 : ℝ) T))
    (L : StrongDual ℝ (I → ℝ × ℝ)) :
    BM.gaussCF α (Iim I) (L.comp (Phi I)) = gaussCF0 α I L := by
  classical
  unfold BM.gaussCF gaussCF0
  congr 4
  let e := Equiv.ofBijective _ (eI_bij I)
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [e, Equiv.ofBijective_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    Phi_single]
  have hs0 : (0 : ℝ) ≤ ((s : Set.Icc (0 : ℝ) T) : ℝ) := (s : Set.Icc (0 : ℝ) T).2.1
  have ht0 : (0 : ℝ) ≤ ((t : Set.Icc (0 : ℝ) T) : ℝ) := (t : Set.Icc (0 : ℝ) T).2.1
  have hc : BM.covK (((eI I s : Iim I) : Set.Icc (-T) T) : ℝ)
      (((eI I t : Iim I) : Set.Icc (-T) T) : ℝ) =
      min ((s : Set.Icc (0 : ℝ) T) : ℝ) ((t : Set.Icc (0 : ℝ) T) : ℝ) := by
    unfold BM.covK
    rw [if_pos ⟨hs0, ht0⟩]
    rfl
  rw [hc]

/-- The restricted stationary path converges in distribution to the one-sided limit. -/
theorem tendsto_Zp (p : unitInterval) (T : ℝ) (hT : 0 < T)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') :
    TendstoInDistribution (fun ε => Zp ε T) (𝓝[>] 0) (bmLimitPathPos B (alpha p) T)
      (fun _ => mu p) P' := by
  refine ⟨fun ε => (measurable_Zp ε T).aemeasurable,
    aemeasurable_bmLimitPathPos P' B hB _ T, ?_⟩
  apply tendsto_of_tight_of_charFunDual0
  · obtain ⟨s, hs, ht⟩ := BM.T1_tight p T hT (Sheffield.wordlength p)
    refine ⟨s, hs, ?_⟩
    have := isTight_map (continuous_restr T) ht
    convert this using 1
    ext μ
    simp only [Set.mem_image, ProbabilityMeasure.coe_mk]
    constructor
    · rintro ⟨ε, hε, rfl⟩
      refine ⟨_, ⟨ε, hε, rfl⟩, ?_⟩
      rw [Measure.map_map (continuous_restr T).measurable (BM.measurable_rescaledPath ε T)]
      rfl
    · rintro ⟨_, ⟨ε, hε, rfl⟩, rfl⟩
      refine ⟨ε, hε, ?_⟩
      rw [Measure.map_map (continuous_restr T).measurable (BM.measurable_rescaledPath ε T)]
      rfl
  · intro I L
    have e1 : ∀ ε : ℝ, ((mu p).map (Zp ε T)).map (resI0 I) =
        ((mu p).map (fun X => BM.resI (Iim I) (rescaledPath X ε T))).map (Phi I) := by
      intro ε
      have hg : Measurable (fun X => BM.resI (Iim I) (rescaledPath X ε T)) :=
        (BM.continuous_resI (Iim I)).measurable.comp (BM.measurable_rescaledPath ε T)
      rw [Measure.map_map (continuous_resI0 I).measurable (measurable_Zp ε T),
        Measure.map_map (Phi I).continuous.measurable hg]
      rfl
    have e2 : (P'.map (bmLimitPathPos B (alpha p) T)).map (resI0 I) =
        P'.map (fun ω => resI0 I (bmLimitPathPos B (alpha p) T ω)) :=
      AEMeasurable.map_map_of_aemeasurable (continuous_resI0 I).measurable.aemeasurable
        (aemeasurable_bmLimitPathPos P' B hB _ T)
    simp only [ProbabilityMeasure.coe_mk]
    rw [e2, charFun_bm0 T P' B hB hind (BM.alpha_nonneg _) I L, ← gaussCF_reindex]
    simp only [e1, charFunDual_map]
    exact BM.T1_charFun_walk_proved p T hT (Sheffield.pchivariance p)
      (Sheffield.wordlength p)
      (fun hchi => BM.T1_EF_small p hchi (BM.S7_burgerless_proved p hchi)) (Iim I)
      (L.comp (Phi I))

/-- **R1.0**: from `Dsmall` to the conclusion of R1 for `S₀`. -/
theorem conclusion_of_dsmall (p : unitInterval) (T : ℝ) (hT : 0 < T)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (S₀ : EStack) (hS₀ : S₀.Valid)
    (hD : Dsmall p S₀) (F : BoundedContinuousFunction C(Set.Icc 0 T, ℝ × ℝ) ℝ) :
    (∀ ε, AEStronglyMeasurable (fun X => F (rescaledPathFrom S₀ X ε T)) (mu p)) ∧
      Tendsto (fun ε => ∫ X, F (rescaledPathFrom S₀ X ε T) ∂(mu p)) (𝓝[>] 0)
        (𝓝 (∫ ω, F (bmLimitPathPos B (alpha p) T ω) ∂P')) := by
  have hYm : ∀ ε, Measurable (fun X => rescaledPathFrom S₀ X ε T) := fun ε =>
    measurable_Yp S₀ ε T
  refine ⟨fun ε => (F.continuous.measurable.comp (hYm ε)).aestronglyMeasurable, ?_⟩
  have hZ := tendsto_Zp p T hT P' B hB hind
  have hY := tendstoInDistribution_of_tendstoInMeasure_sub
    (fun ε X => rescaledPathFrom S₀ X ε T) _ hZ (tendstoInMeasure_diff p S₀ hS₀ T hT hD)
    (fun ε => (hYm ε).aemeasurable)
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun ε => (hYm ε).aemeasurable) (aemeasurable_bmLimitPathPos P' B hB _ T)).1 hY F

end Sheffield.Proved.Gen

namespace Sheffield.Proved

open Sheffield

/-- **R1** (`r.generalization`, l.757). When `p ≤ 1/2`, the conclusion of T1 holds on `[0, ∞)`
with an arbitrary time-zero stack `S₀` in place of `X(-∞,0)`. When `p > 1/2` it holds for every
well-balanced `S₀`. As in `brownianlimit`, we fix a compact interval `[0, T]`, quantify over all
bounded continuous test functions, and use any realization of two independent standard Brownian
motions.

FAITHFULNESS NOTE: the paper gives no proof (it is a remark). "Arbitrary stack" is read as an
arbitrary *valid* embedded stack (`EStack.Valid`: infinitely many burgers of each type), since
otherwise the dynamics is undefined (an order may find no burger). We normalize `A_0 = 0` by
subtracting the tip of `S₀`. -/
theorem _root_.Sheffield.generalization (p : unitInterval) (T : ℝ) (hT : 0 < T)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') :
    let conclusion : EStack → Prop := fun S₀ =>
      ∀ F : BoundedContinuousFunction C(Set.Icc 0 T, ℝ × ℝ) ℝ,
        (∀ ε, AEStronglyMeasurable (fun X => F (rescaledPathFrom S₀ X ε T)) (mu p)) ∧
        Tendsto (fun ε => ∫ X, F (rescaledPathFrom S₀ X ε T) ∂(mu p)) (𝓝[>] 0)
          (𝓝 (∫ ω, F (bmLimitPathPos B (alpha p) T ω) ∂P'))
    ((p : ℝ) ≤ 1 / 2 → ∀ S₀ : EStack, S₀.Valid → conclusion S₀) ∧
      (1 / 2 < (p : ℝ) → ∀ S₀ : EStack, S₀.Valid → S₀.WellBalanced → conclusion S₀) := by
  intro conclusion
  exact ⟨fun hp S₀ hS₀ F => Gen.conclusion_of_dsmall p T hT P' B hB hind S₀ hS₀
      (Gen.dsmall_B p hp S₀ hS₀) F,
    fun hp S₀ hS₀ hwb F => Gen.conclusion_of_dsmall p T hT P' B hB hind S₀ hS₀
      (Gen.dsmall_C p hp S₀ hS₀ hwb) F⟩

end Sheffield.Proved
