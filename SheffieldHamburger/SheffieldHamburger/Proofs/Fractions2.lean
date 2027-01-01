/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Proofs.Fractions
import SheffieldHamburger.Proofs.Tightness

/-!
# L13′, L13, L15, L2, L1, and the `p = 0` case of `E|E| = ∞`

## Plan on paper (following `hard_plans.md`, §2, with the repaired L13)

**L13′: `E|E| < ∞ ⇒ Var 𝒟_n = o(n)`.**

*Deterministic part.* Fix `n ≥ 1` and `M ≥ 0` so large that `bur(-M,0)` has at least `n` burgers
of each type. Work with the resolved word `Y` (no `F`). Let `B = bur(-M,0)`, let `os` be the
(typed) orders of `Y(1,n)` and `Bv` its burgers. Then the burgers of `X(-M,n)` are obtained by
letting the orders `os` act on `B` (each removes the last burger of its type) and appending `Bv`.
A list induction ("mono_run") shows that the result is `P' ++ S' ++ Bv` with `P'` a prefix of `B`
and `S'` *of a single type*, `|B| = |P'| + |S'| + |os|`. Since `disc` of a typed order is
`-dx` of the burger it removes,
`𝒟_n = dxs(S' ++ Bv) - dxs(B.drop |P'|) = T_n(ℓ₁) - T_0(ℓ₀)`, where `T_t(ℓ)` is the
`dx`-sum of the top `ℓ` burgers of `X(-∞,t)`, `ℓ₀ = |S'| + j`, `ℓ₁ = |S'| + k` (`j, k` the
numbers of orders and burgers of `X(1,n)`). As `S'` has one type, `|S'| = |dxs S'| ≤ |T_0(ℓ₀)| + j`.

*Balance.* By L7 (`stack_half`) `T_0(ℓ)/ℓ → 0` a.s., so for `η ≤ 1/2` the event
`Bad_L = {∃ ℓ, |T_0(ℓ)| > ηℓ + L}` has `μ(Bad_L) → 0`. On the complement of `Bad_L` at `X` and at
`shiftBy n X` we get `|S'| ≤ 3j + 2L` and `|𝒟_n| ≤ 7η|X(1,n)| + 4L`.

*Variance.* `𝒟_n² ≤ (7ηa√n + 4L)² + |X(1,n)|² 1_{|X(1,n)| > a√n} + a²n (1_{Bad_L}(X) +
1_{Bad_L}(θ^n X))`. The middle term has mean `≤ n·U(a)` with `U(a) → 0` (from `wordlength`). So
`limsup Var 𝒟_n / n ≤ 49η²a² + U(a) + 2a² μ(Bad_L)`, which is arbitrarily small.

**Consequences.** L16′ (`distightness'`) gives the tail condition; `chivalue` gives L15; L15
gives `p ≠ 0`, hence `E|E| = ∞` at `p = 0`. L13 uses `expEfinite`; L2 is L13 + L16′; L1 is the
case analysis with `p12`, `chivalue`, L2.
-/

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Function

noncomputable section

set_option linter.deprecated false

namespace Sheffield.Proved

open Sheffield

namespace Frac2

open Blk Frac

/-! ## The one-type lemma -/

/-- `dx`-sum of a burger list. -/
def dxs (l : List Burger) : ℤ := (l.map Burger.dx).sum

/-- `dx` of the burger type removed by a typed order. -/
def odx : Demand → ℤ
  | .ord b => b.dx
  | .flex => 0

lemma dxs_append (a b : List Burger) : dxs (a ++ b) = dxs a + dxs b := by simp [dxs]

lemma dxs_cons (x : Burger) (l : List Burger) : dxs (x :: l) = x.dx + dxs l := by simp [dxs]

lemma dxs_rep {l : List Burger} {b : Burger} (h : ∀ x ∈ l, x = b) :
    dxs l = l.length * b.dx := by
  induction l with
  | nil => simp [dxs]
  | cons x l ih =>
    rw [dxs_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    simp; ring

lemma abs_dx (b : Burger) : |b.dx| = 1 := by cases b <;> simp [Burger.dx]

lemma abs_dxs_rep {l : List Burger} {b : Burger} (h : ∀ x ∈ l, x = b) :
    |dxs l| = l.length := by
  rw [dxs_rep h, abs_mul, abs_dx]; simp

lemma split_of_notMem {A S l1 l2 : List Burger} {y : Burger} (h : A ++ S = l1 ++ y :: l2)
    (hy : y ∉ S) : ∃ l2', A = l1 ++ y :: l2' ∧ l2 = l2' ++ S := by
  rcases List.append_eq_append_iff.1 h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · exact absurd (by rw [h2]; simp) hy
  · rcases c' with _ | ⟨z, c''⟩
    · simp at h2; exact absurd (by rw [← h2]; simp) hy
    · simp at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨c'', h1, rfl⟩

lemma swap_of_ne {x c : Burger} (h : x ≠ c) : x = c.swap := by
  cases x <;> cases c <;> simp_all [Burger.swap]

/-- One typed order acting on `P ++ S` with `S` of one type. -/
lemma fill_step (O : List Demand) (P S : List Burger) (b c : Burger) (hS : ∀ x ∈ S, x = b)
    (hc : c ∈ P ++ S) :
    ∃ P' S' b' l1 l2, P' <+: P ∧ (∀ x ∈ S', x = b') ∧
      Reduced.fill ⟨O, P ++ S⟩ (.ord c) = ⟨O, P' ++ S'⟩ ∧ P ++ S = l1 ++ c :: l2 ∧
      P' ++ S' = l1 ++ l2 := by
  rcases fill_cases ⟨O, P ++ S⟩ (.ord c) with ⟨-, hy⟩ | ⟨y, l1, l2, hb, hf, hfy, hl2⟩
  · have := hy c hc; simp [Demand.fills] at this
  · simp only [Demand.fills, beq_iff_eq] at hfy
    subst hfy
    simp only at hb hf
    by_cases hcS : c ∈ S
    · have hbc : b = c := (hS c hcS).symm
      subst hbc
      have hSne : S ≠ [] := List.ne_nil_of_mem hcS
      have hlast : S = S.dropLast ++ [b] := by
        conv_lhs => rw [← List.dropLast_concat_getLast hSne]
        rw [hS _ (List.getLast_mem hSne)]
      have hl2nil : l2 = [] := by
        by_contra hne
        obtain ⟨l2', z, rfl⟩ : ∃ l2' z, l2 = l2' ++ [z] :=
          ⟨l2.dropLast, l2.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
        have hz := hl2 z (by simp)
        simp [Demand.fills] at hz
        have e : (P ++ S.dropLast) ++ [b] = (l1 ++ b :: l2') ++ [z] := by
          rw [List.append_assoc, ← hlast, hb]; simp
        have hbz : b = z := List.singleton_inj.1 (List.append_inj' e rfl).2
        subst hbz
        simp at hz
      subst hl2nil
      have e : (P ++ S.dropLast) ++ [b] = l1 ++ [b] := by
        rw [List.append_assoc, ← hlast, hb]
      have hl1 : P ++ S.dropLast = l1 := List.append_cancel_right e
      refine ⟨P, S.dropLast, b, l1, [], List.prefix_refl _,
        fun x hx => hS x (List.mem_of_mem_dropLast hx), ?_, hb, by simp [hl1]⟩
      rw [hf, hl1]; simp
    · obtain ⟨l2', hP, hl2e⟩ := split_of_notMem hb hcS
      refine ⟨l1, l2' ++ S, c.swap, l1, l2, ⟨c :: l2', hP.symm⟩, fun x hx => ?_, ?_, hb,
        by rw [hl2e]⟩
      · rcases List.mem_append.1 hx with hx | hx
        · have := hl2 x (by rw [hl2e]; simp [hx])
          simp [Demand.fills] at this
          exact swap_of_ne (Ne.symm this)
        · exact swap_of_ne (fun h => hcS (h ▸ hx))
      · rw [hf, hl2e]

/-- **The one-type lemma.** Typed orders acting on a burger list leave a prefix of it followed by
burgers of a single type. -/
lemma mono_run : ∀ (os : List Demand), Demand.flex ∉ os → ∀ (O : List Demand) (P S : List Burger)
    (b : Burger), (∀ x ∈ S, x = b) → (∀ c, os.count (.ord c) ≤ (P ++ S).count c) →
    ∃ P' S' b', P' <+: P ∧ (∀ x ∈ S', x = b') ∧
      os.foldl Reduced.fill ⟨O, P ++ S⟩ = ⟨O, P' ++ S'⟩ ∧
      (P ++ S).length = P'.length + S'.length + os.length ∧
      dxs (P ++ S) = dxs (P' ++ S') + (os.map odx).sum := by
  intro os
  induction os with
  | nil => intro _ O P S b hS _; exact ⟨P, S, b, List.prefix_refl _, hS, rfl, by simp, by simp⟩
  | cons o os ih =>
    intro hF O P S b hS hcnt
    rcases o with c | _
    · have hc : c ∈ P ++ S := by
        have := hcnt c; simp [List.count_cons] at this
        exact List.count_pos_iff.1 (by rw [List.count_append]; omega)
      obtain ⟨P1, S1, b1, l1, l2, hpre, hS1, hf, he, he1⟩ := fill_step O P S b c hS hc
      have hcnt1 : ∀ c', os.count (.ord c') ≤ (P1 ++ S1).count c' := by
        intro c'
        have h := hcnt c'
        rw [he1]; rw [he] at h
        simp only [List.count_cons, List.count_append] at h ⊢
        by_cases hcc : c = c'
        · subst hcc; simp at h ⊢; omega
        · simp [hcc, Ne.symm hcc] at h ⊢; omega
      obtain ⟨P2, S2, b2, hpre2, hS2, hf2, hl2, hd2⟩ :=
        ih (fun h => hF (List.mem_cons_of_mem _ h)) O P1 S1 b1 hS1 hcnt1
      refine ⟨P2, S2, b2, hpre2.trans hpre, hS2, ?_, ?_, ?_⟩
      · rw [List.foldl_cons, hf, hf2]
      · rw [he]; rw [he1] at hl2; simp at hl2 ⊢; omega
      · have e1 : dxs (P ++ S) = dxs l1 + c.dx + dxs l2 := by
          rw [he, dxs_append, dxs_cons]; ring
        have e2 : dxs (P1 ++ S1) = dxs l1 + dxs l2 := by rw [he1, dxs_append]
        rw [List.map_cons, List.sum_cons]
        simp only [odx]
        linarith
    · exact absurd (by simp) hF

/-! ## The increment `𝒟_n` through the two stacks -/

lemma seg_split (Z : Seq) (M n : ℕ) :
    segment Z (-(M : ℤ)) n = segment Z (-(M : ℤ)) 0 ++ segment Z 1 n := by
  rw [segment_eq_segN, segment_eq_segN, segment_eq_segN,
    show ((n : ℤ) - -(M : ℤ) + 1).toNat = (M + 1) + n by omega,
    show ((0 : ℤ) - -(M : ℤ) + 1).toNat = M + 1 by omega,
    show ((n : ℤ) - 1 + 1).toNat = n by omega, segN_add]
  congr 2; push_cast; ring

lemma disc_toSym (o : Demand) (h : o ≠ .flex) : (o.toSym).disc = -odx o := by
  rcases o with b | _
  · cases b <;> rfl
  · exact absurd rfl h

lemma discW_red (r : Reduced) (hr : Demand.flex ∉ r.orders) :
    discW r.toWord = -(r.orders.map odx).sum + dxs r.burgers := by
  have key : ∀ l : List Demand, Demand.flex ∉ l →
      ((l.map Demand.toSym).map Sym.disc).sum = -(l.map odx).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons o l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [disc_toSym o (fun h => hl (h ▸ List.mem_cons_self)),
        ih (fun h => hl (List.mem_cons_of_mem _ h))]
      ring
  unfold discW Reduced.toWord dxs
  rw [List.map_append, List.sum_append, key _ hr]
  congr 1
  · rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro b _
    cases b <;> rfl

lemma abs_sum_odx (os : List Demand) : |(os.map odx).sum| ≤ os.length := by
  induction os with
  | nil => simp
  | cons o os ih =>
    rw [List.map_cons, List.sum_cons]
    have : |odx o| ≤ 1 := by rcases o with b | _ <;> simp [odx, abs_dx]
    calc |odx o + (os.map odx).sum| ≤ |odx o| + |(os.map odx).sum| := abs_add_le _ _
      _ ≤ 1 + os.length := by linarith
      _ = _ := by simp; ring

/-- `dx`-sum of the top `ℓ` burgers of a stack listed bottom to top. -/
def topsum (L : List Burger) (ℓ : ℕ) : ℤ := dxs (L.reverse.take ℓ)

lemma topsum_suffix (A R : List Burger) : topsum (A ++ R) R.length = dxs R := by
  unfold topsum
  rw [List.reverse_append, List.take_append_of_le_length (by simp)]
  rw [show R.length = R.reverse.length by simp, List.take_length]
  simp [dxs, List.map_reverse, List.sum_reverse]

/-- Deterministic core of L13′. -/
lemma D_split (X : Seq) (n M : ℕ) (hNF : VC.NF X)
    (hcnt : ∀ c : Burger, n ≤ (window X (-(M : ℤ)) 0).burgers.count c) :
    ∃ ℓ₀ ℓ₁ s : ℕ, Dwalk X n = topsum (window X (-(M : ℤ)) n).burgers ℓ₁ -
        topsum (window X (-(M : ℤ)) 0).burgers ℓ₀ ∧
      ℓ₀ = s + (reduce (segment (Y X) 1 n)).orders.length ∧
      ℓ₁ = s + (reduce (segment (Y X) 1 n)).burgers.length ∧
      (s : ℤ) ≤ |topsum (window X (-(M : ℤ)) 0).burgers ℓ₀| +
        (reduce (segment (Y X) 1 n)).orders.length ∧
      ℓ₀ ≤ (window X (-(M : ℤ)) 0).burgers.length ∧
      ℓ₁ ≤ (window X (-(M : ℤ)) n).burgers.length := by
  set w0 := reduce (segment (Y X) (-(M : ℤ)) 0) with hw0
  set w1 := reduce (segment (Y X) 1 n) with hw1
  have hB : w0.burgers = (window X (-(M : ℤ)) 0).burgers := Var.burgers_Y X _ _
  have hBn : (reduce (segment (Y X) (-(M : ℤ)) n)).burgers = (window X (-(M : ℤ)) n).burgers :=
    Var.burgers_Y X _ _
  have hW : reduce (segment (Y X) (-(M : ℤ)) n) = reduce (w0.toWord ++ w1.toWord) := by
    rw [seg_split, reduce_append_eq]
  have hF : Demand.flex ∉ w1.orders := by
    intro h
    have := orders_subset _ _ h
    simp only [segment_eq_range, List.mem_map] at this
    obtain ⟨i, -, hi⟩ := this
    exact hNF _ (by simpa [Demand.toSym] using hi)
  have hlen1 : w1.length ≤ n := by
    have := reduce_length_le (segment (Y X) 1 n)
    rw [segment_length, show ((n : ℤ) - 1 + 1).toNat = n by omega] at this
    exact this
  have hcnt' : ∀ c, w1.orders.count (.ord c) ≤ (w0.burgers ++ []).count c := by
    intro c
    rw [List.append_nil, hB]
    refine le_trans List.count_le_length (le_trans ?_ (hcnt c))
    unfold Reduced.length at hlen1; omega
  obtain ⟨P, S, b, hpre, hS, hfold, hlen, hdx⟩ :=
    mono_run w1.orders hF w0.orders w0.burgers [] .C (by simp) hcnt'
  rw [List.append_nil] at hfold hlen hdx
  have hWb : (window X (-(M : ℤ)) n).burgers = P ++ (S ++ w1.burgers) := by
    rw [← hBn, hW, reduce_concat]
    have : w0 = ⟨w0.orders, w0.burgers⟩ := rfl
    rw [this, hfold]; simp
  obtain ⟨R, hR⟩ := hpre
  have hRlen : R.length = S.length + w1.orders.length := by
    have := congrArg List.length hR; simp at this; omega
  have hDw : Dwalk X n = discW w1.toWord := by
    rw [Dwalk_eq_disSeg X n (fun k _ _ => hNF k), if_pos (by positivity)]; rfl
  have hdxR : dxs R = dxs S + (w1.orders.map odx).sum := by
    rw [← hR, dxs_append, dxs_append] at hdx; linarith
  refine ⟨R.length, (S ++ w1.burgers).length, S.length, ?_, hRlen, by simp, ?_, ?_, ?_⟩
  · rw [hDw, discW_red w1 hF, hWb, topsum_suffix, ← hB, ← hR, topsum_suffix, dxs_append, hdxR]
    ring
  · rw [← hB, ← hR, topsum_suffix, hdxR]
    have h1 := abs_dxs_rep hS
    have h2 := abs_sum_odx w1.orders
    have h3 : |dxs S| ≤ |dxs S + (w1.orders.map odx).sum| + |(w1.orders.map odx).sum| := by
      calc |dxs S| = |(dxs S + (w1.orders.map odx).sum) - (w1.orders.map odx).sum| := by ring_nf
        _ ≤ _ := abs_sub _ _
    rw [h1] at h3
    linarith
  · rw [← hB, ← hR]; simp
  · rw [hWb]; simp

/-! ## Balance of the stacks gives the bound on `𝒟_n` -/

/-- `T_0(ℓ)`: the net hamburger excess among the top `ℓ` burgers of `X(-∞,0)`. -/
def Tz (Y : Seq) (ℓ : ℕ) : ℤ := ∑ i ∈ Finset.range ℓ, (pastStackSeq Y 0 i).dx

/-- The conclusion of `ps_eq`. -/
def PS (Y : Seq) : Prop := ∀ (M i : ℕ)
    (h : i < (reduce (pre (M + 1) (ZL Y)).reverse).burgers.reverse.length),
    pastStackSeq Y 0 i = (reduce (pre (M + 1) (ZL Y)).reverse).burgers.reverse[i]

/-- Balance with slope `η` and offset `L`. -/
def Bal (Y : Seq) (η L : ℝ) : Prop := ∀ ℓ : ℕ, |(Tz Y ℓ : ℝ)| ≤ η * ℓ + L

lemma window_L0 (Y : Seq) (M : ℕ) :
    window Y (-(M : ℤ)) 0 = reduce (pre (M + 1) (ZL Y)).reverse := by
  rw [window, segL0]

lemma dxs_map_range (s : ℕ → Burger) (ℓ : ℕ) :
    dxs ((List.range ℓ).map s) = ∑ i ∈ Finset.range ℓ, (s i).dx := by
  rw [dxs, List.map_map]; exact VC.list_sum_range _ ℓ

lemma topsum_eq {Y : Seq} (hY : PS Y) (M ℓ : ℕ)
    (hℓ : ℓ ≤ (window Y (-(M : ℤ)) 0).burgers.length) :
    topsum (window Y (-(M : ℤ)) 0).burgers ℓ = Tz Y ℓ := by
  rw [window_L0] at hℓ ⊢
  unfold topsum Tz
  rw [← dxs_map_range, map_range_eq_take (pastStackSeq Y 0) _ (hY M) ℓ (by simpa using hℓ)]

lemma dxs_eq_count (l : List Burger) :
    dxs l = (l.count .H : ℤ) - l.count .C := by
  induction l with
  | nil => simp [dxs]
  | cons b l ih => rw [dxs_cons, ih]; cases b <;> simp [List.count_cons, Burger.dx] <;> ring

lemma many_of_bal {X : Seq} (hps : PS X) {η L : ℝ} (hη : η ≤ 1 / 2) (hL : 0 ≤ L)
    (hb : Bal X η L) (n : ℕ) (hgrow : ∀ i, ∃ M : ℕ, i < (window X (-(M : ℤ)) 0).burgers.length) :
    ∃ M : ℕ, ∀ c : Burger, n ≤ (window X (-(M : ℤ)) 0).burgers.count c := by
  set ℓ := 4 * n + ⌈4 * L⌉₊ with hℓ
  obtain ⟨M, hM⟩ := hgrow ℓ
  refine ⟨M, fun c => ?_⟩
  set B := (window X (-(M : ℤ)) 0).burgers
  set l := B.reverse.take ℓ with hl
  have hlen : l.length = ℓ := by simp [hl]; omega
  have hT := topsum_eq hps M ℓ hM.le
  have hbal := hb ℓ
  rw [← hT] at hbal
  unfold topsum at hbal
  rw [← hl, dxs_eq_count] at hbal
  have hsum := Frac.len_burgers l
  rw [hlen] at hsum
  have hsub : l.count c ≤ B.count c := by
    calc l.count c ≤ B.reverse.count c := (List.take_sublist _ _).count_le _
      _ = B.count c := List.count_reverse
  have hℓL : (4 : ℝ) * n + 4 * L ≤ ℓ := by
    rw [hℓ]; push_cast; linarith [Nat.le_ceil (4 * L)]
  have key : (n : ℝ) ≤ l.count c := by
    have h1 := abs_le.1 hbal
    have hs : ((l.count Burger.C : ℕ) : ℝ) + l.count Burger.H = ℓ := by exact_mod_cast hsum
    have hℓ0 : (0 : ℝ) ≤ ℓ := by positivity
    push_cast at h1
    cases c <;> nlinarith
  have : (n : ℝ) ≤ B.count c := key.trans (by exact_mod_cast hsub)
  exact_mod_cast this

/-- **The pathwise bound for L13′.** -/
theorem D_bound (X : Seq) (n : ℕ) {η L : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (hL : 0 ≤ L)
    (hNF : VC.NF X) (hps0 : PS X) (hpsn : PS (VC.shiftBy n X))
    (hgrow : ∀ i, ∃ M : ℕ, i < (window X (-(M : ℤ)) 0).burgers.length)
    (hb0 : Bal X η L) (hbn : Bal (VC.shiftBy n X) η L) :
    |(Dwalk X n : ℝ)| ≤ 7 * η * (window X 1 n).length + 4 * L := by
  obtain ⟨M, hM⟩ := many_of_bal hps0 hη hL hb0 n hgrow
  obtain ⟨ℓ₀, ℓ₁, s, hD, h0, h1, hs, hℓ0, hℓ1⟩ := D_split X n M hNF hM
  have hwin : window X (-(M : ℤ)) n = window (VC.shiftBy n X) (-((M + n : ℕ) : ℤ)) 0 := by
    rw [VC.window_shiftBy]; congr 1 <;> push_cast <;> ring
  have hT0 := topsum_eq hps0 M ℓ₀ hℓ0
  have hT1 : topsum (window X (-(M : ℤ)) n).burgers ℓ₁ = Tz (VC.shiftBy n X) ℓ₁ := by
    rw [hwin] at hℓ1 ⊢; exact topsum_eq hpsn (M + n) ℓ₁ hℓ1
  rw [hT0, hT1] at hD
  rw [hT0] at hs
  have hjk : (reduce (segment (Y X) 1 n)).orders.length +
      (reduce (segment (Y X) 1 n)).burgers.length = (window X 1 n).length := by
    have := Var.length_Y X 1 n; unfold Reduced.length at this; exact this
  set j := (reduce (segment (Y X) 1 n)).orders.length
  set k := (reduce (segment (Y X) 1 n)).burgers.length
  have b0 := hb0 ℓ₀
  have b1 := hbn ℓ₁
  have hsR : (s : ℝ) ≤ |(Tz X ℓ₀ : ℝ)| + j := by exact_mod_cast hs
  have hℓ0R : (ℓ₀ : ℝ) = s + j := by exact_mod_cast h0
  have hℓ1R : (ℓ₁ : ℝ) = s + k := by exact_mod_cast h1
  have hjkR : (j : ℝ) + k = (window X 1 n).length := by exact_mod_cast hjk
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hs0 : (0 : ℝ) ≤ s := by positivity
  -- `s ≤ 3 j + 2 L`
  have hs3 : (s : ℝ) ≤ 3 * j + 2 * L := by
    have : (s : ℝ) ≤ η * (s + j) + L + j := by rw [← hℓ0R]; linarith
    nlinarith
  have hDR : (Dwalk X n : ℝ) = (Tz (VC.shiftBy n X) ℓ₁ : ℝ) - (Tz X ℓ₀ : ℝ) := by
    exact_mod_cast hD
  rw [hDR]
  calc |(Tz (VC.shiftBy n X) ℓ₁ : ℝ) - (Tz X ℓ₀ : ℝ)|
      ≤ |(Tz (VC.shiftBy n X) ℓ₁ : ℝ)| + |(Tz X ℓ₀ : ℝ)| := abs_sub _ _
    _ ≤ (η * ℓ₁ + L) + (η * ℓ₀ + L) := add_le_add b1 b0
    _ ≤ 7 * η * (window X 1 n).length + 4 * L := by
        rw [hℓ0R, hℓ1R, ← hjkR]; nlinarith

/-! ## Almost sure ingredients -/

section prob

variable (p : unitInterval)

lemma ae_PS : ∀ᵐ X ∂(mu p), PS X := Frac.ps_eq p

lemma ae_PS_shift (n : ℕ) : ∀ᵐ X ∂(mu p), PS (VC.shiftBy n X) :=
  (VC.mp_shiftBy p n).quasiMeasurePreserving.ae (ae_PS p)

lemma ae_grow : ∀ᵐ X ∂(mu p), ∀ i, ∃ M : ℕ, i < (window X (-(M : ℤ)) 0).burgers.length := by
  filter_upwards [pastStack_limit p] with X hX
  intro i
  obtain ⟨m0, hm0⟩ := eventually_atBot.1 (hX 0 i)
  refine ⟨(-m0).toNat, ?_⟩
  have h := hm0 (-(((-m0).toNat : ℕ) : ℤ)) (by omega)
  have : i < (window X (-(((-m0).toNat : ℕ) : ℤ)) 0).burgers.reverse.length := by
    by_contra hc; push_neg at hc
    rw [List.getElem?_eq_none hc] at h; simp at h
  simpa using this

lemma Tz_eq (Y : Seq) (ℓ : ℕ) :
    (Tz Y ℓ : ℝ) = 2 * ((Finset.range ℓ).filter (fun i => pastStackSeq Y 0 i = .H)).card - ℓ := by
  unfold Tz
  have : ∀ i, ((pastStackSeq Y 0 i).dx : ℝ) =
      2 * (if pastStackSeq Y 0 i = .H then 1 else 0) - 1 := by
    intro i; cases pastStackSeq Y 0 i <;> simp [Burger.dx] <;> norm_num
  push_cast
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole]
  simp

lemma abs_Tz_le (Y : Seq) (ℓ : ℕ) : |(Tz Y ℓ : ℝ)| ≤ ℓ := by
  unfold Tz
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range ℓ, |((pastStackSeq Y 0 i).dx : ℝ)| = ∑ i ∈ Finset.range ℓ, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have := abs_dx (pastStackSeq Y 0 i); exact_mod_cast this
    _ = ℓ := by simp
    _ ≤ ℓ := le_rfl

/-- L7 gives balance with slope `η` eventually. -/
lemma ae_bal (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ X ∂(mu p), ∃ L₀ : ℕ, ∀ L : ℝ, (L₀ : ℝ) ≤ L → Bal X η L := by
  filter_upwards [Frac.stack_half p hE] with X hX
  have h2 : Tendsto (fun ℓ : ℕ => 2 * pastFracH X ℓ - 1) atTop (𝓝 0) := by
    have := (hX.const_mul 2).sub_const 1; norm_num at this; exact this
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1
    ((h2.eventually (Metric.ball_mem_nhds 0 hη)).and (eventually_gt_atTop 0))
  refine ⟨L₀, fun L hL ℓ => ?_⟩
  by_cases hℓ : L₀ ≤ ℓ
  · obtain ⟨h1, h2'⟩ := hL₀ ℓ hℓ
    have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast h2'
    rw [Real.dist_eq, sub_zero] at h1
    have e : (Tz X ℓ : ℝ) = (2 * pastFracH X ℓ - 1) * ℓ := by
      rw [Tz_eq, pastFracH]; field_simp
    rw [e, abs_mul, abs_of_pos hℓpos]
    have hL0 : (0 : ℝ) ≤ L := le_trans (by positivity) hL
    nlinarith
  · push_neg at hℓ
    have hT := abs_Tz_le X ℓ
    have : (ℓ : ℝ) ≤ L₀ := by exact_mod_cast hℓ.le
    have hηℓ : 0 ≤ η * ℓ := by positivity
    linarith

lemma aem_Tz (ℓ : ℕ) : AEMeasurable (fun X => (Tz X ℓ : ℝ)) (mu p) := by
  have hm : ∀ M : ℕ, Measurable (fun X : Seq => (topsum (window X (-(M : ℤ)) 0).burgers ℓ : ℝ)) :=
    fun M => Var.measurable_segN id Var.measurable_coord _ _
      (fun w => (topsum (reduce w).burgers ℓ : ℝ))
  refine aemeasurable_of_tendsto_metrizable_ae' (fun M => (hm M).aemeasurable) ?_
  filter_upwards [ae_PS p, ae_grow p] with X hps hg
  obtain ⟨M0, hM0⟩ := hg ℓ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop M0] with M hM
  have hmono : (window X (-(M0 : ℤ)) 0).burgers.length ≤ (window X (-(M : ℤ)) 0).burgers.length := by
    rw [window_L0, window_L0]; exact Frac.burgers_mono_pre _ (by omega)
  rw [topsum_eq hps M ℓ (by omega)]

end prob

/-! ## Measurable bad events -/

section bad

variable (p : unitInterval)

/-- A measurable version of `Tz · ℓ`. -/
def Tm (ℓ : ℕ) : Seq → ℝ := (aem_Tz p ℓ).mk _

lemma ae_Tm : ∀ᵐ X ∂(mu p), ∀ ℓ, Tm p ℓ X = Tz X ℓ :=
  ae_all_iff.2 fun ℓ => ((aem_Tz p ℓ).ae_eq_mk).symm

lemma meas_Tm (ℓ : ℕ) : Measurable (Tm p ℓ) := (aem_Tz p ℓ).measurable_mk

/-- The event that the balance fails. -/
def Bad (η : ℝ) (L : ℕ) : Set Seq := {X | ∃ ℓ : ℕ, η * ℓ + L < |Tm p ℓ X|}

lemma meas_Bad (η : ℝ) (L : ℕ) : MeasurableSet (Bad p η L) := by
  have : Bad p η L = ⋃ ℓ : ℕ, {X | η * ℓ + L < |Tm p ℓ X|} := by ext; simp [Bad]
  rw [this]
  exact MeasurableSet.iUnion fun ℓ => measurableSet_lt measurable_const (meas_Tm p ℓ).abs

lemma bal_of_not_bad {X : Seq} {η : ℝ} {L : ℕ} (hT : ∀ ℓ, Tm p ℓ X = Tz X ℓ)
    (h : X ∉ Bad p η L) : Bal X η L := fun ℓ => by
  by_contra hc; push_neg at hc
  exact h ⟨ℓ, by rw [hT]; exact hc⟩

lemma tendsto_Bad (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun L : ℕ => (mu p).real (Bad p η L)) atTop (𝓝 0) := by
  have hanti : Antitone (fun L : ℕ => Bad p η L) := by
    intro L L' h X hX
    obtain ⟨ℓ, hℓ⟩ := hX
    exact ⟨ℓ, by have : (L : ℝ) ≤ L' := by exact_mod_cast h
                 linarith⟩
  have h0 : mu p (⋂ L : ℕ, Bad p η L) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_bal p hE hη, ae_Tm p] with X hb hT
    obtain ⟨L₀, hL₀⟩ := hb
    intro hX
    simp only [Set.mem_iInter] at hX
    obtain ⟨ℓ, hℓ⟩ := hX L₀
    have := hL₀ L₀ le_rfl ℓ
    rw [hT] at hℓ; linarith
  have := tendsto_measure_iInter_atTop (μ := mu p) (fun L => (meas_Bad p η L).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [h0] at this
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  refine h2.congr fun L => ?_
  simp [Function.comp, measureReal_def]

end bad

/-! ## The tail of `|X(1,n)|²` -/

/-- The majorant series. -/
def gW (C₁ C₂ : ℝ) (k : ℕ) : ℝ := C₁ * ((k : ℝ) + 1) ^ 2 * Real.exp (-C₂ * k)

lemma gW_nonneg {C₁ C₂ : ℝ} (h1 : 0 ≤ C₁) (k : ℕ) : 0 ≤ gW C₁ C₂ k := by
  unfold gW; positivity

lemma summable_gW (C₁ : ℝ) {C₂ : ℝ} (hC₂ : 0 < C₂) : Summable (gW C₁ C₂) := by
  have h := ((Real.summable_pow_mul_exp_neg_nat_mul 2 hC₂).add
    ((Real.summable_pow_mul_exp_neg_nat_mul 1 hC₂).mul_left 2)).add
    (Real.summable_pow_mul_exp_neg_nat_mul 0 hC₂)
  refine (h.mul_left C₁).congr fun k => ?_
  simp only [gW, pow_zero, pow_one, one_mul]
  ring

lemma window_len_le (X : Seq) (n : ℕ) : (window X 1 n).length ≤ n := by
  have := reduce_length_le (segment X 1 n)
  rw [segment_length, show ((n : ℤ) - 1 + 1).toNat = n by omega] at this
  exact this

lemma meas_W (n : ℕ) : Measurable fun X : Seq => ((window X 1 n).length : ℝ) :=
  (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (Var.measurable_window_length 1 n)

lemma tail_pointwise (n A : ℕ) (hn : 1 ≤ n) (hA : 1 ≤ A) (w : ℝ) (hw0 : 0 ≤ w) (hwn : w ≤ n) :
    (if (A : ℝ) * Real.sqrt n < w then w ^ 2 else 0) ≤
      ∑ k ∈ Finset.Ico A (n + 1), (n : ℝ) * ((k : ℝ) + 1) ^ 2 *
        (if (k : ℝ) * Real.sqrt n < w then 1 else 0) := by
  split_ifs with h
  · have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    set x := w / Real.sqrt n with hx
    have hxA : (A : ℝ) < x := by rw [hx, lt_div_iff₀ hsq]; linarith
    have hx0 : 0 ≤ x := by positivity
    set k := ⌈x⌉₊ - 1 with hk
    have hc1 : x ≤ ⌈x⌉₊ := Nat.le_ceil x
    have hc2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
    have hcA : A + 1 ≤ ⌈x⌉₊ := by
      have : (A : ℝ) < ⌈x⌉₊ := lt_of_lt_of_le hxA hc1
      exact_mod_cast this
    have hkA : A ≤ k := by omega
    have hxn : x ≤ n := by
      rw [hx, div_le_iff₀ hsq]
      calc w ≤ n := hwn
        _ ≤ n * Real.sqrt n := by
          have : (1 : ℝ) ≤ Real.sqrt n := by
            rw [Real.one_le_sqrt]; exact_mod_cast hn
          nlinarith
    have hcn : ⌈x⌉₊ ≤ n := Nat.ceil_le.2 hxn
    have hkn : k < n + 1 := by omega
    have hkx : (k : ℝ) + 1 = ⌈x⌉₊ := by
      rw [hk]; have : 1 ≤ ⌈x⌉₊ := by omega
      push_cast [Nat.cast_sub this]; ring
    have hlt : (k : ℝ) * Real.sqrt n < w := by
      have : (k : ℝ) < x := by linarith
      rw [hx, lt_div_iff₀ hsq] at this; exact this
    have hle : w ^ 2 ≤ (n : ℝ) * ((k : ℝ) + 1) ^ 2 := by
      have h1 : w ≤ ((k : ℝ) + 1) * Real.sqrt n := by
        rw [hkx]; have := hc1; rw [hx, div_le_iff₀ hsq] at this; exact this
      have h2 : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt (by positivity)
      calc w ^ 2 ≤ (((k : ℝ) + 1) * Real.sqrt n) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, h2]; ring
    refine le_trans ?_ (Finset.single_le_sum (f := fun k : ℕ => (n : ℝ) * ((k : ℝ) + 1) ^ 2 *
      (if (k : ℝ) * Real.sqrt n < w then 1 else 0)) (fun i _ => by positivity)
      (Finset.mem_Ico.2 ⟨hkA, hkn⟩))
    simp only [if_pos hlt, mul_one]; exact hle
  · exact Finset.sum_nonneg fun i _ => by positivity

lemma tail_int {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hwl : ∀ a : ℝ, 0 < a → ∀ n : ℕ, 1 ≤ n →
      mu p {X | ∃ i ∈ Finset.Icc 1 n, a * Real.sqrt n < ((window X 1 i).length : ℝ)} ≤
        ENNReal.ofReal (C₁ * Real.exp (-C₂ * a)))
    (n A : ℕ) (hn : 1 ≤ n) (hA : 1 ≤ A) :
    ∫ X, (if (A : ℝ) * Real.sqrt n < ((window X 1 n).length : ℝ) then
        ((window X 1 n).length : ℝ) ^ 2 else 0) ∂(mu p) ≤
      n * ∑' k, gW C₁ C₂ (k + A) := by
  set W : Seq → ℝ := fun X => ((window X 1 n).length : ℝ) with hW
  have hWm : Measurable W := meas_W n
  have hev : ∀ k : ℕ, MeasurableSet {X | (k : ℝ) * Real.sqrt n < W X} :=
    fun k => measurableSet_lt measurable_const hWm
  have hint : ∀ k : ℕ, Integrable (fun X => (n : ℝ) * ((k : ℝ) + 1) ^ 2 *
      (if (k : ℝ) * Real.sqrt n < W X then 1 else 0)) (mu p) := by
    intro k
    refine Integrable.const_mul ?_ _
    have : (fun X => (if (k : ℝ) * Real.sqrt n < W X then (1 : ℝ) else 0)) =
        {X | (k : ℝ) * Real.sqrt n < W X}.indicator 1 := by
      funext X; simp [Set.indicator]
    rw [this]; exact (integrable_const 1).indicator (hev k)
  have hprob : ∀ k : ℕ, A ≤ k → (mu p).real {X | (k : ℝ) * Real.sqrt n < W X} ≤
      C₁ * Real.exp (-C₂ * k) := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have h1 := hwl k hk0 n hn
    have hsub : {X | (k : ℝ) * Real.sqrt n < W X} ⊆
        {X | ∃ i ∈ Finset.Icc 1 n, (k : ℝ) * Real.sqrt n < ((window X 1 i).length : ℝ)} :=
      fun X hX => ⟨n, Finset.mem_Icc.2 ⟨hn, le_rfl⟩, hX⟩
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans h1)
  calc ∫ X, (if (A : ℝ) * Real.sqrt n < W X then W X ^ 2 else 0) ∂(mu p)
      ≤ ∫ X, ∑ k ∈ Finset.Ico A (n + 1), (n : ℝ) * ((k : ℝ) + 1) ^ 2 *
          (if (k : ℝ) * Real.sqrt n < W X then 1 else 0) ∂(mu p) := by
        apply integral_mono_of_nonneg
        · exact Eventually.of_forall fun X => by dsimp only; split_ifs <;> positivity
        · exact integrable_finsetSum _ fun k _ => hint k
        · exact Eventually.of_forall fun X => tail_pointwise n A hn hA (W X) (by positivity)
            (by simp only [hW]; exact_mod_cast window_len_le X n)
    _ = ∑ k ∈ Finset.Ico A (n + 1), (n : ℝ) * ((k : ℝ) + 1) ^ 2 *
          (mu p).real {X | (k : ℝ) * Real.sqrt n < W X} := by
        rw [integral_finsetSum _ fun k _ => hint k]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul]
        congr 1
        have : (fun X => (if (k : ℝ) * Real.sqrt n < W X then (1 : ℝ) else 0)) =
            {X | (k : ℝ) * Real.sqrt n < W X}.indicator 1 := by
          funext X; simp [Set.indicator]
        rw [this, integral_indicator_one (hev k)]
    _ ≤ ∑ k ∈ Finset.Ico A (n + 1), (n : ℝ) * gW C₁ C₂ k := by
        refine Finset.sum_le_sum fun k hk => ?_
        have := hprob k (Finset.mem_Ico.1 hk).1
        unfold gW
        calc (n : ℝ) * ((k : ℝ) + 1) ^ 2 * (mu p).real {X | (k : ℝ) * Real.sqrt n < W X}
            ≤ (n : ℝ) * ((k : ℝ) + 1) ^ 2 * (C₁ * Real.exp (-C₂ * k)) := by gcongr
          _ = _ := by ring
    _ = n * ∑ k ∈ Finset.range (n + 1 - A), gW C₁ C₂ (k + A) := by
        rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
        congr 1; refine Finset.sum_congr rfl fun k _ => by rw [add_comm]
    _ ≤ n * ∑' k, gW C₁ C₂ (k + A) := by
        gcongr
        exact ((summable_nat_add_iff A).2 (summable_gW C₁ hC₂)).sum_le_tsum _
          (fun k _ => gW_nonneg hC₁.le _)

/-! ## L13′ -/

section L13

variable (p : unitInterval)

lemma meas_D (n : ℕ) : Measurable fun X : Seq => (Dwalk X n : ℝ) := by
  have : (fun X : Seq => (Dwalk X n : ℝ)) = fun X => (VC.dsum X 1 n : ℝ) := by
    funext X; rw [VC.Dwalk_eq_dsum]
  rw [this]; exact VC.measurable_dsumR 1 n

lemma abs_D_le (n : ℕ) (X : Seq) : |(Dwalk X n : ℝ)| ≤ n := by
  rw [VC.Dwalk_eq_dsum]; exact VC.abs_dsum_le_R X 1 n

lemma varD_eq_int (n : ℕ) : varD p n = ∫ X, (Dwalk X n : ℝ) ^ 2 ∂(mu p) := by
  have hm : MemLp (fun X => (Dwalk X n : ℝ)) 2 (mu p) :=
    MemLp.of_bound (meas_D n).aestronglyMeasurable n
      (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact abs_D_le n X)
  unfold varD
  rw [show ((n : ℕ) : ℤ) = (n : ℤ) from rfl, variance_eq_sub hm, IS.integral_Dwalk p n]
  simp [Pi.pow_apply]

lemma var_bound (C₁ C₂ : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hwl : ∀ a : ℝ, 0 < a → ∀ n : ℕ, 1 ≤ n →
      mu p {X | ∃ i ∈ Finset.Icc 1 n, a * Real.sqrt n < ((window X 1 i).length : ℝ)} ≤
        ENNReal.ofReal (C₁ * Real.exp (-C₂ * a)))
    (n A : ℕ) (hn : 1 ≤ n) (hA : 1 ≤ A) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (L : ℕ) :
    varD p n ≤ (7 * η * A * Real.sqrt n + 4 * L) ^ 2 + n * ∑' k, gW C₁ C₂ (k + A) +
      2 * A ^ 2 * n * (mu p).real (Bad p η L) := by
  set W : Seq → ℝ := fun X => ((window X 1 n).length : ℝ) with hW
  set c0 := (7 * η * A * Real.sqrt n + 4 * L) ^ 2 with hc0
  set f2 : Seq → ℝ := fun X => if (A : ℝ) * Real.sqrt n < W X then W X ^ 2 else 0 with hf2
  set f3 : Seq → ℝ := fun X => (A : ℝ) ^ 2 * n *
    ((Bad p η L).indicator 1 X + (Bad p η L).indicator 1 (VC.shiftBy n X)) with hf3
  have hmB := meas_Bad p η L
  have hmS : Measurable (VC.shiftBy (n : ℤ)) := (VC.mp_shiftBy p n).measurable
  have hi2 : Integrable f2 (mu p) := by
    refine Integrable.of_bound (C := (n : ℝ) ^ 2) ?_ (Eventually.of_forall fun X => ?_)
    · exact (Measurable.ite (measurableSet_lt measurable_const (meas_W n)) ((meas_W n).pow_const 2)
        measurable_const).aestronglyMeasurable
    · simp only [hf2, Real.norm_eq_abs]
      split_ifs
      · rw [abs_of_nonneg (by positivity)]
        have : W X ≤ n := by simp only [hW]; exact_mod_cast window_len_le X n
        have : 0 ≤ W X := by positivity
        nlinarith
      · simp
  have hiB1 : Integrable ((Bad p η L).indicator (1 : Seq → ℝ)) (mu p) :=
    (integrable_const 1).indicator hmB
  have hiB2 : Integrable (fun X => (Bad p η L).indicator (1 : Seq → ℝ) (VC.shiftBy n X)) (mu p) := by
    have : (fun X => (Bad p η L).indicator (1 : Seq → ℝ) (VC.shiftBy n X)) =
        (VC.shiftBy n ⁻¹' Bad p η L).indicator 1 := by
      funext X; by_cases h : VC.shiftBy n X ∈ Bad p η L <;> simp [Set.indicator, h]
    rw [this]; exact (integrable_const 1).indicator (hmS hmB)
  have hi3 : Integrable f3 (mu p) := (hiB1.add hiB2).const_mul _
  have hpt : ∀ᵐ X ∂(mu p), (Dwalk X n : ℝ) ^ 2 ≤ c0 + f2 X + f3 X := by
    filter_upwards [VC.ae_NF p, ae_PS p, ae_PS_shift p n, ae_grow p, ae_Tm p,
      (VC.mp_shiftBy p n).quasiMeasurePreserving.ae (ae_Tm p)] with X hNF hps hpsn hg hT hTn
    have hDW : |(Dwalk X n : ℝ)| ≤ W X := by
      rw [Dwalk_eq_disSeg X n (fun k _ _ => hNF k), if_pos (by positivity)]
      have := Var.abs_disSeg_le X 1 n
      simp only [hW]
      rw [← Int.cast_abs]; exact_mod_cast this
    have hW0 : 0 ≤ W X := by positivity
    have hsq : (Dwalk X n : ℝ) ^ 2 ≤ W X ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hDW 2
    have hc0' : 0 ≤ c0 := by positivity
    have hf3' : 0 ≤ f3 X := by
      simp only [hf3]; apply mul_nonneg (by positivity)
      apply add_nonneg <;> exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hbig : (A : ℝ) * Real.sqrt n < W X
    · have : f2 X = W X ^ 2 := by simp only [hf2, if_pos hbig]
      linarith
    · have hf20 : f2 X = 0 := by simp only [hf2, if_neg hbig]
      push_neg at hbig
      have hsqn : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
      by_cases hgood : X ∉ Bad p η L ∧ VC.shiftBy n X ∉ Bad p η L
      · have hb0 := bal_of_not_bad p hT hgood.1
        have hbn := bal_of_not_bad p hTn hgood.2
        have hD := D_bound X n hη0 hη (by positivity) hNF hps hpsn hg hb0 hbn
        have h1 : |(Dwalk X n : ℝ)| ≤ 7 * η * A * Real.sqrt n + 4 * L := by
          refine hD.trans ?_
          have : 7 * η * W X ≤ 7 * η * (A * Real.sqrt n) := by gcongr
          linarith
        have : (Dwalk X n : ℝ) ^ 2 ≤ c0 := by
          rw [hc0, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        linarith
      · have hind : 1 ≤ (Bad p η L).indicator (1 : Seq → ℝ) X +
            (Bad p η L).indicator (1 : Seq → ℝ) (VC.shiftBy n X) := by
          rw [not_and_or, not_not, not_not] at hgood
          rcases hgood with h | h
          · rw [Set.indicator_of_mem h]
            have := Set.indicator_nonneg (fun _ _ => zero_le_one) (s := Bad p η L)
              (f := (1 : Seq → ℝ)) (VC.shiftBy n X)
            simp only [Pi.one_apply]; linarith
          · rw [Set.indicator_of_mem h (f := (1 : Seq → ℝ))]
            have := Set.indicator_nonneg (fun _ _ => zero_le_one) (s := Bad p η L)
              (f := (1 : Seq → ℝ)) X
            simp only [Pi.one_apply]; linarith
        have hW2 : W X ^ 2 ≤ (A : ℝ) ^ 2 * n := by
          calc W X ^ 2 ≤ ((A : ℝ) * Real.sqrt n) ^ 2 := pow_le_pow_left₀ hW0 hbig 2
            _ = _ := by rw [mul_pow, hsqn]
        have : (A : ℝ) ^ 2 * n ≤ f3 X := by
          simp only [hf3]
          have h0 : (0 : ℝ) ≤ (A : ℝ) ^ 2 * n := by positivity
          nlinarith
        linarith
  rw [varD_eq_int]
  have hDi : Integrable (fun X => (Dwalk X n : ℝ) ^ 2) (mu p) := by
    refine Integrable.of_bound (C := (n : ℝ) ^ 2) ((meas_D n).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_D_le n X) 2
  calc ∫ X, (Dwalk X n : ℝ) ^ 2 ∂(mu p) ≤ ∫ X, (c0 + f2 X + f3 X) ∂(mu p) :=
        integral_mono_ae hDi (((integrable_const c0).add hi2).add hi3) hpt
    _ = c0 + ∫ X, f2 X ∂(mu p) + ∫ X, f3 X ∂(mu p) := by
        rw [integral_add (f := fun X => c0 + f2 X) (g := f3) ((integrable_const c0).add hi2) hi3,
          integral_add (f := fun _ => c0) (g := f2) (integrable_const c0) hi2]
        simp
    _ ≤ c0 + n * ∑' k, gW C₁ C₂ (k + A) + 2 * A ^ 2 * n * (mu p).real (Bad p η L) := by
        have h2 := tail_int hC₁ hC₂ hwl n A hn hA
        have h3 : ∫ X, f3 X ∂(mu p) = 2 * A ^ 2 * n * (mu p).real (Bad p η L) := by
          simp only [hf3]
          rw [integral_const_mul, integral_add hiB1 hiB2, integral_indicator_one hmB]
          have : ∫ X, (Bad p η L).indicator (1 : Seq → ℝ) (VC.shiftBy n X) ∂(mu p) =
              (mu p).real (Bad p η L) := by
            have e : (fun X => (Bad p η L).indicator (1 : Seq → ℝ) (VC.shiftBy n X)) =
                (VC.shiftBy n ⁻¹' Bad p η L).indicator 1 := by
              funext X; by_cases h : VC.shiftBy n X ∈ Bad p η L <;> simp [Set.indicator, h]
            rw [e, integral_indicator_one (hmS hmB), measureReal_def, measureReal_def,
              (VC.mp_shiftBy p n).measure_preimage hmB.nullMeasurableSet]
          rw [this]; ring
        rw [h3]; linarith

/-- **L13′.** If `E|E| < ∞` then `Var[𝒟_n] = o(n)`. -/
theorem var_o_of_expE (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    (fun n : ℕ => varD p n) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hwl⟩ := wordlength p
  rw [isLittleO_iff]
  intro ε hε
  -- choose `A`
  have htail := _root_.tendsto_sum_nat_add (gW C₁ C₂)
  obtain ⟨A0, hA0⟩ := eventually_atTop.1 (htail.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by
    positivity)))
  set A := max A0 1 with hAdef
  have hA1 : 1 ≤ A := le_max_right _ _
  have hAt : ∑' k, gW C₁ C₂ (k + A) < ε / 4 := hA0 A (le_max_left _ _)
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA1
  -- choose `η`
  set s := Real.sqrt ε with hs
  have hspos : 0 < s := Real.sqrt_pos.2 hε
  set η := min (1 / 2) (s / (28 * A)) with hηdef
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη12 : η ≤ 1 / 2 := min_le_left _ _
  have hηA : 7 * η * A ≤ s / 4 := by
    have : η ≤ s / (28 * A) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  -- choose `L`
  obtain ⟨L, hL⟩ := eventually_atTop.1 ((tendsto_Bad p hE hη0).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / (8 * A ^ 2) by positivity)))
  have hLb := hL L le_rfl
  -- choose `n`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (16 * L / s) ^ 2 < N := exists_nat_gt _
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : (16 * L / s) ^ 2 < n := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left _ _) hn)
  have hvb := var_bound p C₁ C₂ hC₁ hC₂ hwl n A hn1 hA1 hη0.le hη12 L
  have hsqn : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
  have hsqpos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hL4 : 4 * (L : ℝ) ≤ s / 4 * Real.sqrt n := by
    have h1 : 16 * L / s < Real.sqrt n := by
      have h0 : 0 ≤ 16 * (L : ℝ) / s := by positivity
      calc 16 * (L : ℝ) / s = Real.sqrt ((16 * L / s) ^ 2) := (Real.sqrt_sq h0).symm
        _ < Real.sqrt n := Real.sqrt_lt_sqrt (by positivity) hnN
    rw [div_lt_iff₀ hspos] at h1; nlinarith
  have hfirst : (7 * η * A * Real.sqrt n + 4 * L) ^ 2 ≤ ε / 4 * n := by
    have h1 : 7 * η * A * Real.sqrt n + 4 * L ≤ s / 2 * Real.sqrt n := by
      have : 7 * η * A * Real.sqrt n ≤ s / 4 * Real.sqrt n := by gcongr
      linarith
    have h0 : 0 ≤ 7 * η * A * Real.sqrt n + 4 * L := by positivity
    calc (7 * η * A * Real.sqrt n + 4 * L) ^ 2 ≤ (s / 2 * Real.sqrt n) ^ 2 :=
          pow_le_pow_left₀ h0 h1 2
      _ = s ^ 2 / 4 * n := by rw [mul_pow, hsqn]; ring
      _ = ε / 4 * n := by rw [hs, Real.sq_sqrt hε.le]
  have hthird : 2 * A ^ 2 * n * (mu p).real (Bad p η L) ≤ ε / 4 * n := by
    have : 2 * (A : ℝ) ^ 2 * (mu p).real (Bad p η L) ≤ ε / 4 := by
      have h := hLb.le
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith
    have hn0 : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have hsecond : (n : ℝ) * ∑' k, gW C₁ C₂ (k + A) ≤ ε / 4 * n := by
    have hn0 : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have hv0 : 0 ≤ varD p n := variance_nonneg _ _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hv0, abs_of_nonneg (by positivity)]
  nlinarith

end L13

end Frac2

/-! ## The assembled statements (verbatim) -/

/-- `E|E| < ∞` gives `Var 𝒟_n = o(n)` (L13′) and the tail condition (L16′). -/
theorem Frac2.expE_var_tail (p : unitInterval)
    (h : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    (fun n : ℕ => varD p n) =o[atTop] (fun n : ℕ => (n : ℝ)) ∧
      Tendsto (tailD p) atTop (𝓝 0) :=
  ⟨Frac2.var_o_of_expE p h, Sheffield.Proved.distightness' p (Frac2.var_o_of_expE p h)⟩

/-- **L15** (implicit in the proof of T1, l.750): `E|E| < ∞` implies `p ≥ 1/2`. -/
theorem _root_.Sheffield.half_le_of_expE_finite (p : unitInterval)
    (h : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) : 1 / 2 ≤ (p : ℝ) := by
  obtain ⟨h1, h2⟩ := Frac2.expE_var_tail p h
  exact (Sheffield.chivalue p h1 h2).2.2

/-- At `p = 0`, `E|E| = ∞` (a corollary of L15). -/
theorem Frac2.expE_eq_top_of_p_zero (p : unitInterval) (hp0 : (p : ℝ) = 0) :
    ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) = ∞ := by
  by_contra h
  have := half_le_of_expE_finite p (lt_top_iff_ne_top.2 h)
  rw [hp0] at this; norm_num at this

/-- **L7** (`l.stackfraction`, l.551). If `E|E| < ∞`, then a.s. the fraction of `H` among the top
`n` elements of `X(-∞,0)` tends to `1/2`. Also, the fractions of `c`, `h`, `F` among the leftmost
`n` elements of `X(1,∞)` tend a.s. to deterministic constants `a`, `b`, `f` with `a = b`. These
are all positive if `p < 1`. If `p = 1` there are only `F` symbols, so `a = b = 0` and `f = 1`.
If `E|E| = ∞`, then a.s. the fraction of `F` among the leftmost `n` elements of `X(1,∞)` tends to
`0`. -/
theorem _root_.Sheffield.stackfraction (p : unitInterval) :
    (∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞ →
      (∀ᵐ X ∂(mu p), Tendsto (pastFracH X) atTop (𝓝 (1 / 2))) ∧
      ∃ a b f : ℝ, a = b ∧
        (∀ᵐ X ∂(mu p), Tendsto (queueFrac X (.ord .C)) atTop (𝓝 a) ∧
          Tendsto (queueFrac X (.ord .H)) atTop (𝓝 b) ∧
          Tendsto (queueFrac X .flex) atTop (𝓝 f)) ∧
        ((p : ℝ) < 1 → 0 < a ∧ 0 < b ∧ 0 < f) ∧
        ((p : ℝ) = 1 → a = 0 ∧ b = 0 ∧ f = 1)) ∧
    (∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) = ∞ →
      ∀ᵐ X ∂(mu p), Tendsto (queueFrac X .flex) atTop (𝓝 0)) :=
  stackfraction_aux p (Frac2.expE_eq_top_of_p_zero p)

/-- **L13** (`l.chinot2zerovariance`, l.697): if `χ ≠ 2` then `Var[𝒟_n] = o(n)`. -/
theorem _root_.Sheffield.chinot2zerovariance (p : unitInterval) (h : chi p ≠ 2) :
    (fun n : ℕ => varD p n) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hlt : chi p < 2 := lt_of_le_of_ne (Sheffield.chi_mem_Icc p).2.2 h
  exact Frac2.var_o_of_expE p (Sheffield.expEfinite p hlt).1

/-- **L2** (`l.chigives`, l.412): if `χ ≠ 2` then `Var[𝒟_n] = o(n)` and
`E[|𝒟(-n,-1)| 1_{J>n}] → 0`. -/
theorem _root_.Sheffield.chigives (p : unitInterval) (h : chi p ≠ 2) :
    (fun n : ℕ => varD p n) =o[atTop] (fun n : ℕ => (n : ℝ)) ∧
      Tendsto (tailD p) atTop (𝓝 0) :=
  ⟨chinot2zerovariance p h, Sheffield.Proved.distightness' p (chinot2zerovariance p h)⟩

/-- **L1** (`l.pchivariance`, l.366). If `p ≤ 1/2` then `χ = 2` and `n⁻¹ Var[𝒟_n] → 1 - 2p`. If
`p ≥ 1/2` then `χ = 1/p` and `n⁻¹ Var[𝒟_n] → 0`. -/
theorem _root_.Sheffield.pchivariance (p : unitInterval) :
    ((p : ℝ) ≤ 1 / 2 → chi p = 2 ∧
        Tendsto (fun n : ℕ => varD p n / n) atTop (𝓝 (1 - 2 * p))) ∧
      (1 / 2 ≤ (p : ℝ) → chi p = 1 / p ∧
        Tendsto (fun n : ℕ => varD p n / n) atTop (𝓝 0)) := by
  by_cases hχ : chi p = 2
  · obtain ⟨hp, ho⟩ := Sheffield.p12 p hχ
    have ht : Tendsto (fun n : ℕ => varD p n / n) atTop (𝓝 (1 - 2 * p)) := by
      have h0 := ho.tendsto_div_nhds_zero
      have h1 := h0.add_const (1 - 2 * (p : ℝ))
      rw [zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp; ring
    refine ⟨fun _ => ⟨hχ, ht⟩, fun hp' => ?_⟩
    have hp2 : (p : ℝ) = 1 / 2 := le_antisymm hp hp'
    refine ⟨by rw [hχ, hp2]; norm_num, ?_⟩
    have : (1 : ℝ) - 2 * p = 0 := by rw [hp2]; norm_num
    rwa [this] at ht
  · obtain ⟨hvar, htail⟩ := chigives p hχ
    obtain ⟨-, hχp, hp⟩ := Sheffield.chivalue p hvar htail
    have ht : Tendsto (fun n : ℕ => varD p n / n) atTop (𝓝 0) := hvar.tendsto_div_nhds_zero
    refine ⟨fun hp' => ?_, fun _ => ⟨hχp, ht⟩⟩
    exfalso
    have hp2 : (p : ℝ) = 1 / 2 := le_antisymm hp' hp
    exact hχ (by rw [hχp, hp2]; norm_num)

end Sheffield.Proved
