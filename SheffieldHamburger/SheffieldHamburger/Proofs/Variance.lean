/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Proofs.Reduction

/-!
# Section 3.1: the variance calculation (V2-V4) and `J < ∞`

Proofs of `Jtime_finite_ae`, `chi_mem_Icc`, `chi_eq_two_iff`, `integral_disSeg_J` and
`tailD_tendsto_of_chi_eq_two`.

Strategy.
* The walk `S_n = 𝒞(-n,-1) = Σ_{k<n} \cou(X(-k-1))` is a simple random walk. Its increment
  `ξ_n = \cou(X(-n-1))` is independent of `X(-1), …, X(-n)` and has mean `0` (`integral_mul_xi`).
* Recurrence (`Jtime_finite_ae`) by gambler's ruin: for the walk stopped on leaving `(-N, 1)`,
  `E[M_n] = 0` and `E[M_n²] = Σ_{k<n} P(not yet stopped at k)`, which gives the bound
  `P(S never reaches 1) ≤ N²/(n+1) + 1/(N+1)`.
* V2: the stopped walk `S_{J∧n} ≤ 1` has mean `0`; Fatou gives `E[2 - S_J] ≤ 2`, and
  `|X(-J,-1)| = 2 - S_J` (proved here directly).
* V3: `0 = E[S_{J∧n}] = tailC n + E[S_J 1_{J ≤ n}]` and dominated convergence.
* V4: `|𝒟(a,b)| ≤ |X(a,b)|` (the burgers of `Y(a,b)` and `X(a,b)` agree), and the H/C swap.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield.Proved.Var
open Sheffield Sheffield.Proved

/-! ## Net counts of reduced words -/

/-- Weighted sums (copied from `Words.lean`). -/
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

lemma sumW_step (f : Sym → ℤ)
    (hf : ∀ (o : Demand) (b : Burger), o.fills b = true → f (.burger b) + f o.toSym = 0)
    (r : Reduced) (x : Sym) :
    sumW f (r.step x).toWord = sumW f r.toWord + f x := by
  cases x with
  | burger b =>
    simp only [Reduced.step]
    rw [sumW_toWord, sumW_toWord]
    simp
    ring
  | order b =>
    exact sumW_fill f r (.ord b) (fun c hc => hf (.ord b) c hc)
  | flex =>
    exact sumW_fill f r .flex (fun c hc => hf .flex c hc)

lemma cntW_reduce (w : List Sym) : cntW (reduce w).toWord = cntW w := by
  have hf : ∀ (o : Demand) (b : Burger), o.fills b = true →
      Sym.cnt (.burger b) + Sym.cnt o.toSym = 0 := by
    intro o b _; cases o <;> simp [Sym.cnt, Demand.toSym]
  induction w using List.reverseRecOn with
  | nil => simp [reduce, Reduced.empty, Reduced.toWord, cntW]
  | append_singleton w x ih =>
    have := sumW_step Sym.cnt hf (reduce w) x
    rw [reduce_snoc]
    simp only [sumW] at this
    simp only [cntW] at ih ⊢
    rw [this, ih]
    simp

lemma cnt_toWord (r : Reduced) :
    cntW r.toWord = (r.burgers.length : ℤ) - r.orders.length := by
  have h1 : ∀ l : List Demand, ((l.map Demand.toSym).map Sym.cnt).sum = -(l.length : ℤ) := by
    intro l
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, ih]
      cases d <;> simp [Sym.cnt, Demand.toSym]
  have h2 : ∀ l : List Burger, ((l.map Sym.burger).map Sym.cnt).sum = (l.length : ℤ) := by
    intro l
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, ih]
      simp [Sym.cnt]; ring
  simp only [cntW, Reduced.toWord, List.map_append, List.sum_append, h1, h2]
  ring

lemma length_eq (r : Reduced) : r.length = r.orders.length + r.burgers.length := rfl

lemma abs_discW_le (w : List Sym) : |discW w| ≤ w.length := by
  induction w with
  | nil => simp [discW]
  | cons s w ih =>
    have hs : |s.disc| ≤ 1 := by
      rcases s with (_ | _) | (_ | _) | _ <;> simp [Sym.disc]
    simp only [discW, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    push_cast
    exact (abs_add_le _ _).trans (by linarith)

lemma abs_discW_toWord_le (r : Reduced) : |discW r.toWord| ≤ r.length := by
  have := abs_discW_le r.toWord
  have e : r.toWord.length = r.length := by simp [Reduced.toWord, Reduced.length]
  rw [e] at this
  exact this

/-! ## Burger lists under reduction -/

/-- The effect of an order on the burger list. -/
def fillB (P : Burger → Bool) (l : List Burger) : List Burger :=
  match extractLast P l with
  | some (_, l') => l'
  | none => l

/-- The effect of a symbol on the burger list. -/
def stepB (l : List Burger) : Sym → List Burger
  | .burger b => l ++ [b]
  | .order b => fillB (Demand.ord b).fills l
  | .flex => fillB Demand.flex.fills l

lemma step_burgers (r : Reduced) (s : Sym) : (r.step s).burgers = stepB r.burgers s := by
  cases s with
  | burger b => rfl
  | order b =>
    simp only [Reduced.step, Reduced.fill, stepB, fillB]
    rcases extractLast (Demand.ord b).fills r.burgers with _ | ⟨_, _⟩ <;> rfl
  | flex =>
    simp only [Reduced.step, Reduced.fill, stepB, fillB]
    rcases extractLast Demand.flex.fills r.burgers with _ | ⟨_, _⟩ <;> rfl

lemma foldl_burgers (w : List Sym) :
    ∀ r : Reduced, (w.foldl Reduced.step r).burgers = w.foldl stepB r.burgers := by
  induction w with
  | nil => intro r; rfl
  | cons s w ih => intro r; simp only [List.foldl_cons]; rw [ih, step_burgers]

lemma reduce_burgers (w : List Sym) : (reduce w).burgers = w.foldl stepB [] :=
  foldl_burgers w _

/-- `l₁` is `l₀`, possibly with one extra burger at the bottom. -/
def InvB (l₁ l₀ : List Burger) : Prop := l₁ = l₀ ∨ ∃ b, l₁ = b :: l₀

lemma fillB_cons (P : Burger → Bool) (b : Burger) (l : List Burger) :
    fillB P (b :: l) = b :: fillB P l ∨ fillB P (b :: l) = fillB P l := by
  unfold fillB
  rcases h : extractLast P l with _ | ⟨x, l'⟩
  · by_cases hb : P b = true
    · right; simp [extractLast, h, hb]
    · left; simp [extractLast, h, hb]
  · left; simp [extractLast, h]

lemma stepB_inv {l₁ l₀ : List Burger} (h : InvB l₁ l₀) (s : Sym) :
    InvB (stepB l₁ s) (stepB l₀ s) := by
  rcases h with rfl | ⟨b, rfl⟩
  · exact Or.inl rfl
  · cases s with
    | burger c => exact Or.inr ⟨b, by simp [stepB]⟩
    | order c =>
      rcases fillB_cons (Demand.ord c).fills b l₀ with h | h
      · exact Or.inr ⟨b, h⟩
      · exact Or.inl h
    | flex =>
      rcases fillB_cons Demand.flex.fills b l₀ with h | h
      · exact Or.inr ⟨b, h⟩
      · exact Or.inl h

lemma foldl_inv (w : List Sym) :
    ∀ {l₁ l₀ : List Burger}, InvB l₁ l₀ → InvB (w.foldl stepB l₁) (w.foldl stepB l₀) := by
  induction w with
  | nil => intro _ _ h; exact h
  | cons s w ih => intro _ _ h; exact ih (stepB_inv h s)

lemma reduce_cons_inv (x : Sym) (v : List Sym) :
    InvB (reduce (x :: v)).burgers (reduce v).burgers := by
  rw [reduce_burgers, reduce_burgers, List.foldl_cons]
  apply foldl_inv
  cases x with
  | burger b => exact Or.inr ⟨b, rfl⟩
  | order b => exact Or.inl rfl
  | flex => exact Or.inl rfl

lemma fillB_concat (P : Burger → Bool) (l : List Burger) (c : Burger) (hc : P c = true) :
    fillB P (l ++ [c]) = l := by
  unfold fillB
  rw [extractLast_concat]
  simp [hc]

lemma stepB_order_eq_flex {l : List Burger} {b : Burger} (h : l.getLast? = some b) :
    stepB l (.order b) = stepB l .flex := by
  obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.1 h
  simp only [stepB]
  rw [fillB_concat _ _ _ (by simp [Demand.fills]), fillB_concat _ _ _ rfl]

lemma last_of_flex {L : List Burger} {b : Burger} (h1 : b ∈ L) (h2 : b ∉ stepB L .flex) :
    L.getLast? = some b := by
  rcases List.eq_nil_or_concat L with rfl | ⟨L', c, rfl⟩
  · simp at h1
  · simp only [stepB, List.concat_eq_append] at h2 h1 ⊢
    rw [fillB_concat (P := Demand.flex.fills) _ _ rfl] at h2
    have : b = c := by
      rcases List.mem_append.1 h1 with h | h
      · exact absurd h h2
      · simpa using h
    subst this
    simp

lemma getLast?_suffix {l₁ l₂ : List Burger} {b : Burger} (h : l₁ <:+ l₂)
    (hb : l₁.getLast? = some b) : l₂.getLast? = some b := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getLast?_append, hb]
  rfl

/-! ## Segments -/

lemma segment_eq_segN' (X : Seq) (a b : ℤ) : segment X a b = segN X a (b - a + 1).toNat := rfl

/-- The past segment `X(-n) … X(-1)`. -/
def segP (n : ℕ) (X : Seq) : List Sym := segN X (-(n : ℤ)) n

lemma segP_zero (X : Seq) : segP 0 X = [] := rfl
lemma segP_succ (n : ℕ) (X : Seq) : segP (n + 1) X = X (-((n : ℤ) + 1)) :: segP n X := by
  unfold segP
  have e1 : (-((n + 1 : ℕ) : ℤ) + 1) = -(n : ℤ) := by push_cast; ring
  have e2 : (-((n + 1 : ℕ) : ℤ)) = -((n : ℤ) + 1) := by push_cast; ring
  rw [segN_succ_left, e1, e2]

lemma window_P (X : Seq) (j : ℕ) : window X (-(j : ℤ)) (-1) = reduce (segP j X) := by
  unfold window segment segP segN
  rw [show ((-1 : ℤ) - -(j : ℤ) + 1).toNat = j by omega]

lemma segment_P (X : Seq) (j : ℕ) : segment X (-(j : ℤ)) (-1) = segP j X := by
  unfold segment segP segN
  rw [show ((-1 : ℤ) - -(j : ℤ) + 1).toNat = j by omega]

/-! ## The resolved word `Y` -/

lemma Y_of_ne (X : Seq) (k : ℤ) (h : X k ≠ .flex) : Y X k = X k := by
  unfold Y
  cases hk : X k with
  | flex => exact absurd hk h
  | burger b => rfl
  | order b => rfl

lemma phi_some {X : Seq} {k m : ℤ} (h : phi X k = some m) : Matched X k m := by
  unfold phi at h
  split_ifs at h with hh
  rw [← Option.some.inj h]
  exact hh.choose_spec

lemma phi_none {X : Seq} {k : ℤ} (h : phi X k = none) : ¬ ∃ n, Matched X k n := by
  unfold phi at h
  split_ifs at h with hh
  exact hh

lemma isMatch_of_matched_flex {X : Seq} {k m : ℤ} (hk : X k = .flex) (h : Matched X k m) :
    IsMatch X m k := by
  rcases h with h | h
  · obtain ⟨_, b, hb, _⟩ := h
    rw [hk] at hb; cases hb
  · exact h

lemma Y_flex_cases (X : Seq) (k : ℤ) (hk : X k = .flex) :
    (Y X k = .flex ∧ ¬ ∃ m, IsMatch X m k) ∨
      ∃ m b, IsMatch X m k ∧ X m = .burger b ∧ Y X k = .order b := by
  rcases hp : phi X k with _ | m
  · left
    refine ⟨?_, fun ⟨m, hm⟩ => phi_none hp ⟨m, Or.inr hm⟩⟩
    unfold Y; rw [hk, hp]
  · have hM := isMatch_of_matched_flex hk (phi_some hp)
    obtain ⟨_, b, hb, _⟩ := hM
    right
    refine ⟨m, b, isMatch_of_matched_flex hk (phi_some hp), hb, ?_⟩
    unfold Y; rw [hk, hp]; simp only []; rw [hb]

lemma cnt_Y (X : Seq) (k : ℤ) : (Y X k).cnt = (X k).cnt := by
  by_cases h : X k = .flex
  · rw [h]
    rcases Y_flex_cases X k h with ⟨h', _⟩ | ⟨m, b, _, _, h'⟩ <;> rw [h'] <;> rfl
  · rw [Y_of_ne X k h]

/-- If an `F` at `z` consumes the burger at `m`, that burger is on top of `X(m, z-1)`. -/
lemma match_last (X : Seq) {m z : ℤ} (h : IsMatch X m z) (hz : X z = .flex) (d : ℕ)
    (hd : z = m + d) :
    ∃ b, X m = .burger b ∧ (reduce (segN X m d)).burgers.getLast? = some b := by
  obtain ⟨hmz, b, hb, hn, hmin⟩ := h
  refine ⟨b, hb, ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hin : b ∈ (reduce (segN X m d)).burgers := by
    by_cases hd2 : d = 1
    · subst hd2
      simp [segN, hb, reduce, Reduced.step, Reduced.empty]
    · have := hmin (m + ((d : ℤ) - 1)) (by omega) (by omega)
      rw [window, segment_eq_segN',
        show (m + ((d : ℤ) - 1) - m + 1).toNat = d by omega] at this
      exact this
  have hout : b ∉ stepB (reduce (segN X m d)).burgers .flex := by
    rw [window, segment_eq_segN'] at hn
    rw [show (z - m + 1).toNat = d + 1 by omega, segN_succ_right, reduce_snoc, step_burgers,
      ← hd, hz] at hn
    exact hn
  exact last_of_flex hin hout

/-- Two windows with the same right end have the same top burger. -/
lemma last_eq (X : Seq) (a m : ℤ) (k d : ℕ) (h : a + k = m + d) {b : Burger}
    (hL : (reduce (segN X m d)).burgers.getLast? = some b)
    (hl : (reduce (segN X a k)).burgers ≠ []) :
    (reduce (segN X a k)).burgers.getLast? = some b := by
  rcases le_total m a with hma | ham
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, a = m + p := ⟨(a - m).toNat, by omega⟩
    have hd : d = p + k := by omega
    subst hd
    rw [segN_add] at hL
    have hsuf := burgers_suffix_reduce_append (segN X m p) (segN X (m + p) k)
    obtain ⟨c, hc⟩ : ∃ c, (reduce (segN X (m + p) k)).burgers.getLast? = some c := by
      rcases List.eq_nil_or_concat (reduce (segN X (m + ↑p) k)).burgers with h0 | ⟨L', c, hc⟩
      · exact absurd h0 hl
      · exact ⟨c, by rw [hc]; simp [List.concat_eq_append]⟩
    have := getLast?_suffix hsuf hc
    rw [hL] at this
    rw [hc, this]
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, m = a + p := ⟨(m - a).toNat, by omega⟩
    have hk : k = p + d := by omega
    subst hk
    rw [segN_add]
    exact getLast?_suffix (burgers_suffix_reduce_append _ _) hL

/-- The burgers of `Y(a,b)` and `X(a,b)` agree. -/
lemma burgers_Y (X : Seq) (a : ℤ) (k : ℕ) :
    (reduce (segN (Y X) a k)).burgers = (reduce (segN X a k)).burgers := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [segN_succ_right, segN_succ_right, reduce_snoc, reduce_snoc, step_burgers, step_burgers,
      ih]
    by_cases hf : X (a + k) = .flex
    · rw [hf]
      rcases Y_flex_cases X _ hf with ⟨h, _⟩ | ⟨m, b, hIM, hm, hY⟩
      · rw [h]
      · rw [hY]
        by_cases hl0 : (reduce (segN X a k)).burgers = []
        · rw [hl0]; rfl
        · have hmz := hIM.1
          obtain ⟨b', hb', hlast⟩ :=
            match_last X hIM hf (a + k - m).toNat (by omega)
          have : b' = b := by rw [hm] at hb'; exact (Sym.burger.inj hb').symm
          subst this
          exact stepB_order_eq_flex (last_eq X a m k _ (by omega) hlast hl0)
    · rw [Y_of_ne X _ hf]

lemma cntW_segment_Y (X : Seq) (a b : ℤ) : cntW (segment (Y X) a b) = cntW (segment X a b) := by
  simp only [cntW, segment, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  exact cnt_Y X _

lemma length_Y (X : Seq) (a b : ℤ) :
    (reduce (segment (Y X) a b)).length = (window X a b).length := by
  have hb : (reduce (segment (Y X) a b)).burgers = (window X a b).burgers := burgers_Y X a _
  have hc : cntW (reduce (segment (Y X) a b)).toWord = cntW (window X a b).toWord := by
    rw [cntW_reduce, cntW_segment_Y]; unfold window; rw [cntW_reduce]
  rw [cnt_toWord, cnt_toWord, hb] at hc
  rw [length_eq, length_eq, hb]
  omega

lemma abs_disSeg_le (X : Seq) (a b : ℤ) : |disSeg X a b| ≤ (window X a b).length := by
  have := abs_discW_toWord_le (reduce (segment (Y X) a b))
  rw [length_Y] at this
  exact this

lemma couSeg_eq_cntW (X : Seq) (a b : ℤ) : couSeg X a b = cntW (window X a b).toWord := by
  unfold couSeg window
  rw [cntW_reduce, cntW_reduce, cntW_segment_Y]

/-! ## The H/C swap -/

def dswap : Demand → Demand
  | .ord b => .ord b.swap
  | .flex => .flex

def swapR (r : Reduced) : Reduced := ⟨r.orders.map dswap, r.burgers.map Burger.swap⟩

lemma bswap_swap (b : Burger) : b.swap.swap = b := by cases b <;> rfl

lemma bswap_injective : Function.Injective Burger.swap :=
  Function.LeftInverse.injective bswap_swap

lemma sswap_swap (s : Sym) : s.swap.swap = s := by
  rcases s with b | b | _ <;> simp [Sym.swap, bswap_swap]

lemma fills_swap (o : Demand) (c : Burger) : (dswap o).fills c.swap = o.fills c := by
  rcases o with b | _ <;> cases c <;> (try cases b) <;> rfl

lemma step_swap (r : Reduced) (s : Sym) : (swapR r).step s.swap = swapR (r.step s) := by
  cases s with
  | burger b => simp [swapR, Reduced.step, Sym.swap]
  | order b =>
    simp only [Sym.swap, Reduced.step, Reduced.fill, swapR]
    rw [extractLast_map]
    have : (fun a => (Demand.ord b.swap).fills (Burger.swap a)) = (Demand.ord b).fills :=
      funext fun c => fills_swap (.ord b) c
    rw [this]
    rcases extractLast (Demand.ord b).fills r.burgers with _ | ⟨x, l'⟩ <;> simp [dswap]
  | flex =>
    simp only [Sym.swap, Reduced.step, Reduced.fill, swapR]
    rw [extractLast_map]
    have : (fun a => Demand.flex.fills (Burger.swap a)) = Demand.flex.fills :=
      funext fun c => fills_swap .flex c
    rw [this]
    rcases extractLast Demand.flex.fills r.burgers with _ | ⟨x, l'⟩ <;> simp [dswap]

lemma foldl_swap (w : List Sym) :
    ∀ r : Reduced, (w.map Sym.swap).foldl Reduced.step (swapR r) = swapR (w.foldl Reduced.step r) := by
  induction w with
  | nil => intro r; rfl
  | cons s w ih => intro r; simp only [List.map_cons, List.foldl_cons]; rw [step_swap, ih]

lemma reduce_swap (w : List Sym) : reduce (w.map Sym.swap) = swapR (reduce w) :=
  foldl_swap w Reduced.empty

lemma segment_swap (X : Seq) (a b : ℤ) :
    segment (swapSeq X) a b = (segment X a b).map Sym.swap := by
  simp only [segment, List.map_map]; rfl

lemma window_swap (X : Seq) (a b : ℤ) : window (swapSeq X) a b = swapR (window X a b) := by
  unfold window; rw [segment_swap, reduce_swap]

lemma swapSeq_swapSeq (X : Seq) : swapSeq (swapSeq X) = X := by
  funext n; simp [swapSeq, sswap_swap]

lemma isMatch_swap {X : Seq} {m n : ℤ} (h : IsMatch X m n) : IsMatch (swapSeq X) m n := by
  obtain ⟨hmn, b, hb, hn, hmin⟩ := h
  refine ⟨hmn, b.swap, by simp [swapSeq, hb, Sym.swap], ?_, ?_⟩
  · rw [window_swap]; simp only [swapR]; rw [List.mem_map_of_injective bswap_injective]; exact hn
  · intro n' h1 h2
    rw [window_swap]; simp only [swapR]; rw [List.mem_map_of_injective bswap_injective]
    exact hmin n' h1 h2

lemma isMatch_swap_iff (X : Seq) (m n : ℤ) : IsMatch (swapSeq X) m n ↔ IsMatch X m n :=
  ⟨fun h => by simpa [swapSeq_swapSeq] using isMatch_swap h, isMatch_swap⟩

lemma matched_swap (X : Seq) : Matched (swapSeq X) = Matched X := by
  funext m n; apply propext; simp [Matched, isMatch_swap_iff]

lemma phi_swap (X : Seq) : phi (swapSeq X) = phi X := by
  funext k; unfold phi; rw [matched_swap]

lemma Y_swap (X : Seq) (k : ℤ) : Y (swapSeq X) k = (Y X k).swap := by
  have hphi : phi (swapSeq X) k = phi X k := by rw [phi_swap]
  unfold Y
  rw [hphi]
  simp only [swapSeq]
  rcases X k with b | b | _
  · rfl
  · rfl
  · simp only [Sym.swap]
    rcases phi X k with _ | m
    · rfl
    · simp only []
      rcases X m with c | c | _ <;> rfl

lemma toWord_swapR (r : Reduced) : (swapR r).toWord = r.toWord.map Sym.swap := by
  simp only [Reduced.toWord, swapR, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left; intro x _; cases x <;> rfl

lemma disc_swap (s : Sym) : s.swap.disc = - s.disc := by
  rcases s with (_ | _) | (_ | _) | _ <;> simp [Sym.swap, Sym.disc, Burger.swap]

lemma discW_map_swap (w : List Sym) : discW (w.map Sym.swap) = - discW w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    simp only [discW, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, disc_swap]; ring

lemma disSeg_swap (X : Seq) (a b : ℤ) : disSeg (swapSeq X) a b = - disSeg X a b := by
  have hY : Y (swapSeq X) = swapSeq (Y X) := funext (Y_swap X)
  unfold disSeg
  rw [hY, segment_swap, reduce_swap, toWord_swapR, discW_map_swap]

lemma Jtime_swap (X : Seq) : Jtime (swapSeq X) = Jtime X := by
  unfold Jtime
  congr 1
  ext j
  simp [window_swap, swapR]

/-! ## Measurability -/

lemma segN_factor (F : Seq → Seq) (a : ℤ) : ∀ N : ℕ, ∃ φ : (Fin N → Sym) → List Sym,
    ∀ X, segN (F X) a N = φ (fun i : Fin N => F X (a + ((i : ℕ) : ℤ))) := by
  intro N
  induction N with
  | zero => exact ⟨fun _ => [], fun X => by simp [segN]⟩
  | succ N ih =>
    obtain ⟨φ, hφ⟩ := ih
    refine ⟨fun v => φ (fun i => v i.castSucc) ++ [v (Fin.last N)], fun X => ?_⟩
    rw [segN_succ_right, hφ]
    simp

lemma measurable_segN {β : Type*} [MeasurableSpace β] (F : Seq → Seq)
    (hF : ∀ z, Measurable fun X => F X z) (a : ℤ) (N : ℕ) (f : List Sym → β) :
    Measurable fun X => f (segN (F X) a N) := by
  obtain ⟨φ, hφ⟩ := segN_factor F a N
  simp_rw [hφ]
  have hV : Measurable fun X => (fun i : Fin N => F X (a + ((i : ℕ) : ℤ))) :=
    measurable_pi_iff.2 (fun i => hF _)
  exact (measurable_of_countable (fun v : Fin N → Sym => f (φ v))).comp hV

lemma measurable_coord : ∀ z : ℤ, Measurable fun X : Seq => X z :=
  fun z => measurable_pi_apply z

lemma measurable_isMatch (m k : ℤ) : Measurable fun X : Seq => IsMatch X m k := by
  unfold IsMatch
  refine Measurable.and measurable_const (Measurable.exists fun b => ?_)
  refine Measurable.and ?_ (Measurable.and ?_ (Measurable.forall fun n' => ?_))
  · exact (measurable_of_countable (fun s : Sym => s = .burger b)).comp (measurable_pi_apply m)
  · exact measurable_segN id measurable_coord m _ (fun w => b ∉ (reduce w).burgers)
  · refine Measurable.imp measurable_const (Measurable.imp measurable_const ?_)
    exact measurable_segN id measurable_coord m _ (fun w => b ∈ (reduce w).burgers)

lemma match_type_unique {X : Seq} {m m' k : ℤ} (hk : X k = .flex) (h : IsMatch X m k)
    (h' : IsMatch X m' k) : X m = X m' := by
  obtain ⟨b, hb, hL⟩ := match_last X h hk (k - m).toNat (by have := h.1; omega)
  obtain ⟨b', hb', hL'⟩ := match_last X h' hk (k - m').toNat (by have := h'.1; omega)
  have hne : (reduce (segN X m (k - m).toNat)).burgers ≠ [] := by
    intro h0; rw [h0] at hL; simp at hL
  have := last_eq X m m' (k - m).toNat (k - m').toNat
    (by have := h.1; have := h'.1; omega) hL' hne
  rw [hL] at this
  rw [hb, hb', Option.some.inj this]

lemma Y_eq_iff (X : Seq) (k : ℤ) (s : Sym) :
    Y X k = s ↔ (X k ≠ .flex ∧ X k = s) ∨ (X k = .flex ∧ ((s = .flex ∧ ¬ ∃ m, IsMatch X m k) ∨
      ∃ m b, s = .order b ∧ IsMatch X m k ∧ X m = .burger b)) := by
  by_cases hk : X k = .flex
  · simp only [hk, ne_eq, not_true_eq_false, false_and, false_or, true_and]
    rcases Y_flex_cases X k hk with ⟨hY, hno⟩ | ⟨m, b, hIM, hm, hY⟩
    · rw [hY]
      constructor
      · intro h; exact Or.inl ⟨h.symm, hno⟩
      · rintro (⟨h, _⟩ | ⟨m, b, _, hIM, _⟩)
        · exact h.symm
        · exact absurd ⟨m, hIM⟩ hno
    · rw [hY]
      constructor
      · intro h; exact Or.inr ⟨m, b, h.symm, hIM, hm⟩
      · rintro (⟨_, hno⟩ | ⟨m', b', rfl, hIM', hm'⟩)
        · exact absurd ⟨m, hIM⟩ hno
        · have := match_type_unique hk hIM hIM'
          rw [hm, hm'] at this
          rw [Sym.burger.inj this]
  · simp only [hk, ne_eq, not_false_eq_true, true_and, false_and, or_false]
    rw [Y_of_ne X k hk]

lemma measurable_Y (k : ℤ) : Measurable fun X : Seq => Y X k := by
  apply measurable_to_countable'
  intro s
  have e : (fun X : Seq => Y X k) ⁻¹' {s} = {X | (X k ≠ .flex ∧ X k = s) ∨ (X k = .flex ∧
      ((s = .flex ∧ ¬ ∃ m, IsMatch X m k) ∨ ∃ m b, s = .order b ∧ IsMatch X m k ∧
        X m = .burger b))} := by
    ext X; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
    exact Y_eq_iff X k s
  rw [e]
  have h1 : Measurable fun X : Seq => X k = .flex :=
    (measurable_of_countable (fun t : Sym => t = .flex)).comp (measurable_pi_apply k)
  have h2 : Measurable fun X : Seq => X k = s :=
    (measurable_of_countable (fun t : Sym => t = s)).comp (measurable_pi_apply k)
  have h3 : ∀ (m : ℤ) (b : Burger), Measurable fun X : Seq => X m = .burger b := fun m b =>
    (measurable_of_countable (fun t : Sym => t = .burger b)).comp (measurable_pi_apply m)
  refine measurableSet_setOfPred.2 ((h1.not.and h2).or (h1.and ?_))
  refine (measurable_const.and (Measurable.exists fun m => measurable_isMatch m k).not).or ?_
  exact Measurable.exists fun m => Measurable.exists fun b =>
    measurable_const.and ((measurable_isMatch m k).and (h3 m b))

lemma measurable_disSeg (a b : ℤ) : Measurable fun X => disSeg X a b :=
  measurable_segN Y measurable_Y a _ (fun w => discW (reduce w).toWord)

lemma measurable_window_length (a b : ℤ) : Measurable fun X => (window X a b).length :=
  measurable_segN id measurable_coord a _ (fun w => (reduce w).length)

/-- The set whose infimum is `J`. -/
def Jset (X : Seq) : Set ℕ := {j : ℕ | 1 ≤ j ∧ (window X (-(j : ℤ)) (-1)).burgers ≠ []}

lemma Jtime_def (X : Seq) : Jtime X = sInf (Jset X) := rfl

lemma Jtime_eq_iff (X : Seq) (j : ℕ) :
    Jtime X = j ↔ (j ∈ Jset X ∧ ∀ i < j, i ∉ Jset X) ∨ (j = 0 ∧ ∀ i, i ∉ Jset X) := by
  rw [Jtime_def]
  constructor
  · intro h
    by_cases hne : (Jset X).Nonempty
    · left; rw [← h]; exact ⟨Nat.sInf_mem hne, fun i hi => Nat.notMem_of_lt_sInf hi⟩
    · right
      rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨?_, fun i hi => by rw [hne] at hi; exact hi⟩
      rw [← h, hne, Nat.sInf_empty]
  · rintro (⟨hj, hmin⟩ | ⟨rfl, hall⟩)
    · apply le_antisymm (Nat.sInf_le hj)
      by_contra hlt
      push_neg at hlt
      exact hmin _ hlt (Nat.sInf_mem ⟨j, hj⟩)
    · have : Jset X = ∅ := Set.eq_empty_iff_forall_notMem.2 hall
      rw [this, Nat.sInf_empty]

lemma measurable_mem_Jset (i : ℕ) : Measurable fun X => i ∈ Jset X :=
  measurable_const.and
    (measurable_segN id measurable_coord (-(i : ℤ)) _ (fun w => (reduce w).burgers ≠ []))

lemma measurable_Jtime : Measurable Jtime := by
  apply measurable_to_countable'
  intro j
  have e : Jtime ⁻¹' {j} = {X | (j ∈ Jset X ∧ ∀ i < j, i ∉ Jset X) ∨
      (j = 0 ∧ ∀ i, i ∉ Jset X)} := by
    ext X; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
    exact Jtime_eq_iff X j
  rw [e]
  exact measurableSet_setOfPred.2
    (((measurable_mem_Jset j).and (Measurable.forall fun i =>
        measurable_const.imp (measurable_mem_Jset i).not)).or
      (measurable_const.and (Measurable.forall fun i => (measurable_mem_Jset i).not)))

lemma measurable_comp_J {β : Type*} [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    (G : ℕ → Seq → β) (hG : ∀ j, Measurable (G j)) : Measurable fun X => G (Jtime X) X := by
  apply measurable_to_countable'
  intro z
  have e : (fun X => G (Jtime X) X) ⁻¹' {z} = ⋃ j, (Jtime ⁻¹' {j} ∩ G j ⁻¹' {z}) := by
    ext X; simp
  rw [e]
  exact MeasurableSet.iUnion fun j =>
    (measurable_Jtime (measurableSet_singleton j)).inter (hG j (measurableSet_singleton z))

/-! ## Functions of the past and the increments -/

/-- The increment `ξ_k = \cou(X(-k-1))`. -/
def xi (k : ℕ) (X : Seq) : ℤ := (X (-((k : ℤ) + 1))).cnt

/-- The walk `S_n = Σ_{k<n} ξ_k = 𝒞(-n,-1)`. -/
def Sw (n : ℕ) (X : Seq) : ℤ := ∑ k ∈ Finset.range n, xi k X

lemma Sw_zero (X : Seq) : Sw 0 X = 0 := by simp [Sw]

lemma Sw_succ (n : ℕ) (X : Seq) : Sw (n + 1) X = Sw n X + xi n X := Finset.sum_range_succ _ _

lemma xi_cases (k : ℕ) (X : Seq) : xi k X = 1 ∨ xi k X = -1 := by
  unfold xi; rcases X (-((k : ℤ) + 1)) with _ | _ | _ <;> simp [Sym.cnt]

lemma Sw_eq_cntW (n : ℕ) (X : Seq) : Sw n X = cntW (segP n X) := by
  induction n with
  | zero => simp [Sw, segP_zero, cntW]
  | succ n ih =>
    rw [Sw_succ, segP_succ, ih]
    simp [cntW, xi]; ring

lemma Sw_eq_reduce (n : ℕ) (X : Seq) :
    Sw n X = ((reduce (segP n X)).burgers.length : ℤ) - (reduce (segP n X)).orders.length := by
  rw [Sw_eq_cntW, ← cntW_reduce, cnt_toWord]

lemma couSeg_eq_Sw (X : Seq) (n : ℕ) : couSeg X (-(n : ℤ)) (-1) = Sw n X := by
  rw [couSeg_eq_cntW, window_P, cntW_reduce, Sw_eq_cntW]

/-- `G` depends only on `X(-1), …, X(-n)`. -/
def DepPast {β : Type*} (n : ℕ) (G : Seq → β) : Prop :=
  ∀ X X' : Seq, (∀ i < n, X (-((i : ℤ) + 1)) = X' (-((i : ℤ) + 1))) → G X = G X'

/-- The vector `(X(-1), …, X(-n))`. -/
def past (n : ℕ) (X : Seq) : Fin n → Sym := fun i => X (-(((i : ℕ) : ℤ) + 1))

/-- A sequence extending a past vector. -/
def extP (n : ℕ) (v : Fin n → Sym) : Seq :=
  fun z => if h : (-z - 1).toNat < n then v ⟨(-z - 1).toNat, h⟩ else .flex

lemma measurable_past (n : ℕ) : Measurable (past n) :=
  measurable_pi_iff.2 (fun _ => measurable_pi_apply _)

lemma DepPast.factor {β : Type*} {n : ℕ} {G : Seq → β} (h : DepPast n G) (X : Seq) :
    G X = G (extP n (past n X)) := by
  apply h
  intro i hi
  have e : (-(-((i : ℤ) + 1)) - 1).toNat = i := by omega
  simp only [extP, past]
  rw [dif_pos (by rw [e]; exact hi)]
  congr 1
  omega

lemma DepPast.mono {β : Type*} {n m : ℕ} {G : Seq → β} (h : DepPast n G) (hnm : n ≤ m) :
    DepPast m G :=
  fun X X' hX => h X X' (fun i hi => hX i (by omega))

lemma DepPast.comp {β γ : Type*} {n : ℕ} {G : Seq → β} (h : DepPast n G) (f : β → γ) :
    DepPast n (fun X => f (G X)) :=
  fun X X' hX => by show f (G X) = f (G X'); rw [h X X' hX]

lemma DepPast.comp₂ {β β' γ : Type*} {n : ℕ} {G : Seq → β} {H : Seq → β'} (h : DepPast n G)
    (h' : DepPast n H) (f : β → β' → γ) : DepPast n (fun X => f (G X) (H X)) :=
  fun X X' hX => by show f (G X) (H X) = f (G X') (H X'); rw [h X X' hX, h' X X' hX]

lemma DepPast.measurable {β : Type*} [MeasurableSpace β] {n : ℕ} {G : Seq → β}
    (h : DepPast n G) : Measurable G := by
  have : G = (fun v => G (extP n v)) ∘ past n := funext h.factor
  rw [this]
  exact (measurable_of_countable _).comp (measurable_past n)

lemma DepPast.measurableSet {n : ℕ} {A : Seq → Prop} (h : DepPast n A) :
    MeasurableSet {X | A X} :=
  measurableSet_setOfPred.2 h.measurable

lemma DepPast.integrable (p : unitInterval) {n : ℕ} {G : Seq → ℝ} (h : DepPast n G) :
    Integrable G (mu p) := by
  refine Integrable.of_bound h.measurable.aestronglyMeasurable
    (∑ v : Fin n → Sym, ‖G (extP n v)‖) (Eventually.of_forall fun X => ?_)
  rw [h.factor X]
  exact Finset.single_le_sum (f := fun v => ‖G (extP n v)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ _)

lemma xi_dep (k : ℕ) : DepPast (k + 1) (xi k) :=
  fun X X' hX => by unfold xi; rw [hX k (by omega)]

lemma Sw_dep (n : ℕ) : DepPast n (Sw n) := by
  intro X X' hX
  unfold Sw
  exact Finset.sum_congr rfl fun k hk =>
    xi_dep k X X' (fun i hi => hX i (by simp at hk; omega))

lemma segP_dep (n : ℕ) : DepPast n (segP n) := by
  induction n with
  | zero => intro X X' _; rfl
  | succ n ih =>
    intro X X' hX
    rw [segP_succ, segP_succ, hX n (by omega), ih X X' (fun i hi => hX i (by omega))]

/-! ## Independence of the increments -/

lemma indep_past (p : unitInterval) (n : ℕ) :
    IndepFun (past n) (fun X : Seq => X (-((n : ℤ) + 1))) (mu p) := by
  have hi : iIndepFun (fun (i : ℤ) (X : Seq) => X i) (mu p) := by
    unfold mu
    exact iIndepFun_infinitePi (P := fun _ : ℤ => symLaw p) (X := fun _ => id)
      (fun _ => measurable_id)
  let Sset : Finset ℤ := (Finset.range n).image (fun i : ℕ => -((i : ℤ) + 1))
  let Tset : Finset ℤ := {-((n : ℤ) + 1)}
  have hd : Disjoint Sset Tset := by
    simp only [Sset, Tset, Finset.disjoint_singleton_right, Finset.mem_image, Finset.mem_range,
      not_exists, not_and]
    intro i hi; omega
  have h := hi.indepFun_finset Sset Tset hd (fun i => measurable_pi_apply i)
  have hmem : ∀ j : Fin n, -(((j : ℕ) : ℤ) + 1) ∈ Sset := fun j => by
    simp only [Sset, Finset.mem_image, Finset.mem_range]; exact ⟨j, j.2, rfl⟩
  have hφ : Measurable (fun w : Sset → Sym => fun j : Fin n => w ⟨_, hmem j⟩) :=
    measurable_pi_iff.2 (fun j => measurable_pi_apply _)
  have hψ : Measurable (fun w : Tset → Sym => w ⟨-((n : ℤ) + 1), Finset.mem_singleton_self _⟩) :=
    measurable_pi_apply _
  exact h.comp hφ hψ

lemma integral_cnt_symLaw (p : unitInterval) :
    ∫ s, ((s.cnt : ℤ) : ℝ) ∂(symLaw p) = 0 := by
  have hI : ∀ (r : ℝ) (x : Sym), Integrable (fun s : Sym => ((s.cnt : ℤ) : ℝ))
      (ENNReal.ofReal r • Measure.dirac x) :=
    fun r x => (Integrable.of_finite).smul_measure ENNReal.ofReal_ne_top
  unfold symLaw
  rw [integral_add_measure ((((hI _ _).add_measure (hI _ _)).add_measure (hI _ _)).add_measure
      (hI _ _)) (hI _ _),
    integral_add_measure (((hI _ _).add_measure (hI _ _)).add_measure (hI _ _)) (hI _ _),
    integral_add_measure ((hI _ _).add_measure (hI _ _)) (hI _ _),
    integral_add_measure (hI _ _) (hI _ _)]
  simp only [integral_smul_measure, integral_dirac, Sym.cnt, Int.cast_one, Int.cast_neg,
    smul_eq_mul]
  have h0 : (0 : ℝ) ≤ p := p.2.1
  have h1 : (p : ℝ) ≤ 1 := p.2.2
  have e1 : (ENNReal.ofReal (1 / 4)).toReal = 1 / 4 := ENNReal.toReal_ofReal (by norm_num)
  have e2 : (ENNReal.ofReal ((1 - p) / 4)).toReal = (1 - p) / 4 :=
    ENNReal.toReal_ofReal (by linarith)
  have e3 : (ENNReal.ofReal (p / 2)).toReal = p / 2 := ENNReal.toReal_ofReal (by linarith)
  rw [e1, e2, e3]
  ring

lemma integral_cnt (p : unitInterval) (i : ℤ) : ∫ X, ((X i).cnt : ℝ) ∂(mu p) = 0 := by
  have hmap : (mu p).map (fun X : Seq => X i) = symLaw p :=
    (measurePreserving_eval_infinitePi (fun _ : ℤ => symLaw p) i).map_eq
  have := integral_map (μ := mu p) (measurable_pi_apply i).aemeasurable
    (f := fun s : Sym => ((s.cnt : ℤ) : ℝ)) (measurable_of_countable _).aestronglyMeasurable
  rw [← this, hmap, integral_cnt_symLaw]

lemma integral_mul_xi (p : unitInterval) (n : ℕ) {G : Seq → ℝ} (hG : DepPast n G) :
    ∫ X, G X * (xi n X : ℝ) ∂(mu p) = 0 := by
  have hind := (indep_past p n).comp (measurable_of_countable (fun v => G (extP n v)))
    (measurable_of_countable (fun s : Sym => ((s.cnt : ℤ) : ℝ)))
  have e : (fun X => G X * (xi n X : ℝ)) = ((fun v => G (extP n v)) ∘ past n) *
      ((fun s : Sym => ((s.cnt : ℤ) : ℝ)) ∘ fun X : Seq => X (-((n : ℤ) + 1))) := by
    funext X; simp only [Pi.mul_apply, Function.comp]; rw [← hG.factor X]; rfl
  rw [e, hind.integral_mul_eq_mul_integral
    ((measurable_of_countable _).comp (measurable_past n)).aestronglyMeasurable
    ((measurable_of_countable _).comp (measurable_pi_apply _)).aestronglyMeasurable]
  have := integral_cnt p (-((n : ℤ) + 1))
  simp only [Function.comp_def] at this ⊢
  rw [this, mul_zero]

/-! ## Stopped sums -/

open scoped Classical in
/-- `Σ_{k<n} 1_{A_k} ξ_k`. -/
def stopSum (A : ℕ → Seq → Prop) (n : ℕ) (X : Seq) : ℤ :=
  ∑ k ∈ Finset.range n, if A k X then xi k X else 0

lemma stopSum_zero (A : ℕ → Seq → Prop) (X : Seq) : stopSum A 0 X = 0 := by simp [stopSum]

open scoped Classical in
lemma stopSum_succ (A : ℕ → Seq → Prop) (n : ℕ) (X : Seq) :
    stopSum A (n + 1) X = stopSum A n X + if A n X then xi n X else 0 :=
  Finset.sum_range_succ _ _

lemma stopSum_eq_Sw (A : ℕ → Seq → Prop) (n : ℕ) (X : Seq) (h : ∀ j < n, A j X) :
    stopSum A n X = Sw n X :=
  Finset.sum_congr rfl fun k hk => if_pos (h k (by simpa using hk))

lemma stopSum_dep (A : ℕ → Seq → Prop) (hA : ∀ k, DepPast k (A k)) (n : ℕ) :
    DepPast n (stopSum A n) := by
  intro X X' hX
  unfold stopSum
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < n := by simpa using hk
  rw [(hA k).mono (by omega : k ≤ n) X X' hX, xi_dep k X X' (fun i hi => hX i (by omega))]

lemma ite_dep {A : Seq → Prop} [DecidablePred A] {n : ℕ} (hA : DepPast n A) :
    DepPast n (fun X => if A X then (1 : ℝ) else 0) := by
  intro X X' hX
  have := hA X X' hX
  show (if A X then (1 : ℝ) else 0) = if A X' then 1 else 0
  rcases Classical.em (A X) with h | h
  · rw [if_pos h, if_pos (this ▸ h)]
  · rw [if_neg h, if_neg (this ▸ h)]

lemma integral_stopSum (p : unitInterval) (A : ℕ → Seq → Prop) (hA : ∀ k, DepPast k (A k))
    (n : ℕ) : ∫ X, (stopSum A n X : ℝ) ∂(mu p) = 0 := by
  classical
  have e : ∀ X, ((stopSum A n X : ℤ) : ℝ) =
      ∑ k ∈ Finset.range n, (if A k X then (1 : ℝ) else 0) * (xi k X : ℝ) := by
    intro X
    simp only [stopSum, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  simp_rw [e]
  rw [integral_finsetSum _ (fun k _ => ?_)]
  · exact Finset.sum_eq_zero fun k _ => integral_mul_xi p k (ite_dep (hA k))
  · exact DepPast.integrable p (DepPast.comp₂ ((ite_dep (hA k)).mono (by omega)) (xi_dep k)
      (fun a (b : ℤ) => a * (b : ℝ)))

lemma integral_ind (p : unitInterval) {A : Seq → Prop} [DecidablePred A]
    (hA : MeasurableSet {X | A X}) :
    ∫ X, (if A X then (1 : ℝ) else 0) ∂(mu p) = (mu p).real {X | A X} := by
  have : (fun X => if A X then (1 : ℝ) else 0) = {X | A X}.indicator (fun _ => 1) := by
    funext X; simp [Set.indicator_apply]
  rw [this, integral_indicator_const _ hA, smul_eq_mul, mul_one]

/-! ## Recurrence of the walk (gambler's ruin) -/

/-- Not yet stopped at time `k`: `S_j ∈ (-N, 1)` for all `j ≤ k`. -/
def Agr (N k : ℕ) (X : Seq) : Prop := ∀ j ≤ k, -(N : ℤ) < Sw j X ∧ Sw j X < 1

lemma Agr_dep (N k : ℕ) : DepPast k (Agr N k) := by
  intro X X' hX
  have : ∀ j ≤ k, Sw j X = Sw j X' := fun j hj => (Sw_dep j).mono hj X X' hX
  unfold Agr
  exact propext (forall₂_congr fun j hj => by rw [this j hj])

lemma Agr_mono {N k j : ℕ} {X : Seq} (h : Agr N k X) (hj : j ≤ k) : Agr N j X :=
  fun i hi => h i (hi.trans hj)

lemma gr_bound (N : ℕ) (n : ℕ) (X : Seq) :
    -(N : ℤ) ≤ stopSum (Agr N) n X ∧ stopSum (Agr N) n X ≤ 1 := by
  classical
  induction n with
  | zero => rw [stopSum_zero]; omega
  | succ n ih =>
    rw [stopSum_succ]
    by_cases hA : Agr N n X
    · rw [if_pos hA, stopSum_eq_Sw _ _ _ (fun j hj => Agr_mono hA hj.le)]
      have := hA n le_rfl
      rcases xi_cases n X with h | h <;> rw [h] <;> omega
    · rw [if_neg hA]; simpa using ih

lemma gr_hit (N : ℕ) (hN : 1 ≤ N) (X : Seq) (hH : ∀ j, Sw j X ≤ 0) :
    ∀ n, ¬ Agr N n X → stopSum (Agr N) (n + 1) X = -(N : ℤ) := by
  classical
  intro n
  induction n with
  | zero =>
    intro h
    exfalso; apply h
    intro j hj
    have : j = 0 := by omega
    subst this
    rw [Sw_zero]; omega
  | succ n ih =>
    intro h
    rw [stopSum_succ, if_neg h, add_zero]
    by_cases hA : Agr N n X
    · rw [stopSum_eq_Sw _ _ _ (fun j hj => Agr_mono hA (by omega))]
      have h1 : ¬ (-(N : ℤ) < Sw (n + 1) X ∧ Sw (n + 1) X < 1) := by
        intro hc; apply h
        intro j hj
        rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
        · exact hA j (by omega)
        · have : j = n + 1 := by omega
          subst this; exact hc
      have h2 := hH (n + 1)
      have h3 := hA n le_rfl
      rw [Sw_succ] at h1 h2 ⊢
      rcases xi_cases n X with h | h <;> rw [h] at h1 h2 ⊢ <;> omega
    · exact ih hA

lemma integral_sq_stopSum (p : unitInterval) (N : ℕ) (n : ℕ) :
    ∫ X, ((stopSum (Agr N) n X : ℝ)) ^ 2 ∂(mu p) =
      ∑ k ∈ Finset.range n, (mu p).real {X | Agr N k X} := by
  classical
  induction n with
  | zero => simp [stopSum_zero]
  | succ n ih =>
    have e : ∀ X, ((stopSum (Agr N) (n + 1) X : ℝ)) ^ 2 = ((stopSum (Agr N) n X : ℝ)) ^ 2 +
        (2 * (stopSum (Agr N) n X : ℝ) * (if Agr N n X then (1 : ℝ) else 0)) * (xi n X : ℝ) +
        (if Agr N n X then (1 : ℝ) else 0) := by
      intro X
      rw [stopSum_succ]
      split_ifs
      · rcases xi_cases n X with h | h <;> rw [h] <;> push_cast <;> ring
      · simp
    have hdM : DepPast n (fun X => ((stopSum (Agr N) n X : ℝ))) :=
      (stopSum_dep _ (Agr_dep N) n).comp _
    have hdA : DepPast n (fun X => if Agr N n X then (1 : ℝ) else 0) := ite_dep (Agr_dep N n)
    have hdMid : DepPast n (fun X => 2 * (stopSum (Agr N) n X : ℝ) *
        (if Agr N n X then (1 : ℝ) else 0)) := hdM.comp₂ hdA (fun a b => 2 * a * b)
    simp_rw [e]
    rw [integral_add, integral_add, ih, integral_mul_xi p n hdMid,
      integral_ind p (Agr_dep N n).measurableSet,
      Finset.sum_range_succ]
    · ring
    · exact DepPast.integrable p (hdM.comp (fun a => a ^ 2))
    · exact DepPast.integrable p (DepPast.comp₂ (hdMid.mono (by omega)) (xi_dep n)
        (fun a (b : ℤ) => a * (b : ℝ)))
    · exact (DepPast.integrable p (hdM.comp (fun a => a ^ 2))).add
        (DepPast.integrable p (DepPast.comp₂ (hdMid.mono (by omega)) (xi_dep n)
          (fun a (b : ℤ) => a * (b : ℝ))))
    · exact DepPast.integrable p hdA

lemma gr_meas_A (p : unitInterval) (N : ℕ) (n : ℕ) :
    (mu p).real {X | Agr N n X} ≤ (N : ℝ) ^ 2 / (n + 1) := by
  classical
  have hsq := integral_sq_stopSum p N (n + 1)
  have hle : ∫ X, ((stopSum (Agr N) (n + 1) X : ℝ)) ^ 2 ∂(mu p) ≤ (N : ℝ) ^ 2 := by
    have : ∀ X, ((stopSum (Agr N) (n + 1) X : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 := by
      intro X
      obtain ⟨h1, h2⟩ := gr_bound N (n + 1) X
      have h1' : -(N : ℝ) ≤ (stopSum (Agr N) (n + 1) X : ℝ) := by exact_mod_cast h1
      have h2' : (stopSum (Agr N) (n + 1) X : ℝ) ≤ 1 := by exact_mod_cast h2
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · subst h0
        have : (stopSum (Agr 0) (n + 1) X : ℝ) = 0 := by
          have : stopSum (Agr 0) (n + 1) X ≤ 0 ∨ True := Or.inr trivial
          push_cast at h1'
          -- with `N = 0`, `Agr 0 k` is never satisfied, so the sum is `0`
          have hz : stopSum (Agr 0) (n + 1) X = 0 := by
            unfold stopSum
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [if_neg]
            intro hA
            have := hA 0 (Nat.zero_le _)
            rw [Sw_zero] at this; omega
          exact_mod_cast hz
        rw [this]; simp
      · have : (1 : ℝ) ≤ N := by exact_mod_cast hpos
        nlinarith
    calc _ ≤ ∫ _, (N : ℝ) ^ 2 ∂(mu p) :=
          integral_mono (DepPast.integrable p
            (((stopSum_dep _ (Agr_dep N) (n + 1)).comp _).comp (fun a : ℝ => a ^ 2)))
            (integrable_const _) this
      _ = (N : ℝ) ^ 2 := by simp
  have hmono : ∀ k ∈ Finset.range (n + 1), (mu p).real {X | Agr N n X} ≤
      (mu p).real {X | Agr N k X} := by
    intro k hk
    exact measureReal_mono (fun X hX => Agr_mono hX (by simpa [Nat.lt_succ_iff] using hk))
  have hcard := Finset.card_nsmul_le_sum (Finset.range (n + 1)) _ _ hmono
  rw [Finset.card_range, nsmul_eq_mul] at hcard
  rw [le_div_iff₀ (by positivity)]
  push_cast at hcard
  linarith

lemma gr_meas_hit (p : unitInterval) (N : ℕ) (n : ℕ) :
    (mu p).real {X | stopSum (Agr N) n X = -(N : ℤ)} ≤ 1 / (N + 1) := by
  classical
  have hdM : DepPast n (fun X => ((stopSum (Agr N) n X : ℝ))) :=
    (stopSum_dep _ (Agr_dep N) n).comp _
  have hdE : DepPast n (fun X => stopSum (Agr N) n X = -(N : ℤ)) :=
    (stopSum_dep _ (Agr_dep N) n).comp (fun z => z = -(N : ℤ))
  have hpt : ∀ X, (stopSum (Agr N) n X : ℝ) ≤
      1 - (N + 1) * (if stopSum (Agr N) n X = -(N : ℤ) then (1 : ℝ) else 0) := by
    intro X
    obtain ⟨h1, h2⟩ := gr_bound N n X
    split_ifs with h
    · rw [h]; push_cast; linarith
    · have : (stopSum (Agr N) n X : ℝ) ≤ 1 := by exact_mod_cast h2
      linarith
  have hI : Integrable (fun X => ((N : ℝ) + 1) *
      (if stopSum (Agr N) n X = -(N : ℤ) then (1 : ℝ) else 0)) (mu p) :=
    (DepPast.integrable p (ite_dep hdE)).const_mul _
  have hint := integral_mono (g := fun X => (1 : ℝ) - ((N : ℝ) + 1) *
      (if stopSum (Agr N) n X = -(N : ℤ) then (1 : ℝ) else 0))
    (DepPast.integrable p hdM) ((integrable_const 1).sub hI) hpt
  rw [integral_stopSum p _ (Agr_dep N), integral_sub (integrable_const _) hI, integral_const_mul,
    integral_ind p hdE.measurableSet] at hint
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma srw_hits (p : unitInterval) : ∀ᵐ X ∂(mu p), ∃ n, 1 ≤ Sw n X := by
  rw [ae_iff]
  set H := {X : Seq | ¬ ∃ n, 1 ≤ Sw n X}
  have hb : ∀ (M n : ℕ), (mu p).real H ≤ ((M + 1 : ℕ) : ℝ) ^ 2 / (n + 1) + 1 / (M + 1) := by
    intro M n
    have hsub : H ⊆ {X | Agr (M + 1) n X} ∪ {X | stopSum (Agr (M + 1)) (n + 1) X = -((M + 1 : ℕ) : ℤ)} := by
      intro X hX
      have hH : ∀ j, Sw j X ≤ 0 := fun j => by
        by_contra hc; exact hX ⟨j, by omega⟩
      by_cases hA : Agr (M + 1) n X
      · exact Or.inl hA
      · exact Or.inr (gr_hit (M + 1) (by omega) X hH n hA)
    have h1 := gr_meas_A p (M + 1) n
    have h2 := gr_meas_hit p (M + 1) (n + 1)
    calc (mu p).real H ≤ (mu p).real ({X | Agr (M + 1) n X} ∪
          {X | stopSum (Agr (M + 1)) (n + 1) X = -((M + 1 : ℕ) : ℤ)}) := measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := by
        push_cast at h1 h2 ⊢
        have : (1 : ℝ) / ((M : ℝ) + 1 + 1) ≤ 1 / ((M : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
  have hM : ∀ M : ℕ, (mu p).real H ≤ 1 / ((M : ℝ) + 1) := by
    intro M
    have ht : Tendsto (fun n : ℕ => ((M + 1 : ℕ) : ℝ) ^ 2 / (n + 1) + 1 / (M + 1)) atTop
        (𝓝 (((M + 1 : ℕ) : ℝ) ^ 2 * 0 + 1 / (M + 1))) := by
      refine Tendsto.add ?_ tendsto_const_nhds
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (((M + 1 : ℕ) : ℝ) ^ 2)
      refine this.congr fun n => ?_
      ring
    rw [mul_zero, zero_add] at ht
    exact ge_of_tendsto' ht (hb M)
  have h0 : (mu p).real H ≤ 0 :=
    ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) hM
  have : (mu p).real H = 0 := le_antisymm h0 measureReal_nonneg
  exact (measureReal_eq_zero_iff).1 this

/-! ## The stopping time `J` -/

/-- No burger in `X(-j,-1)` for `1 ≤ j ≤ k`, i.e. `k < J` (on `J < ∞`). -/
def Apre (k : ℕ) (X : Seq) : Prop := ∀ j, 1 ≤ j → j ≤ k → (reduce (segP j X)).burgers = []

lemma Apre_dep (k : ℕ) : DepPast k (Apre k) := by
  intro X X' hX
  unfold Apre
  have : ∀ j ≤ k, segP j X = segP j X' := fun j hj => (segP_dep j).mono hj X X' hX
  exact propext (forall_congr' fun j => forall_congr' fun _ => forall_congr' fun hj => by
    rw [this j hj])

/-- `J < ∞`. -/
def Jfin (X : Seq) : Prop := ∃ j : ℕ, 1 ≤ j ∧ (window X (-(j : ℤ)) (-1)).burgers ≠ []

lemma J_mem {X : Seq} (h : Jfin X) : Jtime X ∈ Jset X := by
  obtain ⟨j, hj⟩ := h
  exact Nat.sInf_mem ⟨j, hj⟩

lemma lt_J_iff {X : Seq} (h : Jfin X) (k : ℕ) : k < Jtime X ↔ Apre k X := by
  constructor
  · intro hk j hj1 hjk
    have := Nat.notMem_of_lt_sInf (lt_of_le_of_lt hjk hk)
    simp only [Jset, Set.mem_setOf_eq, not_and, not_not] at this
    rw [← window_P]; exact this hj1
  · intro hA
    by_contra hc
    push_neg at hc
    obtain ⟨h1, h2⟩ := J_mem h
    rw [window_P] at h2
    exact h2 (hA _ h1 hc)

lemma Apre_Sw_nonpos {k : ℕ} {X : Seq} (h : Apre k X) : Sw k X ≤ 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Sw_zero]
  · rw [Sw_eq_reduce, h k hk le_rfl]; simp

open scoped Classical in
lemma stopSum_Apre {X : Seq} (h : Jfin X) (n : ℕ) :
    stopSum Apre n X = if Apre n X then Sw n X else Sw (Jtime X) X := by
  classical
  induction n with
  | zero =>
    have h0 : Apre 0 X := fun j h1 h2 => absurd h1 (by omega)
    rw [stopSum_zero, if_pos h0, Sw_zero]
  | succ n ih =>
    rw [stopSum_succ]
    by_cases hA1 : Apre (n + 1) X
    · have hA : Apre n X := fun j h1 h2 => hA1 j h1 (by omega)
      rw [if_pos hA, if_pos hA1, ih, if_pos hA, Sw_succ]
    · rw [if_neg hA1]
      by_cases hA : Apre n X
      · rw [if_pos hA, ih, if_pos hA, ← Sw_succ]
        have h1 := (lt_J_iff h n).2 hA
        have h2 : ¬ n + 1 < Jtime X := fun hc => hA1 ((lt_J_iff h _).1 hc)
        rw [show Jtime X = n + 1 by omega]
      · rw [if_neg hA, ih, if_neg hA, add_zero]

lemma SJ_le {X : Seq} (h : Jfin X) : Sw (Jtime X) X ≤ 1 := by
  obtain ⟨h1, _⟩ := J_mem h
  obtain ⟨j, hj⟩ : ∃ j, Jtime X = j + 1 := ⟨Jtime X - 1, by omega⟩
  rw [hj, Sw_succ]
  have hA : Apre j X := (lt_J_iff h j).1 (by omega)
  have := Apre_Sw_nonpos hA
  rcases xi_cases j X with h' | h' <;> rw [h'] <;> omega

/-- **V1** (proved here): `|X(-J,-1)| = 2 - 𝒞(-J,-1)` on `J < ∞`. -/
lemma L_eq {X : Seq} (h : Jfin X) :
    ((window X (-(Jtime X : ℤ)) (-1)).length : ℤ) = 2 - Sw (Jtime X) X := by
  obtain ⟨h1, hne⟩ := J_mem h
  obtain ⟨j, hj⟩ : ∃ j, Jtime X = j + 1 := ⟨Jtime X - 1, by omega⟩
  have hA : Apre j X := (lt_J_iff h j).1 (by omega)
  have h0 : (reduce (segP j X)).burgers = [] := by
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · rfl
    · exact hA j hjp le_rfl
  rw [window_P] at hne ⊢
  rw [Sw_eq_reduce]
  rw [hj, segP_succ] at hne ⊢
  have hinv := reduce_cons_inv (X (-((j : ℤ) + 1))) (segP j X)
  rw [h0] at hinv
  rcases hinv with h' | ⟨b, h'⟩
  · exact absurd h' hne
  · rw [length_eq, h']; simp; ring

lemma L_pos {X : Seq} (h : Jfin X) : 1 ≤ (window X (-(Jtime X : ℤ)) (-1)).length := by
  have := L_eq h
  have := SJ_le h
  omega

/-- `|X(-J,-1)|`. -/
def Lw (X : Seq) : ℕ := (window X (-(Jtime X : ℤ)) (-1)).length

lemma measurable_Lw : Measurable Lw :=
  measurable_comp_J (fun j X => (window X (-(j : ℤ)) (-1)).length)
    (fun j => measurable_window_length _ _)

lemma measurable_SJ : Measurable fun X => Sw (Jtime X) X :=
  measurable_comp_J Sw (fun j => (Sw_dep j).measurable)

end Sheffield.Proved.Var

namespace Sheffield.Proved
open Sheffield Sheffield.Proved.Var

/-- `J < ∞` `μ`-a.s. (l.365, used throughout Section 3.1). -/
theorem _root_.Sheffield.Jtime_finite_ae (p : unitInterval) :
    ∀ᵐ X ∂(mu p), ∃ j : ℕ, 1 ≤ j ∧ (window X (-(j : ℤ)) (-1)).burgers ≠ [] := by
  filter_upwards [srw_hits p] with X ⟨n, hn⟩
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [Sw_zero] at hn; omega
    · exact h
  refine ⟨n, hn1, ?_⟩
  rw [window_P]
  intro h0
  rw [Sw_eq_reduce, h0] at hn
  simp at hn
  omega

namespace Var

lemma ae_Jfin (p : unitInterval) : ∀ᵐ X ∂(mu p), Jfin X := Jtime_finite_ae p

/-- `∫⁻ |X(-J,-1)| ≤ 2` by Fatou. -/
lemma chiE_le_two (p : unitInterval) : chiE p ≤ 2 := by
  classical
  let f : ℕ → Seq → ℝ≥0∞ := fun n X => ENNReal.ofReal (2 - (stopSum Apre n X : ℝ))
  have hdM : ∀ n, DepPast n (fun X => ((stopSum Apre n X : ℝ))) :=
    fun n => (stopSum_dep _ Apre_dep n).comp _
  have hf_int : ∀ n, ∫⁻ X, f n X ∂(mu p) = 2 := by
    intro n
    have hint : Integrable (fun X => 2 - (stopSum Apre n X : ℝ)) (mu p) :=
      (integrable_const _).sub (DepPast.integrable p (hdM n))
    have hnn : 0 ≤ᵐ[mu p] fun X => 2 - (stopSum Apre n X : ℝ) := by
      filter_upwards [ae_Jfin p] with X hX
      rw [stopSum_Apre hX]
      split_ifs with hA
      · have := Apre_Sw_nonpos hA
        have : (Sw n X : ℝ) ≤ 0 := by exact_mod_cast this
        simp only [Pi.zero_apply]; linarith
      · have := SJ_le hX
        have : (Sw (Jtime X) X : ℝ) ≤ 1 := by exact_mod_cast this
        simp only [Pi.zero_apply]; linarith
    simp only [f]
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_sub (integrable_const _)
      (DepPast.integrable p (hdM n)), integral_stopSum p _ Apre_dep]
    simp
  have hlim : ∀ᵐ X ∂(mu p), liminf (fun n => f n X) atTop = (Lw X : ℝ≥0∞) := by
    filter_upwards [ae_Jfin p] with X hX
    have hev : ∀ᶠ n in atTop, f n X = (Lw X : ℝ≥0∞) := by
      filter_upwards [eventually_ge_atTop (Jtime X)] with n hn
      simp only [f]
      rw [stopSum_Apre hX, if_neg (fun hA => by have := (lt_J_iff hX n).2 hA; omega)]
      have := L_eq hX
      have e : (2 - (Sw (Jtime X) X : ℝ)) = (Lw X : ℝ) := by
        simp only [Lw]
        have : ((Lw X : ℤ) : ℝ) = (2 - Sw (Jtime X) X : ℤ) := by
          simp only [Lw]; exact_mod_cast this
        push_cast at this
        simp only [Lw] at this
        linarith
      rw [e, ENNReal.ofReal_natCast]
    rw [liminf_congr hev, liminf_const]
  have hfat := lintegral_liminf_le' (μ := mu p) (u := atTop) (f := f)
    (fun n => (ENNReal.measurable_ofReal.comp
      (measurable_const.sub (hdM n).measurable)).aemeasurable)
  rw [show (fun n => ∫⁻ X, f n X ∂(mu p)) = fun _ => 2 from funext hf_int, liminf_const] at hfat
  calc chiE p = ∫⁻ X, (Lw X : ℝ≥0∞) ∂(mu p) := rfl
    _ = ∫⁻ X, liminf (fun n => f n X) atTop ∂(mu p) := (lintegral_congr_ae hlim).symm
    _ ≤ 2 := hfat

lemma one_le_chiE (p : unitInterval) : 1 ≤ chiE p := by
  calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂(mu p) := by simp
    _ ≤ ∫⁻ X, (Lw X : ℝ≥0∞) ∂(mu p) := by
      apply lintegral_mono_ae
      filter_upwards [ae_Jfin p] with X hX
      exact_mod_cast L_pos hX

lemma integrable_Lw (p : unitInterval) : Integrable (fun X => (Lw X : ℝ)) (mu p) := by
  have := integrable_toReal_of_lintegral_ne_top (μ := mu p) (f := fun X => (Lw X : ℝ≥0∞))
    ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp measurable_Lw).aemeasurable (ne_top_of_le_ne_top (by simp) (chiE_le_two p))
  simpa using this

lemma chi_eq_integral (p : unitInterval) : chi p = ∫ X, (Lw X : ℝ) ∂(mu p) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun X => by simp)
    (integrable_Lw p).aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  rfl

/-- `𝒞(-J,-1)`. -/
def SJ (X : Seq) : ℤ := Sw (Jtime X) X

lemma SJ_ae (p : unitInterval) :
    (fun X => (SJ X : ℝ)) =ᵐ[mu p] fun X => 2 - (Lw X : ℝ) := by
  filter_upwards [ae_Jfin p] with X hX
  have h := L_eq hX
  have : ((Lw X : ℤ) : ℝ) = ((2 - SJ X : ℤ) : ℝ) := by
    simp only [Lw, SJ]; exact_mod_cast h
  push_cast at this
  linarith

lemma integrable_SJ (p : unitInterval) : Integrable (fun X => (SJ X : ℝ)) (mu p) :=
  ((integrable_const 2).sub (integrable_Lw p)).congr (SJ_ae p).symm

lemma integral_SJ (p : unitInterval) : ∫ X, (SJ X : ℝ) ∂(mu p) = 2 - chi p := by
  rw [integral_congr_ae (SJ_ae p), integral_sub (integrable_const _) (integrable_Lw p),
    chi_eq_integral]
  simp

lemma tailC_ae (p : unitInterval) (n : ℕ) :
    (fun X => if n < Jtime X then (couSeg X (-(n : ℤ)) (-1) : ℝ) else 0) =ᵐ[mu p]
      fun X => (stopSum Apre n X : ℝ) - (if Jtime X ≤ n then (SJ X : ℝ) else 0) := by
  filter_upwards [ae_Jfin p] with X hX
  rw [couSeg_eq_Sw, stopSum_Apre hX]
  by_cases h : n < Jtime X
  · rw [if_pos h, if_pos ((lt_J_iff hX n).1 h), if_neg (by omega)]; simp
  · rw [if_neg h, if_neg (fun hA => h ((lt_J_iff hX n).2 hA)), if_pos (by omega)]; simp [SJ]

lemma measurable_SJR : Measurable fun X => (SJ X : ℝ) :=
  (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp measurable_SJ

lemma integrable_trunc (p : unitInterval) (n : ℕ) :
    Integrable (fun X => if Jtime X ≤ n then (SJ X : ℝ) else 0) (mu p) := by
  refine (integrable_SJ p).mono ?_ (Eventually.of_forall fun X => ?_)
  · exact (Measurable.ite (measurable_Jtime measurableSet_Iic) measurable_SJR
      measurable_const).aestronglyMeasurable
  · split_ifs <;> simp

lemma integrable_C (p : unitInterval) (n : ℕ) :
    Integrable (fun X => if n < Jtime X then (couSeg X (-(n : ℤ)) (-1) : ℝ) else 0) (mu p) :=
  ((DepPast.integrable p ((stopSum_dep _ Apre_dep n).comp (fun z : ℤ => (z : ℝ)))).sub
    (integrable_trunc p n)).congr (tailC_ae p n).symm

lemma tailC_eq (p : unitInterval) (n : ℕ) :
    tailC p n = - ∫ X, (if Jtime X ≤ n then (SJ X : ℝ) else 0) ∂(mu p) := by
  unfold tailC
  rw [integral_congr_ae (tailC_ae p n), integral_sub
    (DepPast.integrable p ((stopSum_dep _ Apre_dep n).comp (fun z : ℤ => (z : ℝ))))
    (integrable_trunc p n), integral_stopSum p _ Apre_dep]
  ring

lemma tendsto_trunc (p : unitInterval) :
    Tendsto (fun n : ℕ => ∫ X, (if Jtime X ≤ n then (SJ X : ℝ) else 0) ∂(mu p)) atTop
      (𝓝 (∫ X, (SJ X : ℝ) ∂(mu p))) := by
  refine tendsto_integral_of_dominated_convergence (fun X => |(SJ X : ℝ)|)
    (fun n => (integrable_trunc p n).aestronglyMeasurable) (integrable_SJ p).abs
    (fun n => Eventually.of_forall fun X => ?_) (Eventually.of_forall fun X => ?_)
  · split_ifs <;> simp [Real.norm_eq_abs]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (Jtime X)] with n hn
    rw [if_pos hn]

lemma abs_disSeg_le_neg_couSeg (X : Seq) (n : ℕ) (hn : n < Jtime X) :
    |disSeg X (-(n : ℤ)) (-1)| ≤ -couSeg X (-(n : ℤ)) (-1) := by
  have hb : (window X (-(n : ℤ)) (-1)).burgers = [] := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [window_P]; rfl
    · have := Nat.notMem_of_lt_sInf (s := Jset X) hn
      simp only [Jset, Set.mem_setOf_eq, not_and, not_not] at this
      exact this hpos
  have h1 := abs_disSeg_le X (-(n : ℤ)) (-1)
  rw [couSeg_eq_cntW, cnt_toWord, hb]
  rw [length_eq, hb] at h1
  simp only [List.length_nil, Nat.cast_zero, zero_sub, neg_neg, add_zero] at h1 ⊢
  exact h1

/-! ## Swap symmetry of `μ` (copied from `Words.lean`) -/

lemma symLaw_map_swap (p : unitInterval) : (symLaw p).map Sym.swap = symLaw p := by
  have hm : Measurable Sym.swap := Measurable.of_discrete
  unfold symLaw
  rw [Measure.map_add _ _ hm, Measure.map_add _ _ hm, Measure.map_add _ _ hm,
    Measure.map_add _ _ hm]
  simp only [Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, Sym.swap, Burger.swap]
  abel

lemma mp_swap (p : unitInterval) : MeasurePreserving swapSeq (mu p) (mu p) := by
  have hm : Measurable Sym.swap := Measurable.of_discrete
  refine ⟨measurable_pi_iff.2 (fun n => hm.comp (measurable_pi_apply n)), ?_⟩
  unfold mu
  have := Measure.infinitePi_map_pi (μ := fun _ : ℤ => symLaw p) (f := fun _ => Sym.swap)
    (fun _ => hm)
  simp only [symLaw_map_swap] at this
  exact this

lemma measurableEmbedding_swap : MeasurableEmbedding swapSeq := by
  have hm : Measurable swapSeq :=
    measurable_pi_iff.2 (fun n => (measurable_of_countable Sym.swap).comp (measurable_pi_apply n))
  exact MeasurableEquiv.measurableEmbedding
    { toFun := swapSeq, invFun := swapSeq, left_inv := swapSeq_swapSeq,
      right_inv := swapSeq_swapSeq, measurable_toFun := hm, measurable_invFun := hm }

end Var

/-- **V2** (e.chidef, l.382): `χ = E|X(-J,-1)| ∈ [1, 2]`, and in particular `χ < ∞`. -/
theorem _root_.Sheffield.chi_mem_Icc (p : unitInterval) : chiE p ≠ ∞ ∧ 1 ≤ chi p ∧ chi p ≤ 2 := by
  have h2 := Var.chiE_le_two p
  have h1 := Var.one_le_chiE p
  have hne : chiE p ≠ ∞ := ne_top_of_le_ne_top (by simp) h2
  refine ⟨hne, ?_, ?_⟩
  · have := ENNReal.toReal_mono hne h1; simpa [chi] using this
  · have := ENNReal.toReal_mono (by simp) h2; simpa [chi] using this

/-- **V3** (e.chi2, l.386): `χ = 2` iff `E[𝒞(-n,-1) 1_{J>n}] → 0`. -/
theorem _root_.Sheffield.chi_eq_two_iff (p : unitInterval) :
    chi p = 2 ↔ Tendsto (tailC p) atTop (𝓝 0) := by
  have e : tailC p = fun n => - ∫ X, (if Jtime X ≤ n then (Var.SJ X : ℝ) else 0) ∂(mu p) :=
    funext (Var.tailC_eq p)
  have hl : Tendsto (tailC p) atTop (𝓝 (-(2 - chi p))) := by
    rw [e, ← Var.integral_SJ]; exact (Var.tendsto_trunc p).neg
  constructor
  · intro h2; rw [h2] at hl; simpa using hl
  · intro h0
    have := tendsto_nhds_unique hl h0
    linarith

/-- **V4, part (a)** (e.zeroexpdis, l.388): `E[𝒟(-J,-1)] = 0`. -/
theorem _root_.Sheffield.integral_disSeg_J (p : unitInterval) :
    Integrable (fun X => (disSeg X (-(Jtime X : ℤ)) (-1) : ℝ)) (mu p) ∧
    ∫ X, (disSeg X (-(Jtime X : ℤ)) (-1) : ℝ) ∂(mu p) = 0 := by
  have hmeas : Measurable fun X => (disSeg X (-(Jtime X : ℤ)) (-1) : ℝ) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (Var.measurable_comp_J (fun j X => disSeg X (-(j : ℤ)) (-1))
        (fun j => Var.measurable_disSeg _ _))
  have hint : Integrable (fun X => (disSeg X (-(Jtime X : ℤ)) (-1) : ℝ)) (mu p) := by
    refine (Var.integrable_Lw p).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun X => ?_)
    have := Var.abs_disSeg_le X (-(Jtime X : ℤ)) (-1)
    simp only [Real.norm_eq_abs, Var.Lw]
    exact_mod_cast this
  refine ⟨hint, ?_⟩
  have hsw : ∀ X, (disSeg (swapSeq X) (-(Jtime (swapSeq X) : ℤ)) (-1) : ℝ) =
      -(disSeg X (-(Jtime X : ℤ)) (-1) : ℝ) := by
    intro X; rw [Var.Jtime_swap, Var.disSeg_swap]; push_cast; ring
  have := (Var.mp_swap p).integral_comp Var.measurableEmbedding_swap
    (fun X => (disSeg X (-(Jtime X : ℤ)) (-1) : ℝ))
  simp only [hsw, integral_neg] at this
  linarith

/-- **V4, part (b)** (e.disJ, l.390): `χ = 2` implies `E[|𝒟(-n,-1)| 1_{J>n}] → 0`. -/
theorem _root_.Sheffield.tailD_tendsto_of_chi_eq_two (p : unitInterval) (h : chi p = 2) :
    Tendsto (tailD p) atTop (𝓝 0) := by
  have hC := (chi_eq_two_iff p).1 h
  have hle : ∀ n, tailD p n ≤ - tailC p n := by
    intro n
    unfold tailD tailC
    rw [← integral_neg]
    refine integral_mono_of_nonneg (Eventually.of_forall fun X => ?_) (Var.integrable_C p n).neg
      (Eventually.of_forall fun X => ?_)
    · simp only [Pi.zero_apply]
      split_ifs <;> simp
    · dsimp only
      split_ifs with hn
      · have := Var.abs_disSeg_le_neg_couSeg X n hn
        exact_mod_cast this
      · simp
  have h0 : ∀ n, 0 ≤ tailD p n := fun n =>
    integral_nonneg fun X => by simp only [Pi.zero_apply]; split_ifs <;> simp
  have hC' := hC.neg
  rw [neg_zero] at hC'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC' h0 hle

end Sheffield.Proved
