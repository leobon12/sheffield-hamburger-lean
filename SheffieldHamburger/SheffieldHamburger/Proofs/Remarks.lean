/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.DefsRemarks
import SheffieldHamburger.Proofs.Maps
import SheffieldHamburger.Proofs.FinalT1
import SheffieldHamburger.Proofs.L14
import SheffieldHamburger.Proofs.Generalization

/-!
# Further claims of the paper (Section 4 and smaller claims)

Statements and proofs of the claims whose definitions are in `DefsRemarks.lean`. The theorems are
`Sheffield.X`; helper lemmas are in namespace `Sheffield.Proved`. Reuses `Proofs/Maps.lean` (planar maps), `Proofs/Fractions2.lean` (L1),
`Proofs/L14.lean`, `Proofs/Brownian*.lean` (the `#F = o(√n)` estimate).
-/

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal
open Function Equiv Relation

noncomputable section

namespace Sheffield.Proved

open Sheffield Sheffield.CombMap Sheffield.Proved.MapAux

/-! ## Generic: composing a permutation with a transposition -/

section SwapCycles

variable {A : Type*} [Fintype A] [DecidableEq A]

lemma rmk_cycles_swap (π : Perm A) (a b : A) (hab : a ≠ b) :
    (EqvGen (fun x y => π x = y) a b →
        Nat.card (Quot fun x y => (π * swap a b) x = y) =
          Nat.card (Quot fun x y => π x = y) + 1) ∧
      (¬ EqvGen (fun x y => π x = y) a b →
        Nat.card (Quot fun x y => (π * swap a b) x = y) + 1 =
          Nat.card (Quot fun x y => π x = y)) := by
  refine ⟨fun h => split_cycles π a b hab h, fun h => ?_⟩
  have hm := merge_cycles π a b h
  have := split_cycles (π * swap a b) a b hab hm
  rw [mul_assoc, swap_mul_self, mul_one] at this
  exact this.symm

lemma rmk_eqvGen_iff_iter (π : Perm A) (a b : A) :
    EqvGen (fun x y => π x = y) a b ↔ ∃ k, (⇑π)^[k] a = b := by
  constructor
  · exact perm_reach π
  · rintro ⟨k, rfl⟩; exact iter_rel _ a k

end SwapCycles

/-! ## Loops (l.826-848) -/

/-- **l.826**: for an arbitrary edge subset `T` the tour is a permutation of the darts, so its
cycles (the loops) together cross every `Q`-edge exactly once. -/
theorem _root_.Sheffield.tour_bijective {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.EdgeClosed T) : Function.Bijective (M.tour T) := by
  have h : ⇑(tourPerm M hM.2.1 T hT) = M.tour T := funext (tourPerm_apply M hM.2.1 T hT)
  rw [← h]
  exact (tourPerm M hM.2.1 T hT).bijective

/-- **l.834 (loop merging)**: replacing the edge of `e` by its dual (or the dual edge by the
edge), i.e. flipping the diagonal of one quadrilateral, changes the loops as follows: if the two
darts `e`, `α e` lie on different loops, the flip decreases the
number of loops by one; if they lie on the same loop, it increases it by one.

FAITHFULNESS NOTE: the paper flips, for each component `C_j` of `𝒯 \ L_0`, the diagonal of the last
triangle of `L_0` adjacent to `C_j`, and says this joins one loop to `L_0`. The general flip
statement is the combinatorial content: loops are cycles of the tour, and a diagonal flip
composes the tour with a transposition of `e` and `α e`. -/
theorem _root_.Sheffield.flip_numLoops {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.EdgeClosed T) (e : D) :
    let T₂ := symmDiff T {e, M.α e}
    (¬ (∃ k, (M.tour T)^[k] e = M.α e) → M.numLoops T₂ + 1 = M.numLoops T) ∧
      ((∃ k, (M.tour T)^[k] e = M.α e) →
        M.numLoops T₂ = M.numLoops T + 1) := by
  intro T₂
  have hfp := hM.1
  have hinv := hM.2.1
  have hne : e ≠ M.α e := fun h => hfp e h.symm
  by_cases he : e ∈ T
  · -- removing the edge
    obtain ⟨hT0, he0, hins⟩ := erase_pair_spec M hinv T hT e he
    set T₀ := (T.erase e).erase (M.α e) with hT₀
    have hae : M.α e ∈ T := hT e he
    have hT2 : T₂ = T₀ := by
      ext x
      simp only [T₂, T₀, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_erase]
      constructor
      · rintro (⟨hx, hx'⟩ | ⟨hx, hx'⟩)
        · push Not at hx'; exact ⟨hx'.2, hx'.1, hx⟩
        · rcases hx with rfl | rfl <;> contradiction
      · rintro ⟨h1, h2, h3⟩; exact Or.inl ⟨h3, by tauto⟩
    rw [hT2]
    set π := tourPerm M hinv T₀ hT0 * swap e (M.α e) with hπ
    have htour : M.tour T = ⇑π := by
      funext d
      rw [← hins]
      exact tour_insert M hinv T₀ hT0 e he0 d
    have hlT : M.numLoops T = Nat.card (Quot fun x y => π x = y) := by
      unfold numLoops; rw [htour]
    have hl0 : M.numLoops T₀ = Nat.card (Quot fun x y => (π * swap e (M.α e)) x = y) := by
      rw [numLoops_eq M hinv T₀ hT0, hπ, mul_assoc, swap_mul_self, mul_one]
    obtain ⟨h1, h2⟩ := rmk_cycles_swap π e (M.α e) hne
    rw [hlT, hl0, htour, ← rmk_eqvGen_iff_iter]
    exact ⟨h2, h1⟩
  · -- adding the edge
    have hae : M.α e ∉ T := alpha_notMem M T hT hinv he
    have hT2 : T₂ = insert e (insert (M.α e) T) := by
      ext x
      simp only [T₂, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨hx, -⟩ | ⟨hx, -⟩)
        · exact Or.inr (Or.inr hx)
        · rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      · rintro (rfl | rfl | hx)
        · exact Or.inr ⟨Or.inl rfl, he⟩
        · exact Or.inr ⟨Or.inr rfl, hae⟩
        · refine Or.inl ⟨hx, ?_⟩
          rintro (rfl | rfl) <;> contradiction
    rw [hT2, numLoops_insert M hinv T hT e he, numLoops_eq M hinv T hT]
    obtain ⟨h1, h2⟩ := rmk_cycles_swap (tourPerm M hinv T hT) e (M.α e) hne
    have hiff : (∃ k, (M.tour T)^[k] e = M.α e) ↔
        EqvGen (fun x y => (tourPerm M hinv T hT) x = y) e (M.α e) := by
      rw [rmk_eqvGen_iff_iter]
      have h : ⇑(tourPerm M hinv T hT) = M.tour T := funext (tourPerm_apply M hinv T hT)
      rw [h]
    rw [hiff]
    exact ⟨h2, h1⟩

/-- **l.834**: the merging procedure stops exactly at a single loop, which divides a spanning tree
from a dual spanning tree: an edge subset has a single loop iff it is a spanning tree. -/
theorem _root_.Sheffield.numLoops_eq_one_iff {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.EdgeClosed T) :
    M.numLoops T = 1 ↔ M.IsSpanningTree T :=
  ⟨spanning_of_loops_one M hM T hT, numLoops_spanningTree M hM T⟩

/-- **l.848**: every cluster (component of `T`) and every dual cluster (component of `T'`) has a
unique loop tracing its outer boundary, except that the root loop `L_0` traces both an outer
cluster and an outer dual cluster. Counted: `#loops = #components(T) + #components(T') - 1`.

FAITHFULNESS NOTE: only this count is stated. The paper's structural claim (each loop `L ≠ L_0` is
the outer boundary of exactly one cluster or one dual cluster, there are two types of loops
according to which side the cluster lies on, and every cluster and dual cluster has a unique
outer-boundary loop) is not formalized; it needs the inside/outside of a loop on the sphere,
which the combinatorial setting does not provide directly (see `claims_not_stated.md`). -/
theorem _root_.Sheffield.numLoops_eq_components {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.EdgeClosed T) :
    (M.numLoops T : ℤ) = M.numComponents T + M.dual.numComponents (Finset.univ \ T) - 1 := by
  obtain ⟨e1, e2⟩ := euler_pair M hM T hT
  have hfp := hM.1
  have hinv := hM.2.1
  have heul := hM.2.2.2
  have hD := card_eq_two_mul_numEdges M hfp hinv
  have hsd : (Finset.univ \ T).card + T.card = Fintype.card D := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T), Finset.card_univ]
  have hsd' : (((Finset.univ \ T).card + T.card : ℕ) : ℤ) = ((2 * M.numEdges : ℕ) : ℤ) := by
    rw [hsd, hD]
  push_cast at hsd'
  linarith

/-- **l.881 (combinatorial identity)**: for a fixed planar map and any edge subset `T`,
`#loops(T) + #V = 2 #components(T) + #edges(T)`. -/
theorem _root_.Sheffield.numLoops_add_numVertices {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.EdgeClosed T) :
    M.numLoops T + M.numVertices = 2 * M.numComponents T + T.card / 2 := by
  obtain ⟨e1, -⟩ := euler_pair M hM T hT
  obtain ⟨k, hk⟩ := even_card M hM.1 hM.2.1 T hT
  rw [hk] at e1 ⊢
  push_cast at e1
  omega

lemma rmk_numLoops_pos {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D] (M : CombMap D)
    (T : Finset D) : 1 ≤ M.numLoops T := by
  unfold numLoops
  have := finite_quot (fun d d' : D => M.tour T d = d')
  have hne : Nonempty (Quot fun d d' : D => M.tour T d = d') :=
    ⟨Quot.mk _ (Classical.arbitrary D)⟩
  exact Nat.one_le_iff_ne_zero.2 (Nat.card_ne_zero.2 ⟨hne, this⟩)

/-- **l.881**: conditionally on the map `M`, the law of the edge set `T` (from the
FK-weighted map law of l.878-881) is the self-dual Fortuin-Kasteleyn random-cluster measure on
`M`: `P(T | M) ∝ q^{#components(T)} (√q)^{#edges(T)}`, with `√q = 2p/(1-p)`.

Formalization: for `p ∈ (0,1)`, `q = (2p/(1-p))^2` and every fixed rooted planar map `(M, r)` with
`n ≥ 1` edges there is a constant `c` (depending on `M`, `r`) such that the conditional probability
that the word `X(1)…X(2n)` (given `X(1,2n) = ∅`) encodes `(M, r, T)` is
`c · q^{#comp(T)} · √q^{#edges(T)}` for every edge subset `T`.

FAITHFULNESS NOTE: the FK random-cluster weight of `T` is `y^{|T|} q^{k(T)}`, and the self-dual
point of a planar map is `y = √q`. The paper's further remark that this model "is in turn related to
the critical `q`-state Potts model" is background (see `Conjectures.lean`). -/
theorem _root_.Sheffield.fk_selfdual_law (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1) (n : ℕ)
    (hn : 1 ≤ n) (M : CombMap (Fin (2 * n))) (r : Fin (2 * n)) (hM : M.IsPlanar) :
    ∃ c : ℝ≥0∞, ∀ T : Finset (Fin (2 * n)), M.EdgeClosed T →
      ProbabilityTheory.cond (mu p) {X | reduce (segment X 1 (2 * n)) = Reduced.empty}
          {X | M.Encodes r T (segment X 1 (2 * n))} =
        c * ENNReal.ofReal ((2 * p / (1 - p)) ^ 2) ^ M.numComponents T *
          ENNReal.ofReal (2 * p / (1 - p)) ^ (T.card / 2) := by
  obtain ⟨c, hc⟩ := fk_weight_map p hp n hn
  set y : ℝ := 2 * p / (1 - p) with hy
  have hy0 : 0 < y := div_pos (by linarith) (by linarith)
  set Y : ℝ≥0∞ := ENNReal.ofReal y with hY
  have hY0 : Y ≠ 0 := by simp [hY, hy0]
  have hYt : Y ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨c * (Y ^ (M.numVertices + 1))⁻¹, fun T hT => ?_⟩
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  rw [hc M r T hM hT]
  have hid := numLoops_add_numVertices M hM T hT
  have hl1 := rmk_numLoops_pos M T
  have hsq : ENNReal.ofReal (y ^ 2) = Y ^ 2 := by
    rw [hY, ENNReal.ofReal_pow hy0.le]
  have he : 2 * M.numComponents T + T.card / 2 = (M.numLoops T - 1) + (M.numVertices + 1) := by
    omega
  have hpow : Y ^ (M.numVertices + 1) ≠ 0 := pow_ne_zero _ hY0
  have hpowt : Y ^ (M.numVertices + 1) ≠ ∞ := ENNReal.pow_ne_top hYt
  have key : (Y ^ (M.numVertices + 1))⁻¹ * (Y ^ 2) ^ M.numComponents T * Y ^ (T.card / 2) =
      Y ^ (M.numLoops T - 1) := by
    calc (Y ^ (M.numVertices + 1))⁻¹ * (Y ^ 2) ^ M.numComponents T * Y ^ (T.card / 2)
        = (Y ^ (M.numVertices + 1))⁻¹ * Y ^ (2 * M.numComponents T + T.card / 2) := by
          rw [mul_assoc, ← pow_mul, ← pow_add]
      _ = (Y ^ (M.numVertices + 1))⁻¹ * (Y ^ (M.numVertices + 1) * Y ^ (M.numLoops T - 1)) := by
          rw [he, pow_add Y (M.numLoops T - 1) (M.numVertices + 1), mul_comm (Y ^ (M.numLoops T - 1))]
      _ = Y ^ (M.numLoops T - 1) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hpow hpowt, one_mul]
  rw [hsq, ← key]
  ring

/-! ## Worked examples -/

/-- **l.200-212**: the reduced words `X(1,k)`, `k = 1, …, 9`, of the forward example. -/
theorem _root_.Sheffield.example_forward :
    (List.range 9).map (fun k => reduce (exampleWord.take (k + 1))) =
      [⟨[], [.C]⟩, ⟨[], [.C, .H]⟩, ⟨[], [.H]⟩, ⟨[.ord .C], [.H]⟩, ⟨[.ord .C], []⟩,
        ⟨[.ord .C, .ord .C], []⟩, ⟨[.ord .C, .ord .C], [.C]⟩, ⟨[.ord .C, .ord .C, .ord .H], [.C]⟩,
        ⟨[.ord .C, .ord .C, .ord .H], [.C, .H]⟩] := by
  decide

/-- **l.223-235**: the reduced words `X(-k,0)`, `k = 0, …, 8`, of the backward example. -/
theorem _root_.Sheffield.example_backward :
    (List.range 9).map (fun k => reduce (exampleBackward.take (k + 1)).reverse) =
      [⟨[.ord .C], []⟩, ⟨[.ord .C], [.H]⟩, ⟨[.ord .C], [.H, .H]⟩, ⟨[], [.H, .H]⟩,
        ⟨[.flex], [.H, .H]⟩, ⟨[.ord .C, .flex], [.H, .H]⟩, ⟨[.ord .C], [.H, .H]⟩,
        ⟨[], [.H, .H]⟩, ⟨[], [.C, .H, .H]⟩] := by
  decide

/-- **l.277**: in the forward example, the matches inside `{1, …, 9}` are exactly `φ(3) = 1` and
`φ(5) = 2` (0-indexed: `(0, 2)` and `(1, 4)`); all other symbols are matched outside. -/
theorem _root_.Sheffield.example_matches : (matchRun exampleWord).pairs = [(0, 2), (1, 4)] := by
  decide

/-- **l.810, l.845**: the two figure words are valid encodings: words of length `2n = 32` with
`W̄ = ∅`; the first has no `F` (a spanning tree), the second has `5` symbols `F` (so its map has
`6` loops by `encodes_statistics`). -/
theorem _root_.Sheffield.figure_words :
    (figureTreeWord.length = 32 ∧ Sym.flex ∉ figureTreeWord ∧
        reduce figureTreeWord = Reduced.empty) ∧
      (figureLoopsWord.length = 32 ∧ figureLoopsWord.count .flex = 5 ∧
        reduce figureLoopsWord = Reduced.empty) := by
  decide

/-! ## Parameter relations -/

/-- **Abstract l.133**: under `p = √q/(2+√q)` the phase transition `p = 1/2` is at `q = 4`, and
`p < 1/2` iff `q < 4`. -/
theorem _root_.Sheffield.phase_transition_q (q : ℝ) (hq : 0 ≤ q) :
    (Real.sqrt q / (2 + Real.sqrt q) = 1 / 2 ↔ q = 4) ∧
      (Real.sqrt q / (2 + Real.sqrt q) < 1 / 2 ↔ q < 4) := by
  have hs0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hs2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
  have hpos : 0 < 2 + Real.sqrt q := by linarith
  constructor
  · rw [div_eq_iff hpos.ne']
    constructor
    · intro h; nlinarith
    · intro h
      have : (Real.sqrt q - 2) * (Real.sqrt q + 2) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h1 | h1 <;> nlinarith
  · rw [div_lt_iff₀ hpos]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith

/-- **l.921 (footnote)**: the parameter matching of Duplantier-Miller-Sheffield. For
`κ ∈ (4, 8]`, put `q = 2 + 2 cos(8π/κ)`, `γ = √(16/κ)` and `p = √q/(2+√q)`. Then
`q ∈ [0, 4)`, `γ ∈ [√2, 2)`, `p ∈ [0, 1/2)`; `κ = 8` corresponds to `p = 0`. Moreover
`p/(1-p) = -cos(4π/κ)`, and this is the correlation of the two coordinates `L = (B² + B¹)/2`,
`R = (B² - B¹)/2` of the limit of Theorem T1 (`Var B¹_t = α t`, `α = 1 - 2p`), which is
`(1-α)/(1+α)`.

FAITHFULNESS NOTE: the footnote only lists the relations and ranges; that the ranges correspond
and the correlation identity are elementary consequences that we state explicitly (the DMS theorem
itself, identifying the limit with CLE-decorated LQG, is background, see `Conjectures.lean`). -/
theorem _root_.Sheffield.dms_parameters (κ : ℝ) (hκ : 4 < κ) (hκ8 : κ ≤ 8) :
    let q := 2 + 2 * Real.cos (8 * Real.pi / κ)
    let γ := Real.sqrt (16 / κ)
    let p := Real.sqrt q / (2 + Real.sqrt q)
    (0 ≤ q ∧ q < 4) ∧ (Real.sqrt 2 ≤ γ ∧ γ < 2) ∧ (0 ≤ p ∧ p < 1 / 2) ∧
      (κ = 8 ↔ p = 0) ∧ p / (1 - p) = -Real.cos (4 * Real.pi / κ) ∧
      (1 - alpha p) / (1 + alpha p) = p / (1 - p) := by
  intro q γ p
  have hκ0 : 0 < κ := by linarith
  have hpi := Real.pi_pos
  set θ := 4 * Real.pi / κ with hθ
  have hθ1 : Real.pi / 2 ≤ θ := by
    rw [hθ, le_div_iff₀ hκ0]; nlinarith
  have hθ2 : θ < Real.pi := by
    rw [hθ, div_lt_iff₀ hκ0]; nlinarith
  set c := Real.cos θ with hc
  have hc0 : c ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hθ1 (by linarith)
  have hc1 : -1 < c := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ θ) le_rfl hθ2
    rwa [Real.cos_pi] at this
  have hq : q = (-2 * c) ^ 2 := by
    show 2 + 2 * Real.cos (8 * Real.pi / κ) = _
    have : 8 * Real.pi / κ = 2 * θ := by rw [hθ]; ring
    rw [this, Real.cos_two_mul]; ring
  have hsq : Real.sqrt q = -2 * c := by rw [hq]; exact Real.sqrt_sq (by linarith)
  have hp : p = -c / (1 - c) := by
    show Real.sqrt q / (2 + Real.sqrt q) = _
    rw [hsq]
    have : (2 : ℝ) + -2 * c = 2 * (1 - c) := by ring
    rw [this, show -2 * c = 2 * (-c) by ring, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have h1c : 0 < 1 - c := by linarith
  have hp0 : 0 ≤ p := by rw [hp]; exact div_nonneg (by linarith) h1c.le
  have hp12 : p < 1 / 2 := by rw [hp, div_lt_iff₀ h1c]; linarith
  have h1p : 0 < 1 - p := by linarith
  refine ⟨⟨by rw [hq]; positivity, by rw [hq]; nlinarith⟩, ⟨?_, ?_⟩, ⟨hp0, hp12⟩, ?_, ?_, ?_⟩
  · exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hκ0]; linarith)
  · rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by rw [div_lt_iff₀ hκ0]; linarith)
  · constructor
    · intro h8
      have : θ = Real.pi / 2 := by rw [hθ, h8]; ring
      rw [hp, hc, this, Real.cos_pi_div_two]; simp
    · intro h0
      rw [hp, div_eq_zero_iff] at h0
      have hc' : c = 0 := by rcases h0 with h | h <;> linarith
      by_contra h8
      have hlt : Real.pi / 2 < θ := by
        rcases hθ1.lt_or_eq with h | h
        · exact h
        · exfalso; apply h8
          have : 4 * Real.pi / κ = Real.pi / 2 := h.symm
          field_simp at this
          linarith
      have := Real.cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith)
      linarith
  · rw [hp]
    field_simp
    ring
  · have ha : alpha p = 1 - 2 * p := by unfold alpha; exact max_eq_left (by linarith)
    rw [ha]
    have h2 : (1 + (1 - 2 * p)) ≠ 0 := by linarith
    field_simp
    ring

/-! ## Contours -/

lemma rmk_disc_eq (s : Sym) : s.disc = s.hVal - s.cVal := by
  match s with
  | .burger .C => rfl
  | .burger .H => rfl
  | .order .C => rfl
  | .order .H => rfl
  | .flex => rfl

lemma rmk_cnt_eq (s : Sym) (hs : s ≠ .flex) : s.cnt = s.hVal + s.cVal := by
  match s, hs with
  | .burger .C, _ => rfl
  | .burger .H, _ => rfl
  | .order .C, _ => rfl
  | .order .H, _ => rfl
  | .flex, h => exact absurd rfl h

/-! ## (a) The triangulation `T ∪ T' ∪ Q` -/

section Tri

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (T : Finset D)

local notation "L" e => (Sum.inl (Sum.inl e) : (_ ⊕ _) ⊕ _)
local notation "R" e => (Sum.inl (Sum.inr e) : (_ ⊕ _) ⊕ _)
local notation "G" d => (Sum.inr d : (_ ⊕ _) ⊕ _)

lemma rmk_sameCycle_iff {A : Type*} [Finite A] (π : Perm A) (a b : A) :
    π.SameCycle a b ↔ EqvGen (fun x y => π x = y) a b := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    rw [← hi, ← Equiv.Perm.iterate_eq_pow]
    exact iter_rel _ a i
  · intro h
    induction h with
    | rel x y hxy => exact ⟨1, by simp [hxy]⟩
    | refl x => exact Equiv.Perm.SameCycle.refl _ _
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

lemma rmk_tri_σ_L (e : D) : (M.tri T).σ (L e) =
    if M.σ e ∈ T then (G (M.σ e)) else (L (M.σ e)) := rfl
lemma rmk_tri_σ_R (e : D) : (M.tri T).σ (R e) =
    if e ∈ T then (R (M.σ⁻¹ (M.α e))) else (G e) := rfl
lemma rmk_tri_σ_G (d : D) : (M.tri T).σ (G d) =
    if d ∈ T then (L d) else (R (M.σ⁻¹ (M.α d))) := rfl
lemma rmk_tri_α_L (e : D) : (M.tri T).α (L e) = (R e) := rfl
lemma rmk_tri_α_R (e : D) : (M.tri T).α (R e) = (L e) := rfl
lemma rmk_tri_α_G (d : D) : (M.tri T).α (G d) = (G (M.α d)) := rfl

lemma rmk_φ_L (e : D) : (M.tri T).facePerm (L e) =
    if e ∈ T then (R (M.σ⁻¹ (M.α e))) else (G e) := rfl
lemma rmk_φ_R (e : D) : (M.tri T).facePerm (R e) =
    if M.σ e ∈ T then (G (M.σ e)) else (L (M.σ e)) := rfl
lemma rmk_φ_G (d : D) : (M.tri T).facePerm (G d) =
    if M.α d ∈ T then (L (M.α d)) else (R (M.σ⁻¹ (M.α (M.α d)))) := rfl

/-- The diagonal (edge of `T ∪ T'`) of the triangle of a dart. -/
def rmkDiag : (D ⊕ D) ⊕ D → D
  | .inl (.inl e) => if e ∈ T then M.α e else e
  | .inl (.inr e) => M.σ e
  | .inr d => d

variable {M T}
variable (hinv : ∀ d, M.α (M.α d) = d) (hT : M.EdgeClosed T)
include hinv hT

lemma rmk_memT_alpha (d : D) : M.α d ∈ T ↔ d ∈ T :=
  ⟨fun h => by simpa [hinv] using hT _ h, fun h => hT d h⟩

lemma rmk_diag_φ (x : (D ⊕ D) ⊕ D) : rmkDiag M T ((M.tri T).facePerm x) = rmkDiag M T x := by
  rcases x with (e | e) | d
  · rw [rmk_φ_L]; by_cases h : e ∈ T <;> simp [h, rmkDiag]
  · rw [rmk_φ_R]; by_cases h : M.σ e ∈ T <;> simp [h, rmkDiag]
  · rw [rmk_φ_G]; by_cases h : M.α d ∈ T <;> simp [h, rmkDiag, hinv]

lemma rmk_φG_cases (d : D) :
    (d ∈ T → (M.tri T).facePerm (G d) = (L (M.α d)) ∧
        (M.tri T).facePerm (L (M.α d)) = (R (M.σ⁻¹ d)) ∧
        (M.tri T).facePerm (R (M.σ⁻¹ d)) = (G d)) ∧
      (d ∉ T → (M.tri T).facePerm (G d) = (R (M.σ⁻¹ d)) ∧
        (M.tri T).facePerm (R (M.σ⁻¹ d)) = (L d) ∧
        (M.tri T).facePerm (L d) = (G d)) := by
  have ha := rmk_memT_alpha hinv hT d
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => ⟨?_, ?_, ?_⟩⟩
  · rw [rmk_φ_G, if_pos (ha.2 h)]
  · rw [rmk_φ_L, if_pos (ha.2 h), hinv]
  · rw [rmk_φ_R]; simp [h]
  · rw [rmk_φ_G, if_neg (fun h' => h (ha.1 h')), hinv]
  · rw [rmk_φ_R]; simp [h]
  · rw [rmk_φ_L, if_neg h]

lemma rmk_φ3_G (d : D) : ((M.tri T).facePerm)^[3] (G d) = (G d) := by
  obtain ⟨h1, h2⟩ := rmk_φG_cases hinv hT d
  by_cases h : d ∈ T
  · obtain ⟨a, b, c⟩ := h1 h
    simp only [Function.iterate_succ, Function.comp, Function.iterate_zero, id, a, b, c]
  · obtain ⟨a, b, c⟩ := h2 h
    simp only [Function.iterate_succ, Function.comp, Function.iterate_zero, id, a, b, c]

lemma rmk_orbit_cover (x : (D ⊕ D) ⊕ D) :
    ∃ m < 3, ((M.tri T).facePerm)^[m] (G (rmkDiag M T x)) = x := by
  rcases x with (e | e) | d
  · by_cases h : e ∈ T
    · obtain ⟨a, -, -⟩ := (rmk_φG_cases hinv hT (M.α e)).1 ((rmk_memT_alpha hinv hT e).2 h)
      refine ⟨1, by norm_num, ?_⟩
      simp only [rmkDiag, if_pos h, Function.iterate_one, a, hinv]
    · obtain ⟨a, b, -⟩ := (rmk_φG_cases hinv hT e).2 h
      refine ⟨2, by norm_num, ?_⟩
      simp only [rmkDiag, if_neg h, Function.iterate_succ, Function.comp, Function.iterate_zero,
        id, a, b]
  · by_cases h : M.σ e ∈ T
    · obtain ⟨a, b, -⟩ := (rmk_φG_cases hinv hT (M.σ e)).1 h
      refine ⟨2, by norm_num, ?_⟩
      simp only [rmkDiag, Function.iterate_succ, Function.comp, Function.iterate_zero, id, a, b]
      simp
    · obtain ⟨a, -, -⟩ := (rmk_φG_cases hinv hT (M.σ e)).2 h
      refine ⟨1, by norm_num, ?_⟩
      simp only [rmkDiag, Function.iterate_one, a]
      simp
  · exact ⟨0, by norm_num, rfl⟩

lemma rmk_φ3 (x : (D ⊕ D) ⊕ D) : ((M.tri T).facePerm)^[3] x = x := by
  obtain ⟨m, -, hm⟩ := rmk_orbit_cover hinv hT x
  rw [← hm, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
    rmk_φ3_G hinv hT]

lemma rmk_φ_ne (x : (D ⊕ D) ⊕ D) : (M.tri T).facePerm x ≠ x := by
  rcases x with (e | e) | d
  · rw [rmk_φ_L]; split_ifs <;> simp
  · rw [rmk_φ_R]; split_ifs <;> simp
  · rw [rmk_φ_G]; split_ifs <;> simp

lemma rmk_iter_G_isRight (d : D) (k : ℕ) (hk : k < 6) :
    ((((M.tri T).facePerm)^[k] (G d)).isRight ↔ k % 3 = 0) := by
  obtain ⟨h1, h2⟩ := rmk_φG_cases hinv hT d
  have h3 := rmk_φ3_G hinv hT d
  set φ := (M.tri T).facePerm
  have e1 : (φ (G d)).isRight = false := by
    by_cases h : d ∈ T
    · rw [(h1 h).1]; rfl
    · rw [(h2 h).1]; rfl
  have e2 : (φ (φ (G d))).isRight = false := by
    by_cases h : d ∈ T
    · rw [(h1 h).1, (h1 h).2.1]; rfl
    · rw [(h2 h).1, (h2 h).2.1]; rfl
  interval_cases k
  · simp
  · show (φ (G d)).isRight ↔ _; simp [e1]
  · show (φ (φ (G d))).isRight ↔ _; simp [e2]
  · simp [h3]
  · rw [show 4 = 1 + 3 by rfl, Function.iterate_add_apply, h3]
    show (φ (G d)).isRight ↔ _; simp [e1]
  · rw [show 5 = 2 + 3 by rfl, Function.iterate_add_apply, h3]
    show (φ (φ (G d))).isRight ↔ _; simp [e2]

lemma rmk_eqvGen_diag {x y : (D ⊕ D) ⊕ D}
    (h : EqvGen (fun x y => (M.tri T).facePerm x = y) x y) : rmkDiag M T x = rmkDiag M T y := by
  induction h with
  | rel x y hxy => rw [← hxy, rmk_diag_φ hinv hT]
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

lemma rmk_eqvGen_G (x : (D ⊕ D) ⊕ D) :
    EqvGen (fun x y => (M.tri T).facePerm x = y) (G (rmkDiag M T x)) x := by
  obtain ⟨m, -, hm⟩ := rmk_orbit_cover hinv hT x
  have := iter_rel (⇑(M.tri T).facePerm) (G (rmkDiag M T x)) m
  rwa [hm] at this

omit hinv hT in
lemma rmk_numFaces_def : (M.tri T).numFaces =
    Nat.card (Quot fun x y : (D ⊕ D) ⊕ D => (M.tri T).facePerm x = y) := rfl

lemma rmk_tri_numFaces : (M.tri T).numFaces = Fintype.card D := by
  rw [rmk_numFaces_def]
  have e1 : Nat.card (Quot fun x y : (D ⊕ D) ⊕ D => (M.tri T).facePerm x = y) =
      Nat.card (Quot fun a b : D => a = b) :=
    card_quot_eq (rmkDiag M T) (fun d => G d)
      (fun a b hab => by rw [← hab, rmk_diag_φ hinv hT]; exact EqvGen.refl _)
      (fun a b hab => by rw [hab]; exact EqvGen.refl _)
      (fun a => rmk_eqvGen_G hinv hT a) (fun b => EqvGen.refl _)
  rw [e1]
  have e2 : (Quot fun a b : D => a = b) ≃ D :=
    { toFun := Quot.lift id (fun a b h => h)
      invFun := Quot.mk _
      left_inv := fun x => by induction x using Quot.ind; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e2, Nat.card_eq_fintype_card]

omit hT in
lemma rmk_tri_fp (hfp : ∀ d, M.α d ≠ d) (x : (D ⊕ D) ⊕ D) : (M.tri T).α x ≠ x := by
  rcases x with (e | e) | d
  · simp [rmk_tri_α_L]
  · simp [rmk_tri_α_R]
  · rw [rmk_tri_α_G]; simpa using hfp d

omit hT in
lemma rmk_tri_inv (x : (D ⊕ D) ⊕ D) : (M.tri T).α ((M.tri T).α x) = x := by
  rcases x with (e | e) | d
  · rfl
  · rfl
  · rw [rmk_tri_α_G, rmk_tri_α_G, hinv]

/-- The map from triangulation darts to `Q`-darts (diagonal darts go to their vertex). -/
def rmkToQ (T : Finset D) : (D ⊕ D) ⊕ D → D ⊕ D
  | .inl x => x
  | .inr d => if d ∈ T then .inl d else .inr d

omit hinv hT in
lemma rmk_toQ_step (a : (D ⊕ D) ⊕ D) :
    EqvGen (fun x y => M.quad.σ x = y) (rmkToQ T a) (rmkToQ T ((M.tri T).σ a)) := by
  rcases a with (e | e) | d
  · rw [rmk_tri_σ_L]
    by_cases h : M.σ e ∈ T
    · rw [if_pos h]; exact EqvGen.rel _ _ (by simp [rmkToQ, h, quad])
    · rw [if_neg h]; exact EqvGen.rel _ _ (by simp [rmkToQ, quad])
  · rw [rmk_tri_σ_R]
    by_cases h : e ∈ T
    · rw [if_pos h]; exact EqvGen.rel _ _ (by simp [rmkToQ, quad, Perm.mul_apply])
    · rw [if_neg h]; simp only [rmkToQ, if_neg h]; exact EqvGen.refl _
  · rw [rmk_tri_σ_G]
    by_cases h : d ∈ T
    · rw [if_pos h]; simp only [rmkToQ, if_pos h]; exact EqvGen.refl _
    · rw [if_neg h]; simp only [rmkToQ, if_neg h]
      exact EqvGen.rel _ _ (by simp [quad, Perm.mul_apply])

omit hinv hT in
lemma rmk_ofQ_step (a : D ⊕ D) :
    EqvGen (fun x y => (M.tri T).σ x = y) (.inl a) (.inl (M.quad.σ a)) := by
  rcases a with e | e
  · by_cases h : M.σ e ∈ T
    · refine EqvGen.trans _ (G (M.σ e)) _ (EqvGen.rel _ _ ?_) (EqvGen.rel _ _ ?_)
      · rw [rmk_tri_σ_L, if_pos h]
      · rw [rmk_tri_σ_G, if_pos h]; rfl
    · exact EqvGen.rel _ _ (by rw [rmk_tri_σ_L, if_neg h]; rfl)
  · by_cases h : e ∈ T
    · exact EqvGen.rel _ _ (by rw [rmk_tri_σ_R, if_pos h]; rfl)
    · refine EqvGen.trans _ (G e) _ (EqvGen.rel _ _ ?_) (EqvGen.rel _ _ ?_)
      · rw [rmk_tri_σ_R, if_neg h]
      · rw [rmk_tri_σ_G, if_neg h]; rfl

omit hinv hT in
lemma rmk_toQ_back (a : (D ⊕ D) ⊕ D) :
    EqvGen (fun x y => (M.tri T).σ x = y) (.inl (rmkToQ T a)) a := by
  rcases a with x | d
  · exact EqvGen.refl _
  · by_cases h : d ∈ T
    · simp only [rmkToQ, if_pos h]
      exact EqvGen.symm _ _ (EqvGen.rel _ _ (by rw [rmk_tri_σ_G, if_pos h]))
    · simp only [rmkToQ, if_neg h]
      exact EqvGen.rel _ _ (by rw [rmk_tri_σ_R, if_neg h])

omit hinv hT in
/-- Vertices of the triangulation = vertices of `Q`. -/
def rmkVertEquiv : Vert (M.tri T) ≃ Vert M.quad :=
  quotEquiv (rmkToQ T) (fun x => .inl x)
    (fun a b hab => by rw [← hab]; exact rmk_toQ_step a)
    (fun a b hab => by rw [← hab]; exact rmk_ofQ_step a)
    (fun a => rmk_toQ_back a) (fun b => EqvGen.refl _)

omit hinv hT in
lemma rmk_vert_inl_iff (x y : D ⊕ D) :
    EqvGen (fun a b => (M.tri T).σ a = b) (.inl x) (.inl y) ↔
      EqvGen (fun a b => M.quad.σ a = b) x y := by
  constructor
  · intro h
    have := congrArg (rmkVertEquiv (M := M) (T := T)) (Quot.eqvGen_sound h)
    exact Quot.eqvGen_exact this
  · intro h
    have h' : (rmkVertEquiv (M := M) (T := T)) (Quot.mk _ (.inl x)) =
        (rmkVertEquiv (M := M) (T := T)) (Quot.mk _ (.inl y)) := Quot.eqvGen_sound h
    exact Quot.eqvGen_exact ((rmkVertEquiv (M := M) (T := T)).injective h')

end Tri

/-- **U9, part (d)** (l.808, triangulation). For a planar map `M` and *any* edge subset `T` (with
`T'` the duals of the edges not in `T`), the map `T ∪ T' ∪ Q` is a planar triangulation:
1. it is a planar map;
2. every face has degree `3`;
3. it has `2n` faces and `3n` edges, where `n = #edges(M)`;
4. its vertex set is `V ∪ F`: it has `#V + #F` vertices, and two `Q`-darts lie at the same vertex
   of the triangulation iff they lie at the same vertex of `Q`;
5. each triangle contains exactly one edge of `T ∪ T'` (and hence two edges of `Q`);
6. the `T`-diagonal of an edge `d ∈ T` starts at the vertex of `d` (the vertex of the `Q`-dart
   `inl d`), and the `T'`-diagonal of an edge `d ∉ T` starts at the face vertex of the `Q`-dart
   `inr d`.

FAITHFULNESS NOTE: the paper states this for a spanning tree `T` (l.808), and uses it for an
arbitrary edge subset at l.826-830 ("the set `𝒯` of triangles in `T ∪ T' ∪ Q`"). We state it for
an arbitrary edge subset, which covers both. The triangulation is built combinatorially (a
rotation system), which is our standing replacement for "embedded in the sphere". Brute-force
checked for all planar maps with at most 4 edges and all edge subsets. -/
theorem _root_.Sheffield.triangulation_spec {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.EdgeClosed T) :
    (M.tri T).IsPlanar ∧
      (∀ x, Function.minimalPeriod (M.tri T).facePerm x = 3) ∧
      (M.tri T).numFaces = 2 * M.numEdges ∧
      (M.tri T).numEdges = 3 * M.numEdges ∧
      (M.tri T).numVertices = M.numVertices + M.numFaces ∧
      (∀ x y : D ⊕ D, ((M.tri T).σ).SameCycle (.inl x) (.inl y) ↔ (M.quad.σ).SameCycle x y) ∧
      (∀ x, ∃! m, m < 3 ∧ (((M.tri T).facePerm)^[m] x).isRight) ∧
      (∀ d ∈ T, ((M.tri T).σ).SameCycle (.inr d) (.inl (.inl d))) ∧
      (∀ d ∉ T, ((M.tri T).σ).SameCycle (.inr d) (.inl (.inr d))) := by
  obtain ⟨hfp, hinv, hconn, heul⟩ := hM
  have hQ := quad_isPlanar M ⟨hfp, hinv, hconn, heul⟩
  have hD := card_eq_two_mul_numEdges M hfp hinv
  -- faces
  have hF : (M.tri T).numFaces = 2 * M.numEdges := by rw [rmk_tri_numFaces hinv hT, hD]
  -- vertices
  have hV : (M.tri T).numVertices = M.numVertices + M.numFaces := by
    rw [← hQ.2.2.2.1]
    exact Nat.card_congr (rmkVertEquiv (M := M) (T := T))
  -- edges
  have hE : (M.tri T).numEdges = 3 * M.numEdges := by
    unfold numEdges
    show Nat.card (Quot fun x y => (Equiv.sumCongr M.quad.α M.α) x = y) = _
    rw [Nat.card_congr (quotSumEquiv M.quad.α M.α), Nat.card_sum]
    have hq := card_eq_two_mul_numEdges M.quad (quad_fp M) (quad_inv M)
    rw [Fintype.card_sum, hD] at hq
    have : Nat.card (Quot fun x y : D ⊕ D => M.quad.α x = y) = M.quad.numEdges := rfl
    rw [this]
    have : Nat.card (Quot fun x y : D => M.α x = y) = M.numEdges := rfl
    rw [this]
    omega
  -- connectivity
  have hC : (M.tri T).IsConnected := by
    unfold CombMap.IsConnected
    rw [card_quot_eq_one_iff]
    obtain ⟨⟨d0⟩, hall⟩ := card_quot_eq_one_iff.1 hQ.1.2.2.1
    refine ⟨⟨.inl d0⟩, ?_⟩
    have hlift : ∀ x y : D ⊕ D, EqvGen (fun a b => M.quad.σ a = b ∨ M.quad.α a = b) x y →
        EqvGen (fun a b => (M.tri T).σ a = b ∨ (M.tri T).α a = b) (.inl x) (.inl y) := by
      intro x y h
      induction h with
      | rel x y hxy =>
        rcases hxy with h | h
        · rw [← h]
          exact eqvGen_of_imp (fun a b hab => EqvGen.rel _ _ (Or.inl hab)) (rmk_ofQ_step x)
        · rw [← h]; exact EqvGen.rel _ _ (Or.inr rfl)
      | refl x => exact EqvGen.refl _
      | symm x y _ ih => exact EqvGen.symm _ _ ih
      | trans x y z _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
    have hback : ∀ a : (D ⊕ D) ⊕ D,
        EqvGen (fun a b => (M.tri T).σ a = b ∨ (M.tri T).α a = b) (.inl (rmkToQ T a)) a :=
      fun a => eqvGen_of_imp (fun a b hab => EqvGen.rel _ _ (Or.inl hab)) (rmk_toQ_back a)
    intro a b
    exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (hback a))
      (EqvGen.trans _ _ _ (hlift _ _ (hall _ _)) (hback b))
  refine ⟨⟨rmk_tri_fp hinv hfp, rmk_tri_inv hinv, hC, ?_⟩, ?_, hF, hE, hV, ?_, ?_, ?_, ?_⟩
  · rw [hV, hE, hF]; push_cast; linarith
  · intro x
    exact Function.minimalPeriod_eq_prime (p := 3) (rmk_φ3 hinv hT x) (rmk_φ_ne hinv hT x)
  · intro x y
    rw [rmk_sameCycle_iff, rmk_sameCycle_iff]
    exact rmk_vert_inl_iff x y
  · intro x
    obtain ⟨j, hj, hjx⟩ := rmk_orbit_cover hinv hT x
    set d := rmkDiag M T x
    have key : ∀ m, m < 3 → ((((M.tri T).facePerm)^[m] x).isRight ↔ (m + j) % 3 = 0) := by
      intro m hm
      rw [← hjx, ← Function.iterate_add_apply]
      exact rmk_iter_G_isRight hinv hT d (m + j) (by omega)
    refine ⟨(3 - j) % 3, ⟨by omega, (key _ (by omega)).2 (by omega)⟩, ?_⟩
    rintro m ⟨hm, hr⟩
    have := (key m hm).1 hr
    omega
  · intro d hd
    rw [rmk_sameCycle_iff]
    exact EqvGen.rel _ _ (by rw [rmk_tri_σ_G, if_pos hd])
  · intro d hd
    rw [rmk_sameCycle_iff]
    exact EqvGen.symm _ _ (EqvGen.rel _ _ (by rw [rmk_tri_σ_R, if_neg hd]))

/-- **U9, part (e)** (l.808, l.826). The tour passes through the triangles of `T ∪ T' ∪ Q` one at a
time, crossing only `Q`-edges. The tour is at dart `d` when it crosses the `Q`-edge of the corner
between `σ⁻¹ d` and `d`, i.e. the `Q`-edge `{inl (σ⁻¹ d), inr (σ⁻¹ d)}` (in the convention of
`CombMap.quad` the `Q`-edge of `e` sits in the corner between `e` and `σ e`). Then:
1. the step from `d` to `tour d` goes through one triangle, which contains both `Q`-edges (the
   triangle of the face dart `inl (inr (σ⁻¹ d))` contains the vertex dart `inl (inl (σ⁻¹ (tour d)))`);
2. its third edge is the diagonal (`T`- or `T'`-edge) of the edge of `d`, so the tour never crosses
   an edge of `T` or `T'`, and the triangle lies in the quadrilateral of the edge of `d`;
3. different steps go through different triangles, and every triangle is the triangle of some
   step: each triangle is traversed exactly once.

FAITHFULNESS NOTE: stated for an arbitrary edge subset (the loops of l.826); for a spanning tree the
tour is a single cycle (`tour_single_cycle`), which is the situation of l.808. -/
theorem _root_.Sheffield.tour_triangles {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.EdgeClosed T) :
    (∀ d, ((M.tri T).facePerm).SameCycle (.inl (.inr (M.σ⁻¹ d)))
        (.inl (.inl (M.σ⁻¹ (M.tour T d))))) ∧
      (∀ d, ((M.tri T).facePerm).SameCycle (.inl (.inr (M.σ⁻¹ d))) (.inr d)) ∧
      (∀ d d', ((M.tri T).facePerm).SameCycle (.inl (.inr (M.σ⁻¹ d))) (.inl (.inr (M.σ⁻¹ d'))) →
        d = d') ∧
      (∀ x, ∃ d, ((M.tri T).facePerm).SameCycle (.inl (.inr (M.σ⁻¹ d))) x) := by
  have hinv := hM.2.1
  have hstepG : ∀ d, EqvGen (fun x y => (M.tri T).facePerm x = y)
      (.inl (.inr (M.σ⁻¹ d))) (.inr d) := by
    intro d
    obtain ⟨h1, h2⟩ := rmk_φG_cases hinv hT d
    by_cases h : d ∈ T
    · exact EqvGen.rel _ _ (h1 h).2.2
    · exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (h2 h).2.1) (EqvGen.rel _ _ (h2 h).2.2)
  refine ⟨fun d => ?_, fun d => (rmk_sameCycle_iff _ _ _).2 (hstepG d), fun d d' h => ?_,
    fun x => ⟨rmkDiag M T x, ?_⟩⟩
  · rw [rmk_sameCycle_iff]
    obtain ⟨h1, h2⟩ := rmk_φG_cases hinv hT d
    by_cases h : d ∈ T
    · have : M.σ⁻¹ (M.tour T d) = M.α d := by simp [tour, h]
      rw [this]
      exact EqvGen.trans _ _ _ (hstepG d) (EqvGen.rel _ _ (h1 h).1)
    · have : M.σ⁻¹ (M.tour T d) = d := by simp [tour, h]
      rw [this]
      exact EqvGen.rel _ _ (h2 h).2.1
  · rw [rmk_sameCycle_iff] at h
    have := rmk_eqvGen_diag hinv hT h
    simpa [rmkDiag] using this
  · rw [rmk_sameCycle_iff]
    exact EqvGen.trans _ _ _ (hstepG _) (rmk_eqvGen_G hinv hT x)

/-! ## The phase transition and the contour walks -/

lemma rmk_coord_iIndep (p : unitInterval) : iIndepFun (fun (i : ℤ) (X : Seq) => X i) (mu p) := by
  unfold mu
  exact iIndepFun_infinitePi (P := fun _ : ℤ => symLaw p) (X := fun _ => id)
    (fun _ => measurable_id)

lemma rmk_map_eval (p : unitInterval) (k : ℤ) : (mu p).map (fun X : Seq => X k) = symLaw p := by
  unfold mu
  exact Measure.infinitePi_map_eval _ k

lemma rmk_integral_cnt (p : unitInterval) (k : ℤ) : ∫ X, (((X k).cnt : ℤ) : ℝ) ∂(mu p) = 0 := by
  have hm : Measurable fun X : Seq => X k := measurable_pi_apply k
  rw [← Var.integral_cnt_symLaw p, ← rmk_map_eval p k,
    integral_map hm.aemeasurable (Measurable.of_discrete).aestronglyMeasurable]

lemma rmk_cnt_sq (s : Sym) : (((s.cnt : ℤ) : ℝ)) ^ 2 = 1 := by
  match s with
  | .burger _ => norm_num [Sym.cnt]
  | .order _ => norm_num [Sym.cnt]
  | .flex => norm_num [Sym.cnt]

lemma rmk_memLp_cnt (p : unitInterval) (k : ℤ) :
    MemLp (fun X : Seq => (((X k).cnt : ℤ) : ℝ)) 2 (mu p) := by
  have hm : Measurable (fun X : Seq => (((X k).cnt : ℤ) : ℝ)) :=
    (Measurable.of_discrete (f := fun s : Sym => ((s.cnt : ℤ) : ℝ))).comp (measurable_pi_apply k)
  refine (MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun X => ?_)).mono_exponent
    le_top
  have h := rmk_cnt_sq (X k)
  rw [Real.norm_eq_abs]
  nlinarith [abs_nonneg (((X k).cnt : ℤ) : ℝ), sq_abs (((X k).cnt : ℤ) : ℝ)]

lemma rmk_variance_cnt (p : unitInterval) (k : ℤ) :
    variance (fun X : Seq => (((X k).cnt : ℤ) : ℝ)) (mu p) = 1 := by
  rw [variance_eq_sub (rmk_memLp_cnt p k)]
  have h1 : (fun X : Seq => (((X k).cnt : ℤ) : ℝ)) ^ 2 = fun _ => 1 := by
    funext X; simp only [Pi.pow_apply]; exact rmk_cnt_sq _
  rw [h1, rmk_integral_cnt p k]
  simp

lemma rmk_Cwalk_eq (X : Seq) (n : ℕ) :
    (Cwalk X n : ℝ) = ∑ k ∈ Finset.Ioc (0 : ℤ) n, (((X k).cnt : ℤ) : ℝ) := by
  unfold Cwalk walk
  rw [if_pos (by positivity)]
  push_cast
  exact Finset.sum_congr rfl fun k _ => by rw [Var.cnt_Y]

lemma rmk_variance_Cwalk (p : unitInterval) (n : ℕ) :
    variance (fun X => (Cwalk X n : ℝ)) (mu p) = n := by
  have hfun : (fun X => (Cwalk X n : ℝ)) =
      ∑ k ∈ Finset.Ioc (0 : ℤ) n, (fun X : Seq => (((X k).cnt : ℤ) : ℝ)) := by
    funext X; rw [Finset.sum_apply]; exact rmk_Cwalk_eq X n
  rw [hfun, IndepFun.variance_sum (fun k _ => rmk_memLp_cnt p k)]
  · simp [rmk_variance_cnt]
  · intro i _ j _ hij
    exact ((rmk_coord_iIndep p).comp (fun _ s => (((s.cnt : ℤ) : ℝ)))
      (fun _ => Measurable.of_discrete)).indepFun hij

lemma rmk_varD_littleO (p : unitInterval) (h : Tendsto (fun n : ℕ => varD p n / n) atTop (𝓝 0)) :
    (fun n : ℕ => varD p n) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  rw [isLittleO_iff_tendsto']
  · exact h
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    exact absurd h0 (Nat.cast_ne_zero.2 (by omega))

/-- **Abstract (l.133), l.159, l.350: the phase transition at `p = 1/2`.** `α = 0` iff
`p ≥ 1/2`. If `p ≥ 1/2` there are no macroscopic inventory imbalances: `n^{-1/2} max_{j<nt} |𝒟_j|
→ 0` in probability, while `Var[𝒞_n] = n`. If `p < 1/2` the imbalance is diffusive:
`Var[𝒟_n]/n → 1 - 2p > 0`. -/
theorem _root_.Sheffield.phase_transition (p : unitInterval) :
    (alpha p = 0 ↔ 1 / 2 ≤ (p : ℝ)) ∧
      (1 / 2 ≤ (p : ℝ) → ∀ t : ℝ, 0 < t →
        TendstoInMeasure (mu p) (fun (n : ℕ) X => (maxAbsD X n t : ℝ) / Real.sqrt n) atTop
          (fun _ => 0)) ∧
      (∀ n : ℕ, variance (fun X => (Cwalk X n : ℝ)) (mu p) = n) ∧
      ((p : ℝ) < 1 / 2 → 0 < 1 - 2 * (p : ℝ) ∧
        Tendsto (fun n : ℕ => varD p n / n) atTop (𝓝 (1 - 2 * p))) := by
  refine ⟨?_, fun hp t ht => ?_, rmk_variance_Cwalk p, fun hp => ⟨by linarith, ?_⟩⟩
  · unfold alpha
    rw [max_eq_right_iff]
    constructor <;> intro h <;> linarith
  · exact zerovariancemeansmaximumdnsmall p (rmk_varD_littleO p ((pchivariance p).2 hp).2) t ht
  · exact ((pchivariance p).1 hp.le).2

/-- **l.906**: the tree and dual tree contour walks (whose branches are `X(-∞,n)` and `X(n,∞)`)
differ by `𝒟`: `hContour - cContour = 𝒟` and `hContour + cContour = 𝒞` (up to `F` symbols of `Y`,
a null event). Hence for `p ≥ 1/2` the rescaled tree and dual tree contours are asymptotically
identical: `n^{-1/2} max_{j<nt} |hContour_j - cContour_j| → 0` in probability.

FAITHFULNESS NOTE: the paper phrases the conclusion as "the spanning tree and the dual spanning tree
converge in law to a.s. identical continuum random trees". The identification of the limit with a
continuum random tree (coded by Brownian motion) is the standard coding of trees by contour
functions and is not formalized; we state the convergence of the difference of the contours. -/
theorem _root_.Sheffield.contours_identical (p : unitInterval) :
    (∀ X n, Dwalk X n = hContour X n - cContour X n) ∧
      (∀ X n, (∀ k, Y X k ≠ .flex) → Cwalk X n = hContour X n + cContour X n) ∧
      (1 / 2 ≤ (p : ℝ) → ∀ t : ℝ, 0 < t →
        TendstoInMeasure (mu p)
          (fun (n : ℕ) X => (((Finset.Ico 1 ⌈(n : ℝ) * t⌉₊).sup
            (fun j => (hContour X j - cContour X j).natAbs) : ℕ) : ℝ) / Real.sqrt n) atTop
          (fun _ => 0)) := by
  have h1 : ∀ X n, Dwalk X n = hContour X n - cContour X n := by
    intro X n
    unfold Dwalk hContour cContour walk
    split_ifs <;> simp only [rmk_disc_eq, Finset.sum_sub_distrib] <;> ring
  refine ⟨h1, fun X n hY => ?_, fun hp t ht => ?_⟩
  · unfold Cwalk hContour cContour walk
    have hs : ∀ S : Finset ℤ, ∑ k ∈ S, (Y X k).cnt = ∑ k ∈ S, (Y X k).hVal + ∑ k ∈ S, (Y X k).cVal := by
      intro S
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => rmk_cnt_eq _ (hY k)
    split_ifs <;> rw [hs] <;> ring
  · have hfun : (fun (n : ℕ) X => (((Finset.Ico 1 ⌈(n : ℝ) * t⌉₊).sup
        (fun j => (hContour X j - cContour X j).natAbs) : ℕ) : ℝ) / Real.sqrt n) =
        (fun (n : ℕ) X => (maxAbsD X n t : ℝ) / Real.sqrt n) := by
      funext n X
      unfold maxAbsD
      congr 3
      funext j
      rw [h1]
    rw [hfun]
    exact (phase_transition p).2.1 hp t ht

/-- **l.752, l.758**: if `p < 1/2`, the number of `F` symbols in `X(1,n)` is `o(√n)`, in
expectation (hence with probability tending to one).

FAITHFULNESS NOTE: the paper says "with probability tending to 1"; the expectation form is
stronger. -/
theorem _root_.Sheffield.flex_count_small (p : unitInterval) (hp : (p : ℝ) < 1 / 2) :
    Tendsto (fun n : ℕ => (∫ X, ((window X 1 n).toWord.count .flex : ℝ) ∂(mu p)) / Real.sqrt n)
      atTop (𝓝 0) ∧
      TendstoInMeasure (mu p)
        (fun (n : ℕ) X => ((window X 1 n).toWord.count .flex : ℝ) / Real.sqrt n) atTop
        (fun _ => 0) := by
  have hchi : chi p = 2 := ((pchivariance p).1 hp.le).1
  have hEF := BM.T1_EF_small p hchi (BM.S7_burgerless_proved p hchi)
  refine ⟨hEF, tendstoInMeasure_iff_dist.2 fun ε hε => ?_⟩
  have hint : ∀ n : ℕ, Integrable (fun X => (BM.numF X 1 n : ℝ)) (mu p) := fun n =>
    (MemLp.of_bound (Gen.measurable_numF n).aestronglyMeasurable n
      (Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact_mod_cast Gen.numF_le_n X n)).integrable le_top
  have hle : ∀ n : ℕ, (mu p) {X | ε ≤ dist (((window X 1 n).toWord.count .flex : ℝ) /
      Real.sqrt n) 0} ≤
      ENNReal.ofReal ((∫ X, (BM.numF X 1 n : ℝ) ∂(mu p)) / Real.sqrt n / ε) := by
    intro n
    have hset : {X : Seq | ε ≤ dist (((window X 1 n).toWord.count .flex : ℝ) / Real.sqrt n) 0} =
        {X | ε ≤ (BM.numF X 1 n : ℝ) / Real.sqrt n} := by
      ext X
      simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero]
      rw [abs_of_nonneg (by positivity)]
      rfl
    rw [hset]
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := mu p)
      (f := fun X => (BM.numF X 1 n : ℝ) / Real.sqrt n)
      (Eventually.of_forall fun X => by positivity) ((hint n).div_const _) ε
    rw [integral_div] at hmk
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hε]
    linarith
  have hlim : Tendsto (fun n : ℕ =>
      ENNReal.ofReal ((∫ X, (BM.numF X 1 n : ℝ) ∂(mu p)) / Real.sqrt n / ε)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa using hEF.div_const ε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) hle

/-! ## l.378: `φ(0) = -J` on `X(0) = F` -/

/-- **l.378**: on the event `X(0) = F` (and `J < ∞`), `φ(0) = -J`. -/
theorem _root_.Sheffield.phi_zero_of_flex (X : Seq) (hX : X 0 = .flex)
    (hJ : ∃ j : ℕ, 1 ≤ j ∧ (window X (-(j : ℤ)) (-1)).burgers ≠ []) :
    phi X 0 = some (-(Jtime X : ℤ)) := by
  have hJmem : Jtime X ∈ {j : ℕ | 1 ≤ j ∧ (window X (-(j : ℤ)) (-1)).burgers ≠ []} :=
    Nat.sInf_mem hJ
  have hJ1 : 1 ≤ Jtime X := hJmem.1
  obtain ⟨n, hn⟩ : ∃ n, Jtime X = n + 1 := ⟨Jtime X - 1, by omega⟩
  have hmin : (window X (-(n : ℤ)) (-1)).burgers = [] := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; rfl
    · by_contra hne
      have : Jtime X ≤ n := Nat.sInf_le ⟨hpos, hne⟩
      omega
  have hseg : segment X (-(Jtime X : ℤ)) (-1) = X (-(Jtime X : ℤ)) :: segment X (-(n : ℤ)) (-1) := by
    rw [hn, Var.segment_P, Var.segment_P, Var.segP_succ]
    push_cast; rfl
  set x := X (-(Jtime X : ℤ)) with hxdef
  set v := segment X (-(n : ℤ)) (-1) with hvdef
  have hx : (reduce (x :: v)).burgers ≠ [] := by
    rw [← hseg]; exact hJmem.2
  obtain ⟨b, k, hxb, hred⟩ := first_burger_word x v hmin hx
  have hmin' : (reduce v).burgers = [] := hmin
  have hord : (reduce v).orders = List.replicate k (.ord b.swap) := by
    rw [← stepLeft_reduce, hxb] at hred
    simp only [Reduced.stepLeft] at hred
    rcases he : extractFirst (fun o : Demand => o.fills b) (reduce v).orders with _ | ⟨o, os'⟩
    · rw [he] at hred; exact (Reduced.mk.inj hred).1
    · rw [he] at hred
      have := (Reduced.mk.inj hred).2
      rw [hmin'] at this
      simp at this
  have hmatch : IsMatch X (-(Jtime X : ℤ)) 0 := by
    rw [isMatch_iff_cases]
    refine ⟨by omega, ?_⟩
    have hw : (window X (-(Jtime X : ℤ) + 1) (0 - 1)).toWord =
        List.replicate k (Sym.order b.swap) := by
      have : window X (-(Jtime X : ℤ) + 1) (0 - 1) = reduce v := by
        show reduce (segment X _ _) = reduce (segment X _ _)
        congr 2
        · rw [hn]; push_cast; ring
      rw [this, Reduced.toWord, hord, show (reduce v).burgers = [] from hmin]
      simp [Demand.toSym]
    rw [hw]
    have hxb' : X (-(Jtime X : ℤ)) = .burger b := hxb
    cases b
    · right; right; right
      exact ⟨hxb', hX, fun s hs => by
        rw [List.mem_replicate] at hs; rw [hs.2]; rfl⟩
    · right; right; left
      exact ⟨hxb', hX, fun s hs => by
        rw [List.mem_replicate] at hs; rw [hs.2]; rfl⟩
  have hex : ∃ m, Matched X 0 m := ⟨-(Jtime X : ℤ), Or.inr hmatch⟩
  unfold phi
  rw [dif_pos hex]
  congr 1
  rcases hex.choose_spec with h | h
  · exfalso
    rw [isMatch_iff_cases] at h
    rcases h with ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩⟩ <;> rw [hX] at h1 <;> cases h1
  · exact isMatch_unique_left X h hmatch

/-! ## l.580: shape of `X(-O_i, B_j)` -/

lemma rmk_foldl_burgers (u : List Sym) (hu : ∀ s ∈ u, s.isBurger = true) :
    ∀ r : Reduced, (u.foldl Reduced.step r).orders = r.orders ∧
      (u.foldl Reduced.step r).burgers.length = r.burgers.length + u.length := by
  induction u with
  | nil => intro r; simp
  | cons s u ih =>
    intro r
    have hs := hu s (by simp)
    have ih' := ih (fun t ht => hu t (by simp [ht]))
    match s, hs with
    | .burger b, _ =>
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih' (r.step (.burger b))
      refine ⟨h1, ?_⟩
      rw [h2]
      simp [Reduced.step]
      omega

/-- The shape invariant: all orders have one type `b` and, if there are orders, all burgers have
type `b.swap`. -/
def rmkShape (r : Reduced) : Prop :=
  ∃ b : Burger, (∀ o ∈ r.orders, o = .ord b) ∧ (r.orders ≠ [] → ∀ x ∈ r.burgers, x = b.swap)

lemma rmk_burger_eq_swap {b c x : Burger} (h1 : x = b.swap) (h2 : x ≠ c) : b = c := by
  cases b <;> cases c <;> cases x <;> simp_all [Burger.swap]

lemma rmk_ne_eq_swap {c y : Burger} (h : y ≠ c) : y = c.swap := by
  cases c <;> cases y <;> simp_all [Burger.swap]

lemma rmk_foldl_orders (vs : List Sym) (hv : ∀ s ∈ vs, s.isBurger = false) :
    ∀ r : Reduced, (r.burgers.length : ℤ) - r.orders.length = vs.length → rmkShape r →
      rmkShape (vs.foldl Reduced.step r) ∧
        ((vs.foldl Reduced.step r).burgers.length = (vs.foldl Reduced.step r).orders.length) := by
  induction vs with
  | nil => intro r hlen hS; refine ⟨hS, ?_⟩; simp at hlen ⊢; omega
  | cons o vs ih =>
    intro r hlen hS
    have ih' := ih (fun t ht => hv t (by simp [ht]))
    have ho := hv o (by simp)
    have hne : r.burgers ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; omega
    rw [List.foldl_cons]
    obtain ⟨b, hb1, hb2⟩ := hS
    -- the generic "a burger is removed" case
    have removed : ∀ (P : Burger → Bool) (y : Burger) (l' : List Burger),
        extractLast P r.burgers = some (y, l') →
        rmkShape (vs.foldl Reduced.step ⟨r.orders, l'⟩) ∧
          ((vs.foldl Reduced.step ⟨r.orders, l'⟩).burgers.length =
            (vs.foldl Reduced.step ⟨r.orders, l'⟩).orders.length) := by
      intro P y l' hP
      obtain ⟨l1, l2, h1, h2, -, -⟩ := extractLast_spec P _ y l' hP
      refine ih' ⟨r.orders, l'⟩ ?_ ⟨b, hb1, fun h x hx => hb2 h x ?_⟩
      · have : r.burgers.length = l'.length + 1 := by rw [h1, h2]; simp; omega
        simp only at hlen ⊢
        simp at hlen
        omega
      · rw [h1]; rw [h2] at hx; simp at hx ⊢; tauto
    match o, ho with
    | .flex, _ =>
      rcases hx : extractLast Demand.flex.fills r.burgers with _ | ⟨y, l'⟩
      · exfalso
        have := extractLast_none _ _ hx
        obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hne
        simpa [Demand.fills] using this z hz
      · have e : r.step .flex = ⟨r.orders, l'⟩ := by simp [Reduced.step, Reduced.fill, hx]
        rw [e]; exact removed _ y l' hx
    | .order c, _ =>
      rcases hx : extractLast (Demand.ord c).fills r.burgers with _ | ⟨y, l'⟩
      · have hall := extractLast_none _ _ hx
        have hne' : ∀ z ∈ r.burgers, z ≠ c := fun z hz h => by
          have := hall z hz; simp [Demand.fills, h] at this
        have hall' : ∀ z ∈ r.burgers, z = c.swap := fun z hz => rmk_ne_eq_swap (hne' z hz)
        have e : r.step (.order c) = ⟨r.orders ++ [.ord c], r.burgers⟩ := by
          simp [Reduced.step, Reduced.fill, hx]
        rw [e]
        refine ih' ⟨r.orders ++ [.ord c], r.burgers⟩ ?_ ⟨c, ?_, fun _ => hall'⟩
        · simp only at hlen ⊢; simp at hlen ⊢; omega
        · intro o' ho'
          simp only [List.mem_append, List.mem_singleton] at ho'
          rcases ho' with ho' | rfl
          · have hor : r.orders ≠ [] := List.ne_nil_of_mem ho'
            obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hne
            have hzb := hb2 hor z hz
            have hzc : z ≠ c := hne' z hz
            rw [hb1 o' ho', rmk_burger_eq_swap hzb hzc]
          · rfl
      · have e : r.step (.order c) = ⟨r.orders, l'⟩ := by simp [Reduced.step, Reduced.fill, hx]
        rw [e]; exact removed _ y l' hx

/-- **l.580**: if `u` consists of `m` burgers and `v` of `m` orders, then `\overline{uv}` is a
sequence of orders of one type (`c` or `h`) followed by a same-length sequence of burgers of the
opposite type. -/
theorem _root_.Sheffield.bottleneck_word_shape (u v : List Sym) (hu : ∀ s ∈ u, s.isBurger = true)
    (hv : ∀ s ∈ v, s.isBurger = false) (hlen : u.length = v.length) :
    ∃ (b : Burger) (k : ℕ), reduce (u ++ v) = ⟨List.replicate k (.ord b), List.replicate k b.swap⟩ := by
  obtain ⟨hu1, hu2⟩ := rmk_foldl_burgers u hu Reduced.empty
  have hred : reduce (u ++ v) = v.foldl Reduced.step (reduce u) := by
    unfold reduce; rw [List.foldl_append]
  have hS : rmkShape (reduce u) := ⟨.C, by
    intro o ho; unfold reduce at ho; rw [hu1] at ho; simp [Reduced.empty] at ho, by
    intro h; exfalso; apply h; unfold reduce; rw [hu1]; rfl⟩
  have hl : ((reduce u).burgers.length : ℤ) - (reduce u).orders.length = v.length := by
    unfold reduce; rw [hu1, hu2]; simp [Reduced.empty]; omega
  obtain ⟨⟨b, hb1, hb2⟩, hlen'⟩ := rmk_foldl_orders v hv (reduce u) hl hS
  rw [hred]
  generalize v.foldl Reduced.step (reduce u) = r at hlen' hb1 hb2 ⊢
  obtain ⟨os, bs⟩ := r
  simp only at hlen' hb1 hb2
  by_cases ho : os = []
  · refine ⟨.C, 0, ?_⟩
    have hb : bs = [] := by rw [← List.length_eq_zero_iff, hlen', ho]; rfl
    rw [ho, hb]; rfl
  · refine ⟨b, os.length, ?_⟩
    have e1 : os = List.replicate os.length (.ord b) := List.eq_replicate_iff.2 ⟨rfl, hb1⟩
    have e2 : bs = List.replicate os.length b.swap := List.eq_replicate_iff.2 ⟨hlen', hb2 ho⟩
    exact congrArg₂ Reduced.mk e1 e2

/-! ## (b) The explored region `U_k` -/

section DFS

/-- Generic counting lemma ("each new class is reached at a marked step"). -/
lemma rmk_dfs_count {β : Type*} [DecidableEq β] (w : ℕ → β) (N : ℕ) (P : ℕ → Prop)
    [DecidablePred P]
    (hstep : ∀ i < N, ¬ P i → w (i + 1) ∈ (Finset.range (i + 1)).image w)
    (htot : ((Finset.range (N + 1)).image w).card = 1 + ((Finset.range N).filter P).card) :
    ∀ k ≤ N, ((Finset.range (k + 1)).image w).card = 1 + ((Finset.range k).filter P).card := by
  set f : ℕ → ℕ := fun k => ((Finset.range (k + 1)).image w).card with hf
  set g : ℕ → ℕ := fun k => ((Finset.range k).filter P).card with hg
  have hfs : ∀ i < N, f (i + 1) ≤ f i + (if P i then 1 else 0) := by
    intro i hi
    simp only [hf]
    rw [Finset.range_add_one (n := i + 1), Finset.image_insert]
    by_cases hP : P i
    · rw [if_pos hP]; exact Finset.card_insert_le _ _
    · rw [if_neg hP, Finset.insert_eq_of_mem (hstep i hi hP)]; simp
  have hgs : ∀ i, g (i + 1) = g i + (if P i then 1 else 0) := by
    intro i
    simp only [hg]
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hP : P i
    · rw [if_pos hP, if_pos hP, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg hP, if_neg hP]; simp
  have hup : ∀ k ≤ N, f k ≤ 1 + g k := by
    intro k
    induction k with
    | zero => intro _; simp [hf, hg]
    | succ k ih =>
      intro hk
      have := hfs k (by omega)
      have := hgs k
      have := ih (by omega)
      omega
  have hlow : ∀ k j, k + j ≤ N → f (k + j) + g k ≤ f k + g (k + j) := by
    intro k j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hkj
      have h1 := hfs (k + j) (by omega)
      have h2 := hgs (k + j)
      have h3 := ih (by omega)
      rw [← add_assoc] at *
      omega
  intro k hk
  have h1 := hup k hk
  have h2 := hlow k (N - k) (by omega)
  rw [Nat.add_sub_cancel' hk] at h2
  have h3 : f N = 1 + g N := htot
  show f k = 1 + g k
  omega

end DFS

section Explore

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)

local notation "L" e => (Sum.inl (Sum.inl e) : (_ ⊕ _) ⊕ _)
local notation "R" e => (Sum.inl (Sum.inr e) : (_ ⊕ _) ⊕ _)
local notation "G" d => (Sum.inr d : (_ ⊕ _) ⊕ _)

lemma rmk_tourDart_succ (T : Finset D) (r : D) (i : ℕ) :
    M.tourDart T r (i + 1) = M.tour T (M.tourDart T r i) :=
  Function.iterate_succ_apply' _ _ _

lemma rmk_hstepG (hinv : ∀ d, M.α (M.α d) = d) (T : Finset D) (hT : M.EdgeClosed T) (d : D) :
    EqvGen (fun x y => (M.tri T).facePerm x = y) (R (M.σ⁻¹ d)) (G d) := by
  obtain ⟨h1, h2⟩ := rmk_φG_cases hinv hT d
  by_cases h : d ∈ T
  · exact EqvGen.rel _ _ (h1 h).2.2
  · exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (h2 h).2.1) (EqvGen.rel _ _ (h2 h).2.2)

lemma rmk_stepTri_iff (hinv : ∀ d, M.α (M.α d) = d) (T : Finset D) (hT : M.EdgeClosed T)
    (r : D) (i : ℕ) (x : (D ⊕ D) ⊕ D) :
    (Quot.mk _ x : Fac (M.tri T)) = M.stepTri T r i ↔ rmkDiag M T x = M.tourDart T r i := by
  constructor
  · intro h
    have h' : EqvGen (fun x y => (M.tri T).facePerm x = y) x (R (M.σ⁻¹ (M.tourDart T r i))) :=
      Quot.eqvGen_exact h
    rw [rmk_eqvGen_diag hinv hT h']
    simp [rmkDiag]
  · intro h
    apply Quot.eqvGen_sound
    show EqvGen (fun x y => (M.tri T).facePerm x = y) x _
    refine EqvGen.trans _ _ _ (EqvGen.symm _ _ (rmk_eqvGen_G hinv hT x)) ?_
    rw [h]
    exact EqvGen.symm _ _ (rmk_hstepG M hinv T hT _)

lemma rmk_inExplored_iff (hinv : ∀ d, M.α (M.α d) = d) (T : Finset D) (hT : M.EdgeClosed T)
    (r : D) (k : ℕ) (x : (D ⊕ D) ⊕ D) :
    M.InExplored T r k x ↔ ∃ i < k, rmkDiag M T x = M.tourDart T r i := by
  unfold InExplored explored
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨i, hi, (rmk_stepTri_iff M hinv T hT r i x).1 h.symm⟩
  · rintro ⟨i, hi, h⟩; exact ⟨i, hi, ((rmk_stepTri_iff M hinv T hT r i x).2 h).symm⟩

lemma rmk_diag_eq_iff (hinv : ∀ d, M.α (M.α d) = d) (T : Finset D) (hT : M.EdgeClosed T)
    (d : D) (y : (D ⊕ D) ⊕ D) :
    rmkDiag M T y = d ↔ y = (G d) ∨ y = (R (M.σ⁻¹ d)) ∨ y = (L (M.σ⁻¹ (M.tour T d))) := by
  have ha := rmk_memT_alpha hinv hT
  rcases y with (e | e) | d'
  · simp only [rmkDiag, reduceCtorEq, false_or, Sum.inl.injEq, Sum.inr.injEq, false_or]
    unfold tour
    by_cases he : e ∈ T
    · rw [if_pos he]
      constructor
      · rintro rfl; rw [if_pos ((ha e).2 he)]; simp [hinv]
      · intro h
        by_cases hd : d ∈ T
        · rw [if_pos hd] at h; simp at h; rw [h, hinv]
        · rw [if_neg hd] at h; simp at h; exact absurd (h ▸ he) hd
    · rw [if_neg he]
      constructor
      · rintro rfl; rw [if_neg he]; simp
      · intro h
        by_cases hd : d ∈ T
        · rw [if_pos hd] at h; simp at h; exact absurd (h ▸ (ha d).2 hd) he
        · rw [if_neg hd] at h; simpa using h
  · simp only [rmkDiag, reduceCtorEq, false_or, or_false, Sum.inl.injEq, Sum.inr.injEq]
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  · simp [rmkDiag]

lemma rmk_diag_L_next (hinv : ∀ d, M.α (M.α d) = d) (T : Finset D) (hT : M.EdgeClosed T) (d : D) :
    rmkDiag M T (L (M.σ⁻¹ (M.tour T d))) = d :=
  (rmk_diag_eq_iff M hinv T hT d _).2 (Or.inr (Or.inr rfl))

lemma rmk_eqvGen_invol {A : Type*} (f : A → A) (hf : ∀ a, f (f a) = a) {a b : A} :
    EqvGen (fun x y => f x = y) a b ↔ b = a ∨ b = f a := by
  constructor
  · intro h
    induction h with
    | rel x y hxy => exact Or.inr hxy.symm
    | refl x => exact Or.inl rfl
    | symm x y _ ih =>
      rcases ih with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (hf x).symm
    | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with rfl | rfl <;> rcases ih2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (hf x)
  · rintro (rfl | rfl)
    · exact EqvGen.refl _
    · exact EqvGen.rel _ _ rfl

end Explore

section ExploreCount

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)

/-- Vertex classes of `M`. -/
abbrev QV : Type _ := Quot fun a b : D => M.σ a = b
/-- Classes of `σ⁻¹ α` (the face vertices of `Q`). -/
abbrev QF : Type _ := Quot fun a b : D => (M.σ⁻¹ * M.α) a = b
/-- Edge classes of `M`. -/
abbrev QE : Type _ := Quot fun a b : D => M.α a = b
/-- Edge classes of `Q`. -/
abbrev QQ : Type _ := Quot fun a b : D ⊕ D => M.quad.α a = b

/-- Vertices of the triangulation as `V ⊕ F`. -/
def rmkEV (T : Finset D) : Vert (M.tri T) ≃ QV M ⊕ QF M :=
  (rmkVertEquiv (M := M) (T := T)).trans (quotSumEquiv M.σ (M.σ⁻¹ * M.α))

/-- Edges of the triangulation as `Q`-edges `⊕` edges of `M` (diagonals). -/
def rmkEE (T : Finset D) : Edg (M.tri T) ≃ QQ M ⊕ QE M := quotSumEquiv M.quad.α M.α

lemma rmk_EV_L (T : Finset D) (e : D) :
    rmkEV M T (Quot.mk _ (Sum.inl (Sum.inl e))) = Sum.inl (Quot.mk _ e) := rfl
lemma rmk_EV_R (T : Finset D) (e : D) :
    rmkEV M T (Quot.mk _ (Sum.inl (Sum.inr e))) = Sum.inr (Quot.mk _ e) := rfl
lemma rmk_EV_G (T : Finset D) (d : D) :
    rmkEV M T (Quot.mk _ (Sum.inr d)) =
      if d ∈ T then Sum.inl (Quot.mk _ d) else Sum.inr (Quot.mk _ d) := by
  by_cases h : d ∈ T
  · rw [if_pos h]; show rmkEV M T (Quot.mk _ (Sum.inr d)) = _
    simp only [rmkEV, Equiv.trans_apply]
    show (quotSumEquiv M.σ (M.σ⁻¹ * M.α)) (Quot.mk _ (rmkToQ T (Sum.inr d))) = _
    simp only [rmkToQ, if_pos h]; rfl
  · rw [if_neg h]
    simp only [rmkEV, Equiv.trans_apply]
    show (quotSumEquiv M.σ (M.σ⁻¹ * M.α)) (Quot.mk _ (rmkToQ T (Sum.inr d))) = _
    simp only [rmkToQ, if_neg h]; rfl

lemma rmk_EE_L (T : Finset D) (e : D) :
    rmkEE M T (Quot.mk _ (Sum.inl (Sum.inl e))) = Sum.inl (Quot.mk _ (Sum.inl e)) := rfl
lemma rmk_EE_R (T : Finset D) (e : D) :
    rmkEE M T (Quot.mk _ (Sum.inl (Sum.inr e))) = Sum.inl (Quot.mk _ (Sum.inl e)) := by
  show Sum.inl (Quot.mk _ (Sum.inr e)) = _
  congr 1
  exact (Quot.sound (r := fun x y : D ⊕ D => M.quad.α x = y)
    (show M.quad.α (Sum.inl e) = Sum.inr e from rfl)).symm
lemma rmk_EE_G (T : Finset D) (d : D) :
    rmkEE M T (Quot.mk _ (Sum.inr d)) = Sum.inr (Quot.mk _ d) := rfl

lemma rmk_ncard_sum {A B : Type*} (S : Finset A) (S' : Finset B) :
    (Sum.inl '' (S : Set A) ∪ Sum.inr '' (S' : Set B)).ncard = S.card + S'.card := by
  have hdisj : Disjoint (Sum.inl '' (S : Set A)) (Sum.inr '' (S' : Set B)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
    cases h
  rw [Set.ncard_union_eq hdisj (S.finite_toSet.image _) (S'.finite_toSet.image _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset, Set.ncard_coe_finset]

lemma rmk_card_QF (hinv : ∀ d, M.α (M.α d) = d) : Nat.card (QF M) = M.numFaces := by
  unfold numFaces
  apply card_quot_eq M.α M.α
  · rintro a _ rfl
    exact EqvGen.symm _ _ (EqvGen.rel _ _ (by simp [Perm.mul_apply, hinv]))
  · rintro a _ rfl
    exact EqvGen.symm _ _ (EqvGen.rel _ _ (by simp [Perm.mul_apply, hinv]))
  · intro a; rw [hinv]; exact EqvGen.refl _
  · intro a; rw [hinv]; exact EqvGen.refl _

end ExploreCount

section ExploreEuler

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)

open Classical in
lemma rmk_euler_count (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T) (r : D)
    (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ Fintype.card D) :
    M.exploredEuler T r k = if k = Fintype.card D then 2 else 1 := by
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
  -- vertices
  have hVimg : rmkEV M T '' M.exploredVerts T r k =
      Sum.inl '' ((Finset.range (k + 1)).image wV : Set (QV M)) ∪
        Sum.inr '' ((Finset.range (k + 1)).image wF : Set (QF M)) := by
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
  have hVn : (M.exploredVerts T r k).ncard =
      ((Finset.range (k + 1)).image wV).card + ((Finset.range (k + 1)).image wF).card := by
    rw [← Set.ncard_image_of_injective _ (rmkEV M T).injective, hVimg, rmk_ncard_sum]
  -- edges
  let mQ : D → QQ M := fun e => Quot.mk _ (Sum.inl e)
  let wE : ℕ → QE M := fun i => Quot.mk _ (d i)
  set Qk := (Finset.range (k + 1)).image (fun j => M.σ⁻¹ (d j)) with hQk
  set Ek := (Finset.range k).image wE with hEk
  have hEimg : rmkEE M T '' M.exploredEdges T r k =
      Sum.inl '' (Qk.image mQ : Set (QQ M)) ∪ Sum.inr '' (Ek : Set (QE M)) := by
    ext v
    simp only [Set.mem_image, Set.mem_union, Finset.coe_image, Finset.coe_range, Set.mem_Iio,
      hQk, hEk]
    constructor
    · rintro ⟨_, ⟨y, rfl, hy⟩, rfl⟩
      obtain ⟨i, hi, hyi⟩ := (rmk_inExplored_iff M hinv T hTe r k y).1 hy
      rcases (rmk_diag_eq_iff M hinv T hTe _ y).1 hyi with rfl | rfl | rfl
      · rw [rmk_EE_G]; exact Or.inr ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      · rw [rmk_EE_R]; exact Or.inl ⟨_, ⟨_, ⟨i, by omega, rfl⟩, rfl⟩, rfl⟩
      · rw [rmk_EE_L, ← hsucc]; exact Or.inl ⟨_, ⟨_, ⟨i + 1, by omega, rfl⟩, rfl⟩, rfl⟩
    · have hmk : ∀ i < k, ∀ y, rmkDiag M T y = d i → ∃ x, x ∈ M.exploredEdges T r k ∧
          rmkEE M T x = rmkEE M T (Quot.mk _ y) := fun i hi y hy =>
        ⟨_, ⟨y, rfl, (rmk_inExplored_iff M hinv T hTe r k y).2 ⟨i, hi, hy⟩⟩, rfl⟩
      rintro (⟨_, ⟨_, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
      · rcases Nat.lt_or_ge j k with hjk | hjk
        · obtain ⟨x, hx, hxe⟩ := hmk j hjk (Sum.inl (Sum.inr (M.σ⁻¹ (d j)))) (by simp [rmkDiag])
          exact ⟨x, hx, by rw [hxe, rmk_EE_R]⟩
        · have hjk' : j = (k - 1) + 1 := by omega
          obtain ⟨x, hx, hxe⟩ := hmk (k - 1) (by omega) (Sum.inl (Sum.inl (M.σ⁻¹ (d j))))
            (by rw [hjk', hsucc]; exact rmk_diag_L_next M hinv T hTe _)
          exact ⟨x, hx, by rw [hxe, rmk_EE_L]⟩
      · obtain ⟨x, hx, hxe⟩ := hmk i hi (Sum.inr (d i)) rfl
        exact ⟨x, hx, by rw [hxe, rmk_EE_G]⟩
  have hmQinj : Function.Injective mQ := by
    intro e e' h
    have h' := Quot.eqvGen_exact h
    rw [rmk_eqvGen_invol (fun x : D ⊕ D => M.quad.α x) (quad_inv M)] at h'
    rcases h' with h' | h'
    · exact (Sum.inl_injective h').symm
    · cases h'
  have hEn : (M.exploredEdges T r k).ncard = Qk.card + Ek.card := by
    rw [← Set.ncard_image_of_injective _ (rmkEE M T).injective, hEimg, rmk_ncard_sum,
      Finset.card_image_of_injective _ hmQinj]
  -- faces
  have hFn : (M.explored T r k).ncard = k := by
    have : M.explored T r k = ((Finset.range k).image (M.stepTri T r) : Set _) := by
      ext f; simp [explored]
    rw [this, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have := (rmk_stepTri_iff M hinv T hTe r i _).1 hij.symm
    have h2 : d j = d i := by simpa [rmkDiag] using this
    exact hdinj i j (by omega) (by omega) h2.symm
  -- counts
  set P : ℕ → Prop := fun i => i < pp i ∧ d i ∈ T with hP
  set P' : ℕ → Prop := fun i => i < pp i ∧ d i ∉ T with hP'
  have hhalfT : T.card = 2 * ((Finset.range N).filter P).card := by
    rw [darts_half hS pp hpd hpN hppp hpne T (fun x hx => hTe x hx)]
    congr 2; ext i; simp [hP, and_comm, hd, CombMap.tourDart]
  have hhalfTc : (Finset.univ \ T).card = 2 * ((Finset.range N).filter P').card := by
    rw [darts_half hS pp hpd hpN hppp hpne (Finset.univ \ T)
      (fun x hx => by simp at hx ⊢; exact fun h => hx ((hmemα x).1 h))]
    congr 2; ext i; simp [hP', and_comm, hd, CombMap.tourDart]
  have hdualV := (dual_spanningTree M hM T hT).2.2
  have hNV : Nat.card (QV M) = M.numVertices := rfl
  have hNF : Nat.card (QF M) = M.numFaces := rmk_card_QF M hinv
  have hdualVF : M.dual.numVertices = M.numFaces := rfl
  haveI : Fintype (QV M) := Fintype.ofFinite _
  haveI : Fintype (QF M) := Fintype.ofFinite _
  have hVall : (Finset.range (N + 1)).image wV = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    induction v using Quot.ind with
    | mk x =>
      obtain ⟨i, hi, hx⟩ := hS.surj x
      exact Finset.mem_image.2 ⟨i, by simp; omega, by rw [← hx]; rfl⟩
  have hFall : (Finset.range (N + 1)).image wF = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    induction v using Quot.ind with
    | mk x =>
      obtain ⟨i, hi, hx⟩ := hS.surj (M.σ x)
      exact Finset.mem_image.2 ⟨i, by simp; omega, by
        show (Quot.mk _ (M.σ⁻¹ (d i)) : QF M) = _
        have : d i = M.σ x := hx
        rw [this]; simp⟩
  have hVcount := rmk_dfs_count wV N P (fun i hi hPi => by
      by_cases h : d i ∈ T
      · have hlt : pp i < i := by
          rcases Nat.lt_or_gt_of_ne (hpne i) with h1 | h1
          · exact h1
          · exact absurd ⟨h1, h⟩ hPi
        refine Finset.mem_image.2 ⟨pp i, by simp; omega, ?_⟩
        show (Quot.mk _ (d (pp i)) : QV M) = Quot.mk _ (d (i + 1))
        rw [hpd, htourT i h, hVσ]
      · refine Finset.mem_image.2 ⟨i, by simp, ?_⟩
        show (Quot.mk _ (d i) : QV M) = Quot.mk _ (d (i + 1))
        rw [htourN i h, hVσ])
    (by
      rw [hVall, Finset.card_univ, ← Nat.card_eq_fintype_card, hNV, ← hT.2.2, hhalfT]
      omega)
  have hFcount := rmk_dfs_count wF N P' (fun i hi hPi => by
      by_cases h : d i ∈ T
      · exact Finset.mem_image.2 ⟨i, by simp, (hFT i h).symm⟩
      · have hlt : pp i < i := by
          rcases Nat.lt_or_gt_of_ne (hpne i) with h1 | h1
          · exact h1
          · exact absurd ⟨h1, h⟩ hPi
        refine Finset.mem_image.2 ⟨pp i, by simp; omega, ?_⟩
        rw [hFN i h]
        show (Quot.mk _ (M.σ⁻¹ (d (pp i))) : QF M) = _
        rw [hpd]
        exact (Quot.sound (r := fun a b : D => (M.σ⁻¹ * M.α) a = b)
          (by simp [Perm.mul_apply])).symm)
    (by
      rw [hFall, Finset.card_univ, ← Nat.card_eq_fintype_card, hNF, ← hdualVF, ← hdualV,
        hhalfTc]
      omega)
  have hEcount : Ek.card = ((Finset.range k).filter P).card + ((Finset.range k).filter P').card := by
    have h1 : Ek = ((Finset.range k).filter (fun i => i < pp i)).image wE := by
      apply Finset.Subset.antisymm
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
        rw [Finset.mem_range] at hi
        by_cases hlt : i < pp i
        · exact Finset.mem_image.2 ⟨i, by simp [hi, hlt], rfl⟩
        · have hlt' : pp i < i := by
            rcases Nat.lt_or_gt_of_ne (hpne i) with h1 | h1
            · exact h1
            · exact absurd h1 hlt
          refine Finset.mem_image.2 ⟨pp i, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, by rw [hppp i (by omega)]; exact hlt'⟩
          · show (Quot.mk _ (d (pp i)) : QE M) = Quot.mk _ (d i)
            rw [hpd]
            exact (Quot.sound (r := fun a b : D => M.α a = b) rfl).symm
      · exact Finset.image_subset_image (Finset.filter_subset _ _)
    rw [h1, Finset.card_image_of_injOn]
    · rw [← Finset.card_filter_add_card_filter_not (s := (Finset.range k).filter (fun i => i < pp i))
        (fun i => d i ∈ T), Finset.filter_filter, Finset.filter_filter]
    · intro i hi j hj hij
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi hj
      have h' := Quot.eqvGen_exact hij
      rw [rmk_eqvGen_invol (fun x : D => M.α x) hinv] at h'
      rcases h' with h' | h'
      · exact (hdinj i j (by omega) (by omega) h'.symm)
      · exfalso
        have hji : pp i = j := partner_unique hS (by omega) h'
        have := hppp i (by omega)
        rw [hji] at this
        omega
  have hQcard : Qk.card = if k = N then N else k + 1 := by
    split_ifs with hkN'
    · have : Qk = (Finset.range N).image (fun j => M.σ⁻¹ (d j)) := by
        rw [hQk, hkN', Finset.range_add_one, Finset.image_insert]
        apply Finset.insert_eq_of_mem
        refine Finset.mem_image.2 ⟨0, by simp; omega, ?_⟩
        show M.σ⁻¹ ((M.tour T)^[0] r) = M.σ⁻¹ ((M.tour T)^[N] r)
        rw [show N = 0 + N by simp, hS.per 0]
      rw [this, Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      exact hdinj i j hi hj (by simpa using hij)
    · rw [hQk, Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      exact hdinj i j (by omega) (by omega) (by simpa using hij)
  have hV1 := hVcount k hkN
  have hF1 := hFcount k hkN
  unfold exploredEuler
  rw [hVn, hEn, hFn, hEcount, hQcard, hV1, hF1]
  split_ifs with h
  · rw [h]; push_cast; ring
  · push_cast; ring

end ExploreEuler

/-- **l.814, simple connectivity of `U_k`.** Let `T` be a spanning tree and `N = 2n` the number of
darts. Then:
1. every triangle is traversed at exactly one time `i < N`;
2. consecutive triangles share an edge (the `Q`-edge crossed between them), so both `U_k` and its
   complement are connected through shared edges;
3. for `1 ≤ k < N` the closure of `U_k` has Euler characteristic `V - E + F = 1`, and at `k = N`
   (the whole sphere) it is `2`.

FAITHFULNESS NOTE: "simply connected" is replaced by its combinatorial content. A union of
triangles of a sphere triangulation that is connected, has connected complement and Euler
characteristic `1` is a closed disk (possibly pinched); the step from these combinatorial facts to
topological simple connectivity (Alexander duality / Jordan-Schoenflies) is not formalized. The
paper says "for all `k`"; at `k = 0` the region is empty and at `k = N` it is the sphere.
Brute-force checked for all tree-rooted planar maps with at most 4 edges. -/
theorem _root_.Sheffield.explored_simply_connected {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T) (r : D) :
    (∀ f : Fac (M.tri T), ∃! i, i < Fintype.card D ∧ M.stepTri T r i = f) ∧
      (∀ i, ∃ x, (Quot.mk _ x : Fac (M.tri T)) = M.stepTri T r i ∧
        (Quot.mk _ ((M.tri T).α x) : Fac (M.tri T)) = M.stepTri T r (i + 1)) ∧
      (∀ k, 1 ≤ k → k < Fintype.card D → M.exploredEuler T r k = 1) ∧
      M.exploredEuler T r (Fintype.card D) = 2 := by
  classical
  have hinv := hM.2.1
  have hTe := hT.1
  have hS := tour_seqFacts M hM T hT r
  set N := Fintype.card D with hN
  set d : ℕ → D := fun i => M.tourDart T r i with hd
  have hdd : ∀ i, M.tourDart T r i = d i := fun i => rfl
  have hsucc : ∀ i, d (i + 1) = M.tour T (d i) := fun i => rmk_tourDart_succ M T r i
  refine ⟨?_, ?_, ?_⟩
  · intro f
    induction f using Quot.ind with
    | mk x =>
      obtain ⟨i, hi, hdi⟩ := hS.surj (rmkDiag M T x)
      refine ⟨i, ⟨hi, ((rmk_stepTri_iff M hinv T hTe r i x).2 hdi.symm).symm⟩, ?_⟩
      rintro j ⟨hj, hjf⟩
      have := (rmk_stepTri_iff M hinv T hTe r j x).1 hjf.symm
      exact hS.inj j i hj hi (this.symm.trans hdi.symm)
  · intro i
    refine ⟨Sum.inl (Sum.inl (M.σ⁻¹ (d (i + 1)))), ?_, rfl⟩
    rw [rmk_stepTri_iff M hinv T hTe r i, hsucc]
    exact rmk_diag_L_next M hinv T hTe (d i)
  have hN1 : 1 ≤ N := by
    obtain ⟨⟨x⟩, -⟩ := card_quot_eq_one_iff.1 hM.2.2.1
    exact Fintype.card_pos_iff.2 ⟨x⟩
  refine ⟨fun k hk1 hkN => ?_, ?_⟩
  · rw [rmk_euler_count M hM T hT r k hk1 hkN.le, if_neg hkN.ne]
  · rw [rmk_euler_count M hM T hT r N hN1 le_rfl, if_pos rfl]

/-! ## Laws of the count walk; `p = 0` -/

lemma rmk_ofReal_quarter : ENNReal.ofReal (1 / 4) = (4 : ℝ≥0∞)⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

lemma rmk_ofReal_half : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

lemma rmk_symLaw_map (p : unitInterval) {β : Type*} [MeasurableSpace β] (f : Sym → β)
    (hf : Measurable f) :
    (symLaw p).map f =
      ENNReal.ofReal (1 / 4) • Measure.dirac (f (.burger .C)) +
      ENNReal.ofReal (1 / 4) • Measure.dirac (f (.burger .H)) +
      ENNReal.ofReal ((1 - p) / 4) • Measure.dirac (f (.order .C)) +
      ENNReal.ofReal ((1 - p) / 4) • Measure.dirac (f (.order .H)) +
      ENNReal.ofReal (p / 2) • Measure.dirac (f .flex) := by
  unfold symLaw
  simp only [Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf]

lemma rmk_symLaw_map_cnt (p : unitInterval) : (symLaw p).map Sym.cnt = pmOneLaw := by
  rw [rmk_symLaw_map p Sym.cnt Measurable.of_discrete]
  simp only [Sym.cnt]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have h1 : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) = 1 / 2 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by
      norm_num, rmk_ofReal_half, one_div]
  have h2 : ENNReal.ofReal ((1 - p) / 4) + ENNReal.ofReal ((1 - p) / 4) +
      ENNReal.ofReal (p / 2) = 1 / 2 := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith),
      show (1 - (p : ℝ)) / 4 + (1 - p) / 4 + p / 2 = 1 / 2 by ring, rmk_ofReal_half, one_div]
  rw [show pmOneLaw = (ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4)) • Measure.dirac (1 : ℤ) +
      (ENNReal.ofReal ((1 - p) / 4) + ENNReal.ofReal ((1 - p) / 4) + ENNReal.ofReal (p / 2)) •
        Measure.dirac (-1 : ℤ) by rw [h1, h2]; rfl]
  simp only [add_smul]
  abel

lemma rmk_measurable_sInf {α : Type*} [MeasurableSpace α] (A : ℕ → Set α)
    (hA : ∀ k, MeasurableSet (A k)) : Measurable (fun x => sInf {k : ℕ | x ∈ A k}) := by
  classical
  refine measurable_to_countable' fun k => ?_
  have hset : (fun x => sInf {k : ℕ | x ∈ A k}) ⁻¹' {k} = (A k ∩ ⋂ j ∈ Finset.range k, (A j)ᶜ) ∪
      (if k = 0 then ⋂ j, (A j)ᶜ else ∅) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff, Finset.mem_range]
    by_cases hne : ({k : ℕ | x ∈ A k} : Set ℕ).Nonempty
    · have hmem : sInf {k : ℕ | x ∈ A k} ∈ {k : ℕ | x ∈ A k} := Nat.sInf_mem hne
      constructor
      · intro h
        left
        refine ⟨h ▸ hmem, fun j hj hjA => ?_⟩
        have := Nat.sInf_le (show j ∈ {k : ℕ | x ∈ A k} from hjA)
        omega
      · rintro (⟨hk, hlt⟩ | h)
        · have h1 := Nat.sInf_le (show k ∈ {k : ℕ | x ∈ A k} from hk)
          by_contra hne'
          exact hlt _ (lt_of_le_of_ne h1 hne') hmem
        · split_ifs at h with hk0
          · exfalso
            obtain ⟨j, hj⟩ := hne
            exact (Set.mem_iInter.1 h j) hj
          · exact absurd h (Set.notMem_empty _)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Nat.sInf_empty]
      have hno : ∀ j, x ∉ A j := fun j hj => by
        have : j ∈ ({k : ℕ | x ∈ A k} : Set ℕ) := hj
        rw [hne] at this; exact this
      constructor
      · rintro rfl
        right
        rw [if_pos rfl]
        exact Set.mem_iInter.2 hno
      · rintro (⟨hk, -⟩ | h)
        · exact absurd hk (hno k)
        · split_ifs at h with hk0
          · exact hk0.symm
          · exact absurd h (Set.notMem_empty _)
  rw [hset]
  refine ((hA k).inter (MeasurableSet.biInter (Set.to_countable _) fun j _ =>
    (hA j).compl)).union ?_
  split_ifs
  · exact MeasurableSet.iInter fun j => (hA j).compl
  · exact MeasurableSet.empty

lemma rmk_measurable_listSum (L : List ℤ) :
    Measurable (fun c : ℤ → ℤ => (L.map (fun i => c ((1 : ℤ) + i))).sum) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (measurable_pi_apply _).add ih

/-- `K` as a function of the count increments. -/
def rmkKfun (c : ℤ → ℤ) : ℕ :=
  sInf {k : ℕ | ((List.range (((k : ℤ) + 1) - 1 + 1).toNat).map (fun i => c ((1 : ℤ) + i))).sum < 0}

lemma rmk_Ktime_eq (X : Seq) : Ktime X = rmkKfun (fun n => (X n).cnt) := by
  simp only [Ktime, rmkKfun, cntW, segment, List.map_map]
  rfl

lemma rmk_measurable_Kfun : Measurable rmkKfun :=
  rmk_measurable_sInf (fun k => {c : ℤ → ℤ |
      ((List.range (((k : ℤ) + 1) - 1 + 1).toNat).map (fun i => c ((1 : ℤ) + i))).sum < 0})
    (fun k => measurableSet_lt (rmk_measurable_listSum _) measurable_const)

/-- **l.282, l.347, l.468**: the count walk is a simple random walk regardless of `p`: the
increments `𝒞(X(n)) = ±1` are i.i.d. fair signs. Consequently the law of `K` (l.468) does not
depend on `p`. -/
theorem _root_.Sheffield.cnt_law (p : unitInterval) :
    (mu p).map (fun X n => (X n).cnt) = Measure.infinitePi (fun _ : ℤ => pmOneLaw) ∧
      ∀ q : unitInterval, (mu p).map Ktime = (mu q).map Ktime := by
  have hmap : ∀ p : unitInterval,
      (mu p).map (fun X n => (X n).cnt) = Measure.infinitePi (fun _ : ℤ => pmOneLaw) := by
    intro p
    unfold mu
    rw [Measure.infinitePi_map_pi (μ := fun _ : ℤ => symLaw p) (f := fun (_ : ℤ) => Sym.cnt)
      (fun _ => Measurable.of_discrete)]
    congr 1
    funext i
    exact rmk_symLaw_map_cnt p
  refine ⟨hmap p, fun q => ?_⟩
  have hc : Measurable (fun (X : Seq) (n : ℤ) => (X n).cnt) :=
    measurable_pi_iff.2 fun n => (Measurable.of_discrete (f := Sym.cnt)).comp (measurable_pi_apply n)
  have hK : Ktime = rmkKfun ∘ (fun (X : Seq) (n : ℤ) => (X n).cnt) := funext rmk_Ktime_eq
  rw [hK, ← Measure.map_map rmk_measurable_Kfun hc, ← Measure.map_map rmk_measurable_Kfun hc,
    hmap p, hmap q]

/-- **l.329, l.347**: when `p = 0`, `Y = X` a.s. and the steps `(𝒟(n), 𝒞(n))` are i.i.d. uniform
on `{±1}²`: `A_n` is a simple random walk on `{x + y even}`, and `𝒟_n`, `𝒞_n` are independent
simple random walks. -/
theorem _root_.Sheffield.p_zero_walk (p : unitInterval) (hp : (p : ℝ) = 0) :
    (∀ᵐ X ∂(mu p), ∀ n, Y X n = X n) ∧
      (mu p).map (fun X n => ((X n).disc, (X n).cnt)) =
        Measure.infinitePi (fun _ : ℤ => diagStepLaw) := by
  constructor
  · rw [ae_all_iff]
    intro n
    have h0 : (mu p) {X : Seq | X n = .flex} = 0 := by
      have : {X : Seq | X n = .flex} = (fun X : Seq => X n) ⁻¹' {.flex} := rfl
      rw [this, ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton _),
        rmk_map_eval, symLaw_singleton]
      simp [symWeight, hp]
    rw [ae_iff]
    refine measure_mono_null (fun X hX => ?_) h0
    simp only [Set.mem_setOf_eq] at hX ⊢
    by_contra h
    exact hX (Var.Y_of_ne X n h)
  · unfold mu
    rw [Measure.infinitePi_map_pi (μ := fun _ : ℤ => symLaw p)
      (f := fun (_ : ℤ) (s : Sym) => (s.disc, s.cnt)) (fun _ => Measurable.of_discrete)]
    congr 1
    funext i
    rw [rmk_symLaw_map p _ Measurable.of_discrete]
    simp only [Sym.disc, Sym.cnt, hp, sub_zero, zero_div, ENNReal.ofReal_zero, zero_smul, add_zero]
    unfold diagStepLaw
    rw [rmk_ofReal_quarter]
    simp only [smul_add, smul_eq_mul, mul_one, one_div]
    abel

end Sheffield.Proved
