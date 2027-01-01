/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.DefsBlocksMaps
import SheffieldHamburger.Proofs.Reduction
import SheffieldHamburger.Proofs.Easy2

/-!
# Section 4: combinatorial maps (U8, U9, U10, U11 b-d)

Proofs of all Section-4 statements about combinatorial maps (U8-U12), and
of `fk_weight_map` (U13c, using `fk_weight_word` from `Proofs/Easy2.lean`). The plans for U10,
U11, U12 are in the section headers below.

## Plan

All counts (`numVertices`, `numFaces`, `numEdges`, `numComponents`, `numLoops`) are cardinalities
of `Quot r`, i.e. numbers of classes of the equivalence relation `EqvGen r`.

1. *Quotient toolkit.* Maps `f : A → B`, `g : B → A` that respect the generating relations and are
   mutually inverse up to `EqvGen` induce `Quot r ≃ Quot s`. Adding one pair `(a, b)` to a relation
   lowers the class count by one if `a`, `b` were unrelated and leaves it unchanged otherwise
   (`card_addP`, `card_addP_of_rel`).
2. *Merging lemma.* For a permutation `π` and `a`, `b` in different `π`-cycles, `a` and `b` lie in
   one cycle of `π * swap a b` (iterate from `a`).
3. *Euler's relation for submaps.* For an edge set `T` (an `α`-closed dart set) let
   `G(T) = |T| + 4 c(T) - 2 V - 2 ℓ(T)`, where `c` = number of components of `(V, T)` and `ℓ` =
   number of cycles of the tour `σ ∘ α_T` (`α_T` = `α` on `T`, identity off `T`).
   Adding an edge `{e, α e}` to `T₀` gives `tour T = tour T₀ * swap e (α e)`. If `e`, `α e` are in
   one component of `T₀` then `c` is unchanged and `ℓ` grows by at most one. Otherwise `c` drops
   by one and, as the tour cycles lie inside components, the merging lemma shows that `ℓ` drops
   by at least one. In both cases `G` does not decrease. Since `G(∅) = 0` (`c = ℓ = V`) and, for a
   planar map, `G(univ) = 2(E + 2 - V - F) = 0`, we get `G(T) = 0` for every edge set `T`
   (induction down to `∅` and up to `univ`).
4. *Consequences.* The tour of `T` in `M` equals the tour of `univ \ T` in the dual map. Using
   `G = 0` in `M` and in `M'`, a spanning tree `T` has `ℓ(T) = 1` (U9c) and `c'(univ \ T) = 1`
   (U9b). A single-cycle permutation has period `|D|` at every point.
5. *The quadrangulation.* Direct computation: `Q`-faces are the orbits
   `inl d → inr (σ⁻¹ α d) → inl (α d) → inr (σ⁻¹ d)`, so they correspond to edges of `M`;
   `Q`-vertices are `σ`-cycles plus `σ⁻¹ α`-cycles, the latter conjugate (by `α`) to faces. For
   injectivity, an isomorphism of `Q`-maps preserves sides (connectivity), and `α = (σ_Q α_Q)²` on
   the `inl` side. For surjectivity, take the darts of the root colour, `σ` restricted and
   `α := (σ_Q α_Q)²`.
-/

open Function Equiv Relation
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield.Proved

open Sheffield Sheffield.CombMap

/-! ## Quotient toolkit -/

section QuotToolkit

variable {A B : Type*}

lemma eqvGen_map' {r : A → A → Prop} {s : B → B → Prop} (f : A → B)
    (h : ∀ a b, r a b → EqvGen s (f a) (f b)) {a b : A} (hab : EqvGen r a b) :
    EqvGen s (f a) (f b) := by
  induction hab with
  | rel x y hxy => exact h x y hxy
  | refl x => exact EqvGen.refl _
  | symm x y _ ih => exact EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

lemma eqvGen_of_imp {r s : A → A → Prop} (h : ∀ a b, r a b → EqvGen s a b) {a b : A}
    (hab : EqvGen r a b) : EqvGen s a b :=
  eqvGen_map' id h hab

lemma eqvGen_invariant {r : A → A → Prop} (P : A → Prop) (h : ∀ a b, r a b → (P a ↔ P b))
    {a b : A} (hab : EqvGen r a b) : P a ↔ P b := by
  induction hab with
  | rel x y hxy => exact h x y hxy
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- Equivalence of quotients induced by maps both ways. -/
def quotEquiv {r : A → A → Prop} {s : B → B → Prop} (f : A → B) (g : B → A)
    (hf : ∀ a b, r a b → EqvGen s (f a) (f b)) (hg : ∀ a b, s a b → EqvGen r (g a) (g b))
    (hgf : ∀ a, EqvGen r (g (f a)) a) (hfg : ∀ b, EqvGen s (f (g b)) b) : Quot r ≃ Quot s where
  toFun := Quot.lift (fun a => Quot.mk s (f a)) (fun a b h => Quot.eqvGen_sound (hf a b h))
  invFun := Quot.lift (fun b => Quot.mk r (g b)) (fun a b h => Quot.eqvGen_sound (hg a b h))
  left_inv x := by
    induction x using Quot.ind with
    | mk a => exact Quot.eqvGen_sound (hgf a)
  right_inv x := by
    induction x using Quot.ind with
    | mk b => exact Quot.eqvGen_sound (hfg b)

lemma card_quot_eq {r : A → A → Prop} {s : B → B → Prop} (f : A → B) (g : B → A)
    (hf : ∀ a b, r a b → EqvGen s (f a) (f b)) (hg : ∀ a b, s a b → EqvGen r (g a) (g b))
    (hgf : ∀ a, EqvGen r (g (f a)) a) (hfg : ∀ b, EqvGen s (f (g b)) b) :
    Nat.card (Quot r) = Nat.card (Quot s) :=
  Nat.card_congr (quotEquiv f g hf hg hgf hfg)

lemma card_quot_congr {r s : A → A → Prop} (h1 : ∀ a b, r a b → EqvGen s a b)
    (h2 : ∀ a b, s a b → EqvGen r a b) : Nat.card (Quot r) = Nat.card (Quot s) :=
  card_quot_eq id id h1 h2 (fun a => EqvGen.refl a) (fun a => EqvGen.refl a)

lemma card_quot_congr_iso {r : A → A → Prop} {s : B → B → Prop} (e : A ≃ B)
    (h : ∀ a b, r a b ↔ s (e a) (e b)) : Nat.card (Quot r) = Nat.card (Quot s) :=
  card_quot_eq e e.symm (fun a b hab => EqvGen.rel _ _ ((h a b).1 hab))
    (fun a b hab => EqvGen.rel _ _ ((h _ _).2 (by simpa using hab)))
    (fun a => by simpa using EqvGen.refl a) (fun b => by simpa using EqvGen.refl b)

lemma finite_quot [Finite A] (r : A → A → Prop) : Finite (Quot r) :=
  Finite.of_surjective (Quot.mk r) (fun x => Quot.exists_rep x)

lemma card_quot_le [Finite A] {r s : A → A → Prop} (h : ∀ a b, r a b → EqvGen s a b) :
    Nat.card (Quot s) ≤ Nat.card (Quot r) := by
  classical
  have := finite_quot r
  have := finite_quot s
  letI := Fintype.ofFinite (Quot r)
  letI := Fintype.ofFinite (Quot s)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_le_of_surjective
    (Quot.lift (Quot.mk s) (fun a b hab => Quot.eqvGen_sound (h a b hab))) ?_
  intro y
  induction y using Quot.ind with
  | mk b => exact ⟨Quot.mk r b, rfl⟩

lemma card_quot_eq_one_iff {r : A → A → Prop} :
    Nat.card (Quot r) = 1 ↔ Nonempty A ∧ ∀ a b, EqvGen r a b := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hs, ⟨x⟩⟩
    obtain ⟨a, -⟩ := Quot.exists_rep x
    exact ⟨⟨a⟩, fun a b => Quot.eqvGen_exact (Subsingleton.elim _ _)⟩
  · rintro ⟨⟨a⟩, h⟩
    refine ⟨⟨fun x y => ?_⟩, ⟨Quot.mk r a⟩⟩
    induction x using Quot.ind with
    | mk x =>
      induction y using Quot.ind with
      | mk y => exact Quot.eqvGen_sound (h x y)

/-- `r` together with the extra pair `(a, b)`. -/
def addP (r : A → A → Prop) (a b : A) : A → A → Prop := fun x y => r x y ∨ (x = a ∧ y = b)

lemma eqvGen_addP_imp {r : A → A → Prop} {a b x y : A} (h : EqvGen (addP r a b) x y) :
    Quot.mk r x = Quot.mk r y ∨ (Quot.mk r x = Quot.mk r a ∧ Quot.mk r y = Quot.mk r b) ∨
      (Quot.mk r x = Quot.mk r b ∧ Quot.mk r y = Quot.mk r a) := by
  induction h with
  | rel x y hxy =>
    rcases hxy with h | ⟨rfl, rfl⟩
    · exact Or.inl (Quot.sound h)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | refl x => exact Or.inl rfl
  | symm x y _ ih => grind
  | trans x y z _ _ ih1 ih2 => grind

lemma card_addP [Finite A] {r : A → A → Prop} {a b : A} (hab : ¬ EqvGen r a b) :
    Nat.card (Quot (addP r a b)) + 1 = Nat.card (Quot r) := by
  classical
  have := finite_quot r
  have := finite_quot (addP r a b)
  letI := Fintype.ofFinite (Quot r)
  letI := Fintype.ofFinite (Quot (addP r a b))
  let F : Quot r → Quot (addP r a b) :=
    Quot.lift (Quot.mk _) (fun x y hxy => Quot.sound (Or.inl hxy))
  have hF : ∀ x, F (Quot.mk r x) = Quot.mk _ x := fun x => rfl
  have hne : Quot.mk r a ≠ Quot.mk r b := fun h => hab (Quot.eqvGen_exact h)
  apply le_antisymm
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.succ_le_iff]
    refine Fintype.card_lt_of_surjective_not_injective F ?_ ?_
    · intro y
      induction y using Quot.ind with
      | mk x => exact ⟨Quot.mk r x, rfl⟩
    · intro hinj
      apply hne
      apply hinj
      rw [hF, hF]
      exact Quot.sound (Or.inr ⟨rfl, rfl⟩)
  · let G : Quot r → Option (Quot (addP r a b)) := fun x =>
      if x = Quot.mk r b then none else some (F x)
    have hG : Function.Injective G := by
      intro x y hxy
      simp only [G] at hxy
      by_cases hx : x = Quot.mk r b <;> by_cases hy : y = Quot.mk r b
      · rw [hx, hy]
      · simp [hx, hy] at hxy
      · simp [hx, hy] at hxy
      · simp only [hx, hy, ite_false, Option.some.injEq] at hxy
        induction x using Quot.ind with
        | mk x =>
          induction y using Quot.ind with
          | mk y =>
            rw [hF, hF] at hxy
            rcases eqvGen_addP_imp (Quot.eqvGen_exact hxy) with h | h | h
            · exact h
            · exact absurd h.2 hy
            · exact absurd h.1 hx
    have := Fintype.card_le_of_injective G hG
    rw [Fintype.card_option] at this
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact this

lemma card_addP_of_rel {r : A → A → Prop} {a b : A} (hab : EqvGen r a b) :
    Nat.card (Quot (addP r a b)) = Nat.card (Quot r) := by
  apply card_quot_congr
  · rintro x y (h | ⟨rfl, rfl⟩)
    · exact EqvGen.rel _ _ h
    · exact hab
  · intro x y h
    exact EqvGen.rel _ _ (Or.inl h)

lemma card_le_addP [Finite A] (r : A → A → Prop) (a b : A) :
    Nat.card (Quot r) ≤ Nat.card (Quot (addP r a b)) + 1 := by
  by_cases hab : EqvGen r a b
  · rw [card_addP_of_rel hab]; omega
  · rw [← card_addP hab]

lemma iter_rel (f : A → A) (x : A) (n : ℕ) : EqvGen (fun x y => f x = y) x (f^[n] x) := by
  induction n with
  | zero => exact EqvGen.refl x
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact EqvGen.trans _ _ _ ih (EqvGen.rel _ _ rfl)

end QuotToolkit

/-! ## Permutations -/

section Perms

variable {A : Type*} [Fintype A] [DecidableEq A]

lemma perm_iterate_orderOf (π : Perm A) (x : A) : (⇑π)^[orderOf π] x = x := by
  rw [Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl

lemma perm_iterate_mul_orderOf (π : Perm A) (x : A) (n : ℕ) :
    (⇑π)^[orderOf π * n] x = x := by
  rw [Function.iterate_mul]
  exact Function.iterate_fixed (perm_iterate_orderOf π x) n

lemma perm_reach (π : Perm A) {x y : A} (h : EqvGen (fun x y => π x = y) x y) :
    ∃ n, (⇑π)^[n] x = y := by
  induction h with
  | rel x y hxy => exact ⟨1, hxy⟩
  | refl x => exact ⟨0, rfl⟩
  | symm x y _ ih =>
    obtain ⟨n, rfl⟩ := ih
    have hN := orderOf_pos π
    refine ⟨orderOf π * n - n, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel]
    · exact perm_iterate_mul_orderOf π x n
    · exact Nat.le_mul_of_pos_left n hN
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨n, rfl⟩ := ih1
    obtain ⟨m, rfl⟩ := ih2
    exact ⟨m + n, Function.iterate_add_apply _ _ _ _⟩

/-- Merging lemma: if `a`, `b` are in different cycles of `π`, they are in one cycle of
`π * swap a b`. -/
lemma merge_cycles (π : Perm A) (a b : A) (hab : ¬ EqvGen (fun x y => π x = y) a b) :
    EqvGen (fun x y => (π * swap a b) x = y) a b := by
  have hex : ∃ k, 0 < k ∧ (⇑π)^[k] b = b := ⟨orderOf π, orderOf_pos π, perm_iterate_orderOf π b⟩
  classical
  set p := Nat.find hex with hp
  obtain ⟨hp0, hpb⟩ := Nat.find_spec hex
  have hmin : ∀ k, 0 < k → k < p → (⇑π)^[k] b ≠ b := by
    intro k hk hkp hkb
    exact Nat.find_min hex hkp ⟨hk, hkb⟩
  have hna : ∀ k, (⇑π)^[k] b ≠ a := by
    intro k hk
    apply hab
    have := iter_rel π b k
    rw [hk] at this
    exact EqvGen.symm _ _ this
  have key : ∀ k, 1 ≤ k → k ≤ p → (⇑(π * swap a b))^[k] a = (⇑π)^[k] b := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp [Perm.mul_apply, swap_apply_left]
      · rw [Function.iterate_succ_apply', ih hk0 (by omega), Function.iterate_succ_apply',
          Perm.mul_apply, swap_apply_of_ne_of_ne (hna k) (hmin k hk0 (by omega))]
  have := iter_rel (⇑(π * swap a b)) a p
  have hpb' : (⇑π)^[p] b = b := hpb
  rw [key p hp0 le_rfl, hpb'] at this
  exact this

/-- A permutation with a single cycle has period `|A|` at every point. -/
lemma single_cycle (π : Perm A) (h : Nat.card (Quot fun x y => π x = y) = 1) (r : A) :
    (⇑π)^[Fintype.card A] r = r ∧ ∀ d, ∃ i < Fintype.card A, (⇑π)^[i] r = d := by
  obtain ⟨-, hall⟩ := card_quot_eq_one_iff.1 h
  have hper : r ∈ periodicPts (⇑π) :=
    mk_mem_periodicPts (orderOf_pos π) (perm_iterate_orderOf π r)
  set p := minimalPeriod (⇑π) r with hp
  have hp0 : 0 < p := minimalPeriod_pos_of_mem_periodicPts hper
  have hsurj : ∀ d, ∃ i < p, (⇑π)^[i] r = d := by
    intro d
    obtain ⟨n, hn⟩ := perm_reach π (hall r d)
    exact ⟨n % p, Nat.mod_lt _ hp0, by rw [hp, iterate_mod_minimalPeriod_eq, hn]⟩
  have hle1 : Fintype.card A ≤ p := by
    have := Fintype.card_le_of_surjective (fun i : Fin p => (⇑π)^[i.1] r) (by
      intro d
      obtain ⟨i, hi, hid⟩ := hsurj d
      exact ⟨⟨i, hi⟩, hid⟩)
    simpa using this
  have hle2 : p ≤ Fintype.card A := by
    have := Fintype.card_le_of_injective (fun i : Fin p => (⇑π)^[i.1] r) (by
      intro i j hij
      exact Fin.ext (iterate_injOn_Iio_minimalPeriod i.2 j.2 hij))
    simpa using this
  have hpc : p = Fintype.card A := le_antisymm hle2 hle1
  refine ⟨?_, fun d => ?_⟩
  · rw [← hpc, hp]; exact iterate_minimalPeriod
  · obtain ⟨i, hi, hid⟩ := hsurj d
    exact ⟨i, hpc ▸ hi, hid⟩

end Perms

/-! ## Edge sets and the submap Euler relation -/

namespace MapAux

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)

lemma ec_insert (T : Finset D) (hT : M.EdgeClosed T) (hinv : ∀ d, M.α (M.α d) = d) (e : D) :
    M.EdgeClosed (insert e (insert (M.α e) T)) := by
  intro d hd
  simp only [Finset.mem_insert] at hd ⊢
  rcases hd with h | h | hd
  · rw [h]; exact Or.inr (Or.inl rfl)
  · rw [h, hinv]; exact Or.inl rfl
  · exact Or.inr (Or.inr (hT d hd))

lemma alpha_notMem (T : Finset D) (hT : M.EdgeClosed T) (hinv : ∀ d, M.α (M.α d) = d) {e : D}
    (he : e ∉ T) : M.α e ∉ T := fun h => he (by simpa [hinv] using hT _ h)

lemma card_ins (hfp : ∀ d, M.α d ≠ d) (hinv : ∀ d, M.α (M.α d) = d) (T : Finset D)
    (hT : M.EdgeClosed T) (e : D) (he : e ∉ T) :
    (insert e (insert (M.α e) T)).card = T.card + 2 := by
  have hae := alpha_notMem M T hT hinv he
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hae]
  simp [he, (hfp e).symm]

lemma ec_induction (hfp : ∀ d, M.α d ≠ d) (hinv : ∀ d, M.α (M.α d) = d) (P : Finset D → Prop)
    (h0 : P ∅) (hs : ∀ T e, M.EdgeClosed T → e ∉ T → P T → P (insert e (insert (M.α e) T))) :
    ∀ T, M.EdgeClosed T → P T := by
  suffices ∀ n, ∀ T : Finset D, T.card = n → M.EdgeClosed T → P T from fun T => this _ T rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hn hT
  rcases T.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · exact h0
  set T₀ := (T.erase e).erase (M.α e) with hT₀def
  have hT₀ : M.EdgeClosed T₀ := by
    intro d hd
    simp only [hT₀def, Finset.mem_erase] at hd ⊢
    obtain ⟨h1, h2, h3⟩ := hd
    refine ⟨?_, ?_, hT _ h3⟩
    · intro h; exact h2 (by rw [← hinv d, h, hinv])
    · intro h; exact h1 (by rw [← hinv d, h])
  have heT₀ : e ∉ T₀ := by simp [hT₀def]
  have hins : insert e (insert (M.α e) T₀) = T := by
    ext d
    simp only [hT₀def, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨_, _, h⟩)
      · exact he
      · exact hT _ he
      · exact h
    · intro h
      by_cases h1 : d = e
      · exact Or.inl h1
      · by_cases h2 : d = M.α e
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h2, h1, h⟩)
  have hlt : T₀.card < n := by
    rw [← hn]
    calc T₀.card < (T.erase e).card :=
          Finset.card_erase_lt_of_mem (Finset.mem_erase.2 ⟨hfp e, hT e he⟩)
      _ < T.card := Finset.card_erase_lt_of_mem he
  rw [← hins]
  exact hs T₀ e hT₀ heT₀ (ih _ hlt T₀ rfl hT₀)

lemma ec_induction_up (hfp : ∀ d, M.α d ≠ d) (hinv : ∀ d, M.α (M.α d) = d)
    (P : Finset D → Prop) (hU : P Finset.univ)
    (hs : ∀ T e, M.EdgeClosed T → e ∉ T → P (insert e (insert (M.α e) T)) → P T) :
    ∀ T, M.EdgeClosed T → P T := by
  suffices ∀ n, ∀ T : Finset D, Fintype.card D - T.card = n → M.EdgeClosed T → P T from
    fun T => this _ T rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hn hT
  by_cases hTu : T = Finset.univ
  · rw [hTu]; exact hU
  obtain ⟨e, he⟩ : ∃ e, e ∉ T := by
    by_contra hc
    push Not at hc
    exact hTu (Finset.eq_univ_iff_forall.2 hc)
  have h1 := card_ins M hfp hinv T hT e he
  have h2 := Finset.card_le_univ (insert e (insert (M.α e) T))
  exact hs T e hT he (ih _ (by omega) _ rfl (ec_insert M T hT hinv e))

lemma even_card (hfp : ∀ d, M.α d ≠ d) (hinv : ∀ d, M.α (M.α d) = d) (T : Finset D)
    (hT : M.EdgeClosed T) : Even T.card := by
  refine ec_induction M hfp hinv (fun T => Even T.card) (by simp) ?_ T hT
  intro T e hT he ih
  rw [card_ins M hfp hinv T hT e he]
  exact ih.add (by decide)

/-- The edge relation restricted to `T`. -/
def eRel (T : Finset D) : D → D → Prop := fun d d' => d ∈ T ∧ M.α d = d'

lemma card_eRel (hfp : ∀ d, M.α d ≠ d) (hinv : ∀ d, M.α (M.α d) = d) (T : Finset D)
    (hT : M.EdgeClosed T) : 2 * Nat.card (Quot (eRel M T)) + T.card = 2 * Fintype.card D := by
  refine ec_induction M hfp hinv
    (fun T => 2 * Nat.card (Quot (eRel M T)) + T.card = 2 * Fintype.card D) ?_ ?_ T hT
  · simp only [Finset.card_empty, add_zero]
    have : Nat.card (Quot (eRel M ∅)) = Nat.card D := by
      symm
      apply Nat.card_eq_of_bijective (Quot.mk _)
      refine ⟨fun x y hxy => ?_, fun y => Quot.exists_rep y⟩
      have := eqvGen_invariant (fun z => z = x) (fun a b hab => by simp [eRel] at hab)
        (Quot.eqvGen_exact hxy)
      exact (this.1 rfl).symm
    rw [this, Nat.card_eq_fintype_card]
  · intro T e hT he ih
    have hae := alpha_notMem M T hT hinv he
    have h1 : Nat.card (Quot (eRel M (insert e (insert (M.α e) T)))) =
        Nat.card (Quot (addP (eRel M T) e (M.α e))) := by
      apply card_quot_congr
      · rintro x y ⟨hx, rfl⟩
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
        · rw [hinv]; exact EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
        · exact EqvGen.rel _ _ (Or.inl ⟨hx, rfl⟩)
      · rintro x y (⟨hx, rfl⟩ | ⟨rfl, rfl⟩)
        · exact EqvGen.rel _ _ ⟨by simp [hx], rfl⟩
        · exact EqvGen.rel _ _ ⟨by simp, rfl⟩
    have hnr : ¬ EqvGen (eRel M T) e (M.α e) := by
      intro h
      have := eqvGen_invariant (fun z => z = e) (fun a b hab => by
        obtain ⟨ha, rfl⟩ := hab
        have hae' : a ≠ e := fun h => he (h ▸ ha)
        have hb : M.α a ≠ e := fun h' => hae (by rw [← h', hinv]; exact ha)
        simp [hae', hb]) h
      exact hfp e (this.1 rfl)
    have h2 := card_addP hnr
    rw [card_ins M hfp hinv T hT e he, h1]
    omega

lemma card_eq_two_mul_numEdges (hfp : ∀ d, M.α d ≠ d) (hinv : ∀ d, M.α (M.α d) = d) :
    Fintype.card D = 2 * M.numEdges := by
  have := card_eRel M hfp hinv Finset.univ (fun d _ => Finset.mem_univ _)
  have h2 : Nat.card (Quot (eRel M Finset.univ)) = M.numEdges := by
    unfold numEdges
    apply card_quot_congr
    · rintro x y ⟨-, h⟩; exact EqvGen.rel _ _ h
    · intro x y h; exact EqvGen.rel _ _ ⟨Finset.mem_univ _, h⟩
  rw [Finset.card_univ, h2] at this
  omega

/-! ### The tour as a permutation -/

variable (hinv : ∀ d, M.α (M.α d) = d)

/-- `α` on `T`, the identity off `T`. -/
def alphaT (T : Finset D) (hT : M.EdgeClosed T) : Perm D where
  toFun d := if d ∈ T then M.α d else d
  invFun d := if d ∈ T then M.α d else d
  left_inv d := by
    by_cases h : d ∈ T
    · simp [h, hT d h, hinv]
    · simp [h]
  right_inv d := by
    by_cases h : d ∈ T
    · simp [h, hT d h, hinv]
    · simp [h]

/-- The tour as a permutation. -/
def tourPerm (T : Finset D) (hT : M.EdgeClosed T) : Perm D := M.σ * alphaT M hinv T hT

lemma tourPerm_apply (T : Finset D) (hT : M.EdgeClosed T) (d : D) :
    tourPerm M hinv T hT d = M.tour T d := rfl

lemma numLoops_eq (T : Finset D) (hT : M.EdgeClosed T) :
    M.numLoops T = Nat.card (Quot fun x y => tourPerm M hinv T hT x = y) := rfl

variable (hfp : ∀ d, M.α d ≠ d)

lemma tour_insert (T : Finset D) (hT : M.EdgeClosed T) (e : D) (he : e ∉ T) (d : D) :
    M.tour (insert e (insert (M.α e) T)) d = (tourPerm M hinv T hT * swap e (M.α e)) d := by
  have hae := alpha_notMem M T hT hinv he
  rw [Perm.mul_apply, tourPerm_apply]
  unfold tour
  by_cases h1 : d = e
  · subst h1; simp [swap_apply_left, hae]
  by_cases h2 : d = M.α e
  · subst h2; simp [swap_apply_right, he, hinv]
  · rw [swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]

lemma numLoops_insert (T : Finset D) (hT : M.EdgeClosed T) (e : D) (he : e ∉ T) :
    M.numLoops (insert e (insert (M.α e) T)) =
      Nat.card (Quot fun x y => (tourPerm M hinv T hT * swap e (M.α e)) x = y) := by
  unfold numLoops
  have : (fun d d' => M.tour (insert e (insert (M.α e) T)) d = d') =
      (fun x y => (tourPerm M hinv T hT * swap e (M.α e)) x = y) := by
    funext d d'; rw [tour_insert M hinv T hT e he]
  rw [this]

include hinv in
lemma loops_le (T : Finset D) (hT : M.EdgeClosed T) (e : D) (he : e ∉ T) :
    M.numLoops (insert e (insert (M.α e) T)) ≤ M.numLoops T + 1 := by
  rw [numLoops_insert M hinv T hT e he, numLoops_eq M hinv T hT]
  set π := tourPerm M hinv T hT
  refine (card_le_addP _ e (M.α e)).trans (Nat.add_le_add_right (card_quot_le ?_) 1)
  rintro x _ rfl
  by_cases h1 : x = e
  · subst h1
    have : π x = (π * swap x (M.α x)) (M.α x) := by simp [Perm.mul_apply, swap_apply_right]
    rw [this]
    exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)) (EqvGen.rel _ _ (Or.inl rfl))
  by_cases h2 : x = M.α e
  · subst h2
    have : π (M.α e) = (π * swap e (M.α e)) e := by simp [Perm.mul_apply, swap_apply_left]
    rw [this]
    exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)))
      (EqvGen.rel _ _ (Or.inl rfl))
  · have : π x = (π * swap e (M.α e)) x := by
      simp [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
    rw [this]
    exact EqvGen.rel _ _ (Or.inl rfl)

/-- The component relation of `(V, T)`, as in `numComponents`. -/
def compRel (T : Finset D) : D → D → Prop := fun d d' => M.σ d = d' ∨ (d ∈ T ∧ M.α d = d')

lemma tour_sub_comp (T : Finset D) (x : D) : EqvGen (compRel M T) x (M.tour T x) := by
  unfold tour
  by_cases h : x ∈ T
  · simp only [h, ite_true]
    exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inr ⟨h, rfl⟩)) (EqvGen.rel _ _ (Or.inl rfl))
  · simp only [h, ite_false]
    exact EqvGen.rel _ _ (Or.inl rfl)

include hinv in
lemma loops_merge (T : Finset D) (hT : M.EdgeClosed T) (e : D) (he : e ∉ T)
    (hc : ¬ EqvGen (compRel M T) e (M.α e)) :
    M.numLoops (insert e (insert (M.α e) T)) + 1 ≤ M.numLoops T := by
  rw [numLoops_insert M hinv T hT e he, numLoops_eq M hinv T hT]
  set π := tourPerm M hinv T hT
  have hnr : ¬ EqvGen (fun x y => π x = y) e (M.α e) := by
    intro h
    apply hc
    refine eqvGen_of_imp ?_ h
    rintro x _ rfl
    exact tour_sub_comp M T x
  have hm := merge_cycles π e (M.α e) hnr
  rw [← card_addP hnr]
  refine Nat.add_le_add_right (card_quot_le ?_) 1
  rintro x y (rfl | ⟨rfl, rfl⟩)
  · by_cases h1 : x = e
    · subst h1
      have : π x = (π * swap x (M.α x)) (M.α x) := by simp [Perm.mul_apply, swap_apply_right]
      rw [this]
      exact EqvGen.trans _ _ _ hm (EqvGen.rel _ _ rfl)
    by_cases h2 : x = M.α e
    · subst h2
      have : π (M.α e) = (π * swap e (M.α e)) e := by simp [Perm.mul_apply, swap_apply_left]
      rw [this]
      exact EqvGen.trans _ _ _ (EqvGen.symm _ _ hm) (EqvGen.rel _ _ rfl)
    · have : π x = (π * swap e (M.α e)) x := by
        simp [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
      rw [this]
      exact EqvGen.rel _ _ rfl
  · exact hm

include hinv in
lemma comp_insert (T : Finset D) (e : D) :
    M.numComponents (insert e (insert (M.α e) T)) =
      Nat.card (Quot (addP (compRel M T) e (M.α e))) := by
  unfold numComponents
  apply card_quot_congr
  · rintro x y (h | ⟨hx, rfl⟩)
    · exact EqvGen.rel _ _ (Or.inl (Or.inl h))
    · simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
      · rw [hinv]; exact EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
      · exact EqvGen.rel _ _ (Or.inl (Or.inr ⟨hx, rfl⟩))
  · rintro x y ((h | ⟨hx, rfl⟩) | ⟨rfl, rfl⟩)
    · exact EqvGen.rel _ _ (Or.inl h)
    · exact EqvGen.rel _ _ (Or.inr ⟨by simp [hx], rfl⟩)
    · exact EqvGen.rel _ _ (Or.inr ⟨by simp, rfl⟩)

/-- The defect `|T| + 4 c(T) - 2 V - 2 ℓ(T)` (twice minus the genus-type defect). -/
def G (T : Finset D) : ℤ :=
  T.card + 4 * M.numComponents T - 2 * M.numVertices - 2 * M.numLoops T

include hinv hfp in
lemma G_step (T : Finset D) (hT : M.EdgeClosed T) (e : D) (he : e ∉ T) :
    G M T ≤ G M (insert e (insert (M.α e) T)) := by
  unfold G
  rw [card_ins M hfp hinv T hT e he, comp_insert M hinv T e]
  have hcT : M.numComponents T = Nat.card (Quot (compRel M T)) := rfl
  by_cases hrel : EqvGen (compRel M T) e (M.α e)
  · rw [card_addP_of_rel hrel, ← hcT]
    have := loops_le M hinv T hT e he
    push_cast
    omega
  · have h1 := card_addP hrel
    rw [← hcT] at h1
    have := loops_merge M hinv T hT e he hrel
    push_cast
    omega

lemma G_empty : G M ∅ = 0 := by
  unfold G
  have h1 : M.numComponents ∅ = M.numVertices := by
    unfold numComponents numVertices
    apply card_quot_congr
    · rintro x y (h | ⟨h, -⟩)
      · exact EqvGen.rel _ _ h
      · simp at h
    · intro x y h; exact EqvGen.rel _ _ (Or.inl h)
  have h2 : M.numLoops ∅ = M.numVertices := by
    unfold numLoops numVertices
    have : M.tour ∅ = ⇑M.σ := funext fun d => by simp [tour]
    rw [this]
  rw [h1, h2]
  simp only [Finset.card_empty, Nat.cast_zero]
  ring

lemma G_univ (hM : M.IsPlanar) : G M Finset.univ = 0 := by
  obtain ⟨hfp, hinv, hconn, heul⟩ := hM
  unfold G
  have h1 : M.numComponents Finset.univ = 1 := by
    rw [← hconn]
    unfold numComponents
    apply card_quot_congr
    · rintro x y (h | ⟨-, h⟩)
      · exact EqvGen.rel _ _ (Or.inl h)
      · exact EqvGen.rel _ _ (Or.inr h)
    · rintro x y (h | h)
      · exact EqvGen.rel _ _ (Or.inl h)
      · exact EqvGen.rel _ _ (Or.inr ⟨Finset.mem_univ _, h⟩)
  have h2 : M.numLoops Finset.univ = M.numFaces := by
    unfold numLoops numFaces
    have : M.tour Finset.univ = fun d => M.σ (M.α d) := funext fun d => by simp [tour]
    rw [this]
  have h3 := card_eq_two_mul_numEdges M hfp hinv
  rw [h1, h2, Finset.card_univ, h3]
  push_cast
  omega

lemma G_eq_zero (hM : M.IsPlanar) (T : Finset D) (hT : M.EdgeClosed T) : G M T = 0 := by
  have hfp := hM.1
  have hinv := hM.2.1
  apply le_antisymm
  · refine ec_induction_up M hfp hinv (fun T => G M T ≤ 0) (G_univ M hM).le ?_ T hT
    intro T e hT he ih
    exact (G_step M hinv hfp T hT e he).trans ih
  · refine ec_induction M hfp hinv (fun T => 0 ≤ G M T) (G_empty M).ge ?_ T hT
    intro T e hT he ih
    exact ih.trans (G_step M hinv hfp T hT e he)

end MapAux

open MapAux

/-! ## U9 (a): the dual map -/

/-- **U9, part (a)**: the dual of a planar map is planar. -/
theorem _root_.Sheffield.dual_isPlanar {D : Type*} [Fintype D] (M : CombMap D) (hM : M.IsPlanar) :
    M.dual.IsPlanar := by
  obtain ⟨hfp, hinv, hconn, heul⟩ := hM
  have hV : M.dual.numVertices = M.numFaces := rfl
  have hF : M.dual.numFaces = M.numVertices := by
    unfold numFaces numVertices
    apply card_quot_congr <;> intro x y h <;>
      exact EqvGen.rel _ _ (by simpa [dual, Perm.mul_apply, hinv] using h)
  have hE : M.dual.numEdges = M.numEdges := rfl
  refine ⟨hfp, hinv, ?_, ?_⟩
  · unfold CombMap.IsConnected at hconn ⊢
    rw [← hconn]
    apply card_quot_congr
    · rintro x y (h | h)
      · subst h
        exact EqvGen.trans _ (M.α x) _ (EqvGen.rel _ _ (Or.inr rfl))
          (EqvGen.rel _ _ (Or.inl rfl))
      · exact EqvGen.rel _ _ (Or.inr h)
    · rintro x y (h | h)
      · subst h
        refine EqvGen.trans _ (M.α x) _ (EqvGen.rel _ _ (Or.inr rfl))
          (EqvGen.rel _ _ (Or.inl ?_))
        simp [dual, Perm.mul_apply, hinv]
      · exact EqvGen.rel _ _ (Or.inr h)
  · rw [hV, hF, hE]; linarith

/-! ## U9 (b), (c): tree and dual tree -/

lemma dual_tour {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hinv : ∀ d, M.α (M.α d) = d) (T : Finset D) :
    M.dual.tour (Finset.univ \ T) = M.tour T := by
  funext d
  unfold tour
  by_cases h : d ∈ T <;> simp [h, dual, Perm.mul_apply, hinv]

lemma ec_compl {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hinv : ∀ d, M.α (M.α d) = d) (T : Finset D) (hT : M.EdgeClosed T) :
    M.dual.EdgeClosed (Finset.univ \ T) := by
  intro d hd
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hd ⊢
  intro h
  exact hd (by simpa [dual, hinv] using hT _ h)

/-- Euler's relation for `T` in `M` and for `univ \ T` in `M'`, in usable form. -/
lemma euler_pair {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.EdgeClosed T) :
    (T.card : ℤ) + 4 * M.numComponents T - 2 * M.numVertices - 2 * M.numLoops T = 0 ∧
    ((Finset.univ \ T).card : ℤ) + 4 * M.dual.numComponents (Finset.univ \ T) -
      2 * M.numFaces - 2 * M.numLoops T = 0 := by
  have hinv := hM.2.1
  refine ⟨G_eq_zero M hM T hT, ?_⟩
  have := G_eq_zero M.dual (dual_isPlanar M hM) (Finset.univ \ T) (ec_compl M hinv T hT)
  unfold MapAux.G at this
  have hl : M.dual.numLoops (Finset.univ \ T) = M.numLoops T := by
    unfold numLoops; rw [dual_tour M hinv T]
  have hv : M.dual.numVertices = M.numFaces := rfl
  rw [hl, hv] at this
  exact this

/-- **U9, part (b)** (l.808): if `T` is a spanning tree of `M`, then the duals of the edges not in
`T` form a spanning tree `T'` of `M'`. -/
theorem _root_.Sheffield.dual_spanningTree {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T) :
    M.dual.IsSpanningTree (Finset.univ \ T) := by
  obtain ⟨hTe, hc, hcard⟩ := hT
  obtain ⟨e1, e2⟩ := euler_pair M hM T hTe
  have hfp := hM.1
  have hinv := hM.2.1
  have heul := hM.2.2.2
  have hD := card_eq_two_mul_numEdges M hfp hinv
  obtain ⟨k, hk⟩ := even_card M hfp hinv T hTe
  have hsd : (Finset.univ \ T).card + T.card = Fintype.card D := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T), Finset.card_univ]
  have hv : M.dual.numVertices = M.numFaces := rfl
  refine ⟨ec_compl M hinv T hTe, ?_, ?_⟩
  · rw [hc] at e1
    push_cast at e1 e2
    omega
  · rw [hv]
    rw [hc] at e1
    push_cast at e1 e2
    omega

/-- **U9, part (c)** (l.808): the path determined by `T` and `T'` crosses each edge of `Q` (i.e.
visits each dart) exactly once before returning to its start.

FAITHFULNESS NOTE: the paper also says that `T ∪ T' ∪ Q` is a triangulation with each triangle
containing two `Q`-edges. We do not construct this triangulation. Its content that matters
(the path passes through each triangle once, so through each `Q`-edge once) is this statement. -/
theorem _root_.Sheffield.tour_single_cycle {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T) (r : D) :
    (M.tour T)^[Fintype.card D] r = r ∧ ∀ d, ∃ i < Fintype.card D, (M.tour T)^[i] r = d := by
  obtain ⟨hTe, hc, hcard⟩ := hT
  obtain ⟨e1, -⟩ := euler_pair M hM T hTe
  have hfp := hM.1
  have hinv := hM.2.1
  obtain ⟨k, hk⟩ := even_card M hfp hinv T hTe
  have hl : M.numLoops T = 1 := by
    rw [hc] at e1
    push_cast at e1
    omega
  rw [numLoops_eq M hinv T hTe] at hl
  have := single_cycle (tourPerm M hinv T hTe) hl r
  exact this

/-! ## U8: the quadrangulation `Q(M)` -/

lemma perm_apply_inv {A : Type*} (f : Perm A) (x : A) : f (f⁻¹ x) = x := f.apply_symm_apply x

section Iso

variable {D D' : Type*} (M : CombMap D) (M' : CombMap D')

lemma iso_counts (e : D ≃ D') (hσ : ∀ d, e (M.σ d) = M'.σ (e d))
    (hα : ∀ d, e (M.α d) = M'.α (e d)) :
    M.numVertices = M'.numVertices ∧ M.numFaces = M'.numFaces ∧ M.numEdges = M'.numEdges ∧
      (M.IsConnected ↔ M'.IsConnected) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact card_quot_congr_iso e (fun a b => by rw [← hσ, e.injective.eq_iff])
  · exact card_quot_congr_iso e (fun a b => by rw [← hα, ← hσ, e.injective.eq_iff])
  · exact card_quot_congr_iso e (fun a b => by rw [← hα, e.injective.eq_iff])
  · unfold CombMap.IsConnected
    rw [card_quot_congr_iso e (s := fun d d' : D' => M'.σ d = d' ∨ M'.α d = d')
      (fun a b => by rw [← hα, ← hσ, e.injective.eq_iff, e.injective.eq_iff])]

lemma isPlanar_of_iso [Fintype D] [Fintype D'] (e : D ≃ D') (hσ : ∀ d, e (M.σ d) = M'.σ (e d))
    (hα : ∀ d, e (M.α d) = M'.α (e d)) (hM : M.IsPlanar) : M'.IsPlanar := by
  obtain ⟨hfp, hinv, hconn, heul⟩ := hM
  obtain ⟨hV, hF, hE, hC⟩ := iso_counts M M' e hσ hα
  refine ⟨fun y => ?_, fun y => ?_, hC.1 hconn, by rw [← hV, ← hF, ← hE]; exact heul⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [← hα, e.injective.ne_iff]; exact hfp x
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [← hα, ← hα, hinv]

lemma quad_conj (e : D ≃ D') (hσ : ∀ d, e (M.σ d) = M'.σ (e d))
    (hα : ∀ d, e (M.α d) = M'.α (e d)) :
    (∀ x, Equiv.sumCongr e e (M.quad.σ x) = M'.quad.σ (Equiv.sumCongr e e x)) ∧
      ∀ x, Equiv.sumCongr e e (M.quad.α x) = M'.quad.α (Equiv.sumCongr e e x) := by
  have hσinv : ∀ z, e (M.σ⁻¹ z) = M'.σ⁻¹ (e z) := by
    intro z
    rw [Perm.eq_inv_iff_eq, ← hσ, perm_apply_inv]
  refine ⟨?_, ?_⟩
  · rintro (d | d)
    · simp [quad, hσ]
    · show Sum.inr (e (M.σ⁻¹ (M.α d))) = Sum.inr (M'.σ⁻¹ (M'.α (e d)))
      rw [hσinv, hα]
  · rintro (d | d) <;> rfl

end Iso

section Quad

variable {D : Type*} (M : CombMap D)

@[simp] lemma quad_σ_inl (d : D) : M.quad.σ (.inl d) = .inl (M.σ d) := rfl
@[simp] lemma quad_σ_inr (d : D) : M.quad.σ (.inr d) = .inr (M.σ⁻¹ (M.α d)) := rfl
@[simp] lemma quad_α_inl (d : D) : M.quad.α (.inl d) = .inr d := rfl
@[simp] lemma quad_α_inr (d : D) : M.quad.α (.inr d) = .inl d := rfl
lemma quad_σ_isLeft (x : D ⊕ D) : (M.quad.σ x).isLeft = x.isLeft := by cases x <;> rfl
lemma quad_α_isLeft (x : D ⊕ D) : (M.quad.α x).isLeft = !x.isLeft := by cases x <;> rfl
lemma quad_fp (x : D ⊕ D) : M.quad.α x ≠ x := by cases x <;> simp
lemma quad_inv (x : D ⊕ D) : M.quad.α (M.quad.α x) = x := by cases x <;> rfl

lemma quad_conn_step (d d' : D) (h : M.σ d = d' ∨ M.α d = d') :
    EqvGen (fun x y => M.quad.σ x = y ∨ M.quad.α x = y) (.inl d) (.inl d') := by
  rcases h with rfl | rfl
  · exact EqvGen.rel _ _ (Or.inl rfl)
  · refine EqvGen.trans _ (.inr d) _ (EqvGen.rel _ _ (Or.inr rfl)) ?_
    refine EqvGen.trans _ (.inr (M.σ⁻¹ (M.α d))) _ (EqvGen.rel _ _ (Or.inl rfl)) ?_
    refine EqvGen.trans _ (.inl (M.σ⁻¹ (M.α d))) _ (EqvGen.rel _ _ (Or.inr rfl)) ?_
    exact EqvGen.rel _ _ (Or.inl (by simp))

lemma quad_connected (hconn : ∀ d d', EqvGen (fun d d' => M.σ d = d' ∨ M.α d = d') d d') :
    ∀ x y, EqvGen (fun x y => M.quad.σ x = y ∨ M.quad.α x = y) x y := by
  have h1 : ∀ x : D ⊕ D, EqvGen (fun x y => M.quad.σ x = y ∨ M.quad.α x = y) x
      (.inl (Sum.elim id id x)) := by
    rintro (d | d)
    · exact EqvGen.refl _
    · exact EqvGen.rel _ _ (Or.inr rfl)
  intro x y
  refine EqvGen.trans _ _ _ (h1 x) (EqvGen.trans _ _ _ ?_ (EqvGen.symm _ _ (h1 y)))
  exact eqvGen_map' Sum.inl (quad_conn_step M) (hconn _ _)

lemma quad_isConnected (hconn : M.IsConnected) : M.quad.IsConnected := by
  obtain ⟨⟨d⟩, h⟩ := card_quot_eq_one_iff.1 hconn
  exact card_quot_eq_one_iff.2 ⟨⟨.inl d⟩, quad_connected M h⟩

lemma minimalPeriod_eq_four {X : Type*} {f : X → X} {x : X} (h4 : f (f (f (f x))) = x)
    (h1 : f x ≠ x) (h2 : f (f x) ≠ x) : minimalPeriod f x = 4 := by
  have hp : IsPeriodicPt f 4 x := h4
  have hpos : 0 < minimalPeriod f x := hp.minimalPeriod_pos (by norm_num)
  have hd : minimalPeriod f x ∣ 4 := hp.minimalPeriod_dvd
  have hit : f^[minimalPeriod f x] x = x := iterate_minimalPeriod
  have hle : minimalPeriod f x ≤ 4 := Nat.le_of_dvd (by norm_num) hd
  obtain ⟨n, hn⟩ : ∃ n, minimalPeriod f x = n := ⟨_, rfl⟩
  rw [hn] at hpos hd hit hle ⊢
  interval_cases n
  · exact absurd hit h1
  · exact absurd hit h2
  · norm_num at hd
  · rfl

lemma quad_face_period (hfp : ∀ d, M.α d ≠ d) (hinv : ∀ d, M.α (M.α d) = d) (x : D ⊕ D) :
    minimalPeriod (fun y => M.quad.σ (M.quad.α y)) x = 4 := by
  apply minimalPeriod_eq_four
  · cases x <;> simp [hinv]
  · cases x <;> simp
  · cases x <;> simp [hfp, Equiv.symm_apply_eq]

lemma quad_numFaces (hinv : ∀ d, M.α (M.α d) = d) : M.quad.numFaces = M.numEdges := by
  unfold numFaces numEdges
  apply card_quot_eq (Sum.elim id M.σ) Sum.inl
  · rintro (d | d) _ rfl
    · exact EqvGen.rel _ _ (by simp)
    · simpa using EqvGen.refl (M.σ d)
  · rintro d _ rfl
    refine EqvGen.trans _ (.inr (M.σ⁻¹ (M.α d))) _ (EqvGen.rel _ _ (by simp)) ?_
    exact EqvGen.rel _ _ (by simp)
  · rintro (d | d)
    · exact EqvGen.refl _
    · exact EqvGen.symm _ _ (EqvGen.rel _ _ (by simp))
  · intro d; exact EqvGen.refl _

/-- Classes of a sum permutation. -/
def quotSumEquiv {A B : Type*} (f : Perm A) (g : Perm B) :
    Quot (fun x y => Equiv.sumCongr f g x = y) ≃
      Quot (fun x y => f x = y) ⊕ Quot (fun x y => g x = y) where
  toFun := Quot.lift (Sum.elim (fun a => .inl (Quot.mk _ a)) (fun b => .inr (Quot.mk _ b)))
    (by
      rintro (a | a) _ rfl
      · exact congrArg Sum.inl (Quot.sound rfl)
      · exact congrArg Sum.inr (Quot.sound rfl))
  invFun := Sum.elim (Quot.lift (fun a => Quot.mk _ (Sum.inl a)) (fun a _ h => Quot.sound (by
      subst h; rfl)))
    (Quot.lift (fun a => Quot.mk _ (Sum.inr a)) (fun a _ h => Quot.sound (by subst h; rfl)))
  left_inv x := by
    induction x using Quot.ind with
    | mk x => cases x <;> rfl
  right_inv x := by
    rcases x with x | x <;> induction x using Quot.ind <;> rfl

lemma quad_numVertices [Finite D] (hinv : ∀ d, M.α (M.α d) = d) :
    M.quad.numVertices = M.numVertices + M.numFaces := by
  have := finite_quot (fun d d' : D => M.σ d = d')
  have := finite_quot (fun d d' : D => (M.σ⁻¹ * M.α) d = d')
  unfold numVertices
  show Nat.card (Quot fun x y => (Equiv.sumCongr M.σ (M.σ⁻¹ * M.α)) x = y) = _
  rw [Nat.card_congr (quotSumEquiv M.σ (M.σ⁻¹ * M.α)), Nat.card_sum]
  congr 1
  unfold numFaces
  apply card_quot_eq M.α M.α
  · rintro a _ rfl
    exact EqvGen.symm _ _ (EqvGen.rel _ _ (by simp [Perm.mul_apply, hinv]))
  · rintro a _ rfl
    exact EqvGen.symm _ _ (EqvGen.rel _ _ (by simp [Perm.mul_apply, hinv]))
  · intro a; rw [hinv]; exact EqvGen.refl _
  · intro a; rw [hinv]; exact EqvGen.refl _

end Quad

/-- **U8, part (a)** (l.791). For a planar map `M` with `n` edges, `Q(M)` is a planar map whose
faces are all quadrilaterals, with exactly `n` faces (one per edge of `M`) and `V + F` vertices.
It is bipartite: every `Q`-edge joins a vertex of `M` (`inl` side) to a face of `M` (`inr` side). -/
theorem _root_.Sheffield.quad_isPlanar {D : Type*} [Fintype D] (M : CombMap D) (hM : M.IsPlanar) :
    M.quad.IsPlanar ∧
      (∀ x, Function.minimalPeriod (fun y => M.quad.σ (M.quad.α y)) x = 4) ∧
      M.quad.numFaces = M.numEdges ∧
      M.quad.numVertices = M.numVertices + M.numFaces ∧
      ∀ x, (M.quad.σ x).isLeft = x.isLeft ∧ (M.quad.α x).isLeft = !x.isLeft := by
  classical
  obtain ⟨hfp, hinv, hconn, heul⟩ := hM
  have hE := card_eq_two_mul_numEdges M hfp hinv
  have hEQ := card_eq_two_mul_numEdges M.quad (quad_fp M) (quad_inv M)
  rw [Fintype.card_sum] at hEQ
  refine ⟨⟨quad_fp M, quad_inv M, quad_isConnected M hconn, ?_⟩, quad_face_period M hfp hinv,
    quad_numFaces M hinv, quad_numVertices M hinv,
    fun x => ⟨quad_σ_isLeft M x, quad_α_isLeft M x⟩⟩
  rw [quad_numVertices M hinv, quad_numFaces M hinv]
  push_cast
  omega

/-- **U8, part (b)** (l.148): `M ↦ Q(M)` is injective on rooted planar maps up to isomorphism. The
root of `Q(M)` is the `Q`-dart at the root vertex in the root corner. -/
theorem _root_.Sheffield.quad_injective {D D' : Type*} [Fintype D] [Fintype D'] (M : CombMap D) (M' : CombMap D')
    (hM : M.IsPlanar) (hM' : M'.IsPlanar) (r : D) (r' : D')
    (h : CombMap.RIso M.quad (.inl r) ∅ M'.quad (.inl r') ∅) : CombMap.RIso M r ∅ M' r' ∅ := by
  obtain ⟨e, hσ, hα, hr, -⟩ := h
  have hconnQ := quad_connected M (card_quot_eq_one_iff.1 hM.2.2.1).2
  have side : ∀ x, (e x).isLeft = x.isLeft := by
    intro x
    have := eqvGen_invariant (fun x => (e x).isLeft = x.isLeft) ?_ (hconnQ (.inl r) x)
    · exact this.1 (by rw [hr]; rfl)
    · rintro a b (h | h) <;> subst h
      · rw [hσ, quad_σ_isLeft, quad_σ_isLeft]
      · rw [hα, quad_α_isLeft, quad_α_isLeft]
        generalize (e a).isLeft = u
        generalize a.isLeft = v
        cases u <;> cases v <;> decide
  have side' : ∀ y, (e.symm y).isLeft = y.isLeft := fun y => by
    rw [← side, e.apply_symm_apply]
  let f : D → D' := fun d => Sum.elim id (fun _ => r') (e (.inl d))
  let g : D' → D := fun d => Sum.elim id (fun _ => r) (e.symm (.inl d))
  have hf : ∀ d, e (.inl d) = .inl (f d) := by
    intro d
    have := side (.inl d)
    simp only [f]
    cases h : e (.inl d) with
    | inl y => rfl
    | inr y => rw [h] at this; simp at this
  have hg : ∀ d, e.symm (.inl d) = .inl (g d) := by
    intro d
    have := side' (.inl d)
    simp only [g]
    cases h : e.symm (.inl d) with
    | inl y => rfl
    | inr y => rw [h] at this; simp at this
  refine ⟨⟨f, g, fun d => ?_, fun d => ?_⟩, fun d => ?_, fun d => ?_, ?_, fun d => by simp⟩
  · apply Sum.inl_injective
    rw [← hg, ← hf, e.symm_apply_apply]
  · apply Sum.inl_injective
    rw [← hf, ← hg, e.apply_symm_apply]
  · show f (M.σ d) = M'.σ (f d)
    apply Sum.inl_injective
    have h1 : (Sum.inl (M'.σ (f d)) : D' ⊕ D') = M'.quad.σ (.inl (f d)) := rfl
    rw [← hf, h1, ← hf, ← hσ]; rfl
  · show f (M.α d) = M'.α (f d)
    apply Sum.inl_injective
    have h1 : (Sum.inl (M.α d) : D ⊕ D) =
        M.quad.σ (M.quad.α (M.quad.σ (M.quad.α (.inl d)))) := by simp
    have h2 : (Sum.inl (M'.α (f d)) : D' ⊕ D') =
        M'.quad.σ (M'.quad.α (M'.quad.σ (M'.quad.α (.inl (f d))))) := by simp
    rw [← hf, h1, hσ, hα, hσ, hα, hf, h2]
  · show f r = r'
    apply Sum.inl_injective
    rw [← hf, hr]

/-- **U8, part (c)** (l.148): every rooted bipartite planar quadrangulation is `Q(M)` for some
rooted planar map `M` (with half as many darts). The root vertex of the quadrangulation becomes a
vertex of `M`. -/
theorem _root_.Sheffield.quad_surjective {D' : Type*} [Fintype D'] (Q : CombMap D') (hQ : Q.IsPlanar)
    (h4 : ∀ x, Function.minimalPeriod (fun y => Q.σ (Q.α y)) x = 4)
    (hbip : ∃ c : D' → Bool, (∀ x, c (Q.σ x) = c x) ∧ ∀ x, c (Q.α x) ≠ c x) (r' : D') :
    ∃ (M : CombMap (Fin (Fintype.card D' / 2))) (r : Fin (Fintype.card D' / 2)),
      M.IsPlanar ∧ CombMap.RIso M.quad (.inl r) ∅ Q r' ∅ := by
  classical
  obtain ⟨c, hcσ, hcα⟩ := hbip
  obtain ⟨hfp, hinv, hconn, heul⟩ := hQ
  have hcα' : ∀ x, c (Q.α x) = !c x := by
    intro x
    have := hcα x
    cases h : c x <;> cases h' : c (Q.α x) <;> simp_all
  set φ : D' → D' := fun y => Q.σ (Q.α y) with hφ
  have hφφ : ∀ x, c (φ (φ x)) = c x := by intro x; simp [φ, hcσ, hcα']
  have hφ4 : ∀ x, φ (φ (φ (φ x))) = x := fun x => by
    have := iterate_minimalPeriod (f := φ) (x := x)
    rw [h4 x] at this
    exact this
  have hφ2 : ∀ x, φ (φ x) ≠ x := by
    intro x hx
    have : minimalPeriod φ x ∣ 2 := IsPeriodicPt.minimalPeriod_dvd (show φ^[2] x = x from hx)
    rw [h4] at this
    norm_num at this
  set c₀ := c r' with hc₀
  let S := {x : D' // c x = c₀}
  let αS : Perm S :=
    { toFun := fun x => ⟨φ (φ x.1), (hφφ x.1).trans x.2⟩
      invFun := fun x => ⟨φ (φ x.1), (hφφ x.1).trans x.2⟩
      left_inv := fun x => Subtype.ext (hφ4 x.1)
      right_inv := fun x => Subtype.ext (hφ4 x.1) }
  let σS : Perm S := Q.σ.subtypePerm (p := fun x => c x = c₀) (fun x => by simp [hcσ])
  have hαS : ∀ s : S, (αS s).1 = φ (φ s.1) := fun s => rfl
  have hσS : ∀ s : S, (σS s).1 = Q.σ s.1 := fun s => rfl
  let MS : CombMap S := ⟨σS, αS⟩
  have hMSfp : ∀ s, MS.α s ≠ s := fun s h => hφ2 s.1 (congrArg Subtype.val h)
  have hMSinv : ∀ s, MS.α (MS.α s) = s := fun s => Subtype.ext (hφ4 s.1)
  -- the isomorphism `Q(MS) ≅ Q`
  have hother : ∀ y, ¬ c y = c₀ → c (Q.α y) = c₀ := by
    intro y hy
    rw [hcα']
    cases h : c y <;> cases h' : c₀ <;> simp_all
  let ψ : S ⊕ S → D' := Sum.elim Subtype.val (fun s => Q.α s.1)
  let ψinv : D' → S ⊕ S := fun y =>
    if h : c y = c₀ then .inl ⟨y, h⟩ else .inr ⟨Q.α y, hother y h⟩
  have hnot : ∀ s : S, ¬ c (Q.α s.1) = c₀ := by
    intro s h
    rw [hcα', s.2] at h
    cases h' : c₀ <;> simp_all
  let eψ : S ⊕ S ≃ D' :=
    { toFun := ψ
      invFun := ψinv
      left_inv := by
        rintro (s | s)
        · simp [ψ, ψinv, s.2]
        · simp only [ψ, ψinv, Sum.elim_inr, dif_neg (hnot s)]
          congr 1
          exact Subtype.ext (hinv s.1)
      right_inv := by
        intro y
        by_cases h : c y = c₀
        · simp [ψ, ψinv, h]
        · simp [ψ, ψinv, h, hinv] }
  have heψσ : ∀ x, eψ (MS.quad.σ x) = Q.σ (eψ x) := by
    rintro (s | s)
    · rfl
    · show Q.α (σS⁻¹ (αS s)).1 = Q.σ (Q.α s.1)
      have hw : Q.σ (σS⁻¹ (αS s)).1 = Q.σ (Q.α (Q.σ (Q.α s.1))) := by
        rw [← hσS, perm_apply_inv, hαS]
      rw [Q.σ.injective hw, hinv]
  have heψα : ∀ x, eψ (MS.quad.α x) = Q.α (eψ x) := by
    rintro (s | s)
    · rfl
    · exact (hinv s.1).symm
  -- planarity of `MS`
  have hMS : MS.IsPlanar := by
    refine ⟨hMSfp, hMSinv, ?_, ?_⟩
    · apply card_quot_eq_one_iff.2
      refine ⟨⟨⟨r', rfl⟩⟩, fun a b => ?_⟩
      let ρ : D' → S := fun y => if h : c y = c₀ then ⟨y, h⟩ else ⟨Q.α y, hother y h⟩
      have hρ : ∀ s : S, ρ s.1 = s := fun s => by simp [ρ, s.2]
      have hstep : ∀ y y', (Q.σ y = y' ∨ Q.α y = y') →
          EqvGen (fun d d' => MS.σ d = d' ∨ MS.α d = d') (ρ y) (ρ y') := by
        rintro y _ (rfl | rfl)
        · by_cases h : c y = c₀
          · have h' : c (Q.σ y) = c₀ := by rw [hcσ]; exact h
            refine EqvGen.rel _ _ (Or.inl ?_)
            simp only [ρ, dif_pos h, dif_pos h']
            rfl
          · have h' : ¬ c (Q.σ y) = c₀ := by rw [hcσ]; exact h
            simp only [ρ, dif_neg h, dif_neg h']
            have hw : MS.σ ⟨Q.α (Q.σ y), hother _ h'⟩ = MS.α ⟨Q.α y, hother y h⟩ := by
              apply Subtype.ext
              show Q.σ (Q.α (Q.σ y)) = φ (φ (Q.α y))
              simp [φ, hinv]
            refine EqvGen.trans _ (MS.α ⟨Q.α y, hother y h⟩) _ (EqvGen.rel _ _ (Or.inr rfl)) ?_
            rw [← hw]
            exact EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inl rfl))
        · by_cases h : c y = c₀
          · have h' : ¬ c (Q.α y) = c₀ := by rw [hcα', h]; cases h'' : c₀ <;> simp
            simp only [ρ, dif_pos h, dif_neg h']
            have : (⟨Q.α (Q.α y), hother _ h'⟩ : S) = ⟨y, h⟩ := Subtype.ext (hinv y)
            rw [this]
            exact EqvGen.refl _
          · have h' : c (Q.α y) = c₀ := hother y h
            simp only [ρ, dif_neg h, dif_pos h']
            exact EqvGen.refl _
      have hQall := (card_quot_eq_one_iff.1 hconn).2
      have := eqvGen_map' ρ hstep (hQall a.1 b.1)
      rwa [hρ, hρ] at this
    · obtain ⟨hV, hF, hE, -⟩ := iso_counts MS.quad Q eψ heψσ heψα
      rw [← hV, ← hF, ← hE, quad_numVertices MS hMSinv, quad_numFaces MS hMSinv] at heul
      have h1 := card_eq_two_mul_numEdges MS.quad (quad_fp MS) (quad_inv MS)
      have h2 := card_eq_two_mul_numEdges MS hMSfp hMSinv
      rw [Fintype.card_sum] at h1
      push_cast at heul ⊢
      omega
  -- transport to `Fin (|D'| / 2)`
  have hcard : Fintype.card S = Fintype.card D' / 2 := by
    have := Fintype.card_congr eψ
    rw [Fintype.card_sum] at this
    omega
  let eF : S ≃ Fin (Fintype.card D' / 2) := Fintype.equivFinOfCardEq hcard
  let M : CombMap (Fin (Fintype.card D' / 2)) := ⟨eF.permCongr MS.σ, eF.permCongr MS.α⟩
  have hFσ : ∀ s, eF (MS.σ s) = M.σ (eF s) := fun s => by simp [M]
  have hFα : ∀ s, eF (MS.α s) = M.α (eF s) := fun s => by simp [M]
  obtain ⟨hqσ, hqα⟩ := quad_conj MS M eF hFσ hFα
  let E := (Equiv.sumCongr eF eF).symm.trans eψ
  have hEσ : ∀ x, E (M.quad.σ x) = Q.σ (E x) := by
    intro x
    obtain ⟨y, rfl⟩ := (Equiv.sumCongr eF eF).surjective x
    simp only [E, Equiv.trans_apply]
    rw [← hqσ, Equiv.symm_apply_apply, Equiv.symm_apply_apply, heψσ]
  have hEα : ∀ x, E (M.quad.α x) = Q.α (E x) := by
    intro x
    obtain ⟨y, rfl⟩ := (Equiv.sumCongr eF eF).surjective x
    simp only [E, Equiv.trans_apply]
    rw [← hqα, Equiv.symm_apply_apply, Equiv.symm_apply_apply, heψα]
  refine ⟨M, eF ⟨r', rfl⟩, isPlanar_of_iso MS M eF hFσ hFα hMS,
    ⟨E, hEσ, hEα, ?_, fun d => by simp⟩⟩
  simp [E, eψ, ψ]

/-! ## U10: the Mullin word

Plan. Let `d_n = tour^n r` and `N = |D|`. By U9c, `n ↦ d_n` is a bijection `[0, N) → D`, so each
`i < N` has a unique partner `p i < N` with `d_{p i} = α d_i`. Position `i` of the Mullin word is a
burger iff `i < p i`, and its type is `H` iff `d_i ∈ T`.

*Non-crossing* (`noncross_tree`). If `i < k < p i` with `d_i, d_k ∈ T`, then `i < p k < p i`.
Proof: remove the edge `e = d_i` from `T`, giving `T₀`. Then `tour T₀ = tour T ∘ swap e (α e)`,
so `d_k ↦ … ↦ d_{p i} = α e` and `d_m ↦ … ↦ e` for `m ∉ (i, p i]` along the tour of `T₀`. By the
submap Euler relation, `e` and `α e` are in different components of `T₀` (otherwise `T₀` would
have zero loops). As `d_k`, `d_{p k}` are joined by an edge of `T₀`, `p k ∈ (i, p i)`. For edges not
in `T` we apply this to the dual map with the dual tree `univ \ T`, which has the same tour.

*Stack invariant* (`mullin_inv`). After reading `k` letters, the stack of `matchRun` is the
increasing list of the burgers `i < k` with `p i ≥ k`, there are no unmatched orders, and the
matched pairs are the `(i, p i)` with `i < p i < k`. At an order `k`, the topmost burger of the
right type is `p k`: a later burger `j` of that type, still on the stack, would cross `(p k, k)`.
-/

section Mullin

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The partner index: the `j < N` with `s j = a (s i)` (junk `0` if none). -/
def partner (a : D → D) (s : ℕ → D) (N i : ℕ) : ℕ :=
  if h : ∃ j, j < N ∧ s j = a (s i) then Nat.find h else 0

/-- Properties of the dart sequence of a single-cycle tour. -/
structure SeqFacts (a : D → D) (s : ℕ → D) (N : ℕ) : Prop where
  per : ∀ n, s (n + N) = s n
  inj : ∀ i j, i < N → j < N → s i = s j → i = j
  surj : ∀ x, ∃ i, i < N ∧ s i = x
  afp : ∀ x, a x ≠ x
  ainv : ∀ x, a (a x) = x

section Partner

variable {a : D → D} {s : ℕ → D} {N : ℕ} (h : SeqFacts a s N)
include h

lemma partner_spec (i : ℕ) : partner a s N i < N ∧ s (partner a s N i) = a (s i) := by
  have hex : ∃ j, j < N ∧ s j = a (s i) := h.surj _
  unfold partner
  rw [dif_pos hex]
  exact Nat.find_spec hex

lemma partner_unique {i j : ℕ} (hj : j < N) (hs : s j = a (s i)) : partner a s N i = j :=
  h.inj _ _ (partner_spec h i).1 hj ((partner_spec h i).2.trans hs.symm)

lemma partner_partner {i : ℕ} (hi : i < N) : partner a s N (partner a s N i) = i :=
  partner_unique h hi (by rw [(partner_spec h i).2, h.ainv])

lemma partner_ne {i : ℕ} : partner a s N i ≠ i := fun he =>
  h.afp (s i) (by rw [← (partner_spec h i).2, he])

end Partner

lemma tour_seqFacts (M : CombMap D) (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T)
    (r : D) : SeqFacts M.α (fun n => (M.tour T)^[n] r) (Fintype.card D) := by
  obtain ⟨h1, h2⟩ := tour_single_cycle M hM T hT r
  have hsurj : Function.Surjective (fun i : Fin (Fintype.card D) => (M.tour T)^[i.1] r) := by
    intro x
    obtain ⟨i, hi, hx⟩ := h2 x
    exact ⟨⟨i, hi⟩, hx⟩
  have hbij := (Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, by simp⟩
  refine ⟨fun n => ?_, fun i j hi hj hij => ?_, h2, hM.1, hM.2.1⟩
  · show (M.tour T)^[n + Fintype.card D] r = (M.tour T)^[n] r
    rw [Function.iterate_add_apply, h1]
  · have := hbij.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hij
    exact congrArg Fin.val this

/-- The partner index for the tour of `(M, T)` from `r`. -/
def pt (M : CombMap D) (T : Finset D) (r : D) (i : ℕ) : ℕ :=
  partner M.α (fun n => (M.tour T)^[n] r) (Fintype.card D) i

lemma erase_pair_spec (M : CombMap D) (hinv : ∀ d, M.α (M.α d) = d) (T : Finset D)
    (hT : M.EdgeClosed T) (e : D) (he : e ∈ T) :
    M.EdgeClosed ((T.erase e).erase (M.α e)) ∧ e ∉ (T.erase e).erase (M.α e) ∧
      insert e (insert (M.α e) ((T.erase e).erase (M.α e))) = T := by
  refine ⟨?_, by simp, ?_⟩
  · intro d hd
    simp only [Finset.mem_erase] at hd ⊢
    obtain ⟨h1, h2, h3⟩ := hd
    refine ⟨?_, ?_, hT _ h3⟩
    · intro h; exact h2 (by rw [← hinv d, h, hinv])
    · intro h; exact h1 (by rw [← hinv d, h])
  · ext d
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨_, _, h⟩)
      · exact he
      · exact hT _ he
      · exact h
    · intro h
      by_cases h1 : d = e
      · exact Or.inl h1
      · by_cases h2 : d = M.α e
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h2, h1, h⟩)

/-- Non-crossing of tree edges in the tour. -/
lemma noncross_tree (M : CombMap D) (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T)
    (r : D) (i k : ℕ) (hi : i < Fintype.card D) (hik : i < k) (hkj : k < pt M T r i)
    (hTi : (M.tour T)^[i] r ∈ T) (hTk : (M.tour T)^[k] r ∈ T) :
    i < pt M T r k ∧ pt M T r k < pt M T r i := by
  have hS := tour_seqFacts M hM T hT r
  set N := Fintype.card D with hN
  set dd : ℕ → D := fun n => (M.tour T)^[n] r with hdd
  have hfp := hM.1
  have hinv := hM.2.1
  set j := pt M T r i with hjdef
  obtain ⟨hjN, hjs⟩ := partner_spec hS i
  change j < N at hjN
  change dd j = M.α (dd i) at hjs
  set e := dd i with he
  obtain ⟨hT₀, he0, hins⟩ := erase_pair_spec M hinv T hT.1 e hTi
  set T₀ := (T.erase e).erase (M.α e) with hT₀def
  set τ := tourPerm M hinv T₀ hT₀ with hτdef
  have hτ : ∀ x, τ x = M.tour T (swap e (M.α e) x) := by
    intro x
    have := tour_insert M hinv T₀ hT₀ e he0 (swap e (M.α e) x)
    rw [hins] at this
    rw [this, Perm.mul_apply, swap_apply_self]
  have hiter : ∀ n m, (∀ t < m, dd (n + t) ≠ e ∧ dd (n + t) ≠ M.α e) →
      (⇑τ)^[m] (dd n) = dd (n + m) := by
    intro n m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hav
      rw [Function.iterate_succ_apply', ih (fun t ht => hav t (by omega)), hτ,
        swap_apply_of_ne_of_ne (hav m (by omega)).1 (hav m (by omega)).2]
      show M.tour T ((M.tour T)^[n + m] r) = (M.tour T)^[n + (m + 1)] r
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
  have havoid : ∀ t, t < N → t ≠ i → t ≠ j → dd t ≠ e ∧ dd t ≠ M.α e := by
    intro t ht hti htj
    refine ⟨fun h => hti (hS.inj _ _ ht hi h), fun h => htj (hS.inj _ _ ht hjN (h.trans hjs.symm))⟩
  -- `e` and `α e` lie in different components of `T₀`
  have hnot : ¬ EqvGen (compRel M T₀) e (M.α e) := by
    intro hrel
    have hcomp := comp_insert M hinv T₀ e
    rw [hins, card_addP_of_rel hrel] at hcomp
    have hG := G_eq_zero M hM T₀ hT₀
    unfold MapAux.G at hG
    have hc := card_ins M hfp hinv T₀ hT₀ e he0
    rw [hins] at hc
    obtain ⟨m, hm⟩ := even_card M hfp hinv T hT.1
    obtain ⟨_, hc1, hcard⟩ := hT
    have : Finite (Quot fun d d' : D => M.tour T₀ d = d') := finite_quot _
    have : Nonempty (Quot fun d d' : D => M.tour T₀ d = d') := ⟨Quot.mk _ r⟩
    have hl : 0 < M.numLoops T₀ := Nat.card_pos
    have hc0 : M.numComponents T₀ = 1 := by rw [← hc1, hcomp]; rfl
    rw [hc0] at hG
    push_cast at hG
    omega
  have hτc : ∀ x y, EqvGen (fun x y => τ x = y) x y → EqvGen (compRel M T₀) x y :=
    fun x y h => eqvGen_of_imp (fun x _ h' => h' ▸ tour_sub_comp M T₀ x) h
  by_contra hcon
  have hkN : k < N := by omega
  have hki : k ≠ i := by omega
  have hkj' : k ≠ j := by omega
  obtain ⟨hke, hkae⟩ := havoid k hkN hki hkj'
  have hk0 : dd k ∈ T₀ := by
    simp only [hT₀def, Finset.mem_erase]
    exact ⟨hkae, hke, hTk⟩
  obtain ⟨hpkN, hpks⟩ := partner_spec hS k
  change pt M T r k < N at hpkN
  change dd (pt M T r k) = M.α (dd k) at hpks
  set q := pt M T r k with hq
  have hstep1 : EqvGen (compRel M T₀) (dd k) (dd q) := EqvGen.rel _ _ (Or.inr ⟨hk0, hpks.symm⟩)
  have hA : EqvGen (fun x y => τ x = y) (dd k) (M.α e) := by
    have := iter_rel (⇑τ) (dd k) (j - k)
    rwa [hiter k (j - k) (fun t ht => havoid _ (by omega) (by omega) (by omega)),
      show k + (j - k) = j by omega, hjs] at this
  have hqj : q ≠ j := by
    intro h
    rw [h, hjs] at hpks
    have : dd i = dd k := by
      have := congrArg M.α hpks
      rwa [hinv, hinv] at this
    exact hki (hS.inj _ _ hkN hi this.symm)
  have hB : EqvGen (fun x y => τ x = y) (dd q) e := by
    rcases Nat.lt_or_ge i q with hiq | hqi
    · have hjq : j < q := by
        rcases Nat.lt_or_ge q j with h | h
        · exact absurd ⟨hiq, h⟩ hcon
        · omega
      have h1 := iter_rel (⇑τ) (dd q) (N - q)
      rw [hiter q (N - q) (fun t ht => havoid _ (by omega) (by omega) (by omega)),
        show q + (N - q) = 0 + N by omega, hS.per] at h1
      have h2 := iter_rel (⇑τ) (dd 0) i
      rw [hiter 0 i (fun t ht => havoid _ (by omega) (by omega) (by omega)), zero_add] at h2
      exact EqvGen.trans _ _ _ h1 h2
    · have h1 := iter_rel (⇑τ) (dd q) (i - q)
      rwa [hiter q (i - q) (fun t ht => havoid _ (by omega) (by omega) (by omega)),
        show q + (i - q) = i by omega] at h1
  apply hnot
  exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (hτc _ _ hB))
    (EqvGen.trans _ _ _ (EqvGen.symm _ _ hstep1) (hτc _ _ hA))

lemma pt_dual (M : CombMap D) (hinv : ∀ d, M.α (M.α d) = d) (T : Finset D) (r : D) (i : ℕ) :
    pt M.dual (Finset.univ \ T) r i = pt M T r i := by
  unfold pt
  rw [dual_tour M hinv T]
  rfl

/-- Non-crossing of non-tree edges (via the dual tree). -/
lemma noncross_cotree (M : CombMap D) (hM : M.IsPlanar) (T : Finset D)
    (hT : M.IsSpanningTree T) (r : D) (i k : ℕ) (hi : i < Fintype.card D) (hik : i < k)
    (hkj : k < pt M T r i) (hTi : (M.tour T)^[i] r ∉ T) (hTk : (M.tour T)^[k] r ∉ T) :
    i < pt M T r k ∧ pt M T r k < pt M T r i := by
  have hinv := hM.2.1
  have := noncross_tree M.dual (dual_isPlanar M hM) (Finset.univ \ T)
    (dual_spanningTree M hM T hT) r i k hi hik (by rwa [pt_dual M hinv])
    (by rw [dual_tour M hinv T]; simpa using hTi) (by rw [dual_tour M hinv T]; simpa using hTk)
  rwa [pt_dual M hinv, pt_dual M hinv] at this

/-- The burger type of position `i`. -/
def tyAt (M : CombMap D) (T : Finset D) (r : D) (i : ℕ) : Burger :=
  if (M.tour T)^[i] r ∈ T then .H else .C

/-- The symbol at position `i` of the Mullin word. -/
def symAt (M : CombMap D) (T : Finset D) (r : D) (i : ℕ) : Sym :=
  if i < pt M T r i then .burger (tyAt M T r i) else .order (tyAt M T r i)

lemma mullinWord_eq (M : CombMap D) (hM : M.IsPlanar) (r : D) (T : Finset D)
    (hT : M.IsSpanningTree T) :
    M.mullinWord r T = (List.range (Fintype.card D)).map (symAt M T r) := by
  have hS := tour_seqFacts M hM T hT r
  unfold mullinWord
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  have hfirst : (M.α ((M.tour T)^[k] r) ∉
      (List.range k).map (fun j => (M.tour T)^[j] r)) ↔ k < pt M T r k := by
    rw [List.mem_map]
    constructor
    · intro h
      rcases Nat.lt_or_ge k (pt M T r k) with h' | h'
      · exact h'
      · exfalso
        have hne : pt M T r k ≠ k := partner_ne hS
        exact h ⟨pt M T r k, List.mem_range.2 (by omega), (partner_spec hS k).2⟩
    · rintro h ⟨j, hj, hjs⟩
      rw [List.mem_range] at hj
      have := partner_unique hS (by omega) hjs
      change pt M T r k = j at this
      omega
  simp only [decide_eq_decide.mpr hfirst]
  simp only [symAt, tyAt]
  by_cases hT' : (M.tour T)^[k] r ∈ T <;> by_cases hl : k < pt M T r k <;>
    simp [hT', hl]

/-- The stack invariant of `matchRun` on the prefixes of the Mullin word. -/
lemma mullin_inv (M : CombMap D) (hM : M.IsPlanar) (r : D) (T : Finset D)
    (hT : M.IsSpanningTree T) (k : ℕ) (hk : k ≤ Fintype.card D) :
    let st := matchRun ((List.range k).map (symAt M T r))
    st.orders = [] ∧ st.stack.Pairwise (fun x y => x.1 < y.1) ∧
      (∀ q, q ∈ st.stack ↔ q.1 < k ∧ k ≤ pt M T r q.1 ∧ q.2 = tyAt M T r q.1) ∧
      ∀ x y, (x, y) ∈ st.pairs ↔ y < k ∧ x < y ∧ pt M T r x = y := by
  have hS := tour_seqFacts M hM T hT r
  have hinv := hM.2.1
  set N := Fintype.card D
  have hpp : ∀ i, i < N → pt M T r (pt M T r i) = i := fun i hi => partner_partner hS hi
  have hpN : ∀ i, pt M T r i < N := fun i => (partner_spec hS i).1
  have hpne : ∀ i, pt M T r i ≠ i := fun i => partner_ne hS
  have hty : ∀ i, tyAt M T r (pt M T r i) = tyAt M T r i := by
    intro i
    have h1 : (M.tour T)^[pt M T r i] r = M.α ((M.tour T)^[i] r) := (partner_spec hS i).2
    unfold tyAt
    rw [h1]
    have : M.α ((M.tour T)^[i] r) ∈ T ↔ (M.tour T)^[i] r ∈ T :=
      ⟨fun h => by simpa [hinv] using hT.1 _ h, fun h => hT.1 _ h⟩
    by_cases h : (M.tour T)^[i] r ∈ T
    · simp [h, this.2 h]
    · simp [h, mt this.1 h]
  -- crossing is impossible for burgers of the same type
  have hcross : ∀ i j, i < j → j < pt M T r i → pt M T r i < pt M T r j → i < N →
      tyAt M T r i = tyAt M T r j → False := by
    intro i j hij hji hcr hi htyeq
    unfold tyAt at htyeq
    by_cases hTi : (M.tour T)^[i] r ∈ T
    · have hTj : (M.tour T)^[j] r ∈ T := by
        by_contra hTj; simp [hTi, hTj] at htyeq
      have := noncross_tree M hM T hT r i j hi hij hji hTi hTj
      omega
    · have hTj : (M.tour T)^[j] r ∉ T := by
        intro hTj; simp [hTi, hTj] at htyeq
      have := noncross_cotree M hM T hT r i j hi hij hji hTi hTj
      omega
  induction k with
  | zero =>
    simp [matchRun, MState.init]
  | succ k ih =>
    obtain ⟨ho, hpw, hmem, hpairs⟩ := ih (by omega)
    have hkN : k < N := by omega
    intro st
    have hst : st = MState.step (matchRun ((List.range k).map (symAt M T r)))
        (symAt M T r k, k) := by
      simp only [st]
      rw [List.range_succ, List.map_append, List.map_singleton, matchRun_snoc,
        List.length_map, List.length_range]
    rw [hst]
    set s0 := matchRun ((List.range k).map (symAt M T r)) with hs0
    rcases Nat.lt_or_gt_of_ne (hpne k).symm with hlt | hgt
    · -- a burger
      have hsym : symAt M T r k = .burger (tyAt M T r k) := by simp [symAt, hlt]
      rw [hsym]
      refine ⟨ho, ?_, ?_, ?_⟩
      · show (s0.stack ++ [(k, tyAt M T r k)]).Pairwise _
        rw [List.pairwise_append]
        refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb
        subst hb
        exact ((hmem a).1 ha).1
      · intro q
        show q ∈ s0.stack ++ [(k, tyAt M T r k)] ↔ _
        rw [List.mem_append, List.mem_singleton, hmem]
        constructor
        · rintro (⟨h1, h2, h3⟩ | rfl)
          · refine ⟨by omega, ?_, h3⟩
            have : pt M T r q.1 ≠ k := by
              intro h
              have := hpp q.1 (by omega)
              rw [h] at this
              omega
            omega
          · exact ⟨by simp, by simpa using hlt, rfl⟩
        · rintro ⟨h1, h2, h3⟩
          rcases Nat.lt_or_ge q.1 k with h | h
          · exact Or.inl ⟨h, by omega, h3⟩
          · right
            have hq1 : q.1 = k := by omega
            exact Prod.ext hq1 (by rw [h3, hq1])
      · intro x y
        show (x, y) ∈ s0.pairs ↔ _
        rw [hpairs]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, h2, h3⟩
          rcases Nat.lt_or_ge y k with h | h
          · exact h
          · exfalso
            have hyk : y = k := by omega
            have := hpp x (by omega)
            rw [h3, hyk] at this
            omega
    · -- an order
      have hsym : symAt M T r k = .order (tyAt M T r k) := by
        simp [symAt, show ¬ k < pt M T r k by omega]
      rw [hsym]
      have hstep : s0.step (Sym.order (tyAt M T r k), k) = s0.fill k (.ord (tyAt M T r k)) := rfl
      rw [hstep]
      have hq0 : (pt M T r k, tyAt M T r k) ∈ s0.stack := by
        rw [hmem]
        exact ⟨hgt, by rw [hpp k hkN], (hty k).symm⟩
      rcases fillM_cases s0 k (.ord (tyAt M T r k)) with ⟨-, hnone⟩ | ⟨j0, b, l1, l2, hb, he, hfb, hl2⟩
      · exfalso
        have := hnone _ hq0
        simp [Demand.fills] at this
      rw [he]
      have hbt : b = tyAt M T r k := by
        simp [Demand.fills] at hfb; exact hfb.symm
      subst hbt
      have hj0 : (j0, tyAt M T r k) ∈ s0.stack := by rw [hb]; simp
      obtain ⟨hj0k, hj0p, hj0t⟩ := (hmem _).1 hj0
      simp only at hj0k hj0p hj0t
      have hpw' := hpw
      rw [hb, List.pairwise_append, List.pairwise_cons] at hpw'
      obtain ⟨-, ⟨hxl2, -⟩, hl1x⟩ := hpw'
      have hj0eq : j0 = pt M T r k := by
        rw [hb, List.mem_append, List.mem_cons] at hq0
        rcases hq0 with h | h | h
        · exfalso
          have hlt1 : pt M T r k < j0 := hl1x _ h _ (List.mem_cons_self ..)
          have hne : pt M T r j0 ≠ k := by
            intro h'
            have := hpp j0 (by omega)
            rw [h'] at this
            omega
          exact hcross (pt M T r k) j0 hlt1 (by rw [hpp k hkN]; exact hj0k)
            (by rw [hpp k hkN]; omega) (hpN k) (by rw [hty, hj0t])
        · exact (congrArg Prod.fst h).symm
        · exfalso
          have := hl2 _ h
          simp [Demand.fills] at this
      subst hj0eq
      have hxnl1 : ∀ q ∈ l1, q ≠ (pt M T r k, tyAt M T r k) := fun q hq h =>
        lt_irrefl _ (h ▸ hl1x q hq _ (List.mem_cons_self ..))
      have hxnl2 : ∀ q ∈ l2, q ≠ (pt M T r k, tyAt M T r k) := fun q hq h =>
        lt_irrefl _ (h ▸ hxl2 q hq)
      refine ⟨ho, ?_, ?_, ?_⟩
      · show (l1 ++ l2).Pairwise _
        have : List.Sublist (l1 ++ l2) (l1 ++ (pt M T r k, tyAt M T r k) :: l2) :=
          (List.sublist_cons_self _ l2).append_left l1
        rw [hb] at hpw
        exact hpw.sublist this
      · intro q
        show q ∈ l1 ++ l2 ↔ _
        have hiff : q ∈ l1 ++ l2 ↔ q ∈ s0.stack ∧ q ≠ (pt M T r k, tyAt M T r k) := by
          rw [hb]
          simp only [List.mem_append, List.mem_cons]
          constructor
          · rintro (h | h)
            · exact ⟨Or.inl h, hxnl1 q h⟩
            · exact ⟨Or.inr (Or.inr h), hxnl2 q h⟩
          · rintro ⟨h | h | h, hne⟩
            · exact Or.inl h
            · exact absurd h hne
            · exact Or.inr h
        rw [hiff, hmem]
        constructor
        · rintro ⟨⟨h1, h2, h3⟩, hne⟩
          refine ⟨by omega, ?_, h3⟩
          have : pt M T r q.1 ≠ k := by
            intro h
            apply hne
            have hq1 : q.1 = pt M T r k := by rw [← h, hpp q.1 (by omega)]
            exact Prod.ext hq1 (by rw [h3, hq1, hty])
          omega
        · rintro ⟨h1, h2, h3⟩
          have hqk : q.1 < k := by
            rcases Nat.lt_or_ge q.1 k with h | h
            · exact h
            · exfalso
              have : q.1 = k := by omega
              rw [this] at h2
              omega
          refine ⟨⟨hqk, by omega, h3⟩, fun h => ?_⟩
          rw [h] at h2
          simp only at h2
          rw [hpp k hkN] at h2
          omega
      · intro x y
        show (x, y) ∈ s0.pairs ++ [(pt M T r k, k)] ↔ _
        rw [List.mem_append, List.mem_singleton, hpairs]
        constructor
        · rintro (⟨h1, h2, h3⟩ | h)
          · exact ⟨by omega, h2, h3⟩
          · simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨by omega, hgt, hpp _ hkN⟩
        · rintro ⟨h1, h2, h3⟩
          rcases Nat.lt_or_ge y k with h | h
          · exact Or.inl ⟨h, h2, h3⟩
          · right
            have hyk : y = k := by omega
            subst hyk
            have := hpp x (by omega)
            rw [h3] at this
            rw [this]

lemma mullin_final (M : CombMap D) (hM : M.IsPlanar) (r : D) (T : Finset D)
    (hT : M.IsSpanningTree T) :
    (matchRun (M.mullinWord r T)).orders = [] ∧ (matchRun (M.mullinWord r T)).stack = [] ∧
      ∀ x y, (x, y) ∈ (matchRun (M.mullinWord r T)).pairs ↔
        y < Fintype.card D ∧ x < y ∧ pt M T r x = y := by
  have hS := tour_seqFacts M hM T hT r
  obtain ⟨ho, -, hmem, hpairs⟩ := mullin_inv M hM r T hT (Fintype.card D) le_rfl
  rw [mullinWord_eq M hM r T hT]
  refine ⟨ho, ?_, hpairs⟩
  rw [List.eq_nil_iff_forall_not_mem]
  intro q hq
  have := ((hmem q).1 hq).2.1
  have := (partner_spec hS q.1).1
  change pt M T r q.1 < Fintype.card D at this
  omega

end Mullin

/-- **U10, part (a)** (l.810-812): the Mullin word of a tree-rooted planar map with `n` edges is a
word of length `2n` in `{C, H, c, h}` with `W̄ = ∅`. -/
theorem _root_.Sheffield.mullinWord_spec {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (r : D) (T : Finset D) (hT : M.IsSpanningTree T) :
    (M.mullinWord r T).length = 2 * M.numEdges ∧ Sym.flex ∉ M.mullinWord r T ∧
      reduce (M.mullinWord r T) = Reduced.empty := by
  obtain ⟨ho, hst, -⟩ := mullin_final M hM r T hT
  refine ⟨?_, ?_, ?_⟩
  · rw [mullinWord_eq M hM r T hT, List.length_map, List.length_range]
    exact card_eq_two_mul_numEdges M hM.1 hM.2.1
  · rw [mullinWord_eq M hM r T hT, List.mem_map]
    rintro ⟨k, -, hk⟩
    unfold symAt at hk
    split_ifs at hk
  · rw [← toR_matchRun]
    simp [toR, ho, hst, Reduced.empty]

/-- **U10, part (d)** (l.814): each quadrilateral of `Q` (i.e. each edge of `M`) is one burger. The
burger is added when the tour first visits the edge and ordered when it visits it the second time:
positions `i < j` are matched in the word iff the darts visited at times `i` and `j` are the two
darts of one edge. -/
theorem _root_.Sheffield.mullinWord_match_iff {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (r : D) (T : Finset D) (hT : M.IsSpanningTree T) (i j : ℕ)
    (hj : j < Fintype.card D) :
    FinMatch (M.mullinWord r T) i j ↔ i < j ∧ (M.tour T)^[j] r = M.α ((M.tour T)^[i] r) := by
  have hS := tour_seqFacts M hM T hT r
  obtain ⟨-, -, hpairs⟩ := mullin_final M hM r T hT
  unfold FinMatch
  rw [hpairs]
  constructor
  · rintro ⟨-, hij, hp⟩
    refine ⟨hij, ?_⟩
    rw [← hp]
    exact (partner_spec hS i).2
  · rintro ⟨hij, hs⟩
    exact ⟨hj, hij, partner_unique hS hj hs⟩

/-! ## U10 (b): injectivity of the Mullin encoding

Plan: by U9c the tour from the root enumerates the darts as `d_0, …, d_{N-1}`. The word
determines `N`, whether `d_n ∈ T` (the letter type) and, by U10d, the partner index `p n` with
`d_{p n} = α d_n`. Since `σ x = tour (α_T x)`, also `σ d_n = d_{p n + 1}` or `d_{n+1}`. Hence
`d_n ↦ d'_n` is an isomorphism. -/

lemma seq_mod {D : Type*} {a : D → D} {s : ℕ → D} {N : ℕ} (h : SeqFacts a s N) (n : ℕ) :
    s (n % N) = s n := by
  have key : ∀ m q, s (m + N * q) = s m := by
    intro m q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, h.per, ih]
  conv_rhs => rw [← Nat.mod_add_div n N]
  rw [key]

lemma sigma_eq_tour {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hinv : ∀ d, M.α (M.α d) = d) (T : Finset D) (hT : M.EdgeClosed T) (x : D) :
    M.σ x = M.tour T (if x ∈ T then M.α x else x) := by
  unfold tour
  by_cases h : x ∈ T
  · simp [h, hT x h, hinv]
  · simp [h]

/-- The type of a symbol (junk `C` for `F`). -/
def symTy : Sym → Burger
  | .burger b => b
  | .order b => b
  | .flex => .C

lemma symTy_symAt {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (T : Finset D)
    (r : D) (n : ℕ) : symTy (symAt M T r n) = tyAt M T r n := by
  unfold symAt; split_ifs <;> rfl

lemma tyAt_eq_H {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (T : Finset D)
    (r : D) (n : ℕ) : tyAt M T r n = .H ↔ (M.tour T)^[n] r ∈ T := by
  unfold tyAt; split_ifs with h <;> simp [h]

/-- The isomorphism `d_n ↦ d'_n` between tree-rooted maps with the same Mullin word. -/
lemma mullin_iso {D D' : Type*} [Fintype D] [DecidableEq D] [Fintype D']
    [DecidableEq D'] (M : CombMap D) (M' : CombMap D') (hM : M.IsPlanar) (hM' : M'.IsPlanar)
    (r : D) (r' : D') (T : Finset D) (T' : Finset D') (hT : M.IsSpanningTree T)
    (hT' : M'.IsSpanningTree T') (h : M.mullinWord r T = M'.mullinWord r' T') :
    ∃ e : D ≃ D', (∀ d, e (M.σ d) = M'.σ (e d)) ∧ (∀ d, e (M.α d) = M'.α (e d)) ∧
      (∀ n, e ((M.tour T)^[n] r) = (M'.tour T')^[n] r') ∧ ∀ d, d ∈ T ↔ e d ∈ T' := by
  have hS := tour_seqFacts M hM T hT r
  have hS' := tour_seqFacts M' hM' T' hT' r'
  set N := Fintype.card D with hN
  have hNN : Fintype.card D' = N := by
    have := congrArg List.length h
    rw [mullinWord_eq M hM r T hT, mullinWord_eq M' hM' r' T' hT'] at this
    simpa using this.symm
  have hN0 : 0 < N := Fintype.card_pos_iff.2 ⟨r⟩
  set dd : ℕ → D := fun n => (M.tour T)^[n] r with hdd
  set dd' : ℕ → D' := fun n => (M'.tour T')^[n] r' with hdd'
  have hsym : ∀ n < N, symAt M T r n = symAt M' T' r' n := by
    intro n hn
    have := congrArg (fun l => l[n]?) h
    simp only [mullinWord_eq M hM r T hT, mullinWord_eq M' hM' r' T' hT'] at this
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hn,
      List.getElem?_range (by omega)] at this
    simpa using this
  have hmemT : ∀ n < N, (dd n ∈ T ↔ dd' n ∈ T') := by
    intro n hn
    have := congrArg symTy (hsym n hn)
    rw [symTy_symAt, symTy_symAt] at this
    rw [← tyAt_eq_H, ← tyAt_eq_H, this]
  have hp : ∀ n < N, pt M T r n = pt M' T' r' n := by
    intro n hn
    obtain ⟨hjN, hjs⟩ := partner_spec hS n
    change pt M T r n < N at hjN
    change dd (pt M T r n) = M.α (dd n) at hjs
    set j := pt M T r n
    have hjn : j ≠ n := partner_ne hS
    symm
    rcases Nat.lt_or_gt_of_ne hjn with hlt | hgt
    · have h1 : FinMatch (M.mullinWord r T) j n :=
        (mullinWord_match_iff M hM r T hT j n hn).2 ⟨hlt, by
          show dd n = M.α (dd j); rw [hjs, hM.2.1]⟩
      rw [h] at h1
      obtain ⟨-, h2⟩ := (mullinWord_match_iff M' hM' r' T' hT' j n (by omega)).1 h1
      apply partner_unique hS' (by omega)
      show dd' j = M'.α (dd' n)
      change dd' n = M'.α (dd' j) at h2
      rw [h2, hM'.2.1]
    · have h1 : FinMatch (M.mullinWord r T) n j :=
        (mullinWord_match_iff M hM r T hT n j hjN).2 ⟨hgt, hjs⟩
      rw [h] at h1
      obtain ⟨-, h2⟩ := (mullinWord_match_iff M' hM' r' T' hT' n j (by omega)).1 h1
      exact partner_unique hS' (by omega) h2
  -- index maps
  let idx : D → ℕ := fun x => Nat.find (hS.surj x)
  have hidx : ∀ x, idx x < N ∧ dd (idx x) = x := fun x => Nat.find_spec (hS.surj x)
  let idx' : D' → ℕ := fun x => Nat.find (hS'.surj x)
  have hidx' : ∀ x, idx' x < Fintype.card D' ∧ dd' (idx' x) = x :=
    fun x => Nat.find_spec (hS'.surj x)
  have hidx_dd : ∀ n, idx (dd n) = n % N := by
    intro n
    exact hS.inj _ _ (hidx _).1 (Nat.mod_lt _ hN0) ((hidx _).2.trans (seq_mod hS n).symm)
  have hidx_dd' : ∀ n, idx' (dd' n) = n % N := by
    intro n
    exact hS'.inj _ _ (hidx' _).1 (by rw [hNN]; exact Nat.mod_lt _ hN0)
      ((hidx' _).2.trans (by rw [← hNN]; exact (seq_mod hS' n).symm))
  let f : D → D' := fun x => dd' (idx x)
  let g : D' → D := fun y => dd (idx' y)
  have hf : ∀ n, f (dd n) = dd' n := by
    intro n
    show dd' (idx (dd n)) = dd' n
    rw [hidx_dd, ← hNN]
    exact seq_mod hS' n
  have hg : ∀ n, g (dd' n) = dd n := by
    intro n
    show dd (idx' (dd' n)) = dd n
    rw [hidx_dd']
    exact seq_mod hS n
  have hdd_succ : ∀ n, M.tour T (dd n) = dd (n + 1) := fun n => by
    show M.tour T ((M.tour T)^[n] r) = (M.tour T)^[n + 1] r
    rw [Function.iterate_succ_apply']
  have hdd_succ' : ∀ n, M'.tour T' (dd' n) = dd' (n + 1) := fun n => by
    show M'.tour T' ((M'.tour T')^[n] r') = (M'.tour T')^[n + 1] r'
    rw [Function.iterate_succ_apply']
  refine ⟨⟨f, g, fun x => ?_, fun y => ?_⟩, fun x => ?_, fun x => ?_, ?_, fun x => ?_⟩
  · obtain ⟨n, -, rfl⟩ := hS.surj x
    show g (f (dd n)) = dd n
    rw [hf, hg]
  · obtain ⟨n, -, rfl⟩ := hS'.surj y
    show f (g (dd' n)) = dd' n
    rw [hg, hf]
  · obtain ⟨n, hn, rfl⟩ := hS.surj x
    show f (M.σ (dd n)) = M'.σ (f (dd n))
    rw [hf, sigma_eq_tour M hM.2.1 T hT.1, sigma_eq_tour M' hM'.2.1 T' hT'.1]
    by_cases hx : dd n ∈ T
    · have hx' : dd' n ∈ T' := (hmemT n hn).1 hx
      rw [if_pos hx, if_pos hx', ← (partner_spec hS n).2, ← (partner_spec hS' n).2, hdd_succ,
        hdd_succ', hf]
      change dd' (pt M T r n + 1) = dd' (pt M' T' r' n + 1)
      rw [hp n hn]
    · have hx' : dd' n ∉ T' := fun h' => hx ((hmemT n hn).2 h')
      rw [if_neg hx, if_neg hx', hdd_succ, hdd_succ', hf]
  · obtain ⟨n, hn, rfl⟩ := hS.surj x
    show f (M.α (dd n)) = M'.α (f (dd n))
    rw [hf, ← (partner_spec hS n).2, ← (partner_spec hS' n).2, hf]
    change dd' (pt M T r n) = dd' (pt M' T' r' n)
    rw [hp n hn]
  · exact hf
  · obtain ⟨n, hn, rfl⟩ := hS.surj x
    show dd n ∈ T ↔ f (dd n) ∈ T'
    rw [hf]
    exact hmemT n hn

/-- **U10, part (b)** (l.812): the Mullin word determines the tree-rooted map up to isomorphism. -/
theorem _root_.Sheffield.mullinWord_injective {D D' : Type*} [Fintype D] [DecidableEq D] [Fintype D']
    [DecidableEq D'] (M : CombMap D) (M' : CombMap D') (hM : M.IsPlanar) (hM' : M'.IsPlanar)
    (r : D) (r' : D') (T : Finset D) (T' : Finset D') (hT : M.IsSpanningTree T)
    (hT' : M'.IsSpanningTree T') (h : M.mullinWord r T = M'.mullinWord r' T') :
    CombMap.RIso M r T M' r' T' := by
  obtain ⟨e, hσ, hα, hdd, hT⟩ := mullin_iso M M' hM hM' r r' T T' hT hT' h
  exact ⟨e, hσ, hα, hdd 0, fun d => by simpa using hT d⟩

/-- **U11, part (c)** (l.846): a word determines the rooted map with edge subset up to
isomorphism. With parts (a) and (b), this says `Encodes` is a bijection between isomorphism
classes of rooted planar maps with `n` edges and an edge subset, and words of length `2n` in `Θ`
with `W̄ = ∅`. -/
theorem _root_.Sheffield.encodes_injective {D D' : Type*} [Fintype D] [DecidableEq D] [Fintype D']
    [DecidableEq D'] (M : CombMap D) (M' : CombMap D') (hM : M.IsPlanar) (hM' : M'.IsPlanar)
    (r : D) (r' : D') (T : Finset D) (T' : Finset D') (hT : M.EdgeClosed T)
    (hT' : M'.EdgeClosed T') (w : List Sym) (h : M.Encodes r T w) (h' : M'.Encodes r' T' w) :
    CombMap.RIso M r T M' r' T' := by
  obtain ⟨Tt, -, hTt, hw, hTT⟩ := h
  obtain ⟨Tt', -, hTt', hw', hTT'⟩ := h'
  obtain ⟨e, hσ, hα, hdd, hmem⟩ := mullin_iso M M' hM hM' r r' Tt Tt' hTt hTt' (hw.trans hw'.symm)
  have hfl : ∀ d, M.flippedAt r Tt w d ↔ M'.flippedAt r' Tt' w (e d) := by
    intro d
    unfold flippedAt
    constructor
    · rintro ⟨j, hj, hjf, hd | hd⟩
      · exact ⟨j, hj, hjf, Or.inl (by rw [hd, hdd])⟩
      · exact ⟨j, hj, hjf, Or.inr (by rw [hd, hα, hdd])⟩
    · rintro ⟨j, hj, hjf, hd | hd⟩
      · exact ⟨j, hj, hjf, Or.inl (e.injective (by rw [hd, hdd]))⟩
      · exact ⟨j, hj, hjf, Or.inr (e.injective (by rw [hd, hα, hdd]))⟩
  refine ⟨e, hσ, hα, hdd 0, fun d => ?_⟩
  simp only [Finset.mem_coe]
  rw [hTT, hTT', hmem, hfl]

/-! ## U11 (d) -/

lemma resolveWord_of_no_flex (w : List Sym) (hw : Sym.flex ∉ w) : resolveWord w = w := by
  unfold resolveWord
  conv_rhs => rw [← List.zipIdx_map_fst 0 w]
  apply List.map_congr_left
  rintro ⟨x, i⟩ hq
  have hx : x ∈ w := List.fst_mem_of_mem_zipIdx hq
  cases x with
  | flex => exact absurd hx hw
  | burger b => rfl
  | order b => rfl

/-- **U11, part (d)** (l.843): if `T` is a spanning tree, its word is its Mullin word (no `F`).
So U11 extends U10. -/
theorem _root_.Sheffield.encodes_spanningTree {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (r : D) (T : Finset D) (hT : M.IsSpanningTree T) :
    M.Encodes r T (M.mullinWord r T) := by
  obtain ⟨-, hF, hred⟩ := mullinWord_spec M hM r T hT
  refine ⟨T, hred, hT, (resolveWord_of_no_flex _ hF).symm, fun d => ?_⟩
  have : ¬ M.flippedAt r T (M.mullinWord r T) d := by
    rintro ⟨j, -, hjf, -⟩
    exact hF (List.mem_of_getElem? hjf)
  tauto

/-! ## U10 (c): surjectivity of the Mullin encoding

Plan. Let `w` have length `N = 2n`, no `F`, and `w̄ = ∅`.
1. *Matching.* A stack invariant for `matchRun` (`GInv`) shows that every position is matched,
   the matching `m` is an involution without fixed points, matched positions have the same type,
   and two matched pairs of the same type do not cross.
2. *The map.* Darts are positions `Fin N`, `α = m`, `T` = positions of type `H`, and
   `σ = rot ∘ α_T` where `rot i = i + 1 mod N`. Then the tour of `T` is `rot`, so the tour from
   `0` visits `0, 1, …, N-1` and the Mullin word is `w`.
3. *Planarity.* `V` = number of cycles of `rot ∘ α_T` and `F` = number of cycles of
   `rot ∘ α_{T^c}`. For a non-crossing partial matching `μ` with `k` pairs, `rot ∘ μ` has `k + 1`
   cycles (`nc_loops`): remove an innermost pair `(a, b)`; in `rot ∘ μ₀` the dart `a` reaches `b`
   through fixed points, and multiplying by `swap a b` splits that cycle (`split_cycles`). So
   `V + F = |T|/2 + |T^c|/2 + 2 = E + 2`.
-/

/-- Multiplying by `swap a b` with `a ≠ b` in one cycle splits that cycle. -/
lemma split_cycles {A : Type*} [Fintype A] [DecidableEq A] (π : Perm A) (a b : A) (hab : a ≠ b)
    (hrel : EqvGen (fun x y => π x = y) a b) :
    Nat.card (Quot fun x y => (π * swap a b) x = y) = Nat.card (Quot fun x y => π x = y) + 1 := by
  obtain ⟨n, hn⟩ := perm_reach π hrel
  have hex : ∃ k, 0 < k ∧ (⇑π)^[k] a = b :=
    ⟨n, Nat.pos_of_ne_zero (by rintro rfl; exact hab hn), hn⟩
  classical
  set k := Nat.find hex with hk
  obtain ⟨hk0, hkb⟩ := Nat.find_spec hex
  have hkb' : (⇑π)^[k] a = b := hkb
  have hmin : ∀ t, 0 < t → t < k → (⇑π)^[t] a ≠ b := fun t ht htk h =>
    Nat.find_min hex htk ⟨ht, h⟩
  set π' := π * swap a b with hπ'
  let P : A → Prop := fun x => ∃ t, 1 ≤ t ∧ t ≤ k ∧ (⇑π)^[t] a = x
  have hPa : ¬ P a := by
    rintro ⟨t, ht1, htk, hta⟩
    rcases Nat.lt_or_ge t k with h | h
    · apply hmin (k - t) (by omega) (by omega)
      calc (⇑π)^[k - t] a = (⇑π)^[k - t] ((⇑π)^[t] a) := by rw [hta]
        _ = (⇑π)^[k] a := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
        _ = b := hkb'
    · exact hab (by rw [← hta, show t = k by omega, hkb'])
  have hPb : P b := ⟨k, hk0, le_rfl, hkb'⟩
  have hπ'a : π' a = π b := by simp [π', Perm.mul_apply, swap_apply_left]
  have hπ'b : π' b = π a := by simp [π', Perm.mul_apply, swap_apply_right]
  have hπ'x : ∀ x, x ≠ a → x ≠ b → π' x = π x := fun x h1 h2 => by
    simp [π', Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  have hfwd : ∀ x, P x → P (π' x) := by
    rintro x ⟨t, ht1, htk, rfl⟩
    rcases Nat.lt_or_ge t k with h | h
    · have hne1 : (⇑π)^[t] a ≠ a := fun h' => hPa ⟨t, ht1, htk, h'⟩
      have hne2 := hmin t (by omega) h
      refine ⟨t + 1, by omega, by omega, ?_⟩
      rw [hπ'x _ hne1 hne2, Function.iterate_succ_apply']
    · have htk' : t = k := by omega
      rw [htk', hkb', hπ'b]
      exact ⟨1, le_rfl, hk0, rfl⟩
  have hbwd : ∀ x, P (π' x) → P x := by
    rintro x ⟨t, ht1, htk, hx⟩
    rcases Nat.eq_or_lt_of_le ht1 with h | h
    · have : π' x = π' b := by rw [← hx, hπ'b, ← h]; rfl
      rw [π'.injective this]
      exact hPb
    · have hPy : P ((⇑π)^[t - 1] a) := ⟨t - 1, by omega, by omega, rfl⟩
      have hne1 : (⇑π)^[t - 1] a ≠ a := fun h' => hPa (h' ▸ hPy)
      have hne2 : (⇑π)^[t - 1] a ≠ b := hmin (t - 1) (by omega) (by omega)
      have : π' x = π' ((⇑π)^[t - 1] a) := by
        rw [← hx, hπ'x _ hne1 hne2, ← Function.iterate_succ_apply' (⇑π) (t - 1),
          Nat.succ_eq_add_one, Nat.sub_add_cancel ht1]
      rw [π'.injective this]
      exact hPy
  have hnot : ¬ EqvGen (fun x y => π' x = y) a b := by
    intro h
    have := eqvGen_invariant (r := fun x y => π' x = y) P
      (fun x y hxy => by subst hxy; exact ⟨hfwd x, hbwd x⟩) h
    exact hPa (this.2 hPb)
  have h1 := card_addP hnot
  have h2 : Nat.card (Quot (addP (fun x y => π' x = y) a b)) =
      Nat.card (Quot (addP (fun x y => π x = y) a b)) := by
    apply card_quot_congr
    · rintro x y (rfl | ⟨rfl, rfl⟩)
      · by_cases h1 : x = a
        · rw [h1, hπ'a]
          exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)) (EqvGen.rel _ _ (Or.inl rfl))
        by_cases h2 : x = b
        · rw [h2, hπ'b]
          exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)))
            (EqvGen.rel _ _ (Or.inl rfl))
        · rw [hπ'x x h1 h2]; exact EqvGen.rel _ _ (Or.inl rfl)
      · exact EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
    · rintro x y (rfl | ⟨rfl, rfl⟩)
      · by_cases h1 : x = a
        · rw [h1, ← hπ'b]
          exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)) (EqvGen.rel _ _ (Or.inl rfl))
        by_cases h2 : x = b
        · rw [h2, ← hπ'a]
          exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)))
            (EqvGen.rel _ _ (Or.inl rfl))
        · rw [← hπ'x x h1 h2]; exact EqvGen.rel _ _ (Or.inl rfl)
      · exact EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
  rw [h2, card_addP_of_rel hrel] at h1
  omega

lemma rot_val {N : ℕ} (x : Fin N) :
    ((finRotate N) x).val = if x.val + 1 = N then 0 else x.val + 1 := by
  cases N with
  | zero => exact x.elim0
  | succ m =>
    rw [coe_finRotate]
    by_cases h : x = Fin.last m
    · subst h; simp
    · have := Fin.val_lt_last h
      rw [if_neg h, if_neg (by omega)]

lemma rot_iter {N : ℕ} (hN : 0 < N) (k : ℕ) (hk : k < N) :
    ((⇑(finRotate N))^[k] ⟨0, hN⟩).val = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', rot_val, ih (by omega), if_neg (by omega)]

/-- Non-crossing of a matching restricted to `S` (in the linear order of `Fin N`). -/
def NCs {N : ℕ} (α : Perm (Fin N)) (S : Finset (Fin N)) : Prop :=
  ∀ i ∈ S, ∀ k ∈ S, i.val < (α i).val → i.val < k.val → k.val < (α i).val →
    i.val < (α k).val ∧ (α k).val < (α i).val

/-- A non-crossing partial matching with `k` pairs: `rot ∘ μ` has `k + 1` cycles. -/
lemma nc_loops {N : ℕ} (hN : 0 < N) (M₁ : CombMap (Fin N)) (hσ : M₁.σ = finRotate N)
    (hfp : ∀ x, M₁.α x ≠ x) (hinv : ∀ x, M₁.α (M₁.α x) = x) :
    ∀ S : Finset (Fin N), M₁.EdgeClosed S → NCs M₁.α S → M₁.numLoops S * 2 = S.card + 2 := by
  suffices ∀ n, ∀ S : Finset (Fin N), S.card = n → M₁.EdgeClosed S → NCs M₁.α S →
      M₁.numLoops S * 2 = S.card + 2 from fun S => this _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn hS hnc
  rcases S.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · have h1 : M₁.numLoops ∅ = 1 := by
      unfold numLoops
      have ht : M₁.tour ∅ = ⇑(finRotate N) := funext fun d => by simp [tour, hσ]
      rw [ht]
      apply card_quot_eq_one_iff.2
      have hall : ∀ x : Fin N, EqvGen (fun d d' => finRotate N d = d') ⟨0, hN⟩ x := by
        intro x
        have := iter_rel (⇑(finRotate N)) ⟨0, hN⟩ x.val
        have hx : (⇑(finRotate N))^[x.val] ⟨0, hN⟩ = x := Fin.ext (rot_iter hN x.val x.2)
        rwa [hx] at this
      exact ⟨⟨⟨0, hN⟩⟩, fun a b => EqvGen.trans _ _ _ (EqvGen.symm _ _ (hall a)) (hall b)⟩
    rw [h1]; simp
  -- an innermost pair
  have hne : (S.filter fun i => i.val < (M₁.α i).val).Nonempty := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne (hfp x0)).symm with h | h
    · exact ⟨x0, Finset.mem_filter.2 ⟨hx0, h⟩⟩
    · exact ⟨M₁.α x0, Finset.mem_filter.2 ⟨hS _ hx0, by rw [hinv]; exact h⟩⟩
  obtain ⟨a, haF, hamin⟩ := Finset.exists_min_image _ (fun i => (M₁.α i).val - i.val) hne
  rw [Finset.mem_filter] at haF
  obtain ⟨ha, hab⟩ := haF
  set b := M₁.α a with hb
  have inner : ∀ k ∈ S, ¬ (a.val < k.val ∧ k.val < b.val) := by
    rintro k hk ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := hnc a ha k hk hab h1 h2
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne (hfp k)).symm with h | h
    · have : (M₁.α a).val - a.val ≤ (M₁.α k).val - k.val :=
        hamin k (Finset.mem_filter.2 ⟨hk, h⟩)
      omega
    · have : (M₁.α a).val - a.val ≤ (M₁.α (M₁.α k)).val - (M₁.α k).val :=
        hamin (M₁.α k) (Finset.mem_filter.2 ⟨hS _ hk, by rw [hinv]; exact h⟩)
      rw [hinv] at this
      omega
  obtain ⟨hS₀, ha0, hins⟩ := erase_pair_spec M₁ hinv S hS a ha
  set S₀ := (S.erase a).erase (M₁.α a) with hS₀def
  have hsub : ∀ x ∈ S₀, x ∈ S := fun x hx =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
  have hnc₀ : NCs M₁.α S₀ := fun i hi k hk => hnc i (hsub i hi) k (hsub k hk)
  have hcard := card_ins M₁ hfp hinv S₀ hS₀ a ha0
  rw [hins] at hcard
  have hih := ih S₀.card (by omega) S₀ rfl hS₀ hnc₀
  have hloops := numLoops_insert M₁ hinv S₀ hS₀ a ha0
  rw [hins] at hloops
  set π := tourPerm M₁ hinv S₀ hS₀
  have hiter : ∀ t, t ≤ b.val - a.val → ((⇑π)^[t] a).val = a.val + t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t iht =>
      intro ht
      have hval := iht (by omega)
      rw [Function.iterate_succ_apply', tourPerm_apply]
      have hnot : (⇑π)^[t] a ∉ S₀ := by
        intro hmem
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · subst h0; exact ha0 hmem
        · exact inner _ (hsub _ hmem) ⟨by omega, by omega⟩
      unfold tour
      rw [if_neg hnot, hσ, rot_val, hval]
      have : b.val < N := b.2
      rw [if_neg (by omega)]
      omega
  have hreach : (⇑π)^[b.val - a.val] a = b := Fin.ext (by rw [hiter _ le_rfl]; omega)
  have hrel : EqvGen (fun x y => π x = y) a b := by
    have := iter_rel (⇑π) a (b.val - a.val)
    rwa [hreach] at this
  have hsplit := split_cycles π a b (fun h => hfp a h.symm) hrel
  rw [← hloops, ← numLoops_eq M₁ hinv S₀ hS₀] at hsplit
  omega

/-! ### The matching of a word -/

/-- Invariant of `matchRun` on prefixes of a word without `F`. -/
structure GInv (w : List Sym) (st : MState) (t : ℕ) : Prop where
  sorted : st.stack.Pairwise (fun x y => x.1 < y.1)
  stk : ∀ q ∈ st.stack, q.1 < t ∧ w[q.1]? = some (.burger q.2) ∧ ∀ y, (q.1, y) ∉ st.pairs
  prs : ∀ x y, (x, y) ∈ st.pairs →
    x < y ∧ y < t ∧ ∃ b, w[x]? = some (.burger b) ∧ w[y]? = some (.order b)
  bur : ∀ k b, k < t → w[k]? = some (.burger b) → (k, b) ∈ st.stack ∨ ∃ y, (k, y) ∈ st.pairs
  ord : ∀ y b, y < t → w[y]? = some (.order b) → (∃ x, (x, y) ∈ st.pairs) ∨ st.orders ≠ []
  nc : ∀ x y, (x, y) ∈ st.pairs → ∀ k b, x < k → k < y → w[x]? = some (.burger b) →
    w[k]? = some (.burger b) → ∃ l, l < y ∧ (k, l) ∈ st.pairs
  uR : ∀ x x' y, (x, y) ∈ st.pairs → (x', y) ∈ st.pairs → x = x'
  uL : ∀ x y y', (x, y) ∈ st.pairs → (x, y') ∈ st.pairs → y = y'

lemma ginv_push (w : List Sym) (s : MState) (t : ℕ) (b : Burger) (I : GInv w s t)
    (hx : w[t]? = some (.burger b)) :
    GInv w ⟨s.orders, s.stack ++ [(t, b)], s.pairs⟩ t.succ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, I.nc, I.uR, I.uL⟩
  · refine List.pairwise_append.2 ⟨I.sorted, List.pairwise_singleton _ _, fun a ha c hc => ?_⟩
    rw [List.mem_singleton] at hc
    subst hc
    exact (I.stk a ha).1
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨h1, h2, h3⟩ := I.stk q hq
      exact ⟨by omega, h2, h3⟩
    · rw [List.mem_singleton] at hq
      subst hq
      refine ⟨by simp, hx, fun y hy => ?_⟩
      obtain ⟨h1, h2, -⟩ := I.prs _ _ hy
      simp only at h1
      omega
  · intro x y h
    obtain ⟨h1, h2, h3⟩ := I.prs x y h
    exact ⟨h1, by omega, h3⟩
  · intro k c hk hkc
    rcases Nat.lt_or_ge k t with h | h
    · rcases I.bur k c h hkc with h' | h'
      · exact Or.inl (List.mem_append_left _ h')
      · exact Or.inr h'
    · have hkt : k = t := by omega
      subst hkt
      rw [hx] at hkc
      simp only [Option.some.injEq, Sym.burger.injEq] at hkc
      subst hkc
      exact Or.inl (by simp)
  · intro y c hy hyc
    rcases Nat.lt_or_ge y t with h | h
    · exact I.ord y c h hyc
    · have hyt : y = t := by omega
      subst hyt
      rw [hx] at hyc
      simp at hyc

lemma ginv_fill (w : List Sym) (s : MState) (t : ℕ) (b : Burger) (I : GInv w s t)
    (hx : w[t]? = some (.order b)) : GInv w (s.fill t (.ord b)) t.succ := by
  rcases fillM_cases s t (.ord b) with ⟨he, -⟩ | ⟨j, b', l1, l2, hst, he, hfb, hl2⟩
  · rw [he]
    refine ⟨I.sorted, fun q hq => ?_, fun x y h => ?_, fun k c hk hkc => ?_, fun y c hy hyc => ?_,
      I.nc, I.uR, I.uL⟩
    · obtain ⟨h1, h2, h3⟩ := I.stk q hq
      exact ⟨by omega, h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := I.prs x y h
      exact ⟨h1, by omega, h3⟩
    · rcases Nat.lt_or_ge k t with h | h
      · exact I.bur k c h hkc
      · have hkt : k = t := by omega
        subst hkt
        rw [hx] at hkc
        simp at hkc
    · right
      simp
  have hbb : b' = b := by
    simp [Demand.fills] at hfb
    exact hfb.symm
  subst hbb
  rw [he]
  have hjmem : (j, b') ∈ s.stack := by rw [hst]; simp
  obtain ⟨hjt, hwj, hjfree⟩ := I.stk _ hjmem
  simp only at hjt hwj hjfree
  have hsorted := I.sorted
  rw [hst, List.pairwise_append, List.pairwise_cons] at hsorted
  obtain ⟨-, ⟨hjl2, -⟩, hl1j⟩ := hsorted
  have hmem_old : ∀ q, q ∈ l1 ++ l2 → q ∈ s.stack := by
    intro q hq
    rw [hst]
    rcases List.mem_append.1 hq with h | h <;> simp [h]
  have hne_j : ∀ q, q ∈ l1 ++ l2 → q.1 ≠ j := by
    intro q hq hqj
    rcases List.mem_append.1 hq with h | h
    · have := hl1j q h (j, b') (List.mem_cons_self ..)
      simp only at this
      omega
    · have := hjl2 q h
      omega
  have hl2b : ∀ q ∈ l2, q.2 ≠ b' := by
    intro q hq hqb
    have := hl2 q hq
    simp [Demand.fills, hqb] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : List.Sublist (l1 ++ l2) (l1 ++ (j, b') :: l2) :=
      (List.sublist_cons_self _ l2).append_left l1
    have h := I.sorted
    rw [hst] at h
    exact h.sublist this
  · intro q hq
    obtain ⟨h1, h2, h3⟩ := I.stk q (hmem_old q hq)
    refine ⟨by omega, h2, fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact h3 y hy
    · rw [List.mem_singleton, Prod.mk.injEq] at hy
      exact hne_j q hq hy.1
  · intro x y h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨h1, h2, h3⟩ := I.prs x y h
      exact ⟨h1, by omega, h3⟩
    · rw [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hjt, by omega, b', hwj, hx⟩
  · intro k c hk hkc
    rcases Nat.lt_or_ge k t with h | h
    · rcases I.bur k c h hkc with h' | ⟨y, hy⟩
      · rw [hst, List.mem_append, List.mem_cons] at h'
        rcases h' with h' | h' | h'
        · exact Or.inl (List.mem_append_left _ h')
        · rw [Prod.mk.injEq] at h'
          exact Or.inr ⟨t, List.mem_append_right _ (by simp [h'.1])⟩
        · exact Or.inl (List.mem_append_right _ h')
      · exact Or.inr ⟨y, List.mem_append_left _ hy⟩
    · have hkt : k = t := by omega
      subst hkt
      rw [hx] at hkc
      simp at hkc
  · intro y c hy hyc
    rcases Nat.lt_or_ge y t with h | h
    · rcases I.ord y c h hyc with ⟨x, hx'⟩ | h'
      · exact Or.inl ⟨x, List.mem_append_left _ hx'⟩
      · exact Or.inr h'
    · have hyt : y = t := by omega
      subst hyt
      exact Or.inl ⟨j, List.mem_append_right _ (by simp)⟩
  · intro x y h k c hxk hky hwx hwk
    rcases List.mem_append.1 h with h | h
    · obtain ⟨l, hl, hl'⟩ := I.nc x y h k c hxk hky hwx hwk
      exact ⟨l, hl, List.mem_append_left _ hl'⟩
    · rw [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hwj] at hwx
      simp only [Option.some.injEq, Sym.burger.injEq] at hwx
      subst hwx
      rcases I.bur k b' (by omega) hwk with h' | ⟨l, hl⟩
      · exfalso
        rw [hst, List.mem_append, List.mem_cons] at h'
        rcases h' with h' | h' | h'
        · have := hl1j _ h' (x, b') (List.mem_cons_self ..)
          simp only at this
          omega
        · rw [Prod.mk.injEq] at h'
          omega
        · exact hl2b _ h' rfl
      · obtain ⟨-, hlt, -⟩ := I.prs _ _ hl
        exact ⟨l, hlt, List.mem_append_left _ hl⟩
  · intro x x' y h h'
    rcases List.mem_append.1 h with h | h <;> rcases List.mem_append.1 h' with h' | h'
    · exact I.uR x x' y h h'
    · rw [List.mem_singleton, Prod.mk.injEq] at h'
      obtain ⟨-, h1, -⟩ := I.prs _ _ h
      omega
    · rw [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, h1, -⟩ := I.prs _ _ h'
      omega
    · rw [List.mem_singleton, Prod.mk.injEq] at h h'
      rw [h.1, h'.1]
  · intro x y y' h h'
    rcases List.mem_append.1 h with h | h <;> rcases List.mem_append.1 h' with h' | h'
    · exact I.uL x y y' h h'
    · rw [List.mem_singleton, Prod.mk.injEq] at h'
      rw [h'.1] at h
      exact absurd h (hjfree y)
    · rw [List.mem_singleton, Prod.mk.injEq] at h
      rw [h.1] at h'
      exact absurd h' (hjfree y')
    · rw [List.mem_singleton, Prod.mk.injEq] at h h'
      rw [h.2, h'.2]

lemma ginv (w : List Sym) (hw : Sym.flex ∉ w) :
    ∀ t, t ≤ w.length → GInv w (matchRun (w.take t)) t := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [List.take_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [matchRun, MState.init]
  | succ t ih =>
    intro ht
    have I := ih (by omega)
    obtain ⟨x, hx⟩ : ∃ x, w[t]? = some x := ⟨w[t], List.getElem?_eq_getElem (by omega)⟩
    rw [List.take_succ, hx, Option.toList_some, matchRun_snoc, List.length_take,
      min_eq_left (by omega)]
    cases x with
    | flex => exact absurd (List.mem_of_getElem? hx) hw
    | burger b => exact ginv_push w _ t b I hx
    | order b => exact ginv_fill w _ t b I hx

/-- The matching facts for a word without `F` reducing to `∅`. -/
lemma word_matching (w : List Sym) (hw : Sym.flex ∉ w) (hred : reduce w = Reduced.empty) :
    GInv w (matchRun w) w.length ∧ (matchRun w).orders = [] ∧ (matchRun w).stack = [] := by
  have I := ginv w hw w.length le_rfl
  rw [List.take_length] at I
  have h := toR_matchRun w
  rw [hred] at h
  simp only [toR, Reduced.empty, Reduced.mk.injEq, List.map_eq_nil_iff] at h
  exact ⟨I, h.1, h.2⟩

lemma burger_ne_H : ∀ b : Burger, ¬ b = .H → b = .C := by decide

/-- **U10, part (c)** (l.812): every word of length `2n ≥ 2` in `{C, H, c, h}` with `W̄ = ∅` is the
Mullin word of a tree-rooted planar map with `n` edges.

FAITHFULNESS NOTE: combinatorial maps cannot represent the map with one vertex and no edges, so we
take `n ≥ 1`. The case `n = 0` (that map and the empty word) is trivial. -/
theorem _root_.Sheffield.mullinWord_surjective (n : ℕ) (hn : 1 ≤ n) (w : List Sym) (hlen : w.length = 2 * n)
    (hF : Sym.flex ∉ w) (hred : reduce w = Reduced.empty) :
    ∃ (M : CombMap (Fin (2 * n))) (r : Fin (2 * n)) (T : Finset (Fin (2 * n))),
      M.IsPlanar ∧ M.IsSpanningTree T ∧ M.mullinWord r T = w := by
  classical
  obtain ⟨I, hord, hstk⟩ := word_matching w hF hred
  set N := 2 * n with hNdef
  have hN : 0 < N := by omega
  set P := (matchRun w).pairs with hP
  -- every position is matched
  have hsym : ∀ k < N, ∃ x, w[k]? = some x ∧ x ≠ .flex := by
    intro k hk
    refine ⟨w[k], List.getElem?_eq_getElem (by omega), fun h => hF ?_⟩
    rw [← h]; exact List.getElem_mem _
  have hmatched : ∀ k < N, ∃ m, (k, m) ∈ P ∨ (m, k) ∈ P := by
    intro k hk
    obtain ⟨x, hx, hxF⟩ := hsym k hk
    cases x with
    | flex => exact absurd rfl hxF
    | burger b =>
      rcases I.bur k b (by omega) hx with h | ⟨y, hy⟩
      · rw [hstk] at h; simp at h
      · exact ⟨y, Or.inl hy⟩
    | order b =>
      rcases I.ord k b (by omega) hx with ⟨x, hx'⟩ | h
      · exact ⟨x, Or.inr hx'⟩
      · exact absurd hord h
  have huniq : ∀ k m m', ((k, m) ∈ P ∨ (m, k) ∈ P) → ((k, m') ∈ P ∨ (m', k) ∈ P) → m = m' := by
    intro k m m' h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact I.uL _ _ _ h h'
    · exfalso
      obtain ⟨-, -, b, hb, -⟩ := I.prs _ _ h
      obtain ⟨-, -, b', -, hb'⟩ := I.prs _ _ h'
      rw [hb] at hb'; simp at hb'
    · exfalso
      obtain ⟨-, -, b, -, hb⟩ := I.prs _ _ h
      obtain ⟨-, -, b', hb', -⟩ := I.prs _ _ h'
      rw [hb] at hb'; simp at hb'
    · exact I.uR _ _ _ h h'
  obtain ⟨mate, hmate⟩ : ∃ mate : ℕ → ℕ, ∀ k < N, (k, mate k) ∈ P ∨ (mate k, k) ∈ P := by
    refine ⟨fun k => if h : ∃ m, (k, m) ∈ P ∨ (m, k) ∈ P then Nat.find h else 0, fun k hk => ?_⟩
    have h := hmatched k hk
    simp only [dif_pos h]
    exact Nat.find_spec h
  have hmateN : ∀ k < N, mate k < N := by
    intro k hk
    rcases hmate k hk with h | h
    · have := (I.prs _ _ h).2.1; omega
    · have := (I.prs _ _ h); omega
  have hmm : ∀ k < N, mate (mate k) = k := by
    intro k hk
    exact huniq (mate k) _ _ (hmate (mate k) (hmateN k hk)) ((hmate k hk).symm)
  have hmne : ∀ k < N, mate k ≠ k := by
    intro k hk h
    rcases hmate k hk with h' | h' <;> rw [h] at h' <;> have := (I.prs _ _ h').1 <;> omega
  have hburger : ∀ k < N, k < mate k → ∃ b, w[k]? = some (.burger b) ∧
      w[mate k]? = some (.order b) := by
    intro k hk hlt
    rcases hmate k hk with h | h
    · exact (I.prs _ _ h).2.2
    · have := (I.prs _ _ h).1; omega
  -- the type of a position
  obtain ⟨wty, hwty⟩ : ∃ wty : ℕ → Burger, ∀ k x, w[k]? = some x → wty k = symTy x :=
    ⟨fun k => symTy (w.getD k .flex), fun k x hx => by simp [List.getD_eq_getElem?_getD, hx]⟩
  have htymate : ∀ k < N, wty (mate k) = wty k := by
    intro k hk
    rcases Nat.lt_or_gt_of_ne (hmne k hk) with h | h
    · obtain ⟨b, hb1, hb2⟩ := hburger (mate k) (hmateN k hk) (by rw [hmm k hk]; exact h)
      rw [hmm k hk] at hb2
      rw [hwty _ _ hb1, hwty _ _ hb2]; rfl
    · obtain ⟨b, hb1, hb2⟩ := hburger k hk h
      rw [hwty _ _ hb1, hwty _ _ hb2]; rfl
  -- non-crossing within a type
  have hnc : ∀ i k, i < N → k < N → wty i = wty k → i < mate i → i < k → k < mate i →
      i < mate k ∧ mate k < mate i := by
    intro i k hi hk hty hlt hik hkm
    obtain ⟨b, hbi, -⟩ := hburger i hi hlt
    have hpi : (i, mate i) ∈ P := by
      rcases hmate i hi with h | h
      · exact h
      · have := (I.prs _ _ h).1; omega
    rcases Nat.lt_or_gt_of_ne (hmne k hk) with hkk | hkk
    · refine ⟨?_, by omega⟩
      by_contra hcon
      have hki : mate k ≠ i := by
        intro h; rw [← h, hmm k hk] at hkm; omega
      have hlt' : mate k < i := by omega
      obtain ⟨b', hb1, hb2⟩ := hburger (mate k) (hmateN k hk) (by rw [hmm k hk]; exact hkk)
      rw [hmm k hk] at hb2
      have hpk : (mate k, k) ∈ P := by
        rcases hmate k hk with h | h
        · have := (I.prs _ _ h).1; omega
        · exact h
      have hbb : b' = b := by
        have h1 := hwty _ _ hbi
        have h2 := hwty _ _ hb2
        rw [← hty, h1] at h2
        exact h2.symm
      subst hbb
      obtain ⟨l, hl, hl'⟩ := I.nc _ _ hpk i b' hlt' hik hb1 hbi
      have := I.uL _ _ _ hpi hl'
      omega
    · obtain ⟨b', hb1, -⟩ := hburger k hk hkk
      have hbb : b' = b := by
        have h1 := hwty _ _ hbi
        have h2 := hwty _ _ hb1
        rw [← hty, h1] at h2
        exact h2.symm
      subst hbb
      obtain ⟨l, hl, hl'⟩ := I.nc _ _ hpi k b' hik hkm hbi hb1
      have hpk : (k, mate k) ∈ P := by
        rcases hmate k hk with h | h
        · exact h
        · have := (I.prs _ _ h).1; omega
      have := I.uL _ _ _ hpk hl'
      omega
  -- the map
  have hαinv : Function.Involutive (fun i : Fin N => (⟨mate i.val, hmateN i.val i.2⟩ : Fin N)) :=
    fun i => Fin.ext (hmm i.val i.2)
  obtain ⟨α, hαval⟩ : ∃ α : Perm (Fin N), ∀ i : Fin N, (α i).val = mate i.val :=
    ⟨hαinv.toPerm, fun i => rfl⟩
  have hfp : ∀ i, α i ≠ i := fun i h => hmne i.val i.2 (by rw [← hαval, h])
  have hinv : ∀ i, α (α i) = i := fun i => Fin.ext (by rw [hαval, hαval, hmm i.val i.2])
  obtain ⟨T, hmemT⟩ : ∃ T : Finset (Fin N), ∀ i, i ∈ T ↔ wty i.val = .H :=
    ⟨Finset.univ.filter fun i => wty i.val = .H, fun i => by simp⟩
  have hTα : ∀ i ∈ T, α i ∈ T := by
    intro i hi
    rw [hmemT] at hi ⊢
    rw [hαval, htymate i.val i.2, hi]
  have hTα' : ∀ i, i ∉ T → α i ∉ T := by
    intro i hi h
    exact hi (by simpa [hinv] using hTα _ h)
  obtain ⟨M₁, hM₁σ, hM₁α⟩ : ∃ M₁ : CombMap (Fin N), M₁.σ = finRotate N ∧ M₁.α = α :=
    ⟨⟨finRotate N, α⟩, rfl, rfl⟩
  have hfp₁ : ∀ x, M₁.α x ≠ x := by rw [hM₁α]; exact hfp
  have hinv₁ : ∀ x, M₁.α (M₁.α x) = x := by rw [hM₁α]; exact hinv
  have hTec : M₁.EdgeClosed T := by
    intro i hi; rw [hM₁α]; exact hTα i hi
  have hTec' : M₁.EdgeClosed (Finset.univ \ T) := by
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi ⊢
    rw [hM₁α]; exact hTα' i hi
  obtain ⟨M, hMσ, hMα⟩ : ∃ M : CombMap (Fin N),
      (∀ x, M.σ x = finRotate N (if x ∈ T then α x else x)) ∧ M.α = α :=
    ⟨⟨finRotate N * alphaT M₁ hinv₁ T hTec, α⟩, fun x => by
      show finRotate N (if x ∈ T then M₁.α x else x) = _
      rw [hM₁α], rfl⟩
  have hfpM : ∀ x, M.α x ≠ x := by rw [hMα]; exact hfp
  have hinvM : ∀ x, M.α (M.α x) = x := by rw [hMα]; exact hinv
  have hTecM : M.EdgeClosed T := by
    intro i hi; rw [hMα]; exact hTα i hi
  have htour : ∀ x, M.tour T x = finRotate N x := by
    intro x
    unfold tour
    rw [hMσ, hMα]
    by_cases hx : x ∈ T
    · rw [if_pos hx, if_pos (hTα x hx), hinv]
    · rw [if_neg hx, if_neg hx]
  have htour' : M.tour T = ⇑(finRotate N) := funext htour
  let r : Fin N := ⟨0, hN⟩
  have hdd : ∀ k (hk : k < N), (M.tour T)^[k] r = ⟨k, hk⟩ := by
    intro k hk
    rw [htour']
    exact Fin.ext (rot_iter hN k hk)
  -- connectivity
  have hconnT : ∀ x, EqvGen (compRel M T) r x := by
    have hstep : ∀ x, EqvGen (compRel M T) x (finRotate N x) := by
      intro x
      have : finRotate N x = M.σ (if x ∈ T then M.α x else x) := (htour x).symm
      rw [this]
      by_cases hx : x ∈ T
      · rw [if_pos hx]
        exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inr ⟨hx, rfl⟩)) (EqvGen.rel _ _ (Or.inl rfl))
      · rw [if_neg hx]
        exact EqvGen.rel _ _ (Or.inl rfl)
    intro x
    have hx : (⇑(finRotate N))^[x.val] r = x := Fin.ext (rot_iter hN x.val x.2)
    rw [← hx]
    clear hx
    induction x.val with
    | zero => exact EqvGen.refl _
    | succ k ih => rw [Function.iterate_succ_apply']; exact EqvGen.trans _ _ _ ih (hstep _)
  have hcomp1 : M.numComponents T = 1 :=
    card_quot_eq_one_iff.2 ⟨⟨r⟩, fun a b =>
      EqvGen.trans _ _ _ (EqvGen.symm _ _ (hconnT a)) (hconnT b)⟩
  have hconn : M.IsConnected := by
    apply card_quot_eq_one_iff.2 ⟨⟨r⟩, fun a b => ?_⟩
    have h : ∀ x y, compRel M T x y → EqvGen (fun d d' => M.σ d = d' ∨ M.α d = d') x y := by
      rintro x y (h | ⟨-, h⟩)
      · exact EqvGen.rel _ _ (Or.inl h)
      · exact EqvGen.rel _ _ (Or.inr h)
    exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (eqvGen_of_imp h (hconnT a)))
      (eqvGen_of_imp h (hconnT b))
  -- counts
  have hncT : NCs M₁.α T := by
    rw [hM₁α]
    intro i hi k hk h1 h2 h3
    rw [hmemT] at hi hk
    rw [hαval] at h1 h3 ⊢
    rw [hαval]
    exact hnc i.val k.val i.2 k.2 (by rw [hi, hk]) h1 h2 h3
  have hncT' : NCs M₁.α (Finset.univ \ T) := by
    rw [hM₁α]
    intro i hi k hk h1 h2 h3
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hmemT] at hi hk
    have hi' : wty i.val = .C := burger_ne_H _ hi
    have hk' : wty k.val = .C := burger_ne_H _ hk
    rw [hαval] at h1 h3 ⊢
    rw [hαval]
    exact hnc i.val k.val i.2 k.2 (by rw [hi', hk']) h1 h2 h3
  have hV := nc_loops hN M₁ hM₁σ hfp₁ hinv₁ T hTec hncT
  have hF := nc_loops hN M₁ hM₁σ hfp₁ hinv₁ _ hTec' hncT'
  have hVeq : M.numVertices = M₁.numLoops T := by
    unfold numVertices numLoops
    have : ∀ x, M.σ x = M₁.tour T x := by
      intro x
      rw [hMσ]
      unfold tour
      rw [hM₁σ, hM₁α]
    apply card_quot_congr <;> intro x y h
    · exact EqvGen.rel _ _ (by rw [← this]; exact h)
    · exact EqvGen.rel _ _ (by rw [this]; exact h)
  have hFeq : M.numFaces = M₁.numLoops (Finset.univ \ T) := by
    unfold numFaces numLoops
    have : ∀ x, M.σ (M.α x) = M₁.tour (Finset.univ \ T) x := by
      intro x
      rw [hMα, hMσ]
      unfold tour
      rw [hM₁σ, hM₁α]
      by_cases hx : x ∈ T
      · have hx' : x ∉ Finset.univ \ T := by simp [hx]
        rw [if_pos (hTα x hx), hinv, if_neg hx']
      · have hx' : x ∈ Finset.univ \ T := by simp [hx]
        rw [if_neg (hTα' x hx), if_pos hx']
    apply card_quot_congr <;> intro x y h
    · exact EqvGen.rel _ _ (by rw [← this]; exact h)
    · exact EqvGen.rel _ _ (by rw [this]; exact h)
  have hE := card_eq_two_mul_numEdges M hfpM hinvM
  rw [Fintype.card_fin] at hE
  have hsd : (Finset.univ \ T).card + T.card = N := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T), Finset.card_univ,
      Fintype.card_fin]
  obtain ⟨m, hm⟩ := even_card M₁ hfp₁ hinv₁ T hTec
  have hplanar : M.IsPlanar := by
    refine ⟨hfpM, hinvM, hconn, ?_⟩
    rw [hVeq, hFeq]
    push_cast
    omega
  refine ⟨M, r, T, hplanar, ⟨hTecM, hcomp1, ?_⟩, ?_⟩
  · rw [hVeq]; omega
  -- the Mullin word
  have hαk : ∀ k (hk : k < N), M.α ⟨k, hk⟩ = ⟨mate k, hmateN k hk⟩ := fun k hk =>
    Fin.ext (by rw [hMα, hαval])
  apply List.ext_getElem
  · rw [CombMap.mullinWord, List.length_map, List.length_range, Fintype.card_fin, hlen]
  intro k hk1 hk2
  have hk : k < N := by rw [hlen] at hk2; exact hk2
  simp only [mullinWord, List.getElem_map, List.getElem_range]
  rw [hdd k hk, hαk k hk]
  have hfirst : ((⟨mate k, hmateN k hk⟩ : Fin N) ∉
      (List.range k).map (fun j => (M.tour T)^[j] r)) ↔ k < mate k := by
    rw [List.mem_map]
    constructor
    · intro h
      by_contra hcon
      apply h
      have hlt : mate k < k := by have := hmne k hk; omega
      exact ⟨mate k, List.mem_range.2 hlt, by rw [hdd _ (by omega)]⟩
    · rintro h ⟨j, hj, hjs⟩
      rw [List.mem_range] at hj
      rw [hdd _ (by omega)] at hjs
      have := congrArg Fin.val hjs
      simp only at this
      omega
  simp only [decide_eq_decide.mpr hfirst]
  obtain ⟨x, hx, hxF⟩ := hsym k hk
  have hwk : w[k] = x := by
    rw [List.getElem?_eq_getElem hk2] at hx
    exact Option.some.inj hx
  rw [hwk]
  have hmemk : (⟨k, hk⟩ : Fin N) ∈ T ↔ symTy x = .H := by
    rw [hmemT, hwty k x hx]
  cases x with
  | flex => exact absurd rfl hxF
  | burger b =>
    have hlt : k < mate k := by
      rcases Nat.lt_or_gt_of_ne (hmne k hk) with h | h
      · obtain ⟨b', -, hb'⟩ := hburger (mate k) (hmateN k hk) (by rw [hmm k hk]; exact h)
        rw [hmm k hk, hx] at hb'
        simp at hb'
      · exact h
    cases b <;> simp [symTy] at hmemk <;> simp [hmemk, hlt]
  | order b =>
    have hlt : ¬ k < mate k := by
      intro h
      obtain ⟨b', hb', -⟩ := hburger k hk h
      rw [hx] at hb'
      simp at hb'
    cases b <;> simp [symTy] at hmemk <;> simp [hmemk, hlt]

/-! ## U11 (b): surjectivity of the generalized encoding

Plan: resolving the `F`s of `w` (with `w̄ = ∅`) does not change any state of `matchRun`: an `F`
takes the top burger of the stack, which is also the top burger of its own type. Hence
`resolveWord w` has no `F` and reduces to `∅`, so by U10c it is the Mullin word of some tree-rooted
map `(M, Tt)`. Take for `T` the switch of `Tt` along the `F` positions. -/

/-- A weak invariant of `matchRun` for arbitrary words. -/
structure WInv (w : List Sym) (st : MState) (t : ℕ) : Prop where
  stk : ∀ q ∈ st.stack, q.1 < t ∧ w[q.1]? = some (.burger q.2)
  prs : ∀ pr ∈ st.pairs, pr.2 < t ∧ ∃ b, w[pr.1]? = some (.burger b)
  uR : ∀ x x' y, (x, y) ∈ st.pairs → (x', y) ∈ st.pairs → x = x'

lemma winv_fill (w : List Sym) (s : MState) (t : ℕ) (o : Demand) (I : WInv w s t) :
    WInv w (s.fill t o) (t + 1) := by
  rcases fillM_cases s t o with ⟨he, -⟩ | ⟨j, b', l1, l2, hst, he, -, -⟩
  · rw [he]
    refine ⟨fun q hq => ?_, fun pr hpr => ?_, I.uR⟩
    · obtain ⟨h1, h2⟩ := I.stk q hq; exact ⟨by omega, h2⟩
    · obtain ⟨h1, h2⟩ := I.prs pr hpr; exact ⟨by omega, h2⟩
  · rw [he]
    have hjmem : (j, b') ∈ s.stack := by rw [hst]; simp
    obtain ⟨hjt, hwj⟩ := I.stk _ hjmem
    refine ⟨fun q hq => ?_, fun pr hpr => ?_, fun x x' y h h' => ?_⟩
    · have : q ∈ s.stack := by
        rw [hst]; rcases List.mem_append.1 hq with h | h <;> simp [h]
      obtain ⟨h1, h2⟩ := I.stk q this; exact ⟨by omega, h2⟩
    · rcases List.mem_append.1 hpr with h | h
      · obtain ⟨h1, h2⟩ := I.prs pr h; exact ⟨by omega, h2⟩
      · rw [List.mem_singleton] at h; subst h; exact ⟨by simp, b', hwj⟩
    · rcases List.mem_append.1 h with h | h <;> rcases List.mem_append.1 h' with h' | h'
      · exact I.uR x x' y h h'
      · rw [List.mem_singleton, Prod.mk.injEq] at h'
        have := (I.prs (x, y) h).1
        change y < t at this
        omega
      · rw [List.mem_singleton, Prod.mk.injEq] at h
        have := (I.prs (x', y) h').1
        change y < t at this
        omega
      · rw [List.mem_singleton, Prod.mk.injEq] at h h'
        rw [h.1, h'.1]

lemma winv (w : List Sym) : ∀ t, t ≤ w.length → WInv w (matchRun (w.take t)) t := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [List.take_zero]
    exact ⟨by simp [matchRun, MState.init], by simp [matchRun, MState.init],
      by simp [matchRun, MState.init]⟩
  | succ t ih =>
    intro ht
    have I := ih (by omega)
    obtain ⟨x, hx⟩ : ∃ x, w[t]? = some x := ⟨w[t], List.getElem?_eq_getElem (by omega)⟩
    rw [List.take_succ, hx, Option.toList_some, matchRun_snoc, List.length_take,
      min_eq_left (by omega)]
    cases x with
    | flex => exact winv_fill w _ t .flex I
    | order b => exact winv_fill w _ t (.ord b) I
    | burger b =>
      refine ⟨fun q hq => ?_, fun pr hpr => ?_, I.uR⟩
      · rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨h1, h2⟩ := I.stk q hq; exact ⟨by omega, h2⟩
        · rw [List.mem_singleton] at hq; subst hq; exact ⟨by simp, hx⟩
      · obtain ⟨h1, h2⟩ := I.prs pr hpr; exact ⟨by omega, h2⟩

lemma step_mono (s : MState) (x : Sym) (t : ℕ) :
    List.IsPrefix s.pairs (s.step (x, t)).pairs ∧ List.IsPrefix s.orders (s.step (x, t)).orders := by
  have hfill : ∀ o : Demand, List.IsPrefix s.pairs (s.fill t o).pairs ∧
      List.IsPrefix s.orders (s.fill t o).orders := by
    intro o
    rcases fillM_cases s t o with ⟨he, -⟩ | ⟨j, b', l1, l2, -, he, -, -⟩
    · rw [he]; exact ⟨List.prefix_refl _, List.prefix_append _ _⟩
    · rw [he]; exact ⟨List.prefix_append _ _, List.prefix_refl _⟩
  cases x with
  | burger b => exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  | order b => exact hfill (.ord b)
  | flex => exact hfill .flex

lemma take_mono (w : List Sym) : ∀ t' t, t ≤ t' → t' ≤ w.length →
    List.IsPrefix (matchRun (w.take t)).pairs (matchRun (w.take t')).pairs ∧
      List.IsPrefix (matchRun (w.take t)).orders (matchRun (w.take t')).orders := by
  intro t'
  induction t' with
  | zero =>
    intro t ht _
    obtain rfl : t = 0 := by omega
    exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  | succ t' ih =>
    intro t ht ht'
    rcases Nat.eq_or_lt_of_le ht with h | h
    · rw [h]; exact ⟨List.prefix_refl _, List.prefix_refl _⟩
    · obtain ⟨h1, h2⟩ := ih t (by omega) (by omega)
      obtain ⟨x, hx⟩ : ∃ x, w[t']? = some x := ⟨w[t'], List.getElem?_eq_getElem (by omega)⟩
      rw [List.take_succ, hx, Option.toList_some, matchRun_snoc]
      obtain ⟨h3, h4⟩ := step_mono (matchRun (w.take t')) x (w.take t').length
      exact ⟨h1.trans h3, h2.trans h4⟩

lemma flex_step (w : List Sym) (hred : reduce w = Reduced.empty) (t : ℕ) (ht : t < w.length)
    (hx : w[t]? = some .flex) :
    ∃ j b l1, (matchRun (w.take t)).stack = l1 ++ [(j, b)] ∧
      (matchRun (w.take t)).fill t .flex =
        ⟨(matchRun (w.take t)).orders, l1, (matchRun (w.take t)).pairs ++ [(j, t)]⟩ ∧
      w[j]? = some (.burger b) ∧ (matchRun w).pairs.find? (fun pr => pr.2 == t) = some (j, t) := by
  set s := matchRun (w.take t) with hs
  have hfin := toR_matchRun w
  rw [hred] at hfin
  simp only [toR, Reduced.empty, Reduced.mk.injEq, List.map_eq_nil_iff] at hfin
  obtain ⟨hpm, hom⟩ := take_mono w w.length (t + 1) (by omega) le_rfl
  rw [List.take_length] at hpm hom
  have hs1 : matchRun (w.take (t + 1)) = s.fill t .flex := by
    rw [List.take_succ, hx, Option.toList_some, matchRun_snoc, List.length_take,
      min_eq_left (by omega)]
    rfl
  rw [hs1] at hpm hom
  rw [hfin.1, List.prefix_nil] at hom
  have I := winv w t ht.le
  have Ifin := winv w w.length le_rfl
  rw [List.take_length] at Ifin
  rcases fillM_cases s t .flex with ⟨he, -⟩ | ⟨j, b', l1, l2, hst, he, -, hl2⟩
  · rw [he] at hom
    simp at hom
  have hl2nil : l2 = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro q hq
    have := hl2 q hq
    rw [flex_fills] at this
    simp at this
  subst hl2nil
  rw [List.append_nil] at he
  have hjmem : (j, b') ∈ s.stack := by rw [hst]; simp
  have hwj := (I.stk _ hjmem).2
  refine ⟨j, b', l1, hst, he, hwj, ?_⟩
  have hmem : (j, t) ∈ (matchRun w).pairs := hpm.subset (by rw [he]; simp)
  rcases hf : (matchRun w).pairs.find? (fun pr => pr.2 == t) with _ | pr
  · rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf _ hmem)
  · have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [beq_iff_eq] at h1
    have h2' : (pr.1, t) ∈ (matchRun w).pairs := by rw [← h1]; exact h2
    have h3 := Ifin.uR _ _ _ h2' hmem
    rw [hf]
    exact congrArg some (Prod.ext h3 h1)

lemma resolve_length (w : List Sym) : (resolveWord w).length = w.length := by
  simp [resolveWord]

lemma resolve_get_ne (w : List Sym) (t : ℕ) (x : Sym) (hx : w[t]? = some x)
    (hxf : x ≠ .flex) : (resolveWord w)[t]? = some x := by
  unfold resolveWord
  rw [List.getElem?_map, List.getElem?_zipIdx, hx]
  cases x with
  | flex => exact absurd rfl hxf
  | burger b => rfl
  | order b => rfl

lemma resolve_get_flex (w : List Sym) (t j : ℕ) (b : Burger) (hx : w[t]? = some .flex)
    (hfind : (matchRun w).pairs.find? (fun pr => pr.2 == t) = some (j, t))
    (hj : w[j]? = some (.burger b)) : (resolveWord w)[t]? = some (.order b) := by
  unfold resolveWord
  rw [List.getElem?_map, List.getElem?_zipIdx, hx]
  simp [hfind, hj]

lemma resolve_sim (w : List Sym) (hred : reduce w = Reduced.empty) :
    ∀ t, t ≤ w.length → matchRun ((resolveWord w).take t) = matchRun (w.take t) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    obtain ⟨x, hx⟩ : ∃ x, w[t]? = some x := ⟨w[t], List.getElem?_eq_getElem (by omega)⟩
    have hlt : t ≤ (resolveWord w).length := by rw [resolve_length]; omega
    by_cases hxf : x = .flex
    · subst hxf
      obtain ⟨j, b, l1, hst, hfill, hj, hfind⟩ := flex_step w hred t (by omega) hx
      rw [List.take_succ, List.take_succ (l := w), hx, resolve_get_flex w t j b hx hfind hj,
        Option.toList_some, Option.toList_some, matchRun_snoc, matchRun_snoc, ih',
        List.length_take, List.length_take, min_eq_left hlt, min_eq_left (by omega)]
      show (matchRun (w.take t)).fill t (.ord b) = (matchRun (w.take t)).fill t .flex
      rw [hfill]
      unfold MState.fill
      rw [hst, extractLast_concat]
      simp [Demand.fills]
    · rw [List.take_succ, List.take_succ (l := w), hx, resolve_get_ne w t x hx hxf,
        Option.toList_some, matchRun_snoc, matchRun_snoc, ih', List.length_take,
        List.length_take, min_eq_left hlt, min_eq_left (by omega)]

/-- **U11, part (b)** (l.846): every word of length `2n ≥ 2` in `Θ` with `W̄ = ∅` encodes some
rooted planar map with `n` edges and some edge subset.

FAITHFULNESS NOTE: `n ≥ 1`, as in `mullinWord_surjective`. -/
theorem _root_.Sheffield.encodes_surjective (n : ℕ) (hn : 1 ≤ n) (w : List Sym) (hlen : w.length = 2 * n)
    (hred : reduce w = Reduced.empty) :
    ∃ (M : CombMap (Fin (2 * n))) (r : Fin (2 * n)) (T : Finset (Fin (2 * n))),
      M.IsPlanar ∧ M.EdgeClosed T ∧ M.Encodes r T w := by
  classical
  have hsim : matchRun (resolveWord w) = matchRun w := by
    have := resolve_sim w hred w.length le_rfl
    rwa [List.take_length, show w.length = (resolveWord w).length from (resolve_length w).symm,
      List.take_length] at this
  have hred' : reduce (resolveWord w) = Reduced.empty := by
    rw [← toR_matchRun, hsim, toR_matchRun, hred]
  have hF' : Sym.flex ∉ resolveWord w := by
    intro hmem
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hmem
    have htl : t < w.length := by
      rw [← resolve_length w]
      exact (List.getElem?_eq_some_iff.1 ht).1
    obtain ⟨x, hx⟩ : ∃ x, w[t]? = some x := ⟨w[t], List.getElem?_eq_getElem htl⟩
    by_cases hxf : x = .flex
    · subst hxf
      obtain ⟨j, b, -, -, -, hj, hfind⟩ := flex_step w hred t htl hx
      rw [resolve_get_flex w t j b hx hfind hj] at ht
      simp at ht
    · rw [resolve_get_ne w t x hx hxf] at ht
      exact hxf (Option.some.inj ht)
  have hlen' : (resolveWord w).length = 2 * n := by rw [resolve_length, hlen]
  obtain ⟨M, r, Tt, hM, hTt, hmw⟩ := mullinWord_surjective n hn _ hlen' hF' hred'
  have hinv := hM.2.1
  have hfl : ∀ d, M.flippedAt r Tt w (M.α d) ↔ M.flippedAt r Tt w d := by
    intro d
    unfold flippedAt
    constructor
    · rintro ⟨j, hj, hjf, hd | hd⟩
      · exact ⟨j, hj, hjf, Or.inr (by rw [← hd, hinv])⟩
      · exact ⟨j, hj, hjf, Or.inl (by rw [← hinv d, hd, hinv])⟩
    · rintro ⟨j, hj, hjf, hd | hd⟩
      · exact ⟨j, hj, hjf, Or.inr (by rw [hd])⟩
      · exact ⟨j, hj, hjf, Or.inl (by rw [hd, hinv])⟩
  have hTα : ∀ d, M.α d ∈ Tt ↔ d ∈ Tt :=
    fun d => ⟨fun h => by simpa [hinv] using hTt.1 _ h, fun h => hTt.1 _ h⟩
  refine ⟨M, r, Finset.univ.filter (fun d => ¬ (d ∈ Tt ↔ M.flippedAt r Tt w d)), hM, ?_,
    Tt, hred, hTt, hmw, fun d => by simp⟩
  intro d hd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
  rw [hTα, hfl]
  exact hd

/-! ## U12: the statistics table

Plan (each intermediate claim was checked with the brute-force checker for `n ≤ 3`). Fix `w`
encoding `(M, r, T)` via the spanning tree `Tt`. Let `d_k` be the tour of `Tt` and `p` the
partner index. The matching of `w` equals that of its resolution, which is the Mullin word of
`Tt`, so the pairs of `w` are the `(k, p k)` with `k < p k` (`stat_pairs`). Every count in the table
is then a cardinality of a set of indices `k < p k` (`matchCount_eq`, `count_eq_card`,
`darts_half`).
* Rows 1, 2, 6, 7 are direct counts: `d_k ∈ T` iff `d_k ∈ Tt` xor `w[p k] = F`.
* Row 3: in time coordinates the tour of `T` is `rot ∘ μ`, with `μ` the involution of the
  `F`-pairs. `F`-pairs are non-crossing with respect to every other pair (an `F` takes the top of
  the stack, `stat_Fnc`), so `nc_loops` gives `#F + 1` loops.
* Rows 4, 5 then follow from Euler's relation for `T` in `M` and for `univ \ T` in the dual map
  (`euler_pair`), with `V = #H + 1` and `F = #C + 1`.
-/

lemma resolve_matchRun (w : List Sym) (hred : reduce w = Reduced.empty) :
    matchRun (resolveWord w) = matchRun w := by
  have := resolve_sim w hred w.length le_rfl
  rwa [List.take_length, show w.length = (resolveWord w).length from (resolve_length w).symm,
    List.take_length] at this

lemma resolve_noflex (w : List Sym) (hred : reduce w = Reduced.empty) :
    Sym.flex ∉ resolveWord w := by
  intro hmem
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hmem
  have htl : t < w.length := by
    rw [← resolve_length w]
    exact (List.getElem?_eq_some_iff.1 ht).1
  obtain ⟨x, hx⟩ : ∃ x, w[t]? = some x := ⟨w[t], List.getElem?_eq_getElem htl⟩
  by_cases hxf : x = .flex
  · subst hxf
    obtain ⟨j, b, -, -, -, hj, hfind⟩ := flex_step w hred t htl hx
    rw [resolve_get_flex w t j b hx hfind hj] at ht
    simp at ht
  · rw [resolve_get_ne w t x hx hxf] at ht
    exact hxf (Option.some.inj ht)

lemma count_eq_card (l : List Sym) (s : Sym) :
    l.count s = ((Finset.range l.length).filter (fun k => l[k]? = some s)).card := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.count_append, ih, List.length_append, List.length_singleton, Finset.range_add_one,
      Finset.filter_insert]
    have h1 : (l ++ [a])[l.length]? = some a := by simp
    have h2 : ∀ k ∈ Finset.range l.length, ((l ++ [a])[k]? = some s ↔ l[k]? = some s) := by
      intro k hk
      rw [List.getElem?_append_left (Finset.mem_range.1 hk)]
    rw [Finset.filter_congr h2, h1]
    by_cases has : a = s
    · subst has
      rw [if_pos rfl, Finset.card_insert_of_notMem (by simp)]
      simp
    · rw [if_neg (by simpa using has)]
      simp [has]

lemma fill_pairs_nodup (s : MState) (t : ℕ) (o : Demand) (hlt : ∀ pr ∈ s.pairs, pr.2 < t)
    (hnd : s.pairs.Nodup) : (s.fill t o).pairs.Nodup := by
  rcases fillM_cases s t o with ⟨he, -⟩ | ⟨j, b', l1, l2, -, he, -, -⟩
  · rw [he]; exact hnd
  · rw [he]
    refine List.nodup_append.2 ⟨hnd, List.nodup_singleton _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    intro h
    have := hlt a ha
    rw [h] at this
    simp at this

lemma pairs_nodup (w : List Sym) : (matchRun w).pairs.Nodup := by
  suffices ∀ t, t ≤ w.length → (matchRun (w.take t)).pairs.Nodup by
    have := this w.length le_rfl
    rwa [List.take_length] at this
  intro t
  induction t with
  | zero => intro _; simp [matchRun, MState.init]
  | succ t ih =>
    intro ht
    have I := winv w t (by omega)
    have hlt : ∀ pr ∈ (matchRun (w.take t)).pairs, pr.2 < t := fun pr h => (I.prs pr h).1
    obtain ⟨x, hx⟩ : ∃ x, w[t]? = some x := ⟨w[t], List.getElem?_eq_getElem (by omega)⟩
    rw [List.take_succ, hx, Option.toList_some, matchRun_snoc, List.length_take,
      min_eq_left (by omega)]
    cases x with
    | flex => exact fill_pairs_nodup _ t .flex hlt (ih (by omega))
    | order b => exact fill_pairs_nodup _ t (.ord b) hlt (ih (by omega))
    | burger b => exact ih (by omega)

lemma card_half (p : ℕ → ℕ) (N : ℕ) (S : Finset ℕ) (hS : ∀ k ∈ S, k < N ∧ p k ∈ S)
    (hpp : ∀ k < N, p (p k) = k) (hne : ∀ k, p k ≠ k) :
    S.card = 2 * (S.filter (fun k => k < p k)).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun k => k < p k)
  have heq : (S.filter (fun k => ¬ k < p k)).card = (S.filter (fun k => k < p k)).card := by
    apply Finset.card_bij (fun k _ => p k)
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      obtain ⟨haS, hlt⟩ := ha
      have hN := (hS a haS).1
      refine ⟨(hS a haS).2, ?_⟩
      rw [hpp a hN]
      have := hne a
      omega
    · intro a ha b hb hab
      rw [Finset.mem_filter] at ha hb
      rw [← hpp a (hS a ha.1).1, hab, hpp b (hS b hb.1).1]
    · intro b hb
      rw [Finset.mem_filter] at hb
      obtain ⟨hbS, hlt⟩ := hb
      have hN := (hS b hbS).1
      refine ⟨p b, Finset.mem_filter.2 ⟨(hS b hbS).2, ?_⟩, hpp b hN⟩
      rw [hpp b hN]
      omega
  omega

lemma card_filter_or {α : Type*} (s : Finset α) (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ x ∈ s, ¬ (P x ∧ Q x)) :
    (s.filter (fun x => P x ∨ Q x)).card = (s.filter P).card + (s.filter Q).card := by
  classical
  rw [Finset.filter_or]
  have := Finset.card_union_add_card_inter (s.filter P) (s.filter Q)
  have hi : s.filter P ∩ s.filter Q = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hx, hp⟩, -, hq⟩
    exact h x hx ⟨hp, hq⟩
  rw [hi, Finset.card_empty] at this
  omega

lemma card_fin_filter {N : ℕ} (Q : ℕ → Prop) [DecidablePred Q] :
    ((Finset.univ : Finset (Fin N)).filter (fun i => Q i.val)).card =
      ((Finset.range N).filter Q).card := by
  apply Finset.card_bij (fun i _ => i.val)
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_range.2 a.2, ha.2⟩
  · intro a _ b _ h
    exact Fin.ext h
  · intro b hb
    rw [Finset.mem_filter, Finset.mem_range] at hb
    exact ⟨⟨b, hb.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb.2⟩, rfl⟩

/-- Counting darts of an `α`-closed set through the tour indices. -/
lemma darts_half {D : Type*} [DecidableEq D] {a : D → D} {sq : ℕ → D} {N : ℕ}
    (hS : SeqFacts a sq N) (p : ℕ → ℕ) (hp : ∀ k, sq (p k) = a (sq k)) (hpN : ∀ k, p k < N)
    (hpp : ∀ k < N, p (p k) = k) (hne : ∀ k, p k ≠ k) (X : Finset D)
    (hX : ∀ d ∈ X, a d ∈ X) :
    X.card = 2 * ((Finset.range N).filter (fun k => sq k ∈ X ∧ k < p k)).card := by
  have h1 : X = ((Finset.range N).filter (fun k => sq k ∈ X)).image sq := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := hS.surj x
      exact ⟨i, ⟨hi, hx⟩, rfl⟩
    · rintro ⟨i, ⟨_, h⟩, rfl⟩
      exact h
  have h2 : X.card = ((Finset.range N).filter (fun k => sq k ∈ X)).card := by
    conv_lhs => rw [h1]
    apply Finset.card_image_of_injOn
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi hj
    exact hS.inj i j hi.1 hj.1 hij
  rw [h2, card_half p N _ (fun k hk => by
      rw [Finset.mem_filter, Finset.mem_range] at hk
      exact ⟨hk.1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (hpN k), by rw [hp]; exact hX _ hk.2⟩⟩)
    hpp hne, Finset.filter_filter]

lemma tyAt_pt {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (hM : M.IsPlanar)
    (T : Finset D) (hT : M.IsSpanningTree T) (r : D) (i : ℕ) :
    tyAt M T r (pt M T r i) = tyAt M T r i := by
  have hS := tour_seqFacts M hM T hT r
  have h1 : (M.tour T)^[pt M T r i] r = M.α ((M.tour T)^[i] r) := (partner_spec hS i).2
  unfold tyAt
  rw [h1]
  have : M.α ((M.tour T)^[i] r) ∈ T ↔ (M.tour T)^[i] r ∈ T :=
    ⟨fun h => by simpa [hM.2.1] using hT.1 _ h, fun h => hT.1 _ h⟩
  by_cases h : (M.tour T)^[i] r ∈ T
  · simp [h, this.2 h]
  · simp [h, mt this.1 h]

lemma tour_flip {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hinv : ∀ d, M.α (M.α d) = d) (T Tt : Finset D) (hTt : M.EdgeClosed Tt) (x : D) :
    M.tour T x = M.tour Tt (if x ∈ Tt then (if x ∈ T then x else M.α x)
      else (if x ∈ T then M.α x else x)) := by
  have hn : x ∉ Tt → M.α x ∉ Tt := fun hx h => hx (by simpa [hinv] using hTt _ h)
  unfold tour
  by_cases h1 : x ∈ Tt <;> by_cases h2 : x ∈ T
  · simp [h1, h2]
  · simp [h1, h2, hTt x h1, hinv]
  · simp [h1, h2, hn h1]
  · simp [h1, h2]

lemma pt_pt {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (hM : M.IsPlanar)
    (T : Finset D) (hT : M.IsSpanningTree T) (r : D) {k : ℕ} (hk : k < Fintype.card D) :
    pt M T r (pt M T r k) = k :=
  partner_partner (tour_seqFacts M hM T hT r) hk

lemma pt_lt {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (hM : M.IsPlanar)
    (T : Finset D) (hT : M.IsSpanningTree T) (r : D) (k : ℕ) : pt M T r k < Fintype.card D :=
  (partner_spec (tour_seqFacts M hM T hT r) k).1

section Stats

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (hM : M.IsPlanar) (r : D)
  (Tt : Finset D) (hTt : M.IsSpanningTree Tt) (w : List Sym) (hred : reduce w = Reduced.empty)
  (hmw : M.mullinWord r Tt = resolveWord w)
include hM hTt hred hmw

lemma stat_len : w.length = Fintype.card D := by
  rw [← resolve_length, ← hmw, mullinWord_eq M hM r Tt hTt, List.length_map, List.length_range]

lemma stat_pairs (x y : ℕ) :
    (x, y) ∈ (matchRun w).pairs ↔ y < Fintype.card D ∧ x < y ∧ pt M Tt r x = y := by
  obtain ⟨-, -, h⟩ := mullin_final M hM r Tt hTt
  rw [hmw, resolve_matchRun w hred] at h
  exact h x y

lemma stat_res (k : ℕ) (hk : k < Fintype.card D) :
    (resolveWord w)[k]? = some (symAt M Tt r k) := by
  rw [← hmw, mullinWord_eq M hM r Tt hTt, List.getElem?_map, List.getElem?_range hk]
  rfl

lemma stat_wb (k : ℕ) (hk : k < Fintype.card D) (b : Burger) :
    w[k]? = some (.burger b) ↔ k < pt M Tt r k ∧ tyAt M Tt r k = b := by
  have hres := stat_res M hM r Tt hTt w hred hmw k hk
  have hlen := stat_len M hM r Tt hTt w hred hmw
  constructor
  · intro hx
    rw [resolve_get_ne w k _ hx (by simp)] at hres
    unfold symAt at hres
    split_ifs at hres with h
    · simp only [Option.some.injEq, Sym.burger.injEq] at hres
      exact ⟨h, hres.symm⟩
    · simp at hres
  · rintro ⟨hlt, hty⟩
    obtain ⟨x, hx⟩ : ∃ x, w[k]? = some x := ⟨w[k], List.getElem?_eq_getElem (by omega)⟩
    have hsym : symAt M Tt r k = .burger b := by simp [symAt, hlt, hty]
    by_cases hxf : x = .flex
    · subst hxf
      obtain ⟨j, b', -, -, -, hj, hfind⟩ := flex_step w hred k (by omega) hx
      rw [resolve_get_flex w k j b' hx hfind hj, hsym] at hres
      simp at hres
    · rw [resolve_get_ne w k x hx hxf, hsym] at hres
      rw [hx, hres]

lemma stat_wF (k : ℕ) (hk : k < Fintype.card D) (hx : w[k]? = some .flex) :
    pt M Tt r k < k := by
  have hS := tour_seqFacts M hM Tt hTt r
  have hres := stat_res M hM r Tt hTt w hred hmw k hk
  have hlen := stat_len M hM r Tt hTt w hred hmw
  obtain ⟨j, b', -, -, -, hj, hfind⟩ := flex_step w hred k (by omega) hx
  rw [resolve_get_flex w k j b' hx hfind hj] at hres
  have hne : pt M Tt r k ≠ k := partner_ne hS
  by_contra hcon
  have hlt : k < pt M Tt r k := by omega
  simp [symAt, hlt] at hres

lemma stat_word_order (k : ℕ) (hk : k < Fintype.card D) (hlt : pt M Tt r k < k) :
    w[k]? = some (.order (tyAt M Tt r k)) ∨ w[k]? = some .flex := by
  have hres := stat_res M hM r Tt hTt w hred hmw k hk
  have hlen := stat_len M hM r Tt hTt w hred hmw
  obtain ⟨x, hx⟩ : ∃ x, w[k]? = some x := ⟨w[k], List.getElem?_eq_getElem (by omega)⟩
  cases x with
  | flex => exact Or.inr hx
  | burger b =>
    have := ((stat_wb M hM r Tt hTt w hred hmw k hk b).1 hx).1
    omega
  | order b =>
    rw [resolve_get_ne w k _ hx (by simp)] at hres
    have : ¬ k < pt M Tt r k := by omega
    simp only [symAt, this, ite_false, Option.some.injEq, Sym.order.injEq] at hres
    left; rw [hx, hres]

lemma stat_flipped (k : ℕ) (hk : k < Fintype.card D) :
    M.flippedAt r Tt w ((M.tour Tt)^[k] r) ↔
      w[k]? = some .flex ∨ w[pt M Tt r k]? = some .flex := by
  have hS := tour_seqFacts M hM Tt hTt r
  have hlen := stat_len M hM r Tt hTt w hred hmw
  obtain ⟨hpN, hps⟩ := partner_spec hS k
  change pt M Tt r k < Fintype.card D at hpN
  change (M.tour Tt)^[pt M Tt r k] r = M.α ((M.tour Tt)^[k] r) at hps
  unfold flippedAt
  constructor
  · rintro ⟨j, hj, hjf, hd | hd⟩
    · rw [hS.inj k j hk (by omega) hd] ; exact Or.inl hjf
    · have h' : (M.tour Tt)^[j] r = (M.tour Tt)^[pt M Tt r k] r := by
        rw [hps, hd, hM.2.1]
      rw [← hS.inj j _ (by omega) hpN h']
      exact Or.inr hjf
  · rintro (h | h)
    · exact ⟨k, by omega, h, Or.inl rfl⟩
    · exact ⟨pt M Tt r k, by omega, h, Or.inr (by rw [hps, hM.2.1])⟩

/-- `F`-pairs are crossed by no pair: an `F` takes the top of the stack. -/
lemma stat_Fnc (y : ℕ) (hy : y < Fintype.card D) (hyF : w[y]? = some .flex) (k : ℕ)
    (h1 : pt M Tt r y < k) (h2 : k < y) (h3 : k < pt M Tt r k) : pt M Tt r k < y := by
  have hS := tour_seqFacts M hM Tt hTt r
  have hlen := stat_len M hM r Tt hTt w hred hmw
  obtain ⟨j, b, l1, hst, -, -, hfind⟩ := flex_step w hred y (by omega) hyF
  have hjP := List.mem_of_find?_eq_some hfind
  rw [stat_pairs M hM r Tt hTt w hred hmw] at hjP
  have hj : j = pt M Tt r y := by
    rw [← hjP.2.2, pt_pt M hM Tt hTt r (by omega)]
  have hF' := resolve_noflex w hred
  have G := ginv (resolveWord w) hF' y (by rw [resolve_length]; omega)
  rw [resolve_sim w hred y (by omega)] at G
  have hk : (resolveWord w)[k]? = some (.burger (tyAt M Tt r k)) := by
    rw [stat_res M hM r Tt hTt w hred hmw k (by omega)]
    simp [symAt, h3]
  rcases G.bur k _ h2 hk with hmem | ⟨l, hl⟩
  · exfalso
    have hsorted := G.sorted
    rw [hst] at hmem hsorted
    rw [List.pairwise_append] at hsorted
    rcases List.mem_append.1 hmem with h | h
    · have := hsorted.2.2 _ h (j, b) (List.mem_singleton_self _)
      simp only at this
      omega
    · rw [List.mem_singleton, Prod.mk.injEq] at h
      omega
  · have hlt := (G.prs _ _ hl).2.1
    obtain ⟨hpm, -⟩ := take_mono w w.length y (by omega) le_rfl
    rw [List.take_length] at hpm
    have := hpm.subset hl
    rw [stat_pairs M hM r Tt hTt w hred hmw] at this
    omega

lemma matchCount_eq (s t : Sym) :
    matchCount w s t = ((Finset.range (Fintype.card D)).filter
      (fun k => k < pt M Tt r k ∧ w[k]? = some s ∧ w[pt M Tt r k]? = some t)).card := by
  classical
  unfold matchCount
  set L := (matchRun w).pairs.filter (fun pr => w[pr.1]? == some s && w[pr.2]? == some t)
  have hnd : L.Nodup := (pairs_nodup w).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hset : L.toFinset = ((Finset.range (Fintype.card D)).filter
      (fun k => k < pt M Tt r k ∧ w[k]? = some s ∧ w[pt M Tt r k]? = some t)).image
      (fun k => (k, pt M Tt r k)) := by
    ext ⟨x, y⟩
    simp only [L, List.mem_toFinset, List.mem_filter, stat_pairs M hM r Tt hTt w hred hmw,
      Bool.and_eq_true, beq_iff_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hy, hxy, hp⟩, hs, ht⟩
      subst hp
      exact ⟨x, ⟨by omega, hxy, hs, ht⟩, rfl, rfl⟩
    · rintro ⟨k, ⟨hk, hlt, hs, ht⟩, rfl, rfl⟩
      exact ⟨⟨(partner_spec (tour_seqFacts M hM Tt hTt r) k).1, hlt, rfl⟩, hs, ht⟩
  rw [hset, Finset.card_image_of_injective]
  intro a b h
  exact (Prod.mk.injEq _ _ _ _ ▸ h).1

lemma stat_countF : w.count .flex = ((Finset.range (Fintype.card D)).filter
    (fun k => k < pt M Tt r k ∧ w[pt M Tt r k]? = some .flex)).card := by
  have hS := tour_seqFacts M hM Tt hTt r
  rw [count_eq_card, stat_len M hM r Tt hTt w hred hmw]
  symm
  apply Finset.card_bij (fun k _ => pt M Tt r k)
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_range.2 (partner_spec hS a).1, ha.2.2⟩
  · intro a ha b hb hab
    rw [Finset.mem_filter, Finset.mem_range] at ha hb
    rw [← pt_pt M hM Tt hTt r ha.1, hab, pt_pt M hM Tt hTt r hb.1]
  · intro b hb
    rw [Finset.mem_filter, Finset.mem_range] at hb
    have hlt := stat_wF M hM r Tt hTt w hred hmw b hb.1 hb.2
    refine ⟨pt M Tt r b, Finset.mem_filter.2 ⟨Finset.mem_range.2 (partner_spec hS b).1, ?_, ?_⟩,
      pt_pt M hM Tt hTt r hb.1⟩
    · rw [pt_pt M hM Tt hTt r hb.1]; exact hlt
    · rw [pt_pt M hM Tt hTt r hb.1]; exact hb.2

lemma stat_countB (b : Burger) : w.count (.burger b) =
    matchCount w (.burger b) (.order b) + matchCount w (.burger b) .flex := by
  have hS := tour_seqFacts M hM Tt hTt r
  rw [matchCount_eq M hM r Tt hTt w hred hmw, matchCount_eq M hM r Tt hTt w hred hmw,
    ← card_filter_or, count_eq_card, stat_len M hM r Tt hTt w hred hmw]
  · congr 1
    apply Finset.filter_congr
    intro k hk
    rw [Finset.mem_range] at hk
    constructor
    · intro hx
      obtain ⟨hlt, hty⟩ := (stat_wb M hM r Tt hTt w hred hmw k hk b).1 hx
      have hpN := pt_lt M hM Tt hTt r k
      rcases stat_word_order M hM r Tt hTt w hred hmw _ hpN
          (by rw [pt_pt M hM Tt hTt r hk]; exact hlt) with h | h
      · rw [tyAt_pt M hM Tt hTt r, hty] at h
        exact Or.inl ⟨hlt, hx, h⟩
      · exact Or.inr ⟨hlt, hx, h⟩
    · rintro (⟨-, hx, -⟩ | ⟨-, hx, -⟩) <;> exact hx
  · rintro k _ ⟨⟨-, -, h1⟩, ⟨-, -, h2⟩⟩
    rw [h1] at h2; simp at h2

lemma stat_countF' : w.count .flex =
    matchCount w (.burger .H) .flex + matchCount w (.burger .C) .flex := by
  have hS := tour_seqFacts M hM Tt hTt r
  rw [stat_countF M hM r Tt hTt w hred hmw, matchCount_eq M hM r Tt hTt w hred hmw,
    matchCount_eq M hM r Tt hTt w hred hmw, ← card_filter_or]
  · congr 1
    apply Finset.filter_congr
    intro k hk
    rw [Finset.mem_range] at hk
    constructor
    · rintro ⟨hlt, hF⟩
      have hx := (stat_wb M hM r Tt hTt w hred hmw k hk (tyAt M Tt r k)).2 ⟨hlt, rfl⟩
      cases h : tyAt M Tt r k
      · rw [h] at hx; exact Or.inr ⟨hlt, hx, hF⟩
      · rw [h] at hx; exact Or.inl ⟨hlt, hx, hF⟩
    · rintro (⟨hlt, -, hF⟩ | ⟨hlt, -, hF⟩) <;> exact ⟨hlt, hF⟩
  · rintro k _ ⟨⟨-, h1, -⟩, ⟨-, h2, -⟩⟩
    rw [h1] at h2; simp at h2

/-- Rows 1 and 2 of the table. -/
lemma stat_tree (b : Burger) (X : Finset D) (hX : ∀ d ∈ X, M.α d ∈ X)
    (hXm : ∀ k < Fintype.card D, ((M.tour Tt)^[k] r ∈ X ↔ tyAt M Tt r k = b)) :
    X.card / 2 = w.count (.burger b) := by
  have hS := tour_seqFacts M hM Tt hTt r
  rw [darts_half hS (pt M Tt r) (fun k => (partner_spec hS k).2) (fun k => (partner_spec hS k).1)
    (fun k hk => pt_pt M hM Tt hTt r hk) (fun k => partner_ne hS) X hX, count_eq_card,
    stat_len M hM r Tt hTt w hred hmw]
  rw [Nat.mul_div_cancel_left _ (by norm_num)]
  congr 1
  apply Finset.filter_congr
  intro k hk
  rw [Finset.mem_range] at hk
  rw [stat_wb M hM r Tt hTt w hred hmw k hk, hXm k hk, and_comm]

/-- Rows 6 and 7 of the table. -/
lemma stat_edges (b : Burger) (X : Finset D) (hX : ∀ d ∈ X, M.α d ∈ X)
    (hXm : ∀ k < Fintype.card D, k < pt M Tt r k →
      ((M.tour Tt)^[k] r ∈ X ↔ ((tyAt M Tt r k = b) ↔ ¬ w[pt M Tt r k]? = some .flex))) :
    X.card / 2 = matchCount w (.burger b) (.order b) +
      matchCount w (.burger b.swap) .flex := by
  have hS := tour_seqFacts M hM Tt hTt r
  rw [darts_half hS (pt M Tt r) (fun k => (partner_spec hS k).2) (fun k => (partner_spec hS k).1)
    (fun k hk => pt_pt M hM Tt hTt r hk) (fun k => partner_ne hS) X hX,
    matchCount_eq M hM r Tt hTt w hred hmw, matchCount_eq M hM r Tt hTt w hred hmw,
    ← card_filter_or]
  · rw [Nat.mul_div_cancel_left _ (by norm_num)]
    congr 1
    apply Finset.filter_congr
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hlt : k < pt M Tt r k
    · rw [hXm k hk hlt]
      have hx := (stat_wb M hM r Tt hTt w hred hmw k hk (tyAt M Tt r k)).2 ⟨hlt, rfl⟩
      have hpN := pt_lt M hM Tt hTt r k
      have ho := stat_word_order M hM r Tt hTt w hred hmw _ hpN
          (by rw [pt_pt M hM Tt hTt r hk]; exact hlt)
      rw [tyAt_pt M hM Tt hTt r] at ho
      rw [hx]
      cases hb : b <;> cases ht : tyAt M Tt r k <;> rcases ho with ho | ho <;>
        simp [ho, hlt, ht, Burger.swap]
    · simp [hlt]
  · rintro k _ ⟨⟨-, -, h1⟩, ⟨-, -, h2⟩⟩
    rw [h1] at h2; simp at h2

/-- Row 3 of the table: the number of loops is `1 + #F`. -/
lemma stat_loops (T : Finset D) (hT : M.EdgeClosed T)
    (hTT : ∀ d, d ∈ T ↔ ¬ (d ∈ Tt ↔ M.flippedAt r Tt w d)) :
    M.numLoops T = 1 + w.count .flex := by
  classical
  have hS := tour_seqFacts M hM Tt hTt r
  have hinv := hM.2.1
  set N := Fintype.card D with hNdef
  have hN : 0 < N := Fintype.card_pos_iff.2 ⟨r⟩
  have hαinv : Function.Involutive
      (fun i : Fin N => (⟨pt M Tt r i.val, pt_lt M hM Tt hTt r _⟩ : Fin N)) :=
    fun i => Fin.ext (pt_pt M hM Tt hTt r i.2)
  obtain ⟨α₁, hα₁⟩ : ∃ α₁ : Perm (Fin N), ∀ i : Fin N, (α₁ i).val = pt M Tt r i.val :=
    ⟨hαinv.toPerm, fun i => rfl⟩
  obtain ⟨M₁, hM₁σ, hM₁α⟩ : ∃ M₁ : CombMap (Fin N), M₁.σ = finRotate N ∧ M₁.α = α₁ :=
    ⟨⟨finRotate N, α₁⟩, rfl, rfl⟩
  have hfp₁ : ∀ x, M₁.α x ≠ x := by
    intro x h
    rw [hM₁α] at h
    have := congrArg Fin.val h
    rw [hα₁] at this
    exact partner_ne hS this
  have hinv₁ : ∀ x, M₁.α (M₁.α x) = x := by
    intro x
    rw [hM₁α]
    exact Fin.ext (by rw [hα₁, hα₁, pt_pt M hM Tt hTt r x.2])
  obtain ⟨S, hmemS⟩ : ∃ S : Finset (Fin N), ∀ i, i ∈ S ↔
      (w[i.val]? = some .flex ∨ w[pt M Tt r i.val]? = some .flex) :=
    ⟨Finset.univ.filter (fun i : Fin N =>
      w[i.val]? = some .flex ∨ w[pt M Tt r i.val]? = some .flex), fun i => by simp⟩
  have hSec : M₁.EdgeClosed S := by
    intro i hi
    rw [hM₁α, hmemS, hα₁, pt_pt M hM Tt hTt r i.2]
    rw [hmemS] at hi
    exact hi.symm
  have hSnc : NCs M₁.α S := by
    rw [hM₁α]
    intro i hi k hk h1 h2 h3
    rw [hα₁] at h1 h3 ⊢
    rw [hα₁]
    rw [hmemS] at hi hk
    have hiF : w[pt M Tt r i.val]? = some .flex := hi.resolve_left (fun h => by
      have := stat_wF M hM r Tt hTt w hred hmw i.val i.2 h
      omega)
    have hy : pt M Tt r (pt M Tt r i.val) = i.val := pt_pt M hM Tt hTt r i.2
    rcases Nat.lt_or_gt_of_ne (partner_ne hS (i := k.val)) with hk1 | hk1
    · have hk1' : pt M Tt r k.val < k.val := hk1
      have hkF : w[k.val]? = some .flex := hk.resolve_right (fun h => by
        have := stat_wF M hM r Tt hTt w hred hmw _ (pt_lt M hM Tt hTt r _) h
        rw [pt_pt M hM Tt hTt r k.2] at this
        omega)
      refine ⟨?_, by omega⟩
      by_contra hcon
      have hne : pt M Tt r k.val ≠ i.val := by
        intro h
        have := congrArg (pt M Tt r) h
        rw [pt_pt M hM Tt hTt r k.2] at this
        omega
      have := stat_Fnc M hM r Tt hTt w hred hmw k.val k.2 hkF i.val (by omega) h2 h1
      omega
    · have hk1' : k.val < pt M Tt r k.val := hk1
      exact ⟨by omega, stat_Fnc M hM r Tt hTt w hred hmw _ (pt_lt M hM Tt hTt r _) hiF k.val
        (by rw [hy]; exact h2) h3 hk1'⟩
  have hloops₁ := nc_loops hN M₁ hM₁σ hfp₁ hinv₁ S hSec hSnc
  have hScard : S.card = 2 * w.count .flex := by
    have e1 : S.card = ((Finset.range N).filter
        (fun k => w[k]? = some .flex ∨ w[pt M Tt r k]? = some .flex)).card := by
      rw [← card_fin_filter]
      congr 1
      ext i
      simp [hmemS]
    rw [e1, card_half (pt M Tt r) N _ ?_ (fun k hk => pt_pt M hM Tt hTt r hk)
      (fun k => partner_ne hS), Finset.filter_filter, stat_countF M hM r Tt hTt w hred hmw]
    · congr 2
      apply Finset.filter_congr
      intro k hk
      rw [Finset.mem_range] at hk
      constructor
      · rintro ⟨h | h, hlt⟩
        · have := stat_wF M hM r Tt hTt w hred hmw k hk h; omega
        · exact ⟨hlt, h⟩
      · rintro ⟨hlt, h⟩
        exact ⟨Or.inr h, hlt⟩
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨hk.1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (pt_lt M hM Tt hTt r k), ?_⟩⟩
      rw [pt_pt M hM Tt hTt r hk.1]
      exact hk.2.symm
  -- conjugating the tour of `T` to `rot ∘ μ`
  set dd : ℕ → D := fun n => (M.tour Tt)^[n] r with hdd
  have hbij : Function.Bijective (fun i : Fin N => dd i.val) := by
    refine ⟨fun i j h => Fin.ext (hS.inj _ _ i.2 j.2 h), fun x => ?_⟩
    obtain ⟨i, hi, hx⟩ := hS.surj x
    exact ⟨⟨i, hi⟩, hx⟩
  let e : Fin N ≃ D := Equiv.ofBijective _ hbij
  have hrot : ∀ x : Fin N, dd (finRotate N x).val = dd (x.val + 1) := by
    intro x
    rw [rot_val]
    split_ifs with h
    · rw [h]
      have := hS.per 0
      rw [zero_add] at this
      exact this.symm
    · rfl
  have hstep : ∀ m, M.tour Tt (dd m) = dd (m + 1) := fun m => by
    show M.tour Tt ((M.tour Tt)^[m] r) = (M.tour Tt)^[m + 1] r
    rw [Function.iterate_succ_apply']
  have hconj : ∀ a : Fin N, M.tour T (dd a.val) = dd ((M₁.tour S a).val) := by
    intro a
    have hM1 : M₁.tour S a = finRotate N (if a ∈ S then α₁ a else a) := by
      unfold tour; rw [hM₁σ, hM₁α]
    rw [hM1, hrot, tour_flip M hinv T Tt hTt.1]
    have hfl := stat_flipped M hM r Tt hTt w hred hmw a.val a.2
    have hps : M.α (dd a.val) = dd (pt M Tt r a.val) := (partner_spec hS a.val).2.symm
    by_cases ha : a ∈ S
    · have hf : M.flippedAt r Tt w (dd a.val) := hfl.2 ((hmemS a).1 ha)
      have hmT : dd a.val ∈ T ↔ ¬ dd a.val ∈ Tt := by rw [hTT]; tauto
      rw [if_pos ha, hα₁]
      by_cases h : dd a.val ∈ Tt
      · rw [if_pos h, if_neg (fun h' => hmT.1 h' h), hps, hstep]
      · rw [if_neg h, if_pos (hmT.2 h), hps, hstep]
    · have hf : ¬ M.flippedAt r Tt w (dd a.val) := fun h => ha ((hmemS a).2 (hfl.1 h))
      have hmT : dd a.val ∈ T ↔ dd a.val ∈ Tt := by rw [hTT]; tauto
      rw [if_neg ha]
      by_cases h : dd a.val ∈ Tt
      · rw [if_pos h, if_pos (hmT.2 h), hstep]
      · rw [if_neg h, if_neg (fun h' => h (hmT.1 h')), hstep]
  have hiso : M₁.numLoops S = M.numLoops T := by
    unfold numLoops
    apply card_quot_congr_iso e
    intro a b
    show M₁.tour S a = b ↔ M.tour T (dd a.val) = dd b.val
    rw [hconj a]
    exact ⟨fun h => h ▸ rfl, fun h => e.injective h⟩
  omega

end Stats

/-- **U12** (table, l.853-870). Let `w` encode `(M, r, T)` via the spanning tree `Tt`, and let
`T' = (complement of T)` in the dual map. Then:
* `#edges(Tt) = #H` and `#edges(Tt') = #C`;
* `#loops = 1 + #F`;
* `#components(T) = 1 + #(F matched to H)` and `#components(T') = 1 + #(F matched to C)`;
* `#edges(T) = #(H–h matches) + #(C–F matches)` and `#edges(T') = #(C–c) + #(H–F)`.

FAITHFULNESS NOTE (correction): the paper's table says `#components(T) = 1 + #(F matched to C)`
and `#components(T') = 1 + #(F matched to H)`. Those two rows are swapped. The paper's rows for
`#edges(T)` and `#edges(T')` (which we keep) give `|T| = V - 1 - #(H–F) + #(C–F)`. Euler's
formula for the planar subgraph `T` gives `#comp(T) = V - |T| + #comp(T') - 1`. Hence
`#comp(T) - #comp(T') = #(H–F) - #(C–F)`, which contradicts the paper's rows unless
`#(H–F) = #(C–F)`. Example: the one-edge map with `T = ∅` has word `HF` and two components. The
corrected table was verified by brute force for all maps with at most 3 edges. -/
theorem _root_.Sheffield.encodes_statistics {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (r : D) (T Tt : Finset D) (hT : M.EdgeClosed T) (w : List Sym)
    (h : M.EncodesVia r T Tt w) :
    Tt.card / 2 = w.count (.burger .H) ∧
    (Finset.univ \ Tt).card / 2 = w.count (.burger .C) ∧
    M.numLoops T = 1 + w.count .flex ∧
    M.numComponents T = 1 + matchCount w (.burger .H) .flex ∧
    M.dual.numComponents (Finset.univ \ T) = 1 + matchCount w (.burger .C) .flex ∧
    T.card / 2 = matchCount w (.burger .H) (.order .H) + matchCount w (.burger .C) .flex ∧
    (Finset.univ \ T).card / 2 =
      matchCount w (.burger .C) (.order .C) + matchCount w (.burger .H) .flex := by
  obtain ⟨hred, hTt, hmw, hTT⟩ := h
  have hinv := hM.2.1
  have hfp := hM.1
  have hTtc : ∀ d ∈ Finset.univ \ Tt, M.α d ∈ Finset.univ \ Tt := by
    intro d hd
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hd ⊢
    intro h; exact hd (by simpa [hinv] using hTt.1 _ h)
  have hCiff : ∀ k, tyAt M Tt r k = .C ↔ ¬ (M.tour Tt)^[k] r ∈ Tt := by
    intro k
    rw [← tyAt_eq_H]
    cases tyAt M Tt r k <;> simp
  have hnF : ∀ k < Fintype.card D, k < pt M Tt r k → ¬ w[k]? = some .flex := by
    intro k hk hlt h
    have := stat_wF M hM r Tt hTt w hred hmw k hk h
    omega
  have r1 := stat_tree M hM r Tt hTt w hred hmw .H Tt hTt.1
    (fun k _ => (tyAt_eq_H M Tt r k).symm)
  have r2 := stat_tree M hM r Tt hTt w hred hmw .C _ hTtc
    (fun k _ => by rw [hCiff]; simp)
  have r3 := stat_loops M hM r Tt hTt w hred hmw T hT hTT
  have r6 := stat_edges M hM r Tt hTt w hred hmw .H T hT (by
    intro k hk hlt
    rw [hTT, stat_flipped M hM r Tt hTt w hred hmw k hk, tyAt_eq_H]
    have := hnF k hk hlt
    tauto)
  have r7 := stat_edges M hM r Tt hTt w hred hmw .C (Finset.univ \ T) (by
    intro d hd
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hd ⊢
    intro h; exact hd (by simpa [hinv] using hT _ h)) (by
    intro k hk hlt
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    rw [hTT, stat_flipped M hM r Tt hTt w hred hmw k hk, hCiff]
    have := hnF k hk hlt
    tauto)
  have r6' : T.card / 2 = matchCount w (.burger .H) (.order .H) +
      matchCount w (.burger .C) .flex := r6
  have r7' : (Finset.univ \ T).card / 2 = matchCount w (.burger .C) (.order .C) +
      matchCount w (.burger .H) .flex := r7
  have cH := stat_countB M hM r Tt hTt w hred hmw .H
  have cC := stat_countB M hM r Tt hTt w hred hmw .C
  have cF := stat_countF' M hM r Tt hTt w hred hmw
  obtain ⟨e1, e2⟩ := euler_pair M hM T hT
  have hV := hTt.2.2
  have hFc : (Finset.univ \ Tt).card / 2 + 1 = M.numFaces :=
    (dual_spanningTree M hM Tt hTt).2.2
  obtain ⟨a, ha⟩ := even_card M hfp hinv T hT
  obtain ⟨b, hb⟩ := even_card M.dual hfp hinv _ (ec_compl M hinv T hT)
  obtain ⟨c, hc⟩ := even_card M hfp hinv Tt hTt.1
  obtain ⟨c', hc'⟩ := even_card M.dual hfp hinv _ (ec_compl M hinv Tt hTt.1)
  refine ⟨r1, r2, r3, ?_, ?_, r6', r7'⟩
  · push_cast at e1
    omega
  · push_cast at e2
    omega

/-! ## U11 (a): the spanning-tree case

`encodes_existsUnique` itself is not proved here: its existence half needs the paper's
loop-merging construction of `T̃` from an arbitrary `T` (l.830-835), and its uniqueness half
needs that this `T̃` is canonical. What is reachable is the case where `T` is a spanning tree:
then `T` has one loop, so by row 3 of the table the word has no `F`, hence `Tt = T` and the word
is the Mullin word. -/

lemma numLoops_spanningTree {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.IsSpanningTree T) : M.numLoops T = 1 := by
  obtain ⟨hTe, hc, hcard⟩ := hT
  obtain ⟨e1, -⟩ := euler_pair M hM T hTe
  obtain ⟨k, hk⟩ := even_card M hM.1 hM.2.1 T hTe
  rw [hc] at e1
  push_cast at e1
  omega

/-! ## U11 (a): existence and uniqueness of the encoding

Plan (each claim checked with the brute-force checker on all rooted maps with `n ≤ 3` edges).
Fix `(M, r)`. Write `π_T` for the tour of `T`, `L₀(T)` for its cycle through `r`, and
`dist_T x` for the first time `π_T` reaches `x` from `r`. A dart `x` is *last* for `T` if
`x ∈ L₀(T)`, `α x ∉ L₀(T)`, and `dist_T x` is maximal among such darts.

*Time model.* If `w` encodes `T` via `Tt`, then in the time coordinates of the tour of `Tt`
(`d_k = tour_Tt^k r`, partner `p`, `F k` iff `w[k] = F`) the `F`-chords `(p j, j)` are crossed
by no chord from the right (`TM.adm`), `π_T (d_k) = d_{fstep k}` with
`fstep k = (F-partner of k or k) + 1`, and `L₀(T)` is the set `P0` of times outside every
`F`-interval `(p j, j]`, enumerated in increasing order by `tseq`. So `dist_T` is monotone in time
on `L₀(T)`.

*Uniqueness.* If `w` has an `F`, the dart at the partner of its last `F` is the last dart of `T`
(`lastF_isLast`). Turning that `F` back into its order gives an encoding of `T Δ e` with one `F`
less. By induction the two shortened words agree; then the trees agree (`mullin_rigid`), hence so
do the positions of the removed `F`, hence the words.

*Existence.* Induction on the number of loops. One loop means `T` is a spanning tree. Otherwise
flip the edge `e` of the last dart `x`; this merges two loops. Encode `T Δ e` by induction; in
its time model, `x = d_a`, `α x = d_b` with `a < b`, both on `L₀(T Δ e)`, and the chord `(a, b)` is
crossed by no chord from the right (else a later dart would beat `x`). So putting an `F` at `b`
gives an encoding of `T`.
-/

section TimeModel

/-- Hypotheses of the time model: `p` is the partner involution, `F` marks the right ends of
the flipped chords, and no chord leaves a flipped chord to the right. -/
structure TM (N : ℕ) (p : ℕ → ℕ) (F : ℕ → Prop) : Prop where
  pN : ∀ k < N, p k < N
  pp : ∀ k < N, p (p k) = k
  ne : ∀ k, p k ≠ k
  Fo : ∀ j < N, F j → p j < j
  adm : ∀ j < N, F j → ∀ k, p j < k → k < j → p k < j

/-- Times outside every flipped interval `(p j, j]`. -/
def P0 (N : ℕ) (p : ℕ → ℕ) (F : ℕ → Prop) (k : ℕ) : Prop :=
  k < N ∧ ∀ j < N, F j → ¬ (p j < k ∧ k ≤ j)

/-- The tour of `T` in time coordinates. -/
def fstep (N : ℕ) (p : ℕ → ℕ) (F : ℕ → Prop) [DecidablePred F] (k : ℕ) : ℕ :=
  if k < N then (if F k ∨ F (p k) then p k else k) + 1 else k + 1

/-- The successive times of `L₀`. -/
def tseq (N : ℕ) (p : ℕ → ℕ) (F : ℕ → Prop) [DecidablePred F] (m : ℕ) : ℕ :=
  (fstep N p F)^[m] 0

variable {N : ℕ} {p : ℕ → ℕ} {F : ℕ → Prop} [DecidablePred F]

lemma P0_notF (h : TM N p F) {k : ℕ} (hk : P0 N p F k) : ¬ F k := fun hF =>
  hk.2 k hk.1 hF ⟨h.Fo k hk.1 hF, le_rfl⟩

lemma T1 (h : TM N p F) {k : ℕ} (hk : P0 N p F k) :
    k < fstep N p F k ∧ (P0 N p F (fstep N p F k) ∨ fstep N p F k = N) ∧
      ∀ u, k < u → u < fstep N p F k → ¬ P0 N p F u := by
  have hkN := hk.1
  have hnF := P0_notF h hk
  unfold fstep
  rw [if_pos hkN]
  by_cases hFp : F (p k)
  · have hpk := h.pN k hkN
    have hlt : k < p k := by
      have := h.Fo (p k) hpk hFp
      rw [h.pp k hkN] at this
      exact this
    rw [if_pos (Or.inr hFp)]
    refine ⟨by omega, ?_, ?_⟩
    · by_cases hN : p k + 1 = N
      · exact Or.inr hN
      left
      refine ⟨by omega, fun j hj hFj ⟨h1, h2⟩ => ?_⟩
      rcases lt_trichotomy (p j) k with h3 | h3 | h3
      · exact hk.2 j hj hFj ⟨h3, by omega⟩
      · have : j = p k := by rw [← h3, h.pp j hj]
        omega
      · have hne : p j ≠ p k := fun e => by
          have := h.pp j hj
          rw [e, h.pp k hkN] at this
          subst this
          exact hnF hFj
        have := h.adm (p k) hpk hFp (p j) (by rw [h.pp k hkN]; exact h3) (by omega)
        rw [h.pp j hj] at this
        omega
    · intro u h1 h2 hu
      exact hu.2 (p k) hpk hFp ⟨by rw [h.pp k hkN]; exact h1, by omega⟩
  · rw [if_neg (by tauto)]
    refine ⟨by omega, ?_, fun u h1 h2 => by omega⟩
    by_cases hN : k + 1 = N
    · exact Or.inr hN
    left
    refine ⟨by omega, fun j hj hFj ⟨h1, h2⟩ => ?_⟩
    rcases Nat.lt_or_ge (p j) k with h3 | h3
    · exact hk.2 j hj hFj ⟨h3, by omega⟩
    · have h4 : p j = k := by omega
      apply hFp
      rw [← h4, h.pp j hj]
      exact hFj

lemma P0_zero (hN : 0 < N) : P0 N p F 0 := ⟨hN, fun j _ _ h => by omega⟩

lemma tseq_zero : tseq N p F 0 = 0 := rfl

lemma tseq_succ (m : ℕ) : tseq N p F (m + 1) = fstep N p F (tseq N p F m) := by
  unfold tseq
  rw [Function.iterate_succ_apply']

lemma tseq_P0 (h : TM N p F) (hN : 0 < N) :
    ∀ m, tseq N p F m < N → P0 N p F (tseq N p F m) := by
  intro m
  induction m with
  | zero => intro _; exact P0_zero hN
  | succ m ih =>
    intro hm
    rw [tseq_succ] at hm ⊢
    have hmN : tseq N p F m < N := by
      by_contra hc
      unfold fstep at hm
      rw [if_neg hc] at hm
      omega
    rcases (T1 h (ih hmN)).2.1 with h' | h'
    · exact h'
    · omega

lemma tseq_lt_succ (h : TM N p F) (hN : 0 < N) (m : ℕ) :
    tseq N p F m < tseq N p F (m + 1) := by
  rw [tseq_succ]
  by_cases hm : tseq N p F m < N
  · exact (T1 h (tseq_P0 h hN m hm)).1
  · unfold fstep; rw [if_neg hm]; omega

lemma tseq_strictMono (h : TM N p F) (hN : 0 < N) : StrictMono (tseq N p F) :=
  strictMono_nat_of_lt_succ (tseq_lt_succ h hN)

lemma tseq_surj (h : TM N p F) (hN : 0 < N) {k : ℕ} (hk : P0 N p F k) :
    ∃ m, tseq N p F m = k := by
  classical
  have hex : ∃ m, k ≤ tseq N p F m := ⟨k, (tseq_strictMono h hN).id_le k⟩
  obtain ⟨m₁, hm₁⟩ := hex
  induction m₁ with
  | zero =>
    exact ⟨0, by rw [tseq_zero] at hm₁ ⊢; omega⟩
  | succ m ih =>
    by_cases hle : k ≤ tseq N p F m
    · exact ih hle
    · have hlt : tseq N p F m < k := by omega
      have hmN : tseq N p F m < N := by have := hk.1; omega
      have hT := T1 h (tseq_P0 h hN m hmN)
      rw [tseq_succ] at hm₁
      refine ⟨m + 1, ?_⟩
      rw [tseq_succ]
      by_contra hne
      exact hT.2.2 k hlt (by omega) hk

/-- `fstep` from a time of `L₀` jumps to the next time of `L₀`. -/
lemma fstep_next (h : TM N p F) {k v : ℕ} (hk : P0 N p F k) (hv : P0 N p F v) (hkv : k < v) :
    fstep N p F k ≤ v := by
  by_contra hc
  exact (T1 h hk).2.2 v hkv (by omega) hv

end TimeModel

/-- The cycle of the tour of `T` through `r`. -/
def inL0 {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (T : Finset D) (r x : D) :
    Prop :=
  EqvGen (fun a b => M.tour T a = b) r x

open Classical in
/-- The first time the tour of `T` reaches `x` from `r` (junk `0`). -/
noncomputable def distL {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (T : Finset D)
    (r x : D) : ℕ :=
  if h : ∃ m, (M.tour T)^[m] r = x then Nat.find h else 0

/-- The last dart of `L₀(T)` (in tour order from `r`) whose edge leaves `L₀(T)`. -/
def IsLast {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (T : Finset D) (r x : D) :
    Prop :=
  inL0 M T r x ∧ ¬ inL0 M T r (M.α x) ∧
    ∀ y, inL0 M T r y → ¬ inL0 M T r (M.α y) → distL M T r y ≤ distL M T r x

section LastDart

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)

lemma distL_spec (hinv : ∀ d, M.α (M.α d) = d) (T : Finset D) (hT : M.EdgeClosed T) (r x : D)
    (hx : inL0 M T r x) : (M.tour T)^[distL M T r x] r = x := by
  classical
  have hex : ∃ m, (M.tour T)^[m] r = x := perm_reach (tourPerm M hinv T hT) hx
  unfold distL
  rw [dif_pos hex]
  exact Nat.find_spec hex

lemma distL_eq (T : Finset D) (r x : D) (m : ℕ) (hm : (M.tour T)^[m] r = x)
    (hmin : ∀ m' < m, (M.tour T)^[m'] r ≠ x) : distL M T r x = m := by
  classical
  have hex : ∃ m, (M.tour T)^[m] r = x := ⟨m, hm⟩
  unfold distL
  rw [dif_pos hex, Nat.find_eq_iff]
  exact ⟨hm, fun n hn => hmin n hn⟩

lemma isLast_unique (hinv : ∀ d, M.α (M.α d) = d) (T : Finset D) (hT : M.EdgeClosed T) (r x x' : D)
    (hx : IsLast M T r x) (hx' : IsLast M T r x') : x = x' := by
  have h1 := hx.2.2 x' hx'.1 hx'.2.1
  have h2 := hx'.2.2 x hx.1 hx.2.1
  rw [← distL_spec M hinv T hT r x hx.1, ← distL_spec M hinv T hT r x' hx'.1,
    le_antisymm h2 h1]

end LastDart

section EncTime

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (hM : M.IsPlanar) (r : D)
  (Tt : Finset D) (hTt : M.IsSpanningTree Tt) (w : List Sym) (hred : reduce w = Reduced.empty)
  (hmw : M.mullinWord r Tt = resolveWord w)
include hM hTt hred hmw

lemma enc_TM : TM (Fintype.card D) (pt M Tt r) (fun k => w[k]? = some Sym.flex) where
  pN k _ := pt_lt M hM Tt hTt r k
  pp k hk := pt_pt M hM Tt hTt r hk
  ne k := partner_ne (tour_seqFacts M hM Tt hTt r)
  Fo j hj hF := stat_wF M hM r Tt hTt w hred hmw j hj hF
  adm j hj hF k h1 h2 := by
    rcases Nat.lt_or_gt_of_ne (partner_ne (tour_seqFacts M hM Tt hTt r) (i := k)) with h | h
    · have : pt M Tt r k < k := h
      omega
    · exact stat_Fnc M hM r Tt hTt w hred hmw j hj hF k h1 h2 h

variable (T : Finset D) (hT : M.EdgeClosed T)
  (hTT : ∀ d, d ∈ T ↔ ¬ (d ∈ Tt ↔ M.flippedAt r Tt w d))

include hTT in
lemma enc_tour (k : ℕ) (hk : k < Fintype.card D) :
    M.tour T ((M.tour Tt)^[k] r) =
      (M.tour Tt)^[fstep (Fintype.card D) (pt M Tt r) (fun k => w[k]? = some Sym.flex) k] r := by
  have hS := tour_seqFacts M hM Tt hTt r
  have hinv := hM.2.1
  have hfl := stat_flipped M hM r Tt hTt w hred hmw k hk
  have hps : M.α ((M.tour Tt)^[k] r) = (M.tour Tt)^[pt M Tt r k] r := (partner_spec hS k).2.symm
  have hstep : ∀ m, M.tour Tt ((M.tour Tt)^[m] r) = (M.tour Tt)^[m + 1] r := fun m => by
    rw [Function.iterate_succ_apply']
  unfold fstep
  rw [if_pos hk, tour_flip M hinv T Tt hTt.1]
  beta_reduce
  by_cases hF : w[k]? = some Sym.flex ∨ w[pt M Tt r k]? = some Sym.flex
  · rw [if_pos hF]
    have hf := hfl.2 hF
    have hmT : (M.tour Tt)^[k] r ∈ T ↔ ¬ (M.tour Tt)^[k] r ∈ Tt := by rw [hTT]; tauto
    by_cases h : (M.tour Tt)^[k] r ∈ Tt
    · rw [if_pos h, if_neg (fun h' => hmT.1 h' h), hps, hstep]
    · rw [if_neg h, if_pos (hmT.2 h), hps, hstep]
  · rw [if_neg hF]
    have hf : ¬ M.flippedAt r Tt w ((M.tour Tt)^[k] r) := fun h => hF (hfl.1 h)
    have hmT : (M.tour Tt)^[k] r ∈ T ↔ (M.tour Tt)^[k] r ∈ Tt := by rw [hTT]; tauto
    by_cases h : (M.tour Tt)^[k] r ∈ Tt
    · rw [if_pos h, if_pos (hmT.2 h), hstep]
    · rw [if_neg h, if_neg (fun h' => h (hmT.1 h')), hstep]

include hTT in
lemma enc_iter (m : ℕ)
    (hm : tseq (Fintype.card D) (pt M Tt r) (fun k => w[k]? = some Sym.flex) m < Fintype.card D) :
    (M.tour T)^[m] r =
      (M.tour Tt)^[tseq (Fintype.card D) (pt M Tt r) (fun k => w[k]? = some Sym.flex) m] r := by
  have hN : 0 < Fintype.card D := Fintype.card_pos_iff.2 ⟨r⟩
  have h := enc_TM M hM r Tt hTt w hred hmw
  induction m with
  | zero => rfl
  | succ m ih =>
    have hlt := tseq_lt_succ h hN m
    rw [Function.iterate_succ_apply', ih (by omega),
      enc_tour M hM r Tt hTt w hred hmw T hTT _ (by omega), tseq_succ]

include hT hTT in
lemma enc_inL0 (x : D) : inL0 M T r x ↔
    ∃ k, P0 (Fintype.card D) (pt M Tt r) (fun k => w[k]? = some Sym.flex) k ∧
      (M.tour Tt)^[k] r = x := by
  have hN : 0 < Fintype.card D := Fintype.card_pos_iff.2 ⟨r⟩
  have h := enc_TM M hM r Tt hTt w hred hmw
  have hS := tour_seqFacts M hM Tt hTt r
  constructor
  · intro hx
    have hcoe : ⇑(tourPerm M hM.2.1 T hT) = M.tour T := funext (tourPerm_apply M hM.2.1 T hT)
    obtain ⟨n, hn⟩ := perm_reach (tourPerm M hM.2.1 T hT) hx
    rw [hcoe] at hn
    subst hn
    clear hx
    induction n with
    | zero => exact ⟨0, P0_zero hN, rfl⟩
    | succ n ih =>
      obtain ⟨k, hk, hkx⟩ := ih
      rw [Function.iterate_succ_apply', ← hkx, enc_tour M hM r Tt hTt w hred hmw T hTT k hk.1]
      rcases (T1 h hk).2.1 with h' | h'
      · exact ⟨_, h', rfl⟩
      · refine ⟨0, P0_zero hN, ?_⟩
        rw [h']
        have := hS.per 0
        rw [zero_add] at this
        exact this.symm
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨m, hm⟩ := tseq_surj h hN hk
    have := iter_rel (M.tour T) r m
    rw [enc_iter M hM r Tt hTt w hred hmw T hTT m (by rw [hm]; exact hk.1), hm] at this
    exact this

include hTT in
lemma enc_dist (m : ℕ)
    (hm : tseq (Fintype.card D) (pt M Tt r) (fun k => w[k]? = some Sym.flex) m < Fintype.card D) :
    distL M T r ((M.tour Tt)^[tseq (Fintype.card D) (pt M Tt r)
      (fun k => w[k]? = some Sym.flex) m] r) = m := by
  have hN : 0 < Fintype.card D := Fintype.card_pos_iff.2 ⟨r⟩
  have h := enc_TM M hM r Tt hTt w hred hmw
  have hS := tour_seqFacts M hM Tt hTt r
  have hmono := tseq_strictMono h hN
  apply distL_eq M T r _ m (enc_iter M hM r Tt hTt w hred hmw T hTT m hm)
  intro m' hm' heq
  have hlt := hmono hm'
  rw [enc_iter M hM r Tt hTt w hred hmw T hTT m' (by omega)] at heq
  have := hS.inj _ _ (by omega) hm heq
  omega

include hTT in
lemma enc_dist_mono (k k' : ℕ) (hk : P0 (Fintype.card D) (pt M Tt r) (fun k => w[k]? = some Sym.flex) k)
    (hk' : P0 (Fintype.card D) (pt M Tt r) (fun k => w[k]? = some Sym.flex) k') (hlt : k < k') :
    distL M T r ((M.tour Tt)^[k] r) < distL M T r ((M.tour Tt)^[k'] r) := by
  have hN : 0 < Fintype.card D := Fintype.card_pos_iff.2 ⟨r⟩
  have h := enc_TM M hM r Tt hTt w hred hmw
  obtain ⟨m, rfl⟩ := tseq_surj h hN hk
  obtain ⟨m', rfl⟩ := tseq_surj h hN hk'
  rw [enc_dist M hM r Tt hTt w hred hmw T hTT m hk.1,
    enc_dist M hM r Tt hTt w hred hmw T hTT m' hk'.1]
  exact (tseq_strictMono h hN).lt_iff_lt.1 hlt

include hT hTT in
/-- The partner of the last `F` is the last dart of `T`. -/
lemma enc_lastF (j : ℕ) (hjN : j < Fintype.card D) (hjF : w[j]? = some Sym.flex)
    (hmax : ∀ j' < Fintype.card D, w[j']? = some Sym.flex → j' ≤ j) :
    IsLast M T r ((M.tour Tt)^[pt M Tt r j] r) := by
  have h := enc_TM M hM r Tt hTt w hred hmw
  have hS := tour_seqFacts M hM Tt hTt r
  set N := Fintype.card D
  set i := pt M Tt r j with hidef
  have hij : i < j := h.Fo j hjN hjF
  have hiN : i < N := by omega
  have hpi : pt M Tt r i = j := h.pp j hjN
  have hP0i : P0 N (pt M Tt r) (fun k => w[k]? = some Sym.flex) i := by
    refine ⟨hiN, fun j' hj' hF' ⟨h1, h2⟩ => ?_⟩
    have hj'j := hmax j' hj' hF'
    have hne : j' ≠ j := by rintro rfl; omega
    have hne2 : i ≠ j' := by
      rintro rfl
      have := h.Fo i hiN hF'
      omega
    have := h.adm j' hj' hF' i h1 (by omega)
    omega
  have hα : M.α ((M.tour Tt)^[i] r) = (M.tour Tt)^[j] r := by
    rw [← (partner_spec hS i).2]
    change (M.tour Tt)^[pt M Tt r i] r = _
    rw [hpi]
  refine ⟨(enc_inL0 M hM r Tt hTt w hred hmw T hT hTT _).2 ⟨i, hP0i, rfl⟩, ?_, ?_⟩
  · rw [hα, enc_inL0 M hM r Tt hTt w hred hmw T hT hTT]
    rintro ⟨k, hk, hkj⟩
    have := hS.inj _ _ hk.1 hjN hkj
    subst this
    exact hk.2 k hjN hjF ⟨hij, le_rfl⟩
  · intro y hy hny
    obtain ⟨k, hk, rfl⟩ := (enc_inL0 M hM r Tt hTt w hred hmw T hT hTT _).1 hy
    have hnpk : ¬ P0 N (pt M Tt r) (fun k => w[k]? = some Sym.flex) (pt M Tt r k) := by
      intro hp
      apply hny
      rw [enc_inL0 M hM r Tt hTt w hred hmw T hT hTT]
      exact ⟨_, hp, (partner_spec hS k).2⟩
    rcases Nat.lt_trichotomy k i with hki | hki | hki
    · exact (enc_dist_mono M hM r Tt hTt w hred hmw T hTT k i hk hP0i hki).le
    · rw [hki]
    · exfalso
      have hkj : j < k := by
        rcases Nat.lt_trichotomy k j with h1 | h1 | h1
        · exact absurd ⟨hki, h1.le⟩ (hk.2 j hjN hjF)
        · subst h1; exact absurd ⟨hij, le_rfl⟩ (hk.2 k hjN hjF)
        · exact h1
      simp only [P0, not_and, not_forall] at hnpk
      obtain ⟨j'', hj'', hF'', h1, h2⟩ := hnpk (pt_lt M hM Tt hTt r k)
      have hj''j := hmax j'' hj'' hF''
      have hne : pt M Tt r k ≠ j'' := by
        intro e
        have := h.Fo j'' hj'' hF''
        rw [← e, pt_pt M hM Tt hTt r hk.1] at this
        omega
      have := h.adm j'' hj'' hF'' (pt M Tt r k) h1 (by omega)
      rw [pt_pt M hM Tt hTt r hk.1] at this
      omega

end EncTime

/-! ### Changing one `F` -/

lemma insertF_sim (v w : List Sym) (j : ℕ) (b : Burger) (hlen : w.length = v.length)
    (hagree : ∀ t, t ≠ j → w[t]? = v[t]?) (hwj : w[j]? = some .flex)
    (hvj : v[j]? = some (.order b))
    (htop : ∃ l1 i, (matchRun (v.take j)).stack = l1 ++ [(i, b)]) :
    ∀ t, t ≤ v.length → matchRun (w.take t) = matchRun (v.take t) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    obtain ⟨x, hx⟩ : ∃ x, v[t]? = some x := ⟨v[t], List.getElem?_eq_getElem (by omega)⟩
    by_cases htj : t = j
    · subst htj
      rw [List.take_succ, List.take_succ (l := v), hwj, hvj, Option.toList_some,
        Option.toList_some, matchRun_snoc, matchRun_snoc, ih', List.length_take,
        List.length_take, min_eq_left (by omega), min_eq_left (by omega)]
      obtain ⟨l1, i, hst⟩ := htop
      show (matchRun (v.take t)).fill t .flex = (matchRun (v.take t)).fill t (.ord b)
      unfold MState.fill
      rw [hst, extractLast_concat, extractLast_concat]
      simp [Demand.fills, flex_fills]
    · rw [List.take_succ, List.take_succ (l := v), hagree t htj, hx, Option.toList_some,
        matchRun_snoc, matchRun_snoc, ih', List.length_take, List.length_take,
        min_eq_left (by omega), min_eq_left (by omega)]

lemma find_of_mem (w : List Sym) {i t : ℕ} (hmem : (i, t) ∈ (matchRun w).pairs) :
    (matchRun w).pairs.find? (fun pr => pr.2 == t) = some (i, t) := by
  have Ifin := winv w w.length le_rfl
  rw [List.take_length] at Ifin
  rcases hf : (matchRun w).pairs.find? (fun pr => pr.2 == t) with _ | pr
  · rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf _ hmem)
  · have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [beq_iff_eq] at h1
    have h2' : (pr.1, t) ∈ (matchRun w).pairs := by rw [← h1]; exact h2
    have h3 := Ifin.uR _ _ _ h2' hmem
    rw [hf]
    exact congrArg some (Prod.ext h3 h1)

lemma resolve_insertF (v w : List Sym) (j i : ℕ) (b : Burger) (hlen : w.length = v.length)
    (hagree : ∀ t, t ≠ j → w[t]? = v[t]?) (hwj : w[j]? = some .flex)
    (hvj : v[j]? = some (.order b)) (hm : matchRun w = matchRun v)
    (hredv : reduce v = Reduced.empty)
    (hfind : (matchRun v).pairs.find? (fun pr => pr.2 == j) = some (i, j))
    (hvi : v[i]? = some (.burger b)) (hij : i ≠ j) : resolveWord w = resolveWord v := by
  apply List.ext_getElem?
  intro t
  by_cases htj : t = j
  · subst htj
    rw [resolve_get_flex w t i b hwj (by rw [hm]; exact hfind) (by rw [hagree i hij]; exact hvi),
      resolve_get_ne v t _ hvj (by simp)]
  · rcases hx : v[t]? with _ | x
    · have h1 : v.length ≤ t := List.getElem?_eq_none_iff.1 hx
      rw [List.getElem?_eq_none_iff.2 (by rw [resolve_length]; omega),
        List.getElem?_eq_none_iff.2 (by rw [resolve_length]; omega)]
    · have htl : t < v.length := (List.getElem?_eq_some_iff.1 hx).1
      by_cases hxf : x = .flex
      · subst hxf
        obtain ⟨i', b', -, -, -, hi', hfind'⟩ := flex_step v hredv t htl hx
        have hi'j : i' ≠ j := fun e => by rw [e, hvj] at hi'; simp at hi'
        rw [resolve_get_flex v t i' b' hx hfind' hi',
          resolve_get_flex w t i' b' (by rw [hagree t htj]; exact hx) (by rw [hm]; exact hfind')
            (by rw [hagree i' hi'j]; exact hi')]
      · rw [resolve_get_ne v t x hx hxf,
          resolve_get_ne w t x (by rw [hagree t htj]; exact hx) hxf]

lemma flippedAt_alpha {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hinv : ∀ d, M.α (M.α d) = d) (r : D) (Tt : Finset D) (w : List Sym) (d : D) :
    M.flippedAt r Tt w (M.α d) ↔ M.flippedAt r Tt w d := by
  unfold flippedAt
  constructor
  · rintro ⟨j, hj, hjf, hd | hd⟩
    · exact ⟨j, hj, hjf, Or.inr (by rw [← hd, hinv])⟩
    · exact ⟨j, hj, hjf, Or.inl (by rw [← hinv d, hd, hinv])⟩
  · rintro ⟨j, hj, hjf, hd | hd⟩
    · exact ⟨j, hj, hjf, Or.inr (by rw [hd])⟩
    · exact ⟨j, hj, hjf, Or.inl (by rw [hd, hinv])⟩

lemma encodes_ec {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (hM : M.IsPlanar)
    (r : D) (T Tt : Finset D) (w : List Sym) (h : M.EncodesVia r T Tt w) : M.EdgeClosed T := by
  obtain ⟨-, hTt, -, hTT⟩ := h
  have hinv := hM.2.1
  intro d hd
  have hTα : M.α d ∈ Tt ↔ d ∈ Tt :=
    ⟨fun h => by simpa [hinv] using hTt.1 _ h, fun h => hTt.1 _ h⟩
  rw [hTT] at hd ⊢
  rw [hTα, flippedAt_alpha M hinv]
  exact hd

/-- A tree-rooted map is determined by its Mullin word, inside a fixed rooted map. -/
lemma mullin_rigid {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (hM : M.IsPlanar)
    (r : D) (Tt Tt' : Finset D) (hTt : M.IsSpanningTree Tt) (hTt' : M.IsSpanningTree Tt')
    (h : M.mullinWord r Tt = M.mullinWord r Tt') : Tt = Tt' := by
  obtain ⟨e, hσ, hα, hdd, hmem⟩ := mullin_iso M M hM hM r r Tt Tt' hTt hTt' h
  have he0 : e r = r := hdd 0
  have hall := (card_quot_eq_one_iff.1 hM.2.2.1).2
  have hfix : ∀ x, e x = x := by
    intro x
    refine (eqvGen_invariant (fun x => e x = x) ?_ (hall r x)).1 he0
    rintro a b (rfl | rfl)
    · constructor
      · intro h; rw [hσ, h]
      · intro h; rw [hσ] at h; exact M.σ.injective h
    · constructor
      · intro h; rw [hα, h]
      · intro h; rw [hα] at h; exact M.α.injective h
  ext d
  rw [hmem d, hfix d]

lemma tour_flipEdge {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hfp : ∀ d, M.α d ≠ d) (hinv : ∀ d, M.α (M.α d) = d) (T₁ T₂ : Finset D)
    (hT₁ : M.EdgeClosed T₁) (x : D)
    (hm : ∀ d, d ∈ T₂ ↔ (d ∈ T₁ ↔ ¬ (d = x ∨ d = M.α x))) (d : D) :
    M.tour T₂ d = M.tour T₁ (swap x (M.α x) d) := by
  have hαx : M.α x ∈ T₁ ↔ x ∈ T₁ :=
    ⟨fun h => by simpa [hinv] using hT₁ _ h, hT₁ x⟩
  have hm1 : x ∈ T₂ ↔ ¬ x ∈ T₁ := by rw [hm]; simp
  have hm2 : M.α x ∈ T₂ ↔ ¬ x ∈ T₁ := by rw [hm, hαx]; simp
  unfold tour
  by_cases h1 : d = x
  · subst h1
    rw [swap_apply_left]
    by_cases hx : d ∈ T₁
    · rw [if_neg (fun h => hm1.1 h hx), if_pos (hαx.2 hx), hinv]
    · rw [if_pos (hm1.2 hx), if_neg (fun h => hx (hαx.1 h))]
  by_cases h2 : d = M.α x
  · subst h2
    rw [swap_apply_right]
    by_cases hx : x ∈ T₁
    · rw [if_neg (fun h => hm2.1 h hx), if_pos hx]
    · rw [if_pos (hm2.2 hx), if_neg hx, hinv]
  · rw [swap_apply_of_ne_of_ne h1 h2]
    have : d ∈ T₂ ↔ d ∈ T₁ := by rw [hm]; tauto
    by_cases hd : d ∈ T₁
    · rw [if_pos (this.2 hd), if_pos hd]
    · rw [if_neg (fun h => hd (this.1 h)), if_neg hd]

lemma perm_merge_le {A : Type*} [Fintype A] [DecidableEq A] (π : Perm A) (a b : A)
    (hnr : ¬ EqvGen (fun x y => π x = y) a b) :
    Nat.card (Quot fun x y => (π * swap a b) x = y) + 1 ≤ Nat.card (Quot fun x y => π x = y) := by
  have hm := merge_cycles π a b hnr
  rw [← card_addP hnr]
  refine Nat.add_le_add_right (card_quot_le ?_) 1
  rintro x y (rfl | ⟨rfl, rfl⟩)
  · by_cases h1 : x = a
    · subst h1
      have : π x = (π * swap x b) b := by simp [Perm.mul_apply, swap_apply_right]
      rw [this]
      exact EqvGen.trans _ _ _ hm (EqvGen.rel _ _ rfl)
    by_cases h2 : x = b
    · subst h2
      have : π x = (π * swap a x) a := by simp [Perm.mul_apply, swap_apply_left]
      rw [this]
      exact EqvGen.trans _ _ _ (EqvGen.symm _ _ hm) (EqvGen.rel _ _ rfl)
    · have : π x = (π * swap a b) x := by
        simp [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
      rw [this]
      exact EqvGen.rel _ _ rfl
  · exact hm

/-! ### Uniqueness -/

/-- Turning the last `F` back into its order encodes `T` with the edge of the last dart switched. -/
lemma enc_remove {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (hM : M.IsPlanar)
    (r : D) (Tt : Finset D) (hTt : M.IsSpanningTree Tt) (w : List Sym)
    (hred : reduce w = Reduced.empty) (hmw : M.mullinWord r Tt = resolveWord w) (T : Finset D)
    (hTT : ∀ d, d ∈ T ↔ ¬ (d ∈ Tt ↔ M.flippedAt r Tt w d))
    (j : ℕ) (hjN : j < Fintype.card D) (hjF : w[j]? = some Sym.flex) :
    ∃ (w₀ : List Sym) (T₀ : Finset D), M.EncodesVia r T₀ Tt w₀ ∧
      (∀ d, d ∈ T₀ ↔ (d ∈ T ↔ ¬ (d = (M.tour Tt)^[pt M Tt r j] r ∨
        d = M.α ((M.tour Tt)^[pt M Tt r j] r)))) ∧
      w₀.count .flex + 1 = w.count .flex ∧ w = w₀.set j .flex := by
  classical
  have hS := tour_seqFacts M hM Tt hTt r
  have hinv := hM.2.1
  have hlen := stat_len M hM r Tt hTt w hred hmw
  set i := pt M Tt r j with hidef
  have hij : i < j := stat_wF M hM r Tt hTt w hred hmw j hjN hjF
  have hpi : pt M Tt r i = j := pt_pt M hM Tt hTt r hjN
  set b := tyAt M Tt r j with hbdef
  set w₀ := w.set j (.order b) with hw₀def
  have hw₀len : w₀.length = w.length := List.length_set
  have hagree : ∀ t, t ≠ j → w[t]? = w₀[t]? := fun t ht => (List.getElem?_set_ne (Ne.symm ht)).symm
  have hw₀j : w₀[j]? = some (.order b) := List.getElem?_set_self (by omega)
  obtain ⟨j', b', l1, hst, -, hj', hfind⟩ := flex_step w hred j (by omega) hjF
  have hmem : (j', j) ∈ (matchRun w).pairs := List.mem_of_find?_eq_some hfind
  have hj'i : j' = i := by
    have := (stat_pairs M hM r Tt hTt w hred hmw j' j).1 hmem
    have h1 : j' < Fintype.card D := by omega
    calc j' = pt M Tt r (pt M Tt r j') := (pt_pt M hM Tt hTt r h1).symm
      _ = i := by rw [this.2.2]
  rw [hj'i] at hj' hmem hst
  have hb' : b' = b := by
    have := ((stat_wb M hM r Tt hTt w hred hmw _ (by omega) b').1 hj').2
    rw [← this, hbdef, ← tyAt_pt M hM Tt hTt r j]
  rw [hb'] at hj' hst
  have htop : ∃ l1 i', (matchRun (w₀.take j)).stack = l1 ++ [(i', b)] :=
    ⟨l1, i, by rw [hw₀def, List.take_set_of_le le_rfl]; exact hst⟩
  have hsim := insertF_sim w₀ w j b hw₀len.symm hagree hjF hw₀j htop
  have hm : matchRun w = matchRun w₀ := by
    have := hsim w₀.length le_rfl
    rwa [List.take_length, show w₀.length = w.length from hw₀len, List.take_length] at this
  have hred₀ : reduce w₀ = Reduced.empty := by
    rw [← toR_matchRun, ← hm, toR_matchRun, hred]
  have hres : resolveWord w = resolveWord w₀ :=
    resolve_insertF w₀ w j _ b hw₀len.symm hagree hjF hw₀j hm hred₀
      (by rw [← hm]; exact find_of_mem w hmem) (by rw [← hagree _ (by omega)]; exact hj')
      (by omega)
  have hαi : M.α ((M.tour Tt)^[i] r) = (M.tour Tt)^[j] r := by
    rw [← (partner_spec hS i).2]
    change (M.tour Tt)^[pt M Tt r i] r = _
    rw [hpi]
  have hiN : i < Fintype.card D := by omega
  have hedge : ∀ t, t < Fintype.card D → ∀ d, (d = (M.tour Tt)^[t] r ∨ d = M.α ((M.tour Tt)^[t] r)) →
      (d = (M.tour Tt)^[i] r ∨ d = M.α ((M.tour Tt)^[i] r)) → t = i ∨ t = j := by
    intro t ht d h1 h2
    rw [hαi] at h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (hS.inj _ _ ht hiN (h1.symm.trans h2))
    · exact Or.inr (hS.inj _ _ ht hjN (h1.symm.trans h2))
    · right
      have : (M.tour Tt)^[t] r = M.α ((M.tour Tt)^[i] r) := by rw [← hinv ((M.tour Tt)^[t] r), ← h1, h2]
      rw [hαi] at this
      exact hS.inj _ _ ht hjN this
    · left
      have : (M.tour Tt)^[t] r = (M.tour Tt)^[i] r := by
        rw [← hinv ((M.tour Tt)^[t] r), ← h1, h2, ← hαi, hinv]
      exact hS.inj _ _ ht hiN this
  have hFi : ¬ w[i]? = some Sym.flex := by rw [hj']; simp
  have hfl₀ : ∀ d, M.flippedAt r Tt w₀ d ↔ M.flippedAt r Tt w d ∧
      ¬ (d = (M.tour Tt)^[i] r ∨ d = M.α ((M.tour Tt)^[i] r)) := by
    intro d
    unfold flippedAt
    constructor
    · rintro ⟨t, ht, htF, hd⟩
      have htj : t ≠ j := by rintro rfl; rw [hw₀j] at htF; simp at htF
      rw [← hagree t htj] at htF
      refine ⟨⟨t, by omega, htF, hd⟩, fun he => ?_⟩
      rcases hedge t (by omega) d hd he with h | h
      · rw [h] at htF; exact hFi htF
      · exact htj h
    · rintro ⟨⟨t, ht, htF, hd⟩, hne⟩
      have htj : t ≠ j := by
        rintro rfl
        apply hne
        rcases hd with hd | hd
        · right; rw [hd, hαi]
        · left; rw [hd, ← hαi, hinv]
      exact ⟨t, by omega, by rw [← hagree t htj]; exact htF, hd⟩
  have hflE : ∀ d, (d = (M.tour Tt)^[i] r ∨ d = M.α ((M.tour Tt)^[i] r)) →
      M.flippedAt r Tt w d := by
    rintro d (rfl | rfl)
    · exact (stat_flipped M hM r Tt hTt w hred hmw i hiN).2 (Or.inr (by rw [hpi]; exact hjF))
    · rw [flippedAt_alpha M hinv]
      exact (stat_flipped M hM r Tt hTt w hred hmw i hiN).2 (Or.inr (by rw [hpi]; exact hjF))
  refine ⟨w₀, Finset.univ.filter (fun d => ¬ (d ∈ Tt ↔ M.flippedAt r Tt w₀ d)),
    ⟨hred₀, hTt, hmw.trans hres, fun d => by simp⟩, ?_, ?_, ?_⟩
  · intro d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hTT d, hfl₀ d]
    by_cases he : d = (M.tour Tt)^[i] r ∨ d = M.α ((M.tour Tt)^[i] r)
    · have := hflE d he
      tauto
    · tauto
  · rw [count_eq_card, count_eq_card, hw₀len]
    have hset : (Finset.range w.length).filter (fun k => w[k]? = some Sym.flex) =
        insert j ((Finset.range w.length).filter (fun k => w₀[k]? = some Sym.flex)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      by_cases hk : k = j
      · subst hk; exact ⟨fun _ => Or.inl rfl, fun _ => ⟨by omega, hjF⟩⟩
      · rw [hagree k hk]; simp [hk]
    rw [hset, Finset.card_insert_of_notMem (by simp [hw₀j])]
  · apply List.ext_getElem?
    intro t
    by_cases ht : t = j
    · subst ht
      rw [List.getElem?_set_self (by rw [hw₀len]; omega), hjF]
    · rw [List.getElem?_set_ne (Ne.symm ht), hagree t ht]

lemma enc_unique {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (hM : M.IsPlanar)
    (r : D) : ∀ n, ∀ (T Tt Tt' : Finset D) (w w' : List Sym), M.EdgeClosed T →
      M.EncodesVia r T Tt w → M.EncodesVia r T Tt' w' → w.count .flex = n → w = w' := by
  classical
  have hinv := hM.2.1
  intro n
  induction n with
  | zero =>
    intro T Tt Tt' w w' hT h h' hn
    have hs := encodes_statistics M hM r T Tt hT w h
    have hs' := encodes_statistics M hM r T Tt' hT w' h'
    have hn' : w'.count .flex = 0 := by have := hs.2.2.1; have := hs'.2.2.1; omega
    have hF := List.count_eq_zero.1 hn
    have hF' := List.count_eq_zero.1 hn'
    obtain ⟨-, hTt, hmw, hTT⟩ := h
    obtain ⟨-, hTt', hmw', hTT'⟩ := h'
    have hfl : ∀ d, ¬ M.flippedAt r Tt w d := by
      rintro d ⟨j, -, hjf, -⟩; exact hF (List.mem_of_getElem? hjf)
    have hfl' : ∀ d, ¬ M.flippedAt r Tt' w' d := by
      rintro d ⟨j, -, hjf, -⟩; exact hF' (List.mem_of_getElem? hjf)
    have h1 : T = Tt := by ext d; rw [hTT d]; have := hfl d; tauto
    have h2 : T = Tt' := by ext d; rw [hTT' d]; have := hfl' d; tauto
    subst h1
    subst h2
    rw [← resolveWord_of_no_flex w hF, ← hmw, hmw', resolveWord_of_no_flex w' hF']
  | succ n ih =>
    intro T Tt Tt' w w' hT h h' hn
    have hs := encodes_statistics M hM r T Tt hT w h
    have hs' := encodes_statistics M hM r T Tt' hT w' h'
    have hn' : w'.count .flex = n + 1 := by have := hs.2.2.1; have := hs'.2.2.1; omega
    obtain ⟨hred, hTt, hmw, hTT⟩ := h
    obtain ⟨hred', hTt', hmw', hTT'⟩ := h'
    have hlen := stat_len M hM r Tt hTt w hred hmw
    have hlen' := stat_len M hM r Tt' hTt' w' hred' hmw'
    -- the last `F` of each word
    have hne : ((Finset.range (Fintype.card D)).filter (fun k => w[k]? = some Sym.flex)).Nonempty := by
      have : 0 < w.count .flex := by omega
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (List.count_pos_iff.1 this)
      have := (List.getElem?_eq_some_iff.1 hk).1
      exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hk⟩⟩
    have hne' : ((Finset.range (Fintype.card D)).filter
        (fun k => w'[k]? = some Sym.flex)).Nonempty := by
      have : 0 < w'.count .flex := by omega
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (List.count_pos_iff.1 this)
      have := (List.getElem?_eq_some_iff.1 hk).1
      exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hk⟩⟩
    set j := Finset.max' _ hne
    set j' := Finset.max' _ hne'
    have hj := Finset.mem_filter.1 (Finset.max'_mem _ hne)
    have hj' := Finset.mem_filter.1 (Finset.max'_mem _ hne')
    rw [Finset.mem_range] at hj hj'
    have hmax : ∀ k < Fintype.card D, w[k]? = some Sym.flex → k ≤ j := fun k hk hkF =>
      Finset.le_max' _ k (Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hkF⟩)
    have hmax' : ∀ k < Fintype.card D, w'[k]? = some Sym.flex → k ≤ j' := fun k hk hkF =>
      Finset.le_max' _ k (Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hkF⟩)
    have hL := enc_lastF M hM r Tt hTt w hred hmw T hT hTT j hj.1 hj.2 hmax
    have hL' := enc_lastF M hM r Tt' hTt' w' hred' hmw' T hT hTT' j' hj'.1 hj'.2 hmax'
    have hx := isLast_unique M hinv T hT r _ _ hL hL'
    obtain ⟨w₀, T₀, hv₀, hT₀m, hc₀, hw⟩ :=
      enc_remove M hM r Tt hTt w hred hmw T hTT j hj.1 hj.2
    obtain ⟨w₀', T₀', hv₀', hT₀m', hc₀', hw'⟩ :=
      enc_remove M hM r Tt' hTt' w' hred' hmw' T hTT' j' hj'.1 hj'.2
    have hTeq : T₀' = T₀ := by
      ext d; rw [hT₀m, hT₀m', hx]
    rw [hTeq] at hv₀'
    have hw₀ := ih T₀ Tt Tt' w₀ w₀' (encodes_ec M hM r T₀ Tt w₀ hv₀) hv₀ hv₀' (by omega)
    have hTteq : Tt = Tt' :=
      mullin_rigid M hM r Tt Tt' hTt hTt' (by rw [hv₀.2.2.1, hv₀'.2.2.1, hw₀])
    subst hTteq
    have hS := tour_seqFacts M hM Tt hTt r
    have hpp : pt M Tt r j = pt M Tt r j' :=
      hS.inj _ _ (pt_lt M hM Tt hTt r j) (pt_lt M hM Tt hTt r j') hx
    have hjj : j = j' :=
      calc j = pt M Tt r (pt M Tt r j) := (pt_pt M hM Tt hTt r hj.1).symm
        _ = pt M Tt r (pt M Tt r j') := by rw [hpp]
        _ = j' := pt_pt M hM Tt hTt r hj'.1
    rw [hw, hw', hw₀, hjj]

/-! ### Existence -/

lemma distL_le {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (T : Finset D) (r x : D)
    (m : ℕ) (hm : (M.tour T)^[m] r = x) : distL M T r x ≤ m := by
  classical
  have hex : ∃ m, (M.tour T)^[m] r = x := ⟨m, hm⟩
  unfold distL
  rw [dif_pos hex]
  exact Nat.find_min' hex hm

/-- Inserting an `F` at the edge of the last dart. -/
lemma enc_insert {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (hM : M.IsPlanar)
    (r : D) (T : Finset D) (hT : M.EdgeClosed T) (x : D) (hx : IsLast M T r x) (T' : Finset D)
    (hT'm : ∀ d, d ∈ T' ↔ (d ∈ T ↔ ¬ (d = x ∨ d = M.α x))) (Tt : Finset D) (w' : List Sym)
    (hv : M.EncodesVia r T' Tt w') : ∃ w, M.EncodesVia r T Tt w := by
  classical
  have hT' : M.EdgeClosed T' := encodes_ec M hM r T' Tt w' hv
  obtain ⟨hred', hTt, hmw', hTT'⟩ := hv
  have hinv := hM.2.1
  have hfp := hM.1
  have hS := tour_seqFacts M hM Tt hTt r
  have h := enc_TM M hM r Tt hTt w' hred' hmw'
  set N := Fintype.card D with hNdef
  have hN : 0 < N := Fintype.card_pos_iff.2 ⟨r⟩
  set F' : ℕ → Prop := fun k => w'[k]? = some Sym.flex with hF'def
  have hlen := stat_len M hM r Tt hTt w' hred' hmw'
  have hmono := tseq_strictMono h hN
  have hinL0' := enc_inL0 M hM r Tt hTt w' hred' hmw' T' hT' hTT'
  have htour' := enc_tour M hM r Tt hTt w' hred' hmw' T' hTT'
  have htT : ∀ d, M.tour T d = M.tour T' (swap x (M.α x) d) :=
    tour_flipEdge M hfp hinv T' T hT' x (fun d => by rw [hT'm]; tauto)
  have htT' : ∀ d, M.tour T' d = M.tour T (swap x (M.α x) d) :=
    tour_flipEdge M hfp hinv T T' hT x hT'm
  have hxne : x ≠ M.α x := fun e => hfp x e.symm
  -- `x` and `α x` lie on `L₀(T')`
  have hnr : ¬ EqvGen (fun a b => M.tour T a = b) x (M.α x) := fun hr =>
    hx.2.1 (EqvGen.trans _ _ _ hx.1 hr)
  have hmerge : EqvGen (fun a b => M.tour T' a = b) x (M.α x) := by
    have := merge_cycles (tourPerm M hinv T hT) x (M.α x) hnr
    refine eqvGen_of_imp (fun a b hab => EqvGen.rel _ _ ?_) this
    rw [htT', ← hab]
    rfl
  have hsub : ∀ a b, M.tour T a = b → EqvGen (fun a b => M.tour T' a = b) a b := by
    rintro a _ rfl
    rw [htT]
    by_cases h1 : a = x
    · subst h1
      rw [swap_apply_left]
      exact EqvGen.trans _ _ _ hmerge (EqvGen.rel _ _ rfl)
    by_cases h2 : a = M.α x
    · subst h2
      rw [swap_apply_right]
      exact EqvGen.trans _ _ _ (EqvGen.symm _ _ hmerge) (EqvGen.rel _ _ rfl)
    · rw [swap_apply_of_ne_of_ne h1 h2]
      exact EqvGen.rel _ _ rfl
  have hxL : inL0 M T' r x := eqvGen_of_imp hsub hx.1
  have hαxL : inL0 M T' r (M.α x) := EqvGen.trans _ _ _ hxL hmerge
  obtain ⟨a, haP, hax⟩ := (hinL0' x).1 hxL
  set b := pt M Tt r a with hbdef
  have hbx : (M.tour Tt)^[b] r = M.α x := by rw [← hax]; exact (partner_spec hS a).2
  obtain ⟨b', hbP', hb'x⟩ := (hinL0' _).1 hαxL
  have hbb' : b' = b := hS.inj _ _ hbP'.1 (pt_lt M hM Tt hTt r a) (hb'x.trans hbx.symm)
  rw [hbb'] at hbP'
  have hbP := hbP'
  have haN := haP.1
  have hbN := hbP.1
  have hpb : pt M Tt r b = a := pt_pt M hM Tt hTt r haP.1
  have hab_ne : a ≠ b := fun e => partner_ne hS (i := a) e.symm
  have hnFa := P0_notF h haP
  have hnFb := P0_notF h hbP
  have hddne : ∀ u, u < N → u ≠ a → u ≠ b →
      (M.tour Tt)^[u] r ≠ x ∧ (M.tour Tt)^[u] r ≠ M.α x := by
    intro u hu h1 h2
    exact ⟨fun e => h1 (hS.inj _ _ hu haP.1 (e.trans hax.symm)),
      fun e => h2 (hS.inj _ _ hu hbP.1 (e.trans hbx.symm))⟩
  -- iterates of the tour of `T` before reaching `x` or `α x`
  have hagree : ∀ m, (∀ m' < m, tseq N (pt M Tt r) F' m' < N ∧ tseq N (pt M Tt r) F' m' ≠ a ∧
      tseq N (pt M Tt r) F' m' ≠ b) →
      (M.tour T)^[m] r = (M.tour Tt)^[tseq N (pt M Tt r) F' m] r := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2, h3⟩ := hm m (by omega)
      rw [Function.iterate_succ_apply', ih (fun m' hm' => hm m' (by omega)), htT,
        swap_apply_of_ne_of_ne (hddne _ h1 h2 h3).1 (hddne _ h1 h2 h3).2, htour' _ h1, tseq_succ]
  obtain ⟨ma, hma⟩ := tseq_surj h hN haP
  obtain ⟨mb, hmb⟩ := tseq_surj h hN hbP
  -- `a < b`
  have hab : a < b := by
    rcases Nat.lt_or_gt_of_ne hab_ne with h1 | h1
    · exact h1
    · exfalso
      have hlt : mb < ma := hmono.lt_iff_lt.1 (by rw [hma, hmb]; exact h1)
      have := hagree mb (fun m' hm' => by
        have := hmono hm'
        refine ⟨by omega, by omega, by omega⟩)
      rw [hmb, hbx] at this
      apply hx.2.1
      have h2 := iter_rel (M.tour T) r mb
      rw [this] at h2
      exact h2
  have hmab : ma < mb := hmono.lt_iff_lt.1 (by rw [hma, hmb]; exact hab)
  have hxa : (M.tour T)^[ma] r = x := by
    rw [hagree ma (fun m' hm' => by have := hmono hm'; refine ⟨by omega, by omega, by omega⟩), hma,
      hax]
  -- iterates after jumping from `x` past `α x`
  have hafter : ∀ s, tseq N (pt M Tt r) F' (mb + s) < N →
      (M.tour T)^[ma + 1 + s] r = (M.tour Tt)^[tseq N (pt M Tt r) F' (mb + 1 + s)] r := by
    intro s
    induction s with
    | zero =>
      intro _
      rw [Function.iterate_succ_apply', hxa, htT, swap_apply_left, ← hbx, htour' b hbP.1,
        show mb + 1 + 0 = mb + 1 from rfl, tseq_succ, hmb]
    | succ s ih =>
      intro hs
      have hlt := hmono (show mb + s < mb + (s + 1) by omega)
      have hu : b < tseq N (pt M Tt r) F' (mb + 1 + s) := by
        rw [← hmb]; exact hmono (by omega)
      have huN : tseq N (pt M Tt r) F' (mb + 1 + s) < N := by
        rw [show mb + 1 + s = mb + (s + 1) by omega]; exact hs
      rw [show ma + 1 + (s + 1) = (ma + 1 + s) + 1 by omega, Function.iterate_succ_apply',
        ih (by omega), htT, swap_apply_of_ne_of_ne (hddne _ huN (by omega) (by omega)).1
          (hddne _ huN (by omega) (by omega)).2, htour' _ huN,
        show mb + 1 + (s + 1) = (mb + 1 + s) + 1 by omega, tseq_succ]
  -- `L₀(T)` lies in the times `≤ a` or `> b`
  have hL0sub : ∀ y, inL0 M T r y → ∃ u, P0 N (pt M Tt r) F' u ∧ (u ≤ a ∨ b < u) ∧
      (M.tour Tt)^[u] r = y := by
    intro y hy
    have hcoe : ⇑(tourPerm M hinv T hT) = M.tour T := funext (tourPerm_apply M hinv T hT)
    obtain ⟨n, hn⟩ := perm_reach (tourPerm M hinv T hT) hy
    rw [hcoe] at hn
    subst hn
    clear hy
    induction n with
    | zero => exact ⟨0, P0_zero hN, Or.inl (Nat.zero_le _), rfl⟩
    | succ n ih =>
      obtain ⟨u, hu, hub, hux⟩ := ih
      rw [Function.iterate_succ_apply', ← hux, htT]
      have hzero : (M.tour Tt)^[N] r = (M.tour Tt)^[0] r := by
        have := hS.per 0; rw [zero_add] at this; exact this
      by_cases hua : u = a
      · subst hua
        rw [hax, swap_apply_left, ← hbx, htour' b hbP.1]
        rcases (T1 h hbP).2.1 with h1 | h1
        · exact ⟨_, h1, Or.inr (T1 h hbP).1, rfl⟩
        · exact ⟨0, P0_zero hN, Or.inl (Nat.zero_le _), by rw [h1, hzero]⟩
      · have hub' : u ≠ b := by omega
        rw [swap_apply_of_ne_of_ne (hddne u hu.1 hua hub').1 (hddne u hu.1 hua hub').2,
          htour' u hu.1]
        rcases hub with hub | hub
        · have hle := fstep_next h hu haP (by omega)
          rcases (T1 h hu).2.1 with h1 | h1
          · exact ⟨_, h1, Or.inl hle, rfl⟩
          · exact ⟨0, P0_zero hN, Or.inl (Nat.zero_le _), by rw [h1, hzero]⟩
        · rcases (T1 h hu).2.1 with h1 | h1
          · exact ⟨_, h1, Or.inr (lt_trans hub (T1 h hu).1), rfl⟩
          · exact ⟨0, P0_zero hN, Or.inl (Nat.zero_le _), by rw [h1, hzero]⟩
  -- darts of `L₀(T')` after `b` are on `L₀(T)`, later than `x`
  have hbeyond : ∀ u, P0 N (pt M Tt r) F' u → b < u → inL0 M T r (M.α ((M.tour Tt)^[u] r)) := by
    intro u hu hbu
    by_contra hcon
    obtain ⟨m, hm⟩ := tseq_surj h hN hu
    have hmm : mb < m := hmono.lt_iff_lt.1 (by rw [hmb, hm]; exact hbu)
    set s := m - mb - 1
    have hms : m = mb + 1 + s := by omega
    have huN := hu.1
    have hpre : tseq N (pt M Tt r) F' (mb + s) < N := by
      have := hmono (show mb + s < m by omega); rw [hm] at this; have := hu.1; omega
    have hiter := hafter s hpre
    rw [← hms, hm] at hiter
    have hin : inL0 M T r ((M.tour Tt)^[u] r) := by
      have := iter_rel (M.tour T) r (ma + 1 + s); rw [hiter] at this; exact this
    have hdist : distL M T r ((M.tour Tt)^[u] r) = ma + 1 + s := by
      apply distL_eq M T r _ _ hiter
      intro m' hm' heq
      by_cases hm'a : m' ≤ ma
      · rw [hagree m' (fun m'' hm'' => by
          have := hmono (show m'' < ma by omega)
          refine ⟨by omega, by omega, by omega⟩)] at heq
        have hle : tseq N (pt M Tt r) F' m' ≤ a := by
          rw [← hma]; exact hmono.monotone hm'a
        have := hS.inj _ _ (by omega) hu.1 heq
        omega
      · set s' := m' - ma - 1
        have hpre' : tseq N (pt M Tt r) F' (mb + s') < N := by
          have := hmono (show mb + s' < mb + s by omega); omega
        rw [show m' = ma + 1 + s' by omega, hafter s' hpre'] at heq
        have hlt : tseq N (pt M Tt r) F' (mb + 1 + s') < u := by
          rw [← hm, hms]; exact hmono (by omega)
        have := hS.inj _ _ (by omega) hu.1 heq
        omega
    have := hx.2.2 _ hin hcon
    rw [hdist] at this
    have := distL_le M T r x ma hxa
    omega
  -- admissibility of the chord `(a, b)`
  have hadm : ∀ k, a < k → k < b → pt M Tt r k < b := by
    intro k hak hkb
    by_contra hcon
    have hkN : k < N := by have := hbP.1; omega
    have hpkb : pt M Tt r k ≠ b := fun e => by
      have := pt_pt M hM Tt hTt r hkN; rw [e, hpb] at this; omega
    have hpk : b < pt M Tt r k := by omega
    by_cases hkP : P0 N (pt M Tt r) F' k
    · by_cases hpkP : P0 N (pt M Tt r) F' (pt M Tt r k)
      · have := hbeyond _ hpkP hpk
        rw [← (partner_spec hS _).2] at this
        change inL0 M T r ((M.tour Tt)^[pt M Tt r (pt M Tt r k)] r) at this
        rw [pt_pt M hM Tt hTt r hkN] at this
        obtain ⟨u, hu, hub, hux⟩ := hL0sub _ this
        have := hS.inj _ _ hu.1 hkN hux
        omega
      · -- the outermost flipped chord around `p k`
        have hex : ((Finset.range N).filter (fun j => F' j ∧ pt M Tt r j < pt M Tt r k ∧
            pt M Tt r k ≤ j)).Nonempty := by
          simp only [P0, not_and, not_forall, not_not] at hpkP
          obtain ⟨j'', hj'', hF'', h1, h2⟩ := hpkP (pt_lt M hM Tt hTt r k)
          exact ⟨j'', Finset.mem_filter.2 ⟨Finset.mem_range.2 hj'', hF'', h1, h2⟩⟩
        set j' := Finset.max' _ hex
        have hj' := Finset.mem_filter.1 (Finset.max'_mem _ hex)
        rw [Finset.mem_range] at hj'
        obtain ⟨hj'N, hFj', h1, h2⟩ := hj'
        have hi'P : P0 N (pt M Tt r) F' (pt M Tt r j') := by
          refine ⟨pt_lt M hM Tt hTt r j', ?_⟩
          intro j3 hj3 hF3 hh
          obtain ⟨h3, h4⟩ := hh
          have hne : pt M Tt r j' ≠ j3 := by
            intro e
            have := h.Fo j3 hj3 hF3
            rw [← e, pt_pt M hM Tt hTt r hj'N] at this
            have := h.Fo j' hj'N hFj'
            omega
          have h5 := h.adm j3 hj3 hF3 (pt M Tt r j') h3 (by omega)
          rw [pt_pt M hM Tt hTt r hj'N] at h5
          have : j3 ≤ j' := Finset.le_max' ((Finset.range N).filter (fun j => F' j ∧
            pt M Tt r j < pt M Tt r k ∧ pt M Tt r k ≤ j)) j3
            (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj3, hF3, lt_trans h3 h1, le_trans h2 h5.le⟩)
          omega
        have hki' : k ≤ pt M Tt r j' := by
          by_contra hc
          exact hkP.2 j' hj'N hFj' ⟨by omega, by omega⟩
        rcases Nat.eq_or_lt_of_le hki' with hk | hk
        · -- `k` is the left end: then `b` is inside a flipped interval
          have : pt M Tt r k = j' := by rw [hk, pt_pt M hM Tt hTt r hj'N]
          exact hbP.2 j' hj'N hFj' ⟨by omega, by omega⟩
        · have hi'b : b < pt M Tt r j' := by
            rcases Nat.lt_trichotomy (pt M Tt r j') b with h3 | h3 | h3
            · exact absurd ⟨h3, by omega⟩ (hbP.2 j' hj'N hFj')
            · exfalso
              have := pt_pt M hM Tt hTt r hj'N
              rw [h3, hpb] at this
              omega
            · exact h3
          have := hbeyond _ hi'P hi'b
          rw [← (partner_spec hS _).2] at this
          change inL0 M T r ((M.tour Tt)^[pt M Tt r (pt M Tt r j')] r) at this
          rw [pt_pt M hM Tt hTt r hj'N] at this
          obtain ⟨u, hu, -, hux⟩ := hL0sub _ this
          have := hS.inj _ _ hu.1 hj'N hux
          subst this
          exact P0_notF h hu hFj'
    · simp only [P0, not_and, not_forall, not_not] at hkP
      obtain ⟨j', hj'N, hFj', h1, h2⟩ := hkP hkN
      have h3 : a < pt M Tt r j' := by
        rcases Nat.lt_trichotomy (pt M Tt r j') a with h4 | h4 | h4
        · exact absurd ⟨h4, by omega⟩ (haP.2 j' hj'N hFj')
        · exfalso
          have := pt_pt M hM Tt hTt r hj'N
          rw [h4] at this
          rw [← this] at hFj'
          exact hnFb hFj'
        · exact h4
      have h5 : j' < b := by
        by_contra hc
        exact hbP.2 j' hj'N hFj' ⟨by omega, by omega⟩
      rcases Nat.eq_or_lt_of_le h2 with h6 | h6
      · subst h6; omega
      · have := h.adm j' hj'N hFj' k h1 h6
        omega
  -- the new word
  set c := tyAt M Tt r a with hcdef
  have hw'b : w'[b]? = some (.order c) := by
    have hlt : pt M Tt r b < b := by rw [hpb]; exact hab
    rcases stat_word_order M hM r Tt hTt w' hred' hmw' b hbP.1 hlt with h1 | h1
    · rw [h1, hcdef, ← tyAt_pt M hM Tt hTt r a]
    · exact absurd h1 hnFb
  have hw'a : w'[a]? = some (.burger c) :=
    (stat_wb M hM r Tt hTt w' hred' hmw' a haP.1 c).2 ⟨by rw [← hbdef]; exact hab, rfl⟩
  have htop : ∃ l1 i, (matchRun (w'.take b)).stack = l1 ++ [(i, c)] := by
    have hres_take : (resolveWord w').take b = (List.range b).map (symAt M Tt r) := by
      apply List.ext_getElem?
      intro t
      rw [List.getElem?_take, List.getElem?_map]
      by_cases ht : t < b
      · rw [if_pos ht, stat_res M hM r Tt hTt w' hred' hmw' t (by omega), List.getElem?_range ht]
        rfl
      · rw [if_neg ht, List.getElem?_eq_none_iff.2 (by simp; omega)]
        rfl
    have hst := resolve_sim w' hred' b (by omega)
    obtain ⟨-, hsorted, hmem, -⟩ := mullin_inv M hM r Tt hTt b (by omega)
    rw [← hres_take, hst] at hsorted hmem
    have hac : (a, c) ∈ (matchRun (w'.take b)).stack := by
      rw [hmem]; exact ⟨hab, by rw [← hbdef], rfl⟩
    rcases List.eq_nil_or_concat (matchRun (w'.take b)).stack with h0 | ⟨l', y, hy⟩
    · rw [h0] at hac; simp at hac
    rw [List.concat_eq_append] at hy
    have hyS : y ∈ (matchRun (w'.take b)).stack := by rw [hy]; simp
    obtain ⟨hy1, hy2, hy3⟩ := (hmem y).1 hyS
    have hya : y.1 = a := by
      by_contra hne
      have hacl : (a, c) ∈ l' := by
        rw [hy, List.mem_append, List.mem_singleton] at hac
        rcases hac with h1 | h1
        · exact h1
        · exact absurd (by rw [← h1]) hne
      rw [hy, List.pairwise_append] at hsorted
      have hlt := hsorted.2.2 _ hacl y (List.mem_singleton_self _)
      simp only at hlt
      have hyN : y.1 < N := by omega
      have hne2 : pt M Tt r y.1 ≠ b := by
        intro e
        have := pt_pt M hM Tt hTt r hyN
        rw [e, hpb] at this
        omega
      have := hadm y.1 hlt hy1
      omega
    refine ⟨l', a, ?_⟩
    rw [hy]
    congr
    exact Prod.ext hya (by rw [hy3, hya])
  set w := w'.set b .flex with hwdef
  have hwlen : w.length = w'.length := List.length_set
  have hagree : ∀ t, t ≠ b → w[t]? = w'[t]? := fun t ht => List.getElem?_set_ne (Ne.symm ht)
  have hwb : w[b]? = some .flex := List.getElem?_set_self (by omega)
  have hsim := insertF_sim w' w b c hwlen hagree hwb hw'b htop
  have hm : matchRun w = matchRun w' := by
    have := hsim w'.length le_rfl
    rwa [List.take_length, show w'.length = w.length from hwlen.symm, List.take_length] at this
  have hred : reduce w = Reduced.empty := by
    rw [← toR_matchRun, hm, toR_matchRun, hred']
  have hmemab : (a, b) ∈ (matchRun w').pairs :=
    (stat_pairs M hM r Tt hTt w' hred' hmw' a b).2 ⟨hbN, hab, rfl⟩
  have hres := resolve_insertF w' w b a c hwlen hagree hwb hw'b hm hred'
    (find_of_mem w' hmemab) hw'a hab_ne
  have hfl : ∀ d, M.flippedAt r Tt w d ↔ M.flippedAt r Tt w' d ∨ (d = x ∨ d = M.α x) := by
    intro d
    unfold flippedAt
    constructor
    · rintro ⟨t, ht, htF, hd⟩
      by_cases htb : t = b
      · subst htb
        right
        rcases hd with hd | hd
        · right; rw [hd, hbx]
        · left; rw [hd, hbx, hinv]
      · rw [hagree t htb] at htF
        exact Or.inl ⟨t, by omega, htF, hd⟩
    · rintro (⟨t, ht, htF, hd⟩ | he)
      · have htb : t ≠ b := by rintro rfl; rw [hw'b] at htF; simp at htF
        exact ⟨t, by omega, by rw [hagree t htb]; exact htF, hd⟩
      · refine ⟨b, by omega, hwb, ?_⟩
        rcases he with rfl | rfl
        · right; rw [hbx, hinv]
        · left; rw [hbx]
  have hflx : ¬ M.flippedAt r Tt w' x := by
    rw [← hax, stat_flipped M hM r Tt hTt w' hred' hmw' a haN]
    rintro (h1 | h1)
    · exact hnFa h1
    · exact hnFb h1
  have hflαx : ¬ M.flippedAt r Tt w' (M.α x) := by
    rw [flippedAt_alpha M hinv]; exact hflx
  refine ⟨w, hred, hTt, hmw'.trans hres.symm, fun d => ?_⟩
  rw [hfl d]
  have h1 := hT'm d
  have h2 := hTT' d
  by_cases he : d = x ∨ d = M.α x
  · have hnf : ¬ M.flippedAt r Tt w' d := by
      rcases he with rfl | rfl
      · exact hflx
      · exact hflαx
    have hTt' : d ∈ T' ↔ d ∈ Tt := by
      rw [h2]
      exact ⟨fun h => by
        by_contra hc
        exact h ⟨fun h' => absurd h' hc, fun h' => absurd h' hnf⟩,
        fun h hh => hnf (hh.1 h)⟩
    have hT1 : d ∈ T' ↔ ¬ d ∈ T := by
      rw [h1]
      exact ⟨fun h hd => h.1 hd he, fun h => ⟨fun hd => absurd hd h, fun hn => absurd he hn⟩⟩
    constructor
    · intro hd hh
      exact (hT1.1 (hTt'.2 (hh.2 (Or.inr he)))) hd
    · intro hn
      by_contra hd
      exact hn ⟨fun _ => Or.inr he, fun _ => hTt'.1 (hT1.2 hd)⟩
  · have hor : (M.flippedAt r Tt w' d ∨ (d = x ∨ d = M.α x)) ↔ M.flippedAt r Tt w' d :=
      ⟨fun h => h.resolve_right he, Or.inl⟩
    rw [hor]
    have : d ∈ T ↔ d ∈ T' := by
      rw [h1]
      exact ⟨fun h => ⟨fun _ => he, fun _ => h⟩, fun h => h.2 he⟩
    rw [this, h2]

lemma spanning_of_loops_one {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (T : Finset D) (hT : M.EdgeClosed T) (h : M.numLoops T = 1) :
    M.IsSpanningTree T := by
  obtain ⟨e1, e2⟩ := euler_pair M hM T hT
  have hfp := hM.1
  have hinv := hM.2.1
  have heul := hM.2.2.2
  have hD := card_eq_two_mul_numEdges M hfp hinv
  obtain ⟨⟨d0⟩, -⟩ := card_quot_eq_one_iff.1 hM.2.2.1
  have hsd : (Finset.univ \ T).card + T.card = Fintype.card D := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T), Finset.card_univ]
  have hc : 0 < M.numComponents T := by
    have : Finite (Quot fun d d' : D => M.σ d = d' ∨ (d ∈ T ∧ M.α d = d')) := finite_quot _
    have : Nonempty (Quot fun d d' : D => M.σ d = d' ∨ (d ∈ T ∧ M.α d = d')) := ⟨Quot.mk _ d0⟩
    exact Nat.card_pos
  have hc' : 0 < M.dual.numComponents (Finset.univ \ T) := by
    have : Finite (Quot fun d d' : D => M.dual.σ d = d' ∨ (d ∈ Finset.univ \ T ∧ M.dual.α d = d')) :=
      finite_quot _
    have : Nonempty (Quot fun d d' : D =>
        M.dual.σ d = d' ∨ (d ∈ Finset.univ \ T ∧ M.dual.α d = d')) := ⟨Quot.mk _ d0⟩
    exact Nat.card_pos
  rw [h] at e1 e2
  push_cast at e1 e2
  refine ⟨hT, by omega, by omega⟩

lemma exists_candidate {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (r : D) (T : Finset D) (hT : M.EdgeClosed T) (h : 1 < M.numLoops T) :
    ∃ y, inL0 M T r y ∧ ¬ inL0 M T r (M.α y) := by
  have hinv := hM.2.1
  by_contra hcon
  push Not at hcon
  have hall : ∀ x, inL0 M T r x := by
    intro x
    have hconn := (card_quot_eq_one_iff.1 hM.2.2.1).2 r x
    have hstepT : ∀ z, inL0 M T r z ↔ inL0 M T r (M.tour T z) := fun z =>
      ⟨fun hz => EqvGen.trans _ _ _ hz (EqvGen.rel _ _ rfl),
        fun hz => EqvGen.trans _ _ _ hz (EqvGen.symm _ _ (EqvGen.rel _ _ rfl))⟩
    have hα : ∀ z, inL0 M T r z ↔ inL0 M T r (M.α z) := fun z =>
      ⟨hcon z, fun hz => by have := hcon _ hz; rwa [hinv] at this⟩
    refine (eqvGen_invariant (fun z => inL0 M T r z) ?_ hconn).1 (EqvGen.refl r)
    rintro a b (rfl | rfl)
    · rw [sigma_eq_tour M hinv T hT a, ← hstepT]
      by_cases ha : a ∈ T
      · rw [if_pos ha]; exact hα a
      · rw [if_neg ha]
    · exact hα a
  have : M.numLoops T = 1 := by
    unfold numLoops
    exact card_quot_eq_one_iff.2 ⟨⟨r⟩, fun a b =>
      EqvGen.trans _ _ _ (EqvGen.symm _ _ (hall a)) (hall b)⟩
  omega

lemma enc_exists {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (hM : M.IsPlanar)
    (r : D) : ∀ n, ∀ T : Finset D, M.EdgeClosed T → M.numLoops T = n →
      ∃ w Tt, M.EncodesVia r T Tt w := by
  classical
  have hinv := hM.2.1
  have hfp := hM.1
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hT hn
  have hpos : 0 < M.numLoops T := by
    have : Finite (Quot fun d d' : D => M.tour T d = d') := finite_quot _
    have : Nonempty (Quot fun d d' : D => M.tour T d = d') := ⟨Quot.mk _ r⟩
    exact Nat.card_pos
  by_cases h1 : M.numLoops T = 1
  · obtain ⟨Tt, hv⟩ := encodes_spanningTree M hM r T (spanning_of_loops_one M hM T hT h1)
    exact ⟨_, Tt, hv⟩
  have hgt : 1 < M.numLoops T := by omega
  have hne : (Finset.univ.filter (fun y => inL0 M T r y ∧ ¬ inL0 M T r (M.α y))).Nonempty := by
    obtain ⟨y, hy⟩ := exists_candidate M hM r T hT hgt
    exact ⟨y, by simp [hy]⟩
  obtain ⟨x, hxmem, hxmax⟩ := Finset.exists_max_image _ (distL M T r) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxmem hxmax
  have hx : IsLast M T r x := ⟨hxmem.1, hxmem.2, fun y hy hny => hxmax y ⟨hy, hny⟩⟩
  set T' := Finset.univ.filter (fun d => (d ∈ T ↔ ¬ (d = x ∨ d = M.α x))) with hT'def
  have hT'm : ∀ d, d ∈ T' ↔ (d ∈ T ↔ ¬ (d = x ∨ d = M.α x)) := fun d => by simp [hT'def]
  have hT' : M.EdgeClosed T' := by
    intro d hd
    rw [hT'm] at hd ⊢
    have hα : M.α d ∈ T ↔ d ∈ T := ⟨fun h => by simpa [hinv] using hT _ h, hT d⟩
    have he : (M.α d = x ∨ M.α d = M.α x) ↔ (d = x ∨ d = M.α x) := by
      constructor
      · rintro (h | h)
        · right; rw [← h, hinv]
        · left; exact M.α.injective h
      · rintro (h | h)
        · right; rw [h]
        · left; rw [h, hinv]
    rw [hα, he]
    exact hd
  have hnr : ¬ EqvGen (fun a b => (tourPerm M hinv T hT) a = b) x (M.α x) := fun hr =>
    hx.2.1 (EqvGen.trans _ _ _ hx.1 hr)
  have hlt : M.numLoops T' < n := by
    have hle := perm_merge_le (tourPerm M hinv T hT) x (M.α x) hnr
    have heq : M.numLoops T' =
        Nat.card (Quot fun a b => (tourPerm M hinv T hT * swap x (M.α x)) a = b) := by
      unfold numLoops
      have : M.tour T' = fun d => (tourPerm M hinv T hT * swap x (M.α x)) d :=
        funext (tour_flipEdge M hfp hinv T T' hT x hT'm)
      rw [this]
    rw [numLoops_eq M hinv T hT] at hn
    omega
  obtain ⟨w', Tt, hv⟩ := ih _ hlt T' hT' rfl
  obtain ⟨w, hw⟩ := enc_insert M hM r T hT x hx T' hT'm Tt w' hv
  exact ⟨w, Tt, hw⟩

/-- **U11, part (a)** (l.846): every rooted planar map with an arbitrary edge subset `T` is encoded
by exactly one word. -/
theorem _root_.Sheffield.encodes_existsUnique {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hM : M.IsPlanar) (r : D) (T : Finset D) (hT : M.EdgeClosed T) :
    ∃! w : List Sym, M.Encodes r T w := by
  obtain ⟨w, Tt, hv⟩ := enc_exists M hM r _ T hT rfl
  refine ⟨w, ⟨Tt, hv⟩, fun w' ⟨Tt', hv'⟩ => ?_⟩
  exact (enc_unique M hM r _ T Tt Tt' w w' hT hv hv' rfl).symm

/-! ## U13 (c): the FK weight of a map

By U11a the event `{X(1)…X(2n) encodes (M, r, T)}` is `{X(1)…X(2n) = w}` for the unique word `w`
of `(M, r, T)`. By U12, `#F(w) = #loops(T) - 1`. Then apply the word form `fk_weight_word`
(U13b, proved in `Proofs/Easy2.lean`). -/

open MeasureTheory ProbabilityTheory in
/-- **U13, part (c)** (e.pell, l.878, map form). Fix `p ∈ [0,1)` and `n ≥ 1`. Under the bijection of
U11, the conditional law of the rooted map with edge subset encoded by `X(1)…X(2n)`, given
`X(1,2n) = ∅`, gives `(M, T)` probability proportional to `(2p/(1-p))^{#F} = (2p/(1-p))^{ℓ - 1}`,
where `ℓ` is the number of loops.

FAITHFULNESS NOTE: the paper says that `(M,T)` "with `ℓ` loops (which corresponds to `ℓ` of the
`F` characters)" has weight `∝ (2p/(1-p))^ℓ`. By its own table, `#loops = 1 + #F`. For
`p ∈ (0,1)` the two weights differ by a constant factor, so proportionality is unaffected. At
`p = 0` only the exponent `#F` is correct, so we use `#loops - 1 = #F`. -/
theorem _root_.Sheffield.fk_weight_map (p : unitInterval) (hp : (p : ℝ) < 1) (n : ℕ) (hn : 1 ≤ n) :
    ∃ c : ℝ≥0∞, ∀ (M : CombMap (Fin (2 * n))) (r : Fin (2 * n)) (T : Finset (Fin (2 * n))),
      M.IsPlanar → M.EdgeClosed T →
        ProbabilityTheory.cond (mu p) {X | reduce (segment X 1 (2 * n)) = Reduced.empty}
            {X | M.Encodes r T (segment X 1 (2 * n))} =
          c * ENNReal.ofReal (2 * p / (1 - p)) ^ (M.numLoops T - 1) := by
  obtain ⟨c, hc⟩ := Sheffield.fk_weight_word p hp n
  refine ⟨c, fun M r T hM hT => ?_⟩
  obtain ⟨w, hw, huniq⟩ := Sheffield.encodes_existsUnique M hM r T hT
  have hset : {X : Seq | M.Encodes r T (segment X 1 (2 * n))} = {X | segment X 1 (2 * n) = w} := by
    ext X
    simp only [Set.mem_setOf_eq]
    exact ⟨fun h => huniq _ h, fun h => h ▸ hw⟩
  obtain ⟨Tt, hv⟩ := hw
  have hlen : w.length = 2 * n := by
    rw [stat_len M hM r Tt hv.2.1 w hv.1 hv.2.2.1, Fintype.card_fin]
  have hloops := (Sheffield.encodes_statistics M hM r T Tt hT w hv).2.2.1
  rw [hset, hc w hlen hv.1, hloops, Nat.add_sub_cancel_left]

end Sheffield.Proved
