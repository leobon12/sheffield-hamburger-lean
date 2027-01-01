/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Proofs.Maps
import SheffieldHamburger.DefsBlocksMaps

/-!
# Isomorphism invariance of the encodings (U10, U11)

The statements U10, U11 (`Proofs/Maps.lean`) speak about individual rooted maps. Here we show:

1. Isomorphic rooted maps (`CombMap.RIso`) have the same Mullin word (`mullinWord_of_riso`), and
   are encoded by the same words (`encodes_of_riso`).
2. Hence the generalized encoding is a well-defined map from isomorphism classes of rooted planar
   maps with `n` edges and an edge subset to the words of length `2n` in `Θ` with `W̄ = ∅`, and it is
   a bijection (`encodeClass_bijective`).

Plan: an isomorphism `e` conjugates `σ` and `α` and preserves the edge sets, so it conjugates the
tours. The tour of the image from `e r` is the image of the tour from `r`, so the Mullin words
agree letter by letter. Spanning trees, the `F`-flipped darts and `Encodes` transport along `e`
(the tree `Tt` maps to `Tt.map e`). The bijection then combines `encodes_existsUnique` (well
defined), `encodes_injective` and `encodes_surjective`.
-/

open Function Equiv Relation

noncomputable section

namespace Sheffield.Proved

open Sheffield Sheffield.CombMap

section RIsoLemmas

variable {D D' D'' : Type*}

lemma riso_refl (M : CombMap D) (r : D) (T : Set D) : RIso M r T M r T :=
  ⟨Equiv.refl D, fun _ => rfl, fun _ => rfl, rfl, fun _ => Iff.rfl⟩

lemma riso_symm {M : CombMap D} {M' : CombMap D'} {r : D} {r' : D'} {T : Set D} {T' : Set D'}
    (h : RIso M r T M' r' T') : RIso M' r' T' M r T := by
  obtain ⟨e, hσ, hα, hr, hT⟩ := h
  refine ⟨e.symm, fun d => ?_, fun d => ?_, ?_, fun d => ?_⟩
  · apply e.injective; rw [hσ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · apply e.injective; rw [hα, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · rw [← hr, Equiv.symm_apply_apply]
  · rw [hT, Equiv.apply_symm_apply]

lemma riso_trans {M : CombMap D} {M' : CombMap D'} {M'' : CombMap D''} {r : D} {r' : D'}
    {r'' : D''} {T : Set D} {T' : Set D'} {T'' : Set D''} (h : RIso M r T M' r' T')
    (h' : RIso M' r' T' M'' r'' T'') : RIso M r T M'' r'' T'' := by
  obtain ⟨e, hσ, hα, hr, hT⟩ := h
  obtain ⟨e', hσ', hα', hr', hT'⟩ := h'
  refine ⟨e.trans e', fun d => ?_, fun d => ?_, ?_, fun d => ?_⟩
  · simp only [Equiv.trans_apply]; rw [hσ, hσ']
  · simp only [Equiv.trans_apply]; rw [hα, hα']
  · simp only [Equiv.trans_apply]; rw [hr, hr']
  · simp only [Equiv.trans_apply]; rw [hT, hT']

end RIsoLemmas

section Transport

variable {D D' : Type*} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
  (M : CombMap D) (M' : CombMap D') (e : D ≃ D') (hσ : ∀ d, e (M.σ d) = M'.σ (e d))
  (hα : ∀ d, e (M.α d) = M'.α (e d))
include hσ hα

lemma tour_conj (T : Finset D) (T' : Finset D') (hT : ∀ d, d ∈ T ↔ e d ∈ T') (d : D) :
    e (M.tour T d) = M'.tour T' (e d) := by
  unfold tour
  by_cases h : d ∈ T
  · rw [if_pos h, if_pos ((hT d).1 h), hσ, hα]
  · rw [if_neg h, if_neg (fun h' => h ((hT d).2 h')), hσ]

lemma tour_iter_conj (T : Finset D) (T' : Finset D') (hT : ∀ d, d ∈ T ↔ e d ∈ T') (r : D)
    (n : ℕ) : e ((M.tour T)^[n] r) = (M'.tour T')^[n] (e r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', tour_conj M M' e hσ hα T T' hT,
      ih]

lemma mullinWord_conj (r : D) (T : Finset D) (T' : Finset D') (hT : ∀ d, d ∈ T ↔ e d ∈ T') :
    M.mullinWord r T = M'.mullinWord (e r) T' := by
  unfold mullinWord
  rw [Fintype.card_congr e]
  apply List.map_congr_left
  intro i _
  have hit := tour_iter_conj M M' e hσ hα T T' hT r
  have hmap : (List.range i).map (fun j => (M'.tour T')^[j] (e r)) =
      ((List.range i).map (fun j => (M.tour T)^[j] r)).map e := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j _
    exact (hit j).symm
  simp only []
  rw [← hit i, ← hα, hmap]
  simp only [List.mem_map_of_injective e.injective]
  by_cases h : (M.tour T)^[i] r ∈ T
  · rw [if_pos h, if_pos ((hT _).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((hT _).2 h'))]

lemma isSpanningTree_conj (T : Finset D) (T' : Finset D') (hT : ∀ d, d ∈ T ↔ e d ∈ T')
    (h : M.IsSpanningTree T) : M'.IsSpanningTree T' := by
  obtain ⟨hec, hc, hcard⟩ := h
  have hT' : ∀ y, y ∈ T' ↔ e.symm y ∈ T := fun y => by rw [hT, Equiv.apply_symm_apply]
  refine ⟨fun y hy => ?_, ?_, ?_⟩
  · rw [hT'] at hy ⊢
    have := hec _ hy
    rw [hT, hα, Equiv.apply_symm_apply] at this
    rw [hT, Equiv.apply_symm_apply]
    exact this
  · rw [← hc]
    unfold numComponents
    symm
    apply card_quot_congr_iso e
    intro a b
    rw [← hσ, ← hα, e.injective.eq_iff, e.injective.eq_iff, hT]
  · have hcardeq : T'.card = T.card := by
      have : T' = T.map e.toEmbedding := by
        ext y
        rw [Finset.mem_map_equiv, hT']
      rw [this, Finset.card_map]
    rw [hcardeq, hcard]
    exact (iso_counts M M' e hσ hα).1

lemma flippedAt_conj (r : D) (Tt : Finset D) (Tt' : Finset D') (hTt : ∀ d, d ∈ Tt ↔ e d ∈ Tt')
    (w : List Sym) (d : D) :
    M.flippedAt r Tt w d ↔ M'.flippedAt (e r) Tt' w (e d) := by
  have hit := tour_iter_conj M M' e hσ hα Tt Tt' hTt r
  unfold flippedAt
  constructor
  · rintro ⟨j, hj, hjf, hd | hd⟩
    · exact ⟨j, hj, hjf, Or.inl (by rw [hd, hit])⟩
    · exact ⟨j, hj, hjf, Or.inr (by rw [hd, hα, hit])⟩
  · rintro ⟨j, hj, hjf, hd | hd⟩
    · exact ⟨j, hj, hjf, Or.inl (e.injective (by rw [hd, hit]))⟩
    · exact ⟨j, hj, hjf, Or.inr (e.injective (by rw [hd, hα, hit]))⟩

lemma encodes_conj (r : D) (T : Finset D) (T' : Finset D') (hT : ∀ d, d ∈ T ↔ e d ∈ T')
    (w : List Sym) (h : M.Encodes r T w) : M'.Encodes (e r) T' w := by
  obtain ⟨Tt, hred, hsp, hmw, hTT⟩ := h
  set Tt' := Tt.map e.toEmbedding
  have hTt : ∀ d, d ∈ Tt ↔ e d ∈ Tt' := fun d => by
    simp [Tt']
  refine ⟨Tt', hred, isSpanningTree_conj M M' e hσ hα Tt Tt' hTt hsp,
    (mullinWord_conj M M' e hσ hα r Tt Tt' hTt).symm.trans hmw, fun y => ?_⟩
  obtain ⟨d, rfl⟩ := e.surjective y
  rw [← hT, hTT, hTt, flippedAt_conj M M' e hσ hα r Tt Tt' hTt]

end Transport

/-- **Invariance of the Mullin word**: isomorphic tree-rooted maps have the same Mullin word. -/
theorem mullinWord_of_riso {D D' : Type*} [Fintype D] [DecidableEq D] [Fintype D']
    [DecidableEq D'] (M : CombMap D) (M' : CombMap D') (r : D) (r' : D') (T : Finset D)
    (T' : Finset D') (h : CombMap.RIso M r T M' r' T') :
    M.mullinWord r T = M'.mullinWord r' T' := by
  obtain ⟨e, hσ, hα, hr, hT⟩ := h
  rw [← hr]
  exact mullinWord_conj M M' e hσ hα r T T' (fun d => by simpa using hT d)

/-- **Invariance of the generalized encoding**: isomorphic rooted maps with edge subsets are
encoded by the same words. -/
theorem encodes_of_riso {D D' : Type*} [Fintype D] [DecidableEq D] [Fintype D']
    [DecidableEq D'] (M : CombMap D) (M' : CombMap D') (r : D) (r' : D') (T : Finset D)
    (T' : Finset D') (h : CombMap.RIso M r T M' r' T') (w : List Sym) :
    M.Encodes r T w ↔ M'.Encodes r' T' w := by
  constructor
  · intro hw
    obtain ⟨e, hσ, hα, hr, hT⟩ := h
    rw [← hr]
    exact encodes_conj M M' e hσ hα r T T' (fun d => by simpa using hT d) w hw
  · intro hw
    obtain ⟨e, hσ, hα, hr, hT⟩ := riso_symm h
    rw [← hr]
    exact encodes_conj M' M e hσ hα r' T' T (fun d => by simpa using hT d) w hw

/-! ## The bijection on isomorphism classes -/

/-- Rooted planar maps with `n` edges (on the dart set `Fin (2n)`) with an edge subset. Every
rooted planar map with `n` edges is isomorphic to one of these, since a planar map with `n` edges
has `2n` darts. -/
def RootedMapData (n : ℕ) : Type :=
  {x : CombMap (Fin (2 * n)) × Fin (2 * n) × Finset (Fin (2 * n)) //
    x.1.IsPlanar ∧ x.1.EdgeClosed x.2.2}

/-- Isomorphism of rooted maps with edge subsets. -/
instance rootedMapSetoid (n : ℕ) : Setoid (RootedMapData n) where
  r x y := CombMap.RIso x.1.1 x.1.2.1 x.1.2.2 y.1.1 y.1.2.1 y.1.2.2
  iseqv := ⟨fun x => riso_refl _ _ _, riso_symm, riso_trans⟩

/-- Isomorphism classes of rooted planar maps with `n` edges and an edge subset. -/
def MapClass (n : ℕ) : Type := Quotient (rootedMapSetoid n)

/-- Words of length `2n` in `Θ` with `W̄ = ∅`. -/
def ReducedWords (n : ℕ) : Type :=
  {w : List Sym // w.length = 2 * n ∧ reduce w = Reduced.empty}

lemma encodes_length {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (hM : M.IsPlanar)
    (r : D) (T : Finset D) (w : List Sym) (h : M.Encodes r T w) :
    w.length = Fintype.card D := by
  obtain ⟨Tt, hred, hsp, hmw, -⟩ := h
  exact stat_len M hM r Tt hsp w hred hmw

/-- The word of a rooted map with edge subset (the unique `w` with `Encodes`). -/
def wordOf {n : ℕ} (x : RootedMapData n) : ReducedWords n :=
  ⟨Classical.choose (encodes_existsUnique x.1.1 x.2.1 x.1.2.1 x.1.2.2 x.2.2).exists,
    by
      have h := Classical.choose_spec (encodes_existsUnique x.1.1 x.2.1 x.1.2.1 x.1.2.2 x.2.2).exists
      rw [encodes_length _ x.2.1 _ _ _ h, Fintype.card_fin],
    by
      obtain ⟨Tt, hv⟩ :=
        Classical.choose_spec (encodes_existsUnique x.1.1 x.2.1 x.1.2.1 x.1.2.2 x.2.2).exists
      exact hv.1⟩

lemma wordOf_encodes {n : ℕ} (x : RootedMapData n) :
    x.1.1.Encodes x.1.2.1 x.1.2.2 (wordOf x).1 :=
  Classical.choose_spec (encodes_existsUnique x.1.1 x.2.1 x.1.2.1 x.1.2.2 x.2.2).exists

lemma wordOf_eq {n : ℕ} (x : RootedMapData n) (w : List Sym)
    (h : x.1.1.Encodes x.1.2.1 x.1.2.2 w) : (wordOf x).1 = w :=
  (encodes_existsUnique x.1.1 x.2.1 x.1.2.1 x.1.2.2 x.2.2).unique (wordOf_encodes x) h

/-- **U11 on isomorphism classes**: the word of a class is well defined. -/
def encodeClass (n : ℕ) : MapClass n → ReducedWords n :=
  Quotient.lift wordOf (fun x y (hxy : CombMap.RIso _ _ _ _ _ _) => Subtype.ext
    (wordOf_eq y _ ((encodes_of_riso _ _ _ _ _ _ hxy _).1 (wordOf_encodes x))).symm)

lemma encodeClass_mk {n : ℕ} (x : RootedMapData n) :
    encodeClass n (Quotient.mk _ x) = wordOf x := rfl

/-- **U11 (a)-(c) on isomorphism classes**: for `n ≥ 1`, the encoding is a bijection between
isomorphism classes of rooted planar maps with `n` edges and an edge subset, and words of length
`2n` in `Θ` with `W̄ = ∅`. -/
theorem encodeClass_bijective (n : ℕ) (hn : 1 ≤ n) : Function.Bijective (encodeClass n) := by
  constructor
  · intro X Y hXY
    induction X using Quotient.inductionOn with
    | h x =>
    induction Y using Quotient.inductionOn with
    | h y =>
    rw [encodeClass_mk, encodeClass_mk] at hXY
    apply Quotient.sound
    have hx := wordOf_encodes x
    have hy := wordOf_encodes y
    rw [hXY] at hx
    exact encodes_injective x.1.1 y.1.1 x.2.1 y.2.1 x.1.2.1 y.1.2.1 x.1.2.2 y.1.2.2 x.2.2 y.2.2
      _ hx hy
  · rintro ⟨w, hlen, hred⟩
    obtain ⟨M, r, T, hM, hT, hw⟩ := encodes_surjective n hn w hlen hred
    refine ⟨Quotient.mk _ (⟨(M, r, T), hM, hT⟩ : RootedMapData n), ?_⟩
    exact Subtype.ext (wordOf_eq (⟨(M, r, T), hM, hT⟩ : RootedMapData n) w hw)

end Sheffield.Proved
