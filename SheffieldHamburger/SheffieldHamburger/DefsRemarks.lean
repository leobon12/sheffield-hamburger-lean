/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.DefsBlocksMaps
import SheffieldHamburger.Defs

/-!
# Definitions for Sheffield, "Quantum gravity and inventory accumulation", part 3

Definitions for the further claims of the paper found by a full scan (the triangulation
`T ∪ T' ∪ Q`, the explored region `U_k`, the lattice walk of the Mullin bijection, worked examples,
step laws and contour walks). The theorems about them are proved in `Proofs/Remarks.lean` and
`Proofs/Remarks2.lean`. Line numbers refer to `source/hamburger.tex`.

Conjectures, open problems and background results cited from other papers are not theorems here;
they are stated as `Prop`-valued definitions in `Conjectures.lean`.

Conventions as in `DefsBlocksMaps.lean`: `FAITHFULNESS NOTE:` marks every deviation from the
literal text. All definitions are total. No axioms.
-/

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield

/-! ## Section 4: the triangulation `T ∪ T' ∪ Q` (l.808) -/

namespace CombMap

variable {D : Type*} [DecidableEq D] (M : CombMap D)

/-- Rotation of the triangulation `T ∪ T' ∪ Q` (l.808). Darts are `(D ⊕ D) ⊕ D`: the darts
`inl x` are the darts of `Q(M)` (`inl (inl e)` at a vertex of `M`, `inl (inr e)` at a face of `M`,
as in `CombMap.quad`), and `inr d` is the dart of the diagonal of the quadrilateral of the edge of
`d`: for `d ∈ T` it is the `T`-edge itself (at the vertex of `d`), for `d ∉ T` it is the dual edge
(a `T'`-edge, at a face vertex of `Q`). The diagonal darts are inserted into the rotation of `Q`
at the corners of the quadrilateral that they split. -/
def triSigma (T : Finset D) : Equiv.Perm ((D ⊕ D) ⊕ D) where
  toFun x := match x with
    | .inl (.inl e) => if M.σ e ∈ T then .inr (M.σ e) else .inl (.inl (M.σ e))
    | .inl (.inr e) => if e ∈ T then .inl (.inr (M.σ⁻¹ (M.α e))) else .inr e
    | .inr d => if d ∈ T then .inl (.inl d) else .inl (.inr (M.σ⁻¹ (M.α d)))
  invFun x := match x with
    | .inl (.inl d) => if d ∈ T then .inr d else .inl (.inl (M.σ⁻¹ d))
    | .inl (.inr e) =>
      if M.α⁻¹ (M.σ e) ∈ T then .inl (.inr (M.α⁻¹ (M.σ e))) else .inr (M.α⁻¹ (M.σ e))
    | .inr d => if d ∈ T then .inl (.inl (M.σ⁻¹ d)) else .inl (.inr d)
  left_inv x := by
    rcases x with (e | e) | d
    · by_cases h : M.σ e ∈ T <;> simp [h]
    · by_cases h : e ∈ T <;> simp [h]
    · by_cases h : d ∈ T <;> simp [h]
  right_inv x := by
    rcases x with (e | e) | d
    · by_cases h : e ∈ T <;> simp [h]
    · by_cases h : M.α⁻¹ (M.σ e) ∈ T
      · have h' : (Equiv.symm M.α) (M.σ e) ∈ T := h
        simp [h']
      · have h' : (Equiv.symm M.α) (M.σ e) ∉ T := h
        simp [h']
    · by_cases h : d ∈ T <;> simp [h]

/-- The triangulation `T ∪ T' ∪ Q` (l.808) as a combinatorial map on `(D ⊕ D) ⊕ D`: the `Q`-edges
keep their edge involution and the diagonal of the edge `{d, α d}` has the two darts
`inr d`, `inr (α d)`. Its vertex set is `V ∪ F` (see `triangulation_spec`). -/
def tri (T : Finset D) : CombMap ((D ⊕ D) ⊕ D) :=
  ⟨M.triSigma T, Equiv.sumCongr M.quad.α M.α⟩

/-- The face permutation `σ ∘ α` of a combinatorial map, as a permutation. -/
def facePerm {E : Type*} (N : CombMap E) : Equiv.Perm E := N.σ * N.α

end CombMap

open CombMap

/-! ## Section 4: the explored region `U_k` (l.814) -/

namespace CombMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)

/-- The vertices of a combinatorial map, as the quotient by `σ`. -/
abbrev Vert {E : Type*} (N : CombMap E) : Type _ := Quot fun x y : E => N.σ x = y

/-- The edges of a combinatorial map, as the quotient by `α`. -/
abbrev Edg {E : Type*} (N : CombMap E) : Type _ := Quot fun x y : E => N.α x = y

/-- The faces of a combinatorial map, as the quotient by `σ ∘ α`. -/
abbrev Fac {E : Type*} (N : CombMap E) : Type _ := Quot fun x y : E => N.σ (N.α x) = y

/-- The dart sequence `e_i` of the tour from the root (l.808), `d_i = tour^i r`. -/
def tourDart (T : Finset D) (r : D) (i : ℕ) : D := (M.tour T)^[i] r

/-- The triangle traversed at step `i` (between the `Q`-edges crossed at times `i` and `i + 1`),
see `tour_triangles`. -/
def stepTri (T : Finset D) (r : D) (i : ℕ) : Fac (M.tri T) :=
  Quot.mk _ (.inl (.inr (M.σ⁻¹ (M.tourDart T r i))))

/-- The explored region `U_k` (l.814): the set of the first `k` triangles traversed. -/
def explored (T : Finset D) (r : D) (k : ℕ) : Set (Fac (M.tri T)) :=
  {f | ∃ i < k, M.stepTri T r i = f}

/-- A dart of the triangulation lies in `U_k` if its triangle does. -/
def InExplored (T : Finset D) (r : D) (k : ℕ) (x : (D ⊕ D) ⊕ D) : Prop :=
  (Quot.mk _ x : Fac (M.tri T)) ∈ M.explored T r k

/-- The vertices of the closure of `U_k`: the vertices of its triangles. -/
def exploredVerts (T : Finset D) (r : D) (k : ℕ) : Set (Vert (M.tri T)) :=
  {v | ∃ x, Quot.mk _ x = v ∧ M.InExplored T r k x}

/-- The edges of the closure of `U_k`: the edges of its triangles. -/
def exploredEdges (T : Finset D) (r : D) (k : ℕ) : Set (Edg (M.tri T)) :=
  {e | ∃ x, Quot.mk _ x = e ∧ M.InExplored T r k x}

/-- The Euler characteristic `V - E + F` of the closure of `U_k` (as a 2-complex). -/
def exploredEuler (T : Finset D) (r : D) (k : ℕ) : ℤ :=
  ((M.exploredVerts T r k).ncard : ℤ) - (M.exploredEdges T r k).ncard + (M.explored T r k).ncard

/-- The boundary vertices of `U_k`: vertices of `U_k` incident to a triangle outside `U_k`. -/
def exploredBoundary (T : Finset D) (r : D) (k : ℕ) : Set (Vert (M.tri T)) :=
  {v | v ∈ M.exploredVerts T r k ∧ ∃ x, Quot.mk _ x = v ∧ ¬ M.InExplored T r k x}

/-- The interior vertices of `U_k`: vertices all of whose triangles lie in `U_k`. -/
def exploredInterior (T : Finset D) (r : D) (k : ℕ) : Set (Vert (M.tri T)) :=
  {v | v ∈ M.exploredVerts T r k ∧ ∀ x, Quot.mk _ x = v → M.InExplored T r k x}

/-- The root (l.808): the vertex-of-`M` endpoint of the `Q`-edge crossed at time `0`. -/
def rootVert (T : Finset D) (r : D) : Vert (M.tri T) := Quot.mk _ (.inl (.inl (M.σ⁻¹ r)))

/-- The dual root (l.808): the face endpoint of the `Q`-edge crossed at time `0`. -/
def dualRootVert (T : Finset D) (r : D) : Vert (M.tri T) := Quot.mk _ (.inl (.inr (M.σ⁻¹ r)))

/-- The vertex of the burger produced at step `i` (l.814): the vertex reached at time `i + 1`,
namely the `V`-endpoint of the next `Q`-edge for a hamburger (a step across a `T`-edge) and its
`F`-endpoint for a cheeseburger (a step across a `T'`-edge). Hamburgers are vertices of `T`,
cheeseburgers vertices of `T'`. -/
def burgerVert (T : Finset D) (r : D) (i : ℕ) : Vert (M.tri T) :=
  if M.tourDart T r i ∈ T then Quot.mk _ (.inl (.inl (M.σ⁻¹ (M.tourDart T r (i + 1)))))
  else Quot.mk _ (.inl (.inr (M.σ⁻¹ (M.tourDart T r (i + 1)))))

end CombMap

/-! ## Section 4: the lattice walk of the Mullin bijection (l.810) -/

namespace CombMap

variable {D : Type*} [DecidableEq D] (M : CombMap D)

/-- The graph of the edges of `T` on the vertices of `M` (loops dropped). -/
def edgeGraph (T : Finset D) : SimpleGraph (Vert M) :=
  SimpleGraph.fromRel fun u v => ∃ d ∈ T, Quot.mk _ d = u ∧ Quot.mk _ (M.α d) = v

end CombMap

/-! ## Worked examples (l.195-277, l.810, l.845) -/

/-- The word `C H c c F c C h H` of l.202-210. -/
def exampleWord : List Sym :=
  [.burger .C, .burger .H, .order .C, .order .C, .flex, .order .C, .burger .C, .order .H,
    .burger .H]

/-- The symbols `X(0), X(-1), …, X(-8)` of the backward example (l.225-233). -/
def exampleBackward : List Sym :=
  [.order .C, .burger .H, .burger .H, .burger .C, .flex, .order .C, .burger .H, .burger .C,
    .burger .C]

/-- The word of Figure `planarmapfigstree` (l.810). -/
def figureTreeWord : List Sym :=
  [.burger .C, .burger .C, .burger .C, .burger .H, .burger .C, .burger .H, .burger .H, .order .C,
   .burger .H, .order .C, .order .C, .order .C, .burger .C, .burger .C, .order .H, .burger .H,
   .order .C, .burger .H, .order .C, .burger .C, .burger .C, .order .H, .burger .C, .order .H,
   .order .H, .order .C, .order .C, .order .H, .burger .H, .order .H, .order .H, .order .C]

/-- The word of Figure `planarmapfigsloops` (l.845). -/
def figureLoopsWord : List Sym :=
  [.burger .C, .burger .H, .order .C, .burger .H, .burger .C, .burger .C, .burger .C, .order .H,
   .burger .C, .burger .C, .burger .C, .order .H, .order .C, .burger .H, .burger .H, .order .C,
   .burger .H, .order .C, .order .C, .burger .H, .order .C, .burger .C, .burger .C, .order .H,
   .order .H, .flex, .order .H, .flex, .burger .H, .flex, .flex, .flex]

/-! ## Sections 2-3: smaller claims -/

/-- The law of a fair `±1` step. -/
def pmOneLaw : Measure ℤ := (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)

/-- The uniform law on the four steps `(±1, ±1)`. -/
def diagStepLaw : Measure (ℤ × ℤ) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac (1, 1) + Measure.dirac (1, -1) + Measure.dirac (-1, 1) +
    Measure.dirac (-1, -1))

/-- The uniform law on `{C, H}`. -/
def fairBurgerLaw : Measure Burger :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac .C + (1 / 2 : ℝ≥0∞) • Measure.dirac .H

/-- The contour walk of the tree: net number of hamburgers, `#H - #h` in `Y(1,n)` (`n ≥ 0`). -/
def hContour (X : Seq) (n : ℤ) : ℤ := walk (fun k => (Y X k).hVal) n

/-- The contour walk of the dual tree: net number of cheeseburgers, `#C - #c` in `Y(1,n)`. -/
def cContour (X : Seq) (n : ℤ) : ℤ := walk (fun k => (Y X k).cVal) n

end Sheffield
