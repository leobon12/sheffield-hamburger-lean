/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Defs

/-!
# Definitions for Sheffield, "Quantum gravity and inventory accumulation", part 2

Definitions for infinite stacks (U3), the excursion decomposition (U5), the renewal sequences
(U6), stack fractions (L7), bottlenecks (P4), the generalization remark (R1) and the planar maps of
Section 4. The theorems about them are stated and proved in `Proofs/*.lean`.
Line numbers refer to `source/hamburger.tex`. Labels (U3, U5, …) refer to `blueprint.md`.

Conventions:
* `FAITHFULNESS NOTE:` (inside docstrings) marks every place where a definition or statement
  deviates from the literal text of the paper. This includes typo corrections, constant
  corrections, and reformulations.
* No axioms are used. All definitions are total. Junk values are documented.

Section 4 (planar maps) uses *combinatorial maps*: a finite set of darts `D` with a permutation
`σ` (rotation around vertices) and a fixed-point-free involution `α` (the two darts of an edge).
Vertices are the cycles of `σ`, edges the cycles of `α`, faces the cycles of `σ ∘ α`. Genus 0 is
imposed by Euler's formula `V - E + F = 2`. This replaces "graph embedded in the sphere up to
orientation-preserving homeomorphism" (l.139, l.791). Rooted maps carry a root dart (an oriented
edge). Two rooted maps are identified when a dart bijection conjugates `σ` and `α` and maps root to
root (`CombMap.RIso`).

The orientation conventions used below (which way `σ` turns, which corner is the root corner)
were checked by brute force for `n ≤ 3` edges: the Mullin encoding is a bijection, the generalized
encoding is a bijection, `Q(M)` is a planar quadrangulation, and the corrected statistics table
(see `encodes_statistics`) holds, while the paper's literal table fails.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield

/-! ## Helpers -/

instance : MeasurableSpace Reduced := ⊤
instance : DiscreteMeasurableSpace Reduced := ⟨fun _ => trivial⟩

namespace Sym

/-- The burger type of a symbol. Junk value `C` for orders. -/
def burgerOf : Sym → Burger
  | burger b => b
  | _ => .C

/-- The order type of a symbol. Junk value `F` for burgers. -/
def demandOf : Sym → Demand
  | order b => .ord b
  | _ => .flex

end Sym

/-- The list of integers `a, a+1, …, b` (empty if `b < a`). -/
def idxRange (a b : ℤ) : List ℤ := (List.range (b - a + 1).toNat).map (fun i => a + i)

/-! ## U3: infinite stacks (l.295-309) -/

/-- The index set of `X(-∞,n)` (l.295): the `k ≤ n` with `φ(k) > n`. Here `φ(k) = +∞` (an
unmatched burger) counts as `> n`, and `φ(k) = -∞` (an unmatched order) does not. -/
def pastStack (X : Seq) (n : ℤ) : Set ℤ :=
  {k | k ≤ n ∧ ((phi X k = none ∧ (X k).isBurger = true) ∨ ∃ m, phi X k = some m ∧ n < m)}

/-- The index set of `X(n,∞)` (l.307): the `k ≥ n` with `φ(k) < n`. Here `φ(k) = -∞` (an
unmatched order) counts as `< n`. -/
def futureQueue (X : Seq) (n : ℤ) : Set ℤ :=
  {k | n ≤ k ∧ ((phi X k = none ∧ (X k).isBurger = false) ∨ ∃ m, phi X k = some m ∧ m < n)}

/-- `X(-∞,n)` as a semi-infinite stack read from the top (l.298): entry `i` is the burger at the
`i`-th largest element of `pastStack X n` (`i = 0` is the top). Junk if the set is finite. -/
def pastStackSeq (X : Seq) (n : ℤ) (i : ℕ) : Burger :=
  (X (n - Nat.nth (fun d : ℕ => n - (d : ℤ) ∈ pastStack X n) i)).burgerOf

/-- `X(n,∞)` as a semi-infinite queue read from the left (l.307): entry `i` is the order at the
`i`-th smallest element of `futureQueue X n`. Junk if the set is finite. -/
def futureQueueSeq (X : Seq) (n : ℤ) (i : ℕ) : Demand :=
  (X (n + Nat.nth (fun d : ℕ => n + (d : ℤ) ∈ futureQueue X n) i)).demandOf

/-! ## U5: the excursion decomposition (l.472-474) -/

/-- `R_m` (l.506): the least `j ≥ 1` with `𝒞(1,j) = -m`, the time of the `m`-th forward record
minimum of `𝒞`. `R_0 = 0`. Junk value `0` if there is no such `j` (a `μ`-null event).

FAITHFULNESS NOTE (typo correction): the paper sets `R_0 = -1`. The block formula
`X(R_{m-1}+1, R_m) = E_m V_m` at `m = 1` needs `R_0 = 0`, so we use `0`. -/
def Rtime (X : Seq) (m : ℕ) : ℤ :=
  if m = 0 then 0 else ((sInf {j : ℕ | 1 ≤ j ∧ cntW (segment X 1 j) = -(m : ℤ)} : ℕ) : ℤ)

/-- `L_m` (l.505): the least `j ≥ 0` with `𝒞(-j,0) = m`, so `-L_m` is the time of the `m`-th
backward record minimum. `L_0 = -1`. Junk value `0` if there is no such `j` (a `μ`-null event). -/
def Ltime (X : Seq) (m : ℕ) : ℤ :=
  if m = 0 then -1 else ((sInf {j : ℕ | cntW (segment X (-(j : ℤ)) 0) = (m : ℤ)} : ℕ) : ℤ)

/-- `V_m` for `m ≥ 1` (l.472): the symbol at the `m`-th forward record minimum. -/
def Vright (X : Seq) (m : ℕ) : Sym := X (Rtime X m)

/-- `E_m` for `m ≥ 1` (l.474): the reduced form of the word strictly between `V_{m-1}` and `V_m`
(with `V_0` the point between `X(0)` and `X(1)`). -/
def Eright (X : Seq) (m : ℕ) : Reduced := window X (Rtime X (m - 1) + 1) (Rtime X m - 1)

/-- `V_{-m}` for `m ≥ 1` (l.472): the symbol at the `m`-th backward record minimum. -/
def Vleft (X : Seq) (m : ℕ) : Sym := X (-Ltime X m)

/-- `E_{-m}` for `m ≥ 1` (l.474): the reduced form of the word strictly between `V_{-m}` and
`V_{-m+1}`. -/
def Eleft (X : Seq) (m : ℕ) : Reduced := window X (-Ltime X m + 1) (-Ltime X (m - 1) - 1)

/-- The uniform law on `{C, H}`, the law of `V_i` for `i < 0` (l.474). -/
def burgerUnifLaw : Measure Sym :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (.burger .C) + (1 / 2 : ℝ≥0∞) • Measure.dirac (.burger .H)

/-- The law `((1-p)/2, (1-p)/2, p)` on `{h, c, F}`, the law of `V_i` for `i > 0` (l.474). -/
def recordOrderLaw (p : unitInterval) : Measure Sym :=
  ENNReal.ofReal ((1 - p) / 2) • Measure.dirac (.order .H) +
    ENNReal.ofReal ((1 - p) / 2) • Measure.dirac (.order .C) +
    ENNReal.ofReal p • Measure.dirac .flex

/-- The pair `(V_i, E_i)`, indexed by `i ∈ ℤ \ {0}` encoded as `ℕ ⊕ ℕ`: `inl m` is `i = -(m+1)`
and `inr m` is `i = m+1`. -/
def recordPair (X : Seq) : ℕ ⊕ ℕ → Sym × Reduced :=
  Sum.elim (fun m => (Vleft X (m + 1), Eleft X (m + 1))) (fun m => (Vright X (m + 1), Eright X (m + 1)))

/-! ## U6: the renewal sequences (l.499-509) -/

/-- The defining property of `O_m` (l.502): `X(-j,0)` has an empty order stack. -/
def Opred (X : Seq) (j : ℕ) : Prop := (window X (-(j : ℤ)) 0).orders = []

/-- The defining property of `B_m` (l.503): `j ≥ 1` and `X(1,j)` has an empty burger stack. -/
def Bpred (X : Seq) (j : ℕ) : Prop := 1 ≤ j ∧ (window X 1 j).burgers = []

/-- `j = L_{j'}` for some `j' ≥ 1`: `-j` is a backward record minimum. -/
def IsLeftRecord (X : Seq) (j : ℕ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ IsLeast {j : ℕ | cntW (segment X (-(j : ℤ)) 0) = (m : ℤ)} j

/-- `j = R_{j'}` for some `j' ≥ 1`: `j` is a forward record minimum. -/
def IsRightRecord (X : Seq) (j : ℕ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ IsLeast {j : ℕ | 1 ≤ j ∧ cntW (segment X 1 j) = -(m : ℤ)} j

/-- The defining property of `L^H_m` (l.507): `X(-j,0)` has no hamburger orders and `j` is a
backward record minimum. -/
def LHpred (X : Seq) (j : ℕ) : Prop :=
  Demand.ord .H ∉ (window X (-(j : ℤ)) 0).orders ∧ IsLeftRecord X j

/-- The defining property of `R^H_m` (l.508): `j ≥ 1`, `X(1,j)` has no hamburgers and `j` is a
forward record minimum. -/
def RHpred (X : Seq) (j : ℕ) : Prop :=
  1 ≤ j ∧ Burger.H ∉ (window X 1 j).burgers ∧ IsRightRecord X j

/-- `O_m` (l.502), the `m`-th smallest `j ≥ 0` with `Opred`. `O_0 = -1`. Junk if fewer than `m`
such `j` exist. -/
def Otime (X : Seq) (m : ℕ) : ℤ := if m = 0 then -1 else (Nat.nth (Opred X) (m - 1) : ℤ)

/-- `B_m` (l.503), the `m`-th smallest `j ≥ 1` with `Bpred`. `B_0 = 0`. -/
def Btime (X : Seq) (m : ℕ) : ℤ := if m = 0 then 0 else (Nat.nth (Bpred X) (m - 1) : ℤ)

/-- `L^H_m` (l.507), the `m`-th smallest `j ≥ 0` with `LHpred`. `L^H_0 = -1`.

FAITHFULNESS NOTE (typo correction): the paper writes `X(-L^H_j, 0)` and `L^H_j = L_{j'}` inside
the definition of `L^H_m`. We read `j` as `m`. -/
def LHtime (X : Seq) (m : ℕ) : ℤ := if m = 0 then -1 else (Nat.nth (LHpred X) (m - 1) : ℤ)

/-- `R^H_m` (l.508), the `m`-th smallest `j ≥ 1` with `RHpred`. `R^H_0 = 0`.

FAITHFULNESS NOTE (typo correction): as for `LHtime`, the index `j` in `R^H_j = R_{j'}` is read
as `m`. -/
def RHtime (X : Seq) (m : ℕ) : ℤ := if m = 0 then 0 else (Nat.nth (RHpred X) (m - 1) : ℤ)

/-- The left block `X(-T_{m+1}, -T_m - 1)` of a left renewal sequence `T` (0-indexed). -/
def leftBlock (T : Seq → ℕ → ℤ) (X : Seq) (m : ℕ) : Reduced :=
  window X (-T X (m + 1)) (-T X m - 1)

/-- The right block `X(T_m + 1, T_{m+1})` of a right renewal sequence `T` (0-indexed). -/
def rightBlock (T : Seq → ℕ → ℤ) (X : Seq) (m : ℕ) : Reduced :=
  window X (T X m + 1) (T X (m + 1))

/-! ## L7: stack fractions (l.551) -/

/-- Fraction of hamburgers among the top `n` burgers of `X(-∞,0)`. -/
def pastFracH (X : Seq) (n : ℕ) : ℝ :=
  (((Finset.range n).filter (fun i => pastStackSeq X 0 i = .H)).card : ℝ) / n

/-- Fraction of orders of type `o` among the leftmost `n` orders of `X(1,∞)`. -/
def queueFrac (X : Seq) (o : Demand) (n : ℕ) : ℝ :=
  (((Finset.range n).filter (fun i => futureQueueSeq X 1 i = o)).card : ℝ) / n

/-! ## P4: bottlenecks (l.564) -/

/-- The set of positive `K` for which there are `mlo < 0 < mhi` such that `X(mlo,0)` has no orders
and `K` burgers, `X(1,mhi)` has no burgers and `K` orders, and `X(mlo,mhi) = ∅` (l.565-569). -/
def bottleneckSet (X : Seq) : Set ℕ :=
  {K | 0 < K ∧ ∃ mlo mhi : ℤ, mlo < 0 ∧ 0 < mhi ∧
    (window X mlo 0).orders = [] ∧ (window X mlo 0).burgers.length = K ∧
    (window X 1 mhi).burgers = [] ∧ (window X 1 mhi).orders.length = K ∧
    window X mlo mhi = Reduced.empty}

/-- The bottleneck size `K` of P4: the infimum of `bottleneckSet`. Junk value `0` if the set is
empty. (This `K` is unrelated to `Ktime`.) -/
def bottleneck (X : Seq) : ℕ := sInf (bottleneckSet X)

/-! ## R1: the generalization remark (l.757) -/

/-- `A_n = (𝒟_n - 𝒟_0, 𝒞_n - 𝒞_0)` for the dynamics started from `S₀` and driven by
`X(1), X(2), …`, for `n ≥ 0`. Value `0` for `n < 0`. -/
def AfromInt (S₀ : EStack) (X : Seq) (n : ℤ) : ℝ × ℝ :=
  if 0 ≤ n then
    (((S₀.Dfrom X n.toNat - S₀.tip.1 : ℤ) : ℝ), ((S₀.Cfrom X n.toNat - S₀.tip.2 : ℤ) : ℝ))
  else 0

/-- The rescaled path `t ↦ ε A_{t/ε²}` on `[0, T]` for the dynamics started from `S₀`. For
`t ≥ 0`, `interpSum` is the piecewise linear interpolation (its negative-time part vanishes). -/
def rescaledPathFrom (S₀ : EStack) (X : Seq) (ε T : ℝ) : C(Set.Icc 0 T, ℝ × ℝ) where
  toFun t := ε • interpSum (AfromInt S₀ X) (⌈T / ε ^ 2⌉₊ + 1) ((t : ℝ) / ε ^ 2)
  continuous_toFun := by
    have := continuous_interpSum (AfromInt S₀ X) (⌈T / ε ^ 2⌉₊ + 1)
    fun_prop

open scoped Classical in
/-- The one-sided limit path `t ↦ (B¹_{αt}, B²_t)` on `[0, T]`. Junk value `0` when the path is
not continuous (a null event). -/
def bmLimitPathPos {Ω' : Type*} (B : Fin 2 → ℝ≥0 → Ω' → ℝ) (α T : ℝ) (ω : Ω') :
    C(Set.Icc 0 T, ℝ × ℝ) :=
  let g : Set.Icc 0 T → ℝ × ℝ := fun t =>
    (B 0 (Real.toNNReal (α * t)) ω, B 1 (Real.toNNReal t) ω)
  if h : Continuous g then ⟨g, h⟩ else 0

/-- A stack is *well balanced* (l.758) if the fraction of hamburgers among its top `k` elements
tends to `1/2`. -/
def EStack.WellBalanced (S : EStack) : Prop :=
  Tendsto (fun k : ℕ => (((Finset.range k).filter (fun i => S.stack i = .H)).card : ℝ) / k)
    atTop (𝓝 (1 / 2))

/-! ## Section 4.1: combinatorial planar maps (l.139, l.791-808) -/

/-- A combinatorial map on the dart set `D`: `σ` is the rotation of darts around their vertex and
`α` exchanges the two darts (orientations) of an edge. The validity conditions are in
`CombMap.IsPlanar`. -/
structure CombMap (D : Type*) where
  /-- Rotation around vertices. -/
  σ : Equiv.Perm D
  /-- Edge involution. -/
  α : Equiv.Perm D

namespace CombMap

variable {D : Type*} (M : CombMap D)

/-- Number of vertices: the number of cycles of `σ`. -/
def numVertices : ℕ := Nat.card (Quot fun d d' : D => M.σ d = d')

/-- Number of faces: the number of cycles of the face permutation `σ ∘ α`. -/
def numFaces : ℕ := Nat.card (Quot fun d d' : D => M.σ (M.α d) = d')

/-- Number of edges: the number of cycles of `α` (half the number of darts, for a planar map). -/
def numEdges : ℕ := Nat.card (Quot fun d d' : D => M.α d = d')

/-- Connectivity: `⟨σ, α⟩` acts transitively on darts (and there is at least one dart). -/
def IsConnected : Prop := Nat.card (Quot fun d d' : D => M.σ d = d' ∨ M.α d = d') = 1

/-- A planar map with at least one edge (l.791): `α` is a fixed-point-free involution, the map is
connected, and it has genus `0`, i.e. Euler's formula `V - E + F = 2` holds. -/
def IsPlanar [Fintype D] : Prop :=
  (∀ d, M.α d ≠ d) ∧ (∀ d, M.α (M.α d) = d) ∧ M.IsConnected ∧
    (M.numVertices : ℤ) - M.numEdges + M.numFaces = 2

/-- The dual map `M'` (l.791): vertices of `M'` are faces of `M`. The dart of `M'` crossing an
edge `e` of `M` is identified with the dart of `e`. -/
def dual : CombMap D := ⟨M.σ * M.α, M.α⟩

/-- The quadrangulation `Q(M)` (l.791). Its darts are `D ⊕ D`. The `Q`-edge `{inl d, inr d}` joins
the vertex of `d` to the face containing the corner between `d` and `σ d`. Around a vertex of `M`,
`Q`-darts turn like `σ`. Around a face vertex, they turn like `σ⁻¹ ∘ α`. -/
def quad : CombMap (D ⊕ D) := ⟨Equiv.sumCongr M.σ (M.σ⁻¹ * M.α), Equiv.sumComm D D⟩

/-- Two rooted maps with distinguished dart sets are isomorphic: some dart bijection conjugates
`σ` and `α`, sends root to root, and sends one dart set onto the other. -/
def RIso {D D' : Type*} (M : CombMap D) (r : D) (T : Set D) (M' : CombMap D') (r' : D')
    (T' : Set D') : Prop :=
  ∃ e : D ≃ D', (∀ d, e (M.σ d) = M'.σ (e d)) ∧ (∀ d, e (M.α d) = M'.α (e d)) ∧ e r = r' ∧
    ∀ d, d ∈ T ↔ e d ∈ T'

variable [Fintype D] [DecidableEq D]

/-- An edge subset of `M`, as an `α`-closed set of darts. -/
def EdgeClosed (T : Finset D) : Prop := ∀ d ∈ T, M.α d ∈ T

/-- The number of connected components of the spanning subgraph `(V, T)`: orbits of the darts
under "rotate around a vertex" and "cross an edge of `T`". -/
def numComponents (T : Finset D) : ℕ :=
  Nat.card (Quot fun d d' : D => M.σ d = d' ∨ (d ∈ T ∧ M.α d = d'))

/-- `T` is a spanning tree of `M`: it is an edge subset, `(V, T)` is connected, and
`#edges(T) = #V - 1`. -/
def IsSpanningTree (T : Finset D) : Prop :=
  M.EdgeClosed T ∧ M.numComponents T = 1 ∧ T.card / 2 + 1 = M.numVertices

/-- The tour (exploration path) for the edge set `T` (l.808, l.826): from dart `d`, cross the edge
if it is in `T`, then rotate. Its cycles are the loops of Figure `planarmapfigsloops`. Each dart
corresponds to one corner, i.e. one `Q`-edge. -/
def tour (T : Finset D) (d : D) : D := M.σ (if d ∈ T then M.α d else d)

/-- The number of loops of `(M, T)` (l.826): the number of cycles of the tour. -/
def numLoops (T : Finset D) : ℕ := Nat.card (Quot fun d d' : D => M.tour T d = d')

/-- The Mullin word of a rooted map with spanning tree (l.810). Follow the tour from the root for
`|D| = 2n` steps. At a dart of `T` write `H` if its edge is visited for the first time and `h`
otherwise. At a dart not in `T` write `C` the first time and `c` the second time.

FAITHFULNESS NOTE: the paper defines the word through the lattice walk
`d(e_i) = (tree distance to the root, dual-tree distance to the dual root)`. The two descriptions
agree: the first coordinate goes up exactly at first visits of tree edges, and the second exactly
at first crossings of dual-tree edges. The paper's rooting convention (the `Q`-edge next clockwise
from the root edge, l.808) and its clockwise/counterclockwise conventions may differ from ours by a
reflection. This does not affect any of the bijection or counting statements. -/
def mullinWord (r : D) (T : Finset D) : List Sym :=
  (List.range (Fintype.card D)).map fun i =>
    let d := (M.tour T)^[i] r
    let first : Bool := decide (M.α d ∉ (List.range i).map (fun j => (M.tour T)^[j] r))
    if d ∈ T then (if first then .burger .H else .order .H)
    else (if first then .burger .C else .order .C)

end CombMap

/-- Resolve the `F` symbols of a finite word (the finite analogue of `Y`, l.317): each `F` is
replaced by `c` or `h` according to the type of the burger it consumes. Unmatched `F`s stay. -/
def resolveWord (w : List Sym) : List Sym :=
  w.zipIdx.map fun q =>
    match q.1 with
    | .flex =>
      match (matchRun w).pairs.find? (fun pr => pr.2 == q.2) with
      | some (i, _) =>
        match w[i]? with
        | some (.burger b) => .order b
        | _ => .flex
      | none => .flex
    | s => s

/-- The number of matches, within the finite word `w`, of a burger `s` with an order `t`. -/
def matchCount (w : List Sym) (s t : Sym) : ℕ :=
  ((matchRun w).pairs.filter (fun pr => w[pr.1]? == some s && w[pr.2]? == some t)).length

namespace CombMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)

/-- The dart `d` lies on an edge that is visited (by the tour of `Tt` from `r`) at a position `j`
where `w` has an `F`. These are the "fictional" edges of l.834. -/
def flippedAt (r : D) (Tt : Finset D) (w : List Sym) (d : D) : Prop :=
  ∃ j < w.length, w[j]? = some .flex ∧ (d = (M.tour Tt)^[j] r ∨ d = M.α ((M.tour Tt)^[j] r))

/-- The word `w` encodes the rooted map `(M, r)` with the edge set `T`, via the spanning tree `Tt`
(l.843-846): `w̄ = ∅`, the Mullin word of `Tt` is `w` with each `F` resolved to the order it
fills, and `T` is obtained from `Tt` by switching every edge of a quadrilateral whose order
symbol is an `F`. -/
def EncodesVia (r : D) (T Tt : Finset D) (w : List Sym) : Prop :=
  reduce w = Reduced.empty ∧ M.IsSpanningTree Tt ∧ M.mullinWord r Tt = resolveWord w ∧
    ∀ d, d ∈ T ↔ ¬ (d ∈ Tt ↔ M.flippedAt r Tt w d)

/-- The word `w` encodes `(M, r, T)` (U11). This is the graph of the decoding map of l.846: replace
each `F` by the order it fills, decode the Mullin word to `(M, Tt)`, and switch the edges at the
`F` positions. -/
def Encodes (r : D) (T : Finset D) (w : List Sym) : Prop := ∃ Tt, M.EncodesVia r T Tt w

end CombMap

open CombMap

end Sheffield
