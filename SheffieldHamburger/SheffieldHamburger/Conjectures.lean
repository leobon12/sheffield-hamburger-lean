/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.DefsBlocksMaps
import SheffieldHamburger.Defs
import SheffieldHamburger.DefsRemarks

/-!
# Conjectures, open problems and cited background results of the paper

Sheffield, "Quantum gravity and inventory accumulation". Line numbers refer to
`source/hamburger.tex`.

Everything here is a `Prop`-valued **definition**, not a theorem: these are claims the paper does
not prove (conjectures, open problems, physics heuristics) or results it cites from other works.
Each docstring is tagged
* `CONJECTURE (open)`: stated as open or expected in the paper;
* `OPEN PROBLEM`: a question the paper says is unknown;
* `CLAIM (heuristic)`: asserted in the paper with only a heuristic argument;
* `BACKGROUND (cited, not proved in this paper)`: a known result the paper quotes.

Objects that Mathlib does not have (Liouville quantum gravity, conformal loop ensembles, SLE, the
Brownian map, continuum random trees, the topology on loop-decorated surfaces) are modelled by the
smallest honest interface: a structure bundling a space and the predicates the paper uses. Every
such abstraction is marked `FAITHFULNESS NOTE`. Such a statement has content only once the
interface is instantiated by the real objects; with a degenerate instantiation it may be vacuous or
false, and we do not claim otherwise.

Claims that follow from proved results (phase transition, parameter relations, FK weight identity)
are theorems in `Proofs/Remarks.lean` and `Proofs/Remarks2.lean`, not here.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield.Conjectures

open Sheffield Sheffield.CombMap

/-! ## Common infrastructure: the FK-weighted random decorated map -/

/-- The discrete measurable structure on words (used only to push laws forward). -/
def wordMeasurableSpace : MeasurableSpace (List Sym) := ⊤

attribute [local instance] wordMeasurableSpace

/-- The FK-weighted random word of size `n` (l.878): the law of `X(1)…X(2n)` under `μ_p`
conditioned on `X(1,2n) = ∅`. By the bijection U11 (`encodes_existsUnique`, `encodes_surjective`)
this is the law of the critical FK random planar map with `n` edges and its edge set, with weight
`∝ √q^{#loops}`, `p = √q/(2+√q)`. -/
def fkWordLaw (p : unitInterval) (n : ℕ) : Measure (List Sym) :=
  (ProbabilityTheory.cond (mu p) {X | reduce (segment X 1 (2 * n)) = Reduced.empty}).map
    (fun X => segment X 1 (2 * n))

/-- An interface for "a topology on (rescaled) loop-decorated surfaces" (l.132, l.912-916). `S` is
the space of (limiting) decorated surfaces and `embed n w` is the rescaled image in `S` of the
decorated planar map encoded by a word `w` of length `2n` (U11).

FAITHFULNESS NOTE: the paper discusses several topologies (Gromov-Hausdorff, conformal embedding,
driving functions, l.912-916) without fixing one; the choice is a parameter here. -/
structure SurfaceSpace where
  /-- The space of decorated surfaces. -/
  S : Type
  [top : TopologicalSpace S]
  [meas : MeasurableSpace S]
  [borel : BorelSpace S]
  /-- The rescaled embedding of the map encoded by a word of length `2n`. -/
  embed : ℕ → List Sym → S

attribute [instance] SurfaceSpace.top SurfaceSpace.meas SurfaceSpace.borel

/-- Convergence in law of the FK random decorated map (at parameter `p`) to `ν`, in the topology
of `E`. -/
def FKConvergesTo (E : SurfaceSpace) (p : unitInterval) (ν : Measure E.S) : Prop :=
  ∀ F : BoundedContinuousFunction E.S ℝ,
    Tendsto (fun n : ℕ => ∫ w, F (E.embed n w) ∂(fkWordLaw p n)) atTop (𝓝 (∫ x, F x ∂ν))

/-- **CONJECTURE (open)** (abstract l.132, l.903: "a longstanding open problem"). As the
discretization gets finer, the FK random loop-decorated surfaces converge in law to a limiting
random loop-decorated surface.

FAITHFULNESS NOTE: the topology `E` is a parameter (see `SurfaceSpace`). -/
def scalingLimitExists (E : SurfaceSpace) (p : unitInterval) : Prop :=
  ∃ ν : Measure E.S, IsProbabilityMeasure ν ∧ FKConvergesTo E p ν

/-- An interface for Liouville quantum gravity surfaces decorated by conformal loop ensembles:
`IsLQGCLE γ κ ν` says that `ν` is the law of a `γ`-LQG surface decorated by an independent
`CLE_κ`, viewed in the surface space `S`.

FAITHFULNESS NOTE: LQG and CLE are not available in Mathlib; the predicate is abstract. -/
structure LQGCLESpace extends SurfaceSpace where
  /-- `ν` is the law of a `CLE_κ`-decorated `γ`-LQG surface. -/
  IsLQGCLE : ℝ → ℝ → Measure S → Prop

/-- **CONJECTURE (open)** (abstract l.132, l.881, l.908). For `q ∈ (0, 4)` the limit is a
Liouville quantum gravity surface decorated by a conformal loop ensemble, with `κ ∈ (4, 8)` given
by `q = 2 + 2 cos(8π/κ)` (Duplantier, Nienhuis and others, l.881) and `γ = √(16/κ)` (l.921), and
`p = √q/(2+√q)` (l.161).

FAITHFULNESS NOTE: abstract interface `LQGCLESpace`; the topology is a parameter. -/
def lqgCLELimit (E : LQGCLESpace) : Prop :=
  ∀ q κ : ℝ, 0 < q → q < 4 → 4 < κ → κ < 8 → q = 2 + 2 * Real.cos (8 * Real.pi / κ) →
    ∀ p : unitInterval, (p : ℝ) = Real.sqrt q / (2 + Real.sqrt q) →
      ∃ ν : Measure E.S, IsProbabilityMeasure ν ∧ E.IsLQGCLE (Real.sqrt (16 / κ)) κ ν ∧
        FKConvergesTo E.toSurfaceSpace p ν

/-- An interface for loop ensembles: `embedLoops n w` is the rescaled loop configuration (the
loops of l.826) of the map encoded by `w`, and `IsCLE κ ν` says that `ν` is the law of a
`CLE_κ`.

FAITHFULNESS NOTE: neither the space of loop configurations (with its topology), nor the conformal
embedding of the planar map that produces `embedLoops`, nor `CLE_κ` is available in Mathlib; all
three are abstract fields. Statements built on this interface have content only for the intended
instantiation; a degenerate one can make them trivially true or false. -/
structure LoopSpace where
  /-- The space of loop configurations. -/
  L : Type
  [top : TopologicalSpace L]
  [meas : MeasurableSpace L]
  [borel : BorelSpace L]
  /-- The rescaled loops of the map encoded by a word. -/
  embedLoops : ℕ → List Sym → L
  /-- `ν` is the law of a conformal loop ensemble `CLE_κ`. -/
  IsCLE : ℝ → Measure L → Prop

attribute [instance] LoopSpace.top LoopSpace.meas LoopSpace.borel

/-- **CONJECTURE (open)** (l.881, conjectures of Duplantier, Nienhuis and others surveyed in
[MR2065722]). For `q ∈ (0,4)` the loops of the FK model converge to `CLE_κ`, with
`q = 2 + 2 cos(8π/κ)`, `κ ∈ (4,8)`.

FAITHFULNESS NOTE: stated for the FK planar maps of this paper (the paper's context); the original
conjectures concern FK models on fixed lattices as well. Abstract interface `LoopSpace`. -/
def fkLoopsConvergeToCLE (E : LoopSpace) : Prop :=
  ∀ q κ : ℝ, 0 < q → q < 4 → 4 < κ → κ < 8 → q = 2 + 2 * Real.cos (8 * Real.pi / κ) →
    ∀ p : unitInterval, (p : ℝ) = Real.sqrt q / (2 + Real.sqrt q) →
      ∃ ν : Measure E.L, IsProbabilityMeasure ν ∧ E.IsCLE κ ν ∧
        ∀ F : BoundedContinuousFunction E.L ℝ,
          Tendsto (fun n : ℕ => ∫ w, F (E.embedLoops n w) ∂(fkWordLaw p n)) atTop
            (𝓝 (∫ x, F x ∂ν))

/-- The Borel structure on the Gromov-Hausdorff space. -/
instance conjGHMeasurableSpace : MeasurableSpace GromovHausdorff.GHSpace := borel _

instance conjGHBorelSpace : BorelSpace GromovHausdorff.GHSpace := ⟨rfl⟩

/-- An interface for the metric structure of the random maps (l.904-912): `metricOf p n w` is the
graph metric of the map encoded by `w`, rescaled by the normalization appropriate to the parameter
`p` (`n^{-1/2}`-type in the tree phase, `n^{-1/d_γ}`-type in the LQG phase), as a point of the
Gromov-Hausdorff space, with predicates for "law of a continuum random tree" and "law of a
`γ`-LQG metric space".

FAITHFULNESS NOTE: the normalizing sequence depends on the phase (and, in the LQG phase, on
`γ(p)`), and its exact form is part of the conjecture's physics; it is therefore a `p`-dependent
field of the interface. The CRT and LQG-metric laws are abstract predicates. -/
structure MetricInterface where
  /-- The rescaled map, as a compact metric space up to isometry. -/
  metricOf : unitInterval → ℕ → List Sym → GromovHausdorff.GHSpace
  /-- `ν` is the law of a continuum random tree (branched polymer). -/
  IsCRT : Measure GromovHausdorff.GHSpace → Prop
  /-- `ν` is the law of the metric of a `γ`-LQG surface. -/
  IsLQGMetric : ℝ → Measure GromovHausdorff.GHSpace → Prop

/-- Convergence in law in the Gromov-Hausdorff topology. -/
def GHConvergesTo (I : MetricInterface) (p : unitInterval) (ν : Measure GromovHausdorff.GHSpace) :
    Prop :=
  ∀ F : BoundedContinuousFunction GromovHausdorff.GHSpace ℝ,
    Tendsto (fun n : ℕ => ∫ w, F (I.metricOf p n w) ∂(fkWordLaw p n)) atTop (𝓝 (∫ x, F x ∂ν))

/-- **CONJECTURE (physics heuristic)** (l.904). The `p = 1/2` transition is the transition
between the branched-polymer (continuum random tree) phase for `p > 1/2` and the Liouville quantum
gravity phase for `p < 1/2`.

FAITHFULNESS NOTE: "phase" is read as the metric scaling limit. The normalization is
phase-dependent and is supplied by `metricOf p` (see `MetricInterface`); with a single
`p`-independent normalization the two halves could not hold simultaneously. In the LQG phase `γ`
is tied to `p` by the matching of l.921: `p = √q/(2+√q)`, `q = 2 + 2 cos(8π/κ)`, `κ ∈ (4, 8]`,
`γ = √(16/κ)`. The CRT and LQG-metric laws are abstract predicates. -/
def branchedPolymerTransition (I : MetricInterface) : Prop :=
  (∀ p : unitInterval, 1 / 2 < (p : ℝ) →
      ∃ ν, IsProbabilityMeasure ν ∧ I.IsCRT ν ∧ GHConvergesTo I p ν) ∧
    (∀ (p : unitInterval) (κ : ℝ), (p : ℝ) < 1 / 2 → 4 < κ → κ ≤ 8 →
      (p : ℝ) = Real.sqrt (2 + 2 * Real.cos (8 * Real.pi / κ)) /
        (2 + Real.sqrt (2 + 2 * Real.cos (8 * Real.pi / κ))) →
      ∃ ν, IsProbabilityMeasure ν ∧ I.IsLQGMetric (Real.sqrt (16 / κ)) ν ∧ GHConvergesTo I p ν)

/-! ## Bottlenecks (l.562, l.906) -/

/-- The density of bottleneck sizes: `K ≤ m` such that `X(m_-,0)` consists of `K` burgers,
`X(1,m_+)` of `K` orders, and `X(m_-,m_+) = ∅` (the match-up lengths of the proof of P4,
`bottleneckSet`). A bottleneck of size `K` is a loop of length one around the origin at
tree-depth `K` (l.906). -/
def BottleneckDensityPositive (p : unitInterval) : Prop :=
  ∀ᵐ X ∂(mu p), ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
    c * m ≤ ({K | K ∈ bottleneckSet X ∧ K ≤ m}.ncard : ℝ)

/-- **CLAIM (heuristic)** (l.562, l.906). When `p > 1/2` the infinite random surface has
infinitely many small bottlenecks surrounding the origin; more precisely a positive fraction of the
points along a branch of the tree or the dual tree correspond to length-one loops that are
bottlenecks.

FAITHFULNESS NOTE: the paper says this is "implied" by Proposition `p.bottleneck` (whose proof
shows that match-up lengths form a renewal sequence with finite mean gaps); we state the density of
match-up lengths along the branch `X(-∞,0)`. -/
def bottlenecksPositiveFraction : Prop :=
  ∀ p : unitInterval, 1 / 2 < (p : ℝ) → BottleneckDensityPositive p

/-- **OPEN PROBLEM** (l.906: "We do not know whether this remains true when `p = 1/2`"). -/
def bottlenecksAtCritical : Prop :=
  ∀ p : unitInterval, (p : ℝ) = 1 / 2 → BottleneckDensityPositive p

/-! ## The case `p = 1` (l.347) -/

/-- **CLAIM (heuristic)** (l.347-348). When `p = 1`, `|𝒞_n|` has order `n^{1/2}` while `|𝒟_n|`
has order `n^{1/4}`: there are constants `0 < c ≤ C` with `c n^{1/4} ≤ E|𝒟_n| ≤ C n^{1/4}`.

FAITHFULNESS NOTE: "has order `n^{1/4}`" is read as two-sided bounds on the first absolute
moment. The paper's argument is a sketch (conditioning on the count walk and independent coin
tosses). -/
def pOneDiscrepancyQuarter : Prop :=
  ∀ p : unitInterval, (p : ℝ) = 1 → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ ∫ X, |(Dwalk X n : ℝ)| ∂(mu p) ∧
      ∫ X, |(Dwalk X n : ℝ)| ∂(mu p) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 4)

/-! ## Cited background results -/

/-- The empirical distribution of a finite sequence in `Fin k`. -/
def empirical {k n : ℕ} (z : Fin n → Fin k) : Fin k → ℝ :=
  fun j => ((Finset.univ.filter fun i => z i = j).card : ℝ) / n

/-- **BACKGROUND (cited, not proved in this paper)**: Cramér's theorem for a finite alphabet
(l.888, [dembo2009large]). If `Z_1, Z_2, …` are i.i.d. with law `a` on `{1, …, k}` and `A` is a
neighborhood of `a`, then `P(u^n ∉ A)` decays exponentially. -/
def cramerFinite : Prop :=
  ∀ (k : ℕ) (a : PMF (Fin k)) (A : Set (Fin k → ℝ)), IsOpen A → (fun j => (a j).toReal) ∈ A →
    ∃ C c : ℝ, 0 < c ∧ ∀ n : ℕ,
      (Measure.pi fun _ : Fin n => a.toMeasure) {z | empirical z ∉ A} ≤
        ENNReal.ofReal (C * Real.exp (-c * n))

/-- **BACKGROUND (cited, not proved in this paper)**: the optional stopping theorem for
supermartingales bounded below and possibly unbounded (a.s. finite) stopping times (l.357):
`E[X_K] ≤ E[X_0]`.

FAITHFULNESS NOTE: the paper writes "martingale (or supermartingale) whose values are bounded
below" and an "arbitrary stopping time"; `X_K` only makes sense on `K < ∞`, so we assume `K` is
`ℕ`-valued. With a lower bound `b` the value `E[X_K]` is written as `b + ∫⁻ (X_K - b)` to allow
`+∞`. -/
def optionalStoppingBoundedBelow : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (K : Ω → ℕ) (b : ℝ),
    Supermartingale X ℱ P → (∀ n ω, b ≤ X n ω) → IsStoppingTime ℱ (fun ω => (K ω : WithTop ℕ)) →
      ∫⁻ ω, ENNReal.ofReal (X (K ω) ω - b) ∂P ≤ ENNReal.ofReal (∫ ω, X 0 ω ∂P - b)

/-- **BACKGROUND (cited, not proved in this paper)**: the zero-one law for translation-invariant
events of an i.i.d. sequence (ergodicity of the Bernoulli shift, l.285, [georgii2011gibbs]). -/
def shiftInvariantZeroOne : Prop :=
  ∀ (p : unitInterval) (A : Set Seq), MeasurableSet A → shiftSeq ⁻¹' A = A →
    mu p A = 0 ∨ mu p A = 1

/-- The (unnormalized) weight of a nearest-neighbour path `v` of length `n` from `a_0 = 1` under
the Doob `h`-transform of simple random walk by `h(a) = a` (the walk "conditioned to stay
positive", l.718-720): `a_n · 2^{-n}` if the path stays positive, `0` otherwise. -/
def hTransformWeight {n : ℕ} (v : Fin n → Bool) : ℝ :=
  let a : ℕ → ℤ := fun j => 1 + ∑ i : Fin n, if (i : ℕ) < j then (if v i then 1 else -1) else 0
  if ∀ j ≤ n, 0 < a j then (a n : ℝ) * (1 / 2) ^ n else 0

/-- The endpoint `a_n` of the path `v`. -/
def hTransformEnd {n : ℕ} (v : Fin n → Bool) : ℤ :=
  1 + ∑ i : Fin n, if v i then 1 else -1

/-- **BACKGROUND (cited as "well known", l.720)**: the walk conditioned to stay positive, rescaled
by `n^{-1/2}`, converges to the three-dimensional Bessel process. We state the one-time marginal
used in the paper (e.muncoudelta): `n^{-1/2} a_n` converges in law to `BES³(1)`, i.e. to the norm of
a standard Gaussian vector in `ℝ³`, with density `√(2/π) x² e^{-x²/2}` on `(0, ∞)`.

FAITHFULNESS NOTE: the paper states process-level convergence; only the time-`1` marginal (which is
what e.muncoudelta uses) is stated. -/
def besselThreeMarginal : Prop :=
  ∀ F : BoundedContinuousFunction ℝ ℝ,
    Tendsto (fun n : ℕ => ∑ v : Fin n → Bool,
        hTransformWeight v * F ((hTransformEnd v : ℝ) / Real.sqrt n)) atTop
      (𝓝 (∫ x in Set.Ioi (0 : ℝ),
        F x * (Real.sqrt (2 / Real.pi) * x ^ 2 * Real.exp (-x ^ 2 / 2))))

/-- **BACKGROUND (cited, not proved in this paper)** (l.884, Gwynne-Sun [finitevolumeestimates]):
`μ{X(1,2n) = ∅}` decays like a negative power of `n`.

FAITHFULNESS NOTE: the exact exponent (a function of `p` derived by Gwynne and Sun) is not
reproduced; we state the existence of a power-law exponent. The paper's sentence is unqualified,
but the cited result covers (as far as we can tell) the regime `p ∈ (0, 1/2)`, and `p = 0` is
classical (`θ = 3`, two independent Dyck paths). We therefore state it only for `p ∈ [0, 1/2)`;
the range `p ∈ [1/2, 1)` is not claimed here. -/
def returnProbabilityPowerLaw : Prop :=
  ∀ p : unitInterval, (p : ℝ) < 1 / 2 → ∃ θ : ℝ, 0 < θ ∧
    Tendsto (fun n : ℕ => Real.log (mu p {X | window X 1 (2 * n) = Reduced.empty}).toReal /
      Real.log n) atTop (𝓝 (-θ))

/-- **BACKGROUND (cited, not proved in this paper)** (l.881, Fortuin-Kasteleyn / Edwards-Sokal,
[0305-4470-9-3-009], [MR2065722]): the FK random-cluster model is related to the `q`-state Potts
model. Precisely, for an integer `q ≥ 1` and every planar map, the Potts partition function
`∑_{colourings} ∏_{edges uv} e^{β 1[c(u) = c(v)]}` equals the FK partition function
`∑_T (e^β - 1)^{|T|} q^{#components(T)}`.

FAITHFULNESS NOTE: the paper only says "related to"; we state the standard FK representation
identity. Each edge appears as two darts, so each dart carries `β/2`. -/
def fkPottsIdentity : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] (M : CombMap D), M.IsPlanar →
    ∀ (q : ℕ), 1 ≤ q → ∀ β : ℝ,
      (∑' c : (Quot fun d d' : D => M.σ d = d') → Fin q,
        ∏ d : D, Real.exp (β / 2 * if c (Quot.mk _ d) = c (Quot.mk _ (M.α d)) then 1 else 0)) =
      ∑ T ∈ (Finset.univ : Finset (Finset D)).filter (fun T => ∀ d ∈ T, M.α d ∈ T),
        (Real.exp β - 1) ^ (T.card / 2) * (q : ℝ) ^ M.numComponents T

/-! ### Uniform random quadrangulations, concretely (l.912) -/

/-- The darts of a planar map with `n` edges. -/
abbrev QDart (n : ℕ) : Type := Fin n × Bool

/-- The standard edge involution on `QDart n`: the two darts of edge `k` are `(k, false)` and
`(k, true)`. -/
def stdAlpha (n : ℕ) : Equiv.Perm (QDart n) :=
  ⟨fun x => (x.1, !x.2), fun x => (x.1, !x.2), fun x => by simp, fun x => by simp⟩

open Classical in
/-- Rooted planar maps with `n` edges, as rotations `σ` (with the fixed edge involution) together
with a root dart. -/
def rootedPlanarMaps (n : ℕ) : Finset (Equiv.Perm (QDart n) × QDart n) :=
  Finset.univ.filter fun x => (⟨x.1, stdAlpha n⟩ : CombMap (QDart n)).IsPlanar

/-- The metric `c · d_G` on the vertices of a connected graph. -/
def graphMetricSpace {V : Type} (G : SimpleGraph V) (hG : G.Connected) (c : ℝ) (hc : 0 < c) :
    MetricSpace V where
  dist u v := c * G.dist u v
  dist_self u := by simp
  dist_comm u v := by simp only [SimpleGraph.dist_comm]
  dist_triangle u v w := by
    have := hG.dist_triangle (u := u) (v := v) (w := w)
    have h : ((G.dist u w : ℕ) : ℝ) ≤ (G.dist u v : ℝ) + (G.dist v w : ℝ) := by exact_mod_cast this
    nlinarith
  eq_of_dist_eq_zero {u v} h := by
    have h' : G.dist u v = 0 := by
      have : (G.dist u v : ℝ) = 0 := by
        rcases mul_eq_zero.1 h with h | h
        · exact absurd h hc.ne'
        · exact h
      exact_mod_cast this
    exact ((hG.preconnected u v).dist_eq_zero_iff).1 h'

/-- The scaling factor `(9/(8n))^{1/4}` (with `n` replaced by `max n 1`, which changes nothing for
`n ≥ 1`). -/
def quadScale (n : ℕ) : ℝ := (9 / (8 * (max (n : ℝ) 1))) ^ ((1 : ℝ) / 4)

lemma quadScale_pos (n : ℕ) : 0 < quadScale n :=
  Real.rpow_pos_of_pos (by positivity) _

open Classical in
/-- The quadrangulation `Q(M)` of the rooted map `x`, with its graph distance rescaled by
`(9/(8n))^{1/4}`, as a point of the Gromov-Hausdorff space (junk value off planar maps). -/
def quadGH (n : ℕ) (x : Equiv.Perm (QDart n) × QDart n) : GromovHausdorff.GHSpace :=
  let M : CombMap (QDart n) := ⟨x.1, stdAlpha n⟩
  if h : (M.quad.edgeGraph Finset.univ).Connected then
    letI := graphMetricSpace (M.quad.edgeGraph Finset.univ) h (quadScale n) (quadScale_pos n)
    haveI : CompactSpace (Vert M.quad) := Finite.compactSpace
    haveI : Nonempty (Vert M.quad) := h.nonempty
    GromovHausdorff.toGHSpace (Vert M.quad)
  else default

/-- `E[F(rescaled Q(M))]` for a uniform rooted planar map `M` with `n` edges. -/
def uniformQuadExpect (n : ℕ) (F : GromovHausdorff.GHSpace → ℝ) : ℝ :=
  (∑ x ∈ rootedPlanarMaps n, F (quadGH n x)) / (rootedPlanarMaps n).card

/-- An interface for the Brownian map and LQG metrics (l.912): `brownianMap` is the law of the
Brownian map; `lqgMetric γ` is the law of the metric of a `γ`-LQG sphere, if it exists.

FAITHFULNESS NOTE: the Brownian map and LQG metrics are not available in Mathlib and are
abstract fields; in particular `lqgMetric` is an `Option`, so whether it is `some` is decided by
the instantiation (see `lqgHasCanonicalMetric`). The uniform random quadrangulation, by contrast,
is defined concretely (`uniformQuadExpect`). -/
structure BrownianMapInterface where
  /-- Law of the Brownian map. -/
  brownianMap : Measure GromovHausdorff.GHSpace
  /-- Whether `γ`-LQG has a canonical metric, and its law. -/
  lqgMetric : ℝ → Option (Measure GromovHausdorff.GHSpace)

/-- **BACKGROUND (cited, not proved in this paper)** (l.912, Miermont, Le Gall): uniform random
quadrangulations with `n` faces, with graph distances rescaled by `(9/(8n))^{1/4}`, converge in
law in the Gromov-Hausdorff topology to the Brownian map.

FAITHFULNESS NOTE: the uniform quadrangulation is concrete: `Q(M)` (`CombMap.quad`, U8) for `M`
uniform among the rooted planar maps with `n` edges, encoded as rotations on `Fin n × Bool` with a
fixed edge involution and a root dart. Uniformity over such labelled pairs equals uniformity over
isomorphism classes of rooted maps because rooted maps have no non-trivial automorphisms (each
class has `2^n n!` labellings); by U8, `Q(M)` is then a uniform rooted quadrangulation with `n`
faces. These two standard facts are used in the reading but not proved here. Only the Brownian map
is abstract. -/
def quadrangulationsToBrownianMap (I : BrownianMapInterface) : Prop :=
  ∀ F : BoundedContinuousFunction GromovHausdorff.GHSpace ℝ,
    Tendsto (fun n : ℕ => uniformQuadExpect n F) atTop (𝓝 (∫ x, F x ∂I.brownianMap))

/-- **OPEN PROBLEM** (l.912, footnote): LQG surfaces have a canonical metric space structure.

FAITHFULNESS NOTE: this is a placeholder and is vacuous by construction: `lqgMetric` is an
`Option`-valued field, so the instantiation decides the answer. A meaningful version needs the
LQG field and its approximating distances (e.g. Liouville first-passage percolation) as data, with
existence and non-triviality of the limit as the statement. (The problem was solved after the
paper, by Ding-Dubédat-Dunlap-Falconet and Gwynne-Miller.) -/
def lqgHasCanonicalMetric (I : BrownianMapInterface) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 2 → (I.lqgMetric γ).isSome

/-- **CONJECTURE (open)** (l.912): the Brownian map is equivalent, as a metric space, to the LQG
surface with `γ = √(8/3)`. -/
def brownianMapIsLQG (I : BrownianMapInterface) : Prop :=
  I.lqgMetric (Real.sqrt (8 / 3)) = some I.brownianMap

/-- An interface for the KPZ formula (l.910): `euclideanExponent A` and `quantumExponent γ A` are
the Euclidean and quantum (`γ`-LQG) scaling exponents of a fractal set `A` in a class `𝒜`.

FAITHFULNESS NOTE: the class of fractals and both exponents are abstract fields (the quantum
exponent needs the LQG measure, which is not in Mathlib), so `kpzFormula` holds or fails according
to the instantiation; it records the form of the formula only. -/
structure KPZInterface where
  /-- The class of (random) fractal sets considered. -/
  Frac : Type
  /-- Euclidean scaling exponent `x`. -/
  euclideanExponent : Frac → ℝ
  /-- Quantum scaling exponent `Δ`. -/
  quantumExponent : ℝ → Frac → ℝ

/-- **BACKGROUND (cited, not proved in this paper)** (l.910, Knizhnik-Polyakov-Zamolodchikov,
proved in [2008arXiv0808.1560D, MR2501276]): the KPZ formula `x = (γ²/4) Δ² + (1 - γ²/4) Δ`.

FAITHFULNESS NOTE: the exponents and the class of fractals are abstract (the precise
Duplantier-Sheffield and Rhodes-Vargas formulations are in terms of LQG measures). -/
def kpzFormula (I : KPZInterface) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 2 → ∀ A : I.Frac,
    I.euclideanExponent A = γ ^ 2 / 4 * I.quantumExponent γ A ^ 2 +
      (1 - γ ^ 2 / 4) * I.quantumExponent γ A

/-- An interface for CLE-decorated LQG (l.918-921): `drivingLaw γ κ T` is the law, on
`C([-T,T], ℝ²)`, of the exploration driving function (left and right boundary length changes) of
a `γ`-LQG cone decorated by an independent space-filling `SLE_{κ}` / `CLE_κ` exploration.

FAITHFULNESS NOTE: these objects are not in Mathlib; the law is an abstract field. -/
structure MatingInterface where
  /-- Law of the exploration driving function on `[-T, T]`. -/
  drivingLaw : ℝ → ℝ → (T : ℝ) → Measure C(Set.Icc (-T) T, ℝ × ℝ)

/-- **BACKGROUND (cited, not proved in this paper)** (l.918-921, Duplantier-Miller-Sheffield
[dms2014mating]): with `p ∈ [0, 1/2)`, `q ∈ [0, 4)`, `κ ∈ (4, 8]`, `γ ∈ [√2, 2)` matched by
`q = 2 + 2 cos(8π/κ)`, `γ = √(16/κ)`, `p = √q/(2+√q)`, the driving function of CLE-decorated LQG
has, up to a constant normalization `c` (equivalently, by Brownian scaling, a constant time
change), the law of the limit `(B¹_{αt}, B²_t)` of Theorem T1
(after the linear change of coordinates `(L, R) = ((B²+B¹)/2, (B²-B¹)/2)`, which we absorb by
stating it in the `(𝒟, 𝒞)` coordinates). -/
def matingOfTrees (I : MatingInterface) : Prop :=
  ∀ κ : ℝ, 4 < κ → κ ≤ 8 → ∀ T : ℝ, 0 < T →
    ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (B : Fin 4 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (B i) P') →
      iIndepFun (fun i ω => fun t => B i t ω) P' →
      let q := 2 + 2 * Real.cos (8 * Real.pi / κ)
      let p := Real.sqrt q / (2 + Real.sqrt q)
      ∃ c : ℝ, 0 < c ∧
        I.drivingLaw (Real.sqrt (16 / κ)) κ T = P'.map (fun ω => c • bmLimitPath B (alpha p) T ω)

end Sheffield.Conjectures
