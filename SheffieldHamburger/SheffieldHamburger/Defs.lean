/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import Mathlib

/-!
# Foundational definitions for Sheffield, "Quantum gravity and inventory accumulation"

Line numbers refer to `source/hamburger.tex`. Labels refer to `blueprint.md`.

* The alphabet `Θ = {C, H, c, h, F}` (l.180) is `Sym`. The paper writes `F` as `\x`.
* Reduced words (l.185) are `Reduced`. `reduce` is the paper's inductive construction of `W̄`
  (l.193). `reduceRight` is its right-to-left analogue (l.221-237).
* The presented monoid `𝒢` (l.182-185) is `G := PresentedMonoid Rel`.
* Bi-infinite words `X : ℤ → Θ` are `Seq`. `window X a b` is `X(a,b)` (l.196).
* The match relation (l.249) is `IsMatch`, `phi` is `φ` (with `none` meaning `±∞`),
  `Y` is the resolved word (l.317), `Cwalk`/`Dwalk` are `𝒞_n`/`𝒟_n` (Definition `andef`, l.323).
* Embedded stacks (Section 3.4, l.594-598) are `EStack`.
* The measure `μ` (l.242-244) is `mu p`, built with `Measure.infinitePi`.

All definitions are total. Objects that the paper only defines almost surely (`φ`, `Y`, `J`, `K`)
are given junk values off the relevant events. We document each one.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield

/-! ## The alphabet -/

/-- The two burger types: cheeseburger `C` and hamburger `H`. -/
inductive Burger
  | C
  | H
  deriving DecidableEq, Repr

instance : Fintype Burger := ⟨{.C, .H}, fun x => by cases x <;> simp⟩

namespace Burger

/-- Swap hamburgers and cheeseburgers. -/
def swap : Burger → Burger
  | C => H
  | H => C

/-- The horizontal component of the upward edge representing a burger in the embedded stack
picture (Figure `stackchange`, l.303). A cheeseburger is an up-left edge and a hamburger is an
up-right edge. -/
def dx : Burger → ℤ
  | C => -1
  | H => 1

end Burger

/-- The alphabet `Θ = {C, H, c, h, F}` (l.180). `burger b` is a burger of type `b`, `order b`
is an order for type `b` (written `\ch`, `\h` in the paper), and `flex` is the flexible order
`F` (written `\x`). -/
inductive Sym
  | burger (b : Burger)
  | order (b : Burger)
  | flex
  deriving DecidableEq, Repr

instance : Fintype Sym :=
  ⟨{.burger .C, .burger .H, .order .C, .order .H, .flex}, fun x => by
    rcases x with (_ | _) | (_ | _) | _ <;> simp⟩

/-- Order symbols, `{c, h, F}`, as stored in the order list of a reduced word. -/
inductive Demand
  | ord (b : Burger)
  | flex
  deriving DecidableEq, Repr

instance : Fintype Demand :=
  ⟨{.ord .C, .ord .H, .flex}, fun x => by rcases x with (_ | _) | _ <;> simp⟩

namespace Demand

/-- The symbol of an order. -/
def toSym : Demand → Sym
  | ord b => .order b
  | flex => .flex

/-- `o.fills b` holds iff the order `o` can be filled by a burger of type `b`. -/
def fills : Demand → Burger → Bool
  | ord b, b' => b == b'
  | flex, _ => true

end Demand

namespace Sym

/-- Is the symbol a burger (`C` or `H`)? -/
def isBurger : Sym → Bool
  | burger _ => true
  | _ => false

/-- Is the symbol the flexible order `F`? -/
def isFlex : Sym → Bool
  | flex => true
  | _ => false

/-- The H/C swap on symbols. It fixes `F`. -/
def swap : Sym → Sym
  | burger b => burger b.swap
  | order b => order b.swap
  | flex => flex

/-- Net burger count of one symbol (`\cou`, l.321). It is `+1` for burgers and `-1` for orders. -/
def cnt : Sym → ℤ
  | burger _ => 1
  | _ => -1

/-- Net discrepancy of one symbol (`\dis`, l.321): `#{H, c} - #{C, h}`.
The paper defines `\dis` only on words with no `F`. Here we use the junk value `disc F = 0`. -/
def disc : Sym → ℤ
  | burger .H => 1
  | burger .C => -1
  | order .C => 1
  | order .H => -1
  | flex => 0

/-- Step of the `{H, h}` projection used in the Mullin correspondence (l.810): the first lattice
coordinate goes up on `H` and down on `h`. -/
def hStep : Sym → Option DyckStep
  | burger .H => some .U
  | order .H => some .D
  | _ => none

/-- Step of the `{C, c}` projection (l.810): the second lattice coordinate goes up on `C` and
down on `c`. -/
def cStep : Sym → Option DyckStep
  | burger .C => some .U
  | order .C => some .D
  | _ => none

/-- Increment of the first coordinate of the Mullin lattice walk (l.810): `+1` on `H`, `-1` on
`h`, and `0` otherwise. -/
def hVal : Sym → ℤ
  | burger .H => 1
  | order .H => -1
  | _ => 0

/-- Increment of the second coordinate of the Mullin lattice walk (l.810): `+1` on `C`, `-1` on
`c`, and `0` otherwise. -/
def cVal : Sym → ℤ
  | burger .C => 1
  | order .C => -1
  | _ => 0

end Sym

/-- Net burger count `\cou(W)` of a word (l.321). -/
def cntW (w : List Sym) : ℤ := (w.map Sym.cnt).sum

/-- Net discrepancy `\dis(W)` of a word (l.321). It is only meaningful for words with no `F`
(here `F` contributes the junk value `0`). -/
def discW (w : List Sym) : ℤ := (w.map Sym.disc).sum

/-! ## List helpers -/

/-- Remove the *last* element satisfying `P`, returning it together with the remaining list.
Returns `none` if there is no such element. -/
def extractLast {α : Type*} (P : α → Bool) : List α → Option (α × List α)
  | [] => none
  | a :: l =>
    match extractLast P l with
    | some (x, l') => some (x, a :: l')
    | none => if P a then some (a, l) else none

/-- Remove the *first* element satisfying `P`, returning it together with the remaining list.
Returns `none` if there is no such element. -/
def extractFirst {α : Type*} (P : α → Bool) : List α → Option (α × List α)
  | [] => none
  | a :: l =>
    if P a then some (a, l)
    else
      match extractFirst P l with
      | some (x, l') => some (x, a :: l')
      | none => none

/-! ## Reduced words and the reduction map (Section 2.1) -/

/-- A reduced word (l.185): a list of orders followed by a list of burgers. The burger list is
ordered bottom to top, so its last element is the top of the stack. -/
structure Reduced where
  /-- Unfulfilled orders, in order of appearance (left to right). -/
  orders : List Demand
  /-- Unconsumed burgers, in order of appearance. The last element is the top of the stack. -/
  burgers : List Burger
  deriving DecidableEq, Repr

namespace Reduced

/-- The empty reduced word `∅`. -/
def empty : Reduced := ⟨[], []⟩

/-- The word in `Θ` represented by a reduced word: orders followed by burgers. -/
def toWord (r : Reduced) : List Sym := r.orders.map Demand.toSym ++ r.burgers.map Sym.burger

/-- Length `|W|` of a reduced word. -/
def length (r : Reduced) : ℕ := r.orders.length + r.burgers.length

/-- Process an order against a reduced word: excise the rightmost burger that fills it, or
append the order to the order list if there is none (l.193). -/
def fill (r : Reduced) (o : Demand) : Reduced :=
  match extractLast o.fills r.burgers with
  | some (_, s') => ⟨r.orders, s'⟩
  | none => ⟨r.orders ++ [o], r.burgers⟩

/-- One step of the paper's inductive construction of `W̄` (l.193): `W̄ ↦ \overline{W x}`. -/
def step (r : Reduced) : Sym → Reduced
  | .burger b => ⟨r.orders, r.burgers ++ [b]⟩
  | .order b => r.fill (.ord b)
  | .flex => r.fill .flex

/-- One step of the right-to-left construction (l.237): `W̄ ↦ \overline{x W}`. A new order is
added on the left of the order list. A new burger annihilates the *leftmost* order it can fill,
or is added on the left of the burger list if there is none. -/
def stepLeft : Sym → Reduced → Reduced
  | .burger b, r =>
    match extractFirst (fun o : Demand => o.fills b) r.orders with
    | some (_, os') => ⟨os', r.burgers⟩
    | none => ⟨r.orders, b :: r.burgers⟩
  | .order b, r => ⟨.ord b :: r.orders, r.burgers⟩
  | .flex, r => ⟨.flex :: r.orders, r.burgers⟩

end Reduced

/-- The reduced word `W̄` of a finite word `W` (l.193), computed by a left fold of `step`. -/
def reduce (w : List Sym) : Reduced := w.foldl Reduced.step Reduced.empty

/-- The right-to-left reduction (l.221-237), computed by a right fold of `stepLeft`. -/
def reduceRight (w : List Sym) : Reduced := w.foldr Reduced.stepLeft Reduced.empty

/-- A word in `Θ` is *reduced* (l.185) if no burger appears to the left of any order. -/
def IsReducedWord (w : List Sym) : Prop :=
  ∀ i j (hi : i < w.length) (hj : j < w.length), i < j →
    w[i].isBurger = true → w[j].isBurger = true

/-- The six defining relations of the semigroup `𝒢` (l.183-185). There are four "order
fulfillment" relations `Cc = Hh = CF = HF = ∅` and two "commutativity" relations `Ch = hC`
and `Hc = cH`. -/
inductive Rel : FreeMonoid Sym → FreeMonoid Sym → Prop
  | fulfill (b : Burger) :
      Rel (FreeMonoid.of (.burger b) * FreeMonoid.of (.order b)) 1
  | fulfillFlex (b : Burger) :
      Rel (FreeMonoid.of (.burger b) * FreeMonoid.of .flex) 1
  | commCh :
      Rel (FreeMonoid.of (.burger .C) * FreeMonoid.of (.order .H))
        (FreeMonoid.of (.order .H) * FreeMonoid.of (.burger .C))
  | commHc :
      Rel (FreeMonoid.of (.burger .H) * FreeMonoid.of (.order .C))
        (FreeMonoid.of (.order .C) * FreeMonoid.of (.burger .H))

/-- The semigroup (monoid) `𝒢` of words modulo the six relations (l.182). -/
abbrev G : Type := PresentedMonoid Rel

/-- The class in `𝒢` of a finite word. -/
def toG (w : List Sym) : G := PresentedMonoid.mk Rel (FreeMonoid.ofList w)

/-! ## Finite matchings (stack simulation with indices) -/

/-- State of the index-tracking stack simulation. It is used to define the match relation on a
finite word ("a day in the life of the restaurant", l.249). -/
structure MState where
  /-- Unmatched orders so far, with their positions. -/
  orders : List (ℕ × Demand)
  /-- Unconsumed burgers so far, with their positions. The last element is the top. -/
  stack : List (ℕ × Burger)
  /-- Matched pairs `(burger position, order position)` found so far. -/
  pairs : List (ℕ × ℕ)

namespace MState

/-- Initial state. -/
def init : MState := ⟨[], [], []⟩

/-- Process an order at position `i`. -/
def fill (s : MState) (i : ℕ) (o : Demand) : MState :=
  match extractLast (fun q : ℕ × Burger => o.fills q.2) s.stack with
  | some ((j, _), st') => ⟨s.orders, st', s.pairs ++ [(j, i)]⟩
  | none => ⟨s.orders ++ [(i, o)], s.stack, s.pairs⟩

/-- Process the symbol `x` at position `i`. -/
def step (s : MState) (xi : Sym × ℕ) : MState :=
  match xi with
  | (.burger b, i) => ⟨s.orders, s.stack ++ [(i, b)], s.pairs⟩
  | (.order b, i) => s.fill i (.ord b)
  | (.flex, i) => s.fill i .flex

end MState

/-- Run the index-tracking stack simulation on a finite word. Positions are 0-based. -/
def matchRun (w : List Sym) : MState := w.zipIdx.foldl MState.step MState.init

/-- `FinMatch w i j`: in the finite word `w`, the burger at position `i` is consumed by the
order at position `j`. -/
def FinMatch (w : List Sym) (i j : ℕ) : Prop := (i, j) ∈ (matchRun w).pairs

/-- Position `i` of `w` is matched (to some other position) within `w`. -/
def FinMatched (w : List Sym) (i : ℕ) : Prop := ∃ j, FinMatch w i j ∨ FinMatch w j i

/-! ## Bi-infinite words -/

/-- A bi-infinite word `X : ℤ → Θ`. These are the points of the space `Ω` (l.244). -/
abbrev Seq : Type := ℤ → Sym

/-- The finite word `X(a) X(a+1) … X(b)`. It is empty if `b < a`. -/
def segment (X : Seq) (a b : ℤ) : List Sym :=
  (List.range (b - a + 1).toNat).map (fun i => X (a + i))

/-- `X(a,b) := \overline{X(a) … X(b)}` (l.196). It is `∅` if `b < a`, matching the convention
`Y(1,0) = ∅` (l.323). -/
def window (X : Seq) (a b : ℤ) : Reduced := reduce (segment X a b)

/-- The match relation `m = φ(n)`, `n = φ(m)` for `m < n` (l.249). We use the equivalent
characterization given there: `X(m)` is a burger of type `b`, and `n` is the least integer `> m`
for which `X(m,n)` contains no burger of type `b`. Statement U2 relates this to the
"day in the life" (finite matching) definition. -/
def IsMatch (X : Seq) (m n : ℤ) : Prop :=
  m < n ∧ ∃ b, X m = .burger b ∧ b ∉ (window X m n).burgers ∧
    ∀ n', m < n' → n' < n → b ∈ (window X m n').burgers

/-- `m` and `n` are a match, in either order. -/
def Matched (X : Seq) (m n : ℤ) : Prop := IsMatch X m n ∨ IsMatch X n m

open scoped Classical in
/-- The match function `φ` (l.249, l.262). `some n` means `φ(m) = n`. `none` means `φ(m) = +∞`
(for a burger) or `φ(m) = -∞` (for an order); which one is determined by the type of `X m`. -/
def phi (X : Seq) (m : ℤ) : Option ℤ :=
  if h : ∃ n, Matched X m n then some h.choose else none

/-- The resolved symbol `Y(n)` (l.317). Each `F` is replaced by `c` or `h` according to the type
of the burger it consumed. Junk value: an `F` with no match (a `μ`-null event, by P2) stays `F`. -/
def Y (X : Seq) (n : ℤ) : Sym :=
  match X n with
  | .flex =>
    match phi X n with
    | some m =>
      match X m with
      | .burger b => .order b
      | _ => .flex
    | none => .flex
  | s => s

/-- Two-sided partial sums of `f`, normalized by `walk f 0 = 0` and
`walk f n - walk f (n-1) = f n` for all `n ∈ ℤ`. -/
def walk (f : ℤ → ℤ) (n : ℤ) : ℤ :=
  if 0 ≤ n then ∑ k ∈ Finset.Ioc 0 n, f k else -∑ k ∈ Finset.Ioc n 0, f k

/-- `𝒞_n` (Definition `andef`, l.323): `𝒞_0 = 0`, `𝒞_n - 𝒞_{n-1} = \cou(Y(n))`. -/
def Cwalk (X : Seq) (n : ℤ) : ℤ := walk (fun k => (Y X k).cnt) n

/-- `𝒟_n` (Definition `andef`, l.323): `𝒟_0 = 0`, `𝒟_n - 𝒟_{n-1} = \dis(Y(n))`. -/
def Dwalk (X : Seq) (n : ℤ) : ℤ := walk (fun k => (Y X k).disc) n

/-- `A_n = (𝒟_n, 𝒞_n)` at integer times (l.325). -/
def Aint (X : Seq) (n : ℤ) : ℝ × ℝ := ((Dwalk X n : ℝ), (Cwalk X n : ℝ))

/-- Piecewise linear interpolation of an integer-indexed path. -/
def linInterp (a : ℤ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (1 - Int.fract t) • a ⌊t⌋ + Int.fract t • a (⌊t⌋ + 1)

/-- `A_t` for real `t`, by piecewise linear interpolation (l.325). -/
def Apath (X : Seq) (t : ℝ) : ℝ × ℝ := linInterp (Aint X) t

/-- `max 0 (min x 1)`. -/
def clamp01 (x : ℝ) : ℝ := max 0 (min x 1)

/-- A manifestly continuous finite-sum formula for piecewise linear interpolation. It agrees
with `linInterp a t` whenever `|t| ≤ L` (statement `interpSum_eq_linInterp`). -/
def interpSum (a : ℤ → ℝ × ℝ) (L : ℕ) (t : ℝ) : ℝ × ℝ :=
  a 0 + ∑ k ∈ Finset.range L, clamp01 (t - k) • (a (k + 1) - a k)
    - ∑ k ∈ Finset.range L, clamp01 (-t - k) • (a (-(k : ℤ)) - a (-(k : ℤ) - 1))

lemma continuous_clamp01 : Continuous clamp01 := by
  unfold clamp01; fun_prop

lemma continuous_interpSum (a : ℤ → ℝ × ℝ) (L : ℕ) : Continuous (interpSum a L) := by
  unfold interpSum
  have := continuous_clamp01
  fun_prop

/-- The rescaled path `t ↦ ε A_{t/ε²}` on `[-T, T]`, as an element of `C([-T,T], ℝ²)` (the
space carrying the `L^∞` metric of Theorem `t.brownianlimit`, l.334). It is built from
`interpSum` with a horizon large enough that it agrees with `ε • Apath X (t/ε²)` (statement
`rescaledPath_apply`). -/
def rescaledPath (X : Seq) (ε T : ℝ) : C(Set.Icc (-T) T, ℝ × ℝ) where
  toFun t := ε • interpSum (Aint X) (⌈T / ε ^ 2⌉₊ + 1) ((t : ℝ) / ε ^ 2)
  continuous_toFun := by
    have := continuous_interpSum (Aint X) (⌈T / ε ^ 2⌉₊ + 1)
    fun_prop

/-- `\dis(a,b) = \dis(Y(a,b))` (l.324). -/
def disSeg (X : Seq) (a b : ℤ) : ℤ := discW (reduce (segment (Y X) a b)).toWord

/-- `\cou(a,b) = \cou(Y(a,b))` (l.324). -/
def couSeg (X : Seq) (a b : ℤ) : ℤ := cntW (reduce (segment (Y X) a b)).toWord

/-- The H/C swap applied pointwise to a bi-infinite word. -/
def swapSeq (X : Seq) : Seq := fun n => (X n).swap

/-- The shift `(θ X)(n) = X(n+1)`. -/
def shiftSeq (X : Seq) : Seq := fun n => X (n + 1)

/-! ## Stopping times and excursion words from Section 3 -/

/-- `J` (l.365): the least `j ≥ 1` such that `X(-j,-1)` contains a burger.
Junk value `0` if there is none (a `μ`-null event). -/
def Jtime (X : Seq) : ℕ := sInf {j : ℕ | 1 ≤ j ∧ (window X (-(j : ℤ)) (-1)).burgers ≠ []}

/-- `K` (l.463): the least `k ≥ 0` with `\cou(1,k+1) < 0`. Junk value `0` if there is none
(a `μ`-null event). -/
def Ktime (X : Seq) : ℕ := sInf {k : ℕ | cntW (segment X 1 (k + 1)) < 0}

/-- The excursion word `E = X(1,K)` (l.463). -/
def excursion (X : Seq) : Reduced := window X 1 (Ktime X)

/-! ## Embedded stacks (Section 3.4) -/

/-- An embedded stack (l.594). It is a semi-infinite burger stack (`stack 0` is the top) together
with the location of its tip in `ℤ²`. Its validity conditions are in `EStack.Valid`. -/
structure EStack where
  /-- The burgers, from the top down. -/
  stack : ℕ → Burger
  /-- The tip `(𝒟, 𝒞)` of the stack diagram. -/
  tip : ℤ × ℤ

namespace EStack

/-- Validity (l.594): infinitely many burgers of each type, and a tip with even coordinate sum. -/
def Valid (S : EStack) : Prop :=
  (∀ (b : Burger) (N : ℕ), ∃ k, N ≤ k ∧ S.stack k = b) ∧ Even (S.tip.1 + S.tip.2)

/-- Delete index `k` from a sequence. -/
def removeAt {α : Type*} (s : ℕ → α) (k : ℕ) : ℕ → α := fun i => if i < k then s i else s (i + 1)

/-- Push a burger onto the top (Figure `stackchange`). The tip moves along the new edge. -/
def push (S : EStack) (b : Burger) : EStack :=
  ⟨fun i => Nat.casesOn i b S.stack, (S.tip.1 + b.dx, S.tip.2 + 1)⟩

open scoped Classical in
/-- Consume the highest burger satisfying `P` (Figure `stackchange`). The tip moves back along
that burger's edge direction. Junk: if no burger satisfies `P` (impossible for valid stacks),
the stack is unchanged. -/
def consume (S : EStack) (P : Burger → Bool) : EStack :=
  if h : ∃ k, P (S.stack k) = true then
    ⟨removeAt S.stack (Nat.find h), (S.tip.1 - (S.stack (Nat.find h)).dx, S.tip.2 - 1)⟩
  else S

/-- One step of the stack dynamics driven by a symbol (Figure `stackchange`, l.596). -/
def step (S : EStack) : Sym → EStack
  | .burger b => S.push b
  | .order b => S.consume (· == b)
  | .flex => S.consume (fun _ => true)

/-- Evolve a stack by a finite word. -/
def run (S : EStack) (xs : List Sym) : EStack := xs.foldl step S

/-- Horizontal coordinate of the stack path at depth `k`, i.e. at height `tip.2 - k`. -/
def pathX (S : EStack) (k : ℕ) : ℤ := S.tip.1 - ∑ i ∈ Finset.range k, (S.stack i).dx

/-- `S ≤ S'` (l.598): the tips are at the same height, and at every height the `S` path is
weakly left of the `S'` path. Both paths are piecewise linear with slopes `±1` between integer
heights, so comparing at integer heights is equivalent. -/
def le (S S' : EStack) : Prop := S.tip.2 = S'.tip.2 ∧ ∀ k, S.pathX k ≤ S'.pathX k

/-- Translate an embedded stack by `v`. -/
def translate (S : EStack) (v : ℤ × ℤ) : EStack := ⟨S.stack, S.tip + v⟩

/-- The alternating stack (l.690), with top burger `b₀` and tip at the origin. -/
def alternating (b₀ : Burger) : EStack :=
  ⟨fun k => if Even k then b₀ else b₀.swap, (0, 0)⟩

/-- `𝒟_j` for the dynamics started from `S₀` and driven by `X(1), …, X(j)` (l.596). -/
def Dfrom (S₀ : EStack) (X : Seq) (j : ℕ) : ℤ := (S₀.run (segment X 1 j)).tip.1

/-- `𝒞_j` for the dynamics started from `S₀` and driven by `X(1), …, X(j)` (l.596). -/
def Cfrom (S₀ : EStack) (X : Seq) (j : ℕ) : ℤ := (S₀.run (segment X 1 j)).tip.2

end EStack

/-! ## The measure `μ` -/

instance : MeasurableSpace Sym := ⊤
instance : DiscreteMeasurableSpace Sym := ⟨fun _ => trivial⟩
instance : MeasurableSpace Burger := ⊤
instance : DiscreteMeasurableSpace Burger := ⟨fun _ => trivial⟩

/-- One-symbol weights `(1/4, 1/4, (1-p)/4, (1-p)/4, p/2)` on `(C, H, c, h, F)` (l.243). -/
def symWeight (p : ℝ) : Sym → ℝ
  | .burger _ => 1 / 4
  | .order _ => (1 - p) / 4
  | .flex => p / 2

/-- The one-symbol law, for `p ∈ [0,1]` (l.243). -/
def symLaw (p : unitInterval) : Measure Sym :=
  ENNReal.ofReal (1 / 4) • Measure.dirac (.burger .C) +
  ENNReal.ofReal (1 / 4) • Measure.dirac (.burger .H) +
  ENNReal.ofReal ((1 - p) / 4) • Measure.dirac (.order .C) +
  ENNReal.ofReal ((1 - p) / 4) • Measure.dirac (.order .H) +
  ENNReal.ofReal (p / 2) • Measure.dirac .flex

instance (p : unitInterval) : IsProbabilityMeasure (symLaw p) := by
  constructor
  have h0 : (0 : ℝ) ≤ p := p.2.1
  have h1 : (p : ℝ) ≤ 1 := p.2.2
  simp only [symLaw, Measure.add_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by linarith),
    ← ENNReal.ofReal_add (by positivity) (by linarith),
    ← ENNReal.ofReal_add (by positivity) (by linarith)]
  rw [← ENNReal.ofReal_one]
  congr 1
  ring

/-- The i.i.d. product measure `μ` on `Ω = Θ^ℤ` (l.244). -/
def mu (p : unitInterval) : Measure Seq := Measure.infinitePi (fun _ : ℤ => symLaw p)

instance (p : unitInterval) : IsProbabilityMeasure (mu p) := by
  unfold mu; infer_instance

/-- The flip parameter `α = max{1 - 2p, 0}` of Theorem `t.brownianlimit` (l.335). -/
def alpha (p : ℝ) : ℝ := max (1 - 2 * p) 0

/-- `χ` as an extended real (l.365): `E|X(-J,-1)|`. -/
def chiE (p : unitInterval) : ℝ≥0∞ :=
  ∫⁻ X, ((window X (-(Jtime X : ℤ)) (-1)).length : ℝ≥0∞) ∂(mu p)

/-- `χ = E|X(-J,-1)|` (l.365), as a real number (`chiE` is finite by V2). -/
def chi (p : unitInterval) : ℝ := (chiE p).toReal

/-- `Var[𝒟_n]` under `μ`. -/
def varD (p : unitInterval) (n : ℕ) : ℝ := variance (fun X => (Dwalk X n : ℝ)) (mu p)

/-- `E[|𝒟(-n,-1)| 1_{J > n}]` (l.390). -/
def tailD (p : unitInterval) (n : ℕ) : ℝ :=
  ∫ X, (if n < Jtime X then |(disSeg X (-(n : ℤ)) (-1) : ℝ)| else 0) ∂(mu p)

/-- `E[𝒞(-n,-1) 1_{J > n}]` (l.386). -/
def tailC (p : unitInterval) (n : ℕ) : ℝ :=
  ∫ X, (if n < Jtime X then (couSeg X (-(n : ℤ)) (-1) : ℝ) else 0) ∂(mu p)

/-! ## Filtrations on `Ω` -/

/-- `σ(X(j) : 1 ≤ j ≤ k)`, the filtration of the forward symbols (Lemma `l.condexpbound`). -/
def posFiltration : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace Seq) where
  seq k := ⨆ j ∈ Finset.Icc (1 : ℤ) k, MeasurableSpace.comap (fun X : Seq => X j) inferInstance
  mono' k l hkl := by
    refine iSup₂_le fun j hj => le_iSup₂_of_le (f := fun j (_ : j ∈ Finset.Icc (1 : ℤ) l) =>
      MeasurableSpace.comap (fun X : Seq => X j) inferInstance) j ?_ le_rfl
    simp only [Finset.mem_Icc] at hj ⊢
    exact ⟨hj.1, hj.2.trans (by exact_mod_cast hkl)⟩
  le' k := iSup₂_le fun j _ => (measurable_pi_apply j).comap_le

set_option warn.classDefReducibility false in
/-- `σ(𝒞_j : 0 ≤ j ≤ N)` for forward-driven dynamics. It is generated by the burger/order
indicators of `X(1), …, X(N)`. -/
def cPathSigma (N : ℕ) : MeasurableSpace Seq :=
  MeasurableSpace.comap (fun X : Seq => fun j : Fin N => (X ((j : ℤ) + 1)).isBurger) inferInstance

lemma cPathSigma_le (N : ℕ) : cPathSigma N ≤ (MeasurableSpace.pi : MeasurableSpace Seq) := by
  refine Measurable.comap_le ?_
  refine Measurable.of_eval (fun j => ?_)
  exact (measurable_of_countable (fun s : Sym => s.isBurger)).comp
    (measurable_pi_apply (X := fun _ : ℤ => Sym) ((j : ℤ) + 1))

/-- `σ(X(j) : 1 ≤ j ≤ k) ∨ σ(𝒞_j : 0 ≤ j ≤ N)` (second part of Lemma `l.condexpbound`). -/
def posFiltrationC (N : ℕ) : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace Seq) where
  seq k := posFiltration k ⊔ cPathSigma N
  mono' _ _ hkl := sup_le_sup_right (posFiltration.mono hkl) _
  le' k := sup_le (posFiltration.le k) (cPathSigma_le N)

/-- `σ(Z_i : i < n)` for a sequence `Z` of random variables (0-indexed, so `Z i` is the paper's
`Z_{i+1}`). -/
def ltFiltration {Ω E : Type*} [m : MeasurableSpace Ω] [MeasurableSpace E] (Z : ℕ → Ω → E)
    (hZ : ∀ i, Measurable (Z i)) : Filtration ℕ m where
  seq n := ⨆ i ∈ Finset.range n, MeasurableSpace.comap (Z i) inferInstance
  mono' k l hkl := by
    refine iSup₂_le fun j hj => le_iSup₂_of_le (f := fun j (_ : j ∈ Finset.range l) =>
      MeasurableSpace.comap (Z j) inferInstance) j ?_ le_rfl
    simp only [Finset.mem_range] at hj ⊢
    omega
  le' n := iSup₂_le fun i _ => (hZ i).comap_le

/-! ## Index lists, the limit path of T1, and the maximum of `|𝒟|` -/

/-- The list of integers `a, a+1, …, b`. -/
def segIdx (a b : ℤ) : List ℤ := (List.range (b - a + 1).toNat).map (fun i => a + i)

open scoped Classical in
/-- The limit path `t ↦ (B¹_{αt}, B²_t)` on `[-T, T]`, built from a two-sided Brownian motion.
Four independent standard Brownian motions give the two coordinates on `t ≥ 0` (indices `0, 1`)
and on `t ≤ 0` (indices `2, 3`). Junk value `0` when the path is not continuous (a null event). -/
def bmLimitPath {Ω' : Type*} (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (α T : ℝ) (ω : Ω') :
    C(Set.Icc (-T) T, ℝ × ℝ) :=
  let g : Set.Icc (-T) T → ℝ × ℝ := fun t =>
    if 0 ≤ (t : ℝ) then (B 0 (Real.toNNReal (α * t)) ω, B 1 (Real.toNNReal t) ω)
    else (B 2 (Real.toNNReal (α * -t)) ω, B 3 (Real.toNNReal (-t)) ω)
  if h : Continuous g then ⟨g, h⟩ else 0

/-- `max{|𝒟_j| : 1 ≤ j < nt}`, with value `0` for an empty range. -/
def maxAbsD (X : Seq) (n : ℕ) (t : ℝ) : ℕ :=
  (Finset.Ico 1 ⌈(n : ℝ) * t⌉₊).sup (fun j => (Dwalk X j).natAbs)

end Sheffield
