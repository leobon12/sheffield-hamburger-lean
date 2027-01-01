/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.DefsBlocksMaps
import SheffieldHamburger.Proofs.AllMatched
import SheffieldHamburger.Proofs.Words
import SheffieldHamburger.Proofs.Martingales

/-!
# U5, U6: i.i.d. blocks at renewal times

Proofs of `record_times_finite_ae`, `Eright_one_eq_excursion`, `excursion_decomposition`,
`LR_blocks_iid`, `O_blocks_iid`, `B_blocks_iid`, `LH_blocks_iid`, `RH_blocks_iid` (U5, U6).

## The reusable lemma (`Blk.iid_blocks`)

Work on `ℕ → E` with the i.i.d. law `ν^ℕ`. A predicate `P` on finite words defines the stopping
time `τ(ω) =` least `n` with `P(ω_0 … ω_{n-1})`. Restarting at `τ` repeatedly gives the block
start times `start k` and blocks `blk k`. If `τ < ∞` a.s., then the blocks are i.i.d. (and a.s.
all blocks exist). The proof is the one-step identity
`ν^ℕ(blk₀ ∈ S, θ_τ ω ∈ C) = ν^ℕ(blk₀ ∈ S) ν^ℕ(C)`, obtained by splitting on `{τ = n}`
(which is determined by the first `n` coordinates), independence of the first `n` coordinates
from the shifted sequence `θ_n ω`, and shift invariance. Induction gives the finite-dimensional
product formula. Any `Ω` with a measurable `Z : Ω → ℕ → E` of law `ν^ℕ` inherits the result.

## Application

`ZR X = (X(1), X(2), …)` and `ZL X = (X(0), X(-1), …)` both have law `symLaw^ℕ`. Every renewal
sequence of U6 is the block decomposition for some predicate `P`: records (`cntW = ±1`), empty
order/burger stacks, and the `H`-free records. The sets `{j | Opred X j}` etc. are identified
with the block start times via the renewal property `P u → v ≠ [] → (P (u ++ v) ↔ P v)`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

noncomputable section

set_option linter.deprecated false

namespace Sheffield.Proved

open Sheffield

namespace Blk

/-! ## Words read off a sequence -/

section seqs

variable {E : Type*}

/-- The first `n` letters of `ω`. -/
def pre (n : ℕ) (ω : ℕ → E) : List E := (List.range n).map ω

/-- The shift by `n`. -/
def sh (n : ℕ) (ω : ℕ → E) : ℕ → E := fun k => ω (n + k)

@[simp] lemma pre_length (n : ℕ) (ω : ℕ → E) : (pre n ω).length = n := by simp [pre]

lemma pre_zero (ω : ℕ → E) : pre 0 ω = [] := rfl
lemma sh_zero (ω : ℕ → E) : sh 0 ω = ω := by funext k; simp [sh]

lemma sh_sh (a b : ℕ) (ω : ℕ → E) : sh b (sh a ω) = sh (a + b) ω := by
  funext k; simp [sh, Nat.add_assoc]

lemma pre_add (a b : ℕ) (ω : ℕ → E) : pre (a + b) ω = pre a ω ++ pre b (sh a ω) := by
  simp [pre, sh, List.range_add, Function.comp_def]

lemma pre_succ (n : ℕ) (ω : ℕ → E) : pre (n + 1) ω = pre n ω ++ [ω n] := by
  simp [pre, List.range_succ]

lemma pre_take (ω : ℕ → E) {k n : ℕ} (h : k ≤ n) : (pre n ω).take k = pre k ω := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2; simp [pre]

lemma pre_eq_ofFn (n : ℕ) (ω : ℕ → E) : pre n ω = List.ofFn (fun i : Fin n => ω i) := by
  apply List.ext_getElem <;> simp [pre]

lemma pre_ne_nil {n : ℕ} (ω : ℕ → E) (hn : n ≠ 0) : pre n ω ≠ [] := by
  intro h; have := congrArg List.length h; simp at this; omega

/-! ## Blocks -/

section defs
variable (P : List E → Prop)

open Classical in
/-- The first time `n` at which `P` holds for the first `n` letters (junk `0`). -/
def tau (ω : ℕ → E) : ℕ := if h : ∃ n, P (pre n ω) then Nat.find h else 0

/-- Start of the `k`-th block. -/
def start : ℕ → (ℕ → E) → ℕ
  | 0, _ => 0
  | k + 1, ω => tau P ω + start k (sh (tau P ω) ω)

/-- The first block. -/
def blk0 (ω : ℕ → E) : List E := pre (tau P ω) ω

/-- The `k`-th block (0-indexed). -/
def blk (k : ℕ) (ω : ℕ → E) : List E := blk0 P (sh (start P k ω) ω)

/-- The first block exists. -/
def Dset : Set (ℕ → E) := {ω | ∃ n, P (pre n ω)}

/-- All blocks exist. -/
def AllD (ω : ℕ → E) : Prop := ∀ k, sh (start P k ω) ω ∈ Dset P

end defs

variable {P : List E → Prop}

lemma tau_spec {ω : ℕ → E} (h : ω ∈ Dset P) :
    P (pre (tau P ω) ω) ∧ ∀ k < tau P ω, ¬ P (pre k ω) := by
  classical
  have h' : ∃ n, P (pre n ω) := h
  unfold tau; rw [dif_pos h']
  exact ⟨Nat.find_spec h', fun k hk => Nat.find_min h' hk⟩

lemma tau_eq_iff {ω : ℕ → E} (h : ω ∈ Dset P) (n : ℕ) :
    tau P ω = n ↔ P (pre n ω) ∧ ∀ k < n, ¬ P (pre k ω) := by
  classical
  have h' : ∃ n, P (pre n ω) := h
  unfold tau; rw [dif_pos h']
  exact Nat.find_eq_iff h'

lemma tau_of_not {ω : ℕ → E} (h : ω ∉ Dset P) : tau P ω = 0 := by
  unfold tau; rw [dif_neg (show ¬ ∃ n, P (pre n ω) from h)]

lemma tau_pos (hP0 : ¬ P []) {ω : ℕ → E} (h : ω ∈ Dset P) : 0 < tau P ω := by
  rcases Nat.eq_zero_or_pos (tau P ω) with h0 | h0
  · have := (tau_spec h).1; rw [h0] at this; exact absurd this hP0
  · exact h0

lemma sh_start_succ (k : ℕ) (ω : ℕ → E) :
    sh (start P (k + 1) ω) ω = sh (start P k (sh (tau P ω) ω)) (sh (tau P ω) ω) := by
  rw [sh_sh]; rfl

lemma blk_zero (ω : ℕ → E) : blk P 0 ω = blk0 P ω := by simp [blk, start, sh_zero]

lemma blk_succ (k : ℕ) (ω : ℕ → E) : blk P (k + 1) ω = blk P k (sh (tau P ω) ω) := by
  unfold blk; rw [sh_start_succ]

lemma start_succ' (k : ℕ) : ∀ ω : ℕ → E,
    start P (k + 1) ω = start P k ω + tau P (sh (start P k ω) ω) := by
  induction k with
  | zero => intro ω; simp [start, sh_zero]
  | succ k ih =>
    intro ω
    rw [show start P (k + 2) ω = tau P ω + start P (k + 1) (sh (tau P ω) ω) from rfl, ih,
      sh_start_succ]
    show _ = tau P ω + start P k (sh (tau P ω) ω) + _
    omega

lemma allD_succ {ω : ℕ → E} (h : AllD P ω) : AllD P (sh (tau P ω) ω) := fun k => by
  have := h (k + 1); rwa [sh_start_succ] at this

lemma allD_mem {ω : ℕ → E} (h : AllD P ω) : ω ∈ Dset P := by
  have := h 0; simpa [start, sh_zero] using this

lemma blk_P {ω : ℕ → E} (h : AllD P ω) (m : ℕ) : P (blk P m ω) := (tau_spec (h m)).1

lemma start_strictMono (hP0 : ¬ P []) {ω : ℕ → E} (hA : AllD P ω) :
    StrictMono (fun k => start P k ω) := by
  apply strictMono_nat_of_lt_succ; intro k
  rw [start_succ']; have := tau_pos hP0 (hA k); omega

/-! ## Renewal sets -/

lemma renewal_set (hP0 : ¬ P []) (hren : ∀ u v, P u → v ≠ [] → (P (u ++ v) ↔ P v)) :
    ∀ n (ω : ℕ → E), AllD P ω → (P (pre n ω) ↔ ∃ k, n = start P (k + 1) ω) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ω hA
  have hD := allD_mem hA
  obtain ⟨htP, htmin⟩ := tau_spec hD
  have htpos := tau_pos hP0 hD
  have hs1 : ∀ k, start P (k + 1) ω = tau P ω + start P k (sh (tau P ω) ω) := fun k => rfl
  rcases lt_trichotomy n (tau P ω) with hlt | heq | hgt
  · constructor
    · intro h; exact absurd h (htmin n hlt)
    · rintro ⟨k, hk⟩; rw [hs1] at hk; omega
  · constructor
    · intro _; exact ⟨0, by rw [hs1]; simp [start, heq]⟩
    · intro _; rw [heq]; exact htP
  · obtain ⟨m, rfl⟩ : ∃ m, n = tau P ω + m := ⟨n - tau P ω, by omega⟩
    have hm : 0 < m := by omega
    rw [pre_add, hren _ _ htP (pre_ne_nil _ (by omega))]
    rw [ih m (by omega) _ (allD_succ hA)]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [hs1, hk]⟩
    · rintro ⟨k, hk⟩
      rcases k with _ | k
      · rw [hs1] at hk; simp [start] at hk; omega
      · rw [hs1] at hk; exact ⟨k, by omega⟩

lemma nth_eq_of_iff {p : ℕ → Prop} {f : ℕ → ℕ} (hf : StrictMono f) (h : ∀ j, p j ↔ ∃ k, j = f k) :
    Nat.nth p = f ∧ {j | p j}.Infinite := by
  have hset : {j | p j} = Set.range f := by
    ext j; show p j ↔ j ∈ Set.range f
    rw [h, Set.mem_range]; exact exists_congr fun k => eq_comm
  have hinf : {j | p j}.Infinite := by rw [hset]; exact Set.infinite_range_of_injective hf.injective
  refine ⟨(StrictMono.range_inj_of_wellFoundedLT (Nat.nth_strictMono hinf) hf).1 ?_, hinf⟩
  exact (Nat.range_nth_of_infinite hinf).trans hset

lemma left_times (hP0 : ¬ P []) (hren : ∀ u v, P u → v ≠ [] → (P (u ++ v) ↔ P v))
    (Q : ℕ → Prop) {ω : ℕ → E} (hQ : ∀ j, Q j ↔ P (pre (j + 1) ω)) (hA : AllD P ω) :
    Nat.nth Q = (fun k => start P (k + 1) ω - 1) ∧ {j | Q j}.Infinite := by
  have hsm := start_strictMono hP0 hA
  have h0 : start P 0 ω = 0 := rfl
  have hpos : ∀ k, 1 ≤ start P (k + 1) ω := fun k => by
    have := hsm (show 0 < k + 1 by omega); dsimp only at this; rw [h0] at this; omega
  apply nth_eq_of_iff
  · intro a b hab
    have h1 := hsm (show a + 1 < b + 1 by omega); dsimp only at h1
    have := hpos a; have := hpos b
    dsimp only; omega
  · intro j; rw [hQ, renewal_set hP0 hren _ _ hA]
    exact exists_congr fun k => by have := hpos k; omega

lemma right_times (hP0 : ¬ P []) (hren : ∀ u v, P u → v ≠ [] → (P (u ++ v) ↔ P v))
    (Q : ℕ → Prop) {ω : ℕ → E} (hQ : ∀ j, Q j ↔ P (pre j ω)) (hA : AllD P ω) :
    Nat.nth Q = (fun k => start P (k + 1) ω) ∧ {j | Q j}.Infinite := by
  have hsm := start_strictMono hP0 hA
  apply nth_eq_of_iff
  · intro a b hab; exact hsm (show a + 1 < b + 1 by omega)
  · intro j; rw [hQ, renewal_set hP0 hren _ _ hA]

lemma left_if (hP0 : ¬ P []) {ω : ℕ → E} (hA : AllD P ω) {Q : ℕ → Prop}
    (hnth : Nat.nth Q = fun k => start P (k + 1) ω - 1) (m : ℕ) :
    (if m = 0 then (-1 : ℤ) else (Nat.nth Q (m - 1) : ℤ)) + 1 = start P m ω := by
  rcases m with _ | m
  · simp [start]
  · rw [if_neg (Nat.succ_ne_zero m), hnth]
    have h0 : start P 0 ω = 0 := rfl
    have := start_strictMono hP0 hA (show 0 < m + 1 by omega)
    dsimp only at this; rw [h0] at this
    simp only [Nat.add_sub_cancel]
    omega

lemma right_if (hP0 : ¬ P []) {ω : ℕ → E} (hA : AllD P ω) {Q : ℕ → Prop}
    (hnth : Nat.nth Q = fun k => start P (k + 1) ω) (m : ℕ) :
    (if m = 0 then (0 : ℤ) else (Nat.nth Q (m - 1) : ℤ)) = start P m ω := by
  rcases m with _ | m
  · simp [start]
  · rw [if_neg (Nat.succ_ne_zero m), hnth]
    simp

/-! ## Measurability -/

variable [MeasurableSpace E] [DiscreteMeasurableSpace E] [Countable E]

lemma measurable_sh (n : ℕ) : Measurable (sh n : (ℕ → E) → ℕ → E) :=
  measurable_pi_iff.2 fun k => measurable_pi_apply (n + k)

lemma ms_pre (n : ℕ) (S : Set (List E)) : MeasurableSet {ω : ℕ → E | pre n ω ∈ S} := by
  have hr : Measurable (fun (ω : ℕ → E) (i : Fin n) => ω i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have : {ω : ℕ → E | pre n ω ∈ S} =
      (fun (ω : ℕ → E) (i : Fin n) => ω i) ⁻¹' {v | List.ofFn v ∈ S} := by
    ext ω; simp [pre_eq_ofFn]
  rw [this]
  exact hr (Set.to_countable _).measurableSet

lemma ms_D : MeasurableSet (Dset P) := by
  have : Dset P = ⋃ n, {ω | pre n ω ∈ {w | P w}} := by ext; simp [Dset]
  rw [this]; exact MeasurableSet.iUnion fun n => ms_pre n _

lemma ms_tau (n : ℕ) : MeasurableSet {ω : ℕ → E | tau P ω = n} := by
  have : {ω : ℕ → E | tau P ω = n} =
      (Dset P ∩ {ω | pre n ω ∈ {w | P w ∧ ∀ k < n, ¬ P (w.take k)}}) ∪
        ((Dset P)ᶜ ∩ {_ω | n = 0}) := by
    ext ω
    by_cases hD : ω ∈ Dset P
    · simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, hD, true_and,
        Set.mem_compl_iff, not_true_eq_false, false_and, or_false, tau_eq_iff hD]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun k hk => by rw [pre_take ω hk.le]; exact h2 k hk⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun k hk => by have := h2 k hk; rwa [pre_take ω hk.le] at this⟩
    · simp [hD, tau_of_not hD, eq_comm]
  rw [this]
  exact (ms_D.inter (ms_pre n _)).union (ms_D.compl.inter (MeasurableSet.const _))

lemma ms_sh_tau {C : Set (ℕ → E)} (hC : MeasurableSet C) :
    MeasurableSet {ω | sh (tau P ω) ω ∈ C} := by
  have : {ω | sh (tau P ω) ω ∈ C} = ⋃ n, {ω | tau P ω = n} ∩ (sh n) ⁻¹' C := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ => by rw [hn]; exact h⟩
  rw [this]; exact MeasurableSet.iUnion fun n => (ms_tau n).inter (measurable_sh n hC)

lemma ms_sh_start (k : ℕ) : ∀ {C : Set (ℕ → E)}, MeasurableSet C →
    MeasurableSet {ω | sh (start P k ω) ω ∈ C} := by
  induction k with
  | zero =>
    intro C hC
    have : {ω : ℕ → E | sh (start P 0 ω) ω ∈ C} = C := by ext ω; simp [start, sh_zero]
    rw [this]; exact hC
  | succ k ih =>
    intro C hC
    have : {ω | sh (start P (k + 1) ω) ω ∈ C} =
        {ω | sh (tau P ω) ω ∈ {ω' | sh (start P k ω') ω' ∈ C}} := by
      ext ω; simp only [Set.mem_setOf_eq, sh_start_succ]
    rw [this]; exact ms_sh_tau (ih hC)

lemma ms_blk0 (S : Set (List E)) : MeasurableSet {ω | blk0 P ω ∈ S} := by
  have : {ω | blk0 P ω ∈ S} = ⋃ n, {ω | tau P ω = n} ∩ {ω | pre n ω ∈ S} := by
    ext ω
    simp only [blk0, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ => by rw [hn]; exact h⟩
  rw [this]; exact MeasurableSet.iUnion fun n => (ms_tau n).inter (ms_pre n S)

lemma ms_blk (k : ℕ) (S : Set (List E)) : MeasurableSet {ω | blk P k ω ∈ S} :=
  ms_sh_start k (ms_blk0 S)

lemma ms_blk_all (n : ℕ) (s : ℕ → Set (List E)) :
    MeasurableSet {ω | ∀ i < n, blk P i ω ∈ s i} := by
  have : {ω | ∀ i < n, blk P i ω ∈ s i} = ⋂ i ∈ Finset.range n, {ω | blk P i ω ∈ s i} := by
    ext; simp
  rw [this]; exact Finset.measurableSet_biInter _ fun i _ => ms_blk i _

/-! ## The product measure -/

variable (ν : Measure E) [IsProbabilityMeasure ν]

/-- The i.i.d. law on `ℕ → E`. -/
abbrev mm : Measure (ℕ → E) := Measure.infinitePi (fun _ : ℕ => ν)

lemma map_reindex {κ : Type*} (e : ℕ → κ) (he : Function.Injective e) :
    (Measure.infinitePi (fun _ : κ => ν)).map (fun ω (i : ℕ) => ω (e i)) =
      Measure.infinitePi (fun _ : ℕ => ν) := by
  have hi : iIndepFun (fun (i : κ) (ω : κ → E) => ω i) (Measure.infinitePi (fun _ : κ => ν)) :=
    iIndepFun_infinitePi (P := fun _ : κ => ν) (X := fun _ => id) (fun _ => measurable_id)
  have hi' : iIndepFun (fun (i : ℕ) (ω : κ → E) => ω (e i))
      (Measure.infinitePi (fun _ : κ => ν)) :=
    Kernel.iIndepFun.precomp he hi
  have h := hi'.map_fun_eq_infinitePi_map (fun i => measurable_pi_apply _)
  have hm : ∀ i : ℕ, (Measure.infinitePi (fun _ : κ => ν)).map (fun ω : κ → E => ω (e i)) = ν :=
    fun i => Measure.infinitePi_map_eval _ _
  simp only [hm] at h
  exact h

lemma mp_sh (n : ℕ) : MeasurePreserving (sh n) (mm ν) (mm ν) :=
  ⟨measurable_sh n, map_reindex ν (fun i => n + i) (add_right_injective n)⟩

lemma indep_pre_sh (n : ℕ) (S : Set (List E)) {C : Set (ℕ → E)} (hC : MeasurableSet C) :
    mm ν ({ω | pre n ω ∈ S} ∩ (sh n) ⁻¹' C) = mm ν {ω | pre n ω ∈ S} * mm ν C := by
  set M : ℕ → MeasurableSpace (ℕ → E) :=
    fun i => MeasurableSpace.comap (fun ω : ℕ → E => ω i) inferInstance with hM
  have hi : iIndepFun (fun (i : ℕ) (ω : ℕ → E) => ω i) (mm ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => id) (fun _ => measurable_id)
  have hI : iIndep M (mm ν) := (iIndepFun_iff_iIndep _ _ _).1 hi
  have hle : ∀ i, M i ≤ MeasurableSpace.pi := fun i => (measurable_pi_apply i).comap_le
  have hind := indep_iSup_of_disjoint hle hI (S := Set.Iio n) (T := Set.Ici n)
    (Set.disjoint_left.2 fun i h1 h2 => by simp at h1 h2; omega)
  have h1 : MeasurableSet[⨆ i ∈ Set.Iio n, M i] {ω | pre n ω ∈ S} := by
    have hr : Measurable[⨆ i ∈ Set.Iio n, M i] (fun (ω : ℕ → E) (i : Fin n) => ω i) := by
      letI : MeasurableSpace (ℕ → E) := ⨆ i ∈ Set.Iio n, M i
      exact measurable_pi_iff.2 fun i =>
        Measurable.of_comap_le (le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Iio n) => M i) (i : ℕ)
          (Set.mem_Iio.2 i.2) le_rfl)
    have : {ω : ℕ → E | pre n ω ∈ S} =
        (fun (ω : ℕ → E) (i : Fin n) => ω i) ⁻¹' {v | List.ofFn v ∈ S} := by
      ext ω; simp [pre_eq_ofFn]
    rw [this]; exact hr (Set.to_countable _).measurableSet
  have h2 : MeasurableSet[⨆ i ∈ Set.Ici n, M i] ((sh n) ⁻¹' C) := by
    have hr : Measurable[⨆ i ∈ Set.Ici n, M i] (sh n : (ℕ → E) → ℕ → E) := by
      letI : MeasurableSpace (ℕ → E) := ⨆ i ∈ Set.Ici n, M i
      exact measurable_pi_iff.2 fun k =>
        Measurable.of_comap_le (le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Ici n) => M i) (n + k)
          (Set.mem_Ici.2 (Nat.le_add_right n k)) le_rfl)
    exact hr hC
  rw [(Indep_iff _ _ _).1 hind _ _ h1 h2, (mp_sh ν n).measure_preimage hC.nullMeasurableSet]

/-- The words of length `n` on which `P` first holds at time `n`. -/
def Tset (P : List E → Prop) (n : ℕ) : Set (List E) := {w | P w ∧ ∀ k < n, ¬ P (w.take k)}

omit [MeasurableSpace E] [DiscreteMeasurableSpace E] [Countable E] in
lemma tau_of_T {ω : ℕ → E} {n : ℕ} (h : pre n ω ∈ Tset P n) : ω ∈ Dset P ∧ tau P ω = n := by
  have hD : ω ∈ Dset P := ⟨n, h.1⟩
  refine ⟨hD, (tau_eq_iff hD n).2 ⟨h.1, fun k hk => ?_⟩⟩
  have := h.2 k hk; rwa [pre_take ω hk.le] at this

omit [MeasurableSpace E] [DiscreteMeasurableSpace E] [Countable E] in
lemma T_of_tau {ω : ℕ → E} (hD : ω ∈ Dset P) : pre (tau P ω) ω ∈ Tset P (tau P ω) := by
  refine ⟨(tau_spec hD).1, fun k hk => ?_⟩
  rw [pre_take ω hk.le]; exact (tau_spec hD).2 k hk

lemma decomp (hD : mm ν (Dset P)ᶜ = 0) (S : Set (List E)) {C : Set (ℕ → E)}
    (hC : MeasurableSet C) :
    mm ν ({ω | blk0 P ω ∈ S} ∩ {ω | sh (tau P ω) ω ∈ C}) =
      (∑' n, mm ν {ω | pre n ω ∈ S ∩ Tset P n}) * mm ν C := by
  have hset : {ω | blk0 P ω ∈ S} ∩ {ω | sh (tau P ω) ω ∈ C} ∩ Dset P =
      ⋃ n, {ω | pre n ω ∈ S ∩ Tset P n} ∩ (sh n) ⁻¹' C := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨⟨h1, h2⟩, hD⟩
      exact ⟨tau P ω, ⟨h1, T_of_tau hD⟩, h2⟩
    · rintro ⟨n, ⟨h1, hT⟩, h2⟩
      obtain ⟨hD, ht⟩ := tau_of_T hT
      refine ⟨⟨?_, ?_⟩, hD⟩
      · simp only [blk0, ht]; exact h1
      · rw [ht]; exact h2
  rw [← measure_inter_conull (s := {ω | blk0 P ω ∈ S} ∩ {ω | sh (tau P ω) ω ∈ C}) hD, hset,
    measure_iUnion]
  · simp_rw [indep_pre_sh ν _ _ hC]; rw [ENNReal.tsum_mul_right]
  · intro n m hnm
    refine Set.disjoint_left.2 fun ω h1 h2 => hnm ?_
    rw [← (tau_of_T h1.1.2).2, (tau_of_T h2.1.2).2]
  · intro n; exact (ms_pre n _).inter (measurable_sh n hC)

lemma one_step (hD : mm ν (Dset P)ᶜ = 0) (S : Set (List E)) {C : Set (ℕ → E)}
    (hC : MeasurableSet C) :
    mm ν ({ω | blk0 P ω ∈ S} ∩ {ω | sh (tau P ω) ω ∈ C}) = mm ν {ω | blk0 P ω ∈ S} * mm ν C := by
  rw [decomp ν hD S hC]
  have := decomp ν hD S (C := Set.univ) MeasurableSet.univ
  simp only [Set.mem_univ, Set.setOf_true, Set.inter_univ, measure_univ, mul_one] at this
  rw [this]

lemma core (hD : mm ν (Dset P)ᶜ = 0) : ∀ (n : ℕ) (s : ℕ → Set (List E)),
    mm ν {ω | ∀ i < n, blk P i ω ∈ s i} = ∏ i ∈ Finset.range n, mm ν {ω | blk0 P ω ∈ s i} := by
  intro n
  induction n with
  | zero => intro s; simp
  | succ n ih =>
    intro s
    have hset : {ω | ∀ i < n + 1, blk P i ω ∈ s i} =
        {ω | blk0 P ω ∈ s 0} ∩
          {ω | sh (tau P ω) ω ∈ {ω' | ∀ i < n, blk P i ω' ∈ s (i + 1)}} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨?_, fun i hi => ?_⟩
        · have := h 0 (by omega); rwa [blk_zero] at this
        · have := h (i + 1) (by omega); rwa [blk_succ] at this
      · rintro ⟨h0, h⟩ i hi
        rcases i with _ | i
        · rw [blk_zero]; exact h0
        · rw [blk_succ]; exact h i (by omega)
    rw [hset, one_step ν hD _ (ms_blk_all n _), ih, Finset.prod_range_succ', mul_comm]

lemma ident (hD : mm ν (Dset P)ᶜ = 0) (k : ℕ) (t : Set (List E)) :
    mm ν {ω | blk P k ω ∈ t} = mm ν {ω | blk P 0 ω ∈ t} := by
  have h := core ν hD (k + 1) (fun i => if i = k then t else Set.univ)
  have hset : {ω | ∀ i < k + 1, blk P i ω ∈ (fun i => if i = k then t else Set.univ) i} =
      {ω | blk P k ω ∈ t} := by
    ext ω; simp only [Set.mem_setOf_eq]
    constructor
    · intro h; simpa using h k (by omega)
    · intro h i _
      split_ifs with hik
      · subst hik; exact h
      · trivial
  rw [hset] at h
  rw [h, Finset.prod_range_succ, Finset.prod_eq_one]
  · simp [blk_zero]
  · intro i hi; simp at hi; simp [show i ≠ k by omega]

lemma ae_allD (hD : mm ν (Dset P)ᶜ = 0) : ∀ᵐ ω ∂(mm ν), AllD P ω := by
  have h : ∀ k, mm ν {ω | sh (start P k ω) ω ∈ Dset P} = 1 := by
    intro k
    induction k with
    | zero =>
      have : {ω : ℕ → E | sh (start P 0 ω) ω ∈ Dset P} = Dset P := by
        ext ω; simp [start, sh_zero]
      rw [this]; exact (prob_compl_eq_zero_iff ms_D).1 hD
    | succ k ih =>
      have hset : {ω | sh (start P (k + 1) ω) ω ∈ Dset P} =
          {ω | blk0 P ω ∈ Set.univ} ∩
            {ω | sh (tau P ω) ω ∈ {ω' | sh (start P k ω') ω' ∈ Dset P}} := by
        ext ω; simp [sh_start_succ]
      rw [hset, one_step ν hD _ (ms_sh_start k ms_D), ih]; simp
  show ∀ᵐ ω ∂(mm ν), ∀ k, sh (start P k ω) ω ∈ Dset P
  rw [ae_all_iff]
  intro k
  have hm := ms_sh_start (P := P) k (ms_D (P := P))
  rw [ae_iff]
  have : {ω | ¬ sh (start P k ω) ω ∈ Dset P} = {ω | sh (start P k ω) ω ∈ Dset P}ᶜ := rfl
  rw [this, prob_compl_eq_zero_iff hm]; exact h k

/-- **Strong Markov property for i.i.d. sequences, block form.** If `Z` has i.i.d. law `ν^ℕ`
and the first `P`-block is a.s. finite, then the successive `P`-blocks of `Z` are i.i.d. (after
any map `f`), and a.s. all blocks exist. -/
theorem iid_blocks {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Z : Ω → ℕ → E) (hZ : Measurable Z)
    (hmap : μ.map Z = mm ν) (hD : ∀ᵐ x ∂μ, Z x ∈ Dset P) (f : List E → β) :
    iIndepFun (fun k x => f (blk P k (Z x))) μ ∧
      (∀ k, IdentDistrib (fun x => f (blk P k (Z x))) (fun x => f (blk P 0 (Z x))) μ μ) ∧
      (∀ᵐ x ∂μ, AllD P (Z x)) := by
  have hpre : ∀ A, MeasurableSet A → μ (Z ⁻¹' A) = mm ν A := fun A hA => by
    rw [← hmap, Measure.map_apply hZ hA]
  have hD' : mm ν (Dset P)ᶜ = 0 := by
    rw [← hpre _ ms_D.compl]; rw [ae_iff] at hD; exact hD
  have hmeas : ∀ k, Measurable (fun x => f (blk P k (Z x))) := fun k t _ =>
    hZ (ms_blk k (f ⁻¹' t))
  have hid : ∀ k (t : Set β), μ ((fun x => f (blk P k (Z x))) ⁻¹' t) =
      μ ((fun x => f (blk P 0 (Z x))) ⁻¹' t) := by
    intro k t
    show μ (Z ⁻¹' {ω | blk P k ω ∈ f ⁻¹' t}) = μ (Z ⁻¹' {ω | blk P 0 ω ∈ f ⁻¹' t})
    rw [hpre _ (ms_blk k _), hpre _ (ms_blk 0 _), ident ν hD' k]
  refine ⟨?_, fun k => ⟨(hmeas k).aemeasurable, (hmeas 0).aemeasurable, ?_⟩, ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    obtain ⟨n, hn⟩ : ∃ n, ∀ i ∈ S, i < n :=
      ⟨S.sup id + 1, fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
    set s : ℕ → Set (List E) := fun i => if i ∈ S then f ⁻¹' sets i else Set.univ with hs
    have hset : (⋂ i ∈ S, (fun x => f (blk P i (Z x))) ⁻¹' sets i) =
        Z ⁻¹' {ω | ∀ i < n, blk P i ω ∈ s i} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq, hs]
      constructor
      · intro h i _
        split_ifs with hiS
        · exact h i hiS
        · trivial
      · intro h i hiS; have := h i (hn i hiS); rwa [if_pos hiS] at this
    rw [hset, hpre _ (ms_blk_all n s), core ν hD' n s]
    have hsub : S ⊆ Finset.range n := fun i hi => Finset.mem_range.2 (hn i hi)
    rw [← Finset.prod_subset hsub (fun i _ hiS => by simp [hs, hiS])]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hid i]
    show _ = μ (Z ⁻¹' {ω | blk P 0 ω ∈ f ⁻¹' sets i})
    rw [hpre _ (ms_blk 0 _)]
    simp only [blk_zero, hs, if_pos hi]
  · refine Measure.ext fun t ht => ?_
    rw [Measure.map_apply (hmeas k) ht, Measure.map_apply (hmeas 0) ht]
    exact hid k t
  · exact ae_of_ae_map hZ.aemeasurable (by rw [hmap]; exact ae_allD ν hD')

end seqs

/-- Transfer independence and identical distribution along a.e. equalities. -/
lemma transfer {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {μ : Measure Ω}
    {f g : ℕ → Ω → β} (hi : iIndepFun g μ) (hid : ∀ k, IdentDistrib (g k) (g 0) μ μ)
    (hae : ∀ k, f k =ᵐ[μ] g k) :
    iIndepFun f μ ∧ ∀ k, IdentDistrib (f k) (f 0) μ μ := by
  refine ⟨hi.congr (fun k => (hae k).symm), fun k => ?_⟩
  have h1 : IdentDistrib (f k) (g k) μ μ :=
    IdentDistrib.of_ae_eq ((hid k).aemeasurable_fst.congr (hae k).symm) (hae k)
  have h2 : IdentDistrib (g 0) (f 0) μ μ :=
    IdentDistrib.of_ae_eq (hid 0).aemeasurable_snd (hae 0).symm
  exact (h1.trans (hid k)).trans h2

/-! ## Walks on `Sym` -/

lemma cntW_app (a b : List Sym) : cntW (a ++ b) = cntW a + cntW b := by
  simp [cntW, List.map_append, List.sum_append]

lemma cntW_rev (a : List Sym) : cntW a.reverse = cntW a := by
  simp [cntW, List.map_reverse, List.sum_reverse]

/-- The walk `n ↦ cntW (ω_0 … ω_{n-1})`. -/
def Wf (ω : ℕ → Sym) (n : ℕ) : ℤ := cntW (pre n ω)

lemma Wf_zero (ω : ℕ → Sym) : Wf ω 0 = 0 := rfl

lemma Wf_succ (ω : ℕ → Sym) (n : ℕ) : Wf ω (n + 1) = Wf ω n + (ω n).cnt := by
  simp only [Wf, pre_succ, cntW_app]; simp [cntW]

lemma Wf_step (ω : ℕ → Sym) (n : ℕ) : Wf ω (n + 1) = Wf ω n + 1 ∨ Wf ω (n + 1) = Wf ω n - 1 := by
  rw [Wf_succ]; cases ω n <;> simp [Sym.cnt] <;> omega

lemma Wf_add (ω : ℕ → Sym) (a b : ℕ) : Wf ω (a + b) = Wf ω a + Wf (sh a ω) b := by
  simp only [Wf, pre_add, cntW_app]

lemma ivt_up (f : ℕ → ℤ) (h0 : f 0 = 0) (hs : ∀ i, f (i + 1) = f i + 1 ∨ f (i + 1) = f i - 1)
    (a : ℤ) (ha : 0 ≤ a) : ∀ n, a ≤ f n → ∃ i ≤ n, f i = a := by
  intro n
  induction n with
  | zero => intro h; exact ⟨0, le_rfl, by omega⟩
  | succ n ih =>
    intro h
    by_cases h' : a ≤ f n
    · obtain ⟨i, hi, e⟩ := ih h'; exact ⟨i, by omega, e⟩
    · exact ⟨n + 1, le_rfl, by have := hs n; omega⟩

lemma ivt_dn (f : ℕ → ℤ) (h0 : f 0 = 0) (hs : ∀ i, f (i + 1) = f i + 1 ∨ f (i + 1) = f i - 1)
    (a : ℤ) (ha : a ≤ 0) : ∀ n, f n ≤ a → ∃ i ≤ n, f i = a := by
  intro n
  induction n with
  | zero => intro h; exact ⟨0, le_rfl, by omega⟩
  | succ n ih =>
    intro h
    by_cases h' : f n ≤ a
    · obtain ⟨i, hi, e⟩ := ih h'; exact ⟨i, by omega, e⟩
    · exact ⟨n + 1, le_rfl, by have := hs n; omega⟩

lemma up_record_iff (f : ℕ → ℤ) (h0 : f 0 = 0)
    (hs : ∀ i, f (i + 1) = f i + 1 ∨ f (i + 1) = f i - 1) (j : ℕ) :
    (∃ m : ℕ, 1 ≤ m ∧ IsLeast {j' : ℕ | f (j' + 1) = (m : ℤ)} j) ↔
      ∀ k < j + 1, f k < f (j + 1) := by
  constructor
  · rintro ⟨m, hm, hmem, hlb⟩ k hk
    have hmem' : f (j + 1) = m := hmem
    by_contra hcon
    push_neg at hcon
    obtain ⟨i, hik, hi⟩ := ivt_up f h0 hs (m : ℤ) (by positivity) k (by omega)
    rcases i with _ | i
    · rw [h0] at hi; omega
    · have := hlb (show f (i + 1) = (m : ℤ) from hi); omega
  · intro h
    have hpos : 0 < f (j + 1) := by have := h 0 (by omega); rwa [h0] at this
    refine ⟨(f (j + 1)).toNat, by omega, ?_, ?_⟩
    · show f (j + 1) = ((f (j + 1)).toNat : ℤ); omega
    · intro j' hj'
      have hj'' : f (j' + 1) = ((f (j + 1)).toNat : ℤ) := hj'
      by_contra hlt; push_neg at hlt
      have := h (j' + 1) (by omega); omega

lemma dn_record_iff (f : ℕ → ℤ) (h0 : f 0 = 0)
    (hs : ∀ i, f (i + 1) = f i + 1 ∨ f (i + 1) = f i - 1) (j : ℕ) :
    (∃ m : ℕ, 1 ≤ m ∧ IsLeast {j' : ℕ | 1 ≤ j' ∧ f j' = -(m : ℤ)} j) ↔
      1 ≤ j ∧ ∀ k < j, f j < f k := by
  constructor
  · rintro ⟨m, hm, ⟨hj1, hmem⟩, hlb⟩
    refine ⟨hj1, fun k hk => ?_⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨i, hik, hi⟩ := ivt_dn f h0 hs (-(m : ℤ)) (by omega) k (by omega)
    rcases i with _ | i
    · rw [h0] at hi; omega
    · have := hlb (show 1 ≤ i + 1 ∧ f (i + 1) = -(m : ℤ) from ⟨by omega, hi⟩); omega
  · rintro ⟨hj1, h⟩
    have hneg : f j < 0 := by have := h 0 (by omega); rwa [h0] at this
    refine ⟨(-f j).toNat, by omega, ⟨hj1, by omega⟩, ?_⟩
    rintro j' ⟨hj'1, hj'⟩
    by_contra hlt; push_neg at hlt
    have := h j' hlt; omega

/-! ## Record blocks -/

/-- Records: first time the count reaches `c`. -/
def Pc (c : ℤ) (w : List Sym) : Prop := cntW w = c

lemma start_hit (c : ℤ) (hc : c = 1 ∨ c = -1) : ∀ (k : ℕ) (ω : ℕ → Sym), AllD (Pc c) ω →
    Wf ω (start (Pc c) k ω) = k * c ∧ ∀ n < start (Pc c) k ω, Wf ω n ≠ k * c := by
  intro k
  induction k with
  | zero => intro ω _; simp [start, Wf_zero]
  | succ k ih =>
    intro ω hA
    have hD := allD_mem hA
    obtain ⟨htP, htmin⟩ := tau_spec hD
    obtain ⟨ih1, ih2⟩ := ih _ (allD_succ hA)
    have hs1 : start (Pc c) (k + 1) ω = tau (Pc c) ω + start (Pc c) k (sh (tau (Pc c) ω) ω) := rfl
    have htP' : Wf ω (tau (Pc c) ω) = c := htP
    rw [hs1]
    refine ⟨?_, fun n hn => ?_⟩
    · rw [Wf_add, htP', ih1]; push_cast; ring
    · intro he
      by_cases hnt : n < tau (Pc c) ω
      · have hex : ∃ i ≤ n, Wf ω i = c := by
          rcases hc with rfl | rfl
          · exact ivt_up (Wf ω) (Wf_zero ω) (Wf_step ω) 1 (by norm_num) n
              (by rw [he]; push_cast; nlinarith)
          · exact ivt_dn (Wf ω) (Wf_zero ω) (Wf_step ω) (-1) (by norm_num) n
              (by rw [he]; push_cast; nlinarith)
        obtain ⟨i, hi, e⟩ := hex
        exact htmin i (by omega) e
      · obtain ⟨m, rfl⟩ : ∃ m, n = tau (Pc c) ω + m := ⟨n - tau (Pc c) ω, by omega⟩
        rw [Wf_add, htP'] at he
        exact ih2 m (by omega) (by push_cast at he ⊢; linarith)

/-! ## The two coordinate sequences -/

/-- `ZR X = (X(1), X(2), …)`. -/
def ZR (X : Seq) : ℕ → Sym := fun n => X ((n : ℤ) + 1)

/-- `ZL X = (X(0), X(-1), …)`. -/
def ZL (X : Seq) : ℕ → Sym := fun n => X (-(n : ℤ))

lemma measurable_ZR : Measurable ZR := measurable_pi_iff.2 fun _ => measurable_pi_apply _

lemma measurable_ZL : Measurable ZL := measurable_pi_iff.2 fun _ => measurable_pi_apply _

lemma map_ZR (p : unitInterval) : (mu p).map ZR = mm (symLaw p) := by
  unfold mu
  exact map_reindex (symLaw p) (fun n : ℕ => (n : ℤ) + 1) (fun a b h => by simpa using h)

lemma map_ZL (p : unitInterval) : (mu p).map ZL = mm (symLaw p) := by
  unfold mu
  exact map_reindex (symLaw p) (fun n : ℕ => -(n : ℤ)) (fun a b h => by simpa using h)

lemma seg_R (X : Seq) (a L : ℕ) (lo hi : ℤ) (hlo : lo = (a : ℤ) + 1)
    (hhi : hi = ((a + L : ℕ) : ℤ)) : segment X lo hi = pre L (sh a (ZR X)) := by
  subst hlo hhi
  rw [segment_eq_range]
  unfold pre sh ZR
  rw [show (((a + L : ℕ) : ℤ) - ((a : ℤ) + 1) + 1).toNat = L by omega]
  congr 1; funext i; congr 1; push_cast; ring

lemma seg_ZR (X : Seq) (j : ℕ) : segment X 1 (j : ℤ) = pre j (ZR X) := by
  rw [seg_R X 0 j 1 j (by simp) (by simp), sh_zero]

lemma seg_ZR' (X : Seq) (k : ℕ) : segment X 1 ((k : ℤ) + 1) = pre (k + 1) (ZR X) := by
  rw [← seg_ZR]; push_cast; rfl

lemma segN_ZR (X : Seq) (k : ℕ) : segN X 1 k = pre k (ZR X) := by
  have := segment_eq_segN X 1 k
  rw [show ((k : ℤ) - 1 + 1).toNat = k by omega] at this
  rw [← this, seg_ZR]

lemma seg_L (X : Seq) (a L : ℕ) (lo hi : ℤ) (hlo : lo = -((a + L : ℕ) : ℤ) + 1)
    (hhi : hi = -(a : ℤ)) : segment X lo hi = (pre L (sh a (ZL X))).reverse := by
  subst hlo hhi
  rw [segment_eq_range]
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi : i < L := by simpa using h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, pre, sh,
      ZL, List.length_map, List.length_range]
    congr 1; push_cast; omega

lemma segL0 (X : Seq) (j : ℕ) : segment X (-(j : ℤ)) 0 = (pre (j + 1) (ZL X)).reverse := by
  rw [seg_L X 0 (j + 1) _ _ (by push_cast; ring) (by simp), sh_zero]

lemma cnt_segL0 (X : Seq) (j : ℕ) : cntW (segment X (-(j : ℤ)) 0) = Wf (ZL X) (j + 1) := by
  rw [segL0, cntW_rev]; rfl

lemma rightBlock_eq (T : Seq → ℕ → ℤ) (P : List Sym → Prop) (X : Seq)
    (hT : ∀ m, T X m = start P m (ZR X)) (m : ℕ) :
    rightBlock T X m = reduce (blk P m (ZR X)) := by
  unfold rightBlock window
  rw [hT, hT, start_succ']
  simp only [blk, blk0]
  congr 1
  exact seg_R X _ _ _ _ rfl (by push_cast; ring)

lemma leftBlock_eq (T : Seq → ℕ → ℤ) (P : List Sym → Prop) (X : Seq)
    (hT : ∀ m, T X m + 1 = start P m (ZL X)) (m : ℕ) :
    leftBlock T X m = reduce (blk P m (ZL X)).reverse := by
  unfold leftBlock window
  simp only [blk, blk0]
  congr 1
  apply seg_L X _ _ _ _
  · have := hT (m + 1); rw [start_succ'] at this; push_cast at this; omega
  · have := hT m; omega

lemma Rtime_eq (X : Seq) (hA : AllD (Pc (-1)) (ZR X)) (k : ℕ) :
    Rtime X k = start (Pc (-1)) k (ZR X) := by
  by_cases hk : k = 0
  · subst hk; simp [Rtime, start]
  · rw [Rtime, if_neg hk]
    congr 1
    obtain ⟨h1, h2⟩ := start_hit (-1) (Or.inr rfl) k _ hA
    apply IsLeast.csInf_eq
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_contra h0; push_neg at h0
      have h00 : start (Pc (-1)) k (ZR X) = 0 := by omega
      rw [h00, Wf_zero] at h1; omega
    · rw [seg_ZR]; show Wf _ _ = _; rw [h1]; ring
    · rintro j ⟨-, hj⟩
      by_contra hlt; push_neg at hlt
      exact h2 j hlt (by rw [seg_ZR] at hj; show Wf _ _ = _; rw [show Wf (ZR X) j = _ from hj]; ring)

lemma Ltime_eq (X : Seq) (hA : AllD (Pc 1) (ZL X)) (k : ℕ) :
    Ltime X k + 1 = start (Pc 1) k (ZL X) := by
  by_cases hk : k = 0
  · subst hk; simp [Ltime, start]
  · rw [Ltime, if_neg hk]
    obtain ⟨h1, h2⟩ := start_hit 1 (Or.inl rfl) k _ hA
    have hpos : 1 ≤ start (Pc 1) k (ZL X) := by
      by_contra h0; push_neg at h0
      have h00 : start (Pc 1) k (ZL X) = 0 := by omega
      rw [h00, Wf_zero] at h1; omega
    have : sInf {j : ℕ | cntW (segment X (-(j : ℤ)) 0) = (k : ℤ)} = start (Pc 1) k (ZL X) - 1 := by
      apply IsLeast.csInf_eq
      refine ⟨?_, ?_⟩
      · show cntW (segment X (-(((start (Pc 1) k (ZL X) - 1 : ℕ)) : ℤ)) 0) = k
        rw [cnt_segL0, Nat.sub_add_cancel hpos, h1]; ring
      · intro j hj
        have hj' : Wf (ZL X) (j + 1) = k := by rw [← cnt_segL0]; exact hj
        by_contra hlt; push_neg at hlt
        exact h2 (j + 1) (by omega) (by rw [hj']; ring)
    rw [this]; push_cast [Nat.cast_sub hpos]; ring

/-! ## List facts about reductions -/

@[simp] lemma toSym_inj' {o o' : Demand} : o.toSym = o'.toSym ↔ o = o' := by
  cases o <;> cases o' <;> simp [Demand.toSym]

@[simp] lemma burger_ne_toSym (b : Burger) (o : Demand) : Sym.burger b ≠ o.toSym := by
  cases o <;> simp [Demand.toSym]

lemma reduce_append_eq (x y : List Sym) :
    reduce (x ++ y) = reduce ((reduce x).toWord ++ (reduce y).toWord) := by
  apply toG_toWord_inj
  rw [toG_reduce, toG_reduce, toG_append, toG_append, toG_reduce, toG_reduce]

lemma orders_append_of_nil {x y : List Sym} (hy : (reduce y).orders = []) :
    (reduce (x ++ y)).orders = (reduce x).orders := by
  rw [reduce_append_eq]
  have : (reduce x).toWord ++ (reduce y).toWord =
      (⟨(reduce x).orders, (reduce x).burgers ++ (reduce y).burgers⟩ : Reduced).toWord := by
    simp [Reduced.toWord, hy]
  rw [this, reduce_toWord]

lemma burgers_append_of_nil {x y : List Sym} (hx : (reduce x).burgers = []) :
    (reduce (x ++ y)).burgers = (reduce y).burgers := by
  rw [reduce_append_eq]
  have : (reduce x).toWord ++ (reduce y).toWord =
      (⟨(reduce x).orders ++ (reduce y).orders, (reduce y).burgers⟩ : Reduced).toWord := by
    simp [Reduced.toWord, hx]
  rw [this, reduce_toWord]

lemma burgers_mem_step (r : Reduced) (x : Sym) :
    ∀ b ∈ (r.step x).burgers, b ∈ r.burgers ∨ Sym.burger b = x := by
  intro b hb
  have key : ∀ o : Demand, b ∈ (r.fill o).burgers → b ∈ r.burgers := by
    intro o hb
    rcases fill_cases r o with ⟨h1, -⟩ | ⟨y, l1, l2, hbs, h1, -, -⟩
    · rw [h1] at hb; exact hb
    · rw [h1] at hb; rw [hbs]; simp at hb ⊢; tauto
  cases x with
  | burger c =>
    simp [Reduced.step] at hb
    rcases hb with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h])
  | order c => exact Or.inl (key (.ord c) hb)
  | flex => exact Or.inl (key .flex hb)

lemma burgers_subset (w : List Sym) : ∀ b ∈ (reduce w).burgers, Sym.burger b ∈ w := by
  induction w using List.reverseRecOn with
  | nil => intro b hb; simp [reduce, Reduced.empty] at hb
  | append_singleton w x ih =>
    intro b hb
    rw [reduce_snoc] at hb
    rcases burgers_mem_step _ _ b hb with h | h
    · simp [ih b h]
    · simp [h]

lemma orders_mem_append (x y : List Sym) :
    ∀ o ∈ (reduce (x ++ y)).orders, o ∈ (reduce x).orders ∨ o ∈ (reduce y).orders := by
  intro o ho
  rw [reduce_append_eq] at ho
  have h1 := orders_subset _ o ho
  simp only [Reduced.toWord, List.mem_append, List.mem_map] at h1
  rcases h1 with ((⟨a, ha, e⟩ | ⟨b, -, e⟩) | (⟨a, ha, e⟩ | ⟨b, -, e⟩))
  · left; rwa [toSym_inj'.1 e] at ha
  · exact absurd e (burger_ne_toSym _ _)
  · right; rwa [toSym_inj'.1 e] at ha
  · exact absurd e (burger_ne_toSym _ _)

lemma burgers_mem_append (x y : List Sym) :
    ∀ b ∈ (reduce (x ++ y)).burgers, b ∈ (reduce x).burgers ∨ b ∈ (reduce y).burgers := by
  intro b hb
  rw [reduce_append_eq] at hb
  have h1 := burgers_subset _ b hb
  simp only [Reduced.toWord, List.mem_append, List.mem_map] at h1
  rcases h1 with ((⟨a, -, e⟩ | ⟨c, hc, e⟩) | (⟨a, -, e⟩ | ⟨c, hc, e⟩))
  · exact absurd e.symm (burger_ne_toSym _ _)
  · left; cases e; exact hc
  · exact absurd e.symm (burger_ne_toSym _ _)
  · right; cases e; exact hc

/-! ## The renewal predicates -/

/-- Strict record (in direction `σ = ±1`) at the end of the word. -/
def isRec (σ : ℤ) (w : List Sym) : Prop :=
  w ≠ [] ∧ ∀ k < w.length, σ * cntW (w.take k) < σ * cntW w

lemma ren_rec (σ : ℤ) (u v : List Sym) (hu : isRec σ u) (hv : v ≠ []) :
    isRec σ (u ++ v) ↔ isRec σ v := by
  constructor
  · rintro ⟨-, h⟩
    refine ⟨hv, fun k hk => ?_⟩
    have := h (u.length + k) (by simp; omega)
    rw [List.take_length_add_append, cntW_app, cntW_app, mul_add, mul_add] at this
    linarith
  · rintro ⟨-, h⟩
    refine ⟨by simp [hv], fun k hk => ?_⟩
    have hpos : 0 < σ * cntW v := by
      have := h 0 (List.length_pos_of_ne_nil hv); simpa [cntW] using this
    by_cases hk' : k ≤ u.length
    · rw [List.take_append_of_le_length hk']
      have : σ * cntW (u.take k) ≤ σ * cntW u := by
        rcases lt_or_eq_of_le hk' with hlt | heq
        · exact (hu.2 k hlt).le
        · rw [heq, List.take_length]
      rw [cntW_app, mul_add]; linarith
    · obtain ⟨k', rfl⟩ : ∃ k', k = u.length + k' := ⟨k - u.length, by omega⟩
      rw [List.take_length_add_append, cntW_app, cntW_app, mul_add, mul_add]
      have := h k' (by simp at hk; omega); linarith

lemma isRec_pre (σ : ℤ) (ω : ℕ → Sym) (n : ℕ) :
    isRec σ (pre n ω) ↔ n ≠ 0 ∧ ∀ k < n, σ * Wf ω k < σ * Wf ω n := by
  unfold isRec
  rw [pre_length]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun hn => h1 (by subst hn; rfl), fun k hk => ?_⟩
    have := h2 k hk; rwa [pre_take ω hk.le] at this
  · rintro ⟨h1, h2⟩
    refine ⟨pre_ne_nil ω h1, fun k hk => ?_⟩
    rw [pre_take ω hk.le]; exact h2 k hk

lemma noflex_of_rec (w : List Sym) (hw : isRec 1 w) : Demand.flex ∉ (reduce w.reverse).orders := by
  intro h
  rw [← mem_toWord_flex] at h
  obtain ⟨j, hj, hc⟩ := flex_neg_prefix _ h
  rw [List.length_reverse] at hj
  rw [List.take_reverse, cntW_rev] at hc
  have hsplit := cntW_app (w.take (w.length - j)) (w.drop (w.length - j))
  rw [List.take_append_drop] at hsplit
  by_cases hj0 : j = 0
  · subst hj0; simp [cntW] at hc
  · have := hw.2 (w.length - j) (by omega); simp at this; omega

/-- Empty order stack. -/
def predO (w : List Sym) : Prop := w ≠ [] ∧ (reduce w.reverse).orders = []

/-- Empty burger stack. -/
def predB (w : List Sym) : Prop := w ≠ [] ∧ (reduce w).burgers = []

/-- No hamburger orders, at a left record. -/
def predLH (w : List Sym) : Prop := Demand.ord .H ∉ (reduce w.reverse).orders ∧ isRec 1 w

/-- No hamburgers, at a right record. -/
def predRH (w : List Sym) : Prop := Burger.H ∉ (reduce w).burgers ∧ isRec (-1) w

lemma predO_nil : ¬ predO [] := fun h => h.1 rfl
lemma predB_nil : ¬ predB [] := fun h => h.1 rfl
lemma predLH_nil : ¬ predLH [] := fun h => h.2.1 rfl
lemma predRH_nil : ¬ predRH [] := fun h => h.2.1 rfl

lemma ren_O (u v : List Sym) (hu : predO u) (hv : v ≠ []) : predO (u ++ v) ↔ predO v := by
  unfold predO
  rw [List.reverse_append, orders_append_of_nil hu.2]
  simp [hv]

lemma ren_B (u v : List Sym) (hu : predB u) (hv : v ≠ []) : predB (u ++ v) ↔ predB v := by
  unfold predB
  rw [burgers_append_of_nil hu.2]
  simp [hv]

lemma ren_LH (u v : List Sym) (hu : predLH u) (hv : v ≠ []) : predLH (u ++ v) ↔ predLH v := by
  unfold predLH
  rw [ren_rec 1 u v hu.2 hv, List.reverse_append]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 ((orders_prefix_reduce_append _ _).subset h), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => ?_, h2⟩
    rcases orders_mem_append _ _ _ h with h | h
    · exact h1 h
    · exact hu.1 h

lemma ren_RH (u v : List Sym) (hu : predRH u) (hv : v ≠ []) : predRH (u ++ v) ↔ predRH v := by
  unfold predRH
  rw [ren_rec (-1) u v hu.2 hv]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 ((burgers_suffix_reduce_append u v).subset h), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => ?_, h2⟩
    rcases burgers_mem_append _ _ _ h with h | h
    · exact hu.1 h
    · exact h1 h

lemma Opred_iff (X : Seq) (j : ℕ) : Opred X j ↔ predO (pre (j + 1) (ZL X)) := by
  unfold Opred window predO
  rw [segL0]
  simp [pre_ne_nil (ZL X) (Nat.succ_ne_zero j)]

lemma Bpred_iff (X : Seq) (j : ℕ) : Bpred X j ↔ predB (pre j (ZR X)) := by
  unfold Bpred window predB
  rw [seg_ZR]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨pre_ne_nil _ (by omega), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    by_contra h0; push_neg at h0
    exact h1 (by rw [show j = 0 by omega]; rfl)

lemma isLeftRecord_iff (X : Seq) (j : ℕ) : IsLeftRecord X j ↔ isRec 1 (pre (j + 1) (ZL X)) := by
  unfold IsLeftRecord
  simp only [cnt_segL0]
  rw [up_record_iff (Wf (ZL X)) (Wf_zero _) (Wf_step _), isRec_pre]
  simp

lemma isRightRecord_iff (X : Seq) (j : ℕ) : IsRightRecord X j ↔ isRec (-1) (pre j (ZR X)) := by
  unfold IsRightRecord
  have : ∀ j' : ℕ, cntW (segment X 1 (j' : ℤ)) = Wf (ZR X) j' := fun j' => by rw [seg_ZR]; rfl
  simp only [this]
  rw [dn_record_iff (Wf (ZR X)) (Wf_zero _) (Wf_step _), isRec_pre]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, fun k hk => by have := h2 k hk; linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, fun k hk => by have := h2 k hk; linarith⟩

lemma LHpred_iff (X : Seq) (j : ℕ) : LHpred X j ↔ predLH (pre (j + 1) (ZL X)) := by
  unfold LHpred window predLH
  rw [segL0, isLeftRecord_iff]

lemma RHpred_iff (X : Seq) (j : ℕ) : RHpred X j ↔ predRH (pre j (ZR X)) := by
  unfold RHpred window predRH
  rw [seg_ZR, isRightRecord_iff, isRec_pre]
  constructor
  · rintro ⟨-, h2, h3⟩; exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩; exact ⟨by have := h3.1; omega, h2, h3⟩

end Blk

open Blk

/-! ## U5 (a), (b) -/

/-- **U5, part (a)**: all record minima exist `μ`-a.s. (the walk `𝒞` is a simple random walk). -/
theorem _root_.Sheffield.record_times_finite_ae (p : unitInterval) (m : ℕ) :
    ∀ᵐ X ∂(mu p), (∃ j : ℕ, 1 ≤ j ∧ cntW (segment X 1 j) = -((m + 1 : ℕ) : ℤ)) ∧
      ∃ j : ℕ, cntW (segment X (-(j : ℤ)) 0) = ((m + 1 : ℕ) : ℤ) := by
  filter_upwards [AM.fwd_unbdd p, AM.bwd_unbdd p] with X hf hb
  constructor
  · obtain ⟨k, hk⟩ := hf (m + 1)
    rw [segN_ZR] at hk
    obtain ⟨i, -, hi⟩ := ivt_dn (Wf (ZR X)) (Wf_zero _) (Wf_step _) (-((m + 1 : ℕ) : ℤ))
      (by omega) k hk
    refine ⟨i, ?_, by rw [seg_ZR]; exact hi⟩
    rcases i with _ | i
    · rw [Wf_zero] at hi; omega
    · omega
  · obtain ⟨j, hj⟩ := hb (m + 2)
    have hS : ∀ j : ℕ, Wf (ZL X) (j + 1) = (X 0).cnt + Var.Sw j X := by
      intro j
      induction j with
      | zero => simp [Wf, pre, ZL, cntW, Var.Sw]
      | succ j ih =>
        rw [Wf_succ, ih, Var.Sw, Var.Sw, Finset.sum_range_succ]
        simp only [Var.xi, ZL]
        push_cast; ring
    have hc : -1 ≤ (X 0).cnt := by cases X 0 <;> simp [Sym.cnt]
    obtain ⟨i, -, hi⟩ := ivt_up (Wf (ZL X)) (Wf_zero _) (Wf_step _) ((m + 1 : ℕ) : ℤ)
      (by positivity) (j + 1) (by rw [hS]; push_cast at hj ⊢; omega)
    rcases i with _ | i
    · rw [Wf_zero] at hi; omega
    · exact ⟨i, by rw [cnt_segL0]; exact hi⟩

/-- **U5, part (b)**: `E_1` is the excursion word `E` of l.463. -/
theorem _root_.Sheffield.Eright_one_eq_excursion (X : Seq)
    (h : ∃ j : ℕ, 1 ≤ j ∧ cntW (segment X 1 j) = -1) : Eright X 1 = excursion X := by
  set S := {j : ℕ | 1 ≤ j ∧ cntW (segment X 1 j) = -1} with hS
  have hmem : sInf S ∈ S := Nat.sInf_mem h
  have hK : Ktime X = sInf S - 1 := by
    unfold Ktime
    apply IsLeast.csInf_eq
    refine ⟨?_, ?_⟩
    · show cntW (segment X 1 (((sInf S - 1 : ℕ) : ℤ) + 1)) < 0
      rw [show (((sInf S - 1 : ℕ) : ℤ) + 1) = ((sInf S : ℕ) : ℤ) by
        have := hmem.1; push_cast [Nat.cast_sub this]; ring]
      rw [hmem.2]; norm_num
    · intro k hk
      have hk' : Wf (ZR X) (k + 1) < 0 := by
        have : cntW (segment X 1 ((k : ℤ) + 1)) < 0 := hk
        rwa [seg_ZR'] at this
      obtain ⟨i, hi, e⟩ := ivt_dn (Wf (ZR X)) (Wf_zero _) (Wf_step _) (-1) (by norm_num) (k + 1)
        (by omega)
      have hi1 : 1 ≤ i := by
        rcases i with _ | i
        · rw [Wf_zero] at e; omega
        · omega
      have : sInf S ≤ i := Nat.sInf_le ⟨hi1, by rw [seg_ZR]; exact e⟩
      omega
  have hR1 : Rtime X 1 = ((sInf S : ℕ) : ℤ) := by simp [Rtime, hS]
  have hR0 : Rtime X 0 = 0 := by simp [Rtime]
  unfold Eright excursion
  rw [show (1 : ℕ) - 1 = 0 from rfl, hR0, hR1, hK]
  have := hmem.1
  push_cast [Nat.cast_sub this]
  ring_nf

/-! ## U6 -/

lemma hD_L (p : unitInterval) : ∀ᵐ X ∂(mu p), ZL X ∈ Dset (Pc 1) := by
  filter_upwards [record_times_finite_ae p 0] with X hX
  obtain ⟨j, hj⟩ := hX.2
  exact ⟨j + 1, by show Wf _ _ = _; rw [← cnt_segL0, hj]; simp⟩

lemma hD_R (p : unitInterval) : ∀ᵐ X ∂(mu p), ZR X ∈ Dset (Pc (-1)) := by
  filter_upwards [record_times_finite_ae p 0] with X hX
  obtain ⟨j, -, hj⟩ := hX.1
  exact ⟨j, by show Wf _ _ = _; rw [Wf, ← seg_ZR, hj]; simp⟩

/-- **U6, part (b)** (l.505-506): the blocks `X(-L_m, -L_{m-1}-1)` are i.i.d., and so are the blocks
`X(R_{m-1}+1, R_m)`. -/
theorem _root_.Sheffield.LR_blocks_iid (p : unitInterval) :
    (iIndepFun (fun m X => leftBlock Ltime X m) (mu p) ∧
        ∀ m, IdentDistrib (fun X => leftBlock Ltime X m) (fun X => leftBlock Ltime X 0)
          (mu p) (mu p)) ∧
      (iIndepFun (fun m X => rightBlock Rtime X m) (mu p) ∧
        ∀ m, IdentDistrib (fun X => rightBlock Rtime X m) (fun X => rightBlock Rtime X 0)
          (mu p) (mu p)) := by
  obtain ⟨hiL, hidL, hallL⟩ := iid_blocks (symLaw p) (P := Pc 1) ZL measurable_ZL (map_ZL p)
    (hD_L p) (fun w => reduce w.reverse)
  obtain ⟨hiR, hidR, hallR⟩ := iid_blocks (symLaw p) (P := Pc (-1)) ZR measurable_ZR (map_ZR p)
    (hD_R p) reduce
  refine ⟨transfer hiL hidL (fun m => ?_), transfer hiR hidR (fun m => ?_)⟩
  · filter_upwards [hallL] with X hX
    exact leftBlock_eq Ltime _ X (fun m => Ltime_eq X hX m) m
  · filter_upwards [hallR] with X hX
    exact rightBlock_eq Rtime _ X (fun m => Rtime_eq X hX m) m

/-- **U6, part (c)** (l.502). If `O_1 < ∞` a.s., then a.s. there are infinitely many `O_m`, the
words `X(-O_m, -O_{m-1}-1)` are i.i.d., and each has an empty order stack. -/
theorem _root_.Sheffield.O_blocks_iid (p : unitInterval) (h : ∀ᵐ X ∂(mu p), ∃ j, Opred X j) :
    (∀ᵐ X ∂(mu p), {j | Opred X j}.Infinite) ∧
      iIndepFun (fun m X => leftBlock Otime X m) (mu p) ∧
      (∀ m, IdentDistrib (fun X => leftBlock Otime X m) (fun X => leftBlock Otime X 0)
        (mu p) (mu p)) ∧
      ∀ᵐ X ∂(mu p), ∀ m, (leftBlock Otime X m).orders = [] := by
  have hD : ∀ᵐ X ∂(mu p), ZL X ∈ Dset predO := by
    filter_upwards [h] with X hX
    obtain ⟨j, hj⟩ := hX
    exact ⟨j + 1, (Opred_iff X j).1 hj⟩
  obtain ⟨hi, hid, hall⟩ := iid_blocks (symLaw p) (P := predO) ZL measurable_ZL (map_ZL p) hD
    (fun w => reduce w.reverse)
  have key : ∀ X, AllD predO (ZL X) →
      {j | Opred X j}.Infinite ∧ ∀ m, Otime X m + 1 = start predO m (ZL X) := by
    intro X hA
    obtain ⟨hnth, hinf⟩ := left_times predO_nil ren_O (Opred X) (Opred_iff X) hA
    exact ⟨hinf, fun m => by unfold Otime; exact left_if predO_nil hA hnth m⟩
  have hae : ∀ m, (fun X => leftBlock Otime X m) =ᵐ[mu p]
      (fun X => reduce (blk predO m (ZL X)).reverse) := by
    intro m
    filter_upwards [hall] with X hX
    exact leftBlock_eq Otime predO X (key X hX).2 m
  obtain ⟨hi', hid'⟩ := transfer hi hid hae
  refine ⟨?_, hi', hid', ?_⟩
  · filter_upwards [hall] with X hX; exact (key X hX).1
  · filter_upwards [hall] with X hX
    intro m
    rw [leftBlock_eq Otime predO X (key X hX).2 m]
    exact (blk_P hX m).2

/-- **U6, part (d)** (l.503). If `B_1 < ∞` a.s., then a.s. there are infinitely many `B_m`, the
words `X(B_{m-1}+1, B_m)` are i.i.d., and each has an empty burger stack. -/
theorem _root_.Sheffield.B_blocks_iid (p : unitInterval) (h : ∀ᵐ X ∂(mu p), ∃ j, Bpred X j) :
    (∀ᵐ X ∂(mu p), {j | Bpred X j}.Infinite) ∧
      iIndepFun (fun m X => rightBlock Btime X m) (mu p) ∧
      (∀ m, IdentDistrib (fun X => rightBlock Btime X m) (fun X => rightBlock Btime X 0)
        (mu p) (mu p)) ∧
      ∀ᵐ X ∂(mu p), ∀ m, (rightBlock Btime X m).burgers = [] := by
  have hD : ∀ᵐ X ∂(mu p), ZR X ∈ Dset predB := by
    filter_upwards [h] with X hX
    obtain ⟨j, hj⟩ := hX
    exact ⟨j, (Bpred_iff X j).1 hj⟩
  obtain ⟨hi, hid, hall⟩ := iid_blocks (symLaw p) (P := predB) ZR measurable_ZR (map_ZR p) hD
    reduce
  have key : ∀ X, AllD predB (ZR X) →
      {j | Bpred X j}.Infinite ∧ ∀ m, Btime X m = start predB m (ZR X) := by
    intro X hA
    obtain ⟨hnth, hinf⟩ := right_times predB_nil ren_B (Bpred X) (Bpred_iff X) hA
    exact ⟨hinf, fun m => by unfold Btime; exact right_if predB_nil hA hnth m⟩
  have hae : ∀ m, (fun X => rightBlock Btime X m) =ᵐ[mu p]
      (fun X => reduce (blk predB m (ZR X))) := by
    intro m
    filter_upwards [hall] with X hX
    exact rightBlock_eq Btime predB X (key X hX).2 m
  obtain ⟨hi', hid'⟩ := transfer hi hid hae
  refine ⟨?_, hi', hid', ?_⟩
  · filter_upwards [hall] with X hX; exact (key X hX).1
  · filter_upwards [hall] with X hX
    intro m
    rw [rightBlock_eq Btime predB X (key X hX).2 m]
    exact (blk_P hX m).2

/-- **U6, part (e)** (l.507, and l.537). If `L^H_1 < ∞` a.s., then a.s. there are infinitely many
`L^H_m`, the words `X(-L^H_m, -L^H_{m-1}-1)` are i.i.d., each `L^H_m` is some `L_{j'}` (so each
block is a concatenation of blocks `X(-L_{j'}, -L_{j'-1}-1)`), and each block has no orders of
type `h` or `F` (l.537).

FAITHFULNESS NOTE: the paper does not say that the i.i.d. claim is conditional on `L^H_1 < ∞`. It
is meaningless otherwise, and the paper makes the same proviso for `O_m` and `B_m`. -/
theorem _root_.Sheffield.LH_blocks_iid (p : unitInterval) (h : ∀ᵐ X ∂(mu p), ∃ j, LHpred X j) :
    (∀ᵐ X ∂(mu p), {j | LHpred X j}.Infinite) ∧
      iIndepFun (fun m X => leftBlock LHtime X m) (mu p) ∧
      (∀ m, IdentDistrib (fun X => leftBlock LHtime X m) (fun X => leftBlock LHtime X 0)
        (mu p) (mu p)) ∧
      ∀ᵐ X ∂(mu p), ∀ m, (∃ m' : ℕ, 1 ≤ m' ∧ LHtime X (m + 1) = Ltime X m') ∧
        ∀ o ∈ (leftBlock LHtime X m).orders, o = .ord .C := by
  have hD : ∀ᵐ X ∂(mu p), ZL X ∈ Dset predLH := by
    filter_upwards [h] with X hX
    obtain ⟨j, hj⟩ := hX
    exact ⟨j + 1, (LHpred_iff X j).1 hj⟩
  obtain ⟨hi, hid, hall⟩ := iid_blocks (symLaw p) (P := predLH) ZL measurable_ZL (map_ZL p) hD
    (fun w => reduce w.reverse)
  have key : ∀ X, AllD predLH (ZL X) →
      {j | LHpred X j}.Infinite ∧ ∀ m, LHtime X m + 1 = start predLH m (ZL X) := by
    intro X hA
    obtain ⟨hnth, hinf⟩ := left_times predLH_nil ren_LH (LHpred X) (LHpred_iff X) hA
    exact ⟨hinf, fun m => by unfold LHtime; exact left_if predLH_nil hA hnth m⟩
  have hae : ∀ m, (fun X => leftBlock LHtime X m) =ᵐ[mu p]
      (fun X => reduce (blk predLH m (ZL X)).reverse) := by
    intro m
    filter_upwards [hall] with X hX
    exact leftBlock_eq LHtime predLH X (key X hX).2 m
  obtain ⟨hi', hid'⟩ := transfer hi hid hae
  refine ⟨?_, hi', hid', ?_⟩
  · filter_upwards [hall] with X hX; exact (key X hX).1
  · filter_upwards [hall] with X hX
    intro m
    refine ⟨?_, ?_⟩
    · have hmem : LHpred X (Nat.nth (LHpred X) m) := Nat.nth_mem_of_infinite (key X hX).1 m
      obtain ⟨m', hm', hleast⟩ := hmem.2
      refine ⟨m', hm', ?_⟩
      simp only [LHtime, Ltime, if_neg (Nat.succ_ne_zero m), if_neg (show m' ≠ 0 by omega),
        Nat.add_sub_cancel, hleast.csInf_eq]
    · rw [leftBlock_eq LHtime predLH X (key X hX).2 m]
      intro o ho
      have hb := blk_P hX m
      have hnf := noflex_of_rec _ hb.2
      rcases o with (_ | _) | _
      · rfl
      · exact absurd ho hb.1
      · exact absurd ho hnf

/-- **U6, part (f)** (l.508). If `R^H_1 < ∞` a.s., then a.s. there are infinitely many `R^H_m`, the
words `X(R^H_{m-1}+1, R^H_m)` are i.i.d., each `R^H_m` is some `R_{j'}`, and each block has no
burgers of type `H`.

FAITHFULNESS NOTE: as in `LH_blocks_iid`, the claim is made conditional on `R^H_1 < ∞`. The last
conjunct is the right-hand analogue of l.537, which the paper only invokes as "essentially the
same" (l.546). -/
theorem _root_.Sheffield.RH_blocks_iid (p : unitInterval) (h : ∀ᵐ X ∂(mu p), ∃ j, RHpred X j) :
    (∀ᵐ X ∂(mu p), {j | RHpred X j}.Infinite) ∧
      iIndepFun (fun m X => rightBlock RHtime X m) (mu p) ∧
      (∀ m, IdentDistrib (fun X => rightBlock RHtime X m) (fun X => rightBlock RHtime X 0)
        (mu p) (mu p)) ∧
      ∀ᵐ X ∂(mu p), ∀ m, (∃ m' : ℕ, 1 ≤ m' ∧ RHtime X (m + 1) = Rtime X m') ∧
        ∀ b ∈ (rightBlock RHtime X m).burgers, b = .C := by
  have hD : ∀ᵐ X ∂(mu p), ZR X ∈ Dset predRH := by
    filter_upwards [h] with X hX
    obtain ⟨j, hj⟩ := hX
    exact ⟨j, (RHpred_iff X j).1 hj⟩
  obtain ⟨hi, hid, hall⟩ := iid_blocks (symLaw p) (P := predRH) ZR measurable_ZR (map_ZR p) hD
    reduce
  have key : ∀ X, AllD predRH (ZR X) →
      {j | RHpred X j}.Infinite ∧ ∀ m, RHtime X m = start predRH m (ZR X) := by
    intro X hA
    obtain ⟨hnth, hinf⟩ := right_times predRH_nil ren_RH (RHpred X) (RHpred_iff X) hA
    exact ⟨hinf, fun m => by unfold RHtime; exact right_if predRH_nil hA hnth m⟩
  have hae : ∀ m, (fun X => rightBlock RHtime X m) =ᵐ[mu p]
      (fun X => reduce (blk predRH m (ZR X))) := by
    intro m
    filter_upwards [hall] with X hX
    exact rightBlock_eq RHtime predRH X (key X hX).2 m
  obtain ⟨hi', hid'⟩ := transfer hi hid hae
  refine ⟨?_, hi', hid', ?_⟩
  · filter_upwards [hall] with X hX; exact (key X hX).1
  · filter_upwards [hall] with X hX
    intro m
    refine ⟨?_, ?_⟩
    · have hmem : RHpred X (Nat.nth (RHpred X) m) := Nat.nth_mem_of_infinite (key X hX).1 m
      obtain ⟨m', hm', hleast⟩ := hmem.2.2
      refine ⟨m', hm', ?_⟩
      simp only [RHtime, Rtime, if_neg (Nat.succ_ne_zero m), if_neg (show m' ≠ 0 by omega),
        Nat.add_sub_cancel, hleast.csInf_eq]
    · rw [rightBlock_eq RHtime predRH X (key X hX).2 m]
      intro b hb'
      have hb := blk_P hX m
      cases b
      · rfl
      · exact absurd hb' hb.1

/-! ## U5 (c): the excursion decomposition -/

namespace Blk

instance instCountableReduced : Countable Reduced := by
  have : Function.Injective (fun r : Reduced => (r.orders, r.burgers)) := by
    intro a b h; cases a; cases b; simp_all
  exact this.countable

section law

variable {E : Type*} [MeasurableSpace E] [DiscreteMeasurableSpace E] [Countable E]
  (ν : Measure E) [IsProbabilityMeasure ν] {P : List E → Prop}

lemma meas_fun_blk0 {β : Type*} [MeasurableSpace β] (g : List E → β) :
    Measurable (fun ω => g (blk0 P ω)) := fun t _ => ms_blk0 (g ⁻¹' t)

lemma Dnull {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (Z : Ω → ℕ → E) (hZ : Measurable Z)
    (hmap : μ.map Z = mm ν) (hD : ∀ᵐ x ∂μ, Z x ∈ Dset P) : mm ν (Dset P)ᶜ = 0 := by
  rw [← hmap, Measure.map_apply hZ ms_D.compl]; rw [ae_iff] at hD; exact hD

lemma mm_coord0 (A : Set E) : mm ν {ω | ω 0 ∈ A} = ν A := by
  have h : (mm ν).map (fun ω : ℕ → E => ω 0) = ν := Measure.infinitePi_map_eval _ 0
  rw [show {ω : ℕ → E | ω 0 ∈ A} = (fun ω : ℕ → E => ω 0) ⁻¹' A from rfl,
    ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete, h]

omit [MeasurableSpace E] [DiscreteMeasurableSpace E] [Countable E] in
lemma dropLast_snoc (l : List E) (a : E) : (l ++ [a]).dropLast = l := by simp

omit [MeasurableSpace E] [DiscreteMeasurableSpace E] [Countable E] in
lemma getLast?_snoc (l : List E) (a : E) : (l ++ [a]).getLast? = some a := by simp

lemma law_split (hD : mm ν (Dset P)ᶜ = 0) (hP0 : ¬ P []) (d : E) (Q : List E → Prop)
    (G : Set E) (hfac : ∀ (w : List E) (s : E), w ++ [s] ∈ Tset P (w.length + 1) ↔ Q w ∧ s ∈ G)
    (W : Set (List E)) (Ss : Set E) :
    mm ν {ω | (blk0 P ω).dropLast ∈ W ∧ (blk0 P ω).getLast?.getD d ∈ Ss} =
      (∑' n, mm ν {ω | pre n ω ∈ W ∩ {w | Q w}}) * ν (Ss ∩ G) := by
  have h := decomp ν hD {b | b.dropLast ∈ W ∧ b.getLast?.getD d ∈ Ss} (C := Set.univ)
    MeasurableSet.univ
  simp only [Set.mem_univ, Set.setOf_true, Set.inter_univ, measure_univ, mul_one] at h
  have e : {ω | (blk0 P ω).dropLast ∈ W ∧ (blk0 P ω).getLast?.getD d ∈ Ss} =
      {ω | blk0 P ω ∈ {b : List E | b.dropLast ∈ W ∧ b.getLast?.getD d ∈ Ss}} := rfl
  rw [e, h, tsum_eq_zero_add' ENNReal.summable, ← ENNReal.tsum_mul_right]
  have h0 : {ω : ℕ → E | pre 0 ω ∈
      {b : List E | b.dropLast ∈ W ∧ b.getLast?.getD d ∈ Ss} ∩ Tset P 0} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hT⟩; exact hP0 hT.1
  rw [h0, measure_empty, zero_add]
  congr 1; funext k
  have hs : {ω : ℕ → E | pre (k + 1) ω ∈
      {b : List E | b.dropLast ∈ W ∧ b.getLast?.getD d ∈ Ss} ∩ Tset P (k + 1)} =
      {ω | pre k ω ∈ W ∩ {w | Q w}} ∩ (sh k) ⁻¹' {ω' | ω' 0 ∈ Ss ∩ G} := by
    ext ω
    have hf := hfac (pre k ω) (ω k)
    rw [pre_length] at hf
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, pre_succ, dropLast_snoc,
      getLast?_snoc, Option.getD_some, hf]
    show _ ↔ _ ∧ ω (k + 0) ∈ Ss ∧ ω (k + 0) ∈ G
    simp only [Nat.add_zero]; tauto
  have hCm : MeasurableSet {ω' : ℕ → E | ω' 0 ∈ Ss ∩ G} :=
    (measurable_pi_apply 0) MeasurableSet.of_discrete
  rw [hs, indep_pre_sh ν k (W ∩ {w | Q w}) hCm, mm_coord0]

lemma mm_pre_rev (n : ℕ) (U : Set (List E)) :
    mm ν {ω | (pre n ω).reverse ∈ U} = mm ν {ω | pre n ω ∈ U} := by
  set e : ℕ → ℕ := fun i => if i < n then n - 1 - i else i with he
  have hinj : Function.Injective e := by
    intro a b h; simp only [he] at h; split_ifs at h <;> omega
  have hmap := map_reindex ν e hinj
  have hm : Measurable (fun (ω : ℕ → E) (i : ℕ) => ω (e i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hset : {ω : ℕ → E | (pre n ω).reverse ∈ U} =
      (fun (ω : ℕ → E) (i : ℕ) => ω (e i)) ⁻¹' {ω | pre n ω ∈ U} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    have : pre n (fun i => ω (e i)) = (pre n ω).reverse := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        have hi : i < n := by simpa using h1
        simp only [pre, List.getElem_map, List.getElem_range, List.getElem_reverse,
          List.length_map, List.length_range]
        simp only [he, if_pos hi]
    rw [this]
  rw [hset, ← Measure.map_apply hm (ms_pre n U), hmap]

end law

/-- The last symbol (junk `F`). -/
def lastD (w : List Sym) : Sym := w.getLast?.getD .flex

/-- `(V, E)` read off a right record block. -/
def gR (w : List Sym) : Sym × Reduced := (lastD w, reduce w.dropLast)

/-- `(V, E)` read off a left record block (in `ZL` order). -/
def gL (w : List Sym) : Sym × Reduced := (lastD w, reduce w.dropLast.reverse)

lemma pre_dropLast {E : Type*} (n : ℕ) (ω : ℕ → E) : (pre (n + 1) ω).dropLast = pre n ω := by
  rw [pre_succ, dropLast_snoc]

lemma pre_lastD (n : ℕ) (ω : ℕ → Sym) : lastD (pre (n + 1) ω) = ω n := by
  simp [lastD, pre_succ]

lemma Pc_nil (c : ℤ) (hc : c ≠ 0) : ¬ Pc c [] := fun h => hc (by simpa [Pc, cntW] using h.symm)

lemma recordPair_R (X : Seq) (hA : AllD (Pc (-1)) (ZR X)) (m : ℕ) :
    recordPair X (.inr m) = gR (blk (Pc (-1)) m (ZR X)) := by
  have hR := Rtime_eq X hA
  have hpos := tau_pos (Pc_nil (-1) (by norm_num)) (hA m)
  obtain ⟨L, hL⟩ : ∃ L, tau (Pc (-1)) (sh (start (Pc (-1)) m (ZR X)) (ZR X)) = L + 1 :=
    ⟨tau (Pc (-1)) (sh (start (Pc (-1)) m (ZR X)) (ZR X)) - 1, by omega⟩
  have hs := start_succ' (P := Pc (-1)) m (ZR X)
  rw [hL] at hs
  simp only [recordPair, Sum.elim_inr, Vright, Eright, blk, blk0, gR]
  rw [hL, pre_dropLast, pre_lastD, Nat.add_sub_cancel]
  simp only [hR]
  rw [hs]
  refine Prod.ext ?_ ?_
  · show X _ = X _
    congr 1
    all_goals (push_cast; ring)
  · show window X _ _ = reduce _
    unfold window; congr 1; exact seg_R X _ _ _ _ rfl (by push_cast; ring)

lemma recordPair_L (X : Seq) (hA : AllD (Pc 1) (ZL X)) (m : ℕ) :
    recordPair X (.inl m) = gL (blk (Pc 1) m (ZL X)) := by
  have hLt := Ltime_eq X hA
  have hpos := tau_pos (Pc_nil 1 (by norm_num)) (hA m)
  obtain ⟨L, hL⟩ : ∃ L, tau (Pc 1) (sh (start (Pc 1) m (ZL X)) (ZL X)) = L + 1 :=
    ⟨tau (Pc 1) (sh (start (Pc 1) m (ZL X)) (ZL X)) - 1, by omega⟩
  have hs := start_succ' (P := Pc 1) m (ZL X)
  rw [hL] at hs
  have e1 := hLt (m + 1)
  have e0 := hLt m
  rw [hs] at e1
  simp only [recordPair, Sum.elim_inl, Vleft, Eleft, blk, blk0, gL]
  rw [hL, pre_dropLast, pre_lastD, Nat.add_sub_cancel]
  refine Prod.ext ?_ ?_
  · show X _ = X _
    congr 1; push_cast at e1 ⊢; omega
  · show window X _ _ = reduce _
    unfold window; congr 1
    apply seg_L X _ _ _ _
    · push_cast at e1 ⊢; omega
    · omega

lemma indep_LR (p : unitInterval) {A B : Set (ℕ → Sym)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    mu p (ZL ⁻¹' A ∩ ZR ⁻¹' B) = mu p (ZL ⁻¹' A) * mu p (ZR ⁻¹' B) := by
  set M : ℤ → MeasurableSpace Seq :=
    fun i => MeasurableSpace.comap (fun X : Seq => X i) inferInstance with hM
  have hi : iIndepFun (fun (i : ℤ) (X : Seq) => X i) (mu p) := by
    unfold mu
    exact iIndepFun_infinitePi (P := fun _ : ℤ => symLaw p) (X := fun _ => id)
      (fun _ => measurable_id)
  have hI : iIndep M (mu p) := (iIndepFun_iff_iIndep _ _ _).1 hi
  have hle : ∀ i, M i ≤ MeasurableSpace.pi := fun i => (measurable_pi_apply i).comap_le
  have hind := indep_iSup_of_disjoint hle hI (S := Set.Iic 0) (T := Set.Ioi 0)
    (Set.disjoint_left.2 fun i h1 h2 => by simp at h1 h2; omega)
  have h1 : MeasurableSet[⨆ i ∈ Set.Iic (0 : ℤ), M i] (ZL ⁻¹' A) := by
    have hr : Measurable[⨆ i ∈ Set.Iic (0 : ℤ), M i] ZL := by
      letI : MeasurableSpace Seq := ⨆ i ∈ Set.Iic (0 : ℤ), M i
      exact measurable_pi_iff.2 fun n =>
        Measurable.of_comap_le (le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Iic (0 : ℤ)) => M i)
          (-(n : ℤ)) (by simp) le_rfl)
    exact hr hA
  have h2 : MeasurableSet[⨆ i ∈ Set.Ioi (0 : ℤ), M i] (ZR ⁻¹' B) := by
    have hr : Measurable[⨆ i ∈ Set.Ioi (0 : ℤ), M i] ZR := by
      letI : MeasurableSpace Seq := ⨆ i ∈ Set.Ioi (0 : ℤ), M i
      exact measurable_pi_iff.2 fun n =>
        Measurable.of_comap_le (le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Ioi (0 : ℤ)) => M i)
          ((n : ℤ) + 1) (by simp only [Set.mem_Ioi]; omega) le_rfl)
    exact hr hB
  exact (Indep_iff _ _ _).1 hind _ _ h1 h2

/-! ### The laws of `(V, E)` -/

lemma ivt_up' (f : ℕ → ℤ) (h0 : f 0 = 0) (hs : ∀ i, f (i + 1) ≤ f i + 1)
    (a : ℤ) (ha : 0 ≤ a) : ∀ n, a ≤ f n → ∃ i ≤ n, f i = a := by
  intro n
  induction n with
  | zero => intro h; exact ⟨0, le_rfl, by omega⟩
  | succ n ih =>
    intro h
    by_cases h' : a ≤ f n
    · obtain ⟨i, hi, e⟩ := ih h'; exact ⟨i, by omega, e⟩
    · exact ⟨n + 1, le_rfl, by have := hs n; omega⟩

lemma ivt_dn' (f : ℕ → ℤ) (h0 : f 0 = 0) (hs : ∀ i, f i - 1 ≤ f (i + 1))
    (a : ℤ) (ha : a ≤ 0) : ∀ n, f n ≤ a → ∃ i ≤ n, f i = a := by
  intro n
  induction n with
  | zero => intro h; exact ⟨0, le_rfl, by omega⟩
  | succ n ih =>
    intro h
    by_cases h' : f n ≤ a
    · obtain ⟨i, hi, e⟩ := ih h'; exact ⟨i, by omega, e⟩
    · exact ⟨n + 1, le_rfl, by have := hs n; omega⟩

lemma take_step (w : List Sym) (i : ℕ) :
    cntW (w.take i) - 1 ≤ cntW (w.take (i + 1)) ∧ cntW (w.take (i + 1)) ≤ cntW (w.take i) + 1 := by
  rw [List.take_succ, cntW_app]
  rcases w[i]? with _ | s
  · simp [cntW]
  · cases s <;> simp [cntW, Sym.cnt] <;> omega

/-- Excursion words (right): balanced, never at `-1`. -/
def QR (w : List Sym) : Prop := cntW w = 0 ∧ ∀ k ≤ w.length, cntW (w.take k) ≠ -1

/-- Excursion words (left, in `ZL` order): balanced, never at `+1`. -/
def QL (w : List Sym) : Prop := cntW w = 0 ∧ ∀ k ≤ w.length, cntW (w.take k) ≠ 1

/-- Orders. -/
def GOrd : Set Sym := {s | s.cnt = -1}

/-- Burgers. -/
def GBur : Set Sym := {s | s.cnt = 1}

lemma cnt_pm (s : Sym) : s.cnt = 1 ∨ s.cnt = -1 := by cases s <;> simp [Sym.cnt]

lemma hfac_R (w : List Sym) (s : Sym) :
    w ++ [s] ∈ Tset (Pc (-1)) (w.length + 1) ↔ QR w ∧ s ∈ GOrd := by
  have htk : ∀ k < w.length + 1, (w ++ [s]).take k = w.take k := fun k hk =>
    List.take_append_of_le_length (by omega)
  have hc : cntW (w ++ [s]) = cntW w + s.cnt := by rw [cntW_app]; simp [cntW]
  simp only [Tset, Set.mem_setOf_eq, Pc, QR, GOrd]
  constructor
  · rintro ⟨h1, h2⟩
    rw [hc] at h1
    have h2' : ∀ k ≤ w.length, cntW (w.take k) ≠ -1 := fun k hk => by
      have := h2 k (by omega); rwa [htk k (by omega)] at this
    have hs : s.cnt = -1 := by
      rcases cnt_pm s with h | h
      · exfalso
        obtain ⟨i, hi, e⟩ := ivt_dn' (fun k => cntW (w.take k)) (by simp [cntW])
          (fun i => (take_step w i).1) (-1) (by norm_num) w.length
          (by show cntW (w.take w.length) ≤ -1; rw [List.take_length]; omega)
        exact h2' i hi e
      · exact h
    exact ⟨⟨by omega, h2'⟩, hs⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h3' : s.cnt = -1 := h3
    refine ⟨by rw [hc]; omega, fun k hk => by rw [htk k hk]; exact h2 k (by omega)⟩

lemma hfac_L (w : List Sym) (s : Sym) :
    w ++ [s] ∈ Tset (Pc 1) (w.length + 1) ↔ QL w ∧ s ∈ GBur := by
  have htk : ∀ k < w.length + 1, (w ++ [s]).take k = w.take k := fun k hk =>
    List.take_append_of_le_length (by omega)
  have hc : cntW (w ++ [s]) = cntW w + s.cnt := by rw [cntW_app]; simp [cntW]
  simp only [Tset, Set.mem_setOf_eq, Pc, QL, GBur]
  constructor
  · rintro ⟨h1, h2⟩
    rw [hc] at h1
    have h2' : ∀ k ≤ w.length, cntW (w.take k) ≠ 1 := fun k hk => by
      have := h2 k (by omega); rwa [htk k (by omega)] at this
    have hs : s.cnt = 1 := by
      rcases cnt_pm s with h | h
      · exact h
      · exfalso
        obtain ⟨i, hi, e⟩ := ivt_up' (fun k => cntW (w.take k)) (by simp [cntW])
          (fun i => (take_step w i).2) 1 (by norm_num) w.length
          (by show 1 ≤ cntW (w.take w.length); rw [List.take_length]; omega)
        exact h2' i hi e
    exact ⟨⟨by omega, h2'⟩, hs⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h3' : s.cnt = 1 := h3
    refine ⟨by rw [hc]; omega, fun k hk => by rw [htk k hk]; exact h2 k (by omega)⟩

lemma QL_rev (w : List Sym) : QL w ↔ QR w.reverse := by
  unfold QL QR
  rw [cntW_rev, List.length_reverse]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun k hk => ?_⟩
    rw [List.take_reverse, cntW_rev]
    have hsplit := cntW_app (w.take (w.length - k)) (w.drop (w.length - k))
    rw [List.take_append_drop] at hsplit
    have := h2 (w.length - k) (by omega)
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun k hk => ?_⟩
    have := h2 (w.length - k) (by omega)
    rw [List.take_reverse, cntW_rev, show w.length - (w.length - k) = k by omega] at this
    have hsplit := cntW_app (w.take k) (w.drop k)
    rw [List.take_append_drop] at hsplit
    omega

section symlaw

variable (p : unitInterval)

lemma h2inv : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

lemma symLaw_GOrd : symLaw p GOrd = 2⁻¹ := by
  have h0 : (0 : ℝ) ≤ p := p.2.1
  have h1 : (p : ℝ) ≤ 1 := p.2.2
  simp [symLaw, GOrd, Sym.cnt]
  rw [h2inv, ← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1; ring

lemma rol_split (s : Sym) : symLaw p ({s} ∩ GOrd) = recordOrderLaw p {s} * symLaw p GOrd := by
  have h0 : (0 : ℝ) ≤ p := p.2.1
  have h1 : (p : ℝ) ≤ 1 := p.2.2
  rw [symLaw_GOrd]
  rcases s with b | b | _
  · rw [show ({Sym.burger b} ∩ GOrd) = ∅ from Set.eq_empty_iff_forall_notMem.2 fun x ⟨hx1, hx2⟩ => by
      rw [Set.mem_singleton_iff] at hx1; subst hx1; simp [GOrd, Sym.cnt] at hx2]
    cases b <;> simp [recordOrderLaw]
  · rw [Set.inter_eq_left.2 (Set.singleton_subset_iff.2 (by simp [GOrd, Sym.cnt]))]
    cases b <;> simp [symLaw, recordOrderLaw] <;>
      (rw [h2inv, ← ENNReal.ofReal_mul (by linarith)]; congr 1; ring)
  · rw [Set.inter_eq_left.2 (Set.singleton_subset_iff.2 (by simp [GOrd, Sym.cnt]))]
    simp [symLaw, recordOrderLaw]
    rw [h2inv, ← ENNReal.ofReal_mul (by linarith)]; congr 1; ring

lemma bul_split (s : Sym) : symLaw p ({s} ∩ GBur) = burgerUnifLaw {s} * symLaw p GOrd := by
  rw [symLaw_GOrd]
  rcases s with b | b | _
  · rw [Set.inter_eq_left.2 (Set.singleton_subset_iff.2 (by simp [GBur, Sym.cnt]))]
    cases b <;> simp [symLaw, burgerUnifLaw] <;>
      (rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num)
  · rw [show ({Sym.order b} ∩ GBur) = ∅ from Set.eq_empty_iff_forall_notMem.2 fun x ⟨hx1, hx2⟩ => by
      rw [Set.mem_singleton_iff] at hx1; subst hx1; simp [GBur, Sym.cnt] at hx2]
    simp [burgerUnifLaw]
  · rw [show ({Sym.flex} ∩ GBur) = ∅ from Set.eq_empty_iff_forall_notMem.2 fun x ⟨hx1, hx2⟩ => by
      rw [Set.mem_singleton_iff] at hx1; subst hx1; simp [GBur, Sym.cnt] at hx2]
    simp [burgerUnifLaw]

end symlaw

lemma law_R (p : unitInterval) (hD : mm (symLaw p) (Dset (Pc (-1)))ᶜ = 0) :
    (mm (symLaw p)).map (fun ω => gR (blk0 (Pc (-1)) ω)) =
      (recordOrderLaw p).prod
        ((mm (symLaw p)).map (fun ω => reduce (blk0 (Pc (-1)) ω).dropLast)) := by
  have hm1 : Measurable (fun ω => gR (blk0 (Pc (-1)) ω)) := meas_fun_blk0 gR
  have hm2 : Measurable (fun ω => reduce (blk0 (Pc (-1)) ω).dropLast) :=
    meas_fun_blk0 (fun b => reduce b.dropLast)
  apply Measure.ext_of_singleton
  rintro ⟨s, r⟩
  rw [Measure.map_apply hm1 (MeasurableSet.singleton _),
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.map_apply hm2 (MeasurableSet.singleton _)]
  have e1 : (fun ω => gR (blk0 (Pc (-1)) ω)) ⁻¹' ({s} ×ˢ {r}) =
      {ω | (blk0 (Pc (-1)) ω).dropLast ∈ reduce ⁻¹' {r} ∧
        (blk0 (Pc (-1)) ω).getLast?.getD Sym.flex ∈ ({s} : Set Sym)} := by
    ext ω; simp [gR, lastD, and_comm]
  have e2 : (fun ω => reduce (blk0 (Pc (-1)) ω).dropLast) ⁻¹' {r} =
      {ω | (blk0 (Pc (-1)) ω).dropLast ∈ reduce ⁻¹' {r} ∧
        (blk0 (Pc (-1)) ω).getLast?.getD Sym.flex ∈ (Set.univ : Set Sym)} := by
    ext ω; simp
  rw [e1, e2, law_split _ hD (Pc_nil (-1) (by norm_num)) .flex QR GOrd hfac_R,
    law_split _ hD (Pc_nil (-1) (by norm_num)) .flex QR GOrd hfac_R, Set.univ_inter,
    rol_split p s]
  ring

lemma law_L (p : unitInterval) (hDL : mm (symLaw p) (Dset (Pc 1))ᶜ = 0)
    (hDR : mm (symLaw p) (Dset (Pc (-1)))ᶜ = 0) :
    (mm (symLaw p)).map (fun ω => gL (blk0 (Pc 1) ω)) =
      burgerUnifLaw.prod
        ((mm (symLaw p)).map (fun ω => reduce (blk0 (Pc (-1)) ω).dropLast)) := by
  have hm1 : Measurable (fun ω => gL (blk0 (Pc 1) ω)) := meas_fun_blk0 gL
  have hm2 : Measurable (fun ω => reduce (blk0 (Pc (-1)) ω).dropLast) :=
    meas_fun_blk0 (fun b => reduce b.dropLast)
  apply Measure.ext_of_singleton
  rintro ⟨s, r⟩
  rw [Measure.map_apply hm1 (MeasurableSet.singleton _),
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.map_apply hm2 (MeasurableSet.singleton _)]
  have e1 : (fun ω => gL (blk0 (Pc 1) ω)) ⁻¹' ({s} ×ˢ {r}) =
      {ω | (blk0 (Pc 1) ω).dropLast ∈ (fun w => reduce w.reverse) ⁻¹' {r} ∧
        (blk0 (Pc 1) ω).getLast?.getD Sym.flex ∈ ({s} : Set Sym)} := by
    ext ω; simp [gL, lastD, and_comm]
  have e2 : (fun ω => reduce (blk0 (Pc (-1)) ω).dropLast) ⁻¹' {r} =
      {ω | (blk0 (Pc (-1)) ω).dropLast ∈ reduce ⁻¹' {r} ∧
        (blk0 (Pc (-1)) ω).getLast?.getD Sym.flex ∈ (Set.univ : Set Sym)} := by
    ext ω; simp
  rw [e1, e2, law_split _ hDL (Pc_nil 1 (by norm_num)) .flex QL GBur hfac_L,
    law_split _ hDR (Pc_nil (-1) (by norm_num)) .flex QR GOrd hfac_R, Set.univ_inter,
    bul_split p s]
  have hsum : (∑' n, mm (symLaw p) {ω | pre n ω ∈ (fun w => reduce w.reverse) ⁻¹' {r} ∩
      {w | QL w}}) = ∑' n, mm (symLaw p) {ω | pre n ω ∈ reduce ⁻¹' {r} ∩ {w | QR w}} := by
    congr 1; funext n
    rw [← mm_pre_rev (symLaw p) n]
    congr 1; ext ω
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, QL_rev,
      List.reverse_reverse]
  rw [hsum]
  ring

end Blk

/-- **U5, part (c)** (l.474). The pairs `(V_i, E_i)`, `i ≠ 0`, are independent. Within each pair,
`V_i` and `E_i` are independent. `V_i` is uniform on `{C,H}` for `i < 0`, and has law
`((1-p)/2, (1-p)/2, p)` on `{h, c, F}` for `i > 0`. Every `E_i` has the law of `E`.
Together these say: all `V_i` and `E_i` are mutually independent, the `E_i` are i.i.d. with the
law of `E` (in particular `E_1` and `E_{-1}` have the same law), and the `V_i` have the stated
laws. -/
theorem _root_.Sheffield.excursion_decomposition (p : unitInterval) :
    iIndepFun (fun (i : ℕ ⊕ ℕ) (X : Seq) => recordPair X i) (mu p) ∧
      (∀ m : ℕ, (mu p).map (fun X => recordPair X (.inl m)) =
        burgerUnifLaw.prod ((mu p).map excursion)) ∧
      (∀ m : ℕ, (mu p).map (fun X => recordPair X (.inr m)) =
        (recordOrderLaw p).prod ((mu p).map excursion)) := by
  obtain ⟨hiL, hidL, hallL⟩ := iid_blocks (symLaw p) (P := Pc 1) ZL measurable_ZL (map_ZL p)
    (hD_L p) gL
  obtain ⟨hiR, hidR, hallR⟩ := iid_blocks (symLaw p) (P := Pc (-1)) ZR measurable_ZR (map_ZR p)
    (hD_R p) gR
  have hDL := Dnull (symLaw p) ZL measurable_ZL (map_ZL p) (hD_L p)
  have hDR := Dnull (symLaw p) ZR measurable_ZR (map_ZR p) (hD_R p)
  set G : ℕ ⊕ ℕ → Seq → Sym × Reduced := fun i X =>
    Sum.elim (fun m => gL (blk (Pc 1) m (ZL X))) (fun m => gR (blk (Pc (-1)) m (ZR X))) i
    with hG
  have hae : ∀ i, (fun X => recordPair X i) =ᵐ[mu p] G i := by
    rintro (m | m)
    · filter_upwards [hallL] with X hX; exact recordPair_L X hX m
    · filter_upwards [hallR] with X hX; exact recordPair_R X hX m
  have hmeasS : ∀ t : Set (Sym × Reduced), MeasurableSet t := fun t =>
    (Set.to_countable t).measurableSet
  have hindG : iIndepFun G (mu p) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    set A : Set (ℕ → Sym) := {ω | ∀ m ∈ S.toLeft, gL (blk (Pc 1) m ω) ∈ sets (.inl m)} with hA
    set B : Set (ℕ → Sym) :=
      {ω | ∀ m ∈ S.toRight, gR (blk (Pc (-1)) m ω) ∈ sets (.inr m)} with hB
    have hAm : MeasurableSet A := by
      have : A = ⋂ m ∈ S.toLeft, {ω | blk (Pc 1) m ω ∈ gL ⁻¹' sets (.inl m)} := by
        ext; simp [hA]
      rw [this]; exact Finset.measurableSet_biInter _ fun m _ => ms_blk m _
    have hBm : MeasurableSet B := by
      have : B = ⋂ m ∈ S.toRight, {ω | blk (Pc (-1)) m ω ∈ gR ⁻¹' sets (.inr m)} := by
        ext; simp [hB]
      rw [this]; exact Finset.measurableSet_biInter _ fun m _ => ms_blk m _
    have hset : (⋂ i ∈ S, G i ⁻¹' sets i) = ZL ⁻¹' A ∩ ZR ⁻¹' B := by
      ext X
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, hA, hB, Set.mem_setOf_eq,
        Finset.mem_toLeft, Finset.mem_toRight, hG]
      constructor
      · intro h; exact ⟨fun m hm => h _ hm, fun m hm => h _ hm⟩
      · rintro ⟨h1, h2⟩ (m | m) hm
        · exact h1 m hm
        · exact h2 m hm
    have hL : mu p (ZL ⁻¹' A) = ∏ m ∈ S.toLeft, mu p (G (.inl m) ⁻¹' sets (.inl m)) := by
      have := hiL.measure_inter_preimage_eq_mul S.toLeft (sets := fun m => sets (.inl m))
        (fun _ _ => hmeasS _)
      rw [show (∏ m ∈ S.toLeft, mu p (G (.inl m) ⁻¹' sets (.inl m))) =
        ∏ m ∈ S.toLeft, mu p ((fun x => gL (blk (Pc 1) m (ZL x))) ⁻¹' sets (.inl m)) from rfl,
        ← this]
      congr 1; ext X; simp [hA]
    have hR : mu p (ZR ⁻¹' B) = ∏ m ∈ S.toRight, mu p (G (.inr m) ⁻¹' sets (.inr m)) := by
      have := hiR.measure_inter_preimage_eq_mul S.toRight (sets := fun m => sets (.inr m))
        (fun _ _ => hmeasS _)
      rw [show (∏ m ∈ S.toRight, mu p (G (.inr m) ⁻¹' sets (.inr m))) =
        ∏ m ∈ S.toRight, mu p ((fun x => gR (blk (Pc (-1)) m (ZR x))) ⁻¹' sets (.inr m)) from rfl,
        ← this]
      congr 1; ext X; simp [hB]
    rw [hset, indep_LR p hAm hBm, hL, hR, Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  have hmR : Measurable (fun ω => reduce (blk0 (Pc (-1)) ω).dropLast) :=
    meas_fun_blk0 (fun b => reduce b.dropLast)
  have hmgR : Measurable (fun ω => gR (blk0 (Pc (-1)) ω)) := meas_fun_blk0 gR
  have hmgL : Measurable (fun ω => gL (blk0 (Pc 1) ω)) := meas_fun_blk0 gL
  have hexc : (mu p).map excursion =
      (mm (symLaw p)).map (fun ω => reduce (blk0 (Pc (-1)) ω).dropLast) := by
    have : excursion =ᵐ[mu p] (fun X => reduce (blk0 (Pc (-1)) (ZR X)).dropLast) := by
      filter_upwards [hallR, record_times_finite_ae p 0] with X hX hrec
      rw [← Eright_one_eq_excursion X (by
        obtain ⟨j, hj1, hj⟩ := hrec.1; exact ⟨j, hj1, by simpa using hj⟩)]
      have := congrArg Prod.snd (recordPair_R X hX 0)
      simpa [recordPair, gR, blk_zero] using this
    rw [Measure.map_congr this,
      show (fun X => reduce (blk0 (Pc (-1)) (ZR X)).dropLast) =
        (fun ω => reduce (blk0 (Pc (-1)) ω).dropLast) ∘ ZR from rfl,
      ← Measure.map_map hmR measurable_ZR, map_ZR]
  refine ⟨hindG.congr (fun i => (hae i).symm), fun m => ?_, fun m => ?_⟩
  · rw [Measure.map_congr (hae (.inl m)),
      show G (.inl m) = fun x => gL (blk (Pc 1) m (ZL x)) from rfl, (hidL m).map_eq,
      show (fun x => gL (blk (Pc 1) 0 (ZL x))) = (fun ω => gL (blk0 (Pc 1) ω)) ∘ ZL by
        funext x; simp [blk_zero],
      ← Measure.map_map hmgL measurable_ZL, map_ZL, law_L p hDL hDR, hexc]
  · rw [Measure.map_congr (hae (.inr m)),
      show G (.inr m) = fun x => gR (blk (Pc (-1)) m (ZR x)) from rfl, (hidR m).map_eq,
      show (fun x => gR (blk (Pc (-1)) 0 (ZR x))) = (fun ω => gR (blk0 (Pc (-1)) ω)) ∘ ZR by
        funext x; simp [blk_zero],
      ← Measure.map_map hmgR measurable_ZR, map_ZR, law_R p hDR, hexc]

/-! ## L5: `E|E| < ∞` when `χ < 2` (l.486)

Following the paper. `J`-blocks (`PJ`) of `ZL X = (X(0), X(-1), …)` are i.i.d., each reduces to
`k` orders and one burger, so its count is `2 - |reduced block| ≤ 1`, with mean `2 - χ > 0`. Let
`S_k` be the sum of the first `k` block counts and `T_N = min(N, first k with S_k = 1)`. Wald's
identity gives `(2 - χ) E[T_N] = E[S_{T_N}] ≤ 1`. Hence `S` hits `1` a.s., and when it does, at
block `M`, the burger count of `X(-L_1+1, 0) = E_{-1}` is at most `M`. So `E[#burgers E_{-1}] ≤
1/(2-χ)`, and `|E_{-1}| = 2 #burgers`, and `E_{-1}` has the law of `E`. The counts of `C, H, c, h`
follow from the `H/C` symmetry, `#burgers = #orders` and the absence of `F` in `E`. -/

namespace Blk

/-- `J`-blocks: the reduced word (in `X` order) has a burger. -/
def PJ (w : List Sym) : Prop := (reduce w.reverse).burgers ≠ []

lemma PJ_nil : ¬ PJ [] := fun h => h rfl

lemma cnt_toWord (r : Reduced) : cntW r.toWord = (r.burgers.length : ℤ) - r.orders.length := by
  simp only [cntW, Reduced.toWord, List.map_append, List.map_map, List.sum_append,
    Function.comp_def]
  rw [orders_cnt, burgers_cnt]; ring

lemma countP_toWord (r : Reduced) : r.toWord.countP Sym.isBurger = r.burgers.length := by
  unfold Reduced.toWord
  rw [List.countP_append, List.countP_map, List.countP_map]
  have h1 : List.countP (Sym.isBurger ∘ Demand.toSym) r.orders = 0 :=
    List.countP_eq_zero.2 (fun a _ => by cases a <;> simp [Sym.isBurger, Demand.toSym])
  have h2 : List.countP (Sym.isBurger ∘ Sym.burger) r.burgers = r.burgers.length :=
    List.countP_eq_length.2 (fun a _ => rfl)
  rw [h1, h2, zero_add]

lemma fill_len (r : Reduced) (o : Demand) : (r.fill o).burgers.length ≤ r.burgers.length := by
  rcases fill_cases r o with ⟨h1, -⟩ | ⟨y, l1, l2, hb, h1, -, -⟩
  · rw [h1]
  · rw [h1, hb]; simp

lemma burgers_len_le (w : List Sym) : (reduce w).burgers.length ≤ w.countP Sym.isBurger := by
  induction w using List.reverseRecOn with
  | nil => simp [reduce, Reduced.empty]
  | append_singleton w x ih =>
    rw [reduce_snoc, List.countP_append]
    cases x with
    | burger b => simp [Reduced.step, Sym.isBurger]; omega
    | order c =>
      have : ((reduce w).step (.order c)).burgers.length ≤ (reduce w).burgers.length :=
        fill_len _ (.ord c)
      simp [Sym.isBurger]; omega
    | flex =>
      have : ((reduce w).step .flex).burgers.length ≤ (reduce w).burgers.length :=
        fill_len _ .flex
      simp [Sym.isBurger]; omega

lemma burgers_len_append (x y : List Sym) :
    (reduce (x ++ y)).burgers.length ≤ (reduce x).burgers.length + (reduce y).burgers.length := by
  rw [reduce_append_eq]
  have := burgers_len_le ((reduce x).toWord ++ (reduce y).toWord)
  rw [List.countP_append, countP_toWord, countP_toWord] at this
  exact this

lemma burgers_ne_of_cnt_pos (w : List Sym) (h : 0 < cntW w) : (reduce w).burgers ≠ [] := by
  intro hb
  rw [← cntW_reduce, cnt_toWord, hb] at h
  simp at h; omega

lemma blockJ_form (w : List Sym) (hw : w ∈ Tset PJ w.length) :
    ∃ (b : Burger) (k : ℕ), reduce w.reverse = ⟨List.replicate k (.ord b.swap), [b]⟩ := by
  rcases List.eq_nil_or_concat w with h | ⟨v, x, hvx⟩
  · subst h; exact absurd hw.1 PJ_nil
  · rw [List.concat_eq_append] at hvx
    subst hvx
    have hv : (reduce v.reverse).burgers = [] := by
      have := hw.2 v.length (by simp)
      rw [show (v ++ [x]).take v.length = v by simp] at this
      unfold PJ at this; push_neg at this; exact this
    have e2 : (v ++ [x]).reverse = x :: v.reverse := by simp
    have hx : (reduce (x :: v.reverse)).burgers ≠ [] := by
      have := hw.1; unfold PJ at this; rwa [e2] at this
    obtain ⟨b, k, -, hred⟩ := first_burger_word x v.reverse hv hx
    exact ⟨b, k, by rw [e2]; exact hred⟩

lemma blk0J_props (ω : ℕ → Sym) :
    cntW (blk0 PJ ω) ≤ 1 ∧ (reduce (blk0 PJ ω).reverse).burgers.length ≤ 1 ∧
      (ω ∈ Dset PJ → cntW (blk0 PJ ω) = 2 - (reduce (blk0 PJ ω).reverse).length) := by
  by_cases hD : ω ∈ Dset PJ
  · have hT : blk0 PJ ω ∈ Tset PJ (blk0 PJ ω).length := by
      unfold blk0; rw [pre_length]; exact T_of_tau hD
    obtain ⟨b, k, hr⟩ := blockJ_form _ hT
    have hc : cntW (blk0 PJ ω) = 1 - k := by
      rw [← cntW_rev, ← cntW_reduce, hr, cnt_toWord]; simp
    refine ⟨by omega, by rw [hr]; simp, fun _ => ?_⟩
    rw [hc, hr]; simp [Reduced.length]; ring
  · have he : blk0 PJ ω = [] := by simp [blk0, tau_of_not hD, pre_zero]
    refine ⟨by rw [he]; simp [cntW], by rw [he]; simp [reduce, Reduced.empty], fun h => absurd h hD⟩

lemma sum_cnt_blk (ω : ℕ → Sym) (k : ℕ) :
    ∑ i ∈ Finset.range k, cntW (blk PJ i ω) = cntW (pre (start PJ k ω) ω) := by
  induction k with
  | zero => simp [start, pre_zero, cntW]
  | succ k ih => rw [Finset.sum_range_succ, ih, start_succ', pre_add, cntW_app]; rfl

lemma burg_pre_start (ω : ℕ → Sym) (k : ℕ) :
    (reduce (pre (start PJ k ω) ω).reverse).burgers.length ≤ k := by
  induction k with
  | zero => simp [start, pre_zero, reduce, Reduced.empty]
  | succ k ih =>
    rw [start_succ', pre_add, List.reverse_append]
    have h1 := burgers_len_append
      (pre (tau PJ (sh (start PJ k ω) ω)) (sh (start PJ k ω) ω)).reverse
      (pre (start PJ k ω) ω).reverse
    have h2 := (blk0J_props (sh (start PJ k ω) ω)).2.1
    simp only [blk0] at h2
    omega

lemma burg_mono (ω : ℕ → Sym) {n n' : ℕ} (h : n ≤ n') :
    (reduce (pre n ω).reverse).burgers.length ≤ (reduce (pre n' ω).reverse).burgers.length := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pre_add, List.reverse_append]
  exact (burgers_suffix_reduce_append _ _).length_le

lemma hD_J (p : unitInterval) : ∀ᵐ X ∂(mu p), ZL X ∈ Dset PJ := by
  filter_upwards [hD_L p] with X hX
  obtain ⟨n, hn⟩ := hX
  refine ⟨n, ?_⟩
  unfold PJ
  apply burgers_ne_of_cnt_pos
  rw [cntW_rev, show cntW (pre n (ZL X)) = 1 from hn]; norm_num

lemma meas_ZL_blk0 {β : Type*} [MeasurableSpace β] (P : List Sym → Prop) (g : List Sym → β) :
    Measurable (fun X => g (blk0 P (ZL X))) := fun t _ => measurable_ZL (ms_blk0 (g ⁻¹' t))

lemma meas_ZL_blk {β : Type*} [MeasurableSpace β] (P : List Sym → Prop) (k : ℕ)
    (g : List Sym → β) : Measurable (fun X => g (blk P k (ZL X))) :=
  fun t _ => measurable_ZL (ms_blk k (g ⁻¹' t))

/-- Block counts. -/
def Zc (k : ℕ) (X : Seq) : ℤ := cntW (blk PJ k (ZL X))

/-- Partial sums of block counts. -/
def Sc (k : ℕ) (X : Seq) : ℤ := ∑ i ∈ Finset.range k, Zc i X

lemma Zc_le (k : ℕ) (X : Seq) : Zc k X ≤ 1 := (blk0J_props _).1

open Classical in
/-- `min(N, first k with S_k = 1)`. -/
def TN (N : ℕ) (X : Seq) : ℕ := if h : ∃ k ≤ N, Sc k X = 1 then Nat.find h else N

lemma TN_le (N : ℕ) (X : Seq) : TN N X ≤ N := by
  classical
  unfold TN; split_ifs with h
  · obtain ⟨k, hk, hS⟩ := id h; exact (Nat.find_min' h ⟨hk, hS⟩).trans hk
  · exact le_rfl

lemma TN_le_iff (N n : ℕ) (X : Seq) : TN N X ≤ n ↔ N ≤ n ∨ ∃ k ≤ n, k ≤ N ∧ Sc k X = 1 := by
  classical
  unfold TN; split_ifs with h
  · rw [Nat.find_le_iff]
    constructor
    · rintro ⟨k, hk, hkN, hS⟩; exact Or.inr ⟨k, hk, hkN, hS⟩
    · rintro (hN | ⟨k, hk, hkN, hS⟩)
      · obtain ⟨k, hkN, hS⟩ := h; exact ⟨k, by omega, hkN, hS⟩
      · exact ⟨k, hk, hkN, hS⟩
  · constructor
    · intro hle; exact Or.inl hle
    · rintro (hN | ⟨k, hk, hkN, hS⟩)
      · exact hN
      · exact absurd ⟨k, hkN, hS⟩ h

lemma Sc_TN_of (N : ℕ) (X : Seq) (h : ∃ k ≤ N, Sc k X = 1) : Sc (TN N X) X = 1 := by
  classical
  unfold TN; rw [dif_pos h]; exact (Nat.find_spec h).2

lemma TN_of_not (N : ℕ) (X : Seq) (h : ¬ ∃ k ≤ N, Sc k X = 1) : TN N X = N := by
  classical
  unfold TN; rw [dif_neg h]

lemma Sc_TN_le (N : ℕ) (X : Seq) : Sc (TN N X) X ≤ 1 := by
  by_cases h : ∃ k ≤ N, Sc k X = 1
  · rw [Sc_TN_of N X h]
  · rw [TN_of_not N X h]
    by_contra hc; push_neg at hc
    obtain ⟨i, hi, e⟩ := ivt_up' (fun k => Sc k X) (by simp [Sc])
      (fun i => by simp only [Sc, Finset.sum_range_succ]; have := Zc_le i X; omega) 1
      (by norm_num) N (by show 1 ≤ Sc N X; omega)
    exact h ⟨i, hi, e⟩

/-- Burgers of `E_{-1}`, read off the first left record block. -/
def Bc (X : Seq) : ℕ := (reduce (blk (Pc 1) 0 (ZL X)).dropLast.reverse).burgers.length

lemma Bc_le (N : ℕ) (X : Seq) (hL : AllD (Pc 1) (ZL X)) (h : ∃ k ≤ N, Sc k X = 1) :
    Bc X ≤ TN N X := by
  have hS : Sc (TN N X) X = 1 := Sc_TN_of N X h
  have hW : Wf (ZL X) (start PJ (TN N X) (ZL X)) = 1 := by
    rw [Wf, ← sum_cnt_blk]; exact hS
  obtain ⟨h1, h2⟩ := start_hit 1 (Or.inl rfl) 1 (ZL X) hL
  have hle : start (Pc 1) 1 (ZL X) ≤ start PJ (TN N X) (ZL X) := by
    by_contra hlt; push_neg at hlt
    exact h2 _ hlt (by rw [hW]; norm_num)
  have hb0 : blk (Pc 1) 0 (ZL X) = pre (start (Pc 1) 1 (ZL X)) (ZL X) := by
    simp [blk, blk0, start, sh_zero]
  have hpos : 1 ≤ start (Pc 1) 1 (ZL X) := by
    by_contra h0; push_neg at h0
    have h00 : start (Pc 1) 1 (ZL X) = 0 := by omega
    rw [h00, Wf_zero] at h1; norm_num at h1
  unfold Bc; rw [hb0]
  obtain ⟨s, hs⟩ : ∃ s, start (Pc 1) 1 (ZL X) = s + 1 := ⟨start (Pc 1) 1 (ZL X) - 1, by omega⟩
  rw [hs, pre_dropLast]
  calc _ ≤ (reduce (pre (start PJ (TN N X) (ZL X)) (ZL X)).reverse).burgers.length :=
        burg_mono _ (by omega)
    _ ≤ TN N X := burg_pre_start _ _

/-- Reduced length of the first `J`-block. -/
def LJ (X : Seq) : ℕ := (reduce (blk0 PJ (ZL X)).reverse).length

lemma Jtime_eq (X : Seq) : Jtime X = tau PJ (sh 1 (ZL X)) := by
  unfold Jtime
  have hset : {j : ℕ | 1 ≤ j ∧ (window X (-(j : ℤ)) (-1)).burgers ≠ []} =
      {j | PJ (pre j (sh 1 (ZL X)))} := by
    ext j
    simp only [Set.mem_setOf_eq]
    unfold window PJ
    rw [seg_L X 1 j _ _ (by push_cast; ring) (by simp)]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rcases j with _ | j
      · exact absurd h PJ_nil
      · omega
  rw [hset]
  by_cases hD : sh 1 (ZL X) ∈ Dset PJ
  · obtain ⟨h1, h2⟩ := tau_spec hD
    exact IsLeast.csInf_eq ⟨h1, fun j hj => by by_contra hlt; push_neg at hlt; exact h2 j hlt hj⟩
  · have : {j | PJ (pre j (sh 1 (ZL X)))} = ∅ := by
      ext j; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact hD ⟨j, h⟩
    rw [this, Nat.sInf_empty, tau_of_not hD]

lemma chiE_eq (p : unitInterval) : chiE p = ∫⁻ X, (LJ X : ℝ≥0∞) ∂(mu p) := by
  have hw : ∀ X, window X (-(Jtime X : ℤ)) (-1) = reduce (blk0 PJ (sh 1 (ZL X))).reverse := by
    intro X; rw [Jtime_eq]; unfold window blk0; congr 1
    exact seg_L X 1 _ _ _ (by push_cast; ring) (by simp)
  unfold chiE
  simp_rw [hw]
  have hg : Measurable (fun ω => ((reduce (blk0 PJ ω).reverse).length : ℝ≥0∞)) :=
    meas_fun_blk0 (fun w => ((reduce w.reverse).length : ℝ≥0∞))
  have hm : Measurable (fun X => sh 1 (ZL X)) := (measurable_sh 1).comp measurable_ZL
  have hm1 : (mu p).map (fun X => sh 1 (ZL X)) = mm (symLaw p) := by
    unfold mu
    exact map_reindex (symLaw p) (fun n : ℕ => -((1 + n : ℕ) : ℤ))
      (fun a b h => by simp at h; omega)
  calc ∫⁻ X, ((reduce (blk0 PJ (sh 1 (ZL X))).reverse).length : ℝ≥0∞) ∂(mu p)
      = ∫⁻ ω, ((reduce (blk0 PJ ω).reverse).length : ℝ≥0∞) ∂((mu p).map (fun X => sh 1 (ZL X))) :=
        (lintegral_map hg hm).symm
    _ = ∫⁻ ω, ((reduce (blk0 PJ ω).reverse).length : ℝ≥0∞) ∂((mu p).map ZL) := by
        rw [hm1, map_ZL]
    _ = ∫⁻ X, (LJ X : ℝ≥0∞) ∂(mu p) := lintegral_map hg measurable_ZL

lemma measurable_Zc (k : ℕ) : Measurable (Zc k) := meas_ZL_blk PJ k cntW

lemma LJ_integrable (p : unitInterval) : Integrable (fun X => (LJ X : ℝ)) (mu p) := by
  have hfin : ∫⁻ X, (LJ X : ℝ≥0∞) ∂(mu p) ≠ ∞ := by rw [← chiE_eq]; exact (chi_mem_Icc p).1
  have hmeas : Measurable (fun X => (LJ X : ℝ≥0∞)) :=
    meas_ZL_blk0 PJ (fun w => ((reduce w.reverse).length : ℝ≥0∞))
  have := integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hfin
  simpa using this

lemma Zc0_eq (X : Seq) (hD : ZL X ∈ Dset PJ) : (Zc 0 X : ℝ) = 2 - LJ X := by
  have := (blk0J_props (ZL X)).2.2 hD
  unfold Zc LJ; rw [blk_zero, this]; push_cast; ring

lemma Zc0_integrable (p : unitInterval) : Integrable (fun X => (Zc 0 X : ℝ)) (mu p) := by
  refine ((LJ_integrable p).add (integrable_const (2 : ℝ))).mono' ?_ ?_
  · exact ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (measurable_Zc 0)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun X => ?_
    rw [Real.norm_eq_abs]
    show |(Zc 0 X : ℝ)| ≤ (LJ X : ℝ) + 2
    by_cases hD : ZL X ∈ Dset PJ
    · rw [Zc0_eq X hD]
      have : (0 : ℝ) ≤ LJ X := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    · have he : blk0 PJ (ZL X) = [] := by simp [blk0, tau_of_not hD, pre_zero]
      have : Zc 0 X = 0 := by unfold Zc; rw [blk_zero, he]; rfl
      rw [this]; simp; positivity

lemma Zc0_integral (p : unitInterval) : ∫ X, (Zc 0 X : ℝ) ∂(mu p) = 2 - chi p := by
  have hae : (fun X => (Zc 0 X : ℝ)) =ᵐ[mu p] (fun X => 2 - (LJ X : ℝ)) := by
    filter_upwards [hD_J p] with X hX; exact Zc0_eq X hX
  rw [integral_congr_ae hae, integral_sub (integrable_const _) (LJ_integrable p)]
  have hm : Measurable (fun X => (LJ X : ℝ≥0∞)) :=
    meas_ZL_blk0 PJ (fun w => ((reduce w.reverse).length : ℝ≥0∞))
  have h1 := integral_toReal (μ := mu p) hm.aemeasurable (Filter.Eventually.of_forall fun X => by simp)
  simp only [ENNReal.toReal_natCast] at h1
  rw [h1, ← chiE_eq]
  simp [chi]

lemma ET_bound (p : unitInterval) (hχ : chi p < 2) (N : ℕ) :
    ∫⁻ X, (TN N X : ℝ≥0∞) ∂(mu p) ≤ ENNReal.ofReal (1 / (2 - chi p)) := by
  obtain ⟨hi, hid, -⟩ := iid_blocks (symLaw p) (P := PJ) ZL measurable_ZL (map_ZL p) (hD_J p) cntW
  have hZ : ∀ i, Measurable (Zc i) := measurable_Zc
  have hi' : iIndepFun Zc (mu p) := hi
  have hid' : ∀ i, IdentDistrib (Zc i) (Zc 0) (mu p) (mu p) := hid
  have hψ : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  have hT : ∀ n, MeasurableSet[ltFiltration Zc hZ n] {X | TN N X ≤ n} := by
    intro n
    have hset : {X | TN N X ≤ n} =
        {_X | N ≤ n} ∪ ⋃ k ∈ Finset.range (n + 1), {X | k ≤ N ∧ Sc k X = 1} := by
      ext X
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_range, TN_le_iff,
        exists_prop]
      constructor
      · rintro (h | ⟨k, hk, hkN, hS⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, by omega, hkN, hS⟩
      · rintro (h | ⟨k, hk, hkN, hS⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, by omega, hkN, hS⟩
    rw [hset]
    refine MeasurableSet.union (MeasurableSet.const _) (Finset.measurableSet_biUnion _ fun k hk => ?_)
    have hkn : k ≤ n := by simp at hk; omega
    have htup : Measurable[ltFiltration Zc hZ n] (fun X (i : Fin k) => Zc i X) := by
      letI : MeasurableSpace Seq := ltFiltration Zc hZ n
      exact measurable_pi_iff.2 fun i =>
        Measurable.of_comap_le (le_iSup₂_of_le
          (f := fun i (_ : i ∈ Finset.range n) => MeasurableSpace.comap (Zc i) inferInstance)
          (i : ℕ) (Finset.mem_range.2 (by omega)) le_rfl)
    have : {X | k ≤ N ∧ Sc k X = 1} =
        {_X | k ≤ N} ∩ (fun X (i : Fin k) => Zc i X) ⁻¹' {v | ∑ i, v i = 1} := by
      ext X; simp [Sc, Finset.sum_range]
    rw [this]
    exact (MeasurableSet.const _).inter (htup (Set.to_countable _).measurableSet)
  have hTm : Measurable (TN N) := measurable_of_Iic fun n => (ltFiltration Zc hZ).le n _ (hT n)
  have hET : Integrable (fun X => (TN N X : ℝ)) (mu p) := by
    refine (integrable_const (N : ℝ)).mono'
      ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hTm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun X => ?_)
    rw [Real.norm_natCast]; exact_mod_cast TN_le N X
  obtain ⟨hsumi, hw⟩ := wald Zc hZ hi' hid' _ hψ (Zc0_integrable p) (TN N) hT hET
  have hle : ∫ X, ∑ j ∈ Finset.range (TN N X), (Zc j X : ℝ) ∂(mu p) ≤ 1 := by
    calc _ ≤ ∫ X, (1 : ℝ) ∂(mu p) := integral_mono hsumi (integrable_const 1) (fun X => by
          have := Sc_TN_le N X
          simp only [Sc] at this
          exact_mod_cast this)
      _ = 1 := by simp
  rw [hw, Zc0_integral p] at hle
  have hpos : 0 < 2 - chi p := by linarith
  have hb : ∫ X, (TN N X : ℝ) ∂(mu p) ≤ 1 / (2 - chi p) := by
    rw [le_div_iff₀ hpos]; linarith
  calc ∫⁻ X, (TN N X : ℝ≥0∞) ∂(mu p) = ∫⁻ X, ENNReal.ofReal (TN N X : ℝ) ∂(mu p) := by
        congr 1; funext X; simp
    _ = ENNReal.ofReal (∫ X, (TN N X : ℝ) ∂(mu p)) :=
        (ofReal_integral_eq_lintegral_ofReal hET
          (Filter.Eventually.of_forall fun X => Nat.cast_nonneg _)).symm
    _ ≤ ENNReal.ofReal (1 / (2 - chi p)) := ENNReal.ofReal_le_ofReal hb

lemma dropLast_Q {P Q : List Sym → Prop} {G : Set Sym} (hP0 : ¬ P [])
    (hfac : ∀ (w : List Sym) (s : Sym), w ++ [s] ∈ Tset P (w.length + 1) ↔ Q w ∧ s ∈ G)
    {ω : ℕ → Sym} (hD : ω ∈ Dset P) : Q (blk0 P ω).dropLast := by
  have hpos := tau_pos hP0 hD
  obtain ⟨L, hL⟩ : ∃ L, tau P ω = L + 1 := ⟨tau P ω - 1, by omega⟩
  have hT := T_of_tau hD
  unfold blk0
  rw [hL] at hT ⊢
  rw [pre_succ] at hT ⊢
  rw [dropLast_snoc]
  exact ((hfac (pre L ω) (ω L)).1 (by rwa [pre_length])).1

lemma len_two_burgers (r : Reduced) (h : cntW r.toWord = 0) :
    (r.length : ℝ≥0∞) = 2 * r.burgers.length := by
  rw [cnt_toWord] at h
  have : r.length = 2 * r.burgers.length := by unfold Reduced.length; omega
  rw [this]; push_cast; ring

lemma cntB (l : List Burger) :
    (l.map Sym.burger).count (.burger .C) + (l.map Sym.burger).count (.burger .H) = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [List.count_cons] <;> omega

lemma cntO (l : List Demand) :
    (l.map Demand.toSym).count (.order .C) + (l.map Demand.toSym).count (.order .H) +
      (l.map Demand.toSym).count .flex = l.length := by
  induction l with
  | nil => rfl
  | cons o l ih => rcases o with (_ | _) | _ <;> simp [List.count_cons, Demand.toSym] <;> omega

lemma count_toWord_burgers (r : Reduced) :
    r.toWord.count (.burger .C) + r.toWord.count (.burger .H) = r.burgers.length := by
  have h1 : ∀ b : Burger, (r.orders.map Demand.toSym).count (.burger b) = 0 := fun b =>
    List.count_eq_zero.2 (by
      simp only [List.mem_map, not_exists, not_and]
      intro x _ h; exact burger_ne_toSym b x h.symm)
  simp only [Reduced.toWord, List.count_append, h1, zero_add]
  exact cntB _

lemma count_toWord_orders (r : Reduced) :
    r.toWord.count (.order .C) + r.toWord.count (.order .H) + r.toWord.count .flex =
      r.orders.length := by
  have h1 : ∀ s : Sym, (∀ b, s ≠ .burger b) → (r.burgers.map Sym.burger).count s = 0 :=
    fun s hs => List.count_eq_zero.2 (by
      simp only [List.mem_map, not_exists, not_and]
      intro b _ h; exact hs b h.symm)
  simp only [Reduced.toWord, List.count_append, h1 (.order .C) (by simp),
    h1 (.order .H) (by simp), h1 .flex (by simp), add_zero]
  exact cntO _

lemma cntW_map_swap (l : List Sym) : cntW (l.map Sym.swap) = cntW l := by
  unfold cntW; rw [List.map_map]; congr 1
  apply List.map_congr_left; intro s _; rcases s with b | b | _ <;> rfl

lemma excursion_swap (X : Seq) : excursion (swapSeq X) = Var.swapR (excursion X) := by
  have hK : Ktime (swapSeq X) = Ktime X := by
    unfold Ktime; congr 1; ext k; simp only [Set.mem_setOf_eq]
    rw [Var.segment_swap, cntW_map_swap]
  unfold excursion; rw [hK, Var.window_swap]

lemma count_swapR (r : Reduced) (s : Sym) :
    (Var.swapR r).toWord.count s = r.toWord.count s.swap := by
  rw [Var.toWord_swapR]
  have hinj : Function.Injective Sym.swap := Function.LeftInverse.injective Var.sswap_swap
  have := List.count_map_of_injective r.toWord Sym.swap hinj s.swap
  rwa [Var.sswap_swap] at this

/-- The a.e. version of `excursion`, read off the first right record block. -/
def Ex (X : Seq) : Reduced := reduce (blk0 (Pc (-1)) (ZR X)).dropLast

lemma exc_ae (p : unitInterval) : excursion =ᵐ[mu p] Ex := by
  obtain ⟨-, -, hallR⟩ := iid_blocks (symLaw p) (P := Pc (-1)) ZR measurable_ZR (map_ZR p)
    (hD_R p) gR
  filter_upwards [hallR, record_times_finite_ae p 0] with X hX hrec
  rw [← Eright_one_eq_excursion X (by
    obtain ⟨j, hj1, hj⟩ := hrec.1; exact ⟨j, hj1, by simpa using hj⟩)]
  have := congrArg Prod.snd (recordPair_R X hX 0)
  simpa [recordPair, gR, blk_zero, Ex] using this

lemma measurable_Ex {β : Type*} [MeasurableSpace β] (g : Reduced → β) :
    Measurable (fun X => g (Ex X)) :=
  fun t _ => measurable_ZR (ms_blk0 (P := Pc (-1)) ((fun w => g (reduce w.dropLast)) ⁻¹' t))

end Blk

/-- **L5** (`l.expEfinite`, l.486): if `χ < 2` then `E|E| < ∞`, and each of `C, H, c, h` has
expected count `E|E|/4` in `E`. -/
theorem _root_.Sheffield.expEfinite (p : unitInterval) (h : chi p < 2) :
    ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞ ∧
      ∀ s ∈ ({.burger .C, .burger .H, .order .C, .order .H} : Finset Sym),
        ∫⁻ X, (((excursion X).toWord.count s : ℕ) : ℝ≥0∞) ∂(mu p) =
          (∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p)) / 4 := by
  set Cb := ENNReal.ofReal (1 / (2 - chi p)) with hCb
  have hET := ET_bound p h
  obtain ⟨-, -, hallL⟩ := iid_blocks (symLaw p) (P := Pc 1) ZL measurable_ZL (map_ZL p)
    (hD_L p) gL
  set A : ℕ → Set Seq := fun N => {X | ∃ k ≤ N, Sc k X = 1} with hA
  have hScm : ∀ k, MeasurableSet {X | Sc k X = 1} := by
    intro k
    have htup : Measurable (fun X (i : Fin k) => Zc i X) :=
      measurable_pi_iff.2 fun i => measurable_Zc i
    have : {X | Sc k X = 1} = (fun X (i : Fin k) => Zc i X) ⁻¹' {v | ∑ i, v i = 1} := by
      ext X; simp [Sc, Finset.sum_range]
    rw [this]; exact htup (Set.to_countable _).measurableSet
  have hAm : ∀ N, MeasurableSet (A N) := by
    intro N
    have : A N = ⋃ k ∈ Finset.range (N + 1), {X | Sc k X = 1} := by
      ext X; simp only [hA, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
      exact ⟨fun ⟨k, hk, e⟩ => ⟨k, by omega, e⟩, fun ⟨k, hk, e⟩ => ⟨k, by omega, e⟩⟩
    rw [this]; exact Finset.measurableSet_biUnion _ fun k _ => hScm k
  -- `S` hits `1` a.s.
  have hbound : ∀ N : ℕ, (N : ℝ≥0∞) * mu p (⋂ N, (A N)ᶜ) ≤ Cb := by
    intro N
    calc (N : ℝ≥0∞) * mu p (⋂ N, (A N)ᶜ) ≤ (N : ℝ≥0∞) * mu p (A N)ᶜ :=
          by gcongr; exact Set.iInter_subset _ N
      _ = ∫⁻ X, (A N)ᶜ.indicator (fun _ => (N : ℝ≥0∞)) X ∂(mu p) :=
          (lintegral_indicator_const (hAm N).compl _).symm
      _ ≤ ∫⁻ X, (TN N X : ℝ≥0∞) ∂(mu p) := by
          apply lintegral_mono; intro X
          by_cases hX : X ∈ A N
          · simp [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hX)]
          · rw [Set.indicator_of_mem (Set.mem_compl hX)]
            show (N : ℝ≥0∞) ≤ (TN N X : ℝ≥0∞)
            rw [TN_of_not N X hX]
      _ ≤ Cb := hET N
  have hnever : mu p (⋂ N, (A N)ᶜ) = 0 := by
    by_contra hne
    have hpos : 0 < (mu p (⋂ N, (A N)ᶜ)).toReal := ENNReal.toReal_pos hne (measure_ne_top _ _)
    obtain ⟨N, hN⟩ := exists_nat_gt (Cb.toReal / (mu p (⋂ N, (A N)ᶜ)).toReal)
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound N)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
    rw [div_lt_iff₀ hpos] at hN
    linarith
  -- the burger bound
  have hBcm : Measurable (fun X => (Bc X : ℝ≥0∞)) :=
    meas_ZL_blk (Pc 1) 0 (fun w => ((reduce w.dropLast.reverse).burgers.length : ℝ≥0∞))
  have hBc : ∫⁻ X, (Bc X : ℝ≥0∞) ∂(mu p) ≤ Cb := by
    set f : ℕ → Seq → ℝ≥0∞ := fun N => (A N).indicator (fun X => (Bc X : ℝ≥0∞)) with hf
    have hfm : ∀ N, Measurable (f N) := fun N => hBcm.indicator (hAm N)
    have hmono : Monotone f := by
      intro N N' hNN' X
      apply Set.indicator_le_indicator_of_subset _ (fun _ => zero_le)
      intro Y hY; obtain ⟨k, hk, e⟩ := hY; exact ⟨k, by omega, e⟩
    have hsup : ∀ᵐ X ∂(mu p), ⨆ N, f N X = (Bc X : ℝ≥0∞) := by
      have := measure_eq_zero_iff_ae_notMem.1 hnever
      filter_upwards [this] with X hX
      simp only [Set.mem_iInter, Set.mem_compl_iff, not_forall, not_not] at hX
      obtain ⟨N, hN⟩ := hX
      apply le_antisymm
      · exact iSup_le fun N => Set.indicator_le_self _ _ _
      · exact le_iSup_of_le N (by simp only [hf]; rw [Set.indicator_of_mem hN])
    have hbnd : ∀ N, ∫⁻ X, f N X ∂(mu p) ≤ Cb := by
      intro N
      refine le_trans (lintegral_mono_ae ?_) (hET N)
      filter_upwards [hallL] with X hX
      by_cases hXA : X ∈ A N
      · simp only [hf]; rw [Set.indicator_of_mem hXA]; exact_mod_cast Bc_le N X hX hXA
      · simp only [hf]; rw [Set.indicator_of_notMem hXA]; exact zero_le
    calc ∫⁻ X, (Bc X : ℝ≥0∞) ∂(mu p) = ∫⁻ X, ⨆ N, f N X ∂(mu p) :=
          lintegral_congr_ae (hsup.mono fun X h => h.symm)
      _ = ⨆ N, ∫⁻ X, f N X ∂(mu p) := lintegral_iSup hfm hmono
      _ ≤ Cb := iSup_le hbnd
  -- `|E| = |E_{-1}| = 2 #burgers`
  have hlen : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) =
      2 * ∫⁻ X, (Bc X : ℝ≥0∞) ∂(mu p) := by
    have hlaw := (excursion_decomposition p).2.1 0
    have hl : Measurable (fun r : Reduced => (r.length : ℝ≥0∞)) := measurable_of_countable _
    have hEx : Measurable Ex := measurable_Ex id
    have hgL : Measurable (fun X => gL (blk (Pc 1) 0 (ZL X))) := meas_ZL_blk (Pc 1) 0 gL
    have hrp : (fun X => recordPair X (.inl 0)) =ᵐ[mu p] (fun X => gL (blk (Pc 1) 0 (ZL X))) := by
      filter_upwards [hallL] with X hX; exact recordPair_L X hX 0
    have hmapE : (mu p).map excursion = (mu p).map (fun X => (gL (blk (Pc 1) 0 (ZL X))).2) := by
      have e1 : (mu p).map excursion =
          ((burgerUnifLaw).prod ((mu p).map excursion)).map Prod.snd := by
        rw [Measure.map_snd_prod]
        have : burgerUnifLaw Set.univ = 1 := by simp [burgerUnifLaw, ENNReal.inv_two_add_inv_two]
        rw [this, one_smul]
      rw [e1, ← hlaw, Measure.map_congr hrp, Measure.map_map measurable_snd hgL]
      rfl
    calc ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p)
        = ∫⁻ X, ((Ex X).length : ℝ≥0∞) ∂(mu p) :=
          lintegral_congr_ae ((exc_ae p).mono fun X h => by dsimp only; rw [h])
      _ = ∫⁻ r, (r.length : ℝ≥0∞) ∂((mu p).map Ex) := (lintegral_map hl hEx).symm
      _ = ∫⁻ r, (r.length : ℝ≥0∞) ∂((mu p).map excursion) := by
          rw [Measure.map_congr (exc_ae p)]
      _ = ∫⁻ X, ((gL (blk (Pc 1) 0 (ZL X))).2.length : ℝ≥0∞) ∂(mu p) := by
          rw [hmapE]
          exact lintegral_map hl (measurable_snd.comp hgL)
      _ = ∫⁻ X, 2 * (Bc X : ℝ≥0∞) ∂(mu p) := by
          apply lintegral_congr_ae
          filter_upwards [hallL] with X hX
          have hQ := dropLast_Q (Pc_nil 1 (by norm_num)) hfac_L (allD_mem hX)
          apply len_two_burgers
          show cntW (reduce (blk (Pc 1) 0 (ZL X)).dropLast.reverse).toWord = 0
          rw [cntW_reduce, cntW_rev, blk_zero]
          exact hQ.1
      _ = 2 * ∫⁻ X, (Bc X : ℝ≥0∞) ∂(mu p) := lintegral_const_mul _ hBcm
  have hfin : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞ := by
    rw [hlen]
    exact ENNReal.mul_lt_top (by norm_num) (lt_of_le_of_lt hBc ENNReal.ofReal_lt_top)
  refine ⟨hfin, ?_⟩
  -- counts
  set cnt : Sym → Seq → ℝ≥0∞ := fun s X => (((excursion X).toWord.count s : ℕ) : ℝ≥0∞) with hcnt
  have hcntae : ∀ s, cnt s =ᵐ[mu p] fun X => (((Ex X).toWord.count s : ℕ) : ℝ≥0∞) := fun s =>
    (exc_ae p).mono fun X h => by simp only [hcnt]; rw [h]
  have hcntm : ∀ s, AEMeasurable (cnt s) (mu p) := fun s =>
    (measurable_Ex (fun r => ((r.toWord.count s : ℕ) : ℝ≥0∞))).aemeasurable.congr (hcntae s).symm
  have hm_swap : Measurable swapSeq := (Var.mp_swap p).measurable
  have hemb : MeasurableEmbedding swapSeq :=
    (MeasurableEquiv.mk ⟨swapSeq, swapSeq, Var.swapSeq_swapSeq, Var.swapSeq_swapSeq⟩
      hm_swap hm_swap).measurableEmbedding
  have hsym : ∀ s, ∫⁻ X, cnt s.swap X ∂(mu p) = ∫⁻ X, cnt s X ∂(mu p) := by
    intro s
    rw [← (Var.mp_swap p).lintegral_comp_emb hemb (cnt s)]
    congr 1; funext X
    simp only [hcnt, excursion_swap, count_swapR]
  have hCH : ∫⁻ X, cnt (.burger .H) X ∂(mu p) = ∫⁻ X, cnt (.burger .C) X ∂(mu p) :=
    hsym (.burger .C)
  have hch : ∫⁻ X, cnt (.order .H) X ∂(mu p) = ∫⁻ X, cnt (.order .C) X ∂(mu p) :=
    hsym (.order .C)
  -- a.s. identities
  have hK : ∀ᵐ X ∂(mu p), ∃ k : ℕ, cntW (segment X 1 (k + 1)) < 0 := by
    filter_upwards [record_times_finite_ae p 0] with X hX
    obtain ⟨j, hj1, hj⟩ := hX.1
    refine ⟨j - 1, ?_⟩
    rw [show ((j - 1 : ℕ) : ℤ) + 1 = (j : ℤ) by omega, hj]; norm_num
  obtain ⟨-, -, hallR⟩ := iid_blocks (symLaw p) (P := Pc (-1)) ZR measurable_ZR (map_ZR p)
    (hD_R p) gR
  have hbal : ∀ᵐ X ∂(mu p), cnt (.burger .C) X + cnt (.burger .H) X =
      cnt (.order .C) X + cnt (.order .H) X := by
    filter_upwards [hK, exc_ae p, hallR] with X hKX hEX hRX
    have hnf : (excursion X).toWord.count .flex = 0 :=
      List.count_eq_zero.2 (excursion_no_flex X hKX)
    have hQ := dropLast_Q (Pc_nil (-1) (by norm_num)) hfac_R (allD_mem hRX)
    have hc0 : cntW (excursion X).toWord = 0 := by
      rw [hEX]; unfold Ex; rw [cntW_reduce]; exact hQ.1
    rw [cnt_toWord] at hc0
    have h1 := count_toWord_burgers (excursion X)
    have h2 := count_toWord_orders (excursion X)
    simp only [hcnt]
    norm_cast
    omega
  have hlenae : ∀ᵐ X ∂(mu p), ((excursion X).length : ℝ≥0∞) =
      cnt (.burger .C) X + cnt (.burger .H) X + (cnt (.order .C) X + cnt (.order .H) X) := by
    filter_upwards [hK] with X hKX
    have hnf : (excursion X).toWord.count .flex = 0 :=
      List.count_eq_zero.2 (excursion_no_flex X hKX)
    have h1 := count_toWord_burgers (excursion X)
    have h2 := count_toWord_orders (excursion X)
    simp only [hcnt]
    unfold Reduced.length
    norm_cast
    omega
  have hsumB : ∫⁻ X, (cnt (.burger .C) X + cnt (.burger .H) X) ∂(mu p) =
      2 * ∫⁻ X, cnt (.burger .C) X ∂(mu p) := by
    rw [lintegral_add_left' (hcntm _), hCH, two_mul]
  have hsumO : ∫⁻ X, (cnt (.order .C) X + cnt (.order .H) X) ∂(mu p) =
      2 * ∫⁻ X, cnt (.order .C) X ∂(mu p) := by
    rw [lintegral_add_left' (hcntm _), hch, two_mul]
  have haeq : ∫⁻ X, cnt (.burger .C) X ∂(mu p) = ∫⁻ X, cnt (.order .C) X ∂(mu p) := by
    have := lintegral_congr_ae hbal
    rw [hsumB, hsumO] at this
    exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 this
  have hlen4 : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) =
      4 * ∫⁻ X, cnt (.burger .C) X ∂(mu p) := by
    have hab : AEMeasurable (fun X => cnt (.burger .C) X + cnt (.burger .H) X) (mu p) :=
      (hcntm _).add (hcntm _)
    rw [lintegral_congr_ae hlenae, lintegral_add_left' hab, hsumB, hsumO,
      ← haeq]
    ring
  intro s hs
  have key : ∫⁻ X, cnt (.burger .C) X ∂(mu p) =
      (∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p)) / 4 := by
    rw [hlen4, ENNReal.eq_div_iff (by norm_num) (by norm_num)]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact key
  · exact hCH.trans key
  · exact haeq.symm.trans key
  · exact (hch.trans haeq.symm).trans key

end Sheffield.Proved
