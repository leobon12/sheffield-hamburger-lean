/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Proofs.Fractions2
import SheffieldHamburger.Proofs.Easy2

/-!
# P4: bottlenecks (`bottleneck_finite`)

## Plan on paper (a repaired version of `hard_plans.md`, §3)

Assume `E|E| < ∞`. By L6 (`one_to_four`, `one_to_five`) the `O`-blocks `x_k` (all-burger reduced
words, i.i.d.) and the `B`-blocks `y_k` (all-order reduced words, i.i.d.) exist a.s., have integrable
lengths, and the two families are independent. By L15 (`half_le_of_expE_finite`) `p ≥ 1/2 > 0`.

**Canonical model.** `Ω₀ = (ℕ → Reduced) × (ℕ → Reduced)` with `ρ = ν_L^ℕ ⊗ ν_R^ℕ`; the map
`X ↦ ((x_k), (y_k))` sends `μ` to `ρ`.

**The lagging chain.** A history is a pair `h = (u, v)` of finite lists (left blocks used, right
blocks used). With `V(h) = |burgers(u)| - |orders(v)|`, the next block is taken on the left if
`V ≤ 0` (the next unused `x`), else on the right. `hist ω t` is the history after `t` steps. It is
a cylinder: `hist ω t = h ↔ ω ∈ cyl h ∧ hist (pad h) t = h` (locality). Shifting at a fixed
lattice point `(a, b)` is independent of the prefixes (`sm2`), which gives the Markov property
(`fresh_L`, `fresh_R`) for the filtration `σ(hist · t)`.

**Stage 1.** Foster–Lyapunov (with a general filtration) for `|V(hist t)|`: drift `≤ -Eℓ/2` far
from `0`, one-step hitting via the blocks `C^k` / `h^k` (`p < 1`), or via the a.s. bound
`|V| ≤ 1` (`p = 1`, all blocks have length `≤ 1`). So the first return `τ` has `E τ < ∞`, and the
first segment `seg0 = hist τ` has moments given by Wald-type identities.

**Segments.** The successive segments are i.i.d. (strong Markov property at the lattice point
`seg0`, `one_step`, `core`).

**Stage 2.** At matchups (`V = 0`) the reduced word `X(-O_i, B_j)` is `⟨c^s, H^s⟩` or
`⟨h^s, C^s⟩` (`matchup_form`). Across a segment `(W₁, W₂)` of size `g`,
`s' + #C(W₁) ≤ s + #c(W₂) + 2g 1{g > s}` (`update_bound`), and Wald plus the `H/C` symmetry of single
blocks give `E #C(W₁) = E #c(W₂) + E#F(W₂)/2`, so the drift is `≤ -E#F(W₂)/4 < 0` for large `s`.
Foster–Lyapunov for `𝒵 = s + 1{fewer than 2 left blocks or no burger}` gives a.s. a matchup with
`s = 0`, at least one burger and at least two left blocks, after `n*` segments with `E n* < ∞`;
Wald gives `E M < ∞` for the burger count `M` there.

**Glue.** Such a matchup gives `mlo = -(O_i) < 0 < mhi = B_j` with `M ∈ bottleneckSet X`.

Paper issues (as in `hard_plans.md`): zero-length blocks, the strict `mlo < 0` (hence "two left
blocks"), and at `p = 1` the one-step hitting of large values is impossible but those values are
a.s. never reached.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

set_option linter.deprecated false

namespace Sheffield.Proved

open Sheffield

namespace Bot

open Blk

/-! ## Foster–Lyapunov with an arbitrary filtration (the proof of L4 verbatim) -/

theorem fl_gen {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ)
    (𝒵 : ℕ → Ω → ℕ) (hadapt : ∀ n, Measurable[ℱ n] (𝒵 n))
    (h1 : ∫⁻ ω, (𝒵 1 ω : ℝ≥0∞) ∂P < ∞)
    (h2 : ∀ k : ℕ, 0 < k → ∃ pk : ℝ≥0∞, 0 < pk ∧ ∀ n, 1 ≤ n → ∀ A : Set Ω,
      MeasurableSet[ℱ n] A → A ⊆ {ω | 𝒵 n ω = k} →
        pk * P A ≤ P (A ∩ {ω | 𝒵 (n + 1) ω = 0}))
    (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (h3 : ∀ n, 1 ≤ n → ∀ A : Set Ω, MeasurableSet[ℱ n] A →
      A ⊆ {ω | C ≤ (𝒵 n ω : ℝ)} →
        ∫⁻ ω in A, (𝒵 (n + 1) ω : ℝ≥0∞) ∂P + ENNReal.ofReal c * P A ≤
          ∫⁻ ω in A, (𝒵 n ω : ℝ≥0∞) ∂P)
    (b : ℝ) (h4 : ∀ n, 1 ≤ n → ∀ A : Set Ω, MeasurableSet[ℱ n] A →
      A ⊆ {ω | (𝒵 n ω : ℝ) < C} →
        ∫⁻ ω in A, (𝒵 (n + 1) ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal b * P A) :
    (∀ᵐ ω ∂P, ∃ n, 1 ≤ n ∧ 𝒵 n ω = 0) ∧
      ∫⁻ ω, ((sInf {n : ℕ | 1 ≤ n ∧ 𝒵 n ω = 0} : ℕ) : ℝ≥0∞) ∂P < ∞ := by
  have h2' : ∀ k : ℕ, ∃ pk : ℝ≥0∞, 0 < pk ∧ (0 < k → ∀ n, 1 ≤ n → ∀ A : Set Ω,
      MeasurableSet[ℱ n] A → A ⊆ {ω | 𝒵 n ω = k} →
        pk * P A ≤ P (A ∩ {ω | 𝒵 (n + 1) ω = 0})) := by
    intro k
    by_cases hk : 0 < k
    · obtain ⟨pk, h0, h⟩ := h2 k hk
      exact ⟨pk, h0, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hk⟩
  choose p hp0 hp using h2'
  set s : Finset ℕ := Finset.Icc 1 ⌈C⌉₊ with hs
  obtain ⟨δ, hδ0, hδ1, hδp⟩ := exists_pos_le s p (fun k _ => hp0 k)
  have hδtop : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hδ1
  set m := ENNReal.ofReal c with hm
  set β := ENNReal.ofReal b with hβ
  set M := (β + m) / δ with hMdef
  have hM : β + m ≤ M * δ := by rw [hMdef, ENNReal.div_mul_cancel hδ0.ne' hδtop]
  have hMtop : M ≠ ∞ :=
    (ENNReal.div_lt_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
      hδ0.ne').ne
  have hm0 : m ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hmeas : ∀ n, Measurable (𝒵 n) := fun n => (hadapt n).mono (ℱ.le n) le_rfl
  have hsm : ∀ n, MeasurableSet (surv 𝒵 n) := fun n => ℱ.le n _ (surv_meas 𝒵 hadapt n)
  set W : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω in surv 𝒵 n, (𝒵 n ω : ℝ≥0∞) ∂P + M * P (surv 𝒵 n)
    with hW
  have hstep : ∀ n, 1 ≤ n → W (n + 1) + m * P (surv 𝒵 n) ≤ W n := by
    intro n hn
    set A := surv 𝒵 n ∩ {ω | C ≤ (𝒵 n ω : ℝ)} with hA
    set B := surv 𝒵 n ∩ {ω | (𝒵 n ω : ℝ) < C} with hB
    set D := {ω | 𝒵 (n + 1) ω = 0} with hD
    have hAm : MeasurableSet[ℱ n] A :=
      (surv_meas 𝒵 hadapt n).inter ((hadapt n) (MeasurableSet.of_discrete
        (s := {k : ℕ | C ≤ (k : ℝ)})))
    have hBm : MeasurableSet[ℱ n] B :=
      (surv_meas 𝒵 hadapt n).inter ((hadapt n) (MeasurableSet.of_discrete
        (s := {k : ℕ | (k : ℝ) < C})))
    have hDm : MeasurableSet D :=
      (hmeas (n + 1)) (MeasurableSet.of_discrete (s := {k : ℕ | k = 0}))
    have hGAB : surv 𝒵 n = A ∪ B := by
      ext ω
      simp only [hA, hB, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        rcases le_or_gt C (𝒵 n ω : ℝ) with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr ⟨h, h'⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint A B :=
      Set.disjoint_left.2 fun ω hA' hB' =>
        by
        have e1 : C ≤ (𝒵 n ω : ℝ) := hA'.2
        have e2 : (𝒵 n ω : ℝ) < C := hB'.2
        linarith
    have hG' : surv 𝒵 (n + 1) ⊆ surv 𝒵 n ∩ Dᶜ := by
      rw [surv_succ]
      intro ω hω
      exact ⟨hω.1, hω.2⟩
    have hBs : B ⊆ 𝒵 n ⁻¹' ↑s := by
      intro ω hω
      simp only [hs, Set.mem_preimage, Finset.coe_Icc, Set.mem_Icc]
      refine ⟨Nat.pos_of_ne_zero (hω.1 n hn le_rfl), ?_⟩
      have h1' : (𝒵 n ω : ℝ) < C := hω.2
      have h2'' : (𝒵 n ω : ℝ) ≤ (⌈C⌉₊ : ℝ) := h1'.le.trans (Nat.le_ceil C)
      exact_mod_cast h2''
    have hsurvB : δ * P B ≤ P (B ∩ D) := by
      rw [measure_eq_sum_fiber P (𝒵 n) (hmeas n) s B hBs,
        measure_eq_sum_fiber P (𝒵 n) (hmeas n) s (B ∩ D) (Set.inter_subset_left.trans hBs),
        Finset.mul_sum]
      gcongr with k hk
      have hk0 : 0 < k := by
        rw [hs, Finset.mem_Icc] at hk
        omega
      calc δ * P (𝒵 n ⁻¹' {k} ∩ B) ≤ p k * P (𝒵 n ⁻¹' {k} ∩ B) := by gcongr; exact hδp k hk
        _ ≤ P (𝒵 n ⁻¹' {k} ∩ B ∩ D) :=
          hp k hk0 n hn _ (((hadapt n) (measurableSet_singleton k)).inter hBm)
            (fun ω hω => hω.1)
        _ = P (𝒵 n ⁻¹' {k} ∩ (B ∩ D)) := by congr 1; exact Set.inter_assoc _ _ _
    exact step_ineq (P := P) (fun ω => (𝒵 n ω : ℝ≥0∞)) (fun ω => (𝒵 (n + 1) ω : ℝ≥0∞))
      m β δ M hGAB hdisj (ℱ.le n _ hBm) hDm hG'
      (h3 n hn A hAm Set.inter_subset_right) (h4 n hn B hBm Set.inter_subset_right) hsurvB hM
  have hW1 : W 1 ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.mul_ne_top hMtop (measure_ne_top _ _)⟩
    exact ((setLIntegral_le_lintegral _ _).trans_lt h1).ne
  have hsum : ∑' i, m * P (surv 𝒵 (i + 1)) ≤ W 1 :=
    ENNReal.tsum_le_of_sum_range_le fun N =>
      le_self_add.trans (telescope W (fun n => P (surv 𝒵 n)) m hstep N)
  have hS : ∑' i, P (surv 𝒵 (i + 1)) ≠ ∞ := by
    rw [ENNReal.tsum_mul_left] at hsum
    intro htop
    rw [htop, ENNReal.mul_top hm0] at hsum
    exact hW1 (top_le_iff.1 hsum)
  refine ⟨?_, ?_⟩
  · rw [ae_iff]
    set N := {ω | ¬∃ n, 1 ≤ n ∧ 𝒵 n ω = 0} with hN
    have hNsub : ∀ i, N ⊆ surv 𝒵 (i + 1) := fun i ω hω j hj1 _ hz => hω ⟨j, hj1, hz⟩
    by_contra hne
    have h' : ∑' _ : ℕ, P N ≤ ∑' i, P (surv 𝒵 (i + 1)) :=
      ENNReal.tsum_le_tsum fun i => measure_mono (hNsub i)
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at h'
    exact hS (top_le_iff.1 h')
  · calc ∫⁻ ω, ((sInf {n : ℕ | 1 ≤ n ∧ 𝒵 n ω = 0} : ℕ) : ℝ≥0∞) ∂P
        ≤ ∫⁻ ω, (1 + ∑' i, (surv 𝒵 (i + 1)).indicator 1 ω) ∂P :=
          lintegral_mono fun ω => hit_le 𝒵 ω
      _ = 1 + ∑' i, P (surv 𝒵 (i + 1)) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
            lintegral_tsum fun i => (measurable_one.indicator (hsm (i + 1))).aemeasurable]
          simp_rw [lintegral_indicator_one (hsm _)]
      _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hS.lt_top⟩

/-! ## The canonical model and the lagging chain -/

instance : MeasurableSpace (List Reduced) := ⊤
instance : DiscreteMeasurableSpace (List Reduced) := ⟨fun _ => trivial⟩

/-- The canonical space: left blocks and right blocks. -/
abbrev Om : Type := (ℕ → Reduced) × (ℕ → Reduced)

/-- A history: the left blocks used and the right blocks used, in order. -/
abbrev Hist : Type := List Reduced × List Reduced

/-- Total burger count of a list of left blocks. -/
def lenL (u : List Reduced) : ℕ := (u.map fun r => r.burgers.length).sum

/-- Total order count of a list of right blocks. -/
def lenR (v : List Reduced) : ℕ := (v.map fun r => r.orders.length).sum

/-- The level difference `V = a_i - b_j`. -/
def Vh (h : Hist) : ℤ := (lenL h.1 : ℤ) - lenR h.2

/-- One step of the lagging chain. -/
def ext (ω : Om) (h : Hist) : Hist :=
  if lenL h.1 ≤ lenR h.2 then (h.1 ++ [ω.1 h.1.length], h.2) else (h.1, h.2 ++ [ω.2 h.2.length])

/-- The history after `t` steps. -/
def hist (ω : Om) : ℕ → Hist
  | 0 => ([], [])
  | t + 1 => ext ω (hist ω t)

lemma lenL_append (u u' : List Reduced) : lenL (u ++ u') = lenL u + lenL u' := by
  simp [lenL]

lemma lenR_append (v v' : List Reduced) : lenR (v ++ v') = lenR v + lenR v' := by
  simp [lenR]

@[simp] lemma lenL_nil : lenL [] = 0 := rfl
@[simp] lemma lenR_nil : lenR [] = 0 := rfl
lemma lenL_single (r : Reduced) : lenL [r] = r.burgers.length := by simp [lenL]
lemma lenR_single (r : Reduced) : lenR [r] = r.orders.length := by simp [lenR]

lemma hist_succ (ω : Om) (t : ℕ) : hist ω (t + 1) = ext ω (hist ω t) := rfl

lemma ext_cases (ω : Om) (h : Hist) :
    (lenL h.1 ≤ lenR h.2 ∧ ext ω h = (h.1 ++ [ω.1 h.1.length], h.2)) ∨
      (¬ lenL h.1 ≤ lenR h.2 ∧ ext ω h = (h.1, h.2 ++ [ω.2 h.2.length])) := by
  unfold ext
  split_ifs with hh
  · exact Or.inl ⟨hh, rfl⟩
  · exact Or.inr ⟨hh, rfl⟩

lemma hist_length (ω : Om) : ∀ t, (hist ω t).1.length + (hist ω t).2.length = t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [hist_succ]
    rcases ext_cases ω (hist ω t) with ⟨-, he⟩ | ⟨-, he⟩ <;> rw [he] <;> simp <;> omega

lemma hist_pre (ω : Om) : ∀ t, (hist ω t).1 = pre (hist ω t).1.length ω.1 ∧
    (hist ω t).2 = pre (hist ω t).2.length ω.2 := by
  intro t
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    rw [hist_succ]
    rcases ext_cases ω (hist ω t) with ⟨-, he⟩ | ⟨-, he⟩ <;> rw [he]
    · refine ⟨?_, ih.2⟩
      simp only [List.length_append, List.length_singleton]
      rw [pre_succ, ← ih.1]
    · refine ⟨ih.1, ?_⟩
      simp only [List.length_append, List.length_singleton]
      rw [pre_succ, ← ih.2]

lemma hist_mono (ω : Om) {s t : ℕ} (hst : s ≤ t) :
    (hist ω s).1.length ≤ (hist ω t).1.length ∧ (hist ω s).2.length ≤ (hist ω t).2.length := by
  induction hst with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | step _ ih =>
    rw [hist_succ]
    rcases ext_cases ω (hist ω _) with ⟨-, he⟩ | ⟨-, he⟩ <;> rw [he] <;> simp <;> omega

/-- Locality: the first `t` steps only read the blocks they use. -/
lemma loc (ω ω' : Om) (t : ℕ) (hL : ∀ k < (hist ω t).1.length, ω'.1 k = ω.1 k)
    (hR : ∀ k < (hist ω t).2.length, ω'.2 k = ω.2 k) : ∀ s ≤ t, hist ω' s = hist ω s := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    have ih' := ih (by omega)
    have hm := hist_mono ω hs
    rw [hist_succ, hist_succ, ih']
    rcases ext_cases ω (hist ω s) with ⟨h1, he⟩ | ⟨h1, he⟩
    · have hm' := hm.1
      rw [hist_succ, he] at hm'
      simp only [List.length_append, List.length_singleton] at hm'
      unfold ext; rw [if_pos h1, if_pos h1, hL _ (by omega)]
    · have hm' := hm.2
      rw [hist_succ, he] at hm'
      simp only [List.length_append, List.length_singleton] at hm'
      unfold ext; rw [if_neg h1, if_neg h1, hR _ (by omega)]

/-- Padding a history to a point of `Ω₀`. -/
def pad (h : Hist) : Om := (fun k => h.1.getD k Reduced.empty, fun k => h.2.getD k Reduced.empty)

/-- The cylinder of points whose first blocks are those of `h`. -/
def cyl (h : Hist) : Set Om := {ω | pre h.1.length ω.1 = h.1 ∧ pre h.2.length ω.2 = h.2}

lemma pre_getD {α : Type*} (l : List α) (d : α) : pre l.length (fun k => l.getD k d) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp [pre, List.getElem?_eq_getElem h2]

lemma pad_mem_cyl (h : Hist) : pad h ∈ cyl h := ⟨pre_getD _ _, pre_getD _ _⟩

lemma coord_of_pre {α : Type*} {f g : ℕ → α} {n : ℕ} (h : pre n f = pre n g) :
    ∀ k < n, f k = g k := by
  intro k hk
  have := congrArg (fun l => l[k]?) h
  simpa [pre, List.getElem?_map, hk] using this

lemma hist_eq_iff (ω : Om) (t : ℕ) (h : Hist) :
    hist ω t = h ↔ ω ∈ cyl h ∧ hist (pad h) t = h := by
  constructor
  · intro he
    have hp := hist_pre ω t
    rw [he] at hp
    refine ⟨⟨hp.1.symm, hp.2.symm⟩, ?_⟩
    have hc := pad_mem_cyl h
    have e := loc ω (pad h) t
      (fun k hk => by rw [he] at hk; exact coord_of_pre (hc.1.trans hp.1) k hk)
      (fun k hk => by rw [he] at hk; exact coord_of_pre (hc.2.trans hp.2) k hk) t le_rfl
    rw [e, he]
  · rintro ⟨hc, he⟩
    have hc' := pad_mem_cyl h
    have e := loc (pad h) ω t
      (fun k hk => by rw [he] at hk; exact coord_of_pre (hc.1.trans hc'.1.symm) k hk)
      (fun k hk => by rw [he] at hk; exact coord_of_pre (hc.2.trans hc'.2.symm) k hk) t le_rfl
    rw [e, he]

lemma hist_le_eq (ω : Om) {s t : ℕ} (hst : s ≤ t) :
    hist ω s = hist (pad (hist ω t)) s := by
  have hp := hist_pre ω t
  have hc := pad_mem_cyl (hist ω t)
  exact (loc ω (pad (hist ω t)) t (fun k hk => coord_of_pre (hc.1.trans hp.1) k hk)
    (fun k hk => coord_of_pre (hc.2.trans hp.2) k hk) s hst).symm

/-! ### Measurability -/

lemma ms_cyl (h : Hist) : MeasurableSet (cyl h) := by
  have e : cyl h = (Prod.fst ⁻¹' {f : ℕ → Reduced | pre h.1.length f ∈ ({h.1} : Set _)}) ∩
      (Prod.snd ⁻¹' {f : ℕ → Reduced | pre h.2.length f ∈ ({h.2} : Set _)}) := by
    ext ω; simp [cyl]
  rw [e]
  exact (measurable_fst (ms_pre _ _)).inter (measurable_snd (ms_pre _ _))

lemma meas_hist (t : ℕ) : Measurable (fun ω : Om => hist ω t) := by
  refine measurable_to_countable' fun h => ?_
  have e : (fun ω : Om => hist ω t) ⁻¹' {h} = cyl h ∩ {_ω | hist (pad h) t = h} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
      Set.mem_setOf_eq]; exact hist_eq_iff ω t h
  rw [e]; exact (ms_cyl h).inter (MeasurableSet.const _)

/-- The natural filtration of the chain. -/
def F1 : Filtration ℕ (inferInstance : MeasurableSpace Om) where
  seq t := MeasurableSpace.comap (fun ω => hist ω t) inferInstance
  mono' s t hst := by
    have hm : Measurable[MeasurableSpace.comap (fun ω => hist ω t) inferInstance]
        (fun ω : Om => hist ω s) := by
      have e : (fun ω : Om => hist ω s) = (fun h => hist (pad h) s) ∘ (fun ω => hist ω t) := by
        funext ω; exact hist_le_eq ω hst
      rw [e]
      exact (measurable_of_countable _).comp (comap_measurable _)
    exact hm.comap_le
  le' t := (meas_hist t).comap_le

lemma meas_F1 (t : ℕ) : Measurable[F1 t] (fun ω : Om => hist ω t) := comap_measurable _

lemma F1_set {t : ℕ} {A : Set Om} (hA : MeasurableSet[F1 t] A) :
    ∃ S : Set Hist, A = (fun ω => hist ω t) ⁻¹' S := by
  obtain ⟨S, -, hS⟩ := (MeasurableSpace.measurableSet_comap).1 hA
  exact ⟨S, hS.symm⟩

/-! ## The product measure and the strong Markov property at a lattice point -/

section measure

variable (νL νR : Measure Reduced) [IsProbabilityMeasure νL] [IsProbabilityMeasure νR]

/-- The law `ν_L^ℕ ⊗ ν_R^ℕ` on `Ω₀`. -/
abbrev rho : Measure Om := (mm νL).prod (mm νR)

/-- Shift by a lattice point. -/
def shiftAt (a b : ℕ) (ω : Om) : Om := (sh a ω.1, sh b ω.2)

lemma meas_shiftAt (a b : ℕ) : Measurable (shiftAt a b) :=
  ((measurable_sh a).comp measurable_fst).prodMk ((measurable_sh b).comp measurable_snd)

/-- The prefix event at a lattice point. -/
def preSet (a b : ℕ) (SL SR : Set (List Reduced)) : Set Om :=
  {ω | pre a ω.1 ∈ SL ∧ pre b ω.2 ∈ SR}

lemma preSet_eq (a b : ℕ) (SL SR : Set (List Reduced)) :
    preSet a b SL SR = {f : ℕ → Reduced | pre a f ∈ SL} ×ˢ {f : ℕ → Reduced | pre b f ∈ SR} := by
  ext ω; simp [preSet]

/-- **Strong Markov property at a fixed lattice point.** -/
lemma sm2 (a b : ℕ) (SL SR : Set (List Reduced)) :
    ((rho νL νR).restrict (preSet a b SL SR)).map (shiftAt a b) =
      (rho νL νR (preSet a b SL SR)) • rho νL νR := by
  refine Measure.ext_prod fun {A} {B} hA hB => ?_
  rw [Measure.map_apply (meas_shiftAt a b) (hA.prod hB),
    Measure.restrict_apply ((meas_shiftAt a b) (hA.prod hB)), Measure.smul_apply, smul_eq_mul]
  have e : shiftAt a b ⁻¹' (A ×ˢ B) ∩ preSet a b SL SR =
      ({f | pre a f ∈ SL} ∩ sh a ⁻¹' A) ×ˢ ({f | pre b f ∈ SR} ∩ sh b ⁻¹' B) := by
    ext ω; simp [shiftAt, preSet]; tauto
  rw [e, preSet_eq, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    indep_pre_sh νL a SL hA, indep_pre_sh νR b SR hB]
  ring

lemma lint_sm2 (a b : ℕ) (SL SR : Set (List Reduced)) {f : Om → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in preSet a b SL SR, f (shiftAt a b ω) ∂(rho νL νR) =
      rho νL νR (preSet a b SL SR) * ∫⁻ ω, f ω ∂(rho νL νR) := by
  rw [← lintegral_map hf (meas_shiftAt a b), sm2, lintegral_smul_measure, smul_eq_mul]

lemma rho_fst0 (g : Reduced → ℝ≥0∞) : ∫⁻ ω, g (ω.1 0) ∂(rho νL νR) = ∫⁻ x, g x ∂νL := by
  have h1 : (rho νL νR).map (fun ω : Om => ω.1 0) = νL := by
    have : (fun ω : Om => ω.1 0) = (fun f : ℕ → Reduced => f 0) ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map (measurable_pi_apply 0) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
    exact Measure.infinitePi_map_eval _ 0
  rw [← lintegral_map (measurable_of_countable g)
    ((measurable_pi_apply 0).comp measurable_fst), h1]

lemma rho_snd0 (g : Reduced → ℝ≥0∞) : ∫⁻ ω, g (ω.2 0) ∂(rho νL νR) = ∫⁻ y, g y ∂νR := by
  have h1 : (rho νL νR).map (fun ω : Om => ω.2 0) = νR := by
    have : (fun ω : Om => ω.2 0) = (fun f : ℕ → Reduced => f 0) ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map (measurable_pi_apply 0) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]
    exact Measure.infinitePi_map_eval _ 0
  rw [← lintegral_map (measurable_of_countable g)
    ((measurable_pi_apply 0).comp measurable_snd), h1]

lemma cyl_eq_preSet (h : Hist) : cyl h = preSet h.1.length h.2.length {h.1} {h.2} := by
  ext ω; simp [cyl, preSet]

/-- Countable decomposition of a set integral along a countable-valued map. -/
lemma lint_decomp {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → Hist)
    (hf : Measurable f) (S : Set Hist) (G : α → ℝ≥0∞) :
    ∫⁻ x in f ⁻¹' S, G x ∂μ = ∑' h : S, ∫⁻ x in f ⁻¹' {(h : Hist)}, G x ∂μ := by
  have e : f ⁻¹' S = ⋃ h ∈ S, f ⁻¹' {h} := by ext; simp
  rw [e, lintegral_biUnion (Set.to_countable S) (fun h _ => hf (measurableSet_singleton h))]
  intro h1 _ h2 _ hne
  exact Set.disjoint_left.2 fun x hx1 hx2 => hne (hx1.symm.trans hx2)

/-- **Markov property (left).** The next unused left block is fresh given the history. -/
lemma fresh_L (t : ℕ) {A : Set Om} (hA : MeasurableSet[F1 t] A) (F : Hist → Reduced → ℝ≥0∞) :
    ∫⁻ ω in A, F (hist ω t) (ω.1 (hist ω t).1.length) ∂(rho νL νR) =
      ∫⁻ ω in A, ∫⁻ x, F (hist ω t) x ∂νL ∂(rho νL νR) := by
  obtain ⟨S, rfl⟩ := F1_set hA
  rw [lint_decomp _ (meas_hist t), lint_decomp _ (meas_hist t)]
  refine tsum_congr fun ⟨h, _⟩ => ?_
  dsimp only
  by_cases hv : hist (pad h) t = h
  · have e : (fun ω => hist ω t) ⁻¹' {h} = cyl h := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, hist_eq_iff, hv, and_true]
    rw [e]
    have e1 : ∀ ω ∈ cyl h, F (hist ω t) (ω.1 (hist ω t).1.length) =
        (fun ω' : Om => F h (ω'.1 0)) (shiftAt h.1.length h.2.length ω) := by
      intro ω hω
      have : hist ω t = h := (hist_eq_iff ω t h).2 ⟨hω, hv⟩
      simp [this, shiftAt, sh]
    have e2 : ∀ ω ∈ cyl h, ∫⁻ x, F (hist ω t) x ∂νL = ∫⁻ x, F h x ∂νL := by
      intro ω hω
      rw [(hist_eq_iff ω t h).2 ⟨hω, hv⟩]
    rw [setLIntegral_congr_fun (ms_cyl h) e1, setLIntegral_congr_fun (ms_cyl h) e2,
      setLIntegral_const, cyl_eq_preSet,
      lint_sm2 νL νR _ _ _ _ (f := fun ω' : Om => F h (ω'.1 0))
        ((measurable_of_countable (F h)).comp ((measurable_pi_apply 0).comp measurable_fst)),
      rho_fst0, mul_comm]
  · have e : (fun ω => hist ω t) ⁻¹' {h} = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, hist_eq_iff, hv, and_false,
        Set.mem_empty_iff_false]
    rw [e]; simp

/-- **Markov property (right).** -/
lemma fresh_R (t : ℕ) {A : Set Om} (hA : MeasurableSet[F1 t] A) (F : Hist → Reduced → ℝ≥0∞) :
    ∫⁻ ω in A, F (hist ω t) (ω.2 (hist ω t).2.length) ∂(rho νL νR) =
      ∫⁻ ω in A, ∫⁻ y, F (hist ω t) y ∂νR ∂(rho νL νR) := by
  obtain ⟨S, rfl⟩ := F1_set hA
  rw [lint_decomp _ (meas_hist t), lint_decomp _ (meas_hist t)]
  refine tsum_congr fun ⟨h, _⟩ => ?_
  dsimp only
  by_cases hv : hist (pad h) t = h
  · have e : (fun ω => hist ω t) ⁻¹' {h} = cyl h := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, hist_eq_iff, hv, and_true]
    rw [e]
    have e1 : ∀ ω ∈ cyl h, F (hist ω t) (ω.2 (hist ω t).2.length) =
        (fun ω' : Om => F h (ω'.2 0)) (shiftAt h.1.length h.2.length ω) := by
      intro ω hω
      have : hist ω t = h := (hist_eq_iff ω t h).2 ⟨hω, hv⟩
      simp [this, shiftAt, sh]
    have e2 : ∀ ω ∈ cyl h, ∫⁻ y, F (hist ω t) y ∂νR = ∫⁻ y, F h y ∂νR := by
      intro ω hω
      rw [(hist_eq_iff ω t h).2 ⟨hω, hv⟩]
    rw [setLIntegral_congr_fun (ms_cyl h) e1, setLIntegral_congr_fun (ms_cyl h) e2,
      setLIntegral_const, cyl_eq_preSet,
      lint_sm2 νL νR _ _ _ _ (f := fun ω' : Om => F h (ω'.2 0))
        ((measurable_of_countable (F h)).comp ((measurable_pi_apply 0).comp measurable_snd)),
      rho_snd0, mul_comm]
  · have e : (fun ω => hist ω t) ⁻¹' {h} = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, hist_eq_iff, hv, and_false,
        Set.mem_empty_iff_false]
    rw [e]; simp

lemma map_fst_k (k : ℕ) : (rho νL νR).map (fun ω : Om => ω.1 k) = νL := by
  have : (fun ω : Om => ω.1 k) = (fun f : ℕ → Reduced => f k) ∘ Prod.fst := rfl
  rw [this, ← Measure.map_map (measurable_pi_apply k) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]
  exact Measure.infinitePi_map_eval _ k

lemma map_snd_k (k : ℕ) : (rho νL νR).map (fun ω : Om => ω.2 k) = νR := by
  have : (fun ω : Om => ω.2 k) = (fun f : ℕ → Reduced => f k) ∘ Prod.snd := rfl
  rw [this, ← Measure.map_map (measurable_pi_apply k) measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul]
  exact Measure.infinitePi_map_eval _ k

lemma meas_coordL (t : ℕ) : Measurable (fun ω : Om => ω.1 (hist ω t).1.length) := by
  have h1 : Measurable (fun q : Om × ℕ => q.1.1 q.2) :=
    measurable_from_prod_countable_left fun k => (measurable_pi_apply k).comp measurable_fst
  exact h1.comp (measurable_id.prodMk
    ((measurable_of_countable (fun h : Hist => h.1.length)).comp (meas_hist t)))

lemma meas_coordR (t : ℕ) : Measurable (fun ω : Om => ω.2 (hist ω t).2.length) := by
  have h1 : Measurable (fun q : Om × ℕ => q.1.2 q.2) :=
    measurable_from_prod_countable_left fun k => (measurable_pi_apply k).comp measurable_snd
  exact h1.comp (measurable_id.prodMk
    ((measurable_of_countable (fun h : Hist => h.2.length)).comp (meas_hist t)))

/-- The one-step kernel of the lagging chain. -/
def Kop (f : Hist → ℝ≥0∞) (h : Hist) : ℝ≥0∞ :=
  if lenL h.1 ≤ lenR h.2 then ∫⁻ x, f (h.1 ++ [x], h.2) ∂νL else ∫⁻ y, f (h.1, h.2 ++ [y]) ∂νR

/-- **One-step Markov identity.** -/
lemma step_lint (t : ℕ) {A : Set Om} (hA : MeasurableSet[F1 t] A) (f : Hist → ℝ≥0∞) :
    ∫⁻ ω in A, f (hist ω (t + 1)) ∂(rho νL νR) =
      ∫⁻ ω in A, Kop νL νR f (hist ω t) ∂(rho νL νR) := by
  set FL : Hist → Reduced → ℝ≥0∞ :=
    fun h x => if lenL h.1 ≤ lenR h.2 then f (h.1 ++ [x], h.2) else 0 with hFL
  set FR : Hist → Reduced → ℝ≥0∞ :=
    fun h y => if lenL h.1 ≤ lenR h.2 then 0 else f (h.1, h.2 ++ [y]) with hFR
  have e1 : ∀ ω, f (hist ω (t + 1)) = FL (hist ω t) (ω.1 (hist ω t).1.length) +
      FR (hist ω t) (ω.2 (hist ω t).2.length) := by
    intro ω; rw [hist_succ]; unfold ext; simp only [hFL, hFR]; split_ifs <;> simp
  have e2 : ∀ ω, Kop νL νR f (hist ω t) =
      ∫⁻ x, FL (hist ω t) x ∂νL + ∫⁻ y, FR (hist ω t) y ∂νR := by
    intro ω; unfold Kop; simp only [hFL, hFR]; split_ifs <;> simp
  simp_rw [e1, e2]
  have m1 : Measurable (fun ω : Om => FL (hist ω t) (ω.1 (hist ω t).1.length)) :=
    (measurable_of_countable (Function.uncurry FL)).comp ((meas_hist t).prodMk (meas_coordL t))
  have m2 : Measurable (fun ω : Om => ∫⁻ x, FL (hist ω t) x ∂νL) :=
    (measurable_of_countable (fun h => ∫⁻ x, FL h x ∂νL)).comp (meas_hist t)
  rw [lintegral_add_left m1, lintegral_add_left m2, fresh_L νL νR t hA FL, fresh_R νL νR t hA FR]

lemma Vh_appL (h : Hist) (x : Reduced) : Vh (h.1 ++ [x], h.2) = Vh h + x.burgers.length := by
  simp [Vh, lenL_append, lenL_single]; ring

lemma Vh_appR (h : Hist) (y : Reduced) : Vh (h.1, h.2 ++ [y]) = Vh h - y.orders.length := by
  simp [Vh, lenR_append, lenR_single]; ring

lemma goL_iff (h : Hist) : lenL h.1 ≤ lenR h.2 ↔ Vh h ≤ 0 := by
  unfold Vh; omega

/-- The Stage 1 Lyapunov function `|V|`. -/
def Z1 (t : ℕ) (ω : Om) : ℕ := (Vh (hist ω t)).natAbs

/-- The first return time of `V` to `0`. -/
def tau1 (ω : Om) : ℕ := sInf {n : ℕ | 1 ≤ n ∧ Z1 n ω = 0}

lemma adapt_Z1 (t : ℕ) : Measurable[F1 t] (Z1 t) :=
  (measurable_of_countable (fun h : Hist => (Vh h).natAbs)).comp (meas_F1 t)

lemma abs_add_le (v l : ℕ) : ((((v : ℤ) - l).natAbs + l : ℕ) : ℝ≥0∞) ≤
    v + 2 * (if v < l then (l : ℝ≥0∞) else 0) := by
  split_ifs with h
  · have : ((v : ℤ) - l).natAbs + l ≤ v + 2 * l := by omega
    exact_mod_cast this
  · have : ((v : ℤ) - l).natAbs + l ≤ v := by omega
    simp only [mul_zero, add_zero]; exact_mod_cast this

lemma drift_one (ν : Measure Reduced) [IsProbabilityMeasure ν] (g : Reduced → ℕ) (v : ℕ)
    (hfin : ∫⁻ x, (g x : ℝ≥0∞) ∂ν < ∞)
    (htail : 4 * ∫⁻ x, (if v < g x then (g x : ℝ≥0∞) else 0) ∂ν ≤ ∫⁻ x, (g x : ℝ≥0∞) ∂ν) :
    ∫⁻ x, ((((v : ℤ) - g x).natAbs : ℕ) : ℝ≥0∞) ∂ν + (∫⁻ x, (g x : ℝ≥0∞) ∂ν) / 2 ≤ v := by
  set m := ∫⁻ x, (g x : ℝ≥0∞) ∂ν with hm
  set T := ∫⁻ x, (if v < g x then (g x : ℝ≥0∞) else 0) ∂ν with hT
  have h1 : ∫⁻ x, (((((v : ℤ) - g x).natAbs + g x : ℕ)) : ℝ≥0∞) ∂ν ≤
      ∫⁻ x, ((v : ℝ≥0∞) + 2 * (if v < g x then (g x : ℝ≥0∞) else 0)) ∂ν :=
    lintegral_mono fun x => abs_add_le v (g x)
  have e1 : ∫⁻ x, (((((v : ℤ) - g x).natAbs + g x : ℕ)) : ℝ≥0∞) ∂ν =
      ∫⁻ x, ((((v : ℤ) - g x).natAbs : ℕ) : ℝ≥0∞) ∂ν + m := by
    simp only [Nat.cast_add]
    rw [lintegral_add_left (measurable_of_countable _)]
  have e2 : ∫⁻ x, ((v : ℝ≥0∞) + 2 * (if v < g x then (g x : ℝ≥0∞) else 0)) ∂ν = v + 2 * T := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (measurable_of_countable _)]
  rw [e1, e2] at h1
  have hm2 : m / 2 ≠ ∞ := ENNReal.div_ne_top hfin.ne (by norm_num)
  have h2 : 2 * T ≤ m / 2 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    calc 2 * T * 2 = 4 * T := by ring
      _ ≤ m := htail
  have h3 : ∫⁻ x, ((((v : ℤ) - g x).natAbs : ℕ) : ℝ≥0∞) ∂ν + m / 2 + m / 2 ≤ v + m / 2 := by
    rw [add_assoc, ENNReal.add_halves]
    exact h1.trans (by gcongr)
  exact (ENNReal.add_le_add_iff_right hm2).1 h3

lemma tail_small {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (ν : Measure α) (g : α → ℕ)
    (hfin : ∫⁻ x, (g x : ℝ≥0∞) ∂ν < ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ v, C ≤ v → ∫⁻ x, (if v < g x then (g x : ℝ≥0∞) else 0) ∂ν ≤ ε := by
  have ht : Tendsto (fun n : ℕ => ∫⁻ x, (if n < g x then (g x : ℝ≥0∞) else 0) ∂ν) atTop
      (𝓝 (∫⁻ _x, (0 : ℝ≥0∞) ∂ν)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun x => (g x : ℝ≥0∞))
      (fun n => measurable_of_countable _) (fun n => Eventually.of_forall fun x => ?_) hfin.ne
      (Eventually.of_forall fun x => ?_)
    · dsimp only; split_ifs <;> simp
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (g x)] with n hn
      rw [if_neg (by omega)]
  rw [lintegral_zero] at ht
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 ht) ε hε
  exact ⟨N, hN⟩

lemma short_V (ω : Om) (hL : ∀ k, (ω.1 k).burgers.length ≤ 1)
    (hR : ∀ k, (ω.2 k).orders.length ≤ 1) : ∀ t, -1 ≤ Vh (hist ω t) ∧ Vh (hist ω t) ≤ 1 := by
  intro t
  induction t with
  | zero => simp [hist, Vh]
  | succ t ih =>
    rw [hist_succ]
    rcases ext_cases ω (hist ω t) with ⟨h1, he⟩ | ⟨h1, he⟩
    · rw [he, Vh_appL]
      have := (goL_iff _).1 h1
      have := hL (hist ω t).1.length
      omega
    · rw [he, Vh_appR]
      have := (goL_iff _).not.1 h1
      have := hR (hist ω t).2.length
      omega

lemma ae_short (hL : νL {x | 1 < x.burgers.length} = 0) (hR : νR {y | 1 < y.orders.length} = 0) :
    ∀ᵐ ω ∂(rho νL νR), (∀ k, (ω.1 k).burgers.length ≤ 1) ∧ (∀ k, (ω.2 k).orders.length ≤ 1) := by
  refine (ae_all_iff.2 fun k => ?_).and (ae_all_iff.2 fun k => ?_)
  · rw [ae_iff]
    have e : {ω : Om | ¬ (ω.1 k).burgers.length ≤ 1} =
        (fun ω : Om => ω.1 k) ⁻¹' {x | 1 < x.burgers.length} := by ext; simp
    rw [e, ← Measure.map_apply (f := fun ω : Om => ω.1 k)
      ((measurable_pi_apply k).comp measurable_fst) MeasurableSet.of_discrete, map_fst_k]
    exact hL
  · rw [ae_iff]
    have e : {ω : Om | ¬ (ω.2 k).orders.length ≤ 1} =
        (fun ω : Om => ω.2 k) ⁻¹' {y | 1 < y.orders.length} := by ext; simp
    rw [e, ← Measure.map_apply (f := fun ω : Om => ω.2 k)
      ((measurable_pi_apply k).comp measurable_snd) MeasurableSet.of_discrete, map_snd_k]
    exact hR

lemma meas_le_lint (ν : Measure Reduced) (g : Reduced → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    ν {x | g x = k} ≤ ∫⁻ x, (g x : ℝ≥0∞) ∂ν := by
  rw [← lintegral_indicator_one (MeasurableSet.of_discrete (s := {x : Reduced | g x = k}))]
  refine lintegral_mono fun x => ?_
  simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  split_ifs with h
  · rw [h]; exact_mod_cast hk
  · exact zero_le

/-- Hypotheses on the block laws used in Stage 1. -/
structure Hyp1 : Prop where
  finL : ∫⁻ x, (x.burgers.length : ℝ≥0∞) ∂νL < ∞
  finR : ∫⁻ y, (y.orders.length : ℝ≥0∞) ∂νR < ∞
  posL1 : 0 < νL {x | x.burgers.length = 1}
  posR1 : 0 < νR {y | y.orders.length = 1}
  hitk : (∀ k, 1 ≤ k → 0 < νL {x | x.burgers.length = k} ∧ 0 < νR {y | y.orders.length = k}) ∨
    (νL {x | 1 < x.burgers.length} = 0 ∧ νR {y | 1 < y.orders.length} = 0)

lemma lint_ind_eq (ν : Measure Reduced) (g : Reduced → ℕ) (k : ℕ) (c : ℤ) (hc : c = -(k : ℤ)) :
    ∫⁻ x, (if c + (g x : ℤ) = 0 then (1 : ℝ≥0∞) else 0) ∂ν = ν {x | g x = k} := by
  rw [← lintegral_indicator_one (MeasurableSet.of_discrete (s := {x : Reduced | g x = k}))]
  congr 1; funext x
  simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  split_ifs with h1 h2 h2 <;> first | rfl | omega

lemma lint_ind_eq' (ν : Measure Reduced) (g : Reduced → ℕ) (k : ℕ) (c : ℤ) (hc : c = (k : ℤ)) :
    ∫⁻ x, (if c - (g x : ℤ) = 0 then (1 : ℝ≥0∞) else 0) ∂ν = ν {x | g x = k} := by
  rw [← lintegral_indicator_one (MeasurableSet.of_discrete (s := {x : Reduced | g x = k}))]
  congr 1; funext x
  simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  split_ifs with h1 h2 h2 <;> first | rfl | omega

lemma hit_lower (hyp : Hyp1 νL νR) (n : ℕ) {A : Set Om} (hA : MeasurableSet[F1 n] A) (pk : ℝ≥0∞)
    (hpk : ∀ ω ∈ A, pk ≤ Kop νL νR (fun h => if Vh h = 0 then 1 else 0) (hist ω n)) :
    pk * rho νL νR A ≤ rho νL νR (A ∩ {ω | Z1 (n + 1) ω = 0}) := by
  have hAm : MeasurableSet A := F1.le n _ hA
  have hD : MeasurableSet {ω : Om | Z1 (n + 1) ω = 0} :=
    ((adapt_Z1 (n + 1)).mono (F1.le _) le_rfl) (MeasurableSet.of_discrete (s := {0}))
  set f : Hist → ℝ≥0∞ := fun h => if Vh h = 0 then 1 else 0 with hf
  have e : ∫⁻ ω in A, f (hist ω (n + 1)) ∂(rho νL νR) =
      rho νL νR (A ∩ {ω | Z1 (n + 1) ω = 0}) := by
    have : (fun ω => f (hist ω (n + 1))) = {ω : Om | Z1 (n + 1) ω = 0}.indicator 1 := by
      funext ω; simp [Set.indicator, Z1, hf]
    rw [this, lintegral_indicator_one hD, Measure.restrict_apply hD, Set.inter_comm]
  calc pk * rho νL νR A = ∫⁻ _ω in A, pk ∂(rho νL νR) := (setLIntegral_const A pk).symm
    _ ≤ ∫⁻ ω in A, Kop νL νR f (hist ω n) ∂(rho νL νR) := setLIntegral_mono' hAm hpk
    _ = ∫⁻ ω in A, f (hist ω (n + 1)) ∂(rho νL νR) := (step_lint νL νR n hA f).symm
    _ = _ := e

set_option maxHeartbeats 1000000 in
/-- **Stage 1**: the first return time of `V` to `0` is a.s. finite with finite mean. -/
theorem stage1 (hyp : Hyp1 νL νR) :
    (∀ᵐ ω ∂(rho νL νR), ∃ n, 1 ≤ n ∧ Z1 n ω = 0) ∧
      ∫⁻ ω, (tau1 ω : ℝ≥0∞) ∂(rho νL νR) < ∞ := by
  set mL := ∫⁻ x, (x.burgers.length : ℝ≥0∞) ∂νL with hmL
  set mR := ∫⁻ y, (y.orders.length : ℝ≥0∞) ∂νR with hmR
  have hmL0 : 0 < mL :=
    lt_of_lt_of_le hyp.posL1 (meas_le_lint νL (fun x => x.burgers.length) 1 le_rfl)
  have hmR0 : 0 < mR :=
    lt_of_lt_of_le hyp.posR1 (meas_le_lint νR (fun y => y.orders.length) 1 le_rfl)
  obtain ⟨CL, hCL⟩ := tail_small νL (fun x => x.burgers.length) hyp.finL
    (ε := mL / 4) (ENNReal.div_pos hmL0.ne' (by norm_num))
  obtain ⟨CR, hCR⟩ := tail_small νR (fun y => y.orders.length) hyp.finR
    (ε := mR / 4) (ENNReal.div_pos hmR0.ne' (by norm_num))
  set C0 : ℕ := max (max CL CR) 1 with hC0
  set c : ℝ := (min mL mR).toReal / 2 with hc
  have hminpos : 0 < (min mL mR).toReal :=
    ENNReal.toReal_pos (lt_min hmL0 hmR0).ne' (ne_top_of_le_ne_top hyp.finL.ne (min_le_left _ _))
  have hcpos : 0 < c := by rw [hc]; linarith
  have hcL : ENNReal.ofReal c ≤ mL / 2 := by
    rw [hc, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top hyp.finL.ne (min_le_left _ _))]
    simp only [ENNReal.ofReal_ofNat]
    gcongr; exact min_le_left _ _
  have hcR : ENNReal.ofReal c ≤ mR / 2 := by
    rw [hc, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top hyp.finL.ne (min_le_left _ _))]
    simp only [ENNReal.ofReal_ofNat]
    gcongr; exact min_le_right _ _
  have h4L : ∀ v, C0 ≤ v → 4 * ∫⁻ x, (if v < x.burgers.length then (x.burgers.length : ℝ≥0∞)
      else 0) ∂νL ≤ mL := by
    intro v hv
    have := hCL v (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hv)
    calc 4 * _ ≤ 4 * (mL / 4) := by gcongr
      _ = mL := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have h4R : ∀ v, C0 ≤ v → 4 * ∫⁻ y, (if v < y.orders.length then (y.orders.length : ℝ≥0∞)
      else 0) ∂νR ≤ mR := by
    intro v hv
    have := hCR v (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hv)
    calc 4 * _ ≤ 4 * (mR / 4) := by gcongr
      _ = mR := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  set b : ℝ := (C0 : ℝ) + (mL + mR).toReal with hb
  have hfinLR : mL + mR ≠ ∞ := ENNReal.add_ne_top.2 ⟨hyp.finL.ne, hyp.finR.ne⟩
  have hK : ∀ h : Hist, Kop νL νR (fun h => ((Vh h).natAbs : ℝ≥0∞)) h =
      if lenL h.1 ≤ lenR h.2 then ∫⁻ x, (((Vh h) + x.burgers.length).natAbs : ℝ≥0∞) ∂νL
      else ∫⁻ y, (((Vh h) - y.orders.length).natAbs : ℝ≥0∞) ∂νR := by
    intro h; unfold Kop; simp only [Vh_appL, Vh_appR]
  have hZ : ∀ n ω, (Z1 n ω : ℝ≥0∞) = (fun h : Hist => ((Vh h).natAbs : ℝ≥0∞)) (hist ω n) :=
    fun _ _ => rfl
  refine fl_gen F1 Z1 adapt_Z1 ?_ ?_ (C0 : ℝ) c (by positivity) hcpos ?_ b ?_
  · -- h1
    have e : ∀ ω : Om, (Z1 1 ω : ℝ≥0∞) = ((ω.1 0).burgers.length : ℝ≥0∞) := by
      intro ω
      simp [Z1, hist, ext, Vh, lenL, lenR]
    simp_rw [e]
    rw [rho_fst0 νL νR (fun x => (x.burgers.length : ℝ≥0∞))]
    exact hyp.finL
  · -- h2
    intro k hk
    have key : ∀ pk : ℝ≥0∞, pk ≤ νL {x | x.burgers.length = k} → pk ≤ νR {y | y.orders.length = k} →
        ∀ n, 1 ≤ n → ∀ A : Set Om, MeasurableSet[F1 n] A → A ⊆ {ω | Z1 n ω = k} →
          pk * rho νL νR A ≤ rho νL νR (A ∩ {ω | Z1 (n + 1) ω = 0}) := by
      intro pk hpL hpR n _ A hA hAk
      refine hit_lower νL νR hyp n hA pk fun ω hω => ?_
      have hzk : (Vh (hist ω n)).natAbs = k := hAk hω
      unfold Kop
      split_ifs with hgo
      · have hV : Vh (hist ω n) = -(k : ℤ) := by
          have := (goL_iff _).1 hgo; omega
        simp only [Vh_appL]
        rw [lint_ind_eq νL (fun x => x.burgers.length) k _ hV]; exact hpL
      · have hV : Vh (hist ω n) = (k : ℤ) := by
          have := (goL_iff _).not.1 hgo; omega
        simp only [Vh_appR]
        rw [lint_ind_eq' νR (fun y => y.orders.length) k _ hV]; exact hpR
    rcases hyp.hitk with hpos | ⟨hsL, hsR⟩
    · obtain ⟨h1, h2⟩ := hpos k hk
      exact ⟨min (νL {x | x.burgers.length = k}) (νR {y | y.orders.length = k}),
        lt_min h1 h2, key _ (min_le_left _ _) (min_le_right _ _)⟩
    · rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · obtain rfl : k = 1 := by omega
        exact ⟨min (νL {x | x.burgers.length = 1}) (νR {y | y.orders.length = 1}),
          lt_min hyp.posL1 hyp.posR1, key _ (min_le_left _ _) (min_le_right _ _)⟩
      · refine ⟨1, one_pos, fun n _ A _ hAk => ?_⟩
        have h0 : rho νL νR A = 0 := by
          refine measure_mono_null hAk ?_
          have hae : ∀ᵐ ω ∂(rho νL νR), ¬ (Z1 n ω = k) := by
            filter_upwards [ae_short νL νR hsL hsR] with ω hω
            have := short_V ω hω.1 hω.2 n
            simp only [Z1]; omega
          have := ae_iff.1 hae
          simpa using this
        rw [h0, mul_zero]; exact zero_le
  · -- h3
    intro n _ A hA hAC
    have hAm : MeasurableSet A := F1.le n _ hA
    set f : Hist → ℝ≥0∞ := fun h => ((Vh h).natAbs : ℝ≥0∞) with hf
    calc ∫⁻ ω in A, (Z1 (n + 1) ω : ℝ≥0∞) ∂(rho νL νR) + ENNReal.ofReal c * rho νL νR A
        = ∫⁻ ω in A, f (hist ω (n + 1)) ∂(rho νL νR) + ∫⁻ _ω in A, ENNReal.ofReal c
            ∂(rho νL νR) := by rw [setLIntegral_const]; rfl
      _ = ∫⁻ ω in A, Kop νL νR f (hist ω n) ∂(rho νL νR) + ∫⁻ _ω in A, ENNReal.ofReal c
            ∂(rho νL νR) := by rw [step_lint νL νR n hA f]
      _ = ∫⁻ ω in A, (Kop νL νR f (hist ω n) + ENNReal.ofReal c) ∂(rho νL νR) :=
          (lintegral_add_left ((measurable_of_countable (Kop νL νR f)).comp (meas_hist n)) _).symm
      _ ≤ ∫⁻ ω in A, (Z1 n ω : ℝ≥0∞) ∂(rho νL νR) := setLIntegral_mono' hAm fun ω hω => ?_
    have hv : C0 ≤ (Vh (hist ω n)).natAbs := by
      have := hAC hω; simp only [Set.mem_setOf_eq, Z1] at this; exact_mod_cast this
    rw [hK]
    split_ifs with hgo
    · have hV : Vh (hist ω n) = -((Vh (hist ω n)).natAbs : ℤ) := by
        have := (goL_iff _).1 hgo; omega
      have e : ∀ x : Reduced, ((Vh (hist ω n) + x.burgers.length).natAbs : ℝ≥0∞) =
          (((((Vh (hist ω n)).natAbs : ℤ) - x.burgers.length).natAbs : ℕ) : ℝ≥0∞) := by
        intro x; congr 1; omega
      simp_rw [e]
      calc _ ≤ ∫⁻ x, (((((Vh (hist ω n)).natAbs : ℤ) - x.burgers.length).natAbs : ℕ) : ℝ≥0∞) ∂νL
            + mL / 2 := by gcongr
        _ ≤ _ := drift_one νL (fun x => x.burgers.length) _ hyp.finL (h4L _ hv)
    · have hV : Vh (hist ω n) = ((Vh (hist ω n)).natAbs : ℤ) := by
        have := (goL_iff _).not.1 hgo; omega
      have e : ∀ y : Reduced, ((Vh (hist ω n) - y.orders.length).natAbs : ℝ≥0∞) =
          (((((Vh (hist ω n)).natAbs : ℤ) - y.orders.length).natAbs : ℕ) : ℝ≥0∞) := by
        intro y; congr 1; omega
      simp_rw [e]
      calc _ ≤ ∫⁻ y, (((((Vh (hist ω n)).natAbs : ℤ) - y.orders.length).natAbs : ℕ) : ℝ≥0∞) ∂νR
            + mR / 2 := by gcongr
        _ ≤ _ := drift_one νR (fun y => y.orders.length) _ hyp.finR (h4R _ hv)
  · -- h4
    intro n _ A hA hAC
    have hAm : MeasurableSet A := F1.le n _ hA
    set f : Hist → ℝ≥0∞ := fun h => ((Vh h).natAbs : ℝ≥0∞) with hf
    calc ∫⁻ ω in A, (Z1 (n + 1) ω : ℝ≥0∞) ∂(rho νL νR)
        = ∫⁻ ω in A, f (hist ω (n + 1)) ∂(rho νL νR) := rfl
      _ = ∫⁻ ω in A, Kop νL νR f (hist ω n) ∂(rho νL νR) := step_lint νL νR n hA f
      _ ≤ ∫⁻ _ω in A, ENNReal.ofReal b ∂(rho νL νR) := setLIntegral_mono' hAm fun ω hω => ?_
      _ = ENNReal.ofReal b * rho νL νR A := setLIntegral_const _ _
    have hv : ((Vh (hist ω n)).natAbs : ℝ) < C0 := by
      have := hAC hω; simpa [Z1] using this
    have hv' : (Vh (hist ω n)).natAbs ≤ C0 := by exact_mod_cast hv.le
    have hb' : ((C0 : ℝ≥0∞)) + (mL + mR) = ENNReal.ofReal b := by
      rw [hb, ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg, ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal hfinLR]
    rw [hK, ← hb']
    split_ifs with hgo
    · calc ∫⁻ x, (((Vh (hist ω n)) + x.burgers.length).natAbs : ℝ≥0∞) ∂νL
          ≤ ∫⁻ x, ((C0 : ℝ≥0∞) + x.burgers.length) ∂νL := by
            refine lintegral_mono fun x => ?_
            have : ((Vh (hist ω n)) + x.burgers.length).natAbs ≤ C0 + x.burgers.length := by
              omega
            simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ≥0∞)).mpr this
        _ = C0 + mL := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ ≤ C0 + (mL + mR) := by gcongr; exact le_self_add
    · calc ∫⁻ y, (((Vh (hist ω n)) - y.orders.length).natAbs : ℝ≥0∞) ∂νR
          ≤ ∫⁻ y, ((C0 : ℝ≥0∞) + y.orders.length) ∂νR := by
            refine lintegral_mono fun y => ?_
            have : ((Vh (hist ω n)) - y.orders.length).natAbs ≤ C0 + y.orders.length := by
              omega
            simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ≥0∞)).mpr this
        _ = C0 + mR := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ ≤ C0 + (mL + mR) := by gcongr; exact le_add_self

/-! ## Segments: the first return and the strong Markov property there -/

/-- `V` returns to `0` at some time `n ≥ 1`. -/
def hitP (ω : Om) : Prop := ∃ n, 1 ≤ n ∧ Z1 n ω = 0

lemma tau1_spec {ω : Om} (h : hitP ω) :
    1 ≤ tau1 ω ∧ Z1 (tau1 ω) ω = 0 ∧ ∀ s, 1 ≤ s → s < tau1 ω → Z1 s ω ≠ 0 := by
  have hne : {n | 1 ≤ n ∧ Z1 n ω = 0}.Nonempty := h
  have hm := Nat.sInf_mem hne
  exact ⟨hm.1, hm.2, fun s hs1 hs2 hz => Nat.notMem_of_lt_sInf hs2 ⟨hs1, hz⟩⟩

lemma tau1_eq_zero {ω : Om} (h : ¬ hitP ω) : tau1 ω = 0 := by
  unfold tau1
  rw [Nat.sInf_eq_zero]; right
  ext n; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2; exact h ⟨n, h1, h2⟩

/-- The first segment (the history at the first return; junk `([], [])` if there is none). -/
def seg0 (ω : Om) : Hist := hist ω (tau1 ω)

lemma Vh_seg0 (ω : Om) : Vh (seg0 ω) = 0 := by
  by_cases h : hitP ω
  · have := (tau1_spec h).2.1
    unfold Z1 at this; unfold seg0; omega
  · unfold seg0; rw [tau1_eq_zero h]; rfl

lemma hist_one (ω : Om) : hist ω 1 = ([ω.1 0], []) := by simp [hist, ext, lenL, lenR]

lemma hist_fst_ne_nil (ω : Om) {t : ℕ} (ht : 1 ≤ t) : (hist ω t).1 ≠ [] := by
  have := (hist_mono ω ht).1
  rw [hist_one] at this
  intro h; rw [h] at this; simp at this

lemma seg0_fst_ne_nil_iff (ω : Om) : (seg0 ω).1 ≠ [] ↔ hitP ω := by
  constructor
  · intro h; by_contra hh
    apply h; unfold seg0; rw [tau1_eq_zero hh]; rfl
  · intro h; exact hist_fst_ne_nil ω (tau1_spec h).1

lemma seg0_transfer {ω ω' : Om} (h : hitP ω)
    (hL : ∀ k < (seg0 ω).1.length, ω'.1 k = ω.1 k)
    (hR : ∀ k < (seg0 ω).2.length, ω'.2 k = ω.2 k) : seg0 ω' = seg0 ω := by
  obtain ⟨h1, h2, h3⟩ := tau1_spec h
  have hloc := loc ω ω' (tau1 ω) hL hR
  have hz : ∀ s ≤ tau1 ω, Z1 s ω' = Z1 s ω := fun s hs => by unfold Z1; rw [hloc s hs]
  have ht : tau1 ω' = tau1 ω := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨h1, by rw [hz _ le_rfl]; exact h2⟩
    · refine le_csInf ⟨tau1 ω, h1, by rw [hz _ le_rfl]; exact h2⟩ fun s ⟨hs1, hs2⟩ => ?_
      by_contra hlt; push_neg at hlt
      exact h3 s hs1 hlt (by rw [← hz s hlt.le]; exact hs2)
  unfold seg0; rw [ht]; exact hloc _ le_rfl

lemma seg0_eq_iff (ω : Om) (h : Hist) (hne : h.1 ≠ []) :
    seg0 ω = h ↔ ω ∈ cyl h ∧ seg0 (pad h) = h := by
  constructor
  · intro he
    have hhit : hitP ω := (seg0_fst_ne_nil_iff ω).1 (by rw [he]; exact hne)
    have hp := hist_pre ω (tau1 ω)
    have hp' : h.1 = pre h.1.length ω.1 ∧ h.2 = pre h.2.length ω.2 := by
      rw [← he]; exact hp
    refine ⟨⟨hp'.1.symm, hp'.2.symm⟩, ?_⟩
    have hc := pad_mem_cyl h
    rw [← he] at hc ⊢
    exact seg0_transfer hhit (fun k hk => coord_of_pre (hc.1.trans hp.1) k hk)
      (fun k hk => coord_of_pre (hc.2.trans hp.2) k hk)
  · rintro ⟨hc, he⟩
    have hhit : hitP (pad h) := (seg0_fst_ne_nil_iff _).1 (by rw [he]; exact hne)
    have hc' := pad_mem_cyl h
    rw [← he]
    exact seg0_transfer hhit
      (fun k hk => by rw [he] at hk; exact coord_of_pre (hc.1.trans hc'.1.symm) k hk)
      (fun k hk => by rw [he] at hk; exact coord_of_pre (hc.2.trans hc'.2.symm) k hk)

lemma ms_hitP : MeasurableSet {ω : Om | hitP ω} := by
  have e : {ω : Om | hitP ω} = ⋃ n, {ω | 1 ≤ n ∧ Z1 n ω = 0} := by ext; simp [hitP]
  rw [e]
  refine MeasurableSet.iUnion fun n => ?_
  have hm : Measurable (Z1 n) := (adapt_Z1 n).mono (F1.le n) le_rfl
  have : {ω : Om | 1 ≤ n ∧ Z1 n ω = 0} = {_ω | 1 ≤ n} ∩ Z1 n ⁻¹' {0} := by ext; simp
  rw [this]; exact (MeasurableSet.const _).inter (hm (measurableSet_singleton 0))

lemma meas_seg0 : Measurable seg0 := by
  refine measurable_to_countable' fun h => ?_
  by_cases hne : h.1 ≠ []
  · have e : seg0 ⁻¹' {h} = cyl h ∩ {_ω | seg0 (pad h) = h} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_setOf_eq]; exact seg0_eq_iff ω h hne
    rw [e]; exact (ms_cyl h).inter (MeasurableSet.const _)
  · push_neg at hne
    have e : seg0 ⁻¹' {h} = {ω | ¬ hitP ω} ∩ {_ω | h = ([], [])} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · intro he
        have hh : ¬ hitP ω := fun hh => (seg0_fst_ne_nil_iff ω).2 hh (by rw [he]; exact hne)
        refine ⟨hh, ?_⟩
        rw [← he]; unfold seg0; rw [tau1_eq_zero hh]; rfl
      · rintro ⟨hh, rfl⟩; unfold seg0; rw [tau1_eq_zero hh]; rfl
    rw [e]; exact ms_hitP.compl.inter (MeasurableSet.const _)

/-- Shift past the first segment. -/
def shS (ω : Om) : Om := shiftAt (seg0 ω).1.length (seg0 ω).2.length ω

lemma meas_shS : Measurable shS := by
  have h1 : Measurable (fun q : Om × Hist => shiftAt q.2.1.length q.2.2.length q.1) :=
    measurable_from_prod_countable_left fun h => meas_shiftAt h.1.length h.2.length
  exact h1.comp (measurable_id.prodMk meas_seg0)

/-- The successive segments. -/
def segs : ℕ → Om → Hist
  | 0, ω => seg0 ω
  | k + 1, ω => segs k (shS ω)

lemma meas_segs : ∀ k, Measurable (segs k)
  | 0 => meas_seg0
  | k + 1 => (meas_segs k).comp meas_shS

lemma meas_decomp {μ : Measure Om} (f : Om → Hist) (hf : Measurable f) (S : Set Hist)
    {B : Set Om} (hB : MeasurableSet B) :
    μ (B ∩ f ⁻¹' S) = ∑' h : S, μ (B ∩ f ⁻¹' {(h : Hist)}) := by
  have e : B ∩ f ⁻¹' S = ⋃ h ∈ S, B ∩ f ⁻¹' {h} := by ext; simp
  rw [e, measure_biUnion (Set.to_countable S)]
  · intro h1 _ h2 _ hne
    exact Set.disjoint_left.2 fun x hx1 hx2 => hne (hx1.2.symm.trans hx2.2)
  · intro h _; exact hB.inter (hf (measurableSet_singleton h))

lemma one_step (hae : rho νL νR {ω | ¬ hitP ω} = 0) (S : Set Hist) {C : Set Om}
    (hC : MeasurableSet C) :
    rho νL νR (shS ⁻¹' C ∩ seg0 ⁻¹' S) = rho νL νR (seg0 ⁻¹' S) * rho νL νR C := by
  have key : ∀ h : Hist, rho νL νR (shS ⁻¹' C ∩ seg0 ⁻¹' {h}) =
      rho νL νR (Set.univ ∩ seg0 ⁻¹' {h}) * rho νL νR C := by
    intro h
    rw [Set.univ_inter]
    by_cases hne : h.1 ≠ []
    · by_cases hv : seg0 (pad h) = h
      · have e1 : seg0 ⁻¹' {h} = cyl h := by
          ext ω; simp [seg0_eq_iff ω h hne, hv]
        have e2 : shS ⁻¹' C ∩ seg0 ⁻¹' {h} = shiftAt h.1.length h.2.length ⁻¹' C ∩ cyl h := by
          rw [e1]; ext ω
          simp only [Set.mem_inter_iff, Set.mem_preimage]
          constructor
          · rintro ⟨h1, h2⟩
            have : seg0 ω = h := (seg0_eq_iff ω h hne).2 ⟨h2, hv⟩
            refine ⟨?_, h2⟩; unfold shS at h1; rwa [this] at h1
          · rintro ⟨h1, h2⟩
            have : seg0 ω = h := (seg0_eq_iff ω h hne).2 ⟨h2, hv⟩
            refine ⟨?_, h2⟩; unfold shS; rwa [this]
        rw [e2, e1, cyl_eq_preSet]
        have := congrArg (fun m => m C) (sm2 νL νR h.1.length h.2.length {h.1} {h.2})
        simp only [Measure.map_apply (meas_shiftAt _ _) hC,
          Measure.restrict_apply ((meas_shiftAt _ _) hC), Measure.smul_apply,
          smul_eq_mul] at this
        exact this
      · have e1 : seg0 ⁻¹' {h} = ∅ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false]
          intro he; exact hv ((seg0_eq_iff ω h hne).1 he).2
        rw [e1]; simp
    · push_neg at hne
      have hsub : seg0 ⁻¹' {h} ⊆ {ω | ¬ hitP ω} := by
        intro ω he hh
        exact (seg0_fst_ne_nil_iff ω).2 hh (by rw [show seg0 ω = h from he]; exact hne)
      rw [measure_mono_null hsub hae, measure_mono_null (Set.inter_subset_right.trans hsub) hae,
        zero_mul]
  have h1 := meas_decomp (μ := rho νL νR) seg0 meas_seg0 S (meas_shS hC)
  have h2 := meas_decomp (μ := rho νL νR) seg0 meas_seg0 S MeasurableSet.univ
  rw [Set.univ_inter] at h2
  rw [h1, h2, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun h => key h

lemma ms_segs_all (n : ℕ) (s : ℕ → Set Hist) :
    MeasurableSet {ω : Om | ∀ i < n, segs i ω ∈ s i} := by
  have : {ω : Om | ∀ i < n, segs i ω ∈ s i} = ⋂ i ∈ Finset.range n, segs i ⁻¹' s i := by
    ext; simp
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ => meas_segs i MeasurableSet.of_discrete

lemma core (hae : rho νL νR {ω | ¬ hitP ω} = 0) : ∀ (n : ℕ) (s : ℕ → Set Hist),
    rho νL νR {ω | ∀ i < n, segs i ω ∈ s i} =
      ∏ i ∈ Finset.range n, rho νL νR (seg0 ⁻¹' s i) := by
  intro n
  induction n with
  | zero => intro s; simp
  | succ n ih =>
    intro s
    have hset : {ω | ∀ i < n + 1, segs i ω ∈ s i} =
        shS ⁻¹' {ω' | ∀ i < n, segs i ω' ∈ s (i + 1)} ∩ seg0 ⁻¹' s 0 := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro h
        exact ⟨fun i hi => h (i + 1) (by omega), h 0 (by omega)⟩
      · rintro ⟨h, h0⟩ i hi
        rcases i with _ | i
        · exact h0
        · exact h i (by omega)
    rw [hset, one_step νL νR hae _ (ms_segs_all n _), ih, Finset.prod_range_succ', mul_comm]

lemma ident_segs (hae : rho νL νR {ω | ¬ hitP ω} = 0) (k : ℕ) (t : Set Hist) :
    rho νL νR (segs k ⁻¹' t) = rho νL νR (seg0 ⁻¹' t) := by
  have h := core νL νR hae (k + 1) (fun i => if i = k then t else Set.univ)
  have hset : {ω | ∀ i < k + 1, segs i ω ∈ (fun i => if i = k then t else Set.univ) i} =
      segs k ⁻¹' t := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · intro h; simpa using h k (by omega)
    · intro h i _
      split_ifs with hik
      · subst hik; exact h
      · trivial
  rw [hset] at h
  rw [h, Finset.prod_range_succ, Finset.prod_eq_one]
  · simp
  · intro i hi; simp at hi; simp [show i ≠ k by omega]

/-- **The segments are i.i.d.** -/
theorem segs_iid (hae : rho νL νR {ω | ¬ hitP ω} = 0) :
    iIndepFun segs (rho νL νR) ∧
      ∀ k, IdentDistrib (segs k) (segs 0) (rho νL νR) (rho νL νR) := by
  refine ⟨?_, fun k => ⟨(meas_segs k).aemeasurable, (meas_segs 0).aemeasurable, ?_⟩⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    obtain ⟨n, hn⟩ : ∃ n, ∀ i ∈ S, i < n :=
      ⟨S.sup id + 1, fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
    set s : ℕ → Set Hist := fun i => if i ∈ S then sets i else Set.univ with hs
    have hset : (⋂ i ∈ S, segs i ⁻¹' sets i) = {ω | ∀ i < n, segs i ω ∈ s i} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq, hs]
      constructor
      · intro h i _
        split_ifs with hiS
        · exact h i hiS
        · trivial
      · intro h i hiS; have := h i (hn i hiS); rwa [if_pos hiS] at this
    rw [hset, core νL νR hae n s]
    have hsub : S ⊆ Finset.range n := fun i hi => Finset.mem_range.2 (hn i hi)
    rw [← Finset.prod_subset hsub (fun i _ hiS => by simp [hs, hiS])]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [ident_segs νL νR hae i]
    simp only [hs, if_pos hi]
  · refine Measure.ext fun t ht => ?_
    rw [Measure.map_apply (meas_segs k) ht, Measure.map_apply (meas_segs 0) ht]
    exact ident_segs νL νR hae k t

/-! ### Concatenation of segments -/

/-- Concatenation of histories. -/
def happ (h h' : Hist) : Hist := (h.1 ++ h'.1, h.2 ++ h'.2)

/-- The history after `n` segments. -/
def Hc : ℕ → Om → Hist
  | 0, _ => ([], [])
  | n + 1, ω => happ (seg0 ω) (Hc n (shS ω))

lemma Hc_succ' : ∀ n ω, Hc (n + 1) ω = happ (Hc n ω) (segs n ω) := by
  intro n
  induction n with
  | zero => intro ω; simp [Hc, happ, segs]
  | succ n ih =>
    intro ω
    rw [Hc, ih (shS ω)]
    simp [Hc, happ, segs, List.append_assoc]

lemma Hc_pre : ∀ n ω, (Hc n ω).1 = pre (Hc n ω).1.length ω.1 ∧
    (Hc n ω).2 = pre (Hc n ω).2.length ω.2 := by
  intro n
  induction n with
  | zero => intro ω; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro ω
    have hs : (seg0 ω).1 = pre (seg0 ω).1.length ω.1 ∧
        (seg0 ω).2 = pre (seg0 ω).2.length ω.2 := hist_pre ω (tau1 ω)
    have ih' := ih (shS ω)
    simp only [Hc, happ, List.length_append]
    refine ⟨?_, ?_⟩
    · rw [pre_add]; exact congrArg₂ (· ++ ·) hs.1 ih'.1
    · rw [pre_add]; exact congrArg₂ (· ++ ·) hs.2 ih'.2

lemma Vh_happ (h h' : Hist) : Vh (happ h h') = Vh h + Vh h' := by
  simp [Vh, happ, lenL_append, lenR_append]; ring

lemma Vh_Hc : ∀ n ω, Vh (Hc n ω) = 0 := by
  intro n
  induction n with
  | zero => intro ω; rfl
  | succ n ih => intro ω; rw [Hc, Vh_happ, Vh_seg0, ih]; rfl

lemma meas_Hc : ∀ n, Measurable (Hc n)
  | 0 => measurable_const
  | n + 1 => (measurable_of_countable (Function.uncurry happ)).comp
      (meas_seg0.prodMk ((meas_Hc n).comp meas_shS))

/-! ### Wald-type identities for the first segment -/

/-- Additive functional of a list of blocks. -/
def SLf (φ : Reduced → ℕ) (u : List Reduced) : ℕ := (u.map φ).sum

lemma SLf_append (φ : Reduced → ℕ) (u u' : List Reduced) : SLf φ (u ++ u') = SLf φ u + SLf φ u' := by
  simp [SLf]
lemma SLf_hist_L (φ : Reduced → ℕ) (ω : Om) : ∀ T, SLf φ (hist ω T).1 =
    ∑ t ∈ Finset.range T, (if lenL (hist ω t).1 ≤ lenR (hist ω t).2
      then φ (ω.1 (hist ω t).1.length) else 0) := by
  intro T
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [Finset.sum_range_succ, ← ih, hist_succ]
    unfold ext; split_ifs <;> simp [SLf_append, SLf]

lemma SLf_hist_R (φ : Reduced → ℕ) (ω : Om) : ∀ T, SLf φ (hist ω T).2 =
    ∑ t ∈ Finset.range T, (if lenL (hist ω t).1 ≤ lenR (hist ω t).2
      then 0 else φ (ω.2 (hist ω t).2.length)) := by
  intro T
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [Finset.sum_range_succ, ← ih, hist_succ]
    unfold ext; split_ifs <;> simp [SLf_append, SLf]

lemma lt_tau_iff {ω : Om} (h : hitP ω) (t : ℕ) : t < tau1 ω ↔ ω ∈ surv Z1 t := by
  obtain ⟨h1, h2, h3⟩ := tau1_spec h
  constructor
  · intro ht j hj1 hjt hz; exact h3 j hj1 (by omega) hz
  · intro hs; by_contra hle; push_neg at hle
    exact hs _ h1 hle h2

lemma wald_gen (hae : ∀ᵐ ω ∂(rho νL νR), hitP ω) (inc : ℕ → Om → ℕ) (G : ℕ → Om → ℝ≥0∞)
    (hinc : ∀ t, Measurable (inc t))
    (hG : ∀ t, ∫⁻ ω in surv Z1 t, (inc t ω : ℝ≥0∞) ∂(rho νL νR) =
      ∫⁻ ω in surv Z1 t, G t ω ∂(rho νL νR)) :
    ∫⁻ ω, ((∑ t ∈ Finset.range (tau1 ω), inc t ω : ℕ) : ℝ≥0∞) ∂(rho νL νR) =
      ∑' t, ∫⁻ ω in surv Z1 t, G t ω ∂(rho νL νR) := by
  have hsm : ∀ t, MeasurableSet (surv Z1 t) := fun t => F1.le t _ (surv_meas Z1 adapt_Z1 t)
  have hae' : (fun ω => ((∑ t ∈ Finset.range (tau1 ω), inc t ω : ℕ) : ℝ≥0∞)) =ᵐ[rho νL νR]
      fun ω => ∑' t, (surv Z1 t).indicator (fun ω => (inc t ω : ℝ≥0∞)) ω := by
    filter_upwards [hae] with ω hω
    push_cast
    rw [tsum_eq_sum (s := Finset.range (tau1 ω))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Set.indicator_of_mem ((lt_tau_iff hω i).1 (Finset.mem_range.1 hi))]
    · intro i hi
      rw [Set.indicator_of_notMem]
      intro hm; exact hi (Finset.mem_range.2 ((lt_tau_iff hω i).2 hm))
  have hm : ∀ t, Measurable (fun ω => ((inc t ω : ℕ) : ℝ≥0∞)) :=
    fun t => (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (hinc t)
  rw [lintegral_congr_ae hae', lintegral_tsum fun t => ((hm t).indicator (hsm t)).aemeasurable]
  congr 1; funext t
  rw [lintegral_indicator (hsm t)]
  exact hG t

/-- **Wald (left)**: `E Σ_{x ∈ seg0.1} φ(x) = E_νL[φ] · E|seg0.1|`. -/
lemma wald_L (hae : ∀ᵐ ω ∂(rho νL νR), hitP ω) (φ : Reduced → ℕ) :
    ∫⁻ ω, (SLf φ (seg0 ω).1 : ℝ≥0∞) ∂(rho νL νR) =
      (∫⁻ x, (φ x : ℝ≥0∞) ∂νL) * ∫⁻ ω, ((seg0 ω).1.length : ℝ≥0∞) ∂(rho νL νR) := by
  have key : ∀ φ : Reduced → ℕ, ∫⁻ ω, (SLf φ (seg0 ω).1 : ℝ≥0∞) ∂(rho νL νR) =
      ∑' t, ∫⁻ ω in surv Z1 t, (if lenL (hist ω t).1 ≤ lenR (hist ω t).2 then
        ∫⁻ x, (φ x : ℝ≥0∞) ∂νL else 0) ∂(rho νL νR) := by
    intro φ
    have e : ∀ ω, SLf φ (seg0 ω).1 = ∑ t ∈ Finset.range (tau1 ω),
        (if lenL (hist ω t).1 ≤ lenR (hist ω t).2 then φ (ω.1 (hist ω t).1.length) else 0) :=
      fun ω => SLf_hist_L φ ω _
    simp_rw [e]
    refine wald_gen νL νR hae _ _ (fun t => ?_) (fun t => ?_)
    · exact (measurable_of_countable (fun q : Hist × Reduced =>
        if lenL q.1.1 ≤ lenR q.1.2 then φ q.2 else 0)).comp ((meas_hist t).prodMk (meas_coordL t))
    · have := fresh_L νL νR t (surv_meas Z1 adapt_Z1 t)
        (fun h x => ((if lenL h.1 ≤ lenR h.2 then φ x else 0 : ℕ) : ℝ≥0∞))
      rw [this]
      refine setLIntegral_congr_fun (F1.le t _ (surv_meas Z1 adapt_Z1 t)) fun ω _ => ?_
      split_ifs <;> simp
  rw [key φ]
  have h1 := key (fun _ => 1)
  have e1 : ∀ u : List Reduced, SLf (fun _ => 1) u = u.length := by
    intro u; induction u with
    | nil => rfl
    | cons a u ih => simp [SLf] at ih ⊢; omega
  simp only [e1, Nat.cast_one, lintegral_const, measure_univ, mul_one] at h1
  rw [h1, ← ENNReal.tsum_mul_left]
  congr 1; funext t
  have hmK : Measurable (fun ω : Om =>
      if lenL (hist ω t).1 ≤ lenR (hist ω t).2 then (1 : ℝ≥0∞) else 0) :=
    (measurable_of_countable (fun h : Hist =>
      if lenL h.1 ≤ lenR h.2 then (1 : ℝ≥0∞) else 0)).comp (meas_hist t)
  rw [← lintegral_const_mul _ hmK]
  congr 1; funext ω
  split_ifs <;> simp

/-- **Wald (right)**. -/
lemma wald_R (hae : ∀ᵐ ω ∂(rho νL νR), hitP ω) (φ : Reduced → ℕ) :
    ∫⁻ ω, (SLf φ (seg0 ω).2 : ℝ≥0∞) ∂(rho νL νR) =
      (∫⁻ y, (φ y : ℝ≥0∞) ∂νR) * ∫⁻ ω, ((seg0 ω).2.length : ℝ≥0∞) ∂(rho νL νR) := by
  have key : ∀ φ : Reduced → ℕ, ∫⁻ ω, (SLf φ (seg0 ω).2 : ℝ≥0∞) ∂(rho νL νR) =
      ∑' t, ∫⁻ ω in surv Z1 t, (if lenL (hist ω t).1 ≤ lenR (hist ω t).2 then
        0 else ∫⁻ y, (φ y : ℝ≥0∞) ∂νR) ∂(rho νL νR) := by
    intro φ
    have e : ∀ ω, SLf φ (seg0 ω).2 = ∑ t ∈ Finset.range (tau1 ω),
        (if lenL (hist ω t).1 ≤ lenR (hist ω t).2 then 0 else φ (ω.2 (hist ω t).2.length)) :=
      fun ω => SLf_hist_R φ ω _
    simp_rw [e]
    refine wald_gen νL νR hae _ _ (fun t => ?_) (fun t => ?_)
    · exact (measurable_of_countable (fun q : Hist × Reduced =>
        if lenL q.1.1 ≤ lenR q.1.2 then 0 else φ q.2)).comp ((meas_hist t).prodMk (meas_coordR t))
    · have := fresh_R νL νR t (surv_meas Z1 adapt_Z1 t)
        (fun h y => ((if lenL h.1 ≤ lenR h.2 then 0 else φ y : ℕ) : ℝ≥0∞))
      rw [this]
      refine setLIntegral_congr_fun (F1.le t _ (surv_meas Z1 adapt_Z1 t)) fun ω _ => ?_
      split_ifs <;> simp
  rw [key φ]
  have h1 := key (fun _ => 1)
  have e1 : ∀ u : List Reduced, SLf (fun _ => 1) u = u.length := by
    intro u; induction u with
    | nil => rfl
    | cons a u ih => simp [SLf] at ih ⊢; omega
  simp only [e1, Nat.cast_one, lintegral_const, measure_univ, mul_one] at h1
  rw [h1, ← ENNReal.tsum_mul_left]
  congr 1; funext t
  have hmK : Measurable (fun ω : Om =>
      if lenL (hist ω t).1 ≤ lenR (hist ω t).2 then (0 : ℝ≥0∞) else 1) :=
    (measurable_of_countable (fun h : Hist =>
      if lenL h.1 ≤ lenR h.2 then (0 : ℝ≥0∞) else 1)).comp (meas_hist t)
  rw [← lintegral_const_mul _ hmK]
  congr 1; funext ω
  split_ifs <;> simp

end measure

/-! ## Deterministic word lemmas (P4.1, P4.2) -/

lemma reduce_app (x y : List Sym) : reduce (x ++ y) = y.foldl Reduced.step (reduce x) := by
  simp [reduce, List.foldl_append]

lemma reduce_burgers (B : List Burger) : reduce (B.map Sym.burger) = ⟨[], B⟩ := by
  have := Frac.foldl_burgers B Reduced.empty
  simpa [reduce, Reduced.empty] using this

lemma reduce_BO (B : List Burger) (O : List Demand) :
    reduce (B.map Sym.burger ++ O.map Demand.toSym) = O.foldl Reduced.fill ⟨[], B⟩ := by
  rw [reduce_app, reduce_burgers, Frac.foldl_toSym]

lemma reduce_congr {u v : List Sym} (h : toG u = toG v) : reduce u = reduce v :=
  toG_toWord_inj (by rw [toG_reduce, toG_reduce, h])

/-- The invariant of P4.1. -/
def Inv (r : Reduced) : Prop :=
  r.orders = [] ∨ r.burgers = [] ∨ ∃ b, (∀ o ∈ r.orders, o = Demand.ord b) ∧ b ∉ r.burgers

lemma burger_two (b b' : Burger) (hbb : b ≠ b') (l : List Burger) (h1 : b ∉ l) (h2 : b' ∉ l) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons y l => exfalso; cases y <;> cases b <;> cases b' <;> simp_all

lemma inv_fill (r : Reduced) (o : Demand) (h : Inv r) : Inv (r.fill o) := by
  rcases fill_cases r o with ⟨hf, hy⟩ | ⟨y, l1, l2, hb, hf, -, -⟩
  · rw [hf]
    rcases o with b' | _
    · have hb' : b' ∉ r.burgers := fun hm => by
        have := hy _ hm; simp [Demand.fills] at this
      rcases h with h | h | ⟨b, hb, hnb⟩
      · right; right; refine ⟨b', fun o ho => ?_, hb'⟩
        simp only [h, List.nil_append, List.mem_singleton] at ho; exact ho
      · right; left; exact h
      · by_cases hbb : b' = b
        · subst hbb; right; right; refine ⟨b', fun o ho => ?_, hb'⟩
          simp only [List.mem_append, List.mem_singleton] at ho
          rcases ho with ho | ho
          · exact hb o ho
          · exact ho
        · right; left; exact burger_two b' b hbb _ hb' hnb
    · right; left
      rw [List.eq_nil_iff_forall_not_mem]; intro y hy'
      have := hy y hy'; simp [Demand.fills] at this
  · rw [hf]
    rcases h with h | h | ⟨b, hb', hnb⟩
    · left; exact h
    · exfalso; rw [hb] at h; simp at h
    · right; right; refine ⟨b, hb', ?_⟩
      rw [hb] at hnb; simp only [List.mem_append, List.mem_cons, not_or] at hnb ⊢; tauto

lemma inv_fold : ∀ (O : List Demand) (r : Reduced), Inv r → Inv (O.foldl Reduced.fill r) := by
  intro O
  induction O with
  | nil => intro r h; exact h
  | cons o O ih => intro r h; exact ih _ (inv_fill r o h)

lemma cntW_burgers (B : List Burger) : cntW (B.map Sym.burger) = B.length := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    rw [List.map_cons, show Sym.burger b :: B.map Sym.burger = [Sym.burger b] ++ B.map Sym.burger
      from rfl, cntW_app, ih]
    simp [cntW, Sym.cnt]; ring

lemma cntW_orders (O : List Demand) : cntW (O.map Demand.toSym) = -(O.length : ℤ) := by
  induction O with
  | nil => rfl
  | cons o O ih =>
    rw [List.map_cons, show o.toSym :: O.map Demand.toSym = [o.toSym] ++ O.map Demand.toSym
      from rfl, cntW_app, ih]
    have : cntW [o.toSym] = -1 := by cases o <;> rfl
    rw [this, List.length_cons]; push_cast; ring

lemma reduced_eq_rep (r : Reduced) (o : Demand) (b' : Burger) (n m : ℕ)
    (ho : ∀ x ∈ r.orders, x = o) (hol : r.orders.length = n)
    (hb : ∀ y ∈ r.burgers, y = b') (hbl : r.burgers.length = m) :
    r = ⟨List.replicate n o, List.replicate m b'⟩ := by
  obtain ⟨os, bs⟩ := r
  simp only at ho hol hb hbl
  rw [List.eq_replicate_iff.2 ⟨hol, ho⟩, List.eq_replicate_iff.2 ⟨hbl, hb⟩]

lemma swap_of_ne {b y : Burger} (h : y ≠ b) : y = b.swap := by
  cases b <;> cases y <;> simp_all [Burger.swap]

/-- **P4.1 (reduced form at a matchup).** -/
theorem matchup_form (B : List Burger) (O : List Demand) (hlen : B.length = O.length) :
    ∃ b : Burger, ∃ s : ℕ, reduce (B.map Sym.burger ++ O.map Demand.toSym) =
      ⟨List.replicate s (Demand.ord b), List.replicate s b.swap⟩ := by
  set r := reduce (B.map Sym.burger ++ O.map Demand.toSym) with hr
  have hinv : Inv r := by rw [hr, reduce_BO]; exact inv_fold O _ (Or.inl rfl)
  have hcnt : r.burgers.length = r.orders.length := by
    have h1 := Var.cnt_toWord r
    have h2 : cntW r.toWord = cntW (B.map Sym.burger ++ O.map Demand.toSym) := Var.cntW_reduce _
    rw [cntW_app, cntW_burgers, cntW_orders, hlen] at h2
    omega
  rcases hinv with h | h | ⟨b, hb, hnb⟩
  · refine ⟨Burger.C, 0, reduced_eq_rep r _ _ 0 0 (by simp [h]) (by simp [h])
      (fun y hy => ?_) (by rw [hcnt, h]; rfl)⟩
    rw [h] at hcnt; rw [List.length_eq_zero_iff.1 hcnt] at hy; simp at hy
  · refine ⟨Burger.C, 0, reduced_eq_rep r _ _ 0 0 (fun x hx => ?_) (by rw [← hcnt, h]; rfl)
      (by simp [h]) (by simp [h])⟩
    rw [h] at hcnt; rw [List.length_eq_zero_iff.1 hcnt.symm] at hx; simp at hx
  · refine ⟨b, r.orders.length, reduced_eq_rep r _ _ _ _ hb rfl (fun y hy => ?_) hcnt⟩
    exact swap_of_ne (fun e => hnb (e ▸ hy))

lemma extractLast_rep (P : Burger → Bool) (y : Burger) (hy : P y = true) :
    ∀ m : ℕ, extractLast P (List.replicate (m + 1) y) = some (y, List.replicate m y) := by
  intro m
  induction m with
  | zero => simp [extractLast, hy]
  | succ m ih =>
    rw [List.replicate_succ, extractLast, ih]
    rfl

lemma count_swap_len (b : Burger) (l : List Burger) : l.count b + l.count b.swap = l.length := by
  have := Frac.len_burgers l; cases b <;> simp only [Burger.swap] <;> omega

lemma swap_ne (b : Burger) : b.swap ≠ b := by cases b <;> simp [Burger.swap]

/-- Orders acting on a one-type stack. -/
lemma stepB (b : Burger) : ∀ (O : List Demand) (os₀ : List Demand) (m : ℕ), O.length ≤ m →
    (O.foldl Reduced.fill ⟨os₀, List.replicate m b.swap⟩).orders.length =
        os₀.length + O.count (Demand.ord b) ∧
      (O.foldl Reduced.fill ⟨os₀, List.replicate m b.swap⟩).burgers =
        List.replicate (m - (O.length - O.count (Demand.ord b))) b.swap := by
  intro O
  induction O with
  | nil => intro os₀ m _; simp
  | cons o O ih =>
    intro os₀ m hm
    simp only [List.length_cons] at hm
    rw [List.foldl_cons]
    have hcO := List.count_le_length (a := Demand.ord b) (l := O)
    by_cases hob : o = Demand.ord b
    · subst hob
      have hf : (⟨os₀, List.replicate m b.swap⟩ : Reduced).fill (Demand.ord b) =
          ⟨os₀ ++ [Demand.ord b], List.replicate m b.swap⟩ := by
        unfold Reduced.fill
        rw [extractLast_eq_none]
        intro y hy
        rw [List.eq_of_mem_replicate hy]
        simp [Demand.fills, (swap_ne b).symm]
      rw [hf]
      obtain ⟨h1, h2⟩ := ih (os₀ ++ [Demand.ord b]) m (by omega)
      refine ⟨by rw [h1]; simp; try omega, by rw [h2]; congr 1; simp; try omega⟩
    · have hfills : o.fills b.swap = true := by
        rcases o with b' | _
        · have : b' ≠ b := fun e => hob (by rw [e])
          rw [swap_of_ne this]; simp [Demand.fills]
        · rfl
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hf : (⟨os₀, List.replicate (m' + 1) b.swap⟩ : Reduced).fill o =
          ⟨os₀, List.replicate m' b.swap⟩ := by
        unfold Reduced.fill
        rw [extractLast_rep _ _ hfills m']
      rw [hf]
      obtain ⟨h1, h2⟩ := ih os₀ m' (by omega)
      have hc : (o :: O).count (Demand.ord b) = O.count (Demand.ord b) := by
        simp [List.count_cons, hob]
      refine ⟨by rw [h1, hc], by rw [h2, hc]; congr 1; simp; omega⟩

/-- The `c^s`-part acting on the new burgers. -/
lemma stepA (b : Burger) (B : List Burger) (s : ℕ) (hs : B.count b ≤ s) :
    (List.replicate s (Demand.ord b)).foldl Reduced.fill ⟨[], B⟩ =
      ⟨List.replicate (s - B.count b) (Demand.ord b), List.replicate (B.count b.swap) b.swap⟩ := by
  set r := (List.replicate s (Demand.ord b)).foldl Reduced.fill ⟨[], B⟩ with hr
  have hnf : Demand.flex ∉ List.replicate s (Demand.ord b) := by simp
  obtain ⟨h1, h2⟩ := Frac.count_fill_ord b _ hnf ⟨[], B⟩
  obtain ⟨h3, h4⟩ := Frac.count_fill_ord b.swap _ hnf ⟨[], B⟩
  simp only [List.count_nil, zero_add, List.count_replicate, beq_self_eq_true, if_true] at h1 h2
  have hsw : (Demand.ord b == Demand.ord b.swap) = false := by
    simp [(swap_ne b).symm]
  simp only [List.count_replicate, hsw, List.count_nil] at h3 h4
  rw [← hr] at h1 h2 h3 h4
  have hcnt : (r.burgers.length : ℤ) - r.orders.length = (B.length : ℤ) - s := by
    have e1 := Var.cnt_toWord r
    have e2 : cntW r.toWord = cntW (B.map Sym.burger ++
        (List.replicate s (Demand.ord b)).map Demand.toSym) := by
      rw [hr, ← reduce_BO]; exact Var.cntW_reduce _
    rw [cntW_app, cntW_burgers, cntW_orders, List.length_replicate] at e2
    omega
  have hbl : r.burgers.length = B.count b.swap := by
    have := count_swap_len b r.burgers; simp at h2 h4; omega
  have hol : r.orders.length = s - B.count b := by
    have := count_swap_len b B; omega
  refine reduced_eq_rep r _ _ _ _ (fun x hx => ?_) hol (fun y hy => ?_) hbl
  · have hc : r.orders.count (Demand.ord b) = r.orders.length := by rw [h1, hol]
    exact (List.count_eq_length.1 hc x hx).symm
  · apply swap_of_ne
    intro e; subst e
    have : 0 < r.burgers.count y := List.count_pos_iff.2 hy
    omega

/-- The reduced word after a segment whose sides are short (`|O| ≤ #swap b + s`). -/
lemma mid_formula (b : Burger) (s : ℕ) (B : List Burger) (O : List Demand) (hB : B.count b ≤ s) :
    reduce (B.map Sym.burger ++
        (⟨List.replicate s (Demand.ord b), List.replicate s b.swap⟩ : Reduced).toWord ++
        O.map Demand.toSym) =
      O.foldl Reduced.fill ⟨List.replicate (s - B.count b) (Demand.ord b),
        List.replicate (B.count b.swap + s) b.swap⟩ := by
  unfold Reduced.toWord
  simp only
  rw [show B.map Sym.burger ++ ((List.replicate s (Demand.ord b)).map Demand.toSym ++
      (List.replicate s b.swap).map Sym.burger) ++ O.map Demand.toSym =
      (B.map Sym.burger ++ (List.replicate s (Demand.ord b)).map Demand.toSym) ++
      ((List.replicate s b.swap).map Sym.burger ++ O.map Demand.toSym) by simp,
    reduce_app, List.foldl_append, reduce_BO, stepA b B s hB, Frac.foldl_burgers,
    Frac.foldl_toSym, ← List.replicate_add]

lemma nb_len (w : List Sym) : (reduce w).orders.length ≤ (w.filter (fun x => !x.isBurger)).length := by
  induction w using List.reverseRecOn with
  | nil => simp [reduce, Reduced.empty]
  | append_singleton w x ih =>
    rw [reduce_snoc, List.filter_append, List.length_append]
    cases x with
    | burger b =>
      have : (List.filter (fun x => !x.isBurger) [Sym.burger b]).length = 0 := rfl
      rw [this]; exact ih
    | order b =>
      have : (List.filter (fun x => !x.isBurger) [Sym.order b]).length = 1 := rfl
      rw [this]
      show (Reduced.fill _ _).orders.length ≤ _
      rcases fill_cases (reduce w) (.ord b) with ⟨hf, -⟩ | ⟨y, l1, l2, -, hf, -, -⟩ <;>
        rw [hf] <;> simp <;> omega
    | flex =>
      have : (List.filter (fun x => !x.isBurger) [Sym.flex]).length = 1 := rfl
      rw [this]
      show (Reduced.fill _ _).orders.length ≤ _
      rcases fill_cases (reduce w) .flex with ⟨hf, -⟩ | ⟨y, l1, l2, -, hf, -, -⟩ <;>
        rw [hf] <;> simp <;> omega

lemma b_len (w : List Sym) : (reduce w).burgers.length ≤ (w.filter (fun x => x.isBurger)).length := by
  induction w using List.reverseRecOn with
  | nil => simp [reduce, Reduced.empty]
  | append_singleton w x ih =>
    rw [reduce_snoc, List.filter_append, List.length_append]
    cases x with
    | burger b =>
      have : (List.filter (fun x => x.isBurger) [Sym.burger b]).length = 1 := rfl
      rw [this]
      show ((reduce w).burgers ++ [b]).length ≤ _
      simp; exact ih
    | order b =>
      have : (List.filter (fun x => x.isBurger) [Sym.order b]).length = 0 := rfl
      rw [this]
      show (Reduced.fill _ _).burgers.length ≤ _
      rcases fill_cases (reduce w) (.ord b) with ⟨hf, -⟩ | ⟨y, l1, l2, hb, hf, -, -⟩ <;> rw [hf]
      · exact ih
      · rw [hb] at ih; simp at ih ⊢; omega
    | flex =>
      have : (List.filter (fun x => x.isBurger) [Sym.flex]).length = 0 := rfl
      rw [this]
      show (Reduced.fill _ _).burgers.length ≤ _
      rcases fill_cases (reduce w) .flex with ⟨hf, -⟩ | ⟨y, l1, l2, hb, hf, -, -⟩ <;> rw [hf]
      · exact ih
      · rw [hb] at ih; simp at ih ⊢; omega

lemma filt_burgers_nb (B : List Burger) :
    ((B.map Sym.burger).filter (fun x => !x.isBurger)).length = 0 := by
  induction B with
  | nil => rfl
  | cons b B ih => simpa [Sym.isBurger] using ih

lemma filt_orders_nb (O : List Demand) :
    ((O.map Demand.toSym).filter (fun x => !x.isBurger)).length = O.length := by
  induction O with
  | nil => rfl
  | cons o O ih => cases o <;> simpa [Sym.isBurger, Demand.toSym] using ih

lemma filt_burgers_b (B : List Burger) :
    ((B.map Sym.burger).filter (fun x => x.isBurger)).length = B.length := by
  induction B with
  | nil => rfl
  | cons b B ih => simpa [Sym.isBurger] using ih

lemma filt_orders_b (O : List Demand) :
    ((O.map Demand.toSym).filter (fun x => x.isBurger)).length = 0 := by
  induction O with
  | nil => rfl
  | cons o O ih => cases o <;> simpa [Sym.isBurger, Demand.toSym] using ih

lemma filt_toWord_nb (r : Reduced) :
    (r.toWord.filter (fun x => !x.isBurger)).length = r.orders.length := by
  unfold Reduced.toWord
  rw [List.filter_append, List.length_append, filt_orders_nb, filt_burgers_nb, add_zero]

/-- **P4.2 (update bound).** -/
theorem update_bound (b : Burger) (s : ℕ) (B : List Burger) (O : List Demand)
    (hlen : B.length = O.length) :
    (reduce (B.map Sym.burger ++
        (⟨List.replicate s (Demand.ord b), List.replicate s b.swap⟩ : Reduced).toWord ++
        O.map Demand.toSym)).orders.length + B.count b ≤
      s + O.count (Demand.ord b) + 2 * (if s < B.length then B.length else 0) := by
  split_ifs with hs
  · have h1 := nb_len (B.map Sym.burger ++
        (⟨List.replicate s (Demand.ord b), List.replicate s b.swap⟩ : Reduced).toWord ++
        O.map Demand.toSym)
    simp only [List.filter_append, List.length_append, filt_burgers_nb, filt_orders_nb,
      filt_toWord_nb, List.length_replicate] at h1
    have h2 := List.count_le_length (a := b) (l := B)
    omega
  · have hB : B.count b ≤ s := le_trans (List.count_le_length) (by omega)
    rw [mid_formula b s B O hB]
    have := (stepB b O (List.replicate (s - B.count b) (Demand.ord b))
      (B.count b.swap + s) (by omega)).1
    rw [this, List.length_replicate]
    omega

/-- The hitting witness: the segment `(b^s, (swap b)-orders^s)` empties `⟨(ord b)^s, (swap b)^s⟩`. -/
theorem witness_empty (b : Burger) (s : ℕ) :
    reduce ((List.replicate s b).map Sym.burger ++
        (⟨List.replicate s (Demand.ord b), List.replicate s b.swap⟩ : Reduced).toWord ++
        (List.replicate s (Demand.ord b.swap)).map Demand.toSym) = Reduced.empty := by
  rw [mid_formula b s _ _ (by simp)]
  have hc : (List.replicate s b).count b = s := by simp
  have hc' : (List.replicate s b).count b.swap = 0 :=
    List.count_eq_zero.2 (by simp [List.mem_replicate, swap_ne b])
  have hco : (List.replicate s (Demand.ord b.swap)).count (Demand.ord b) = 0 :=
    List.count_eq_zero.2 (by simp [List.mem_replicate, (swap_ne b).symm])
  obtain ⟨h1, h2⟩ := stepB b (List.replicate s (Demand.ord b.swap))
    (List.replicate (s - (List.replicate s b).count b) (Demand.ord b))
    ((List.replicate s b).count b.swap + s) (by simp [hc'])
  have key : ∀ r : Reduced, r.orders.length = 0 → r.burgers = [] → r = Reduced.empty := by
    intro r e1 e2; obtain ⟨os, bs⟩ := r
    simp only at e1 e2; rw [List.length_eq_zero_iff.1 e1, e2]; rfl
  refine key _ ?_ ?_
  · rw [h1, hc, hco]; simp
  · rw [h2, hc', hco]; simp

/-- At `p = 1`: with only `F` orders a matchup word is empty. -/
theorem flex_only_empty (B : List Burger) (O : List Demand) (hlen : B.length = O.length)
    (hO : ∀ o ∈ O, o = Demand.flex) :
    reduce (B.map Sym.burger ++ O.map Demand.toSym) = Reduced.empty := by
  obtain ⟨b, s, he⟩ := matchup_form B O hlen
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [he]; rfl
  · exfalso
    have hm : Demand.ord b ∈ (reduce (B.map Sym.burger ++ O.map Demand.toSym)).orders := by
      rw [he]; exact List.mem_replicate.2 ⟨hs.ne', rfl⟩
    have := orders_subset _ _ hm
    simp only [List.mem_append, List.mem_map] at this
    rcases this with ⟨y, -, hy⟩ | ⟨o, ho, hoe⟩
    · simp [Demand.toSym] at hy
    · have := hO o ho; subst this; simp [Demand.toSym] at hoe

/-! ### Words of histories -/

/-- The burger word `X(-O_i, 0)` of the left blocks (later blocks further left). -/
def Lw (h : Hist) : List Burger := (h.1.reverse.map Reduced.burgers).flatten

/-- The order word `X(1, B_j)` of the right blocks. -/
def Rw (h : Hist) : List Demand := (h.2.map Reduced.orders).flatten

/-- The reduced word `X(-O_i, B_j)`. -/
def Rd (h : Hist) : Reduced := reduce ((Lw h).map Sym.burger ++ (Rw h).map Demand.toSym)

lemma Lw_len (h : Hist) : (Lw h).length = lenL h.1 := by
  simp [Lw, lenL, List.length_flatten, List.map_reverse, List.sum_reverse, Function.comp_def]

lemma Rw_len (h : Hist) : (Rw h).length = lenR h.2 := by
  simp [Rw, lenR, List.length_flatten, Function.comp_def]

lemma Lw_count (h : Hist) (b : Burger) :
    (Lw h).count b = SLf (fun x => x.burgers.count b) h.1 := by
  simp [Lw, SLf, List.count_flatten, List.map_reverse, List.sum_reverse, Function.comp_def]

lemma Rw_count (h : Hist) (o : Demand) :
    (Rw h).count o = SLf (fun y => y.orders.count o) h.2 := by
  simp [Rw, SLf, List.count_flatten, Function.comp_def]

lemma Rd_happ (h h' : Hist) : Rd (happ h h') =
    reduce ((Lw h').map Sym.burger ++ (Rd h).toWord ++ (Rw h').map Demand.toSym) := by
  unfold Rd
  apply reduce_congr
  simp only [Lw, Rw, happ, List.reverse_append, List.map_append, List.flatten_append,
    toG_append, toG_reduce, mul_assoc]

lemma Rd_form (h : Hist) (hV : Vh h = 0) :
    ∃ b : Burger, ∃ s : ℕ, Rd h = ⟨List.replicate s (Demand.ord b), List.replicate s b.swap⟩ :=
  matchup_form _ _ (by rw [Lw_len, Rw_len]; unfold Vh at hV; omega)

lemma Rd_burgers_le (h : Hist) : (Rd h).burgers.length ≤ lenL h.1 := by
  have := b_len ((Lw h).map Sym.burger ++ (Rw h).map Demand.toSym)
  simp only [List.filter_append, List.length_append, filt_burgers_b, filt_orders_b,
    add_zero, Lw_len] at this
  exact this

lemma Rd_orders_le (h : Hist) : (Rd h).orders.length ≤ lenR h.2 := by
  have := nb_len ((Lw h).map Sym.burger ++ (Rw h).map Demand.toSym)
  simp only [List.filter_append, List.length_append, filt_burgers_nb, filt_orders_nb,
    zero_add, Rw_len] at this
  exact this

/-! ## Stage 2: Foster–Lyapunov over the i.i.d. segments -/

section stage2

variable (νL νR : Measure Reduced) [IsProbabilityMeasure νL] [IsProbabilityMeasure νR]

/-- The Stage 2 Lyapunov function of a matchup history: `s` plus a penalty if there are fewer
than two left blocks or no burger. -/
def Zf (h : Hist) : ℕ := (Rd h).orders.length + (if h.1.length < 2 ∨ lenL h.1 = 0 then 1 else 0)

/-- Hypotheses on the block laws used in Stage 2. -/
structure Hyp2 : Prop where
  h1 : Hyp1 νL νR
  symL : ∫⁻ x, (x.burgers.count Burger.C : ℝ≥0∞) ∂νL = ∫⁻ x, (x.burgers.count Burger.H : ℝ≥0∞) ∂νL
  symR : ∫⁻ y, (y.orders.count (Demand.ord Burger.C) : ℝ≥0∞) ∂νR =
    ∫⁻ y, (y.orders.count (Demand.ord Burger.H) : ℝ≥0∞) ∂νR
  posC : 0 < νL {(⟨[], [Burger.C]⟩ : Reduced)}
  posF : 0 < νR {(⟨[Demand.flex], []⟩ : Reduced)}
  wit : (∀ b : Burger, ∀ s : ℕ, 1 ≤ s → 0 < νL {(⟨[], List.replicate s b⟩ : Reduced)} ∧
      0 < νR {(⟨List.replicate s (Demand.ord b.swap), []⟩ : Reduced)}) ∨
    νR {y : Reduced | ∃ o ∈ y.orders, o ≠ Demand.flex} = 0

lemma hae_hit (hyp : Hyp1 νL νR) : rho νL νR {ω | ¬ hitP ω} = 0 := by
  have := (stage1 νL νR hyp).1
  rw [ae_iff] at this
  simpa [hitP] using this

lemma ae_hit (hyp : Hyp1 νL νR) : ∀ᵐ ω ∂(rho νL νR), hitP ω := by
  rw [ae_iff]; exact hae_hit νL νR hyp

lemma ae_gen (hyp : Hyp1 νL νR) : ∀ᵐ ω ∂(rho νL νR), ∀ k, (segs k ω).1 ≠ [] := by
  rw [ae_all_iff]; intro k
  rw [ae_iff]
  have e : {ω | ¬ (segs k ω).1 ≠ []} = segs k ⁻¹' {h : Hist | h.1 = []} := by ext; simp
  rw [e, ident_segs νL νR (hae_hit νL νR hyp) k]
  refine measure_mono_null (t := {ω | ¬ hitP ω}) ?_ (hae_hit νL νR hyp)
  intro ω hω hh
  exact (seg0_fst_ne_nil_iff ω).2 hh hω

lemma Hc_fst_len (ω : Om) (hω : ∀ k, (segs k ω).1 ≠ []) : ∀ n, n ≤ (Hc n ω).1.length := by
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Hc_succ']
    simp only [happ, List.length_append]
    have := List.length_pos_iff.2 (hω n)
    omega

lemma seg0_len_le (ω : Om) : (seg0 ω).1.length + (seg0 ω).2.length = tau1 ω :=
  hist_length ω (tau1 ω)

lemma lenL_eq_lenR_seg0 (ω : Om) : lenL (seg0 ω).1 = lenR (seg0 ω).2 := by
  have := Vh_seg0 ω; unfold Vh at this; omega

/-- Two-block segments. -/
lemma seg0_two (x y : Reduced) (hxy : x.burgers.length = y.orders.length)
    (hpos : 1 ≤ x.burgers.length) :
    rho νL νR (seg0 ⁻¹' {([x], [y])}) = νL {x} * νR {y} := by
  have hne : ([x], [y]).1 ≠ [] := by simp
  have h1 : hist (pad ([x], [y])) 1 = ([x], []) := by
    rw [hist_one]; rfl
  have h2 : hist (pad ([x], [y])) 2 = ([x], [y]) := by
    rw [hist_succ, h1]; unfold ext
    rw [if_neg (show ¬ (lenL [x] ≤ lenR ([] : List Reduced)) by
      simp only [lenL_single, lenR_nil]; omega)]; rfl
  have hz1 : Z1 1 (pad ([x], [y])) ≠ 0 := by
    unfold Z1; rw [h1, Ne, Int.natAbs_eq_zero]
    simp only [Vh, lenL_single, lenR_nil]; push_cast; omega
  have hz2 : Z1 2 (pad ([x], [y])) = 0 := by
    unfold Z1; rw [h2, Int.natAbs_eq_zero]
    simp only [Vh, lenL_single, lenR_single]; push_cast; omega
  have hmem : 2 ∈ {n : ℕ | 1 ≤ n ∧ Z1 n (pad ([x], [y])) = 0} := ⟨by norm_num, hz2⟩
  have ht : tau1 (pad ([x], [y])) = 2 := by
    apply le_antisymm (Nat.sInf_le hmem)
    refine le_csInf ⟨2, hmem⟩ fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := hn
    by_contra hlt; push_neg at hlt
    obtain rfl : n = 1 := by omega
    exact hz1 hn2
  have hv : seg0 (pad ([x], [y])) = ([x], [y]) := by unfold seg0; rw [ht, h2]
  have e : seg0 ⁻¹' {([x], [y])} = cyl ([x], [y]) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, seg0_eq_iff ω _ hne, hv, and_true]
  rw [e, cyl_eq_preSet, preSet_eq, Measure.prod_prod]
  have hL := Frac.mm_pre_eq νL [x]
  have hR := Frac.mm_pre_eq νR [y]
  simp only [List.length_singleton, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one] at hL hR
  simp only [List.length_singleton, Set.mem_singleton_iff]
  rw [hL, hR]

/-! ### Moments of a segment -/

lemma Eg_fin (hyp : Hyp1 νL νR) :
    ∫⁻ ω, (lenL (seg0 ω).1 : ℝ≥0∞) ∂(rho νL νR) < ∞ := by
  have e := wald_L νL νR (ae_hit νL νR hyp) (fun x => x.burgers.length)
  have e2 : ∀ ω, SLf (fun x => x.burgers.length) (seg0 ω).1 = lenL (seg0 ω).1 := fun _ => rfl
  simp_rw [e2] at e
  rw [e]
  refine ENNReal.mul_lt_top hyp.finL ?_
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (stage1 νL νR hyp).2
  have := seg0_len_le ω
  exact Nat.cast_le.mpr (show (seg0 ω).1.length ≤ tau1 ω by omega)

/-- `2 E #b(W₁) = 2 E #(ord b)(W₂) + E #F(W₂)`. -/
lemma moment_rel (hyp : Hyp2 νL νR) (b : Burger) :
    2 * ∫⁻ ω, ((Lw (seg0 ω)).count b : ℝ≥0∞) ∂(rho νL νR) =
      2 * ∫⁻ ω, ((Rw (seg0 ω)).count (Demand.ord b) : ℝ≥0∞) ∂(rho νL νR) +
        ∫⁻ ω, ((Rw (seg0 ω)).count Demand.flex : ℝ≥0∞) ∂(rho νL νR) := by
  have hae := ae_hit νL νR hyp.h1
  set NL := ∫⁻ ω, ((seg0 ω).1.length : ℝ≥0∞) ∂(rho νL νR)
  set NR := ∫⁻ ω, ((seg0 ω).2.length : ℝ≥0∞) ∂(rho νL νR)
  have wL : ∀ b' : Burger, ∫⁻ ω, ((Lw (seg0 ω)).count b' : ℝ≥0∞) ∂(rho νL νR) =
      (∫⁻ x, (x.burgers.count b' : ℝ≥0∞) ∂νL) * NL := by
    intro b'
    simp_rw [Lw_count]
    exact wald_L νL νR hae (fun x => x.burgers.count b')
  have wR : ∀ o : Demand, ∫⁻ ω, ((Rw (seg0 ω)).count o : ℝ≥0∞) ∂(rho νL νR) =
      (∫⁻ y, (y.orders.count o : ℝ≥0∞) ∂νR) * NR := by
    intro o
    simp_rw [Rw_count]
    exact wald_R νL νR hae (fun y => y.orders.count o)
  have gL : ∫⁻ ω, (lenL (seg0 ω).1 : ℝ≥0∞) ∂(rho νL νR) =
      (∫⁻ x, (x.burgers.length : ℝ≥0∞) ∂νL) * NL := wald_L νL νR hae (fun x => x.burgers.length)
  have gR : ∫⁻ ω, (lenR (seg0 ω).2 : ℝ≥0∞) ∂(rho νL νR) =
      (∫⁻ y, (y.orders.length : ℝ≥0∞) ∂νR) * NR := wald_R νL νR hae (fun y => y.orders.length)
  have hLR : ∫⁻ ω, (lenL (seg0 ω).1 : ℝ≥0∞) ∂(rho νL νR) =
      ∫⁻ ω, (lenR (seg0 ω).2 : ℝ≥0∞) ∂(rho νL νR) := by
    congr 1; funext ω; rw [lenL_eq_lenR_seg0]
  have lenLsplit : ∫⁻ x, (x.burgers.length : ℝ≥0∞) ∂νL =
      2 * ∫⁻ x, (x.burgers.count Burger.C : ℝ≥0∞) ∂νL := by
    have : ∀ x : Reduced, (x.burgers.length : ℝ≥0∞) =
        (x.burgers.count Burger.C : ℝ≥0∞) + x.burgers.count Burger.H := by
      intro x; exact_mod_cast (Frac.len_burgers x.burgers).symm
    simp_rw [this]
    rw [lintegral_add_left (measurable_of_countable _), ← hyp.symL, two_mul]
  have lenRsplit : ∫⁻ y, (y.orders.length : ℝ≥0∞) ∂νR =
      2 * ∫⁻ y, (y.orders.count (Demand.ord Burger.C) : ℝ≥0∞) ∂νR +
        ∫⁻ y, (y.orders.count Demand.flex : ℝ≥0∞) ∂νR := by
    have : ∀ y : Reduced, (y.orders.length : ℝ≥0∞) =
        (y.orders.count (Demand.ord Burger.C) : ℝ≥0∞) + y.orders.count (Demand.ord Burger.H) +
          y.orders.count Demand.flex := by
      intro y; exact_mod_cast (Frac.len_orders y.orders).symm
    simp_rw [this]
    rw [lintegral_add_left (measurable_of_countable _), lintegral_add_left (measurable_of_countable _),
      ← hyp.symR, two_mul]
  have hbL : ∫⁻ x, (x.burgers.count b : ℝ≥0∞) ∂νL = ∫⁻ x, (x.burgers.count Burger.C : ℝ≥0∞) ∂νL := by
    cases b
    · rfl
    · exact hyp.symL.symm
  have hbR : ∫⁻ y, (y.orders.count (Demand.ord b) : ℝ≥0∞) ∂νR =
      ∫⁻ y, (y.orders.count (Demand.ord Burger.C) : ℝ≥0∞) ∂νR := by
    cases b
    · rfl
    · exact hyp.symR.symm
  rw [wL, wR, wR, hbL, hbR, ← mul_assoc, ← lenLsplit, ← gL, hLR, gR, lenRsplit, add_mul,
    mul_assoc]

lemma phi_pos (hyp : Hyp2 νL νR) :
    0 < ∫⁻ ω, ((Rw (seg0 ω)).count Demand.flex : ℝ≥0∞) ∂(rho νL νR) := by
  set w : Hist := ([⟨[], [Burger.C]⟩], [⟨[Demand.flex], []⟩])
  have hw : rho νL νR (seg0 ⁻¹' {w}) = νL {⟨[], [Burger.C]⟩} * νR {⟨[Demand.flex], []⟩} :=
    seg0_two νL νR _ _ rfl le_rfl
  have hpos : 0 < rho νL νR (seg0 ⁻¹' {w}) := by
    rw [hw]; exact ENNReal.mul_pos hyp.posC.ne' hyp.posF.ne'
  refine lt_of_lt_of_le hpos ?_
  rw [← lintegral_indicator_one (meas_seg0 (measurableSet_singleton w))]
  refine lintegral_mono fun ω => ?_
  simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply]
  split_ifs with h
  · rw [h]; simp [w, Rw]
  · exact zero_le

/-! ### The segment Markov identity -/

lemma seg_markov (hyp : Hyp1 νL νR) (n : ℕ) {A : Set Om}
    (hA : MeasurableSet[ltFiltration segs meas_segs n] A) (F : Hist → Hist → ℝ≥0∞) :
    ∫⁻ ω in A, F (Hc n ω) (segs n ω) ∂(rho νL νR) =
      ∫⁻ ω in A, (∫⁻ ω', F (Hc n ω) (seg0 ω') ∂(rho νL νR)) ∂(rho νL νR) := by
  classical
  obtain ⟨hind, hid⟩ := segs_iid νL νR (hae_hit νL νR hyp)
  have hadapt : ∀ n, Measurable[ltFiltration segs meas_segs n] (Hc n) :=
    Frac.adapted_rec (hZ := meas_segs) Hc ([], []) (fun _ => rfl) happ Hc_succ'
  have e := Frac.lint_indep hind hid n (fun ω => (decide (ω ∈ A), Hc n ω))
    ((Frac.meas_set_bool hA).prodMk (hadapt n)) (fun x z => if x.1 then F x.2 z else 0)
  have hAm : MeasurableSet A := (ltFiltration segs meas_segs).le n _ hA
  rw [← lintegral_indicator hAm, ← lintegral_indicator hAm]
  convert e using 2
  · funext ω
    by_cases hω : ω ∈ A
    · simp [Set.indicator_of_mem hω, hω]
    · simp [Set.indicator_of_notMem hω, hω]
  · funext ω
    by_cases hω : ω ∈ A
    · simp [Set.indicator_of_mem hω, hω]; rfl
    · simp [Set.indicator_of_notMem hω, hω]

/-! ### Pointwise kernel bounds -/

lemma not_bad_of (h seg : Hist) (h1 : 1 ≤ h.1.length) (hseg : seg.1 ≠ [])
    (hL : 1 ≤ lenL h.1) :
    ¬ ((happ h seg).1.length < 2 ∨ lenL (happ h seg).1 = 0) := by
  have := List.length_pos_iff.2 hseg
  simp only [happ, List.length_append, lenL_append, not_or]
  omega

lemma Zf_happ_le (h seg : Hist) :
    Zf (happ h seg) ≤ (Rd h).orders.length + lenR seg.2 + 1 := by
  unfold Zf
  rw [Rd_happ]
  have := nb_len ((Lw seg).map Sym.burger ++ (Rd h).toWord ++ (Rw seg).map Demand.toSym)
  simp only [List.filter_append, List.length_append, filt_burgers_nb, filt_orders_nb,
    filt_toWord_nb, zero_add, Rw_len] at this
  split_ifs <;> omega

/-- The drift inequality at a single matchup history. -/
lemma drift2 (hyp : Hyp1 νL νR) (h : Hist) (b : Burger) (s : ℕ)
    (hRd : Rd h = ⟨List.replicate s (Demand.ord b), List.replicate s b.swap⟩)
    (h1 : 1 ≤ h.1.length) (hs : 1 ≤ s) :
    ∫⁻ ω, (Zf (happ h (seg0 ω)) : ℝ≥0∞) ∂(rho νL νR) +
        ∫⁻ ω, ((Lw (seg0 ω)).count b : ℝ≥0∞) ∂(rho νL νR) ≤
      s + ∫⁻ ω, ((Rw (seg0 ω)).count (Demand.ord b) : ℝ≥0∞) ∂(rho νL νR) +
        2 * ∫⁻ ω, (if s < lenL (seg0 ω).1 then (lenL (seg0 ω).1 : ℝ≥0∞) else 0) ∂(rho νL νR) := by
  have mf : ∀ f : Hist → ℝ≥0∞, Measurable (fun ω => f (seg0 ω)) :=
    fun f => (measurable_of_countable f).comp meas_seg0
  have mt := mf fun g => if s < lenL g.1 then (lenL g.1 : ℝ≥0∞) else 0
  have mc := mf fun g => ((Rw g).count (Demand.ord b) : ℝ≥0∞)
  have mc' : Measurable fun ω => (s : ℝ≥0∞) + ((Rw (seg0 ω)).count (Demand.ord b) : ℝ≥0∞) :=
    measurable_const.add mc
  rw [← lintegral_add_left (mf fun g => (Zf (happ h g) : ℝ≥0∞))]
  refine le_trans (lintegral_mono_ae (g := fun ω => (s : ℝ≥0∞) +
    ((Rw (seg0 ω)).count (Demand.ord b) : ℝ≥0∞) +
      2 * (if s < lenL (seg0 ω).1 then (lenL (seg0 ω).1 : ℝ≥0∞) else 0)) ?_) (le_of_eq ?_)
  swap
  · rw [lintegral_add_left mc', lintegral_add_left measurable_const, lintegral_const, measure_univ,
      mul_one, lintegral_const_mul _ mt]
  have hsL : s ≤ lenL h.1 := by
    have := Rd_burgers_le h; rw [hRd] at this; simpa using this
  filter_upwards [ae_hit νL νR hyp] with ω hω
  have hseg : (seg0 ω).1 ≠ [] := (seg0_fst_ne_nil_iff ω).2 hω
  have hnb := not_bad_of h (seg0 ω) h1 hseg (by omega)
  have hlen : (Lw (seg0 ω)).length = (Rw (seg0 ω)).length := by
    rw [Lw_len, Rw_len, lenL_eq_lenR_seg0]
  have hub := update_bound b s (Lw (seg0 ω)) (Rw (seg0 ω)) hlen
  rw [← hRd, ← Rd_happ, Lw_len] at hub
  have hZ : Zf (happ h (seg0 ω)) = (Rd (happ h (seg0 ω))).orders.length := by
    unfold Zf; rw [if_neg hnb, add_zero]
  rw [hZ]
  have : ((Rd (happ h (seg0 ω))).orders.length + (Lw (seg0 ω)).count b : ℕ) ≤
      s + (Rw (seg0 ω)).count (Demand.ord b) +
        2 * (if s < lenL (seg0 ω).1 then lenL (seg0 ω).1 else 0) := hub
  split_ifs at this ⊢ <;> push_cast at this ⊢ <;> exact_mod_cast this

lemma drift_arith {G κ l φ T s : ℝ≥0∞} (hG : G + κ ≤ s + l + 2 * T) (hrel : 2 * κ = 2 * l + φ)
    (hl : l ≠ ∞) (hφ : φ ≠ ∞) (hT : 4 * T ≤ φ / 2) : G + φ / 2 / 2 ≤ s := by
  have h1 : 2 * G + 2 * κ ≤ 2 * s + 2 * l + 4 * T := by
    have : 2 * (G + κ) ≤ 2 * (s + l + 2 * T) := by gcongr
    calc 2 * G + 2 * κ = 2 * (G + κ) := by ring
      _ ≤ 2 * (s + l + 2 * T) := this
      _ = 2 * s + 2 * l + 4 * T := by ring
  rw [hrel] at h1
  have h2 : 2 * G + φ + 2 * l ≤ 2 * s + φ / 2 + 2 * l := by
    calc 2 * G + φ + 2 * l = 2 * G + (2 * l + φ) := by ring
      _ ≤ 2 * s + 2 * l + 4 * T := h1
      _ ≤ 2 * s + 2 * l + φ / 2 := by gcongr
      _ = 2 * s + φ / 2 + 2 * l := by ring
  have h2l : 2 * l ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hl
  have h3 := (ENNReal.add_le_add_iff_right h2l).1 h2
  have hφ2 : φ / 2 ≠ ∞ := ENNReal.div_ne_top hφ (by norm_num)
  have h4 : 2 * G + φ / 2 + φ / 2 ≤ 2 * s + φ / 2 := by
    rw [add_assoc, ENNReal.add_halves]; exact h3
  have h5 := (ENNReal.add_le_add_iff_right hφ2).1 h4
  have h6 : 2 * (G + φ / 2 / 2) ≤ 2 * s := by
    rw [mul_add, two_mul (φ / 2 / 2), ENNReal.add_halves]; exact h5
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h6

/-- The Stage 2 chain state. -/
def Z2 (n : ℕ) (ω : Om) : ℕ := Zf (Hc n ω)

/-- The first good matchup (in segments). -/
def nstar (ω : Om) : ℕ := sInf {n : ℕ | 1 ≤ n ∧ Z2 n ω = 0}

lemma ae_flexR (hw : νR {y : Reduced | ∃ o ∈ y.orders, o ≠ Demand.flex} = 0) :
    ∀ᵐ ω ∂(rho νL νR), ∀ k, ∀ o ∈ (ω.2 k).orders, o = Demand.flex := by
  rw [ae_all_iff]; intro k
  rw [ae_iff]
  have e : {ω : Om | ¬ ∀ o ∈ (ω.2 k).orders, o = Demand.flex} =
      (fun ω : Om => ω.2 k) ⁻¹' {y : Reduced | ∃ o ∈ y.orders, o ≠ Demand.flex} := by
    ext; simp
  rw [e, ← Measure.map_apply (f := fun ω : Om => ω.2 k)
    ((measurable_pi_apply k).comp measurable_snd) MeasurableSet.of_discrete, map_snd_k]
  exact hw

lemma Rd_Hc_empty (ω : Om) (hF : ∀ k, ∀ o ∈ (ω.2 k).orders, o = Demand.flex) (n : ℕ) :
    Rd (Hc n ω) = Reduced.empty := by
  unfold Rd
  apply flex_only_empty
  · rw [Lw_len, Rw_len]; have := Vh_Hc n ω; unfold Vh at this; omega
  · intro o ho
    simp only [Rw, List.mem_flatten, List.mem_map] at ho
    obtain ⟨_, ⟨y, hy, rfl⟩, ho⟩ := ho
    rw [(Hc_pre n ω).2] at hy
    simp only [pre, List.mem_map, List.mem_range] at hy
    obtain ⟨k, -, rfl⟩ := hy
    exact hF k o ho

set_option maxHeartbeats 1000000 in
/-- **Stage 2**: a.s. a good matchup, after `n*` segments with `E n* < ∞`. -/
theorem stage2 (hyp : Hyp2 νL νR) :
    (∀ᵐ ω ∂(rho νL νR), ∃ n, 1 ≤ n ∧ Z2 n ω = 0) ∧
      ∫⁻ ω, (nstar ω : ℝ≥0∞) ∂(rho νL νR) < ∞ := by
  obtain ⟨hind, hid⟩ := segs_iid νL νR (hae_hit νL νR hyp.h1)
  have hadaptH : ∀ n, Measurable[ltFiltration segs meas_segs n] (Hc n) :=
    Frac.adapted_rec (hZ := meas_segs) Hc ([], []) (fun _ => rfl) happ Hc_succ'
  have hadapt : ∀ n, Measurable[ltFiltration segs meas_segs n] (Z2 n) :=
    fun n => (measurable_of_countable Zf).comp (hadaptH n)
  have mf : ∀ f : Hist → ℝ≥0∞, Measurable (fun ω => f (seg0 ω)) :=
    fun f => (measurable_of_countable f).comp meas_seg0
  -- moments
  set Eg := ∫⁻ ω, (lenL (seg0 ω).1 : ℝ≥0∞) ∂(rho νL νR) with hEg
  have hEg := Eg_fin νL νR hyp.h1
  set φ := ∫⁻ ω, ((Rw (seg0 ω)).count Demand.flex : ℝ≥0∞) ∂(rho νL νR) with hφdef
  have hφ0 := phi_pos νL νR hyp
  have hφfin : φ ≠ ∞ := by
    refine ne_top_of_le_ne_top hEg.ne (lintegral_mono fun ω => ?_)
    rw [lenL_eq_lenR_seg0, ← Rw_len]; exact Nat.cast_le.mpr List.count_le_length
  have hlfin : ∀ b : Burger, ∫⁻ ω, ((Rw (seg0 ω)).count (Demand.ord b) : ℝ≥0∞) ∂(rho νL νR) ≠ ∞ :=
    fun b => ne_top_of_le_ne_top hEg.ne (lintegral_mono fun ω => by
      rw [lenL_eq_lenR_seg0, ← Rw_len]; exact Nat.cast_le.mpr List.count_le_length)
  -- the tail
  obtain ⟨C0, hC0⟩ := tail_small ((rho νL νR).map seg0) (fun g : Hist => lenL g.1)
    (by rw [lintegral_map (measurable_of_countable _) meas_seg0]; exact hEg)
    (ε := φ / 2 / 4) (ENNReal.div_pos (ENNReal.div_pos hφ0.ne' (by norm_num)).ne' (by norm_num))
  have hT : ∀ s, C0 ≤ s → 4 * ∫⁻ ω, (if s < lenL (seg0 ω).1 then (lenL (seg0 ω).1 : ℝ≥0∞)
      else 0) ∂(rho νL νR) ≤ φ / 2 := by
    intro s hs
    have := hC0 s hs
    rw [lintegral_map (measurable_of_countable _) meas_seg0] at this
    calc 4 * _ ≤ 4 * (φ / 2 / 4) := by gcongr
      _ = φ / 2 := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  set δ := φ / 2 / 2 with hδ
  have hδ0 : 0 < δ := ENNReal.div_pos (ENNReal.div_pos hφ0.ne' (by norm_num)).ne' (by norm_num)
  have hδfin : δ ≠ ∞ := ENNReal.div_ne_top (ENNReal.div_ne_top hφfin (by norm_num)) (by norm_num)
  -- a.s. facts
  have hgen := ae_gen νL νR hyp.h1
  have hHc1 : ∀ᵐ ω ∂(rho νL νR), ∀ n, 1 ≤ n → 1 ≤ (Hc n ω).1.length := by
    filter_upwards [hgen] with ω hω n hn
    exact le_trans hn (Hc_fst_len ω hω n)
  set C : ℕ := C0 + 2 with hCdef
  set bnd : ℝ := (C : ℝ) + Eg.toReal + 1 with hbnd
  refine foster_lyapunov segs meas_segs hind hid Z2 hadapt ?_ ?_ (C : ℝ) δ.toReal
    (by positivity) (ENNReal.toReal_pos hδ0.ne' hδfin) ?_ bnd ?_
  · -- h1
    have e : ∀ ω, Z2 1 ω = Zf (seg0 ω) := fun ω => by
      unfold Z2; rw [Hc_succ']; simp [Hc, happ, segs]
    simp_rw [e]
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_ ) (show ∫⁻ ω, ((lenL (seg0 ω).1 : ℝ≥0∞) + 1)
      ∂(rho νL νR) < ∞ by
        rw [lintegral_add_right _ measurable_const]; simp [hEg.ne, lt_top_iff_ne_top])
    have := Rd_orders_le (seg0 ω)
    rw [← lenL_eq_lenR_seg0] at this
    unfold Zf
    split_ifs <;> push_cast <;> exact_mod_cast (by omega)
  · -- h2
    intro k hk
    set w0 : Hist := ([⟨[], [Burger.C]⟩], [⟨[Demand.flex], []⟩]) with hw0
    have hw0p : rho νL νR (seg0 ⁻¹' {w0}) = νL {⟨[], [Burger.C]⟩} * νR {⟨[Demand.flex], []⟩} :=
      seg0_two νL νR _ _ rfl le_rfl
    set m0 := νL {(⟨[], [Burger.C]⟩ : Reduced)} * νR {(⟨[Demand.flex], []⟩ : Reduced)} with hm0
    have hm0pos : 0 < m0 := ENNReal.mul_pos hyp.posC.ne' hyp.posF.ne'
    set q : Burger → ℕ → ℝ≥0∞ := fun b s =>
      νL {(⟨[], List.replicate s b⟩ : Reduced)} * νR {(⟨List.replicate s (Demand.ord b.swap), []⟩ : Reduced)}
      with hq
    -- the general lower bound on the hitting kernel
    have hitK : ∀ h : Hist, Vh h = 0 → 1 ≤ h.1.length →
        (Rd h = Reduced.empty → m0 ≤ rho νL νR {ω' | Zf (happ h (seg0 ω')) = 0}) ∧
        (∀ b s, 1 ≤ s → Rd h = ⟨List.replicate s (Demand.ord b), List.replicate s b.swap⟩ →
          q b s ≤ rho νL νR {ω' | Zf (happ h (seg0 ω')) = 0}) := by
      intro h hV h1
      refine ⟨fun hR => ?_, fun b s hs hR => ?_⟩
      · rw [← hw0p]
        refine measure_mono fun ω' hω' => ?_
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω'
        simp only [Set.mem_setOf_eq, hω']
        have hL : 1 ≤ lenL (happ h w0).1 := by
          simp [happ, lenL_append, hw0, lenL]
        have hl2 : 2 ≤ (happ h w0).1.length := by simp [happ, hw0]; omega
        unfold Zf
        rw [Rd_happ, hR]
        rw [if_neg (by omega)]
        rfl
      · have hxy : (⟨[], List.replicate s b⟩ : Reduced).burgers.length =
            (⟨List.replicate s (Demand.ord b.swap), []⟩ : Reduced).orders.length := by simp
        rw [hq]; dsimp only
        rw [← seg0_two νL νR _ _ hxy (by simpa using hs)]
        refine measure_mono fun ω' hω' => ?_
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω'
        simp only [Set.mem_setOf_eq, hω']
        have hsL : s ≤ lenL h.1 := by
          have := Rd_burgers_le h; rw [hR] at this; simpa using this
        have hnb := not_bad_of h ([⟨[], List.replicate s b⟩], [⟨List.replicate s (Demand.ord b.swap), []⟩])
          h1 (by simp) (by omega)
        unfold Zf
        rw [if_neg hnb, Rd_happ, hR]
        have e1 : Lw ([⟨[], List.replicate s b⟩], [⟨List.replicate s (Demand.ord b.swap), []⟩]) =
            List.replicate s b := by simp [Lw]
        have e2 : Rw ([⟨[], List.replicate s b⟩], [⟨List.replicate s (Demand.ord b.swap), []⟩]) =
            List.replicate s (Demand.ord b.swap) := by simp [Rw]
        rw [e1, e2, witness_empty]; rfl
    have hkey : ∀ pk : ℝ≥0∞, (∀ n, 1 ≤ n → ∀ᵐ ω ∂(rho νL νR), Z2 n ω = k →
        pk ≤ rho νL νR {ω' | Zf (happ (Hc n ω) (seg0 ω')) = 0}) →
        ∀ n, 1 ≤ n → ∀ A : Set Om, MeasurableSet[ltFiltration segs meas_segs n] A →
          A ⊆ {ω | Z2 n ω = k} →
            pk * rho νL νR A ≤ rho νL νR (A ∩ {ω | Z2 (n + 1) ω = 0}) := by
      intro pk hpk n hn A hA hAk
      have hAm : MeasurableSet A := (ltFiltration segs meas_segs).le n _ hA
      have hD : MeasurableSet {ω | Z2 (n + 1) ω = 0} :=
        ((hadapt (n + 1)).mono ((ltFiltration segs meas_segs).le _) le_rfl)
          (MeasurableSet.of_discrete (s := {0}))
      have e1 : rho νL νR (A ∩ {ω | Z2 (n + 1) ω = 0}) =
          ∫⁻ ω in A, (if Zf (happ (Hc n ω) (segs n ω)) = 0 then (1 : ℝ≥0∞) else 0)
            ∂(rho νL νR) := by
        have eZ : ∀ ω, Z2 (n + 1) ω = Zf (happ (Hc n ω) (segs n ω)) := fun ω => by
          unfold Z2; rw [Hc_succ']
        rw [← lintegral_indicator hAm, ← lintegral_indicator_one (hAm.inter hD)]
        congr 1; funext ω
        by_cases hωA : ω ∈ A <;> by_cases hz : Zf (happ (Hc n ω) (segs n ω)) = 0 <;>
          simp [Set.indicator, hωA, hz, eZ]
      have hm := seg_markov νL νR hyp.h1 n hA
        (fun h g => if Zf (happ h g) = 0 then (1 : ℝ≥0∞) else 0)
      beta_reduce at hm
      rw [e1, hm, ← setLIntegral_const]
      have hmK : Measurable (fun ω => ∫⁻ ω', (if Zf (happ (Hc n ω) (seg0 ω')) = 0 then
          (1 : ℝ≥0∞) else 0) ∂(rho νL νR)) :=
        (measurable_of_countable (fun h : Hist => ∫⁻ ω',
          (if Zf (happ h (seg0 ω')) = 0 then (1 : ℝ≥0∞) else 0) ∂(rho νL νR))).comp
            ((hadaptH n).mono ((ltFiltration segs meas_segs).le n) le_rfl)
      refine setLIntegral_mono_ae hmK.aemeasurable ?_
      filter_upwards [hpk n hn] with ω hω hωA
      refine (hω (hAk hωA)).trans (le_of_eq ?_)
      have hS : MeasurableSet {ω' : Om | Zf (happ (Hc n ω) (seg0 ω')) = 0} :=
        meas_seg0 (MeasurableSet.of_discrete (s := {g : Hist | Zf (happ (Hc n ω) g) = 0}))
      rw [← lintegral_indicator_one hS]
      congr 1; funext ω'
      simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
    rcases hyp.wit with hpos | hF
    · set pk : ℝ≥0∞ := min m0 (min (min (q Burger.C k) (q Burger.H k))
        (if 2 ≤ k then min (q Burger.C (k - 1)) (q Burger.H (k - 1)) else 1)) with hpkdef
      have hqpos : ∀ b s, 1 ≤ s → 0 < q b s := fun b s hs =>
        ENNReal.mul_pos (hpos b s hs).1.ne' (hpos b s hs).2.ne'
      refine ⟨pk, ?_, hkey pk fun n hn => ?_⟩
      · refine lt_min hm0pos (lt_min (lt_min (hqpos _ _ hk) (hqpos _ _ hk)) ?_)
        split_ifs with h2
        · exact lt_min (hqpos _ _ (by omega)) (hqpos _ _ (by omega))
        · exact one_pos
      · filter_upwards [hHc1] with ω hω hzk
        have h1 := hω n hn
        obtain ⟨b, s, hR⟩ := Rd_form (Hc n ω) (Vh_Hc n ω)
        have hz : Zf (Hc n ω) = k := hzk
        rcases Nat.eq_zero_or_pos s with rfl | hs
        · have hR0 : Rd (Hc n ω) = Reduced.empty := by rw [hR]; rfl
          exact (min_le_left _ _).trans ((hitK _ (Vh_Hc n ω) h1).1 hR0)
        · have hsk : s = k ∨ (s = k - 1 ∧ 2 ≤ k) := by
            unfold Zf at hz; rw [hR] at hz; simp at hz; split_ifs at hz <;> omega
          refine le_trans ?_ ((hitK _ (Vh_Hc n ω) h1).2 b s hs hR)
          rcases hsk with rfl | ⟨rfl, h2⟩
          · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
            cases b
            · exact min_le_left _ _
            · exact min_le_right _ _
          · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
            rw [if_pos h2]
            cases b
            · exact min_le_left _ _
            · exact min_le_right _ _
    · have hFae := ae_flexR νL νR hF
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · obtain rfl : k = 1 := by omega
        refine ⟨m0, hm0pos, hkey m0 fun n hn => ?_⟩
        filter_upwards [hHc1, hFae] with ω hω hωF _
        exact (hitK _ (Vh_Hc n ω) (hω n hn)).1 (Rd_Hc_empty ω hωF n)
      · refine ⟨1, one_pos, fun n _ A _ hAk => ?_⟩
        have h0 : rho νL νR A = 0 := by
          refine measure_mono_null hAk ?_
          have hae : ∀ᵐ ω ∂(rho νL νR), ¬ (Z2 n ω = k) := by
            filter_upwards [hFae] with ω hω
            unfold Z2 Zf; rw [Rd_Hc_empty ω hω n]
            simp [Reduced.empty]; split_ifs <;> omega
          have := ae_iff.1 hae
          simpa using this
        rw [h0, mul_zero]; exact zero_le
  · -- h3
    intro n hn A hA hAC
    have hAm : MeasurableSet A := (ltFiltration segs meas_segs).le n _ hA
    have e1 : ∫⁻ ω in A, (Z2 (n + 1) ω : ℝ≥0∞) ∂(rho νL νR) =
        ∫⁻ ω in A, (Zf (happ (Hc n ω) (segs n ω)) : ℝ≥0∞) ∂(rho νL νR) := by
      congr 1; funext ω; simp only [Z2, Hc_succ']
    have hm := seg_markov νL νR hyp.h1 n hA (fun h g => (Zf (happ h g) : ℝ≥0∞))
    beta_reduce at hm
    rw [e1, hm, ENNReal.ofReal_toReal hδfin, ← setLIntegral_const,
      ← lintegral_add_right _ measurable_const]
    have hmK : Measurable (fun ω => ∫⁻ ω', (Zf (happ (Hc n ω) (seg0 ω')) : ℝ≥0∞) ∂(rho νL νR)) :=
      (measurable_of_countable (fun h : Hist =>
        ∫⁻ ω', (Zf (happ h (seg0 ω')) : ℝ≥0∞) ∂(rho νL νR))).comp
          ((hadaptH n).mono ((ltFiltration segs meas_segs).le n) le_rfl)
    have hZm : Measurable (fun ω => (Z2 n ω : ℝ≥0∞)) :=
      (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp
        ((hadapt n).mono ((ltFiltration segs meas_segs).le n) le_rfl)
    refine setLIntegral_mono_ae hZm.aemeasurable ?_
    filter_upwards [hHc1] with ω hω hωA
    have h1 := hω n hn
    obtain ⟨b, s, hR⟩ := Rd_form (Hc n ω) (Vh_Hc n ω)
    have hzC : C ≤ Zf (Hc n ω) := by
      have := hAC hωA; simp only [Set.mem_setOf_eq, Z2] at this; exact_mod_cast this
    have hsz : Zf (Hc n ω) ≤ s + 1 := by
      unfold Zf; rw [hR]; simp; split_ifs <;> omega
    have hs1 : 1 ≤ s := by omega
    have hsC : C0 ≤ s := by omega
    have hdr := drift2 νL νR hyp.h1 (Hc n ω) b s hR h1 hs1
    have hfin := drift_arith hdr (moment_rel νL νR hyp b) (hlfin b) hφfin (hT s hsC)
    calc ∫⁻ ω', (Zf (happ (Hc n ω) (seg0 ω')) : ℝ≥0∞) ∂(rho νL νR) + δ ≤ s := hfin
      _ ≤ Zf (Hc n ω) := by
          have : s ≤ Zf (Hc n ω) := by unfold Zf; rw [hR]; simp
          exact_mod_cast this
  · -- h4
    intro n _ A hA hAC
    have hAm : MeasurableSet A := (ltFiltration segs meas_segs).le n _ hA
    have e1 : ∫⁻ ω in A, (Z2 (n + 1) ω : ℝ≥0∞) ∂(rho νL νR) =
        ∫⁻ ω in A, (Zf (happ (Hc n ω) (segs n ω)) : ℝ≥0∞) ∂(rho νL νR) := by
      congr 1; funext ω; simp only [Z2, Hc_succ']
    have hm := seg_markov νL νR hyp.h1 n hA (fun h g => (Zf (happ h g) : ℝ≥0∞))
    beta_reduce at hm
    rw [e1, hm, ← setLIntegral_const]
    refine setLIntegral_mono' hAm fun ω hωA => ?_
    have hzC : Zf (Hc n ω) < C := by
      have := hAC hωA; simp only [Set.mem_setOf_eq, Z2] at this; exact_mod_cast this
    have hs : (Rd (Hc n ω)).orders.length ≤ C := by unfold Zf at hzC; omega
    have hb' : (C : ℝ≥0∞) + Eg + 1 = ENNReal.ofReal bnd := by
      rw [hbnd, ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_add
        (by positivity) ENNReal.toReal_nonneg, ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hEg.ne,
        ENNReal.ofReal_one]
    rw [← hb']
    calc ∫⁻ ω', (Zf (happ (Hc n ω) (seg0 ω')) : ℝ≥0∞) ∂(rho νL νR)
        ≤ ∫⁻ ω', ((C : ℝ≥0∞) + lenL (seg0 ω').1 + 1) ∂(rho νL νR) := by
          refine lintegral_mono fun ω' => ?_
          have := Zf_happ_le (Hc n ω) (seg0 ω')
          rw [← lenL_eq_lenR_seg0] at this
          simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_le (α := ℝ≥0∞)).mpr
            (by omega : Zf (happ (Hc n ω) (seg0 ω')) ≤ C + lenL (seg0 ω').1 + 1)
      _ = C + Eg + 1 := by
          rw [lintegral_add_right _ measurable_const, lintegral_add_left measurable_const,
            lintegral_const, lintegral_const, measure_univ, mul_one, mul_one]

end stage2

/-! ## The result in the canonical model -/

lemma meas_sInf {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Ω → Prop)
    (hP : ∀ n, MeasurableSet {ω | P n ω}) : Measurable (fun ω => sInf {n | P n ω}) := by
  refine measurable_to_countable' fun N => ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have e : (fun ω => sInf {n | P n ω}) ⁻¹' {0} = (⋂ n, {ω | P n ω}ᶜ) ∪ {ω | P 0 ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iInter,
        Set.mem_compl_iff, Set.mem_setOf_eq]
      rw [Nat.sInf_eq_zero]
      constructor
      · rintro (h | h)
        · exact Or.inr h
        · left; intro n hn; rw [Set.eq_empty_iff_forall_notMem] at h; exact h n hn
      · rintro (h | h)
        · right; ext n; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; exact h n
        · exact Or.inl h
    rw [e]; exact (MeasurableSet.iInter fun n => (hP n).compl).union (hP 0)
  · have e : (fun ω => sInf {n | P n ω}) ⁻¹' {N} =
        {ω | P N ω} ∩ ⋂ m ∈ Finset.range N, {ω | P m ω}ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, Set.mem_setOf_eq, Finset.mem_range]
      constructor
      · intro h
        have hne : {n | P n ω}.Nonempty := by
          by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
          rw [hne, Nat.sInf_empty] at h; omega
        refine ⟨h ▸ Nat.sInf_mem hne, fun m hm => ?_⟩
        exact Nat.notMem_of_lt_sInf (h ▸ hm)
      · rintro ⟨h1, h2⟩
        apply le_antisymm (Nat.sInf_le h1)
        refine le_csInf ⟨N, h1⟩ fun m hm => ?_
        by_contra hlt; push_neg at hlt; exact h2 m hlt hm
    rw [e]
    exact (hP N).inter (Finset.measurableSet_biInter _ fun m _ => (hP m).compl)

section final_model

variable (νL νR : Measure Reduced) [IsProbabilityMeasure νL] [IsProbabilityMeasure νR]

/-- The burger count at the first good matchup. -/
def Res (ω : Om) : ℕ := lenL (Hc (nstar ω) ω).1

lemma meas_nstar : Measurable nstar := by
  refine meas_sInf (fun n ω => 1 ≤ n ∧ Z2 n ω = 0) fun n => ?_
  have hm : Measurable (Z2 n) := (measurable_of_countable Zf).comp (meas_Hc n)
  have : {ω : Om | 1 ≤ n ∧ Z2 n ω = 0} = {_ω | 1 ≤ n} ∩ Z2 n ⁻¹' {0} := by ext; simp
  rw [this]; exact (MeasurableSet.const _).inter (hm (measurableSet_singleton 0))

lemma meas_Res : Measurable Res := by
  have h1 : Measurable (fun q : Om × ℕ => lenL (Hc q.2 q.1).1) :=
    measurable_from_prod_countable_left fun n =>
      (measurable_of_countable (fun h : Hist => lenL h.1)).comp (meas_Hc n)
  exact h1.comp (measurable_id.prodMk meas_nstar)

lemma lenL_Hc (ω : Om) : ∀ N, lenL (Hc N ω).1 = ∑ i ∈ Finset.range N, lenL (segs i ω).1 := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih => rw [Hc_succ', Finset.sum_range_succ, ← ih]; simp [happ, lenL_append]

/-- **The canonical-model result**: a.s. a good matchup exists, and `E[M] < ∞`. -/
theorem canon (hyp : Hyp2 νL νR) :
    (∀ᵐ ω ∂(rho νL νR), 1 ≤ nstar ω ∧ Z2 (nstar ω) ω = 0) ∧
      ∫⁻ ω, (Res ω : ℝ≥0∞) ∂(rho νL νR) < ∞ := by
  obtain ⟨hhit, hfin⟩ := stage2 νL νR hyp
  obtain ⟨hind, hid⟩ := segs_iid νL νR (hae_hit νL νR hyp.h1)
  have hadaptH : ∀ n, Measurable[ltFiltration segs meas_segs n] (Hc n) :=
    Frac.adapted_rec (hZ := meas_segs) Hc ([], []) (fun _ => rfl) happ Hc_succ'
  have hadapt : ∀ n, Measurable[ltFiltration segs meas_segs n] (Z2 n) :=
    fun n => (measurable_of_countable Zf).comp (hadaptH n)
  refine ⟨?_, ?_⟩
  · filter_upwards [hhit] with ω hω
    exact Nat.sInf_mem (s := {n : ℕ | 1 ≤ n ∧ Z2 n ω = 0}) hω
  · have hw := Frac.wald_hit hind hid Z2 hadapt hhit (fun g : Hist => (lenL g.1 : ℝ≥0∞))
    have e : ∀ ω, (Res ω : ℝ≥0∞) = ∑ i ∈ Finset.range (sInf {n : ℕ | 1 ≤ n ∧ Z2 n ω = 0}),
        (lenL (segs i ω).1 : ℝ≥0∞) := by
      intro ω; unfold Res nstar; rw [lenL_Hc]; push_cast; rfl
    simp_rw [e]
    rw [hw]
    exact ENNReal.mul_lt_top (Eg_fin νL νR hyp.h1) hfin

end final_model

/-! ## The real model -/

section real

variable (p : unitInterval)

/-- The block sequences of `X`. -/
def Phi (X : Seq) : Om := (fun k => Frac.zL predO k X, fun k => Frac.zR predB k X)

lemma meas_FL : Measurable (fun (ω : ℕ → Sym) (k : ℕ) => reduce (blk predO k ω).reverse) := by
  refine measurable_pi_iff.2 fun k => measurable_to_countable' fun r => ?_
  exact ms_blk k {w | reduce w.reverse = r}

lemma meas_FR : Measurable (fun (ω : ℕ → Sym) (k : ℕ) => reduce (blk predB k ω)) := by
  refine measurable_pi_iff.2 fun k => measurable_to_countable' fun r => ?_
  exact ms_blk k {w | reduce w = r}

lemma meas_Phi : Measurable Phi :=
  (meas_FL.comp measurable_ZL).prodMk (meas_FR.comp measurable_ZR)

/-- The law of the left blocks. -/
abbrev nuL : Measure Reduced := (mu p).map (Frac.zL predO 0)

/-- The law of the right blocks. -/
abbrev nuR : Measure Reduced := (mu p).map (Frac.zR predB 0)

lemma map_Phi (hDL : ∀ᵐ X ∂(mu p), ZL X ∈ Dset predO) (hDR : ∀ᵐ X ∂(mu p), ZR X ∈ Dset predB) :
    (mu p).map Phi = rho (nuL p) (nuR p) := by
  obtain ⟨hiL, hidL, -⟩ := Frac.iid_zL p hDL
  obtain ⟨hiR, hidR, -⟩ := Frac.iid_zR p hDR
  have hL : (mu p).map (fun X k => Frac.zL predO k X) = mm (nuL p) := by
    rw [hiL.map_fun_eq_infinitePi_map (Frac.meas_zL predO)]
    congr 1; funext k; exact (hidL k).map_eq
  have hR : (mu p).map (fun X k => Frac.zR predB k X) = mm (nuR p) := by
    rw [hiR.map_fun_eq_infinitePi_map (Frac.meas_zR predB)]
    congr 1; funext k; exact (hidR k).map_eq
  rw [rho, ← hL, ← hR]
  have mL : Measurable (fun X k => Frac.zL predO k X) := meas_FL.comp measurable_ZL
  have mR : Measurable (fun X k => Frac.zR predB k X) := meas_FR.comp measurable_ZR
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  rw [Measure.map_apply meas_Phi (hA.prod hB), Measure.map_apply mL hA, Measure.map_apply mR hB]
  have e : Phi ⁻¹' (A ×ˢ B) = ZL ⁻¹' ((fun (ω : ℕ → Sym) (k : ℕ) =>
      reduce (blk predO k ω).reverse) ⁻¹' A) ∩
      ZR ⁻¹' ((fun (ω : ℕ → Sym) (k : ℕ) => reduce (blk predB k ω)) ⁻¹' B) := by
    ext X; simp [Phi, Frac.zL, Frac.zR]
  rw [e, indep_LR p (meas_FL hA) (meas_FR hB)]
  rfl

/-! ### Positivity of explicit blocks -/

lemma zL_rep_pos (hp : (p : ℝ) < 1) (b : Burger) (s : ℕ) :
    0 < mu p {X | Frac.zL predO 0 X = ⟨[], List.replicate s b⟩} := by
  set b' := b.swap
  have hbb : b ≠ b' := (swap_ne b).symm
  set w : List Sym := Sym.order b' :: (List.replicate s (Sym.burger b) ++ [Sym.burger b'])
    with hw
  have hrev : w.reverse = (Sym.burger b' :: List.replicate s (Sym.burger b)) ++
      [Sym.order b'] := by
    simp [hw, List.reverse_replicate]
  have hfull : reduce w.reverse = ⟨[], List.replicate s b⟩ := by
    rw [hrev, reduce_snoc]
    have : Sym.burger b' :: List.replicate s (Sym.burger b) =
        (b' :: List.replicate s b).map Sym.burger := by simp
    rw [this, reduce_burgers]
    show Reduced.fill _ (Demand.ord b') = _
    unfold Reduced.fill
    have hx : extractLast (Demand.ord b').fills (b' :: List.replicate s b) =
        some (b', List.replicate s b) := by
      simp only [extractLast]
      rw [extractLast_eq_none]
      · simp [Demand.fills]
      · intro y hy; rw [List.eq_of_mem_replicate hy]; simp [Demand.fills, Ne.symm hbb]
    rw [hx]
  have hT : w ∈ Tset predO w.length := by
    refine ⟨⟨by simp [hw], by rw [hfull]⟩, fun k hk => ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa using predO_nil
    · intro hP
      have hlen : w.length = s + 2 := by simp [hw]
      have htk : w.take k = Sym.order b' :: List.replicate (k - 1) (Sym.burger b) := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp only [hw, List.take_succ_cons, Nat.add_sub_cancel]
        rw [List.take_append_of_le_length (by simp; omega), List.take_replicate]
        congr 2; omega
      rw [htk] at hP
      have : (Sym.order b' :: List.replicate (k - 1) (Sym.burger b)).reverse =
          List.replicate (k - 1) (Sym.burger b) ++ List.replicate 1 (Sym.order b') := by
        simp [List.reverse_replicate]
      rw [predO, this, Frac.reduce_rep_bo b b' hbb] at hP
      simp at hP
  have hsub : {X | pre w.length (ZL X) = w} ⊆ {X | Frac.zL predO 0 X = ⟨[], List.replicate s b⟩} := by
    intro X hX
    obtain ⟨-, hb0⟩ := Frac.blk0_of_prefix hX hT
    show reduce (blk predO 0 (ZL X)).reverse = _
    rw [blk_zero, hb0, hfull]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Frac.muL_pre]
  refine Frac.prod_pos_of p w fun x hx => Frac.symLaw_pos p hp x ?_
  simp only [hw, List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil,
    or_false] at hx
  rcases hx with rfl | ⟨-, rfl⟩ | rfl <;> simp

lemma zR_rep_pos (hp : (p : ℝ) < 1) (b : Burger) (s : ℕ) :
    0 < mu p {X | Frac.zR predB 0 X = ⟨List.replicate s (Demand.ord b.swap), []⟩} := by
  set b' := b.swap
  have hbb : b ≠ b' := (swap_ne b).symm
  set w : List Sym := Sym.burger b :: (List.replicate s (Sym.order b') ++ [Sym.order b])
    with hw
  have hpre : ∀ j, j ≤ s → reduce (Sym.burger b :: List.replicate j (Sym.order b')) =
      ⟨List.replicate j (Demand.ord b'), [b]⟩ := by
    intro j _
    have := Frac.reduce_rep_bo b b' hbb 1 j
    simpa using this
  have hfull : reduce w = ⟨List.replicate s (Demand.ord b'), []⟩ := by
    rw [hw, ← List.cons_append, reduce_snoc, hpre s le_rfl]
    show Reduced.fill _ (Demand.ord b) = _
    unfold Reduced.fill
    simp [extractLast, Demand.fills]
  have hT : w ∈ Tset predB w.length := by
    refine ⟨⟨by simp [hw], by rw [hfull]⟩, fun k hk => ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa using predB_nil
    · intro hP
      have htk : w.take k = Sym.burger b :: List.replicate (k - 1) (Sym.order b') := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hlen : w.length = s + 2 := by simp [hw]
        simp only [hw, List.take_succ_cons, Nat.add_sub_cancel]
        rw [List.take_append_of_le_length (by simp; omega), List.take_replicate]
        congr 2; omega
      have hlen : w.length = s + 2 := by simp [hw]
      rw [htk, predB, hpre (k - 1) (by omega)] at hP
      simp at hP
  have hsub : {X | pre w.length (ZR X) = w} ⊆
      {X | Frac.zR predB 0 X = ⟨List.replicate s (Demand.ord b'), []⟩} := by
    intro X hX
    obtain ⟨-, hb0⟩ := Frac.blk0_of_prefix hX hT
    show reduce (blk predB 0 (ZR X)) = _
    rw [blk_zero, hb0, hfull]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Frac.muR_pre]
  refine Frac.prod_pos_of p w fun x hx => Frac.symLaw_pos p hp x ?_
  simp only [hw, List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil,
    or_false] at hx
  rcases hx with rfl | ⟨-, rfl⟩ | rfl <;> simp

/-! ### At `p = 1` all blocks are short -/

lemma blkO_short (ω : ℕ → Sym) (hno : ∀ k b, ω k ≠ Sym.order b) (hD : ω ∈ Dset predO) :
    (reduce (blk0 predO ω).reverse).burgers.length ≤ 1 := by
  obtain ⟨hP, hlt⟩ := tau_spec hD
  have hτ := tau_pos predO_nil hD
  have hfl : ∀ k, ∀ o ∈ (reduce (pre k ω).reverse).orders, o = Demand.flex := by
    intro k o ho
    have := orders_subset _ _ ho
    rw [List.mem_reverse] at this
    simp only [pre, List.mem_map, List.mem_range] at this
    obtain ⟨i, -, hi⟩ := this
    rcases o with b | _
    · exact absurd hi (hno i b)
    · rfl
  have key : ∀ k, 1 ≤ k → k ≤ tau predO ω → (reduce (pre k ω).reverse).burgers.length ≤ 1 := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base =>
      intro _
      have := b_len (pre 1 ω).reverse
      refine this.trans ?_
      refine (List.length_filter_le _ _).trans ?_
      simp
    | succ k hk ih =>
      intro hkτ
      have hr := ih (by omega)
      have hne : (reduce (pre k ω).reverse).orders ≠ [] := by
        intro h0; exact hlt k (by omega) ⟨pre_ne_nil _ (by omega), h0⟩
      rw [pre_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        ← stepLeft_reduce]
      obtain ⟨o, os, hos⟩ := List.exists_cons_of_ne_nil hne
      have hof : o = Demand.flex := hfl k o (by rw [hos]; exact List.mem_cons_self)
      rcases hω : ω k with b | b | _
      · simp only [Reduced.stepLeft, hos, hof, extractFirst, Demand.fills, if_true]
        exact hr
      · exact absurd hω (hno k b)
      · simp only [Reduced.stepLeft]; exact hr
  exact key _ hτ le_rfl

/-! ### The hypotheses in the real model -/

variable {p}

lemma hyp_real (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    Hyp2 (nuL p) (nuR p) := by
  have hp0 : 0 < (p : ℝ) := by have := half_le_of_expE_finite p hE; linarith
  obtain ⟨hO, hOfin⟩ := Frac.one_to_four p hE
  have hDL : ∀ᵐ X ∂(mu p), ZL X ∈ Dset predO := by
    filter_upwards [hO] with X hj
    obtain ⟨j, hj⟩ := hj
    exact ⟨_, (Opred_iff X j).1 hj⟩
  have hDR := Frac.hB_of p hE
  have mapL : ∀ S : Set Reduced, nuL p S = mu p {X | Frac.zL predO 0 X ∈ S} := fun S =>
    Measure.map_apply (Frac.meas_zL predO 0) MeasurableSet.of_discrete
  have mapR : ∀ S : Set Reduced, nuR p S = mu p {X | Frac.zR predB 0 X ∈ S} := fun S =>
    Measure.map_apply (Frac.meas_zR predB 0) MeasurableSet.of_discrete
  have lintL : ∀ g : Reduced → ℝ≥0∞, ∫⁻ x, g x ∂(nuL p) = ∫⁻ X, g (Frac.zL predO 0 X) ∂(mu p) :=
    fun g => lintegral_map (measurable_of_countable g) (Frac.meas_zL predO 0)
  have lintR : ∀ g : Reduced → ℝ≥0∞, ∫⁻ y, g y ∂(nuR p) = ∫⁻ X, g (Frac.zR predB 0 X) ∂(mu p) :=
    fun g => lintegral_map (measurable_of_countable g) (Frac.meas_zR predB 0)
  have hflex : 0 < symLaw p {Demand.flex.toSym} := by
    rw [Frac.symLaw_single]; simp only [symWeight, Demand.toSym]
    exact ENNReal.ofReal_pos.2 (by linarith)
  have posC : 0 < nuL p {(⟨[], [Burger.C]⟩ : Reduced)} := by
    rw [mapL]; exact Frac.zO_C_pos p
  have posF : 0 < nuR p {(⟨[Demand.flex], []⟩ : Reduced)} := by
    rw [mapR]; exact Frac.zB_word_pos p .flex hflex
  have finL : ∫⁻ x, (x.burgers.length : ℝ≥0∞) ∂(nuL p) < ∞ := by
    rw [lintL]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hOfin
    filter_upwards [hDL] with X hX
    rw [Frac.window_O hX]
    unfold Frac.zL; rw [blk_zero]
    unfold blk0; unfold Reduced.length
    exact_mod_cast Nat.le_add_left _ _
  have finR : ∫⁻ y, (y.orders.length : ℝ≥0∞) ∂(nuR p) < ∞ := by
    rw [lintR]
    exact Frac.zB0_fin p hE (fun r => r.orders.length) (fun r => by simp [Reduced.length])
  have hlenL : ∀ k, (nuL p {x | x.burgers.length = k} : ℝ≥0∞) ≥ nuL p {(⟨[], List.replicate k Burger.C⟩ : Reduced)} :=
    fun k => measure_mono fun x hx => by rw [Set.mem_singleton_iff.1 hx]; simp
  have hlenR : ∀ k, (nuR p {y | y.orders.length = k} : ℝ≥0∞) ≥
      nuR p {(⟨List.replicate k (Demand.ord Burger.C.swap), []⟩ : Reduced)} :=
    fun k => measure_mono fun y hy => by rw [Set.mem_singleton_iff.1 hy]; simp
  have hyp1 : Hyp1 (nuL p) (nuR p) := by
    refine ⟨finL, finR, lt_of_lt_of_le posC (measure_mono fun x hx => by
      rw [Set.mem_singleton_iff.1 hx]; rfl), lt_of_lt_of_le posF (measure_mono fun y hy => by
      rw [Set.mem_singleton_iff.1 hy]; rfl), ?_⟩
    by_cases hp1 : (p : ℝ) < 1
    · left; intro k _
      refine ⟨lt_of_lt_of_le ?_ (hlenL k), lt_of_lt_of_le ?_ (hlenR k)⟩
      · rw [mapL]; exact zL_rep_pos p hp1 Burger.C k
      · rw [mapR]; exact zR_rep_pos p hp1 Burger.C k
    · right
      have hp1' : (p : ℝ) = 1 := le_antisymm p.2.2 (not_lt.1 hp1)
      constructor
      · rw [mapL]
        have hae : ∀ᵐ X ∂(mu p), ¬ (1 < (Frac.zL predO 0 X).burgers.length) := by
          filter_upwards [ae_not_order p hp1', hDL] with X hX hD
          have := blkO_short (ZL X) (fun k b => hX (-(k : ℤ)) b) hD
          unfold Frac.zL; rw [blk_zero]; omega
        simpa using ae_iff.1 hae
      · rw [mapR]
        have hae : ∀ᵐ X ∂(mu p), ¬ (1 < (Frac.zR predB 0 X).orders.length) := by
          filter_upwards [Frac.no_c_ae p hp1' predB, (Frac.iid_zR p hDR).2.2] with X hX hA
          have h1 := Frac.countF_blk hA 0
          have h2 : (Frac.zR predB 0 X).orders.count Demand.flex =
              (Frac.zR predB 0 X).orders.length :=
            List.count_eq_length.2 fun o ho => (hX o ho).symm
          omega
        simpa using ae_iff.1 hae
  refine ⟨hyp1, ?_, ?_, posC, posF, ?_⟩
  · rw [lintL, lintL]
    rw [← Frac.lint_swap p (fun X => ((Frac.zL predO 0 X).burgers.count Burger.H : ℝ≥0∞))]
    congr 1; funext X
    simp only [Frac.zL0_swap Frac.predO_swap, Frac.countH_swapR]
  · rw [lintR, lintR]
    rw [← Frac.lint_swap p (fun X => ((Frac.zR predB 0 X).orders.count (Demand.ord Burger.H) :
      ℝ≥0∞))]
    congr 1; funext X
    simp only [Frac.zR0_swap Frac.predB_swap, Frac.counth_swapR]
  · by_cases hp1 : (p : ℝ) < 1
    · left; intro b s _
      refine ⟨?_, ?_⟩
      · rw [mapL]; exact zL_rep_pos p hp1 b s
      · rw [mapR]; exact zR_rep_pos p hp1 b s
    · right
      have hp1' : (p : ℝ) = 1 := le_antisymm p.2.2 (not_lt.1 hp1)
      rw [mapR]
      have hae : ∀ᵐ X ∂(mu p), ¬ (∃ o ∈ (Frac.zR predB 0 X).orders, o ≠ Demand.flex) := by
        filter_upwards [Frac.no_c_ae p hp1' predB] with X hX
        push_neg; exact hX
      simpa using ae_iff.1 hae

/-! ### Glue: a good matchup is a bottleneck -/

lemma sL_burgers {X : Seq} (hA : AllD predO (ZL X)) : ∀ i,
    (Frac.sL predO i X).burgers = ((pre i (Phi X).1).reverse.map Reduced.burgers).flatten := by
  intro i
  induction i with
  | zero => rfl
  | succ m ih =>
    rw [Frac.burgers_sLO_succ hA, ih, pre_succ]
    simp [Phi]

lemma sR_orders {X : Seq} (hA : AllD predB (ZR X)) : ∀ j,
    (Frac.sR predB j X).orders = ((pre j (Phi X).2).map Reduced.orders).flatten := by
  intro j
  induction j with
  | zero => rfl
  | succ m ih =>
    rw [Frac.orders_sRB_succ hA, ih, pre_succ]
    simp [Phi]

/-- **Glue (P4.7)**: a good matchup of the block chain gives a member of `bottleneckSet X`. -/
theorem glue {X : Seq} (hAL : AllD predO (ZL X)) (hAR : AllD predB (ZR X)) (n : ℕ)
    (hz : Zf (Hc n (Phi X)) = 0) : lenL (Hc n (Phi X)).1 ∈ bottleneckSet X := by
  set h := Hc n (Phi X) with hh
  have hpre := Hc_pre n (Phi X)
  rw [← hh] at hpre
  have hV : lenL h.1 = lenR h.2 := by
    have := Vh_Hc n (Phi X); rw [← hh] at this; unfold Vh at this; omega
  unfold Zf at hz
  have hgood : ¬ (h.1.length < 2 ∨ lenL h.1 = 0) := by
    intro hb; rw [if_pos hb] at hz; omega
  push_neg at hgood
  have hord : (Rd h).orders.length = 0 := by omega
  have hRd : Rd h = Reduced.empty := by
    obtain ⟨b, s, hR⟩ := Rd_form h (by unfold Vh; omega)
    rw [hR] at hord ⊢; simp at hord; subst hord; rfl
  set i := h.1.length with hi
  set j := h.2.length with hj
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exfalso
      have : h.2 = [] := List.length_eq_zero_iff.1 h0
      rw [this] at hV; simp at hV; omega
    · exact h0
  set a := start predO i (ZL X) with ha
  have hai : i ≤ a := (start_strictMono predO_nil hAL).id_le i
  set c := start predB j (ZR X) with hc
  have hcj : j ≤ c := (start_strictMono predB_nil hAR).id_le j
  have hLw : Lw h = (Frac.sL predO i X).burgers := by
    rw [sL_burgers hAL i]; unfold Lw; rw [← hpre.1]
  have hRw : Rw h = (Frac.sR predB j X).orders := by
    rw [sR_orders hAR j]; unfold Rw; rw [← hpre.2]
  have hsLo : (Frac.sL predO i X).orders = [] := Frac.noorders_sLO hAL i
  have hsRb : (Frac.sR predB j X).burgers = [] := Frac.noburgers_sRB hAR j
  have hWL : window X (-((a - 1 : ℕ) : ℤ)) 0 = Frac.sL predO i X := by
    unfold window; rw [segL0]; unfold Frac.sL
    rw [show a - 1 + 1 = a by omega]
  have hWR : window X 1 (c : ℤ) = Frac.sR predB j X := by
    unfold window; rw [seg_ZR]; rfl
  have hsLw : (Frac.sL predO i X).toWord = (Lw h).map Sym.burger := by
    unfold Reduced.toWord; rw [hsLo, hLw]; simp
  have hsRw : (Frac.sR predB j X).toWord = (Rw h).map Demand.toSym := by
    unfold Reduced.toWord; rw [hsRb, hRw]; simp
  refine ⟨by omega, -((a - 1 : ℕ) : ℤ), (c : ℤ), by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hWL]; exact hsLo
  · rw [hWL, ← hLw, Lw_len]
  · rw [hWR]; exact hsRb
  · rw [hWR, ← hRw, Rw_len, hV]
  · unfold window
    rw [segment_append X _ 0 _ (by omega) (by omega), reduce_append_eq]
    have e1 : reduce (segment X (-((a - 1 : ℕ) : ℤ)) 0) = Frac.sL predO i X := hWL
    have e2 : reduce (segment X (0 + 1) (c : ℤ)) = Frac.sR predB j X := by
      rw [zero_add]; exact hWR
    rw [e1, e2, hsLw, hsRw]
    exact hRd

end real

end Bot

open Bot Blk in
/-- **P4** (`p.bottleneck`, l.564). If `E|E| < ∞`, then `K` is a.s. finite and `E[K] < ∞`. -/
theorem _root_.Sheffield.bottleneck_finite (p : unitInterval)
    (h : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    (∀ᵐ X ∂(mu p), (bottleneckSet X).Nonempty) ∧
      ∫⁻ X, (bottleneck X : ℝ≥0∞) ∂(mu p) < ∞ := by
  obtain ⟨hO, -⟩ := Frac.one_to_four p h
  have hDL : ∀ᵐ X ∂(mu p), ZL X ∈ Dset predO := by
    filter_upwards [hO] with X hj
    obtain ⟨j, hj⟩ := hj
    exact ⟨_, (Opred_iff X j).1 hj⟩
  have hDR := Frac.hB_of p h
  have hAL := (Frac.iid_zL p hDL).2.2
  have hAR := (Frac.iid_zR p hDR).2.2
  obtain ⟨hgood, hfin⟩ := canon (nuL p) (nuR p) (hyp_real h)
  have hmap := map_Phi p hDL hDR
  have hgoodX : ∀ᵐ X ∂(mu p), 1 ≤ nstar (Phi X) ∧ Z2 (nstar (Phi X)) (Phi X) = 0 := by
    have : ∀ᵐ ω ∂((mu p).map Phi), 1 ≤ nstar ω ∧ Z2 (nstar ω) ω = 0 := by
      rw [hmap]; exact hgood
    exact ae_of_ae_map meas_Phi.aemeasurable this
  have hmem : ∀ᵐ X ∂(mu p), Res (Phi X) ∈ bottleneckSet X := by
    filter_upwards [hgoodX, hAL, hAR] with X hX hL hR
    exact glue hL hR _ hX.2
  refine ⟨hmem.mono fun X hX => ⟨_, hX⟩, ?_⟩
  have hRm : Measurable (fun ω : Om => (Res ω : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp meas_Res
  calc ∫⁻ X, (bottleneck X : ℝ≥0∞) ∂(mu p)
      ≤ ∫⁻ X, (Res (Phi X) : ℝ≥0∞) ∂(mu p) :=
        lintegral_mono_ae (hmem.mono fun X hX => by exact_mod_cast Nat.sInf_le hX)
    _ = ∫⁻ ω, (Res ω : ℝ≥0∞) ∂((mu p).map Phi) := (lintegral_map hRm meas_Phi).symm
    _ < ∞ := by rw [hmap]; exact hfin

end Sheffield.Proved
