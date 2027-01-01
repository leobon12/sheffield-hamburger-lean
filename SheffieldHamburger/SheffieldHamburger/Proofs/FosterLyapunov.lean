/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Defs

/-!
# L4: a Foster–Lyapunov criterion (`l.finiteexpectationtozero`)

## Proof on paper (replacing the paper's stopping-time sketch)

Write `ℱ_n` for the filtration and `G_n = {𝒵_j ≠ 0 for all 1 ≤ j ≤ n}` (so `G_0 = Ω`). `G_n ∈ ℱ_n`
and `G_{n+1} = G_n ∩ {𝒵_{n+1} ≠ 0}`. Let `τ = min{n ≥ 1 : 𝒵_n = 0}` (with `sInf ∅ = 0`).

* Pointwise, `τ ≤ 1 + ∑_{i ≥ 0} 1_{G_{i+1}}`: if `τ = t ≥ 1`, then `ω ∈ G_{i+1}` for `i < t - 1`.
  So `E τ ≤ 1 + ∑_i P(G_{i+1})`, and `{never hit 0} ⊆ G_{i+1}` for every `i`. Hence both
  conclusions follow from `∑_i P(G_{i+1}) < ∞`.
* Let `δ = min(1, min_{1 ≤ k ≤ ⌈C⌉} p_k) > 0`, `m = c`, `β = max b 0`, and `M = (β + m)/δ < ∞`.
  Put `W_n = E[𝒵_n 1_{G_n}] + M P(G_n)` (in `[0,∞]`).
* **Key step.** For `n ≥ 1`: `W_{n+1} + m P(G_n) ≤ W_n`. Split `G_n = A ∪ B` with
  `A = G_n ∩ {𝒵_n ≥ C}`, `B = G_n ∩ {𝒵_n < C}`, and let `D = {𝒵_{n+1} = 0}`.
  On `B`, `𝒵_n ∈ {1, …, ⌈C⌉}` (it is nonzero because `n ≥ 1` and `ω ∈ G_n`). Decomposing by the
  value of `𝒵_n` and using item 2 gives `δ P(B) ≤ P(B ∩ D)`, so `P(B \ D) + δ P(B) ≤ P(B)`.
  Also `G_{n+1} ⊆ A ∪ (B \ D)`. Then, using items 3 and 4,
  `W_{n+1} + m P(G_n) ≤ (E[𝒵_{n+1}1_A] + m P(A)) + M P(A) + E[𝒵_{n+1}1_B] + m P(B) + M P(B\D)`
  `≤ E[𝒵_n 1_A] + M P(A) + (β + m) P(B) + M P(B\D)`
  `= E[𝒵_n 1_A] + M P(A) + M (δ P(B) + P(B\D)) ≤ E[𝒵_n 1_A] + M P(A) + M P(B) ≤ W_n`.
  Everything is additive in `[0,∞]`, so no finiteness is needed here.
* Telescoping gives `m ∑_{i<N} P(G_{i+1}) ≤ W_1 ≤ E 𝒵_1 + M < ∞`, so `∑_i P(G_{i+1}) < ∞`.

The i.i.d. hypotheses are not needed. Only the filtration is used.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield.Proved

section foster

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- `G_n`: the event that `𝒵_1, …, 𝒵_n` are all nonzero. -/
def surv (𝒵 : ℕ → Ω → ℕ) (n : ℕ) : Set Ω := {ω | ∀ j, 1 ≤ j → j ≤ n → 𝒵 j ω ≠ 0}

omit mΩ in
lemma surv_zero (𝒵 : ℕ → Ω → ℕ) : surv 𝒵 0 = Set.univ := by
  ext ω
  simp only [surv, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro j h1 h2
  omega

omit mΩ in
lemma surv_succ (𝒵 : ℕ → Ω → ℕ) (n : ℕ) :
    surv 𝒵 (n + 1) = surv 𝒵 n ∩ {ω | 𝒵 (n + 1) ω ≠ 0} := by
  ext ω
  simp only [surv, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨fun j h1 h2 => h j h1 (by omega), h (n + 1) (by omega) le_rfl⟩
  · rintro ⟨h, h'⟩ j h1 h2
    rcases Nat.lt_or_ge j (n + 1) with hj | hj
    · exact h j h1 (by omega)
    · obtain rfl : j = n + 1 := by omega
      exact h'

lemma surv_meas {ℱ : Filtration ℕ mΩ} (𝒵 : ℕ → Ω → ℕ) (hadapt : ∀ n, Measurable[ℱ n] (𝒵 n))
    (n : ℕ) : MeasurableSet[ℱ n] (surv 𝒵 n) := by
  induction n with
  | zero => rw [surv_zero]; exact MeasurableSet.univ
  | succ n ih =>
    rw [surv_succ]
    exact (ℱ.mono (Nat.le_succ n) _ ih).inter
      ((hadapt (n + 1)) (MeasurableSet.of_discrete (s := {k : ℕ | k ≠ 0})))

omit mΩ in
/-- Pointwise bound on the hitting time. -/
lemma hit_le (𝒵 : ℕ → Ω → ℕ) (ω : Ω) :
    ((sInf {n : ℕ | 1 ≤ n ∧ 𝒵 n ω = 0} : ℕ) : ℝ≥0∞) ≤
      1 + ∑' i, (surv 𝒵 (i + 1)).indicator 1 ω := by
  obtain ⟨t, ht⟩ : ∃ t, sInf {n : ℕ | 1 ≤ n ∧ 𝒵 n ω = 0} = t := ⟨_, rfl⟩
  rw [ht]
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · rw [h0]; simp
  · have hmem : ∀ i ∈ Finset.range (t - 1), ω ∈ surv 𝒵 (i + 1) := by
      intro i hi j hj1 hj2 hz
      rw [Finset.mem_range] at hi
      have hlt : j < sInf {n : ℕ | 1 ≤ n ∧ 𝒵 n ω = 0} := by rw [ht]; omega
      exact Nat.notMem_of_lt_sInf hlt ⟨hj1, hz⟩
    have e : (t : ℝ≥0∞) = 1 + ((t - 1 : ℕ) : ℝ≥0∞) := by
      rw [← Nat.cast_one, ← Nat.cast_add]
      congr 1
      omega
    rw [e]
    gcongr
    calc ((t - 1 : ℕ) : ℝ≥0∞) = ∑ i ∈ Finset.range (t - 1), (1 : ℝ≥0∞) := by simp
      _ = ∑ i ∈ Finset.range (t - 1), (surv 𝒵 (i + 1)).indicator 1 ω :=
          Finset.sum_congr rfl fun i hi => by rw [Set.indicator_of_mem (hmem i hi)]; rfl
      _ ≤ _ := ENNReal.sum_le_tsum _

/-- A finite set of positive numbers has a positive lower bound `≤ 1`. -/
lemma exists_pos_le (s : Finset ℕ) (p : ℕ → ℝ≥0∞) (hp : ∀ k ∈ s, 0 < p k) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ ≤ 1 ∧ ∀ k ∈ s, δ ≤ p k := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨δ, h0, h1, h2⟩ := ih (fun k hk => hp k (Finset.mem_insert_of_mem hk))
    refine ⟨min δ (p a), lt_min h0 (hp a (Finset.mem_insert_self a s)),
      (min_le_left _ _).trans h1, ?_⟩
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h2 k hk)

/-- Decomposition of a measure along the fibres of an `ℕ`-valued map. -/
lemma measure_eq_sum_fiber (μ : Measure Ω) (f : Ω → ℕ) (hf : Measurable f) (s : Finset ℕ)
    (B : Set Ω) (hB : B ⊆ f ⁻¹' ↑s) : μ B = ∑ k ∈ s, μ (f ⁻¹' {k} ∩ B) := by
  have := sum_measure_preimage_singleton (μ := μ.restrict B) s (f := f)
    (fun y _ => hf (measurableSet_singleton y))
  simp_rw [Measure.restrict_apply (hf (measurableSet_singleton _))] at this
  rw [Measure.restrict_apply (hf MeasurableSet.of_discrete), Set.inter_eq_right.2 hB] at this
  exact this.symm

/-- The key one-step inequality, abstracted over sets. -/
lemma step_ineq {P : Measure Ω} {G G' A B D : Set Ω} (f g : Ω → ℝ≥0∞) (m β δ M : ℝ≥0∞)
    (hGAB : G = A ∪ B) (hdisj : Disjoint A B) (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hG' : G' ⊆ G ∩ Dᶜ)
    (h3 : ∫⁻ ω in A, g ω ∂P + m * P A ≤ ∫⁻ ω in A, f ω ∂P)
    (h4 : ∫⁻ ω in B, g ω ∂P ≤ β * P B) (hs : δ * P B ≤ P (B ∩ D)) (hM : β + m ≤ M * δ) :
    ∫⁻ ω in G', g ω ∂P + M * P G' + m * P G ≤ ∫⁻ ω in G, f ω ∂P + M * P G := by
  have hPG : P G = P A + P B := by rw [hGAB]; exact measure_union hdisj hB
  have hsd : P (B \ D) + δ * P B ≤ P B := by
    calc P (B \ D) + δ * P B ≤ P (B \ D) + P (B ∩ D) := by gcongr
      _ = P B := by rw [add_comm]; exact measure_inter_add_sdiff B hD
  have hG'sub : G' ⊆ A ∪ (B \ D) := by
    intro ω hω
    obtain ⟨hG, hD'⟩ := hG' hω
    rw [hGAB] at hG
    rcases hG with hA | hB'
    · exact Or.inl hA
    · exact Or.inr ⟨hB', hD'⟩
  have hI : ∫⁻ ω in G', g ω ∂P ≤ ∫⁻ ω in A, g ω ∂P + ∫⁻ ω in B, g ω ∂P :=
    (lintegral_mono_set (hG'sub.trans (Set.union_subset_union_right _ Set.sdiff_subset))).trans
      (lintegral_union_le _ _ _)
  have hP' : P G' ≤ P A + P (B \ D) := (measure_mono hG'sub).trans (measure_union_le _ _)
  have hfA : ∫⁻ ω in A, f ω ∂P ≤ ∫⁻ ω in G, f ω ∂P :=
    lintegral_mono_set (by rw [hGAB]; exact Set.subset_union_left)
  calc ∫⁻ ω in G', g ω ∂P + M * P G' + m * P G
      ≤ (∫⁻ ω in A, g ω ∂P + ∫⁻ ω in B, g ω ∂P) + M * (P A + P (B \ D)) + m * (P A + P B) := by
        rw [hPG]; gcongr
    _ = (∫⁻ ω in A, g ω ∂P + m * P A) + M * P A + ∫⁻ ω in B, g ω ∂P + m * P B
          + M * P (B \ D) := by ring
    _ ≤ ∫⁻ ω in A, f ω ∂P + M * P A + β * P B + m * P B + M * P (B \ D) := by gcongr
    _ = ∫⁻ ω in A, f ω ∂P + M * P A + (β + m) * P B + M * P (B \ D) := by ring
    _ ≤ ∫⁻ ω in A, f ω ∂P + M * P A + (M * δ) * P B + M * P (B \ D) := by gcongr
    _ = ∫⁻ ω in A, f ω ∂P + M * P A + M * (P (B \ D) + δ * P B) := by ring
    _ ≤ ∫⁻ ω in A, f ω ∂P + M * P A + M * P B := by gcongr
    _ = ∫⁻ ω in A, f ω ∂P + M * P G := by rw [hPG]; ring
    _ ≤ ∫⁻ ω in G, f ω ∂P + M * P G := by gcongr

/-- Telescoping. -/
lemma telescope (W g : ℕ → ℝ≥0∞) (m : ℝ≥0∞) (h : ∀ n, 1 ≤ n → W (n + 1) + m * g n ≤ W n)
    (N : ℕ) : ∑ i ∈ Finset.range N, m * g (i + 1) + W (N + 1) ≤ W 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    calc ∑ i ∈ Finset.range N, m * g (i + 1) + m * g (N + 1) + W (N + 1 + 1)
        = ∑ i ∈ Finset.range N, m * g (i + 1) + (W (N + 1 + 1) + m * g (N + 1)) := by ring
      _ ≤ ∑ i ∈ Finset.range N, m * g (i + 1) + W (N + 1) := by
          gcongr; exact h (N + 1) (by omega)
      _ ≤ W 1 := ih

end foster

/-- **L4** (`l.finiteexpectationtozero`, l.437, a Foster–Lyapunov criterion). Let `Z_1, Z_2, …`
be i.i.d. Let `𝒵_n ∈ ℕ` (`n ≥ 1`) be adapted to `ℱ_n = σ(Z_1, …, Z_n)`. Assume:
1. `E[𝒵_1] < ∞`;
2. for each `k > 0` there is `p_k > 0` with `P[𝒵_{n+1} = 0 | ℱ_n] ≥ p_k` on `{𝒵_n = k}`;
3. there are `C, c > 0` with `E[𝒵_{n+1} - 𝒵_n | ℱ_n] ≤ -c` on `{𝒵_n ≥ C}`;
4. there is `b` with `E[𝒵_{n+1} | ℱ_n] < b` on `{𝒵_n < C}`.
Then `min{n : 𝒵_n = 0}` is a.s. finite and has finite expectation.

FAITHFULNESS NOTE (typo corrections): the paper conditions on `Z_1, …, Z_k` in items 2 and 3.
This must be `Z_1, …, Z_n`. The proof's `δ^{k-1}` should be `(1-δ)^{k-1}`, and
`β = (C+c)/c` should be `(b+c)/c`. Those are proof-only typos.

FAITHFULNESS NOTE (formulation): the conditional statements are given in the equivalent
"integrated over every `A ∈ ℱ_n`" form, with `lintegral` for these `ℕ`-valued (possibly
non-integrable) variables. This avoids Mathlib's junk value `condExp = 0` for non-integrable
functions. Item 3 is written as `E[𝒵_{n+1} 1_A] + c P(A) ≤ E[𝒵_n 1_A]`. Item 4 is relaxed from
`< b` to `≤ b`, which makes the hypothesis weaker and the statement stronger. -/
theorem _root_.Sheffield.foster_lyapunov {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] (Z : ℕ → Ω → E) (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z P) (hid : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (𝒵 : ℕ → Ω → ℕ) (hadapt : ∀ n, Measurable[ltFiltration Z hZ n] (𝒵 n))
    (h1 : ∫⁻ ω, (𝒵 1 ω : ℝ≥0∞) ∂P < ∞)
    (h2 : ∀ k : ℕ, 0 < k → ∃ pk : ℝ≥0∞, 0 < pk ∧ ∀ n, 1 ≤ n → ∀ A : Set Ω,
      MeasurableSet[ltFiltration Z hZ n] A → A ⊆ {ω | 𝒵 n ω = k} →
        pk * P A ≤ P (A ∩ {ω | 𝒵 (n + 1) ω = 0}))
    (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (h3 : ∀ n, 1 ≤ n → ∀ A : Set Ω, MeasurableSet[ltFiltration Z hZ n] A →
      A ⊆ {ω | C ≤ (𝒵 n ω : ℝ)} →
        ∫⁻ ω in A, (𝒵 (n + 1) ω : ℝ≥0∞) ∂P + ENNReal.ofReal c * P A ≤
          ∫⁻ ω in A, (𝒵 n ω : ℝ≥0∞) ∂P)
    (b : ℝ) (h4 : ∀ n, 1 ≤ n → ∀ A : Set Ω, MeasurableSet[ltFiltration Z hZ n] A →
      A ⊆ {ω | (𝒵 n ω : ℝ) < C} →
        ∫⁻ ω in A, (𝒵 (n + 1) ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal b * P A) :
    (∀ᵐ ω ∂P, ∃ n, 1 ≤ n ∧ 𝒵 n ω = 0) ∧
      ∫⁻ ω, ((sInf {n : ℕ | 1 ≤ n ∧ 𝒵 n ω = 0} : ℕ) : ℝ≥0∞) ∂P < ∞ := by
  set ℱ := ltFiltration Z hZ with hℱ
  -- choose the `p_k`, extended by `1` at `k = 0`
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
  -- the key step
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
  -- finiteness of `W 1`
  have hW1 : W 1 ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.mul_ne_top hMtop (measure_ne_top _ _)⟩
    exact ((setLIntegral_le_lintegral _ _).trans_lt h1).ne
  -- summability of `P(G_{i+1})`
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

end Sheffield.Proved
