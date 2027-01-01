/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Proofs.Blocks
import SheffieldHamburger.Proofs.FosterLyapunov
import SheffieldHamburger.Proofs.InfStacks
import SheffieldHamburger.Proofs.VarianceChain

/-!
# L6, L7, L15: finite expectation equivalences and stack fractions

## Plan on paper

### Generic tools (section `generic`)

Let `Z_0, Z_1, …` be i.i.d. with values in a countable discrete space, `ℱ_n = σ(Z_i : i < n)`.
* `lint_indep`: for `ℱ_n`-measurable `W` (countable values) and any `h`,
  `E h(W, Z_n) = E[(w ↦ E h(w, Z_0))(W)]` (independence of `Z_n` from `ℱ_n` + `Z_n ~ Z_0`).
* `lindley` (Foster–Lyapunov for Lindley-type recursions). Let `𝒵_n ∈ ℕ` be adapted with
  `𝒵_{n+1} ≤ (𝒵_n - d(Z_n))⁺ + a(Z_n)` a.s., `E 𝒵_1 < ∞`, `E a(Z_0) < E d(Z_0)`, and for each
  `k > 0` either `𝒵_n ≠ k` a.s. or `P(a(Z_0) = 0, d(Z_0) ≥ k) > 0`. Then `T = min{n ≥ 1 : 𝒵_n = 0}`
  is a.s. finite with `E T < ∞`. Proof: L4 (`foster_lyapunov`) with
  `G(k) = E[(k - d)⁺ + a] ≤ k + E a`, and `G(k) + c ≤ k` for `k ≥ K`, where `E min(K, d) > E a + c`
  (monotone convergence gives such `K`, `c`).
* `wald_hit`: `E ∑_{i<T} ψ(Z_i) = E ψ(Z_0) · E T` for `ψ ≥ 0` (because `{i < T} ∈ ℱ_i`).

### L6 (`finiteexpectationequivalence`)

We prove `(1) → (k)` and `(k) → (1)` for `k = 2, …, 5`.

* `(1) → (2)`: chain on the left record blocks `z_m = X(-L_{m+1}, -L_m - 1)` with
  `𝒵_m = #h(X(-L_m, 0))`. By `e.deltahm` `𝒵_{m+1} = (𝒵_m - #H(z_m))⁺ + #h(z_m)`, and
  `E #H(z) = E #h(z) + 1/2` (the excursion counts are all `E|E|/4`, and `V = H` w.p. `1/2`).
  For `k > 0` the block `H^{k+1} c^k` has positive probability (`p < 1`). If `p = 1` there are no
  `h` symbols and `T = 1`. Then `X(-L^H_1, 0) = X(-L_T, 0)`, whose length is at most
  `∑_{i<T} |z_i|`, and Wald finishes.
* `(1) → (3)`: the same on the right record blocks `z_m = X(R_m + 1, R_{m+1})` with
  `𝒵_m = #H(X(1, R_m))`. Here `𝒵_{m+1} ≤ (𝒵_m - #h(z_m))⁺ + #H(z_m)` (an `F` can only remove more
  hamburgers), and `E #h(z) ≥ E #H(z) + (1-p)/2`. For `p = 1`, `z_0 = F` a.s. and `T = 1`.
* `(1) → (4)`: second chain on the blocks `X(-L^H_{m+1}, -L^H_m - 1)` (orders only of type `c`),
  `𝒵_m = #c(X(-L^H_m, 0))`, exact recursion `(𝒵_m - #C(z_m))⁺ + #c(z_m)`. The drift is
  `E #C(z) - E #c(z) = E T₁ / 2` by Wald, where `T₁` is the first-level hitting time. When the
  chain hits `0` the word has no orders, so `O_1 ≤ L^H_{T₂}` and `|X(-O_1, 0)|`, which is its burger
  count, is at most the burger count of `X(-L^H_{T₂}, 0)`.
* `(1) → (5)`: second chain on `X(R^H_m + 1, R^H_{m+1})` (no `H`), `𝒵_m = #C(X(1, R^H_m))`, exact
  recursion `(𝒵_m - #c(z_m) - #F(z_m))⁺ + #C(z_m)`. Drift: with `G = #H - #h - #F`, `G` is
  superadditive under concatenation, so `#h(z) + #F(z) ≤ ∑_{i<T₁} (#h + #F - #H)(z'_i)` over the
  right record blocks, whose mean is at most `(1+p)/2 < 1` per block. Also `#C - #c - #F - #h = -T₁`.
* `(k) → (1)`, `k = 2, 3`: `L^H_1 ≥ L_1`, so `X(-L^H_1, 0)` has at least the burgers of
  `X(-L_1, 0) ⊇ E_{-1}`, and `|E| = 2 #burgers(E)`. Similarly on the right with orders.
* `(k) → (1)`, `k = 4, 5`. The paper's argument (`#burgers X(-O_1,0) ≥ #burgers E_{-1}`) is not
  correct as stated: e.g. `X(-1) X(0) = C c` gives `O_1 = 1`, `X(-1,0) = ∅`. Instead, let `M` be the
  first `m` for which some of the first `m` `O`-blocks has a burger. Then `L_1 ≤ O_M`, so
  `#burgers E_{-1} ≤ #burgers X(-O_M, 0) ≤ ∑_{i<M} |O-block_i|`, and `E M < ∞` (geometric).

### L7, L15

See the headers of the corresponding sections.
-/

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Function

noncomputable section

set_option linter.deprecated false

namespace Sheffield.Proved

open Sheffield

namespace Frac

/-! ## Generic tools -/

section generic

open scoped Classical

variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [DiscreteMeasurableSpace β]
  [Countable β] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : ℕ → Ω → β} {hZ : ∀ i, Measurable (Z i)}

lemma indep_lt (hind : iIndepFun Z P) (n : ℕ) :
    Indep (ltFiltration Z hZ n) (MeasurableSpace.comap (Z n) inferInstance) P := by
  have hI := (iIndepFun_iff_iIndep _ _ _).1 hind
  have hle : ∀ i, MeasurableSpace.comap (Z i) inferInstance ≤ ‹MeasurableSpace Ω› :=
    fun i => (hZ i).comap_le
  have h := indep_iSup_of_disjoint hle hI (S := ((Finset.range n : Finset ℕ) : Set ℕ))
    (T := {n}) (by simp)
  have e2 : (⨆ i ∈ ({n} : Set ℕ), MeasurableSpace.comap (Z i) inferInstance) =
      MeasurableSpace.comap (Z n) inferInstance := by
    simp only [Set.mem_singleton_iff, iSup_iSup_eq_left]
  rw [e2] at h
  exact h

lemma meas_lt_of_le {n m : ℕ} (h : n < m) : Measurable[ltFiltration Z hZ m] (Z n) :=
  Measurable.of_comap_le (le_iSup₂_of_le (f := fun i (_ : i ∈ Finset.range m) =>
    MeasurableSpace.comap (Z i) inferInstance) n (Finset.mem_range.2 h) le_rfl)

lemma lint_indep (hind : iIndepFun Z P) (hid : ∀ i, IdentDistrib (Z i) (Z 0) P P) (n : ℕ)
    {γ : Type*} [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [Countable γ]
    (W : Ω → γ) (hW : Measurable[ltFiltration Z hZ n] W) (h : γ → β → ℝ≥0∞) :
    ∫⁻ ω, h (W ω) (Z n ω) ∂P = ∫⁻ ω, (∫⁻ ω', h (W ω) (Z 0 ω') ∂P) ∂P := by
  have hWm : Measurable W := hW.mono ((ltFiltration Z hZ).le n) le_rfl
  have hIF : IndepFun W (Z n) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (indep_lt hind n) hW.comap_le
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hWm.aemeasurable
    (hZ n).aemeasurable).1 hIF
  have hu : Measurable (Function.uncurry h) := measurable_of_countable _
  calc ∫⁻ ω, h (W ω) (Z n ω) ∂P
      = ∫⁻ x, Function.uncurry h x ∂(P.map (fun ω => (W ω, Z n ω))) :=
        (lintegral_map hu (hWm.prodMk (hZ n))).symm
    _ = ∫⁻ x, Function.uncurry h x ∂((P.map W).prod (P.map (Z n))) := by rw [hprod]
    _ = ∫⁻ x, ∫⁻ y, h x y ∂(P.map (Z n)) ∂(P.map W) := lintegral_prod _ hu.aemeasurable
    _ = ∫⁻ ω, ∫⁻ y, h (W ω) y ∂(P.map (Z n)) ∂P :=
        lintegral_map (measurable_of_countable _) hWm
    _ = ∫⁻ ω, (∫⁻ ω', h (W ω) (Z 0 ω') ∂P) ∂P := by
        rw [(hid n).map_eq]
        congr 1; funext ω
        exact lintegral_map (measurable_of_countable _) (hZ 0)

lemma meas_set_bool {n : ℕ} {A : Set Ω} (hA : MeasurableSet[ltFiltration Z hZ n] A) :
    Measurable[ltFiltration Z hZ n] (fun ω => decide (ω ∈ A)) := by
  refine @measurable_to_countable' Bool Ω _ _ (ltFiltration Z hZ n) _ fun b => ?_
  cases b
  · have : (fun ω => decide (ω ∈ A)) ⁻¹' {false} = Aᶜ := by ext; simp
    rw [this]; exact hA.compl
  · have : (fun ω => decide (ω ∈ A)) ⁻¹' {true} = A := by ext; simp
    rw [this]; exact hA

lemma lint_indep_set (hind : iIndepFun Z P) (hid : ∀ i, IdentDistrib (Z i) (Z 0) P P) (n : ℕ)
    {A : Set Ω} (hA : MeasurableSet[ltFiltration Z hZ n] A) (V : Ω → ℕ)
    (hV : Measurable[ltFiltration Z hZ n] V) (h : ℕ → β → ℝ≥0∞) :
    ∫⁻ ω, A.indicator (fun ω => h (V ω) (Z n ω)) ω ∂P =
      ∫⁻ ω, A.indicator (fun ω => ∫⁻ ω', h (V ω) (Z 0 ω') ∂P) ω ∂P := by
  have e := lint_indep hind hid n (fun ω => (decide (ω ∈ A), V ω)) ((meas_set_bool hA).prodMk hV)
    (fun x z => if x.1 then h x.2 z else 0)
  convert e using 2
  · funext ω
    by_cases hω : ω ∈ A
    · simp [Set.indicator_of_mem hω, hω]
    · simp [Set.indicator_of_notMem hω, hω]
  · funext ω
    by_cases hω : ω ∈ A
    · simp [Set.indicator_of_mem hω, hω]
    · simp [Set.indicator_of_notMem hω, hω]

/-- Independence in set form. -/
lemma meas_inter_indep (hind : iIndepFun Z P) (hid : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (n : ℕ) {A : Set Ω} (hA : MeasurableSet[ltFiltration Z hZ n] A) (S : Set β) :
    P (A ∩ Z n ⁻¹' S) = P A * P (Z 0 ⁻¹' S) := by
  rw [(Indep_iff _ _ _).1 (indep_lt hind n) A (Z n ⁻¹' S) hA ⟨S, MeasurableSet.of_discrete, rfl⟩]
  congr 1
  exact (hid n).measure_mem_eq MeasurableSet.of_discrete

/-- Adaptedness of a recursively defined state. -/
lemma adapted_rec {γ : Type*} [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [Countable γ]
    (S : ℕ → Ω → γ) (s0 : γ) (h0 : ∀ ω, S 0 ω = s0) (g : γ → β → γ)
    (hs : ∀ n ω, S (n + 1) ω = g (S n ω) (Z n ω)) :
    ∀ n, Measurable[ltFiltration Z hZ n] (S n) := by
  intro n
  induction n with
  | zero =>
    have : S 0 = fun _ => s0 := funext h0
    rw [this]; exact measurable_const
  | succ n ih =>
    have : S (n + 1) = fun ω => Function.uncurry g (S n ω, Z n ω) := funext (hs n)
    rw [this]
    refine (measurable_of_countable (Function.uncurry g)).comp ?_
    exact (ih.mono ((ltFiltration Z hZ).mono (Nat.le_succ n)) le_rfl).prodMk
      (meas_lt_of_le (Nat.lt_succ_self n))

variable (hind : iIndepFun Z P) (hid : ∀ i, IdentDistrib (Z i) (Z 0) P P)
include hind hid

/-- **Foster–Lyapunov for Lindley-type recursions.** -/
theorem lindley (a d : β → ℕ) (𝒵 : ℕ → Ω → ℕ)
    (hadapt : ∀ n, Measurable[ltFiltration Z hZ n] (𝒵 n))
    (h1 : ∫⁻ ω, (𝒵 1 ω : ℝ≥0∞) ∂P < ∞)
    (hrec : ∀ n, ∀ᵐ ω ∂P, 𝒵 (n + 1) ω ≤ (𝒵 n ω - d (Z n ω)) + a (Z n ω))
    (hdrift : ∫⁻ ω, (a (Z 0 ω) : ℝ≥0∞) ∂P < ∫⁻ ω, (d (Z 0 ω) : ℝ≥0∞) ∂P)
    (hpos : ∀ k, 0 < k → (∀ n, 1 ≤ n → ∀ᵐ ω ∂P, 𝒵 n ω ≠ k) ∨
      0 < P {ω | a (Z 0 ω) = 0 ∧ k ≤ d (Z 0 ω)}) :
    (∀ᵐ ω ∂P, ∃ n, 1 ≤ n ∧ 𝒵 n ω = 0) ∧
      ∫⁻ ω, ((sInf {n : ℕ | 1 ≤ n ∧ 𝒵 n ω = 0} : ℕ) : ℝ≥0∞) ∂P < ∞ := by
  set ℱ := ltFiltration Z hZ with hℱ
  have hZm : ∀ n, Measurable (Z n) := hZ
  have hma : Measurable (fun ω => (a (Z 0 ω) : ℝ≥0∞)) :=
    (measurable_of_countable (fun z => (a z : ℝ≥0∞))).comp (hZ 0)
  set Ea := ∫⁻ ω, (a (Z 0 ω) : ℝ≥0∞) ∂P with hEa
  have hEa_fin : Ea ≠ ∞ := (lt_of_lt_of_le hdrift le_top).ne
  -- the one-step mean
  set G : ℕ → ℝ≥0∞ := fun k =>
    ∫⁻ ω', (((k - d (Z 0 ω')) + a (Z 0 ω') : ℕ) : ℝ≥0∞) ∂P with hG
  have hstep : ∀ n (A : Set Ω), MeasurableSet[ℱ n] A →
      ∫⁻ ω in A, (𝒵 (n + 1) ω : ℝ≥0∞) ∂P ≤ ∫⁻ ω in A, G (𝒵 n ω) ∂P := by
    intro n A hA
    have hAm : MeasurableSet A := (ℱ.le n) _ hA
    have e := lint_indep_set hind hid n hA (𝒵 n) (hadapt n)
      (fun k z => (((k - d z) + a z : ℕ) : ℝ≥0∞))
    rw [← lintegral_indicator hAm, ← lintegral_indicator hAm]
    refine le_trans ?_ (le_of_eq e)
    apply lintegral_mono_ae
    filter_upwards [hrec n] with ω hω
    by_cases hωA : ω ∈ A
    · simp only [Set.indicator_of_mem hωA]
      exact_mod_cast hω
    · simp [Set.indicator_of_notMem hωA]
  -- bounds on `G`
  have hG_le : ∀ k : ℕ, G k ≤ k + Ea := by
    intro k
    calc G k ≤ ∫⁻ ω', ((k : ℝ≥0∞) + (a (Z 0 ω') : ℝ≥0∞)) ∂P := by
          apply lintegral_mono; intro ω'
          have : (k - d (Z 0 ω')) + a (Z 0 ω') ≤ k + a (Z 0 ω') := by omega
          dsimp only
          exact_mod_cast this
      _ = k + Ea := by rw [lintegral_add_left measurable_const, lintegral_const, measure_univ,
          mul_one]
  set m : ℕ → ℝ≥0∞ := fun k => ∫⁻ ω', ((min k (d (Z 0 ω')) : ℕ) : ℝ≥0∞) ∂P with hm
  have hGm : ∀ k : ℕ, G k = ∫⁻ ω', ((k - d (Z 0 ω') : ℕ) : ℝ≥0∞) ∂P + Ea := by
    intro k
    show ∫⁻ ω', (((k - d (Z 0 ω')) + a (Z 0 ω') : ℕ) : ℝ≥0∞) ∂P = _
    rw [← lintegral_add_right _ hma]
    congr 1; funext ω'; push_cast; rfl
  have hsplit : ∀ k : ℕ, ∫⁻ ω', ((k - d (Z 0 ω') : ℕ) : ℝ≥0∞) ∂P + m k = k := by
    intro k
    have hmeas : Measurable (fun ω' => ((min k (d (Z 0 ω')) : ℕ) : ℝ≥0∞)) :=
      (measurable_of_countable (fun z => ((min k (d z) : ℕ) : ℝ≥0∞))).comp (hZ 0)
    show ∫⁻ ω', ((k - d (Z 0 ω') : ℕ) : ℝ≥0∞) ∂P +
      ∫⁻ ω', ((min k (d (Z 0 ω')) : ℕ) : ℝ≥0∞) ∂P = k
    rw [← lintegral_add_right _ hmeas]
    have : ∀ ω', ((k - d (Z 0 ω') : ℕ) : ℝ≥0∞) + ((min k (d (Z 0 ω')) : ℕ) : ℝ≥0∞) = k := by
      intro ω'
      have : (k - d (Z 0 ω')) + min k (d (Z 0 ω')) = k := by omega
      exact_mod_cast this
    simp_rw [this]; rw [lintegral_const, measure_univ, mul_one]
  have hm_mono : Monotone m := by
    intro k k' hkk'; apply lintegral_mono; intro ω'
    dsimp only
    exact_mod_cast min_le_min_right (d (Z 0 ω')) hkk'
  have hm_sup : ⨆ k, m k = ∫⁻ ω, (d (Z 0 ω) : ℝ≥0∞) ∂P := by
    show ⨆ k, ∫⁻ ω', ((min k (d (Z 0 ω')) : ℕ) : ℝ≥0∞) ∂P = _
    rw [← lintegral_iSup (f := fun k ω' => ((min k (d (Z 0 ω')) : ℕ) : ℝ≥0∞))
      (fun k => (measurable_of_countable (fun z => ((min k (d z) : ℕ) : ℝ≥0∞))).comp (hZ 0))]
    · congr 1; funext ω
      apply le_antisymm
      · exact iSup_le fun k => by exact_mod_cast min_le_right _ _
      · exact le_iSup_of_le (d (Z 0 ω)) (by simp)
    · intro k k' hkk' ω; dsimp only; exact_mod_cast min_le_min_right (d (Z 0 ω)) hkk'
  obtain ⟨K, hK⟩ : ∃ K, Ea < m K := by
    rw [← hm_sup] at hdrift; exact lt_iSup_iff.1 hdrift
  have hmK_fin : m K ≠ ∞ := by
    have := hsplit K
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top K) (by rw [← this]; exact le_add_self)
  set c : ℝ := (m K - Ea).toReal with hc
  have hcpos : 0 < c := ENNReal.toReal_pos (tsub_pos_of_lt hK).ne'
    (ENNReal.sub_ne_top hmK_fin)
  have hcEa : Ea + ENNReal.ofReal c = m K := by
    rw [hc, ENNReal.ofReal_toReal (ENNReal.sub_ne_top hmK_fin)]
    exact add_tsub_cancel_of_le hK.le
  have hG_drift : ∀ k : ℕ, K ≤ k → G k + ENNReal.ofReal c ≤ k := by
    intro k hk
    rw [hGm, add_assoc, hcEa, ← hsplit k]
    gcongr
    exact hm_mono hk
  refine Sheffield.foster_lyapunov Z hZ hind hid 𝒵 hadapt h1 ?_ ((K : ℝ) + 1) c
    (by positivity) hcpos ?_ ((K : ℝ) + Ea.toReal) ?_
  · -- item 2
    intro k hk
    rcases hpos k hk with hnull | hp
    · refine ⟨1, one_pos, fun n hn A _ hAk => ?_⟩
      have : P A = 0 := by
        apply measure_mono_null hAk
        have := hnull n hn
        rw [ae_iff] at this; simpa using this
      rw [this]; simp
    · refine ⟨_, hp, fun n hn A hA hAk => ?_⟩
      set S : Set β := {z | a z = 0 ∧ k ≤ d z} with hS
      have e := meas_inter_indep hind hid n hA S
      have : P (Z 0 ⁻¹' S) = P {ω | a (Z 0 ω) = 0 ∧ k ≤ d (Z 0 ω)} := rfl
      rw [mul_comm, ← this, ← e]
      apply measure_mono_ae
      filter_upwards [hrec n] with ω hω
      rintro ⟨hωA, hωS⟩
      refine ⟨hωA, ?_⟩
      have h1 : 𝒵 n ω = k := hAk hωA
      simp only [Set.mem_preimage, hS, Set.mem_setOf_eq] at hωS
      show 𝒵 (n + 1) ω = 0
      omega
  · -- item 3
    intro n _ A hA hAC
    have hAm : MeasurableSet A := (ℱ.le n) _ hA
    calc ∫⁻ ω in A, (𝒵 (n + 1) ω : ℝ≥0∞) ∂P + ENNReal.ofReal c * P A
        ≤ ∫⁻ ω in A, G (𝒵 n ω) ∂P + ∫⁻ ω in A, ENNReal.ofReal c ∂P := by
          rw [setLIntegral_const]; exact add_le_add (hstep n A hA) le_rfl
      _ = ∫⁻ ω in A, (G (𝒵 n ω) + ENNReal.ofReal c) ∂P :=
          (lintegral_add_right _ measurable_const).symm
      _ ≤ ∫⁻ ω in A, (𝒵 n ω : ℝ≥0∞) ∂P := by
          apply setLIntegral_mono ((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp
            ((hadapt n).mono (ℱ.le n) le_rfl))
          intro ω hω
          apply hG_drift
          have := hAC hω
          simp only [Set.mem_setOf_eq] at this
          have : (K : ℝ) < 𝒵 n ω := by linarith
          exact_mod_cast this.le
  · -- item 4
    intro n _ A hA hAC
    calc ∫⁻ ω in A, (𝒵 (n + 1) ω : ℝ≥0∞) ∂P ≤ ∫⁻ ω in A, G (𝒵 n ω) ∂P := hstep n A hA
      _ ≤ ∫⁻ ω in A, ENNReal.ofReal ((K : ℝ) + Ea.toReal) ∂P := by
          apply setLIntegral_mono measurable_const
          intro ω hω
          have := hAC hω
          simp only [Set.mem_setOf_eq] at this
          have hk : 𝒵 n ω ≤ K := by
            have : (𝒵 n ω : ℝ) < (K : ℝ) + 1 := this
            exact_mod_cast (show (𝒵 n ω : ℝ) ≤ K by
              have h' : ((𝒵 n ω : ℕ) : ℝ) < ((K + 1 : ℕ) : ℝ) := by push_cast; exact this
              exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast h'))
          rw [ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg, ENNReal.ofReal_natCast,
            ENNReal.ofReal_toReal hEa_fin]
          refine (hG_le _).trans ?_
          exact add_le_add (by exact_mod_cast hk) le_rfl
      _ = ENNReal.ofReal ((K : ℝ) + Ea.toReal) * P A := by rw [setLIntegral_const]

/-- **Wald's identity for the hitting time** (nonnegative version). -/
theorem wald_hit (𝒵 : ℕ → Ω → ℕ) (hadapt : ∀ n, Measurable[ltFiltration Z hZ n] (𝒵 n))
    (hhit : ∀ᵐ ω ∂P, ∃ n, 1 ≤ n ∧ 𝒵 n ω = 0) (ψ : β → ℝ≥0∞) :
    ∫⁻ ω, ∑ i ∈ Finset.range (sInf {n : ℕ | 1 ≤ n ∧ 𝒵 n ω = 0}), ψ (Z i ω) ∂P =
      (∫⁻ ω, ψ (Z 0 ω) ∂P) * ∫⁻ ω, ((sInf {n : ℕ | 1 ≤ n ∧ 𝒵 n ω = 0} : ℕ) : ℝ≥0∞) ∂P := by
  set ℱ := ltFiltration Z hZ with hℱ
  set T : Ω → ℕ := fun ω => sInf {n : ℕ | 1 ≤ n ∧ 𝒵 n ω = 0} with hT
  set Gs : ℕ → Set Ω := fun i => {ω | ∀ k, 1 ≤ k → k ≤ i → 𝒵 k ω ≠ 0} with hGs
  have hGm : ∀ i, MeasurableSet[ℱ i] (Gs i) := by
    intro i
    have : Gs i = ⋂ k ∈ Finset.Icc 1 i, {ω | 𝒵 k ω ≠ 0} := by
      ext ω; simp [hGs]
    rw [this]
    refine Finset.measurableSet_biInter _ fun k hk => ?_
    have hk' := (Finset.mem_Icc.1 hk).2
    exact ((hadapt k).mono (ℱ.mono hk') le_rfl) (MeasurableSet.of_discrete (s := {0}ᶜ))
  have hiff : ∀ᵐ ω ∂P, ∀ i, i < T ω ↔ ω ∈ Gs i := by
    filter_upwards [hhit] with ω hω
    intro i
    have hne : {n : ℕ | 1 ≤ n ∧ 𝒵 n ω = 0}.Nonempty := hω
    have hmem := Nat.sInf_mem hne
    simp only [hGs, Set.mem_setOf_eq, hT]
    constructor
    · intro hi k hk1 hki hk0
      have := Nat.sInf_le (show k ∈ {n : ℕ | 1 ≤ n ∧ 𝒵 n ω = 0} from ⟨hk1, hk0⟩)
      omega
    · intro h
      by_contra hle; push_neg at hle
      exact h _ hmem.1 hle hmem.2
  have key : ∀ ψ : β → ℝ≥0∞, ∫⁻ ω, ∑ i ∈ Finset.range (T ω), ψ (Z i ω) ∂P =
      ∑' i, P (Gs i) * ∫⁻ ω, ψ (Z 0 ω) ∂P := by
    intro ψ
    have hae : (fun ω => ∑ i ∈ Finset.range (T ω), ψ (Z i ω)) =ᵐ[P]
        fun ω => ∑' i, (Gs i).indicator (fun ω => ψ (Z i ω)) ω := by
      filter_upwards [hiff] with ω hω
      rw [tsum_eq_sum (s := Finset.range (T ω))]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Set.indicator_of_mem ((hω i).1 (Finset.mem_range.1 hi))]
      · intro i hi
        rw [Set.indicator_of_notMem]
        intro h; exact hi (Finset.mem_range.2 ((hω i).2 h))
    rw [lintegral_congr_ae hae, lintegral_tsum]
    · congr 1; funext i
      have e := lint_indep_set hind hid i (hGm i) (fun _ => 0) measurable_const
        (fun _ z => ψ z)
      refine e.trans ?_
      rw [lintegral_indicator_const ((ℱ.le i) _ (hGm i)), mul_comm]
    · intro i
      exact ((measurable_of_countable ψ).comp (hZ i)).indicator ((ℱ.le i) _ (hGm i))
        |>.aemeasurable
  have hT1 : ∫⁻ ω, (T ω : ℝ≥0∞) ∂P = ∑' i, P (Gs i) := by
    have := key (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, lintegral_const,
      measure_univ] at this
    exact this
  show ∫⁻ ω, ∑ i ∈ Finset.range (T ω), ψ (Z i ω) ∂P = _ * ∫⁻ ω, (T ω : ℝ≥0∞) ∂P
  rw [key, hT1, ← ENNReal.tsum_mul_left]
  congr 1; funext i; ring

end generic

/-! ## Combinatorics of reduced words -/

section words

open Blk

lemma foldl_toSym (os : List Demand) : ∀ s : Reduced,
    (os.map Demand.toSym).foldl Reduced.step s = os.foldl Reduced.fill s := by
  induction os with
  | nil => intro s; rfl
  | cons o os ih =>
    intro s
    simp only [List.map_cons, List.foldl_cons, step_toSym]
    exact ih _

lemma foldl_burgers (bs : List Burger) : ∀ s : Reduced,
    (bs.map Sym.burger).foldl Reduced.step s = ⟨s.orders, s.burgers ++ bs⟩ := by
  induction bs with
  | nil => intro s; simp
  | cons b bs ih =>
    intro s
    simp only [List.map_cons, List.foldl_cons]
    rw [ih]; simp [Reduced.step]

/-- Reduction of `s z` (both reduced): the orders of `z` act on `s`, then the burgers of `z` are
appended. -/
lemma reduce_concat (s z : Reduced) :
    reduce (s.toWord ++ z.toWord) =
      ⟨(z.orders.foldl Reduced.fill s).orders, (z.orders.foldl Reduced.fill s).burgers ++ z.burgers⟩ := by
  have : reduce (s.toWord ++ z.toWord) = z.toWord.foldl Reduced.step (reduce s.toWord) := by
    simp [reduce, List.foldl_append]
  rw [this, reduce_toWord]
  unfold Reduced.toWord
  rw [List.foldl_append, foldl_toSym, foldl_burgers]

lemma count_fill_ord (b : Burger) (os : List Demand) (hos : Demand.flex ∉ os) : ∀ r : Reduced,
    (os.foldl Reduced.fill r).orders.count (.ord b) =
        r.orders.count (.ord b) + (os.count (.ord b) - r.burgers.count b) ∧
    (os.foldl Reduced.fill r).burgers.count b = r.burgers.count b - os.count (.ord b) := by
  induction os with
  | nil => intro r; simp
  | cons o os ih =>
    intro r
    have hne : o ≠ Demand.flex := fun h => hos (by subst h; simp)
    have hos' : Demand.flex ∉ os := fun h => hos (List.mem_cons_of_mem _ h)
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih hos' (r.fill o)
    rw [h1, h2]
    rcases o with b' | _
    · rcases fill_cases r (.ord b') with ⟨hf, hy⟩ | ⟨y, l1, l2, hb, hf, hfy, -⟩
      · rw [hf]
        by_cases hbb : b' = b
        · subst hbb
          have h0 : r.burgers.count b' = 0 := List.count_eq_zero.2 (fun hm => by
            have := hy _ hm; simp [Demand.fills] at this)
          simp [List.count_append, List.count_cons, h0]; omega
        · have : (Demand.ord b' == Demand.ord b) = false := by simp [hbb]
          simp [List.count_append, List.count_cons, hbb]
      · rw [hf]
        simp only [Demand.fills, beq_iff_eq] at hfy
        subst hfy
        rw [hb]
        by_cases hbb : b' = b
        · subst hbb; simp [List.count_append, List.count_cons]; omega
        · simp [List.count_append, List.count_cons, hbb]
    · exact absurd rfl hne

/-- Generalised `e.deltahm`: the number of type-`b` orders when a reduced word `u` is put to the
left of an `F`-free reduced word `v`. -/
lemma count_ord_concat (b : Burger) (u v : Reduced) (hv : Demand.flex ∉ v.orders) :
    (reduce (u.toWord ++ v.toWord)).orders.count (.ord b) =
      (v.orders.count (.ord b) - u.burgers.count b) + u.orders.count (.ord b) := by
  rw [reduce_concat]
  obtain ⟨h1, -⟩ := count_fill_ord b _ hv u
  simp only []; rw [h1]; omega

lemma countH_fill_le (os : List Demand) : ∀ r : Reduced,
    (os.foldl Reduced.fill r).burgers.count Burger.H ≤ r.burgers.count Burger.H - os.count (Demand.ord Burger.H) := by
  induction os with
  | nil => intro r; simp
  | cons o os ih =>
    intro r
    rw [List.foldl_cons]
    refine (ih (r.fill o)).trans ?_
    rcases fill_cases r o with ⟨hf, hy⟩ | ⟨y, l1, l2, hb, hf, hfy, -⟩
    · rw [hf]
      rcases o with (_ | _) | _
      · simp [List.count_cons] <;> omega
      · have h0 : r.burgers.count Burger.H = 0 := List.count_eq_zero.2 (fun hm => by
          have := hy _ hm; simp [Demand.fills] at this)
        simp [List.count_cons, h0]
      · simp [List.count_cons] <;> omega
    · rw [hf]; simp only []; rw [hb]
      rcases o with (_ | _) | _
      · simp only [Demand.fills, beq_iff_eq] at hfy; subst hfy
        simp [List.count_append, List.count_cons] <;> omega
      · simp only [Demand.fills, beq_iff_eq] at hfy; subst hfy
        simp [List.count_append, List.count_cons] <;> omega
      · cases y <;> simp [List.count_append, List.count_cons] <;> omega

/-- Hamburgers of `s z` (`F` can only remove more). -/
lemma countH_concat_le (s z : Reduced) :
    (reduce (s.toWord ++ z.toWord)).burgers.count Burger.H ≤
      (s.burgers.count Burger.H - z.orders.count (Demand.ord Burger.H)) + z.burgers.count Burger.H := by
  rw [reduce_concat]
  simp only [List.count_append]
  have := countH_fill_le z.orders s
  omega

lemma countC_fill_le (os : List Demand) : ∀ r : Reduced, Burger.H ∉ r.burgers →
    Burger.H ∉ (os.foldl Reduced.fill r).burgers ∧
    (os.foldl Reduced.fill r).burgers.count Burger.C ≤
      r.burgers.count Burger.C - (os.count (Demand.ord Burger.C) + os.count .flex) := by
  induction os with
  | nil => intro r hr; simp [hr]
  | cons o os ih =>
    intro r hr
    rw [List.foldl_cons]
    have hr' : Burger.H ∉ (r.fill o).burgers := by
      rcases fill_cases r o with ⟨hf, -⟩ | ⟨y, l1, l2, hb, hf, -, -⟩
      · rw [hf]; exact hr
      · rw [hf]; rw [hb] at hr; simp at hr ⊢; tauto
    obtain ⟨ih1, ih2⟩ := ih (r.fill o) hr'
    refine ⟨ih1, ih2.trans ?_⟩
    rcases fill_cases r o with ⟨hf, hy⟩ | ⟨y, l1, l2, hb, hf, hfy, -⟩
    · rw [hf]
      rcases o with (_ | _) | _
      · have h0 : r.burgers.count Burger.C = 0 := List.count_eq_zero.2 (fun hm => by
          have := hy _ hm; simp [Demand.fills] at this)
        simp [List.count_cons, h0]
      · simp [List.count_cons]
      · have h0 : r.burgers.count Burger.C = 0 := List.count_eq_zero.2 (fun hm => by
          have := hy _ hm; simp [Demand.fills] at this)
        simp [List.count_cons, h0]
    · rw [hf]; simp only []; rw [hb] at hr ⊢
      have hyC : y = .C := by
        cases y
        · rfl
        · simp at hr
      subst hyC
      rcases o with (_ | _) | _
      · simp [List.count_append, List.count_cons]; omega
      · simp [Demand.fills] at hfy
      · simp [List.count_append, List.count_cons]; omega

/-- Cheeseburgers of `s z` when neither has hamburgers. -/
lemma countC_concat_le (s z : Reduced) (hs : Burger.H ∉ s.burgers) :
    (reduce (s.toWord ++ z.toWord)).burgers.count Burger.C ≤
      (s.burgers.count Burger.C - (z.orders.count (Demand.ord Burger.C) + z.orders.count .flex)) +
        z.burgers.count Burger.C := by
  rw [reduce_concat]
  simp only [List.count_append]
  have := (countC_fill_le z.orders s hs).2
  omega

lemma G_fill (os : List Demand) : ∀ r : Reduced,
    (os.foldl Reduced.fill r).orders.count (Demand.ord Burger.H) + (os.foldl Reduced.fill r).orders.count .flex +
        r.burgers.count Burger.H ≤
      (os.foldl Reduced.fill r).burgers.count Burger.H + r.orders.count (Demand.ord Burger.H) +
        r.orders.count .flex + os.count (Demand.ord Burger.H) + os.count .flex := by
  induction os with
  | nil => intro r; simp; omega
  | cons o os ih =>
    intro r
    rw [List.foldl_cons]
    have := ih (r.fill o)
    rcases fill_cases r o with ⟨hf, hy⟩ | ⟨y, l1, l2, hb, hf, hfy, -⟩
    · rw [hf] at this ⊢
      rcases o with (_ | _) | _ <;> simp [List.count_cons, List.count_append] at this ⊢ <;> omega
    · rw [hf] at this ⊢; rw [hb]
      simp only [] at this ⊢
      rcases o with (_ | _) | _
      · simp only [Demand.fills, beq_iff_eq] at hfy; subst hfy
        simp [List.count_cons, List.count_append] at this ⊢ <;> omega
      · simp only [Demand.fills, beq_iff_eq] at hfy; subst hfy
        simp [List.count_cons, List.count_append] at this ⊢ <;> omega
      · cases y <;> simp [List.count_cons, List.count_append] at this ⊢ <;> omega

/-- Superadditivity of `#H - #h - #F`. -/
lemma G_concat (s z : Reduced) :
    (reduce (s.toWord ++ z.toWord)).orders.count (Demand.ord Burger.H) +
        (reduce (s.toWord ++ z.toWord)).orders.count .flex + s.burgers.count Burger.H +
        z.burgers.count Burger.H ≤
      (reduce (s.toWord ++ z.toWord)).burgers.count Burger.H + s.orders.count (Demand.ord Burger.H) +
        s.orders.count .flex + z.orders.count (Demand.ord Burger.H) + z.orders.count .flex := by
  rw [reduce_concat]
  simp only [List.count_append]
  have := G_fill z.orders s
  omega

/-! ### Signed counts for `F`-free words -/

lemma sum_hVal_orders (os : List Demand) :
    (os.map fun o => Sym.hVal o.toSym).sum = -(os.count (Demand.ord Burger.H) : ℤ) := by
  induction os with
  | nil => simp
  | cons o os ih =>
    rw [List.map_cons, List.sum_cons, ih]
    rcases o with (_ | _) | _ <;> simp [Sym.hVal, Demand.toSym, List.count_cons] <;> ring

lemma sum_hVal_burgers (bs : List Burger) :
    (bs.map fun b => Sym.hVal (.burger b)).sum = (bs.count Burger.H : ℤ) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases b <;> simp [Sym.hVal, List.count_cons] <;> ring

lemma sum_cVal_orders (os : List Demand) :
    (os.map fun o => Sym.cVal o.toSym).sum = -(os.count (Demand.ord Burger.C) : ℤ) := by
  induction os with
  | nil => simp
  | cons o os ih =>
    rw [List.map_cons, List.sum_cons, ih]
    rcases o with (_ | _) | _ <;> simp [Sym.cVal, Demand.toSym, List.count_cons] <;> ring

lemma sum_cVal_burgers (bs : List Burger) :
    (bs.map fun b => Sym.cVal (.burger b)).sum = (bs.count Burger.C : ℤ) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases b <;> simp [Sym.cVal, List.count_cons] <;> ring

lemma hsum_red (r : Reduced) :
    sumW Sym.hVal r.toWord = (r.burgers.count Burger.H : ℤ) - r.orders.count (Demand.ord Burger.H) := by
  rw [sumW_toWord, sum_hVal_orders, sum_hVal_burgers]; ring

lemma csum_red (r : Reduced) :
    sumW Sym.cVal r.toWord = (r.burgers.count Burger.C : ℤ) - r.orders.count (Demand.ord Burger.C) := by
  rw [sumW_toWord, sum_cVal_orders, sum_cVal_burgers]; ring

lemma hsum_reduce (w : List Sym) (hw : Sym.flex ∉ w) :
    sumW Sym.hVal (reduce w).toWord = sumW Sym.hVal w :=
  sumW_reduce Sym.hVal (fun x => x ≠ .flex) hf_hVal w (fun x hx h => hw (h ▸ hx))

lemma csum_reduce (w : List Sym) (hw : Sym.flex ∉ w) :
    sumW Sym.cVal (reduce w).toWord = sumW Sym.cVal w :=
  sumW_reduce Sym.cVal (fun x => x ≠ .flex) hf_cVal w (fun x hx h => hw (h ▸ hx))

lemma sumW_append (f : Sym → ℤ) (a b : List Sym) : sumW f (a ++ b) = sumW f a + sumW f b := by
  simp [sumW]

lemma noflex_toWord {r : Reduced} (h : Demand.flex ∉ r.orders) : Sym.flex ∉ r.toWord := by
  rw [mem_toWord_flex]; exact h

/-- `#C - #c` is additive for `F`-free reduced words. -/
lemma cdiff_concat (u v : Reduced) (hu : Demand.flex ∉ u.orders) (hv : Demand.flex ∉ v.orders) :
    (reduce (u.toWord ++ v.toWord)).burgers.count Burger.C + u.orders.count (Demand.ord Burger.C) +
        v.orders.count (Demand.ord Burger.C) =
      (reduce (u.toWord ++ v.toWord)).orders.count (Demand.ord Burger.C) + u.burgers.count Burger.C +
        v.burgers.count Burger.C := by
  have h := csum_reduce (u.toWord ++ v.toWord) (by
    simp only [List.mem_append, not_or]; exact ⟨noflex_toWord hu, noflex_toWord hv⟩)
  rw [sumW_append, csum_red, csum_red, csum_red] at h
  omega

/-- The left record block `V E` (with `V` a burger and `E` `F`-free), hamburger version. -/
lemma hdiff_left (b : Burger) (e : Reduced) (he : Demand.flex ∉ e.orders) :
    (reduce ((reduce [Sym.burger b]).toWord ++ e.toWord)).burgers.count Burger.H +
        e.orders.count (Demand.ord Burger.H) =
      (reduce ((reduce [Sym.burger b]).toWord ++ e.toWord)).orders.count (Demand.ord Burger.H) +
        (if b = .H then 1 else 0) + e.burgers.count Burger.H := by
  have hb : (reduce [Sym.burger b]).toWord = [Sym.burger b] := rfl
  rw [hb]
  have h := hsum_reduce ([Sym.burger b] ++ e.toWord) (by
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨by simp, noflex_toWord he⟩)
  rw [sumW_append, hsum_red, hsum_red] at h
  cases b <;> simp [sumW, Sym.hVal] at h ⊢ <;> omega

lemma cdiff_left (b : Burger) (e : Reduced) (he : Demand.flex ∉ e.orders) :
    (reduce ((reduce [Sym.burger b]).toWord ++ e.toWord)).burgers.count Burger.C +
        e.orders.count (Demand.ord Burger.C) =
      (reduce ((reduce [Sym.burger b]).toWord ++ e.toWord)).orders.count (Demand.ord Burger.C) +
        (if b = .C then 1 else 0) + e.burgers.count Burger.C := by
  have hb : (reduce [Sym.burger b]).toWord = [Sym.burger b] := rfl
  rw [hb]
  have h := csum_reduce ([Sym.burger b] ++ e.toWord) (by
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨by simp, noflex_toWord he⟩)
  rw [sumW_append, csum_red, csum_red] at h
  cases b <;> simp [sumW, Sym.cVal] at h ⊢ <;> omega

/-- The right record block `E V` (with `V` an order and `E` `F`-free): hamburger orders gain at
least `[V = h]` on hamburgers. -/
lemma hdiff_right (v : Sym) (hv : v.isBurger = false) (e : Reduced) (he : Demand.flex ∉ e.orders) :
    (reduce (e.toWord ++ (reduce [v]).toWord)).burgers.count Burger.H + e.orders.count (Demand.ord Burger.H) +
        (if v = .order .H then 1 else 0) ≤
      (reduce (e.toWord ++ (reduce [v]).toWord)).orders.count (Demand.ord Burger.H) +
        e.burgers.count Burger.H := by
  rcases v with b | b | _
  · simp [Sym.isBurger] at hv
  · have hb : (reduce [Sym.order b]).toWord = [Sym.order b] := by
      cases b <;> rfl
    rw [hb]
    have h := hsum_reduce (e.toWord ++ [Sym.order b]) (by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨noflex_toWord he, by simp⟩)
    rw [sumW_append, hsum_red, hsum_red] at h
    cases b <;> simp [sumW, Sym.hVal] at h ⊢ <;> omega
  · have hb : (reduce [Sym.flex]).toWord = [Sym.flex] := rfl
    rw [hb, reduce_snoc, reduce_toWord]
    show (e.fill .flex).burgers.count Burger.H + _ + _ ≤ (e.fill .flex).orders.count (Demand.ord Burger.H) + _
    rcases fill_cases e .flex with ⟨hf, -⟩ | ⟨y, l1, l2, hb', hf, -, -⟩
    · rw [hf]; simp [List.count_append, List.count_cons] <;> omega
    · rw [hf]; simp only []; rw [hb']
      cases y <;> simp [List.count_append, List.count_cons] <;> omega

lemma reduce_single_order (v : Sym) (hv : v.isBurger = false) :
    reduce [v] = ⟨[v.demandOf], []⟩ := by
  rcases v with b | b | _
  · simp [Sym.isBurger] at hv
  · cases b <;> rfl
  · rfl

/-- The `R^H` drift, per right record block. -/
lemma gdiff_right (v : Sym) (hv : v.isBurger = false) (e : Reduced) (he : Demand.flex ∉ e.orders) :
    (reduce (e.toWord ++ (reduce [v]).toWord)).orders.count (Demand.ord Burger.H) +
        (reduce (e.toWord ++ (reduce [v]).toWord)).orders.count .flex + e.burgers.count Burger.H ≤
      (reduce (e.toWord ++ (reduce [v]).toWord)).burgers.count Burger.H + e.orders.count (Demand.ord Burger.H) +
        (if v = .order .H ∨ v = .flex then 1 else 0) := by
  have h := G_concat e (reduce [v])
  have he0 : e.orders.count .flex = 0 := List.count_eq_zero.2 he
  rw [reduce_single_order v hv] at h ⊢
  rcases v with b | b | _
  · simp [Sym.isBurger] at hv
  · cases b <;> simp [Sym.demandOf, he0] at h ⊢ <;> omega
  · simp [Sym.demandOf, he0] at h ⊢; omega

/-! ### Some explicit words -/

lemma reduce_rep_burgers (b : Burger) (m : ℕ) :
    reduce (List.replicate m (Sym.burger b)) = ⟨[], List.replicate m b⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ', reduce_snoc, ih]
    simp [Reduced.step, List.replicate_succ']

lemma reduce_rep_bo (b b' : Burger) (hbb : b ≠ b') (m j : ℕ) :
    reduce (List.replicate m (Sym.burger b) ++ List.replicate j (Sym.order b')) =
      ⟨List.replicate j (.ord b'), List.replicate m b⟩ := by
  induction j with
  | zero => simp [reduce_rep_burgers]
  | succ j ih =>
    rw [List.replicate_succ', ← List.append_assoc, reduce_snoc, ih]
    show Reduced.fill _ (.ord b') = _
    unfold Reduced.fill
    rw [extractLast_eq_none]
    · simp [List.replicate_succ']
    · intro y hy
      rw [List.eq_of_mem_replicate hy]
      simp [Demand.fills, Ne.symm hbb]

lemma stepLeft_H (j m : ℕ) :
    reduce (Sym.burger .H :: (⟨List.replicate (j + 1) (Demand.ord Burger.H), List.replicate m .C⟩ : Reduced).toWord)
      = ⟨List.replicate j (Demand.ord Burger.H), List.replicate m .C⟩ := by
  rw [← stepLeft_reduce, reduce_toWord]
  simp [Reduced.stepLeft, List.replicate_succ, extractFirst, Demand.fills]

lemma step_h (j m : ℕ) :
    reduce ((⟨List.replicate m (Demand.ord Burger.C), List.replicate (j + 1) .H⟩ : Reduced).toWord ++
        [Sym.order .H]) = ⟨List.replicate m (Demand.ord Burger.C), List.replicate j .H⟩ := by
  rw [reduce_snoc, reduce_toWord]
  show Reduced.fill _ (Demand.ord Burger.H) = _
  unfold Reduced.fill
  rw [List.replicate_succ']
  have : extractLast (Demand.ord .H).fills (List.replicate j Burger.H ++ [Burger.H]) =
      some (.H, List.replicate j .H) := by
    induction j with
    | zero => simp [extractLast, Demand.fills]
    | succ j ih =>
      rw [List.replicate_succ, List.cons_append]
      simp only [extractLast, ih]
  rw [this]

lemma cntW_rep (n : ℕ) (s : Sym) : cntW (List.replicate n s) = n * s.cnt := by
  induction n with
  | zero => simp [cntW]
  | succ n ih =>
    rw [List.replicate_succ, show cntW (s :: List.replicate n s) = s.cnt + cntW (List.replicate n s)
      by simp [cntW], ih]; push_cast; ring

end words

/-! ## Block chains on `Seq` -/

section chains

open Blk

/-- The `k`-th left block (reduced, in `X` order). -/
def zL (P : List Sym → Prop) (k : ℕ) (X : Seq) : Reduced := reduce (blk P k (ZL X)).reverse

/-- The reduced concatenation of the first `n` left blocks. -/
def sL (P : List Sym → Prop) (n : ℕ) (X : Seq) : Reduced :=
  reduce (pre (start P n (ZL X)) (ZL X)).reverse

/-- The `k`-th right block (reduced). -/
def zR (P : List Sym → Prop) (k : ℕ) (X : Seq) : Reduced := reduce (blk P k (ZR X))

/-- The reduced concatenation of the first `n` right blocks. -/
def sR (P : List Sym → Prop) (n : ℕ) (X : Seq) : Reduced := reduce (pre (start P n (ZR X)) (ZR X))

variable {P : List Sym → Prop}

lemma pre_start_succ {E : Type*} (P : List E → Prop) (n : ℕ) (ω : ℕ → E) :
    pre (start P (n + 1) ω) ω = pre (start P n ω) ω ++ blk P n ω := by
  rw [start_succ', pre_add]; rfl

lemma sL_zero (X : Seq) : sL P 0 X = Reduced.empty := rfl
lemma sR_zero (X : Seq) : sR P 0 X = Reduced.empty := rfl

lemma sL_succ (n : ℕ) (X : Seq) :
    sL P (n + 1) X = reduce ((zL P n X).toWord ++ (sL P n X).toWord) := by
  unfold sL zL; rw [pre_start_succ, List.reverse_append]; exact reduce_append_eq _ _

lemma sR_succ (n : ℕ) (X : Seq) :
    sR P (n + 1) X = reduce ((sR P n X).toWord ++ (zR P n X).toWord) := by
  unfold sR zR; rw [pre_start_succ]; exact reduce_append_eq _ _

lemma meas_zL (P : List Sym → Prop) (k : ℕ) : Measurable (zL P k) :=
  meas_ZL_blk P k (fun w => reduce w.reverse)

lemma meas_zR (P : List Sym → Prop) (k : ℕ) : Measurable (zR P k) :=
  fun t _ => measurable_ZR (ms_blk k (reduce ⁻¹' t))

lemma iid_zL (p : unitInterval) (hD : ∀ᵐ X ∂(mu p), ZL X ∈ Dset P) :
    iIndepFun (zL P) (mu p) ∧ (∀ k, IdentDistrib (zL P k) (zL P 0) (mu p) (mu p)) ∧
      ∀ᵐ X ∂(mu p), AllD P (ZL X) :=
  iid_blocks (symLaw p) ZL measurable_ZL (map_ZL p) hD (fun w => reduce w.reverse)

lemma iid_zR (p : unitInterval) (hD : ∀ᵐ X ∂(mu p), ZR X ∈ Dset P) :
    iIndepFun (zR P) (mu p) ∧ (∀ k, IdentDistrib (zR P k) (zR P 0) (mu p) (mu p)) ∧
      ∀ᵐ X ∂(mu p), AllD P (ZR X) :=
  iid_blocks (symLaw p) ZR measurable_ZR (map_ZR p) hD reduce

lemma adapted_sL (P : List Sym → Prop) :
    ∀ n, Measurable[ltFiltration (zL P) (meas_zL P) n] (sL P n) :=
  adapted_rec (sL P) Reduced.empty (fun _ => rfl) (fun s z => reduce (z.toWord ++ s.toWord))
    (fun n X => sL_succ n X)

lemma adapted_sR (P : List Sym → Prop) :
    ∀ n, Measurable[ltFiltration (zR P) (meas_zR P) n] (sR P n) :=
  adapted_rec (sR P) Reduced.empty (fun _ => rfl) (fun s z => reduce (s.toWord ++ z.toWord))
    (fun n X => sR_succ n X)

lemma adapted_of {γ : Type*} {Z : ℕ → Seq → γ} [MeasurableSpace γ] {hZ : ∀ i, Measurable (Z i)}
    {S : ℕ → Seq → Reduced} (hS : ∀ n, Measurable[ltFiltration Z hZ n] (S n)) (V : Reduced → ℕ) :
    ∀ n, Measurable[ltFiltration Z hZ n] (fun X => V (S n X)) :=
  fun n => (measurable_of_countable V).comp (hS n)

/-! ### Lengths -/

lemma length_step_le (r : Reduced) (x : Sym) : (r.step x).length ≤ r.length + 1 := by
  cases x with
  | burger b => simp [Reduced.step, Reduced.length]; omega
  | order b =>
    show (r.fill _).length ≤ _
    rcases fill_cases r (.ord b) with ⟨hf, -⟩ | ⟨y, l1, l2, hb, hf, -, -⟩
    · rw [hf]; simp [Reduced.length]; omega
    · rw [hf]; simp [Reduced.length, hb]; omega
  | flex =>
    show (r.fill _).length ≤ _
    rcases fill_cases r .flex with ⟨hf, -⟩ | ⟨y, l1, l2, hb, hf, -, -⟩
    · rw [hf]; simp [Reduced.length]; omega
    · rw [hf]; simp [Reduced.length, hb]; omega

lemma reduce_length_le (w : List Sym) : (reduce w).length ≤ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [reduce, Reduced.empty, Reduced.length]
  | append_singleton w x ih =>
    rw [reduce_snoc]; simp only [List.length_append, List.length_singleton]
    exact (length_step_le _ _).trans (by omega)

lemma toWord_length (r : Reduced) : r.toWord.length = r.length := by
  simp [Reduced.toWord, Reduced.length]

lemma concat_length_le (u v : Reduced) :
    (reduce (u.toWord ++ v.toWord)).length ≤ u.length + v.length := by
  refine (reduce_length_le _).trans ?_
  simp [toWord_length]

lemma sL_length_le (P : List Sym → Prop) (X : Seq) :
    ∀ n, (sL P n X).length ≤ ∑ i ∈ Finset.range n, (zL P i X).length := by
  intro n
  induction n with
  | zero => simp [sL_zero, Reduced.empty, Reduced.length]
  | succ n ih =>
    rw [sL_succ, Finset.sum_range_succ]
    refine (concat_length_le _ _).trans ?_
    omega

lemma sR_length_le (P : List Sym → Prop) (X : Seq) :
    ∀ n, (sR P n X).length ≤ ∑ i ∈ Finset.range n, (zR P i X).length := by
  intro n
  induction n with
  | zero => simp [sR_zero, Reduced.empty, Reduced.length]
  | succ n ih =>
    rw [sR_succ, Finset.sum_range_succ]
    refine (concat_length_le _ _).trans ?_
    omega

/-! ### Records -/

lemma rec_blk0 (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) {ω : ℕ → Sym} (hD : ω ∈ Dset (Pc σ)) :
    isRec σ (blk0 (Pc σ) ω) := by
  have hP0 : ¬ Pc σ [] := Pc_nil σ (by rcases hσ with rfl | rfl <;> norm_num)
  obtain ⟨htP, htmin⟩ := tau_spec hD
  have htP' : Wf ω (tau (Pc σ) ω) = σ := htP
  unfold blk0
  rw [isRec_pre]
  refine ⟨(tau_pos hP0 hD).ne', fun k hk => ?_⟩
  rw [htP']
  by_contra hcon
  push_neg at hcon
  rcases hσ with rfl | rfl
  · obtain ⟨i, hi, e⟩ := ivt_up (Wf ω) (Wf_zero ω) (Wf_step ω) 1 (by norm_num) k (by linarith)
    exact htmin i (by omega) e
  · obtain ⟨i, hi, e⟩ := ivt_dn (Wf ω) (Wf_zero ω) (Wf_step ω) (-1) (by norm_num) k (by linarith)
    exact htmin i (by omega) e

lemma rec_start (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) {ω : ℕ → Sym} (hA : AllD (Pc σ) ω) :
    ∀ n, 1 ≤ n → isRec σ (pre (start (Pc σ) n ω) ω) := by
  have hP0 : ¬ Pc σ [] := Pc_nil σ (by rcases hσ with rfl | rfl <;> norm_num)
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pre_start_succ]
    have hb : isRec σ (blk (Pc σ) n ω) := rec_blk0 σ hσ (hA n)
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simpa [start, pre] using hb
    · rw [ren_rec σ _ _ (ih hpos) hb.1]; exact hb

lemma rec_iff_start (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) {ω : ℕ → Sym} (hA : AllD (Pc σ) ω) (m : ℕ) :
    isRec σ (pre m ω) ↔ ∃ n, 1 ≤ n ∧ m = start (Pc σ) n ω := by
  constructor
  · intro h
    rw [isRec_pre] at h
    obtain ⟨hm0, hrec⟩ := h
    have hpos : 0 < σ * Wf ω m := by
      have := hrec 0 (by omega); rwa [Wf_zero, mul_zero] at this
    set n := (σ * Wf ω m).toNat with hn
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hWm : Wf ω m = n * σ := by
      rw [hn, Int.toNat_of_nonneg hpos.le]
      calc Wf ω m = (σ * σ) * Wf ω m := by rw [hσ2, one_mul]
        _ = _ := by ring
    obtain ⟨h1, h2⟩ := start_hit σ hσ n ω hA
    refine ⟨n, by omega, ?_⟩
    rcases lt_trichotomy m (start (Pc σ) n ω) with hlt | heq | hgt
    · exact absurd hWm (h2 m hlt)
    · exact heq
    · have := hrec _ hgt
      rw [h1, hWm] at this
      linarith
  · rintro ⟨n, hn, rfl⟩
    exact rec_start σ hσ hA n hn

lemma start_mono {E : Type*} {P : List E → Prop} (hP0 : ¬ P []) {ω : ℕ → E} (hA : AllD P ω)
    {a b : ℕ} (h : a ≤ b) : start P a ω ≤ start P b ω :=
  (start_strictMono hP0 hA).monotone h

/-- The second-level block is the concatenation of first-level blocks up to the hitting time. -/
lemma tau_two_level (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) {Q R : List Sym → Prop} {ω : ℕ → Sym}
    (hA : AllD (Pc σ) ω) (hQ : ∀ m, Q (pre m ω) ↔ isRec σ (pre m ω) ∧ R (pre m ω))
    {T : ℕ} (hT1 : 1 ≤ T) (hTR : R (pre (start (Pc σ) T ω) ω))
    (hTmin : ∀ n, 1 ≤ n → R (pre (start (Pc σ) n ω) ω) → T ≤ n) :
    ω ∈ Dset Q ∧ tau Q ω = start (Pc σ) T ω := by
  have hP0 : ¬ Pc σ [] := Pc_nil σ (by rcases hσ with rfl | rfl <;> norm_num)
  have hQT : Q (pre (start (Pc σ) T ω) ω) := (hQ _).2 ⟨rec_start σ hσ hA T hT1, hTR⟩
  have hD : ω ∈ Dset Q := ⟨_, hQT⟩
  refine ⟨hD, (tau_eq_iff hD _).2 ⟨hQT, fun m hm hQm => ?_⟩⟩
  obtain ⟨hrec, hR⟩ := (hQ m).1 hQm
  obtain ⟨n, hn, rfl⟩ := (rec_iff_start σ hσ hA m).1 hrec
  have := hTmin n hn hR
  have := start_mono hP0 hA this
  omega

end chains

/-! ## Laws of the record blocks -/

section law

open Blk

variable (p : unitInterval)

/-- The left record block `V E`, reduced. -/
def phiL (v : Sym) (e : Reduced) : Reduced := reduce ((reduce [v]).toWord ++ e.toWord)

/-- The right record block `E V`, reduced. -/
def phiR (v : Sym) (e : Reduced) : Reduced := reduce (e.toWord ++ (reduce [v]).toWord)

lemma exc_aem : AEMeasurable excursion (mu p) :=
  (measurable_Ex id).aemeasurable.congr (exc_ae p).symm

lemma allL (p : unitInterval) : ∀ᵐ X ∂(mu p), AllD (Pc 1) (ZL X) :=
  (iid_blocks (symLaw p) (P := Pc 1) ZL measurable_ZL (map_ZL p) (hD_L p) gL).2.2

lemma allR (p : unitInterval) : ∀ᵐ X ∂(mu p), AllD (Pc (-1)) (ZR X) :=
  (iid_blocks (symLaw p) (P := Pc (-1)) ZR measurable_ZR (map_ZR p) (hD_R p) gR).2.2

lemma blk_ne_nil {σ : ℤ} (hσ : σ ≠ 0) {ω : ℕ → Sym} (hA : AllD (Pc σ) ω) (k : ℕ) :
    blk (Pc σ) k ω ≠ [] := by
  have := tau_pos (Pc_nil σ hσ) (hA k); unfold blk blk0; exact pre_ne_nil _ this.ne'

lemma zL0_ae : ∀ᵐ X ∂(mu p),
    zL (Pc 1) 0 X = phiL (recordPair X (.inl 0)).1 (recordPair X (.inl 0)).2 := by
  filter_upwards [allL p] with X hX
  rw [recordPair_L X hX 0]
  have hne := blk_ne_nil (by norm_num) hX 0
  unfold zL phiL gL lastD
  conv_lhs => rw [← List.dropLast_concat_getLast hne]
  rw [List.reverse_append, List.reverse_singleton, List.getLast?_eq_getLast hne, Option.getD_some,
    reduce_append_eq]

lemma zR0_ae : ∀ᵐ X ∂(mu p),
    zR (Pc (-1)) 0 X = phiR (recordPair X (.inr 0)).1 (recordPair X (.inr 0)).2 := by
  filter_upwards [allR p] with X hX
  rw [recordPair_R X hX 0]
  have hne := blk_ne_nil (by norm_num) hX 0
  unfold zR phiR gR lastD
  conv_lhs => rw [← List.dropLast_concat_getLast hne]
  rw [List.getLast?_eq_getLast hne, Option.getD_some, reduce_append_eq]

lemma lint_zL0 (f : Reduced → ℝ≥0∞) :
    ∫⁻ X, f (zL (Pc 1) 0 X) ∂(mu p) =
      2⁻¹ * ∫⁻ X, f (phiL (.burger .C) (excursion X)) ∂(mu p) +
        2⁻¹ * ∫⁻ X, f (phiL (.burger .H) (excursion X)) ∂(mu p) := by
  have hlaw := (excursion_decomposition p).2.1 0
  have hrp : AEMeasurable (fun X => recordPair X (.inl 0)) (mu p) :=
    (meas_ZL_blk (Pc 1) 0 gL).aemeasurable.congr (by
      filter_upwards [allL p] with X hX; exact (recordPair_L X hX 0).symm)
  calc ∫⁻ X, f (zL (Pc 1) 0 X) ∂(mu p)
      = ∫⁻ X, (fun x : Sym × Reduced => f (phiL x.1 x.2)) (recordPair X (.inl 0)) ∂(mu p) :=
        lintegral_congr_ae ((zL0_ae p).mono fun X h => by simp only [h])
    _ = ∫⁻ x, f (phiL x.1 x.2) ∂((mu p).map fun X => recordPair X (.inl 0)) :=
        (lintegral_map' (f := fun x : Sym × Reduced => f (phiL x.1 x.2))
          (g := fun X => recordPair X (.inl 0)) (measurable_of_countable _).aemeasurable hrp).symm
    _ = ∫⁻ x, f (phiL x.1 x.2) ∂(burgerUnifLaw.prod ((mu p).map excursion)) := by rw [hlaw]
    _ = ∫⁻ v, ∫⁻ e, f (phiL v e) ∂((mu p).map excursion) ∂burgerUnifLaw :=
        lintegral_prod (fun x : Sym × Reduced => f (phiL x.1 x.2))
          (measurable_of_countable _).aemeasurable
    _ = _ := by
        simp only [burgerUnifLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
        rw [lintegral_map' (f := fun e => f (phiL (.burger .C) e)) (g := excursion)
            (measurable_of_countable _).aemeasurable (exc_aem p),
          lintegral_map' (f := fun e => f (phiL (.burger .H) e)) (g := excursion)
            (measurable_of_countable _).aemeasurable (exc_aem p)]
        norm_num

lemma lint_zR0 (f : Reduced → ℝ≥0∞) :
    ∫⁻ X, f (zR (Pc (-1)) 0 X) ∂(mu p) =
      ENNReal.ofReal ((1 - p) / 2) * ∫⁻ X, f (phiR (.order .H) (excursion X)) ∂(mu p) +
        ENNReal.ofReal ((1 - p) / 2) * ∫⁻ X, f (phiR (.order .C) (excursion X)) ∂(mu p) +
        ENNReal.ofReal p * ∫⁻ X, f (phiR .flex (excursion X)) ∂(mu p) := by
  have hlaw := (excursion_decomposition p).2.2 0
  have hrp : AEMeasurable (fun X => recordPair X (.inr 0)) (mu p) :=
    (show Measurable (fun X => gR (blk (Pc (-1)) 0 (ZR X))) from
      fun t _ => measurable_ZR (ms_blk 0 (gR ⁻¹' t))).aemeasurable.congr (by
      filter_upwards [allR p] with X hX; exact (recordPair_R X hX 0).symm)
  calc ∫⁻ X, f (zR (Pc (-1)) 0 X) ∂(mu p)
      = ∫⁻ X, (fun x : Sym × Reduced => f (phiR x.1 x.2)) (recordPair X (.inr 0)) ∂(mu p) :=
        lintegral_congr_ae ((zR0_ae p).mono fun X h => by simp only [h])
    _ = ∫⁻ x, f (phiR x.1 x.2) ∂((mu p).map fun X => recordPair X (.inr 0)) :=
        (lintegral_map' (f := fun x : Sym × Reduced => f (phiR x.1 x.2))
          (g := fun X => recordPair X (.inr 0)) (measurable_of_countable _).aemeasurable hrp).symm
    _ = ∫⁻ x, f (phiR x.1 x.2) ∂((recordOrderLaw p).prod ((mu p).map excursion)) := by rw [hlaw]
    _ = ∫⁻ v, ∫⁻ e, f (phiR v e) ∂((mu p).map excursion) ∂(recordOrderLaw p) :=
        lintegral_prod (fun x : Sym × Reduced => f (phiR x.1 x.2))
          (measurable_of_countable _).aemeasurable
    _ = _ := by
        simp only [recordOrderLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
        rw [lintegral_map' (f := fun e => f (phiR (.order .H) e)) (g := excursion)
            (measurable_of_countable _).aemeasurable (exc_aem p),
          lintegral_map' (f := fun e => f (phiR (.order .C) e)) (g := excursion)
            (measurable_of_countable _).aemeasurable (exc_aem p),
          lintegral_map' (f := fun e => f (phiR .flex e)) (g := excursion)
            (measurable_of_countable _).aemeasurable (exc_aem p)]
        simp only [smul_eq_mul]

lemma exc_noflex : ∀ᵐ X ∂(mu p), Demand.flex ∉ (excursion X).orders := by
  filter_upwards [record_times_finite_ae p 0] with X hX
  obtain ⟨j, hj1, hj⟩ := hX.1
  have hK : ∃ k : ℕ, cntW (segment X 1 (k + 1)) < 0 := by
    refine ⟨j - 1, ?_⟩
    rw [show ((j - 1 : ℕ) : ℤ) + 1 = (j : ℤ) by omega, hj]; norm_num
  rw [← mem_toWord_flex]; exact excursion_no_flex X hK

lemma count_toWord_b (r : Reduced) (b : Burger) : r.toWord.count (.burger b) = r.burgers.count b := by
  unfold Reduced.toWord
  rw [List.count_append]
  have h1 : (r.orders.map Demand.toSym).count (.burger b) = 0 := List.count_eq_zero.2 (by
    simp only [List.mem_map, not_exists, not_and]
    intro x _ h; exact burger_ne_toSym b x h.symm)
  rw [h1, zero_add]
  exact List.count_map_of_injective _ _ (fun _ _ h => Sym.burger.inj h) _

lemma count_toWord_o (r : Reduced) (b : Burger) :
    r.toWord.count (.order b) = r.orders.count (.ord b) := by
  unfold Reduced.toWord
  rw [List.count_append]
  have h1 : (r.burgers.map Sym.burger).count (.order b) = 0 := List.count_eq_zero.2 (by
    simp)
  rw [h1, add_zero]
  have := List.count_map_of_injective r.orders Demand.toSym
    (fun x y h => toSym_inj'.1 h) (.ord b)
  simpa [Demand.toSym] using this

/-- The four letter counts of `E` have the same mean `E|E|/4` (no finiteness needed). -/
lemma exc_counts : ∀ s ∈ ({.burger .C, .burger .H, .order .C, .order .H} : Finset Sym),
    ∫⁻ X, (((excursion X).toWord.count s : ℕ) : ℝ≥0∞) ∂(mu p) =
      (∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p)) / 4 := by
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
  have hK : ∀ᵐ X ∂(mu p), ∃ k : ℕ, cntW (segment X 1 (k + 1)) < 0 := by
    filter_upwards [record_times_finite_ae p 0] with X hX
    obtain ⟨j, hj1, hj⟩ := hX.1
    refine ⟨j - 1, ?_⟩
    rw [show ((j - 1 : ℕ) : ℤ) + 1 = (j : ℤ) by omega, hj]; norm_num
  have hbal : ∀ᵐ X ∂(mu p), cnt (.burger .C) X + cnt (.burger .H) X =
      cnt (.order .C) X + cnt (.order .H) X := by
    filter_upwards [hK, exc_ae p, allR p] with X hKX hEX hRX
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

/-- The four counts as burger/order counts of `E`. -/
lemma exc_counts' (b : Burger) :
    ∫⁻ X, ((excursion X).burgers.count b : ℝ≥0∞) ∂(mu p) =
        (∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p)) / 4 ∧
      ∫⁻ X, ((excursion X).orders.count (.ord b) : ℝ≥0∞) ∂(mu p) =
        (∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p)) / 4 := by
  have h := exc_counts p
  simp only [← count_toWord_b, ← count_toWord_o]
  cases b
  · exact ⟨h _ (by simp), h _ (by simp)⟩
  · exact ⟨h _ (by simp), h _ (by simp)⟩

/-! ### Probabilities of prefixes -/

lemma mm_pre_eq {E : Type*} [MeasurableSpace E] [DiscreteMeasurableSpace E] [Countable E]
    (ν : Measure E) [IsProbabilityMeasure ν] :
    ∀ w : List E, mm ν {ω | pre w.length ω = w} = (w.map fun s => ν {s}).prod := by
  intro w
  induction w using List.reverseRecOn with
  | nil => simp [pre]
  | append_singleton w x ih =>
    have hset : {ω : ℕ → E | pre (w ++ [x]).length ω = w ++ [x]} =
        {ω | pre w.length ω ∈ ({w} : Set (List E))} ∩ (sh w.length) ⁻¹' {ω' | ω' 0 = x} := by
      ext ω
      simp only [List.length_append, List.length_singleton, pre_succ, Set.mem_setOf_eq,
        Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_preimage, sh, Nat.add_zero]
      constructor
      · intro h
        have := List.append_inj' h rfl
        exact ⟨this.1, List.singleton_inj.1 this.2⟩
      · rintro ⟨h1, h2⟩; rw [h1, h2]
    have hC : MeasurableSet {ω' : ℕ → E | ω' 0 = x} :=
      show MeasurableSet ((fun ω' : ℕ → E => ω' 0) ⁻¹' {x}) from
        (measurable_pi_apply (X := fun _ : ℕ => E) 0) (measurableSet_singleton x)
    rw [hset, indep_pre_sh ν _ _ hC]
    have h0 := mm_coord0 ν {x}
    simp only [Set.mem_singleton_iff] at h0
    rw [h0, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← ih]; rfl

lemma muL_pre (w : List Sym) :
    mu p {X | pre w.length (ZL X) = w} = (w.map fun s => symLaw p {s}).prod := by
  rw [show {X | pre w.length (ZL X) = w} = ZL ⁻¹' {ω | pre w.length ω ∈ ({w} : Set _)} by
      ext; simp,
    ← Measure.map_apply measurable_ZL (ms_pre _ _), map_ZL]
  simpa using mm_pre_eq (symLaw p) w

lemma muR_pre (w : List Sym) :
    mu p {X | pre w.length (ZR X) = w} = (w.map fun s => symLaw p {s}).prod := by
  rw [show {X | pre w.length (ZR X) = w} = ZR ⁻¹' {ω | pre w.length ω ∈ ({w} : Set _)} by
      ext; simp,
    ← Measure.map_apply measurable_ZR (ms_pre _ _), map_ZR]
  simpa using mm_pre_eq (symLaw p) w

lemma symLaw_single (s : Sym) : symLaw p {s} = ENNReal.ofReal (symWeight (p : ℝ) s) := by
  cases s with
  | burger b => cases b <;> simp [symLaw, symWeight, Measure.dirac_apply, Set.indicator]
  | order b => cases b <;> simp [symLaw, symWeight, Measure.dirac_apply, Set.indicator]
  | flex => simp [symLaw, symWeight, Measure.dirac_apply, Set.indicator]

lemma prod_pos_of (w : List Sym) (hw : ∀ s ∈ w, 0 < symLaw p {s}) :
    0 < (w.map fun s => symLaw p {s}).prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons]
    exact ENNReal.mul_pos (hw a (by simp)).ne' (ih fun s hs => hw s (by simp [hs])).ne'

lemma symLaw_pos (hp : (p : ℝ) < 1) (s : Sym) (hs : s ≠ .flex) : 0 < symLaw p {s} := by
  rw [symLaw_single]
  apply ENNReal.ofReal_pos.2
  rcases s with b | b | _
  · simp [symWeight]
  · simp only [symWeight]; linarith
  · exact absurd rfl hs

lemma blk0_of_prefix {E : Type*} {Q : List E → Prop} {ω : ℕ → E} {w : List E}
    (hw : pre w.length ω = w) (hT : w ∈ Tset Q w.length) : ω ∈ Dset Q ∧ blk0 Q ω = w := by
  obtain ⟨hD, ht⟩ := tau_of_T (show pre w.length ω ∈ Tset Q w.length by rw [hw]; exact hT)
  exact ⟨hD, by unfold blk0; rw [ht, hw]⟩

end law

/-! ## L6, first-level left chain: `(1) → (2)` -/

section L1

open Blk

variable (p : unitInterval)

lemma ennreal_cancel {x y q : ℝ≥0∞} (hq : q ≠ ∞) (h : x + q = y + q) : x = y := by
  have := congrArg (· - q) h
  simpa [ENNReal.add_sub_cancel_right hq] using this

lemma aem_exc (g : Reduced → ℝ≥0∞) : AEMeasurable (fun X => g (excursion X)) (mu p) :=
  (measurable_of_countable g).comp_aemeasurable (exc_aem p)

lemma lint_exc_add (g h : Reduced → ℝ≥0∞) :
    ∫⁻ X, (g (excursion X) + h (excursion X)) ∂(mu p) =
      ∫⁻ X, g (excursion X) ∂(mu p) + ∫⁻ X, h (excursion X) ∂(mu p) :=
  lintegral_add_left' (aem_exc p g) _

lemma sInf_pre_succ {E : Type*} {Q : List E → Prop} (hQ0 : ¬ Q []) {ω : ℕ → E}
    (hD : ω ∈ Dset Q) : sInf {j | Q (pre (j + 1) ω)} + 1 = tau Q ω := by
  obtain ⟨h1, h2⟩ := tau_spec hD
  have hpos := tau_pos hQ0 hD
  have hmem : tau Q ω - 1 ∈ {j | Q (pre (j + 1) ω)} := by
    show Q (pre (tau Q ω - 1 + 1) ω); rwa [Nat.sub_add_cancel hpos]
  have hle := Nat.sInf_le hmem
  have hge : tau Q ω - 1 ≤ sInf {j | Q (pre (j + 1) ω)} := by
    apply le_csInf ⟨_, hmem⟩
    intro j hj
    by_contra h; exact h2 (j + 1) (by omega) hj
  omega

lemma sInf_pre {E : Type*} {Q : List E → Prop} {ω : ℕ → E}
    (hD : ω ∈ Dset Q) : sInf {j | Q (pre j ω)} = tau Q ω := by
  obtain ⟨h1, h2⟩ := tau_spec hD
  have hmem : tau Q ω ∈ {j | Q (pre j ω)} := h1
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  intro j hj
  by_contra h; exact h2 j (by omega) hj

/-- The hamburger-order count of `X(-L_n, 0)`. -/
def ZL1 (n : ℕ) (X : Seq) : ℕ := (sL (Pc 1) n X).orders.count (Demand.ord Burger.H)

/-- The first `n ≥ 1` with `ZL1 n = 0`, so that `L^H_1 = L_{TL1}`. -/
def TL1 (X : Seq) : ℕ := sInf {n : ℕ | 1 ≤ n ∧ ZL1 n X = 0}

lemma noflex_sL1 {X : Seq} (hA : AllD (Pc 1) (ZL X)) (n : ℕ) :
    Demand.flex ∉ (sL (Pc 1) n X).orders := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sL_zero, Reduced.empty]
  · exact noflex_of_rec _ (rec_start 1 (Or.inl rfl) hA n hn)

lemma ZL1_rec {X : Seq} (hA : AllD (Pc 1) (ZL X)) (n : ℕ) :
    ZL1 (n + 1) X = (ZL1 n X - (zL (Pc 1) n X).burgers.count Burger.H) +
      (zL (Pc 1) n X).orders.count (Demand.ord Burger.H) := by
  unfold ZL1; rw [sL_succ, count_ord_concat .H _ _ (noflex_sL1 hA n)]

lemma iidL1 : iIndepFun (zL (Pc 1)) (mu p) ∧
    (∀ k, IdentDistrib (zL (Pc 1) k) (zL (Pc 1) 0) (mu p) (mu p)) :=
  ⟨(iid_zL p (hD_L p)).1, (iid_zL p (hD_L p)).2.1⟩

lemma adaptedZL1 : ∀ n, Measurable[ltFiltration (zL (Pc 1)) (meas_zL (Pc 1)) n] (ZL1 n) :=
  fun n => adapted_of (adapted_sL (Pc 1)) (fun r : Reduced => r.orders.count (Demand.ord Burger.H)) n

lemma phiL_length (b : Sym) (e : Reduced) : (phiL b e).length ≤ 1 + e.length := by
  refine (concat_length_le _ _).trans ?_
  have := reduce_length_le [b]
  simp at this; omega

lemma lint_zL0_length (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    ∫⁻ X, ((zL (Pc 1) 0 X).length : ℝ≥0∞) ∂(mu p) < ∞ := by
  rw [lint_zL0 p (fun r => (r.length : ℝ≥0∞))]
  have hb : ∀ b, ∫⁻ X, ((phiL b (excursion X)).length : ℝ≥0∞) ∂(mu p) < ∞ := by
    intro b
    calc ∫⁻ X, ((phiL b (excursion X)).length : ℝ≥0∞) ∂(mu p)
        ≤ ∫⁻ X, (1 + ((excursion X).length : ℝ≥0∞)) ∂(mu p) := by
          apply lintegral_mono; intro X; dsimp only; exact_mod_cast phiL_length b _
      _ = 1 + ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) := by
          rw [lintegral_add_left measurable_const]; simp
      _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hE⟩
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) (hb _),
    ENNReal.mul_lt_top (by norm_num) (hb _)⟩

/-- Means of signed counts over the left record block: `E[#b(z) - #b-orders(z)] = 1/2`. -/
lemma lint_zL0_diff (b : Burger) (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    ∫⁻ X, ((zL (Pc 1) 0 X).burgers.count b : ℝ≥0∞) ∂(mu p) =
        ∫⁻ X, ((zL (Pc 1) 0 X).orders.count (.ord b) : ℝ≥0∞) ∂(mu p) + 2⁻¹ ∧
      ∫⁻ X, ((zL (Pc 1) 0 X).orders.count (.ord b) : ℝ≥0∞) ∂(mu p) < ∞ := by
  set q := (∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p)) / 4 with hq
  have hqfin : q ≠ ∞ := (ENNReal.div_lt_top hE.ne (by norm_num)).ne
  obtain ⟨hB, hO⟩ := exc_counts' p b
  -- per letter `v`, the pointwise identity
  have key : ∀ v : Burger, ∫⁻ X, ((phiL (.burger v) (excursion X)).burgers.count b : ℝ≥0∞) ∂(mu p)
      = ∫⁻ X, ((phiL (.burger v) (excursion X)).orders.count (.ord b) : ℝ≥0∞) ∂(mu p) +
        (if v = b then 1 else 0) := by
    intro v
    have hpt : ∀ᵐ X ∂(mu p),
        ((phiL (.burger v) (excursion X)).burgers.count b : ℝ≥0∞) +
            ((excursion X).orders.count (.ord b) : ℝ≥0∞) =
          ((phiL (.burger v) (excursion X)).orders.count (.ord b) : ℝ≥0∞) +
            (if v = b then 1 else 0) + ((excursion X).burgers.count b : ℝ≥0∞) := by
      filter_upwards [exc_noflex p] with X hX
      unfold phiL
      cases b
      · have h' := congrArg (Nat.cast : ℕ → ℝ≥0∞) (cdiff_left v (excursion X) hX)
        push_cast at h'; exact h'
      · have h' := congrArg (Nat.cast : ℕ → ℝ≥0∞) (hdiff_left v (excursion X) hX)
        push_cast at h'; exact h'
    have hint := lintegral_congr_ae hpt
    rw [lint_exc_add p (fun r => ((phiL (.burger v) r).burgers.count b : ℝ≥0∞))
        (fun r => (r.orders.count (.ord b) : ℝ≥0∞)),
      lint_exc_add p (fun r => ((phiL (.burger v) r).orders.count (.ord b) : ℝ≥0∞) +
        (if v = b then 1 else 0)) (fun r => (r.burgers.count b : ℝ≥0∞)),
      lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      hB, hO] at hint
    exact ennreal_cancel hqfin hint
  have hfin : ∀ v : Burger,
      ∫⁻ X, ((phiL (.burger v) (excursion X)).orders.count (.ord b) : ℝ≥0∞) ∂(mu p) < ∞ := by
    intro v
    calc _ ≤ ∫⁻ X, (1 + ((excursion X).length : ℝ≥0∞)) ∂(mu p) := by
          apply lintegral_mono; intro X; dsimp only
          have h1 := phiL_length (.burger v) (excursion X)
          have h2 : (phiL (.burger v) (excursion X)).orders.count (.ord b) ≤
              (phiL (.burger v) (excursion X)).length :=
            (List.count_le_length).trans (by simp [Reduced.length])
          exact_mod_cast h2.trans h1
      _ = 1 + ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) := by
          rw [lintegral_add_left measurable_const]; simp
      _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hE⟩
  rw [lint_zL0 p (fun r => (r.burgers.count b : ℝ≥0∞)),
    lint_zL0 p (fun r => (r.orders.count (.ord b) : ℝ≥0∞)), key .C, key .H]
  refine ⟨?_, ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) (hfin _),
    ENNReal.mul_lt_top (by norm_num) (hfin _)⟩⟩
  cases b <;> simp <;> ring

/-- A positive-probability left record block with `k + 1` burgers of type `b` and `k` orders of
the other type. -/
lemma zL0_word_pos (hp : (p : ℝ) < 1) (b : Burger) (k : ℕ) :
    0 < mu p {X | zL (Pc 1) 0 X = ⟨List.replicate k (.ord b.swap), List.replicate (k + 1) b⟩} := by
  set w : List Sym := List.replicate k (Sym.order b.swap) ++ List.replicate (k + 1) (Sym.burger b)
    with hw
  have hlen : w.length = 2 * k + 1 := by simp [hw]; ring
  have hT : w ∈ Tset (Pc 1) w.length := by
    refine ⟨?_, fun j hj => ?_⟩
    · show cntW w = 1
      rw [hw, cntW_app, cntW_rep, cntW_rep]; simp [Sym.cnt]
    · show ¬ cntW (w.take j) = 1
      rw [hlen] at hj
      rw [hw, List.take_append, List.take_replicate, List.take_replicate, cntW_app, cntW_rep,
        cntW_rep]
      simp [Sym.cnt]
      omega
  have hsub : {X | pre w.length (ZL X) = w} ⊆
      {X | zL (Pc 1) 0 X = ⟨List.replicate k (.ord b.swap), List.replicate (k + 1) b⟩} := by
    intro X hX
    obtain ⟨-, hb0⟩ := blk0_of_prefix hX hT
    show reduce (blk (Pc 1) 0 (ZL X)).reverse = _
    rw [blk_zero, hb0, hw, List.reverse_append, List.reverse_replicate, List.reverse_replicate]
    exact reduce_rep_bo b b.swap (by cases b <;> simp [Burger.swap]) (k + 1) k
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [muL_pre]
  apply prod_pos_of
  intro s hs
  simp only [hw, List.mem_append, List.mem_replicate] at hs
  rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact symLaw_pos p hp _ (by simp)
  · exact symLaw_pos p hp _ (by simp)

lemma no_orders_ae (hp : (p : ℝ) = 1) : ∀ᵐ X ∂(mu p), ∀ (P : List Sym → Prop) (n : ℕ) (b : Burger),
    (sL P n X).orders.count (.ord b) = 0 := by
  filter_upwards [ae_not_order p hp] with X hX
  intro P n b
  apply List.count_eq_zero.2
  intro h
  have := orders_subset _ _ h
  rw [List.mem_reverse] at this
  simp only [pre, List.mem_map, List.mem_range] at this
  obtain ⟨i, -, hi⟩ := this
  exact hX _ b hi

theorem chainL1 (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    (∀ᵐ X ∂(mu p), ∃ n, 1 ≤ n ∧ ZL1 n X = 0) ∧ ∫⁻ X, (TL1 X : ℝ≥0∞) ∂(mu p) < ∞ := by
  obtain ⟨hind, hid⟩ := iidL1 p
  obtain ⟨hdiff, hafin⟩ := lint_zL0_diff p .H hE
  refine lindley hind hid (fun z => z.orders.count (Demand.ord Burger.H)) (fun z => z.burgers.count Burger.H) ZL1
    adaptedZL1 ?_ ?_ ?_ ?_
  · -- `E 𝒵_1 < ∞`
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hafin
    filter_upwards [allL p] with X hX
    rw [ZL1_rec hX 0]; simp [ZL1, sL_zero, Reduced.empty]
  · intro n
    filter_upwards [allL p] with X hX
    rw [ZL1_rec hX n]
  · show ∫⁻ X, ((zL (Pc 1) 0 X).orders.count (Demand.ord Burger.H) : ℝ≥0∞) ∂(mu p) <
      ∫⁻ X, ((zL (Pc 1) 0 X).burgers.count Burger.H : ℝ≥0∞) ∂(mu p)
    rw [hdiff]
    exact ENNReal.lt_add_right hafin.ne (by norm_num)
  · intro k hk
    by_cases hp : (p : ℝ) = 1
    · left
      intro n _
      filter_upwards [no_orders_ae p hp] with X hX
      have := hX (Pc 1) n .H
      unfold ZL1; omega
    · right
      have hp' : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 hp
      refine lt_of_lt_of_le (zL0_word_pos p hp' .H k) (measure_mono ?_)
      intro X hX
      simp only [Set.mem_setOf_eq] at hX ⊢
      rw [hX]; simp [Burger.swap, List.count_replicate]

lemma hitL1_struct {X : Seq} (hA : AllD (Pc 1) (ZL X)) (hhit : ∃ n, 1 ≤ n ∧ ZL1 n X = 0) :
    ZL X ∈ Dset predLH ∧ tau predLH (ZL X) = start (Pc 1) (TL1 X) (ZL X) := by
  have hne : {n | 1 ≤ n ∧ ZL1 n X = 0}.Nonempty := hhit
  have hmem := Nat.sInf_mem hne
  refine tau_two_level 1 (Or.inl rfl) hA (Q := predLH)
    (R := fun w => Demand.ord .H ∉ (reduce w.reverse).orders)
    (fun m => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩) hmem.1 ?_ ?_
  · have := hmem.2; unfold ZL1 sL at this; exact List.count_eq_zero.1 this
  · intro n hn hR; exact Nat.sInf_le ⟨hn, by unfold ZL1 sL; exact List.count_eq_zero.2 hR⟩

lemma zLH0_eq {X : Seq} (hA : AllD (Pc 1) (ZL X)) (hhit : ∃ n, 1 ≤ n ∧ ZL1 n X = 0) :
    zL predLH 0 X = sL (Pc 1) (TL1 X) X := by
  unfold zL sL; rw [blk_zero]; unfold blk0; rw [(hitL1_struct hA hhit).2]

lemma window_LH {X : Seq} (hD : ZL X ∈ Dset predLH) :
    window X (-LHtime X 1) 0 = reduce (pre (tau predLH (ZL X)) (ZL X)).reverse := by
  have hset : {j | LHpred X j} = {j | predLH (pre (j + 1) (ZL X))} := by
    ext j; exact LHpred_iff X j
  have h1 : LHtime X 1 = ((sInf {j | predLH (pre (j + 1) (ZL X))} : ℕ) : ℤ) := by
    simp only [LHtime, one_ne_zero, if_false, Nat.sub_self, Nat.nth_zero]
    rw [← hset]
  rw [h1, window, segL0, sInf_pre_succ predLH_nil hD]

theorem one_to_two (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    (∀ᵐ X ∂(mu p), ∃ j, LHpred X j) ∧
      ∫⁻ X, ((window X (-LHtime X 1) 0).length : ℝ≥0∞) ∂(mu p) < ∞ := by
  obtain ⟨hhit, hT⟩ := chainL1 p hE
  obtain ⟨hind, hid⟩ := iidL1 p
  refine ⟨?_, ?_⟩
  · filter_upwards [allL p, hhit] with X hA hh
    have hD := (hitL1_struct hA hh).1
    have hpos := tau_pos predLH_nil hD
    refine ⟨tau predLH (ZL X) - 1, (LHpred_iff X _).2 ?_⟩
    rw [Nat.sub_add_cancel hpos]; exact (tau_spec hD).1
  · have hW := wald_hit hind hid ZL1 adaptedZL1 hhit (fun r => (r.length : ℝ≥0∞))
    calc ∫⁻ X, ((window X (-LHtime X 1) 0).length : ℝ≥0∞) ∂(mu p)
        ≤ ∫⁻ X, ∑ i ∈ Finset.range (TL1 X), ((zL (Pc 1) i X).length : ℝ≥0∞) ∂(mu p) := by
          apply lintegral_mono_ae
          filter_upwards [allL p, hhit] with X hA hh
          obtain ⟨hD, ht⟩ := hitL1_struct hA hh
          rw [window_LH hD, ht]
          exact_mod_cast sL_length_le (Pc 1) X (TL1 X)
      _ = _ := hW
      _ < ∞ := ENNReal.mul_lt_top (lint_zL0_length p hE) hT

end L1

/-! ## L6, first-level right chain: `(1) → (3)` -/

section R1

open Blk

variable (p : unitInterval)

/-- The hamburger count of `X(1, R_n)`. -/
def ZR1 (n : ℕ) (X : Seq) : ℕ := (sR (Pc (-1)) n X).burgers.count Burger.H

/-- The first `n ≥ 1` with `ZR1 n = 0`, so that `R^H_1 = R_{TR1}`. -/
def TR1 (X : Seq) : ℕ := sInf {n : ℕ | 1 ≤ n ∧ ZR1 n X = 0}

lemma ZR1_rec (X : Seq) (n : ℕ) :
    ZR1 (n + 1) X ≤ (ZR1 n X - (zR (Pc (-1)) n X).orders.count (Demand.ord Burger.H)) +
      (zR (Pc (-1)) n X).burgers.count Burger.H := by
  unfold ZR1; rw [sR_succ]; exact countH_concat_le _ _

lemma iidR1 : iIndepFun (zR (Pc (-1))) (mu p) ∧
    (∀ k, IdentDistrib (zR (Pc (-1)) k) (zR (Pc (-1)) 0) (mu p) (mu p)) :=
  ⟨(iid_zR p (hD_R p)).1, (iid_zR p (hD_R p)).2.1⟩

lemma adaptedZR1 : ∀ n, Measurable[ltFiltration (zR (Pc (-1))) (meas_zR (Pc (-1))) n] (ZR1 n) :=
  fun n => adapted_of (adapted_sR (Pc (-1))) (fun r : Reduced => r.burgers.count Burger.H) n

lemma phiR_length (v : Sym) (e : Reduced) : (phiR v e).length ≤ e.length + 1 := by
  refine (concat_length_le _ _).trans ?_
  have := reduce_length_le [v]
  simp at this; omega

lemma lint_phiR_fin (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) (v : Sym)
    (g : Reduced → ℕ) (hg : ∀ r, g r ≤ r.length) :
    ∫⁻ X, (g (phiR v (excursion X)) : ℝ≥0∞) ∂(mu p) < ∞ := by
  calc _ ≤ ∫⁻ X, (((excursion X).length : ℝ≥0∞) + 1) ∂(mu p) := by
        apply lintegral_mono; intro X; dsimp only
        exact_mod_cast (hg _).trans (phiR_length v _)
    _ = ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) + 1 := by
        rw [lintegral_add_right _ measurable_const]; simp
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hE, ENNReal.one_lt_top⟩

lemma lint_zR0_fin (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞)
    (g : Reduced → ℕ) (hg : ∀ r, g r ≤ r.length) :
    ∫⁻ X, (g (zR (Pc (-1)) 0 X) : ℝ≥0∞) ∂(mu p) < ∞ := by
  rw [lint_zR0 p (fun r => (g r : ℝ≥0∞))]
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨?_, ?_⟩, ?_⟩ <;>
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lint_phiR_fin p hE _ g hg)

lemma count_le_length_b (r : Reduced) (b : Burger) : r.burgers.count b ≤ r.length :=
  List.count_le_length.trans (by simp [Reduced.length])

lemma count_le_length_o (r : Reduced) (o : Demand) : r.orders.count o ≤ r.length :=
  List.count_le_length.trans (by simp [Reduced.length])

lemma lint_zR0_drift (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    ∫⁻ X, ((zR (Pc (-1)) 0 X).burgers.count Burger.H : ℝ≥0∞) ∂(mu p) +
        ENNReal.ofReal ((1 - p) / 2) ≤
      ∫⁻ X, ((zR (Pc (-1)) 0 X).orders.count (Demand.ord Burger.H) : ℝ≥0∞) ∂(mu p) := by
  set q := (∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p)) / 4 with hq
  have hqfin : q ≠ ∞ := (ENNReal.div_lt_top hE.ne (by norm_num)).ne
  obtain ⟨hB, hO⟩ := exc_counts' p .H
  have key : ∀ v : Sym, v.isBurger = false →
      ∫⁻ X, ((phiR v (excursion X)).burgers.count Burger.H : ℝ≥0∞) ∂(mu p) +
          (if v = .order .H then 1 else 0) ≤
        ∫⁻ X, ((phiR v (excursion X)).orders.count (Demand.ord Burger.H) : ℝ≥0∞) ∂(mu p) := by
    intro v hv
    have hpt : ∀ᵐ X ∂(mu p),
        ((phiR v (excursion X)).burgers.count Burger.H : ℝ≥0∞) +
            ((excursion X).orders.count (Demand.ord Burger.H) : ℝ≥0∞) + (if v = .order .H then 1 else 0) ≤
          ((phiR v (excursion X)).orders.count (Demand.ord Burger.H) : ℝ≥0∞) +
            ((excursion X).burgers.count Burger.H : ℝ≥0∞) := by
      filter_upwards [exc_noflex p] with X hX
      have h' := hdiff_right v hv (excursion X) hX
      unfold phiR
      have h'' : (((reduce ((excursion X).toWord ++ (reduce [v]).toWord)).burgers.count Burger.H +
          (excursion X).orders.count (Demand.ord Burger.H) + (if v = .order .H then 1 else 0) : ℕ) : ℝ≥0∞) ≤
          (((reduce ((excursion X).toWord ++ (reduce [v]).toWord)).orders.count (Demand.ord Burger.H) +
          (excursion X).burgers.count Burger.H : ℕ) : ℝ≥0∞) := by exact_mod_cast h'
      push_cast at h''; exact h''
    have hint := lintegral_mono_ae hpt
    rw [lintegral_add_right _ measurable_const,
      lint_exc_add p (fun r => ((phiR v r).burgers.count Burger.H : ℝ≥0∞))
        (fun r => (r.orders.count (Demand.ord Burger.H) : ℝ≥0∞)),
      lint_exc_add p (fun r => ((phiR v r).orders.count (Demand.ord Burger.H) : ℝ≥0∞))
        (fun r => (r.burgers.count Burger.H : ℝ≥0∞)),
      lintegral_const, measure_univ, mul_one, hB, hO] at hint
    have : ∫⁻ X, ((phiR v (excursion X)).burgers.count Burger.H : ℝ≥0∞) ∂(mu p) +
        (if v = .order .H then 1 else 0) + q ≤
        ∫⁻ X, ((phiR v (excursion X)).orders.count (Demand.ord Burger.H) : ℝ≥0∞) ∂(mu p) + q := by
      convert hint using 1; ring
    exact (ENNReal.add_le_add_iff_right hqfin).1 this
  rw [lint_zR0 p (fun r => (r.burgers.count Burger.H : ℝ≥0∞)),
    lint_zR0 p (fun r => (r.orders.count (Demand.ord Burger.H) : ℝ≥0∞))]
  have k1 := key (.order .H) rfl
  have k2 := key (.order .C) rfl
  have k3 := key .flex rfl
  simp only [if_true, show (Sym.order .C = Sym.order .H) = False by simp,
    show (Sym.flex = Sym.order .H) = False by simp, if_false, add_zero] at k1 k2 k3
  calc _ = ENNReal.ofReal ((1 - p) / 2) *
          (∫⁻ X, ((phiR (.order .H) (excursion X)).burgers.count Burger.H : ℝ≥0∞) ∂(mu p) + 1) +
        ENNReal.ofReal ((1 - p) / 2) *
          ∫⁻ X, ((phiR (.order .C) (excursion X)).burgers.count Burger.H : ℝ≥0∞) ∂(mu p) +
        ENNReal.ofReal p * ∫⁻ X, ((phiR .flex (excursion X)).burgers.count Burger.H : ℝ≥0∞) ∂(mu p) := by
        ring
    _ ≤ _ := by gcongr

lemma zR0_word_pos (hp : (p : ℝ) < 1) (b : Burger) (k : ℕ) :
    0 < mu p {X | zR (Pc (-1)) 0 X =
      ⟨List.replicate (k + 1) (.ord b.swap), List.replicate k b⟩} := by
  set w : List Sym := List.replicate k (Sym.burger b) ++ List.replicate (k + 1) (Sym.order b.swap)
    with hw
  have hlen : w.length = 2 * k + 1 := by simp [hw]; ring
  have hT : w ∈ Tset (Pc (-1)) w.length := by
    refine ⟨?_, fun j hj => ?_⟩
    · show cntW w = -1
      rw [hw, cntW_app, cntW_rep, cntW_rep]; simp [Sym.cnt]
    · show ¬ cntW (w.take j) = -1
      rw [hlen] at hj
      rw [hw, List.take_append, List.take_replicate, List.take_replicate, cntW_app, cntW_rep,
        cntW_rep]
      simp [Sym.cnt]
      omega
  have hsub : {X | pre w.length (ZR X) = w} ⊆
      {X | zR (Pc (-1)) 0 X = ⟨List.replicate (k + 1) (.ord b.swap), List.replicate k b⟩} := by
    intro X hX
    obtain ⟨-, hb0⟩ := blk0_of_prefix hX hT
    show reduce (blk (Pc (-1)) 0 (ZR X)) = _
    rw [blk_zero, hb0, hw]
    exact reduce_rep_bo b b.swap (by cases b <;> simp [Burger.swap]) k (k + 1)
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [muR_pre]
  apply prod_pos_of
  intro s hs
  simp only [hw, List.mem_append, List.mem_replicate] at hs
  rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact symLaw_pos p hp _ (by simp)
  · exact symLaw_pos p hp _ (by simp)

/-- At `p = 1` the first right record block is a single order. -/
lemma zR0_noburger (hp : (p : ℝ) = 1) : ∀ᵐ X ∂(mu p), (zR (Pc (-1)) 0 X).burgers = [] := by
  have hE0 := excursion_empty_of_p_one p hp
  set f : Reduced → ℝ≥0∞ := fun r => if r.burgers = [] then 0 else 1 with hf
  have hzero : ∀ v : Sym, v.isBurger = false →
      ∫⁻ X, f (phiR v (excursion X)) ∂(mu p) = 0 := by
    intro v hv
    rw [lintegral_eq_zero_iff' (aem_exc p (fun r => f (phiR v r)))]
    filter_upwards [hE0] with X hX
    simp only [hX, phiR, hf, Pi.zero_apply, reduce_single_order v hv]
    simp [Reduced.empty, Reduced.toWord, reduce_toWord]
    generalize v.demandOf = o; rcases o with (_ | _) | _ <;> rfl
  have h0 : ∫⁻ X, f (zR (Pc (-1)) 0 X) ∂(mu p) = 0 := by
    rw [lint_zR0 p f, hzero _ rfl, hzero _ rfl, hzero _ rfl]; simp
  rw [lintegral_eq_zero_iff (f := fun X => f (zR (Pc (-1)) 0 X))
    ((measurable_of_countable f).comp (meas_zR (Pc (-1)) 0))] at h0
  filter_upwards [h0] with X hX
  simp only [Pi.zero_apply, hf, Function.comp] at hX
  by_contra h; rw [if_neg h] at hX; exact one_ne_zero hX

/-- Hitting at time `1` a.s. -/
lemma hit_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (𝒵 : ℕ → Ω → ℕ) (h : ∀ᵐ ω ∂P, 𝒵 1 ω = 0) :
    (∀ᵐ ω ∂P, ∃ n, 1 ≤ n ∧ 𝒵 n ω = 0) ∧
      ∫⁻ ω, ((sInf {n : ℕ | 1 ≤ n ∧ 𝒵 n ω = 0} : ℕ) : ℝ≥0∞) ∂P < ∞ := by
  refine ⟨h.mono fun ω hω => ⟨1, le_rfl, hω⟩, ?_⟩
  calc ∫⁻ ω, ((sInf {n : ℕ | 1 ≤ n ∧ 𝒵 n ω = 0} : ℕ) : ℝ≥0∞) ∂P ≤ ∫⁻ _ω, 1 ∂P := by
        apply lintegral_mono_ae
        filter_upwards [h] with ω hω
        exact_mod_cast Nat.sInf_le (show 1 ∈ {n : ℕ | 1 ≤ n ∧ 𝒵 n ω = 0} from ⟨le_rfl, hω⟩)
    _ < ∞ := by simp

theorem chainR1 (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    (∀ᵐ X ∂(mu p), ∃ n, 1 ≤ n ∧ ZR1 n X = 0) ∧ ∫⁻ X, (TR1 X : ℝ≥0∞) ∂(mu p) < ∞ := by
  by_cases hp : (p : ℝ) = 1
  · apply hit_one
    filter_upwards [zR0_noburger p hp] with X hX
    unfold ZR1; rw [sR_succ, sR_zero]
    have : (Reduced.empty.toWord ++ (zR (Pc (-1)) 0 X).toWord) = (zR (Pc (-1)) 0 X).toWord := by
      simp [Reduced.empty, Reduced.toWord]
    rw [this, reduce_toWord, hX]; rfl
  have hp' : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 hp
  obtain ⟨hind, hid⟩ := iidR1 p
  have hdr := lint_zR0_drift p hE
  have hafin := lint_zR0_fin p hE (fun r => r.burgers.count Burger.H) (fun r => count_le_length_b r _)
  refine lindley hind hid (fun z => z.burgers.count Burger.H) (fun z => z.orders.count (Demand.ord Burger.H)) ZR1
    adaptedZR1 ?_ ?_ ?_ ?_
  · refine lt_of_le_of_lt (lintegral_mono fun X => ?_) hafin
    have := ZR1_rec X 0
    simp [ZR1, sR_zero, Reduced.empty] at this ⊢
    exact_mod_cast this
  · intro n; exact ae_of_all _ (fun X => ZR1_rec X n)
  · refine lt_of_lt_of_le ?_ hdr
    exact ENNReal.lt_add_right hafin.ne (by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith)
  · intro k _
    right
    refine lt_of_lt_of_le (zR0_word_pos p hp' .C k) (measure_mono ?_)
    intro X hX
    simp only [Set.mem_setOf_eq] at hX ⊢
    rw [hX]; simp [Burger.swap, List.count_replicate]

lemma hitR1_struct {X : Seq} (hA : AllD (Pc (-1)) (ZR X)) (hhit : ∃ n, 1 ≤ n ∧ ZR1 n X = 0) :
    ZR X ∈ Dset predRH ∧ tau predRH (ZR X) = start (Pc (-1)) (TR1 X) (ZR X) := by
  have hne : {n | 1 ≤ n ∧ ZR1 n X = 0}.Nonempty := hhit
  have hmem := Nat.sInf_mem hne
  refine tau_two_level (-1) (Or.inr rfl) hA (Q := predRH)
    (R := fun w => Burger.H ∉ (reduce w).burgers)
    (fun m => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩) hmem.1 ?_ ?_
  · have := hmem.2; unfold ZR1 sR at this; exact List.count_eq_zero.1 this
  · intro n hn hR; exact Nat.sInf_le ⟨hn, by unfold ZR1 sR; exact List.count_eq_zero.2 hR⟩

lemma zRH0_eq {X : Seq} (hA : AllD (Pc (-1)) (ZR X)) (hhit : ∃ n, 1 ≤ n ∧ ZR1 n X = 0) :
    zR predRH 0 X = sR (Pc (-1)) (TR1 X) X := by
  unfold zR sR; rw [blk_zero]; unfold blk0; rw [(hitR1_struct hA hhit).2]

lemma window_RH {X : Seq} (hD : ZR X ∈ Dset predRH) :
    window X 1 (RHtime X 1) = reduce (pre (tau predRH (ZR X)) (ZR X)) := by
  have hset : {j | RHpred X j} = {j | predRH (pre j (ZR X))} := by
    ext j; exact RHpred_iff X j
  have h1 : RHtime X 1 = ((sInf {j | predRH (pre j (ZR X))} : ℕ) : ℤ) := by
    simp only [RHtime, one_ne_zero, if_false, Nat.sub_self, Nat.nth_zero]
    rw [← hset]
  rw [h1, window, seg_ZR, sInf_pre hD]

theorem one_to_three (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    (∀ᵐ X ∂(mu p), ∃ j, RHpred X j) ∧
      ∫⁻ X, ((window X 1 (RHtime X 1)).length : ℝ≥0∞) ∂(mu p) < ∞ := by
  obtain ⟨hhit, hT⟩ := chainR1 p hE
  obtain ⟨hind, hid⟩ := iidR1 p
  refine ⟨?_, ?_⟩
  · filter_upwards [allR p, hhit] with X hA hh
    have hD := (hitR1_struct hA hh).1
    exact ⟨tau predRH (ZR X), (RHpred_iff X _).2 (tau_spec hD).1⟩
  · have hW := wald_hit hind hid ZR1 adaptedZR1 hhit (fun r => (r.length : ℝ≥0∞))
    calc ∫⁻ X, ((window X 1 (RHtime X 1)).length : ℝ≥0∞) ∂(mu p)
        ≤ ∫⁻ X, ∑ i ∈ Finset.range (TR1 X), ((zR (Pc (-1)) i X).length : ℝ≥0∞) ∂(mu p) := by
          apply lintegral_mono_ae
          filter_upwards [allR p, hhit] with X hA hh
          obtain ⟨hD, ht⟩ := hitR1_struct hA hh
          rw [window_RH hD, ht]
          exact_mod_cast sR_length_le (Pc (-1)) X (TR1 X)
      _ = _ := hW
      _ < ∞ := ENNReal.mul_lt_top (lint_zR0_fin p hE (fun r => r.length) (fun _ => le_rfl)) hT

end R1

/-! ## L6, second-level left chain: `(1) → (4)` -/

section L2

open Blk

variable (p : unitInterval)

lemma ren_start {E : Type*} {Q : List E → Prop} (hQ0 : ¬ Q [])
    (hren : ∀ u v, Q u → v ≠ [] → (Q (u ++ v) ↔ Q v)) {ω : ℕ → E} (hA : AllD Q ω) (n : ℕ)
    (hn : 1 ≤ n) : Q (pre (start Q n ω) ω) :=
  (renewal_set hQ0 hren _ ω hA).2 ⟨n - 1, by rw [Nat.sub_add_cancel hn]⟩

lemma burgers_mono_pre (ω : ℕ → Sym) {m m' : ℕ} (h : m ≤ m') :
    (reduce (pre m ω).reverse).burgers.length ≤ (reduce (pre m' ω).reverse).burgers.length := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pre_add, List.reverse_append]
  exact (burgers_suffix_reduce_append _ _).length_le

lemma orders_mono_pre (ω : ℕ → Sym) {m m' : ℕ} (h : m ≤ m') :
    (reduce (pre m ω)).orders.length ≤ (reduce (pre m' ω)).orders.length := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pre_add]
  exact (orders_prefix_reduce_append _ _).length_le

lemma tau_le_of {E : Type*} {Q : List E → Prop} {ω : ℕ → E} {m : ℕ} (h : Q (pre m ω)) :
    ω ∈ Dset Q ∧ tau Q ω ≤ m := by
  have hD : ω ∈ Dset Q := ⟨m, h⟩
  refine ⟨hD, ?_⟩
  by_contra hlt; push_neg at hlt
  exact (tau_spec hD).2 m hlt h

lemma lintegral_ge_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → ℕ} (h : ∀ᵐ ω ∂P, 1 ≤ T ω) : 1 ≤ ∫⁻ ω, (T ω : ℝ≥0∞) ∂P := by
  calc (1 : ℝ≥0∞) = ∫⁻ _ω, 1 ∂P := by simp
    _ ≤ _ := lintegral_mono_ae (h.mono fun ω hω => by exact_mod_cast hω)

lemma hitTL1 (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    ∀ᵐ X ∂(mu p), AllD (Pc 1) (ZL X) ∧ (∃ n, 1 ≤ n ∧ ZL1 n X = 0) ∧ 1 ≤ TL1 X := by
  filter_upwards [allL p, (chainL1 p hE).1] with X hA hh
  exact ⟨hA, hh, (Nat.sInf_mem (show {n | 1 ≤ n ∧ ZL1 n X = 0}.Nonempty from hh)).1⟩

lemma hD_LH (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    ∀ᵐ X ∂(mu p), ZL X ∈ Dset predLH := by
  filter_upwards [hitTL1 p hE] with X h
  exact (hitL1_struct h.1 h.2.1).1

/-- The cheeseburger-order count of `X(-L^H_n, 0)`. -/
def ZL2 (n : ℕ) (X : Seq) : ℕ := (sL predLH n X).orders.count (Demand.ord Burger.C)

def TL2 (X : Seq) : ℕ := sInf {n : ℕ | 1 ≤ n ∧ ZL2 n X = 0}

lemma noflex_sLH {X : Seq} (hA : AllD predLH (ZL X)) (n : ℕ) :
    Demand.flex ∉ (sL predLH n X).orders := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sL_zero, Reduced.empty]
  · exact noflex_of_rec _ (ren_start predLH_nil ren_LH hA n hn).2

lemma ZL2_rec {X : Seq} (hA : AllD predLH (ZL X)) (n : ℕ) :
    ZL2 (n + 1) X = (ZL2 n X - (zL predLH n X).burgers.count Burger.C) +
      (zL predLH n X).orders.count (Demand.ord Burger.C) := by
  unfold ZL2; rw [sL_succ, count_ord_concat .C _ _ (noflex_sLH hA n)]

lemma adaptedZL2 : ∀ n, Measurable[ltFiltration (zL predLH) (meas_zL predLH) n] (ZL2 n) :=
  fun n => adapted_of (adapted_sL predLH) (fun r : Reduced => r.orders.count (Demand.ord Burger.C)) n

lemma noflex_zL1 {X : Seq} (hA : AllD (Pc 1) (ZL X)) (i : ℕ) :
    Demand.flex ∉ (zL (Pc 1) i X).orders :=
  noflex_of_rec _ (rec_blk0 1 (Or.inl rfl) (hA i))

lemma cdiff_sum {X : Seq} (hA : AllD (Pc 1) (ZL X)) : ∀ n,
    (sL (Pc 1) n X).burgers.count Burger.C + ∑ i ∈ Finset.range n, (zL (Pc 1) i X).orders.count (Demand.ord Burger.C) =
      (sL (Pc 1) n X).orders.count (Demand.ord Burger.C) +
        ∑ i ∈ Finset.range n, (zL (Pc 1) i X).burgers.count Burger.C := by
  intro n
  induction n with
  | zero => simp [sL_zero, Reduced.empty]
  | succ n ih =>
    rw [sL_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have := cdiff_concat (zL (Pc 1) n X) (sL (Pc 1) n X) (noflex_zL1 hA n) (noflex_sL1 hA n)
    omega

lemma lint_LH_length (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    ∫⁻ X, ((zL predLH 0 X).length : ℝ≥0∞) ∂(mu p) < ∞ := by
  obtain ⟨hhit, hT⟩ := chainL1 p hE
  obtain ⟨hind, hid⟩ := iidL1 p
  have hW := wald_hit hind hid ZL1 adaptedZL1 hhit (fun r => (r.length : ℝ≥0∞))
  calc ∫⁻ X, ((zL predLH 0 X).length : ℝ≥0∞) ∂(mu p)
      ≤ ∫⁻ X, ∑ i ∈ Finset.range (TL1 X), ((zL (Pc 1) i X).length : ℝ≥0∞) ∂(mu p) := by
        apply lintegral_mono_ae
        filter_upwards [allL p, hhit] with X hA hh
        rw [zLH0_eq hA hh]
        exact_mod_cast sL_length_le (Pc 1) X (TL1 X)
    _ = _ := hW
    _ < ∞ := ENNReal.mul_lt_top (lint_zL0_length p hE) hT

lemma alg_drift {A B x T : ℝ≥0∞} (hint : A + x * T = B + (x + 2⁻¹) * T) (hxT : x * T ≠ ∞)
    (hB : B < ∞) (hT : 1 ≤ T) : B < A := by
  have hAeq : A = B + 2⁻¹ * T := by
    have : A + x * T = (B + 2⁻¹ * T) + x * T := by rw [hint]; ring
    exact ennreal_cancel hxT this
  rw [hAeq]
  refine ENNReal.lt_add_right hB.ne ?_
  exact (ENNReal.mul_pos (by norm_num) (lt_of_lt_of_le one_pos hT).ne').ne'

lemma drift_L2 (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    ∫⁻ X, ((zL predLH 0 X).orders.count (Demand.ord Burger.C) : ℝ≥0∞) ∂(mu p) <
      ∫⁻ X, ((zL predLH 0 X).burgers.count Burger.C : ℝ≥0∞) ∂(mu p) := by
  obtain ⟨hhit, hT⟩ := chainL1 p hE
  obtain ⟨hind, hid⟩ := iidL1 p
  have hWc : ∫⁻ X, ∑ i ∈ Finset.range (TL1 X),
      ((zL (Pc 1) i X).orders.count (Demand.ord Burger.C) : ℝ≥0∞) ∂(mu p) =
      (∫⁻ X, ((zL (Pc 1) 0 X).orders.count (Demand.ord Burger.C) : ℝ≥0∞) ∂(mu p)) *
        ∫⁻ X, (TL1 X : ℝ≥0∞) ∂(mu p) :=
    wald_hit hind hid ZL1 adaptedZL1 hhit
      (fun r => (r.orders.count (Demand.ord Burger.C) : ℝ≥0∞))
  have hWC : ∫⁻ X, ∑ i ∈ Finset.range (TL1 X),
      ((zL (Pc 1) i X).burgers.count Burger.C : ℝ≥0∞) ∂(mu p) =
      (∫⁻ X, ((zL (Pc 1) 0 X).burgers.count Burger.C : ℝ≥0∞) ∂(mu p)) *
        ∫⁻ X, (TL1 X : ℝ≥0∞) ∂(mu p) :=
    wald_hit hind hid ZL1 adaptedZL1 hhit (fun r => (r.burgers.count Burger.C : ℝ≥0∞))
  obtain ⟨hdiff, hxfin⟩ := lint_zL0_diff p .C hE
  have hpt : ∀ᵐ X ∂(mu p), ((zL predLH 0 X).burgers.count Burger.C : ℝ≥0∞) +
      ∑ i ∈ Finset.range (TL1 X), ((zL (Pc 1) i X).orders.count (Demand.ord Burger.C) : ℝ≥0∞) =
      ((zL predLH 0 X).orders.count (Demand.ord Burger.C) : ℝ≥0∞) +
      ∑ i ∈ Finset.range (TL1 X), ((zL (Pc 1) i X).burgers.count Burger.C : ℝ≥0∞) := by
    filter_upwards [allL p, hhit] with X hA hh
    rw [zLH0_eq hA hh]
    exact_mod_cast cdiff_sum hA (TL1 X)
  have hmC : Measurable (fun X => ((zL predLH 0 X).burgers.count Burger.C : ℝ≥0∞)) :=
    (measurable_of_countable (fun r : Reduced => (r.burgers.count Burger.C : ℝ≥0∞))).comp
      (meas_zL predLH 0)
  have hmc : Measurable (fun X => ((zL predLH 0 X).orders.count (Demand.ord Burger.C) : ℝ≥0∞)) :=
    (measurable_of_countable (fun r : Reduced => (r.orders.count (Demand.ord Burger.C) : ℝ≥0∞))).comp
      (meas_zL predLH 0)
  have hint := lintegral_congr_ae hpt
  rw [lintegral_add_left hmC, lintegral_add_left hmc] at hint
  rw [hWc, hWC, hdiff] at hint
  have hB : ∫⁻ X, ((zL predLH 0 X).orders.count (Demand.ord Burger.C) : ℝ≥0∞) ∂(mu p) < ∞ := by
    refine lt_of_le_of_lt ?_ (lint_LH_length p hE)
    apply lintegral_mono; intro X; dsimp only
    exact_mod_cast count_le_length_o (zL predLH 0 X) (Demand.ord Burger.C)
  exact alg_drift hint (ENNReal.mul_ne_top hxfin.ne hT.ne) hB
    (lintegral_ge_one ((hitTL1 p hE).mono fun X h => h.2.2))

lemma prod_pos_ennreal {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) (h : ∀ i ∈ s, 0 < f i) :
    0 < ∏ i ∈ s, f i := by
  rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun i hi => (h i hi).ne'

/-- Independence of the first `k + 1` blocks: a joint event has positive probability. -/
lemma joint_pos {Z : ℕ → Seq → Reduced} (hind : iIndepFun Z (mu p))
    (hid : ∀ k, IdentDistrib (Z k) (Z 0) (mu p) (mu p)) (k : ℕ) (s : ℕ → Set Reduced)
    (hs : ∀ i, 0 < mu p {X | Z 0 X ∈ s i}) :
    0 < mu p {X | ∀ i ∈ Finset.range (k + 1), Z i X ∈ s i} := by
  have h := hind.measure_inter_preimage_eq_mul (Finset.range (k + 1)) (sets := s)
    (fun _ _ => MeasurableSet.of_discrete)
  have hset : {X | ∀ i ∈ Finset.range (k + 1), Z i X ∈ s i} =
      ⋂ i ∈ Finset.range (k + 1), Z i ⁻¹' s i := by ext; simp
  rw [hset, h]
  apply prod_pos_ennreal
  intro i _
  rw [(hid i).measure_mem_eq MeasurableSet.of_discrete]
  exact hs i

lemma L2_event_val {X : Seq} (hA : AllD (Pc 1) (ZL X)) (k : ℕ) (hk : 1 ≤ k)
    (hev : ∀ i ∈ Finset.range (k + 1), zL (Pc 1) i X ∈
      (if i = 0 then {⟨List.replicate k (Demand.ord Burger.H), List.replicate (k + 1) .C⟩} else
        {⟨[], [.H]⟩} : Set Reduced)) :
    TL1 X = k + 1 ∧ sL (Pc 1) (k + 1) X = ⟨[], List.replicate (k + 1) .C⟩ := by
  have hz0 : zL (Pc 1) 0 X = ⟨List.replicate k (Demand.ord Burger.H), List.replicate (k + 1) .C⟩ := by
    have := hev 0 (by simp); simpa using this
  have hzi : ∀ i, 1 ≤ i → i ≤ k → zL (Pc 1) i X = ⟨[], [.H]⟩ := by
    intro i hi1 hik
    have := hev i (by simp; omega); simpa [show i ≠ 0 by omega] using this
  have hs : ∀ i ≤ k, sL (Pc 1) (i + 1) X =
      ⟨List.replicate (k - i) (Demand.ord Burger.H), List.replicate (k + 1) .C⟩ := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [sL_succ, sL_zero, hz0, show (Reduced.empty).toWord = [] from rfl, List.append_nil,
        reduce_toWord]
      simp
    | succ i ih =>
      intro hi
      rw [sL_succ, ih (by omega), hzi (i + 1) (by omega) hi]
      have e := stepLeft_H (k - (i + 1)) (k + 1)
      rw [show k - (i + 1) + 1 = k - i by omega] at e
      simpa [Reduced.toWord] using e
  have hZ : ∀ i ≤ k, ZL1 (i + 1) X = k - i := by
    intro i hi; unfold ZL1; rw [hs i hi]; simp [List.count_replicate]
  refine ⟨?_, by simpa using hs k le_rfl⟩
  have hmem : k + 1 ∈ {n : ℕ | 1 ≤ n ∧ ZL1 n X = 0} := ⟨by omega, by rw [hZ k le_rfl]; simp⟩
  unfold TL1
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨k + 1, hmem⟩
    rintro n ⟨hn1, hn0⟩
    by_contra hlt; push_neg at hlt
    have := hZ (n - 1) (by omega)
    rw [Nat.sub_add_cancel hn1] at this
    omega

lemma hpos_L2 (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) (hp' : (p : ℝ) < 1)
    (k : ℕ) (hk : 1 ≤ k) :
    0 < mu p {X | (zL predLH 0 X).orders.count (Demand.ord Burger.C) = 0 ∧
      k ≤ (zL predLH 0 X).burgers.count Burger.C} := by
  obtain ⟨hind1, hid1⟩ := iidL1 p
  set s : ℕ → Set Reduced := fun i =>
    if i = 0 then {⟨List.replicate k (Demand.ord Burger.H), List.replicate (k + 1) .C⟩} else {⟨[], [.H]⟩}
    with hs
  have hs0 : ∀ i, 0 < mu p {X | zL (Pc 1) 0 X ∈ s i} := by
    intro i
    by_cases hi : i = 0
    · have h1 : s i = {⟨List.replicate k (Demand.ord Burger.H), List.replicate (k + 1) .C⟩} := by
        rw [hs]; simp [hi]
      rw [h1]
      exact zL0_word_pos p hp' .C k
    · have h1 : s i = {⟨[], [.H]⟩} := by rw [hs]; simp [hi]
      rw [h1]
      exact zL0_word_pos p hp' .H 0
  have hpos := joint_pos p hind1 hid1 k s hs0
  refine lt_of_lt_of_le hpos (measure_mono_ae ?_)
  filter_upwards [hitTL1 p hE] with X hX hev
  obtain ⟨hA, hh, -⟩ := hX
  obtain ⟨hT, hsk⟩ := L2_event_val hA k hk hev
  show _ ∧ _
  rw [zLH0_eq hA hh, hT, hsk]
  simp [List.count_replicate]

theorem chainL2 (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    (∀ᵐ X ∂(mu p), ∃ n, 1 ≤ n ∧ ZL2 n X = 0) ∧ ∫⁻ X, (TL2 X : ℝ≥0∞) ∂(mu p) < ∞ := by
  obtain ⟨hind, hid, hall⟩ := iid_zL p (hD_LH p hE)
  have hafin : ∫⁻ X, ((zL predLH 0 X).orders.count (Demand.ord Burger.C) : ℝ≥0∞) ∂(mu p) < ∞ := by
    refine lt_of_le_of_lt ?_ (lint_LH_length p hE)
    apply lintegral_mono; intro X; dsimp only
    exact_mod_cast count_le_length_o (zL predLH 0 X) (Demand.ord Burger.C)
  refine lindley hind hid (fun z => z.orders.count (Demand.ord Burger.C)) (fun z => z.burgers.count Burger.C) ZL2
    adaptedZL2 ?_ ?_ (drift_L2 p hE) ?_
  · refine lt_of_le_of_lt (lintegral_mono_ae ?_) hafin
    filter_upwards [hall] with X hX
    rw [ZL2_rec hX 0]; simp [ZL2, sL_zero, Reduced.empty]
  · intro n
    filter_upwards [hall] with X hX
    rw [ZL2_rec hX n]
  · intro k hk
    by_cases hp : (p : ℝ) = 1
    · left
      intro n _
      filter_upwards [no_orders_ae p hp] with X hX
      have := hX predLH n .C
      unfold ZL2; omega
    · right
      exact hpos_L2 p hE (lt_of_le_of_ne p.2.2 hp) k hk

lemma orders_C_sLH {X : Seq} (hA : AllD predLH (ZL X)) :
    ∀ n, ∀ o ∈ (sL predLH n X).orders, o = .ord .C := by
  intro n
  induction n with
  | zero => simp [sL_zero, Reduced.empty]
  | succ n ih =>
    intro o ho
    rw [sL_succ] at ho
    rcases orders_mem_append _ _ _ ho with h | h
    · rw [reduce_toWord] at h
      have hb := blk_P hA n
      have hnf := noflex_of_rec _ hb.2
      rcases o with (_ | _) | _
      · rfl
      · exact absurd h hb.1
      · exact absurd h hnf
    · rw [reduce_toWord] at h; exact ih o h

lemma window_O {X : Seq} (hD : ZL X ∈ Dset predO) :
    window X (-Otime X 1) 0 = reduce (pre (tau predO (ZL X)) (ZL X)).reverse := by
  have hset : {j | Opred X j} = {j | predO (pre (j + 1) (ZL X))} := by
    ext j; exact Opred_iff X j
  have h1 : Otime X 1 = ((sInf {j | predO (pre (j + 1) (ZL X))} : ℕ) : ℤ) := by
    simp only [Otime, one_ne_zero, if_false, Nat.sub_self, Nat.nth_zero]
    rw [← hset]
  rw [h1, window, segL0, sInf_pre_succ predO_nil hD]

theorem one_to_four (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    (∀ᵐ X ∂(mu p), ∃ j, Opred X j) ∧
      ∫⁻ X, ((window X (-Otime X 1) 0).length : ℝ≥0∞) ∂(mu p) < ∞ := by
  obtain ⟨hhit, hT⟩ := chainL2 p hE
  obtain ⟨hind, hid, hall⟩ := iid_zL p (hD_LH p hE)
  have key : ∀ X, AllD predLH (ZL X) → (∃ n, 1 ≤ n ∧ ZL2 n X = 0) →
      ZL X ∈ Dset predO ∧ tau predO (ZL X) ≤ start predLH (TL2 X) (ZL X) := by
    intro X hA hh
    have hmem := Nat.sInf_mem (show {n | 1 ≤ n ∧ ZL2 n X = 0}.Nonempty from hh)
    have hnil : (sL predLH (TL2 X) X).orders = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro o ho
      have := orders_C_sLH hA _ o ho
      subst this
      exact (List.count_eq_zero.1 hmem.2) ho
    have hge : 1 ≤ start predLH (TL2 X) (ZL X) := by
      have h1 : 1 ≤ TL2 X := hmem.1
      have h2 : TL2 X ≤ start predLH (TL2 X) (ZL X) :=
        (start_strictMono predLH_nil hA).id_le (TL2 X)
      omega
    exact tau_le_of (show predO _ from ⟨pre_ne_nil _ (by omega), hnil⟩)
  refine ⟨?_, ?_⟩
  · filter_upwards [hall, hhit] with X hA hh
    have hD := (key X hA hh).1
    have hpos := tau_pos predO_nil hD
    refine ⟨tau predO (ZL X) - 1, (Opred_iff X _).2 ?_⟩
    rw [Nat.sub_add_cancel hpos]; exact (tau_spec hD).1
  · have hW := wald_hit hind hid ZL2 adaptedZL2 hhit (fun r => (r.length : ℝ≥0∞))
    calc ∫⁻ X, ((window X (-Otime X 1) 0).length : ℝ≥0∞) ∂(mu p)
        ≤ ∫⁻ X, ∑ i ∈ Finset.range (TL2 X), ((zL predLH i X).length : ℝ≥0∞) ∂(mu p) := by
          apply lintegral_mono_ae
          filter_upwards [hall, hhit] with X hA hh
          obtain ⟨hD, hle⟩ := key X hA hh
          rw [window_O hD]
          have h1 : (reduce (pre (tau predO (ZL X)) (ZL X)).reverse).length =
              (reduce (pre (tau predO (ZL X)) (ZL X)).reverse).burgers.length := by
            simp [Reduced.length, (tau_spec hD).1.2]
          have h2 := burgers_mono_pre (ZL X) hle
          have h3 : (sL predLH (TL2 X) X).burgers.length ≤ (sL predLH (TL2 X) X).length := by
            simp [Reduced.length]
          have h4 := sL_length_le predLH X (TL2 X)
          unfold sL at h3 h4
          rw [h1]; exact_mod_cast h2.trans (h3.trans h4)
      _ = _ := hW
      _ < ∞ := ENNReal.mul_lt_top (lint_LH_length p hE) hT

end L2

/-! ## L6, second-level right chain: `(1) → (5)` -/

section R2

open Blk

variable (p : unitInterval)

lemma hitTR1 (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    ∀ᵐ X ∂(mu p), AllD (Pc (-1)) (ZR X) ∧ (∃ n, 1 ≤ n ∧ ZR1 n X = 0) ∧ 1 ≤ TR1 X := by
  filter_upwards [allR p, (chainR1 p hE).1] with X hA hh
  exact ⟨hA, hh, (Nat.sInf_mem (show {n | 1 ≤ n ∧ ZR1 n X = 0}.Nonempty from hh)).1⟩

lemma hD_RH (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    ∀ᵐ X ∂(mu p), ZR X ∈ Dset predRH := by
  filter_upwards [hitTR1 p hE] with X h
  exact (hitR1_struct h.1 h.2.1).1

/-- The cheeseburger count of `X(1, R^H_n)`. -/
def ZR2 (n : ℕ) (X : Seq) : ℕ := (sR predRH n X).burgers.count Burger.C

def TR2 (X : Seq) : ℕ := sInf {n : ℕ | 1 ≤ n ∧ ZR2 n X = 0}

lemma noH_sRH {X : Seq} (hA : AllD predRH (ZR X)) (n : ℕ) :
    Burger.H ∉ (sR predRH n X).burgers := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sR_zero, Reduced.empty]
  · exact (ren_start predRH_nil ren_RH hA n hn).1

lemma ZR2_rec {X : Seq} (hA : AllD predRH (ZR X)) (n : ℕ) :
    ZR2 (n + 1) X ≤ (ZR2 n X - ((zR predRH n X).orders.count (Demand.ord Burger.C) +
      (zR predRH n X).orders.count Demand.flex)) + (zR predRH n X).burgers.count Burger.C := by
  unfold ZR2; rw [sR_succ]; exact countC_concat_le _ _ (noH_sRH hA n)

lemma adaptedZR2 : ∀ n, Measurable[ltFiltration (zR predRH) (meas_zR predRH) n] (ZR2 n) :=
  fun n => adapted_of (adapted_sR predRH) (fun r : Reduced => r.burgers.count Burger.C) n

lemma G_sum (X : Seq) : ∀ n,
    (sR (Pc (-1)) n X).orders.count (Demand.ord Burger.H) + (sR (Pc (-1)) n X).orders.count Demand.flex +
        ∑ i ∈ Finset.range n, (zR (Pc (-1)) i X).burgers.count Burger.H ≤
      (sR (Pc (-1)) n X).burgers.count Burger.H +
        ∑ i ∈ Finset.range n, ((zR (Pc (-1)) i X).orders.count (Demand.ord Burger.H) +
          (zR (Pc (-1)) i X).orders.count Demand.flex) := by
  intro n
  induction n with
  | zero => simp [sR_zero, Reduced.empty]
  | succ n ih =>
    rw [sR_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have := G_concat (sR (Pc (-1)) n X) (zR (Pc (-1)) n X)
    omega

lemma len_burgers (l : List Burger) : l.count Burger.C + l.count Burger.H = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [List.count_cons] <;> omega

lemma len_orders (l : List Demand) :
    l.count (Demand.ord Burger.C) + l.count (Demand.ord Burger.H) + l.count Demand.flex = l.length := by
  induction l with
  | nil => rfl
  | cons o l ih => rcases o with (_ | _) | _ <;> simp [List.count_cons] <;> omega

lemma cnt_sR {X : Seq} (hA : AllD (Pc (-1)) (ZR X)) (n : ℕ) :
    (sR (Pc (-1)) n X).burgers.count Burger.C + (sR (Pc (-1)) n X).burgers.count Burger.H + n =
      (sR (Pc (-1)) n X).orders.count (Demand.ord Burger.C) +
        (sR (Pc (-1)) n X).orders.count (Demand.ord Burger.H) +
        (sR (Pc (-1)) n X).orders.count Demand.flex := by
  have h1 : cntW (sR (Pc (-1)) n X).toWord = -(n : ℤ) := by
    unfold sR; rw [cntW_reduce]
    have := (start_hit (-1) (Or.inr rfl) n _ hA).1
    show Wf _ _ = _
    rw [this]; ring
  rw [cnt_toWord] at h1
  have h2 := len_burgers (sR (Pc (-1)) n X).burgers
  have h3 := len_orders (sR (Pc (-1)) n X).orders
  omega

lemma lint_zR0_G (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    ∫⁻ X, (((zR (Pc (-1)) 0 X).orders.count (Demand.ord Burger.H) +
        (zR (Pc (-1)) 0 X).orders.count Demand.flex : ℕ) : ℝ≥0∞) ∂(mu p) ≤
      ∫⁻ X, ((zR (Pc (-1)) 0 X).burgers.count Burger.H : ℝ≥0∞) ∂(mu p) +
        ENNReal.ofReal ((1 - p) / 2) + ENNReal.ofReal p := by
  set q := (∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p)) / 4 with hq
  have hqfin : q ≠ ∞ := (ENNReal.div_lt_top hE.ne (by norm_num)).ne
  obtain ⟨hB, hO⟩ := exc_counts' p .H
  have key : ∀ v : Sym, v.isBurger = false →
      ∫⁻ X, (((phiR v (excursion X)).orders.count (Demand.ord Burger.H) +
          (phiR v (excursion X)).orders.count Demand.flex : ℕ) : ℝ≥0∞) ∂(mu p) ≤
        ∫⁻ X, ((phiR v (excursion X)).burgers.count Burger.H : ℝ≥0∞) ∂(mu p) +
          (if v = .order .H ∨ v = .flex then 1 else 0) := by
    intro v hv
    have hpt : ∀ᵐ X ∂(mu p),
        (((phiR v (excursion X)).orders.count (Demand.ord Burger.H) +
            (phiR v (excursion X)).orders.count Demand.flex : ℕ) : ℝ≥0∞) +
            ((excursion X).burgers.count Burger.H : ℝ≥0∞) ≤
          ((phiR v (excursion X)).burgers.count Burger.H : ℝ≥0∞) +
            (if v = .order .H ∨ v = .flex then 1 else 0) +
            ((excursion X).orders.count (Demand.ord Burger.H) : ℝ≥0∞) := by
      filter_upwards [exc_noflex p] with X hX
      have h' := gdiff_right v hv (excursion X) hX
      unfold phiR
      have h'' : (((reduce ((excursion X).toWord ++ (reduce [v]).toWord)).orders.count
          (Demand.ord Burger.H) + (reduce ((excursion X).toWord ++ (reduce [v]).toWord)).orders.count
          Demand.flex) + (excursion X).burgers.count Burger.H : ℕ) ≤
          ((reduce ((excursion X).toWord ++ (reduce [v]).toWord)).burgers.count Burger.H +
          (if v = .order .H ∨ v = .flex then 1 else 0) +
            (excursion X).orders.count (Demand.ord Burger.H) : ℕ) := by omega
      exact_mod_cast h''
    have hint := lintegral_mono_ae hpt
    rw [lint_exc_add p (fun r => (((phiR v r).orders.count (Demand.ord Burger.H) +
          (phiR v r).orders.count Demand.flex : ℕ) : ℝ≥0∞)) (fun r => (r.burgers.count Burger.H : ℝ≥0∞)),
      lint_exc_add p (fun r => ((phiR v r).burgers.count Burger.H : ℝ≥0∞) +
          (if v = .order .H ∨ v = .flex then 1 else 0))
        (fun r => (r.orders.count (Demand.ord Burger.H) : ℝ≥0∞)),
      lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      hB, hO] at hint
    exact (ENNReal.add_le_add_iff_right hqfin).1 hint
  rw [lint_zR0 p (fun r => ((r.orders.count (Demand.ord Burger.H) + r.orders.count Demand.flex : ℕ) : ℝ≥0∞)),
    lint_zR0 p (fun r => (r.burgers.count Burger.H : ℝ≥0∞))]
  have k1 := key (.order .H) rfl
  have k2 := key (.order .C) rfl
  have k3 := key .flex rfl
  simp only [true_or, or_true, if_true, show (Sym.order .C = Sym.order .H) = False by simp,
    show (Sym.order .C = Sym.flex) = False by simp, or_self, if_false, add_zero] at k1 k2 k3
  calc _ ≤ ENNReal.ofReal ((1 - p) / 2) *
          (∫⁻ X, ((phiR (.order .H) (excursion X)).burgers.count Burger.H : ℝ≥0∞) ∂(mu p) + 1) +
        ENNReal.ofReal ((1 - p) / 2) *
          ∫⁻ X, ((phiR (.order .C) (excursion X)).burgers.count Burger.H : ℝ≥0∞) ∂(mu p) +
        ENNReal.ofReal p *
          (∫⁻ X, ((phiR .flex (excursion X)).burgers.count Burger.H : ℝ≥0∞) ∂(mu p) + 1) := by
        gcongr
    _ = _ := by ring

lemma lint_RH_length (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    ∫⁻ X, ((zR predRH 0 X).length : ℝ≥0∞) ∂(mu p) < ∞ := by
  obtain ⟨hhit, hT⟩ := chainR1 p hE
  obtain ⟨hind, hid⟩ := iidR1 p
  have hW := wald_hit hind hid ZR1 adaptedZR1 hhit (fun r => (r.length : ℝ≥0∞))
  calc ∫⁻ X, ((zR predRH 0 X).length : ℝ≥0∞) ∂(mu p)
      ≤ ∫⁻ X, ∑ i ∈ Finset.range (TR1 X), ((zR (Pc (-1)) i X).length : ℝ≥0∞) ∂(mu p) := by
        apply lintegral_mono_ae
        filter_upwards [allR p, hhit] with X hA hh
        rw [zRH0_eq hA hh]
        exact_mod_cast sR_length_le (Pc (-1)) X (TR1 X)
    _ = _ := hW
    _ < ∞ := ENNReal.mul_lt_top (lint_zR0_fin p hE (fun r => r.length) (fun _ => le_rfl)) hT

lemma alg_drift2 {a d T y y' c1 c2 : ℝ≥0∞}
    (hint : a + T + y * T ≤ d + y' * T) (hy' : y' ≤ y + c1) (hc : c1 + c2 = 1)
    (hyT : y * T ≠ ∞) (hc1T : c1 * T ≠ ∞) (ha : a < ∞) (hpos : 0 < c2 * T) : a < d := by
  have h1 : a + T + y * T ≤ (d + c1 * T) + y * T := by
    calc a + T + y * T ≤ d + y' * T := hint
      _ ≤ d + (y + c1) * T := by gcongr
      _ = (d + c1 * T) + y * T := by ring
  have h2 : a + T ≤ d + c1 * T := (ENNReal.add_le_add_iff_right hyT).1 h1
  have h3 : (a + c2 * T) + c1 * T ≤ d + c1 * T := by
    calc (a + c2 * T) + c1 * T = a + (c1 + c2) * T := by ring
      _ = a + T := by rw [hc, one_mul]
      _ ≤ _ := h2
  have h4 : a + c2 * T ≤ d := (ENNReal.add_le_add_iff_right hc1T).1 h3
  exact lt_of_lt_of_le (ENNReal.lt_add_right ha.ne hpos.ne') h4

lemma drift_R2 (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) (hp : (p : ℝ) < 1) :
    ∫⁻ X, ((zR predRH 0 X).burgers.count Burger.C : ℝ≥0∞) ∂(mu p) <
      ∫⁻ X, (((zR predRH 0 X).orders.count (Demand.ord Burger.C) +
        (zR predRH 0 X).orders.count Demand.flex : ℕ) : ℝ≥0∞) ∂(mu p) := by
  obtain ⟨hhit, hT⟩ := chainR1 p hE
  obtain ⟨hind, hid⟩ := iidR1 p
  have hWH : ∫⁻ X, ∑ i ∈ Finset.range (TR1 X),
      ((zR (Pc (-1)) i X).burgers.count Burger.H : ℝ≥0∞) ∂(mu p) =
      (∫⁻ X, ((zR (Pc (-1)) 0 X).burgers.count Burger.H : ℝ≥0∞) ∂(mu p)) *
        ∫⁻ X, (TR1 X : ℝ≥0∞) ∂(mu p) :=
    wald_hit hind hid ZR1 adaptedZR1 hhit (fun r => (r.burgers.count Burger.H : ℝ≥0∞))
  have hWG : ∫⁻ X, ∑ i ∈ Finset.range (TR1 X),
      (((zR (Pc (-1)) i X).orders.count (Demand.ord Burger.H) +
        (zR (Pc (-1)) i X).orders.count Demand.flex : ℕ) : ℝ≥0∞) ∂(mu p) =
      (∫⁻ X, (((zR (Pc (-1)) 0 X).orders.count (Demand.ord Burger.H) +
        (zR (Pc (-1)) 0 X).orders.count Demand.flex : ℕ) : ℝ≥0∞) ∂(mu p)) *
        ∫⁻ X, (TR1 X : ℝ≥0∞) ∂(mu p) :=
    wald_hit hind hid ZR1 adaptedZR1 hhit
      (fun r => ((r.orders.count (Demand.ord Burger.H) + r.orders.count Demand.flex : ℕ) : ℝ≥0∞))
  have hpt : ∀ᵐ X ∂(mu p), ((zR predRH 0 X).burgers.count Burger.C : ℝ≥0∞) + (TR1 X : ℝ≥0∞) +
      ∑ i ∈ Finset.range (TR1 X), ((zR (Pc (-1)) i X).burgers.count Burger.H : ℝ≥0∞) ≤
      (((zR predRH 0 X).orders.count (Demand.ord Burger.C) +
        (zR predRH 0 X).orders.count Demand.flex : ℕ) : ℝ≥0∞) +
      ∑ i ∈ Finset.range (TR1 X), (((zR (Pc (-1)) i X).orders.count (Demand.ord Burger.H) +
        (zR (Pc (-1)) i X).orders.count Demand.flex : ℕ) : ℝ≥0∞) := by
    filter_upwards [allR p, hhit] with X hA hh
    rw [zRH0_eq hA hh]
    have hmem := Nat.sInf_mem (show {n | 1 ≤ n ∧ ZR1 n X = 0}.Nonempty from hh)
    have hH0 : (sR (Pc (-1)) (TR1 X) X).burgers.count Burger.H = 0 := hmem.2
    have g := G_sum X (TR1 X)
    have c := cnt_sR hA (TR1 X)
    have : (sR (Pc (-1)) (TR1 X) X).burgers.count Burger.C + TR1 X +
        ∑ i ∈ Finset.range (TR1 X), (zR (Pc (-1)) i X).burgers.count Burger.H ≤
        ((sR (Pc (-1)) (TR1 X) X).orders.count (Demand.ord Burger.C) +
          (sR (Pc (-1)) (TR1 X) X).orders.count Demand.flex) +
        ∑ i ∈ Finset.range (TR1 X), ((zR (Pc (-1)) i X).orders.count (Demand.ord Burger.H) +
          (zR (Pc (-1)) i X).orders.count Demand.flex) := by omega
    exact_mod_cast this
  have hmd : Measurable (fun X => (((zR predRH 0 X).orders.count (Demand.ord Burger.C) +
        (zR predRH 0 X).orders.count Demand.flex : ℕ) : ℝ≥0∞)) :=
    (measurable_of_countable (fun r : Reduced => ((r.orders.count (Demand.ord Burger.C) +
        r.orders.count Demand.flex : ℕ) : ℝ≥0∞))).comp (meas_zR predRH 0)
  have hint := lintegral_mono_ae hpt
  rw [lintegral_add_left hmd, hWG] at hint
  have hlow := (add_le_add (le_lintegral_add _ _) le_rfl).trans (le_lintegral_add _ _) |>.trans hint
  rw [hWH] at hlow
  have hy : ∫⁻ X, ((zR (Pc (-1)) 0 X).burgers.count Burger.H : ℝ≥0∞) ∂(mu p) < ∞ :=
    lint_zR0_fin p hE (fun r => r.burgers.count Burger.H) (fun r => count_le_length_b r _)
  have ha : ∫⁻ X, ((zR predRH 0 X).burgers.count Burger.C : ℝ≥0∞) ∂(mu p) < ∞ := by
    refine lt_of_le_of_lt ?_ (lint_RH_length p hE)
    apply lintegral_mono; intro X; dsimp only
    exact_mod_cast count_le_length_b (zR predRH 0 X) Burger.C
  have hT1 : 1 ≤ ∫⁻ X, (TR1 X : ℝ≥0∞) ∂(mu p) :=
    lintegral_ge_one ((hitTR1 p hE).mono fun X h => h.2.2)
  have hc : ENNReal.ofReal ((1 + p) / 2) + ENNReal.ofReal ((1 - p) / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by linarith [p.2.1]) (by linarith), ← ENNReal.ofReal_one]
    congr 1; ring
  have hy' := lint_zR0_G p hE
  have hc1 : ENNReal.ofReal ((1 - p) / 2) + ENNReal.ofReal p = ENNReal.ofReal ((1 + p) / 2) := by
    rw [← ENNReal.ofReal_add (by linarith) p.2.1]; congr 1; ring
  rw [add_assoc, hc1] at hy'
  refine alg_drift2 hlow hy' hc (ENNReal.mul_ne_top hy.ne hT.ne)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT.ne) ha ?_
  refine ENNReal.mul_pos ?_ (lt_of_lt_of_le one_pos hT1).ne'
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith

lemma R2_event_val {X : Seq} (k : ℕ)
    (hev : ∀ i ∈ Finset.range (k + 1), zR (Pc (-1)) i X ∈
      (if i = 0 then {⟨List.replicate (k + 1) (Demand.ord Burger.C), List.replicate k .H⟩} else
        {⟨[Demand.ord Burger.H], []⟩} : Set Reduced)) :
    TR1 X = k + 1 ∧ sR (Pc (-1)) (k + 1) X = ⟨List.replicate (k + 1) (Demand.ord Burger.C), []⟩ := by
  have hz0 : zR (Pc (-1)) 0 X =
      ⟨List.replicate (k + 1) (Demand.ord Burger.C), List.replicate k .H⟩ := by
    have := hev 0 (by simp); simpa using this
  have hzi : ∀ i, 1 ≤ i → i ≤ k → zR (Pc (-1)) i X = ⟨[Demand.ord Burger.H], []⟩ := by
    intro i hi1 hik
    have := hev i (by simp; omega); simpa [show i ≠ 0 by omega] using this
  have hs : ∀ i ≤ k, sR (Pc (-1)) (i + 1) X =
      ⟨List.replicate (k + 1) (Demand.ord Burger.C), List.replicate (k - i) .H⟩ := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [sR_succ, sR_zero, hz0, show (Reduced.empty).toWord = [] from rfl, List.nil_append,
        reduce_toWord]
      simp
    | succ i ih =>
      intro hi
      rw [sR_succ, ih (by omega), hzi (i + 1) (by omega) hi]
      have e := step_h (k - (i + 1)) (k + 1)
      rw [show k - (i + 1) + 1 = k - i by omega] at e
      exact e
  have hZ : ∀ i ≤ k, ZR1 (i + 1) X = k - i := by
    intro i hi; unfold ZR1; rw [hs i hi]; simp [List.count_replicate]
  refine ⟨?_, by simpa using hs k le_rfl⟩
  have hmem : k + 1 ∈ {n : ℕ | 1 ≤ n ∧ ZR1 n X = 0} := ⟨by omega, by rw [hZ k le_rfl]; simp⟩
  unfold TR1
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨k + 1, hmem⟩
    rintro n ⟨hn1, hn0⟩
    by_contra hlt; push_neg at hlt
    have := hZ (n - 1) (by omega)
    rw [Nat.sub_add_cancel hn1] at this
    omega

lemma hpos_R2 (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) (hp' : (p : ℝ) < 1)
    (k : ℕ) :
    0 < mu p {X | (zR predRH 0 X).burgers.count Burger.C = 0 ∧
      k ≤ (zR predRH 0 X).orders.count (Demand.ord Burger.C) +
        (zR predRH 0 X).orders.count Demand.flex} := by
  obtain ⟨hind1, hid1⟩ := iidR1 p
  set s : ℕ → Set Reduced := fun i =>
    if i = 0 then {⟨List.replicate (k + 1) (Demand.ord Burger.C), List.replicate k .H⟩} else
      {⟨[Demand.ord Burger.H], []⟩} with hs
  have hs0 : ∀ i, 0 < mu p {X | zR (Pc (-1)) 0 X ∈ s i} := by
    intro i
    by_cases hi : i = 0
    · have h1 : s i = {⟨List.replicate (k + 1) (Demand.ord Burger.C), List.replicate k .H⟩} := by
        rw [hs]; simp [hi]
      rw [h1]
      exact zR0_word_pos p hp' .H k
    · have h1 : s i = {⟨[Demand.ord Burger.H], []⟩} := by rw [hs]; simp [hi]
      rw [h1]
      exact zR0_word_pos p hp' .C 0
  have hpos := joint_pos p hind1 hid1 k s hs0
  refine lt_of_lt_of_le hpos (measure_mono_ae ?_)
  filter_upwards [hitTR1 p hE] with X hX hev
  obtain ⟨hA, hh, -⟩ := hX
  obtain ⟨hT, hsk⟩ := R2_event_val k hev
  show _ ∧ _
  rw [zRH0_eq hA hh, hT, hsk]
  simp [List.count_replicate]

/-- At `p = 1`, `T₁ = 1` and the first `R^H` block has no burgers. -/
lemma zRH0_noburger (hp : (p : ℝ) = 1) : ∀ᵐ X ∂(mu p), (zR predRH 0 X).burgers = [] := by
  filter_upwards [allR p, zR0_noburger p hp] with X hA hX
  have h1 : ZR1 1 X = 0 := by
    unfold ZR1; rw [sR_succ, sR_zero]
    have : (Reduced.empty.toWord ++ (zR (Pc (-1)) 0 X).toWord) = (zR (Pc (-1)) 0 X).toWord := by
      simp [Reduced.empty, Reduced.toWord]
    rw [this, reduce_toWord, hX]; rfl
  have hh : ∃ n, 1 ≤ n ∧ ZR1 n X = 0 := ⟨1, le_rfl, h1⟩
  have hT : TR1 X = 1 := by
    have hmem := Nat.sInf_mem (show {n | 1 ≤ n ∧ ZR1 n X = 0}.Nonempty from hh)
    have := Nat.sInf_le (show 1 ∈ {n : ℕ | 1 ≤ n ∧ ZR1 n X = 0} from ⟨le_rfl, h1⟩)
    unfold TR1; have := hmem.1; omega
  rw [zRH0_eq hA hh, hT, sR_succ, sR_zero]
  have : (Reduced.empty.toWord ++ (zR (Pc (-1)) 0 X).toWord) = (zR (Pc (-1)) 0 X).toWord := by
    simp [Reduced.empty, Reduced.toWord]
  rw [this, reduce_toWord, hX]

theorem chainR2 (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    (∀ᵐ X ∂(mu p), ∃ n, 1 ≤ n ∧ ZR2 n X = 0) ∧ ∫⁻ X, (TR2 X : ℝ≥0∞) ∂(mu p) < ∞ := by
  obtain ⟨hind, hid, hall⟩ := iid_zR p (hD_RH p hE)
  by_cases hp : (p : ℝ) = 1
  · apply hit_one
    filter_upwards [zRH0_noburger p hp] with X hX
    unfold ZR2; rw [sR_succ, sR_zero]
    have : (Reduced.empty.toWord ++ (zR predRH 0 X).toWord) = (zR predRH 0 X).toWord := by
      simp [Reduced.empty, Reduced.toWord]
    rw [this, reduce_toWord, hX]; rfl
  have hp' : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 hp
  have hafin : ∫⁻ X, ((zR predRH 0 X).burgers.count Burger.C : ℝ≥0∞) ∂(mu p) < ∞ := by
    refine lt_of_le_of_lt ?_ (lint_RH_length p hE)
    apply lintegral_mono; intro X; dsimp only
    exact_mod_cast count_le_length_b (zR predRH 0 X) Burger.C
  refine lindley hind hid (fun z => z.burgers.count Burger.C)
    (fun z => z.orders.count (Demand.ord Burger.C) + z.orders.count Demand.flex) ZR2
    adaptedZR2 ?_ ?_ (drift_R2 p hE hp') ?_
  · refine lt_of_le_of_lt (lintegral_mono_ae ?_) hafin
    filter_upwards [hall] with X hX
    have := ZR2_rec hX 0
    simp [ZR2, sR_zero, Reduced.empty] at this ⊢
    exact_mod_cast this
  · intro n
    filter_upwards [hall] with X hX
    exact ZR2_rec hX n
  · intro k _
    right
    exact hpos_R2 p hE hp' k

lemma burgers_C_sRH {X : Seq} (hA : AllD predRH (ZR X)) :
    ∀ n, ∀ b ∈ (sR predRH n X).burgers, b = Burger.C := by
  intro n
  induction n with
  | zero => simp [sR_zero, Reduced.empty]
  | succ n ih =>
    intro b hb
    rw [sR_succ] at hb
    rcases burgers_mem_append _ _ _ hb with h | h
    · rw [reduce_toWord] at h; exact ih b h
    · rw [reduce_toWord] at h
      have hb' := blk_P hA n
      cases b
      · rfl
      · exact absurd h hb'.1

lemma window_B {X : Seq} (hD : ZR X ∈ Dset predB) :
    window X 1 (Btime X 1) = reduce (pre (tau predB (ZR X)) (ZR X)) := by
  have hset : {j | Bpred X j} = {j | predB (pre j (ZR X))} := by
    ext j; exact Bpred_iff X j
  have h1 : Btime X 1 = ((sInf {j | predB (pre j (ZR X))} : ℕ) : ℤ) := by
    simp only [Btime, one_ne_zero, if_false, Nat.sub_self, Nat.nth_zero]
    rw [← hset]
  rw [h1, window, seg_ZR, sInf_pre hD]

theorem one_to_five (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    (∀ᵐ X ∂(mu p), ∃ j, Bpred X j) ∧
      ∫⁻ X, ((window X 1 (Btime X 1)).length : ℝ≥0∞) ∂(mu p) < ∞ := by
  obtain ⟨hhit, hT⟩ := chainR2 p hE
  obtain ⟨hind, hid, hall⟩ := iid_zR p (hD_RH p hE)
  have key : ∀ X, AllD predRH (ZR X) → (∃ n, 1 ≤ n ∧ ZR2 n X = 0) →
      ZR X ∈ Dset predB ∧ tau predB (ZR X) ≤ start predRH (TR2 X) (ZR X) := by
    intro X hA hh
    have hmem := Nat.sInf_mem (show {n | 1 ≤ n ∧ ZR2 n X = 0}.Nonempty from hh)
    have hnil : (sR predRH (TR2 X) X).burgers = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro b hb
      have := burgers_C_sRH hA _ b hb
      subst this
      exact (List.count_eq_zero.1 hmem.2) hb
    have hge : 1 ≤ start predRH (TR2 X) (ZR X) := by
      have h1 : 1 ≤ TR2 X := hmem.1
      have h2 : TR2 X ≤ start predRH (TR2 X) (ZR X) :=
        (start_strictMono predRH_nil hA).id_le (TR2 X)
      omega
    exact tau_le_of (show predB _ from ⟨pre_ne_nil _ (by omega), hnil⟩)
  refine ⟨?_, ?_⟩
  · filter_upwards [hall, hhit] with X hA hh
    have hD := (key X hA hh).1
    exact ⟨tau predB (ZR X), (Bpred_iff X _).2 (tau_spec hD).1⟩
  · have hW := wald_hit hind hid ZR2 adaptedZR2 hhit (fun r => (r.length : ℝ≥0∞))
    calc ∫⁻ X, ((window X 1 (Btime X 1)).length : ℝ≥0∞) ∂(mu p)
        ≤ ∫⁻ X, ∑ i ∈ Finset.range (TR2 X), ((zR predRH i X).length : ℝ≥0∞) ∂(mu p) := by
          apply lintegral_mono_ae
          filter_upwards [hall, hhit] with X hA hh
          obtain ⟨hD, hle⟩ := key X hA hh
          rw [window_B hD]
          have h1 : (reduce (pre (tau predB (ZR X)) (ZR X))).length =
              (reduce (pre (tau predB (ZR X)) (ZR X))).orders.length := by
            simp [Reduced.length, (tau_spec hD).1.2]
          have h2 := orders_mono_pre (ZR X) hle
          have h3 : (sR predRH (TR2 X) X).orders.length ≤ (sR predRH (TR2 X) X).length := by
            simp [Reduced.length]
          have h4 := sR_length_le predRH X (TR2 X)
          unfold sR at h3 h4
          rw [h1]; exact_mod_cast h2.trans (h3.trans h4)
      _ = _ := hW
      _ < ∞ := ENNReal.mul_lt_top (lint_RH_length p hE) hT

end R2

/-! ## L6, the converse directions `(k) → (1)` -/

section conv

open Blk

variable (p : unitInterval)

lemma exc_cnt0 : ∀ᵐ X ∂(mu p), cntW (excursion X).toWord = 0 := by
  filter_upwards [exc_ae p, allR p] with X hEX hRX
  have hQ := dropLast_Q (Pc_nil (-1) (by norm_num)) hfac_R (allD_mem hRX)
  rw [hEX]; unfold Ex; rw [cntW_reduce]; exact hQ.1

lemma len_two_orders (r : Reduced) (h : cntW r.toWord = 0) :
    (r.length : ℝ≥0∞) = 2 * r.orders.length := by
  rw [cnt_toWord] at h
  have : r.length = 2 * r.orders.length := by unfold Reduced.length; omega
  rw [this]; push_cast; ring

lemma excL_bound :
    ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) ≤
      2 * ∫⁻ X, ((zL (Pc 1) 0 X).burgers.length : ℝ≥0∞) ∂(mu p) := by
  have h1 : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) =
      2 * ∫⁻ X, ((excursion X).burgers.length : ℝ≥0∞) ∂(mu p) := by
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    exact lintegral_congr_ae ((exc_cnt0 p).mono fun X h => len_two_burgers _ h)
  have hsuf : ∀ (b : Sym) (e : Reduced), e.burgers.length ≤ (phiL b e).burgers.length := by
    intro b e
    have := (burgers_suffix_reduce_append (reduce [b]).toWord e.toWord).length_le
    rwa [reduce_toWord] at this
  rw [h1, lint_zL0 p (fun r => (r.burgers.length : ℝ≥0∞))]
  gcongr 2 * ?_
  calc ∫⁻ X, ((excursion X).burgers.length : ℝ≥0∞) ∂(mu p)
      = 2⁻¹ * ∫⁻ X, ((excursion X).burgers.length : ℝ≥0∞) ∂(mu p) +
          2⁻¹ * ∫⁻ X, ((excursion X).burgers.length : ℝ≥0∞) ∂(mu p) := by
        rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    _ ≤ _ := by
        have hm : ∀ b, ∫⁻ X, ((excursion X).burgers.length : ℝ≥0∞) ∂(mu p) ≤
            ∫⁻ X, ((phiL b (excursion X)).burgers.length : ℝ≥0∞) ∂(mu p) :=
          fun b => lintegral_mono fun X => Nat.cast_le.mpr (hsuf b (excursion X))
        exact add_le_add (mul_le_mul' le_rfl (hm _)) (mul_le_mul' le_rfl (hm _))

lemma excR_bound :
    ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) ≤
      2 * ∫⁻ X, ((zR (Pc (-1)) 0 X).orders.length : ℝ≥0∞) ∂(mu p) := by
  have h1 : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) =
      2 * ∫⁻ X, ((excursion X).orders.length : ℝ≥0∞) ∂(mu p) := by
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    exact lintegral_congr_ae ((exc_cnt0 p).mono fun X h => len_two_orders _ h)
  have hpre : ∀ (v : Sym) (e : Reduced), e.orders.length ≤ (phiR v e).orders.length := by
    intro v e
    have := (orders_prefix_reduce_append e.toWord (reduce [v]).toWord).length_le
    rwa [reduce_toWord] at this
  rw [h1, lint_zR0 p (fun r => (r.orders.length : ℝ≥0∞))]
  gcongr 2 * ?_
  have hw : ENNReal.ofReal ((1 - p) / 2) + ENNReal.ofReal ((1 - p) / 2) + ENNReal.ofReal p = 1 := by
    rw [← ENNReal.ofReal_add (by linarith [p.2.2]) (by linarith [p.2.2]),
      ← ENNReal.ofReal_add (by linarith [p.2.2]) p.2.1, ← ENNReal.ofReal_one]
    congr 1; ring
  calc ∫⁻ X, ((excursion X).orders.length : ℝ≥0∞) ∂(mu p)
      = ENNReal.ofReal ((1 - p) / 2) * ∫⁻ X, ((excursion X).orders.length : ℝ≥0∞) ∂(mu p) +
          ENNReal.ofReal ((1 - p) / 2) * ∫⁻ X, ((excursion X).orders.length : ℝ≥0∞) ∂(mu p) +
          ENNReal.ofReal p * ∫⁻ X, ((excursion X).orders.length : ℝ≥0∞) ∂(mu p) := by
        rw [← add_mul, ← add_mul, hw, one_mul]
    _ ≤ _ := by
        have hm : ∀ v, ∫⁻ X, ((excursion X).orders.length : ℝ≥0∞) ∂(mu p) ≤
            ∫⁻ X, ((phiR v (excursion X)).orders.length : ℝ≥0∞) ∂(mu p) :=
          fun v => lintegral_mono fun X => Nat.cast_le.mpr (hpre v (excursion X))
        exact add_le_add (add_le_add (mul_le_mul' le_rfl (hm _)) (mul_le_mul' le_rfl (hm _)))
          (mul_le_mul' le_rfl (hm _))

lemma start_one {E : Type*} (P : List E → Prop) (ω : ℕ → E) : start P 1 ω = tau P ω := by
  simp [start]

lemma tau_rec_le (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) {ω : ℕ → Sym} (hA : AllD (Pc σ) ω) {m : ℕ}
    (hm : isRec σ (pre m ω)) : tau (Pc σ) ω ≤ m := by
  obtain ⟨n, hn, rfl⟩ := (rec_iff_start σ hσ hA m).1 hm
  rw [← start_one]
  exact start_mono (Pc_nil σ (by rcases hσ with rfl | rfl <;> norm_num)) hA hn

theorem two_to_one (h : (∀ᵐ X ∂(mu p), ∃ j, LHpred X j) ∧
    ∫⁻ X, ((window X (-LHtime X 1) 0).length : ℝ≥0∞) ∂(mu p) < ∞) :
    ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞ := by
  refine lt_of_le_of_lt (excL_bound p) (ENNReal.mul_lt_top (by norm_num) ?_)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) h.2
  filter_upwards [allL p, h.1] with X hA hj
  obtain ⟨j, hj⟩ := hj
  have hD : ZL X ∈ Dset predLH := ⟨_, (LHpred_iff X j).1 hj⟩
  have hle := tau_rec_le 1 (Or.inl rfl) hA (tau_spec hD).1.2
  rw [window_LH hD]
  show ((reduce (blk (Pc 1) 0 (ZL X)).reverse).burgers.length : ℝ≥0∞) ≤ _
  rw [blk_zero]
  have := burgers_mono_pre (ZL X) hle
  have h2 : (reduce (pre (tau predLH (ZL X)) (ZL X)).reverse).burgers.length ≤
      (reduce (pre (tau predLH (ZL X)) (ZL X)).reverse).length := by simp [Reduced.length]
  exact_mod_cast this.trans h2

theorem three_to_one (h : (∀ᵐ X ∂(mu p), ∃ j, RHpred X j) ∧
    ∫⁻ X, ((window X 1 (RHtime X 1)).length : ℝ≥0∞) ∂(mu p) < ∞) :
    ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞ := by
  refine lt_of_le_of_lt (excR_bound p) (ENNReal.mul_lt_top (by norm_num) ?_)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) h.2
  filter_upwards [allR p, h.1] with X hA hj
  obtain ⟨j, hj⟩ := hj
  have hD : ZR X ∈ Dset predRH := ⟨_, (RHpred_iff X j).1 hj⟩
  have hle := tau_rec_le (-1) (Or.inr rfl) hA (tau_spec hD).1.2
  rw [window_RH hD]
  show ((reduce (blk (Pc (-1)) 0 (ZR X))).orders.length : ℝ≥0∞) ≤ _
  rw [blk_zero]
  have := orders_mono_pre (ZR X) hle
  have h2 : (reduce (pre (tau predRH (ZR X)) (ZR X))).orders.length ≤
      (reduce (pre (tau predRH (ZR X)) (ZR X))).length := by simp [Reduced.length]
  exact_mod_cast this.trans h2

/-! ### `(4) → (1)` -/

def ZO (n : ℕ) (X : Seq) : ℕ := if 1 ≤ (sL predO n X).burgers.length then 0 else 1

def TO (X : Seq) : ℕ := sInf {n : ℕ | 1 ≤ n ∧ ZO n X = 0}

lemma noorders_sLO {X : Seq} (hA : AllD predO (ZL X)) (n : ℕ) : (sL predO n X).orders = [] := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · exact (ren_start predO_nil ren_O hA n hn).2

lemma ZO_rec {X : Seq} (hA : AllD predO (ZL X)) (n : ℕ) :
    ZO (n + 1) X ≤ (ZO n X - (zL predO n X).burgers.length) + 0 := by
  have hmono : (sL predO n X).burgers.length ≤ (sL predO (n + 1) X).burgers.length := by
    rw [sL_succ]
    have := (burgers_suffix_reduce_append (zL predO n X).toWord (sL predO n X).toWord).length_le
    rwa [reduce_toWord] at this
  have hz : (zL predO n X).burgers.length ≤ (sL predO (n + 1) X).burgers.length := by
    rw [sL_succ, reduce_concat, noorders_sLO hA n]
    simp
  unfold ZO
  split_ifs <;> omega

lemma adaptedZO : ∀ n, Measurable[ltFiltration (zL predO) (meas_zL predO) n] (ZO n) :=
  fun n => adapted_of (adapted_sL predO)
    (fun r : Reduced => if 1 ≤ r.burgers.length then 0 else 1) n

lemma zO_C_pos : 0 < mu p {X | zL predO 0 X = ⟨[], [Burger.C]⟩} := by
  have hT : [Sym.burger .C] ∈ Tset predO [Sym.burger .C].length := by
    refine ⟨⟨by simp, rfl⟩, fun k hk => ?_⟩
    simp at hk; subst hk; exact predO_nil
  have hsub : {X | pre [Sym.burger .C].length (ZL X) = [Sym.burger .C]} ⊆
      {X | zL predO 0 X = ⟨[], [Burger.C]⟩} := by
    intro X hX
    obtain ⟨-, hb0⟩ := blk0_of_prefix hX hT
    show reduce (blk predO 0 (ZL X)).reverse = _
    rw [blk_zero, hb0]; rfl
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [muL_pre]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [symLaw_single]; simp [symWeight]

theorem four_to_one (h : (∀ᵐ X ∂(mu p), ∃ j, Opred X j) ∧
    ∫⁻ X, ((window X (-Otime X 1) 0).length : ℝ≥0∞) ∂(mu p) < ∞) :
    ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞ := by
  have hD : ∀ᵐ X ∂(mu p), ZL X ∈ Dset predO := by
    filter_upwards [h.1] with X hj
    obtain ⟨j, hj⟩ := hj
    exact ⟨_, (Opred_iff X j).1 hj⟩
  obtain ⟨hind, hid, hall⟩ := iid_zL p hD
  have hz0 : ∫⁻ X, ((zL predO 0 X).length : ℝ≥0∞) ∂(mu p) < ∞ := by
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) h.2
    filter_upwards [hD] with X hX
    rw [window_O hX]; unfold zL; rw [blk_zero]; rfl
  have hpos1 : 0 < ∫⁻ X, ((zL predO 0 X).burgers.length : ℝ≥0∞) ∂(mu p) := by
    have hm : Measurable (fun X => ((zL predO 0 X).burgers.length : ℝ≥0∞)) :=
      (measurable_of_countable (fun r : Reduced => (r.burgers.length : ℝ≥0∞))).comp
        (meas_zL predO 0)
    refine lt_of_lt_of_le ?_ (lintegral_mono (f := ({X | zL predO 0 X = ⟨[], [Burger.C]⟩} :
      Set Seq).indicator 1) fun X => ?_)
    · have hms : MeasurableSet {X | zL predO 0 X = ⟨[], [Burger.C]⟩} :=
        (meas_zL predO 0) (measurableSet_singleton _)
      rw [lintegral_indicator_one hms]
      exact zO_C_pos p
    · by_cases hX : X ∈ ({X | zL predO 0 X = ⟨[], [Burger.C]⟩} : Set Seq)
      · rw [Set.indicator_of_mem hX]; simp only [Set.mem_setOf_eq] at hX; simp [hX]
      · rw [Set.indicator_of_notMem hX]; exact zero_le
  obtain ⟨hhit, hT⟩ := lindley hind hid (fun _ => 0) (fun z => z.burgers.length) ZO adaptedZO
    (by
      calc ∫⁻ X, (ZO 1 X : ℝ≥0∞) ∂(mu p) ≤ ∫⁻ _X, 1 ∂(mu p) :=
            lintegral_mono fun X => by unfold ZO; split_ifs <;> simp
        _ < ∞ := by simp)
    (fun n => by filter_upwards [hall] with X hX; exact ZO_rec hX n)
    (by simpa using hpos1)
    (by
      intro k hk
      by_cases hk1 : k = 1
      · right
        subst hk1
        refine lt_of_lt_of_le (zO_C_pos p) (measure_mono fun X hX => ?_)
        simp only [Set.mem_setOf_eq] at hX ⊢
        rw [hX]; simp
      · left
        intro n _
        exact ae_of_all _ fun X => by unfold ZO; split_ifs <;> omega)
  have hW := wald_hit hind hid ZO adaptedZO hhit (fun r => (r.length : ℝ≥0∞))
  refine lt_of_le_of_lt (excL_bound p) (ENNReal.mul_lt_top (by norm_num) ?_)
  calc ∫⁻ X, ((zL (Pc 1) 0 X).burgers.length : ℝ≥0∞) ∂(mu p)
      ≤ ∫⁻ X, ∑ i ∈ Finset.range (TO X), ((zL predO i X).length : ℝ≥0∞) ∂(mu p) := by
        apply lintegral_mono_ae
        filter_upwards [hall, hhit, allL p] with X hA hh hL
        have hmem := Nat.sInf_mem (show {n | 1 ≤ n ∧ ZO n X = 0}.Nonempty from hh)
        have hB : 1 ≤ (sL predO (TO X) X).burgers.length := by
          have := hmem.2; unfold ZO at this; split_ifs at this with h0
          · exact h0
        have hcnt : cntW (pre (start predO (TO X) (ZL X)) (ZL X)) =
            (sL predO (TO X) X).burgers.length := by
          rw [← cntW_rev, ← cntW_reduce]
          show cntW (sL predO (TO X) X).toWord = _
          rw [cnt_toWord, noorders_sLO hA]; simp
        obtain ⟨i, hi, e⟩ := ivt_up (Wf (ZL X)) (Wf_zero _) (Wf_step _) 1 (by norm_num)
          (start predO (TO X) (ZL X)) (by show 1 ≤ cntW _; rw [hcnt]; exact_mod_cast hB)
        have hle : tau (Pc 1) (ZL X) ≤ start predO (TO X) (ZL X) :=
          ((tau_le_of (Q := Pc 1) (show Pc 1 (pre i (ZL X)) from e)).2).trans hi
        show ((reduce (blk (Pc 1) 0 (ZL X)).reverse).burgers.length : ℝ≥0∞) ≤ _
        rw [blk_zero]
        have h1 := burgers_mono_pre (ZL X) hle
        have h3 : (sL predO (TO X) X).burgers.length ≤ (sL predO (TO X) X).length := by
          simp [Reduced.length]
        have h4 := sL_length_le predO X (TO X)
        unfold sL at h3 h4
        exact_mod_cast h1.trans (h3.trans h4)
    _ = _ := hW
    _ < ∞ := ENNReal.mul_lt_top hz0 hT

/-! ### `(5) → (1)` -/

def ZB (n : ℕ) (X : Seq) : ℕ := if 1 ≤ (sR predB n X).orders.length then 0 else 1

def TB (X : Seq) : ℕ := sInf {n : ℕ | 1 ≤ n ∧ ZB n X = 0}

lemma noburgers_sRB {X : Seq} (hA : AllD predB (ZR X)) (n : ℕ) : (sR predB n X).burgers = [] := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · exact (ren_start predB_nil ren_B hA n hn).2

lemma fold_fill_nob (os : List Demand) : ∀ r : Reduced, r.burgers = [] →
    os.foldl Reduced.fill r = ⟨r.orders ++ os, []⟩ := by
  induction os with
  | nil => intro r hr; cases r; simp_all
  | cons o os ih =>
    intro r hr
    rw [List.foldl_cons]
    have : r.fill o = ⟨r.orders ++ [o], []⟩ := by
      unfold Reduced.fill; rw [hr]; rfl
    rw [this, ih _ rfl]; simp

lemma ZB_rec {X : Seq} (hA : AllD predB (ZR X)) (n : ℕ) :
    ZB (n + 1) X ≤ (ZB n X - (zR predB n X).orders.length) + 0 := by
  have hmono : (sR predB n X).orders.length ≤ (sR predB (n + 1) X).orders.length := by
    rw [sR_succ]
    have := (orders_prefix_reduce_append (sR predB n X).toWord (zR predB n X).toWord).length_le
    rwa [reduce_toWord] at this
  have hz : (zR predB n X).orders.length ≤ (sR predB (n + 1) X).orders.length := by
    rw [sR_succ, reduce_concat, fold_fill_nob _ _ (noburgers_sRB hA n)]
    simp
  unfold ZB
  split_ifs <;> omega

lemma adaptedZB : ∀ n, Measurable[ltFiltration (zR predB) (meas_zR predB) n] (ZB n) :=
  fun n => adapted_of (adapted_sR predB)
    (fun r : Reduced => if 1 ≤ r.orders.length then 0 else 1) n

lemma zB_pos : ∃ o : Demand, 0 < mu p {X | zR predB 0 X = ⟨[o], []⟩} := by
  have key : ∀ o : Demand, 0 < symLaw p {o.toSym} →
      0 < mu p {X | zR predB 0 X = ⟨[o], []⟩} := by
    intro o ho
    have hT : [o.toSym] ∈ Tset predB [o.toSym].length := by
      refine ⟨⟨by simp, ?_⟩, fun k hk => ?_⟩
      · rcases o with (_ | _) | _ <;> rfl
      · simp at hk; subst hk; exact predB_nil
    have hsub : {X | pre [o.toSym].length (ZR X) = [o.toSym]} ⊆
        {X | zR predB 0 X = ⟨[o], []⟩} := by
      intro X hX
      obtain ⟨-, hb0⟩ := blk0_of_prefix hX hT
      show reduce (blk predB 0 (ZR X)) = _
      rw [blk_zero, hb0]; rcases o with (_ | _) | _ <;> rfl
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [muR_pre]
    simpa using ho
  by_cases hp : (p : ℝ) < 1
  · exact ⟨_, key (.ord .C) (symLaw_pos p hp _ (by simp [Demand.toSym]))⟩
  · refine ⟨_, key .flex ?_⟩
    rw [symLaw_single]; simp only [symWeight, Demand.toSym]
    apply ENNReal.ofReal_pos.2
    have := p.2.2; linarith

theorem five_to_one (h : (∀ᵐ X ∂(mu p), ∃ j, Bpred X j) ∧
    ∫⁻ X, ((window X 1 (Btime X 1)).length : ℝ≥0∞) ∂(mu p) < ∞) :
    ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞ := by
  have hD : ∀ᵐ X ∂(mu p), ZR X ∈ Dset predB := by
    filter_upwards [h.1] with X hj
    obtain ⟨j, hj⟩ := hj
    exact ⟨_, (Bpred_iff X j).1 hj⟩
  obtain ⟨hind, hid, hall⟩ := iid_zR p hD
  have hz0 : ∫⁻ X, ((zR predB 0 X).length : ℝ≥0∞) ∂(mu p) < ∞ := by
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) h.2
    filter_upwards [hD] with X hX
    rw [window_B hX]; unfold zR; rw [blk_zero]; rfl
  obtain ⟨o, ho⟩ := zB_pos p
  have hpos1 : 0 < ∫⁻ X, ((zR predB 0 X).orders.length : ℝ≥0∞) ∂(mu p) := by
    refine lt_of_lt_of_le ?_ (lintegral_mono (f := ({X | zR predB 0 X = ⟨[o], []⟩} :
      Set Seq).indicator 1) fun X => ?_)
    · have hms : MeasurableSet {X | zR predB 0 X = ⟨[o], []⟩} :=
        (meas_zR predB 0) (measurableSet_singleton _)
      rw [lintegral_indicator_one hms]
      exact ho
    · by_cases hX : X ∈ ({X | zR predB 0 X = ⟨[o], []⟩} : Set Seq)
      · rw [Set.indicator_of_mem hX]; simp only [Set.mem_setOf_eq] at hX; simp [hX]
      · rw [Set.indicator_of_notMem hX]; exact zero_le
  obtain ⟨hhit, hT⟩ := lindley hind hid (fun _ => 0) (fun z => z.orders.length) ZB adaptedZB
    (by
      calc ∫⁻ X, (ZB 1 X : ℝ≥0∞) ∂(mu p) ≤ ∫⁻ _X, 1 ∂(mu p) :=
            lintegral_mono fun X => by unfold ZB; split_ifs <;> simp
        _ < ∞ := by simp)
    (fun n => by filter_upwards [hall] with X hX; exact ZB_rec hX n)
    (by simpa using hpos1)
    (by
      intro k hk
      by_cases hk1 : k = 1
      · right
        subst hk1
        refine lt_of_lt_of_le ho (measure_mono fun X hX => ?_)
        simp only [Set.mem_setOf_eq] at hX ⊢
        rw [hX]; simp
      · left
        intro n _
        exact ae_of_all _ fun X => by unfold ZB; split_ifs <;> omega)
  have hW := wald_hit hind hid ZB adaptedZB hhit (fun r => (r.length : ℝ≥0∞))
  refine lt_of_le_of_lt (excR_bound p) (ENNReal.mul_lt_top (by norm_num) ?_)
  calc ∫⁻ X, ((zR (Pc (-1)) 0 X).orders.length : ℝ≥0∞) ∂(mu p)
      ≤ ∫⁻ X, ∑ i ∈ Finset.range (TB X), ((zR predB i X).length : ℝ≥0∞) ∂(mu p) := by
        apply lintegral_mono_ae
        filter_upwards [hall, hhit, allR p] with X hA hh hL
        have hmem := Nat.sInf_mem (show {n | 1 ≤ n ∧ ZB n X = 0}.Nonempty from hh)
        have hO : 1 ≤ (sR predB (TB X) X).orders.length := by
          have := hmem.2; unfold ZB at this; split_ifs at this with h0
          · exact h0
        have hcnt : cntW (pre (start predB (TB X) (ZR X)) (ZR X)) =
            -((sR predB (TB X) X).orders.length : ℤ) := by
          rw [← cntW_reduce]
          show cntW (sR predB (TB X) X).toWord = _
          rw [cnt_toWord, noburgers_sRB hA]; simp
        obtain ⟨i, hi, e⟩ := ivt_dn (Wf (ZR X)) (Wf_zero _) (Wf_step _) (-1) (by norm_num)
          (start predB (TB X) (ZR X)) (by
            show cntW _ ≤ -1; rw [hcnt]
            have h1 : (1 : ℤ) ≤ ((sR predB (TB X) X).orders.length : ℤ) := by exact_mod_cast hO
            omega)
        have hle : tau (Pc (-1)) (ZR X) ≤ start predB (TB X) (ZR X) :=
          ((tau_le_of (Q := Pc (-1)) (show Pc (-1) (pre i (ZR X)) from e)).2).trans hi
        show ((reduce (blk (Pc (-1)) 0 (ZR X))).orders.length : ℝ≥0∞) ≤ _
        rw [blk_zero]
        have h1 := orders_mono_pre (ZR X) hle
        have h3 : (sR predB (TB X) X).orders.length ≤ (sR predB (TB X) X).length := by
          simp [Reduced.length]
        have h4 := sR_length_le predB X (TB X)
        unfold sR at h3 h4
        exact_mod_cast h1.trans (h3.trans h4)
    _ = _ := hW
    _ < ∞ := ENNReal.mul_lt_top hz0 hT

end conv

end Frac

open Frac in
/-- **L6** (`l.finiteexpectationequivalence`, l.512). The following are equivalent:
1. `E|E| < ∞`;
2. `E|X(-L^H_1, 0)| < ∞`;
3. `E|X(1, R^H_1)| < ∞`;
4. `O_1 < ∞` a.s. and `E|X(-O_1, 0)| < ∞`;
5. `B_1 < ∞` a.s. and `E|X(1, B_1)| < ∞`.

FAITHFULNESS NOTE: in items 2 and 3 the paper leaves implicit that `L^H_1` and `R^H_1` are a.s.
finite (otherwise the word is infinite and has infinite length). Our times have junk value `0`
when they do not exist, so we state that finiteness explicitly, as items 4 and 5 do. -/
theorem _root_.Sheffield.finiteexpectationequivalence (p : unitInterval) :
    List.TFAE
      [∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞,
       (∀ᵐ X ∂(mu p), ∃ j, LHpred X j) ∧
         ∫⁻ X, ((window X (-LHtime X 1) 0).length : ℝ≥0∞) ∂(mu p) < ∞,
       (∀ᵐ X ∂(mu p), ∃ j, RHpred X j) ∧
         ∫⁻ X, ((window X 1 (RHtime X 1)).length : ℝ≥0∞) ∂(mu p) < ∞,
       (∀ᵐ X ∂(mu p), ∃ j, Opred X j) ∧
         ∫⁻ X, ((window X (-Otime X 1) 0).length : ℝ≥0∞) ∂(mu p) < ∞,
       (∀ᵐ X ∂(mu p), ∃ j, Bpred X j) ∧
         ∫⁻ X, ((window X 1 (Btime X 1)).length : ℝ≥0∞) ∂(mu p) < ∞] := by
  tfae_have 1 → 2 := one_to_two p
  tfae_have 1 → 3 := one_to_three p
  tfae_have 1 → 4 := one_to_four p
  tfae_have 1 → 5 := one_to_five p
  tfae_have 2 → 1 := two_to_one p
  tfae_have 3 → 1 := three_to_one p
  tfae_have 4 → 1 := four_to_one p
  tfae_have 5 → 1 := five_to_one p
  tfae_finish

namespace Frac

/-! ## L7: stack fractions (`stackfraction`)

## Plan on paper

* If `E|E| < ∞`, L6 gives `O_1, B_1 < ∞` a.s. with integrable block lengths. The `O`-blocks
  (resp. `B`-blocks) are i.i.d. all-burger (resp. all-order) words, and the top of `X(-∞,0)`
  (resp. the left of `X(1,∞)`) is their concatenation. With `N_m` the total length of the first
  `m` blocks and `S_m` the number of letters of a given type in them, the SLLN gives
  `S_m/m → α`, `N_m/m → β > 0`. For `N_m ≤ n < N_{m+1}`, the count `F(n)` of that type among the
  first `n` letters satisfies `S_m ≤ F(n) ≤ S_{m+1}`, so `F(n)/n → α/β` (renewal-reward).
  For `H` on the stack, `α/β = 1/2` by the `H/C` symmetry. For the queue, `a = b` by symmetry,
  `a, f > 0` when `0 < p < 1` (one-letter blocks `c`, `F`). At `p = 1` only `F` occurs.
  At `p = 0`, the claim `f > 0` needs `E|E| = ∞` (the case `p = 0` of L15), which is isolated
  as the hypothesis `hp0` of `stackfraction_aux`; it is discharged in `Fractions2.lean` from L15.
-/

section L7

open Blk

variable (p : unitInterval)

/-! ### Analysis -/

lemma count_range_map {α : Type*} [DecidableEq α] (s : ℕ → α) (o : α) (n : ℕ) :
    (((Finset.range n).filter (fun i => s i = o)).card : ℝ) =
      (((List.range n).map s).count o : ℝ) := by
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.map_append,
      List.count_append]
    by_cases h : s n = o
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp), ih]; simp [h]
    · rw [if_neg h, ih]; simp [h]

lemma map_range_eq_take {α : Type*} (s : ℕ → α) (L : List α) (hL : ∀ i (h : i < L.length), s i = L[i])
    (n : ℕ) (hn : n ≤ L.length) : (List.range n).map s = L.take n := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    exact hL i (by simp at h1; omega)

/-- The renewal-reward squeeze. -/
lemma ratio_tendsto (N S F : ℕ → ℕ) (hN0 : N 0 = 0) (hNmono : Monotone N)
    (hNtop : Tendsto N atTop atTop) (hFmono : Monotone F) (hFS : ∀ m, F (N m) = S m) (L : ℝ)
    (hu : Tendsto (fun m => (S m : ℝ) / N (m + 1)) atTop (𝓝 L))
    (hv : Tendsto (fun m => (S (m + 1) : ℝ) / N m) atTop (𝓝 L)) :
    Tendsto (fun n => (F n : ℝ) / n) atTop (𝓝 L) := by
  have hex : ∀ n, ∃ m, n < N m := fun n => (hNtop.eventually_gt_atTop n).exists
  classical
  set mm : ℕ → ℕ := fun n => Nat.find (hex n) - 1 with hmm
  have hspec : ∀ n, N (mm n) ≤ n ∧ n < N (mm n + 1) := by
    intro n
    have h1 := Nat.find_spec (hex n)
    have hpos : 0 < Nat.find (hex n) := by
      rcases Nat.eq_zero_or_pos (Nat.find (hex n)) with h0 | h0
      · rw [h0, hN0] at h1; omega
      · exact h0
    refine ⟨?_, ?_⟩
    · have := Nat.find_min (hex n) (show Nat.find (hex n) - 1 < Nat.find (hex n) by omega)
      simp only [hmm]; omega
    · simp only [hmm]; rwa [Nat.sub_add_cancel hpos]
  have hmm_top : Tendsto mm atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨N M, fun n hn => ?_⟩
    by_contra hlt; push_neg at hlt
    have := hNmono (show mm n + 1 ≤ M by omega)
    have := (hspec n).2
    omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hu.comp hmm_top) (hv.comp hmm_top) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨h1, h2⟩ := hspec n
    simp only [Function.comp]
    have hF : (S (mm n) : ℝ) ≤ F n := by rw [← hFS]; exact_mod_cast hFmono h1
    have hNpos' : 0 < N (mm n + 1) := by omega
    have hNpos : (0 : ℝ) < N (mm n + 1) := by exact_mod_cast hNpos'
    calc (S (mm n) : ℝ) / N (mm n + 1) ≤ F n / N (mm n + 1) := by gcongr
      _ ≤ F n / n := by
          apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hn)
          exact_mod_cast h2.le
  · filter_upwards [eventually_gt_atTop 0, hmm_top.eventually (hNtop.eventually_gt_atTop 0)]
      with n hn hN
    obtain ⟨h1, h2⟩ := hspec n
    simp only [Function.comp]
    have hF : (F n : ℝ) ≤ S (mm n + 1) := by rw [← hFS]; exact_mod_cast hFmono h2.le
    have hNpos : (0 : ℝ) < N (mm n) := by exact_mod_cast hN
    calc (F n : ℝ) / n ≤ F n / N (mm n) := by
          apply div_le_div_of_nonneg_left (by positivity) hNpos (by exact_mod_cast h1)
      _ ≤ _ := by gcongr

lemma shift_avg (S : ℕ → ℕ) {α : ℝ} (hS : Tendsto (fun m => (S m : ℝ) / m) atTop (𝓝 α)) :
    Tendsto (fun m => (S (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 α) :=
  hS.comp (tendsto_add_atTop_nat 1)

lemma ratio_limits (N S : ℕ → ℕ) {α β : ℝ} (hβ : 0 < β)
    (hS : Tendsto (fun m => (S m : ℝ) / m) atTop (𝓝 α))
    (hN : Tendsto (fun m => (N m : ℝ) / m) atTop (𝓝 β)) :
    Tendsto (fun m => (S m : ℝ) / N (m + 1)) atTop (𝓝 (α / β)) ∧
      Tendsto (fun m => (S (m + 1) : ℝ) / N m) atTop (𝓝 (α / β)) ∧
      Tendsto N atTop atTop := by
  have hNtopR : Tendsto (fun m => (N m : ℝ)) atTop atTop := by
    refine (Tendsto.pos_mul_atTop hβ hN tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with m hm
    field_simp
  have hNtop : Tendsto N atTop atTop := tendsto_natCast_atTop_iff.1 hNtopR
  have hpos : ∀ᶠ m in atTop, (0 : ℝ) < N m := hNtopR.eventually_gt_atTop 0
  have h1 : Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have h2 : Tendsto (fun m : ℕ => ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 1) := by
    have := h1.inv₀ one_ne_zero
    simp only [inv_one] at this
    refine this.congr' ?_
    filter_upwards with m; rw [inv_div]
  have hNinv : Tendsto (fun m : ℕ => (m : ℝ) / N m) atTop (𝓝 β⁻¹) := by
    refine (hN.inv₀ hβ.ne').congr' ?_
    filter_upwards with m; rw [inv_div]
  have hNinv' : Tendsto (fun m => ((m + 1 : ℕ) : ℝ) / N (m + 1)) atTop (𝓝 β⁻¹) :=
    hNinv.comp (tendsto_add_atTop_nat 1)
  refine ⟨?_, ?_, hNtop⟩
  · have := (hS.mul h1).mul hNinv'
    rw [mul_one, ← div_eq_mul_inv] at this
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0, (tendsto_add_atTop_nat 1).eventually hpos] with m hm hNp
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hNp' : (0 : ℝ) < N (m + 1) := hNp
    push_cast
    field_simp
  · have := ((shift_avg S hS).mul h2).mul hNinv
    rw [mul_one, ← div_eq_mul_inv] at this
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0, hpos] with m hm hNp
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp

lemma slln_count {Z : ℕ → Seq → Reduced} (hZ : ∀ k, Measurable (Z k))
    (hind : iIndepFun Z (mu p)) (hid : ∀ k, IdentDistrib (Z k) (Z 0) (mu p) (mu p))
    (g : Reduced → ℕ) (hfin : ∫⁻ X, (g (Z 0 X) : ℝ≥0∞) ∂(mu p) < ∞) :
    ∀ᵐ X ∂(mu p), Tendsto (fun m => ((∑ k ∈ Finset.range m, g (Z k X) : ℕ) : ℝ) / m) atTop
      (𝓝 (∫⁻ X, (g (Z 0 X) : ℝ≥0∞) ∂(mu p)).toReal) := by
  set Y : ℕ → Seq → ℝ := fun k X => (g (Z k X) : ℝ) with hY
  have hgm : Measurable (fun r : Reduced => (g r : ℝ)) := measurable_of_countable _
  have hYm : ∀ k, Measurable (Y k) := fun k => hgm.comp (hZ k)
  have hY0 : Y 0 = fun X => ((g (Z 0 X) : ℝ≥0∞)).toReal := by
    funext X; simp [hY]
  have hint : Integrable (Y 0) (mu p) := by
    rw [hY0]
    exact integrable_toReal_of_lintegral_ne_top
      ((measurable_of_countable (fun r : Reduced => (g r : ℝ≥0∞))).comp (hZ 0)).aemeasurable
      hfin.ne
  have hindep : Pairwise ((· ⟂ᵢ[mu p] ·) on Y) := by
    intro i j hij
    exact (hind.comp (fun _ => fun r : Reduced => (g r : ℝ)) (fun _ => hgm)).indepFun hij
  have hident : ∀ k, IdentDistrib (Y k) (Y 0) (mu p) (mu p) := fun k => (hid k).comp hgm
  have hE : ∫ X, Y 0 X ∂(mu p) = (∫⁻ X, (g (Z 0 X) : ℝ≥0∞) ∂(mu p)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun X => by simp [hY])
      (hYm 0).aestronglyMeasurable]
    congr 1; congr 1; funext X; simp [hY]
  filter_upwards [strong_law_ae_real Y hint hindep hident] with X hX
  rw [hE] at hX
  refine hX.congr' (Eventually.of_forall fun m => ?_)
  simp [hY]

/-! ### Identification of the stack and queue with block concatenations -/

lemma fq_eq : ∀ᵐ X ∂(mu p), ∀ (M i : ℕ) (h : i < (reduce (pre M (ZR X))).orders.length),
    futureQueueSeq X 1 i = (reduce (pre M (ZR X))).orders[i] := by
  filter_upwards [futureQueue_limit p] with X hX
  intro M i h
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 (hX 1 i)
  set m : ℕ := max M0.toNat M with hm
  have h1 := hM0 (m : ℤ) (by omega)
  rw [window, seg_ZR] at h1
  have hpre : (reduce (pre M (ZR X))).orders <+: (reduce (pre m (ZR X))).orders := by
    obtain ⟨d, hd⟩ : ∃ d, m = M + d := ⟨m - M, by omega⟩
    rw [hd, pre_add]; exact orders_prefix_reduce_append _ _
  obtain ⟨t, ht⟩ := hpre
  rw [← ht, List.getElem?_append_left h, List.getElem?_eq_getElem h] at h1
  exact (Option.some.inj h1).symm

lemma ps_eq : ∀ᵐ X ∂(mu p), ∀ (M i : ℕ)
    (h : i < (reduce (pre (M + 1) (ZL X)).reverse).burgers.reverse.length),
    pastStackSeq X 0 i = (reduce (pre (M + 1) (ZL X)).reverse).burgers.reverse[i] := by
  filter_upwards [pastStack_limit p] with X hX
  intro M i h
  obtain ⟨M0, hM0⟩ := eventually_atBot.1 (hX 0 i)
  set m : ℕ := max (-M0).toNat M with hm
  have h1 := hM0 (-(m : ℤ)) (by omega)
  rw [window, segL0] at h1
  have hsuf : (reduce (pre (M + 1) (ZL X)).reverse).burgers <:+
      (reduce (pre (m + 1) (ZL X)).reverse).burgers := by
    obtain ⟨d, hd⟩ : ∃ d, m + 1 = (M + 1) + d := ⟨m - M, by omega⟩
    rw [hd, pre_add (M + 1) d, List.reverse_append]; exact burgers_suffix_reduce_append _ _
  obtain ⟨t, ht⟩ := List.reverse_prefix.2 hsuf
  rw [← ht, List.getElem?_append_left h, List.getElem?_eq_getElem h] at h1
  exact (Option.some.inj h1).symm

lemma orders_sRB_succ {X : Seq} (hA : AllD predB (ZR X)) (m : ℕ) :
    (sR predB (m + 1) X).orders = (sR predB m X).orders ++ (zR predB m X).orders := by
  rw [sR_succ, reduce_concat, fold_fill_nob _ _ (noburgers_sRB hA m)]

lemma burgers_sLO_succ {X : Seq} (hA : AllD predO (ZL X)) (m : ℕ) :
    (sL predO (m + 1) X).burgers = (zL predO m X).burgers ++ (sL predO m X).burgers := by
  rw [sL_succ, reduce_concat, noorders_sLO hA m]; rfl

lemma count_map_mono {α : Type*} [DecidableEq α] (s : ℕ → α) (o : α) :
    Monotone (fun n => ((List.range n).map s).count o) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [List.range_succ, List.map_append, List.count_append]
  omega

/-- The renewal-reward limit for a sequence `s` whose first `N m` letters are the concatenation
of `m` i.i.d. blocks. -/
lemma frac_limit {γ : Type*} [DecidableEq γ] (s : ℕ → γ) (o : γ) (L : ℕ → List γ)
    (hL0 : L 0 = []) (hLsucc : ∀ m, L m <+: L (m + 1))
    (hs : ∀ m i (h : i < (L m).length), s i = (L m)[i]) {α β : ℝ} (hβ : 0 < β)
    (hS : Tendsto (fun m => ((L m).count o : ℝ) / m) atTop (𝓝 α))
    (hN : Tendsto (fun m => ((L m).length : ℝ) / m) atTop (𝓝 β)) :
    Tendsto (fun n => (((Finset.range n).filter (fun i => s i = o)).card : ℝ) / n) atTop
      (𝓝 (α / β)) := by
  obtain ⟨hu, hv, hNtop⟩ := ratio_limits (fun m => (L m).length) (fun m => (L m).count o) hβ hS hN
  have hNmono : Monotone (fun m => (L m).length) :=
    monotone_nat_of_le_succ fun m => (hLsucc m).length_le
  have hFS : ∀ m, ((List.range (L m).length).map s).count o = (L m).count o := by
    intro m
    rw [map_range_eq_take s (L m) (hs m) _ le_rfl, List.take_length]
  have := ratio_tendsto (fun m => (L m).length) (fun m => (L m).count o)
    (fun n => ((List.range n).map s).count o) (by simp [hL0]) hNmono hNtop
    (count_map_mono s o) hFS (α / β) hu hv
  refine this.congr' (Eventually.of_forall fun n => ?_)
  simp only
  rw [count_range_map]

/-! ### Symmetry and positivity -/

lemma swap_pre (ω : ℕ → Sym) (n : ℕ) : pre n (Sym.swap ∘ ω) = (pre n ω).map Sym.swap := by
  simp [pre, List.map_map]

lemma tau_swap {Q : List Sym → Prop} (hQ : ∀ w, Q (w.map Sym.swap) ↔ Q w) (ω : ℕ → Sym) :
    tau Q (Sym.swap ∘ ω) = tau Q ω := by
  by_cases hD : ω ∈ Dset Q
  · have hD' : Sym.swap ∘ ω ∈ Dset Q :=
      ⟨tau Q ω, by rw [swap_pre, hQ]; exact (tau_spec hD).1⟩
    rw [tau_eq_iff hD']
    exact ⟨by rw [swap_pre, hQ]; exact (tau_spec hD).1,
      fun k hk => by rw [swap_pre, hQ]; exact (tau_spec hD).2 k hk⟩
  · have hD' : Sym.swap ∘ ω ∉ Dset Q := fun ⟨n, hn⟩ => hD ⟨n, by rwa [swap_pre, hQ] at hn⟩
    rw [tau_of_not hD, tau_of_not hD']

lemma blk0_swap {Q : List Sym → Prop} (hQ : ∀ w, Q (w.map Sym.swap) ↔ Q w) (ω : ℕ → Sym) :
    blk0 Q (Sym.swap ∘ ω) = (blk0 Q ω).map Sym.swap := by
  unfold blk0; rw [tau_swap hQ, swap_pre]

lemma zL0_swap {Q : List Sym → Prop} (hQ : ∀ w, Q (w.map Sym.swap) ↔ Q w) (X : Seq) :
    zL Q 0 (swapSeq X) = Var.swapR (zL Q 0 X) := by
  unfold zL
  rw [blk_zero, blk_zero, show ZL (swapSeq X) = Sym.swap ∘ ZL X from rfl, blk0_swap hQ,
    ← List.map_reverse, Var.reduce_swap]

lemma zR0_swap {Q : List Sym → Prop} (hQ : ∀ w, Q (w.map Sym.swap) ↔ Q w) (X : Seq) :
    zR Q 0 (swapSeq X) = Var.swapR (zR Q 0 X) := by
  unfold zR
  rw [blk_zero, blk_zero, show ZR (swapSeq X) = Sym.swap ∘ ZR X from rfl, blk0_swap hQ,
    Var.reduce_swap]

lemma lint_swap (f : Seq → ℝ≥0∞) : ∫⁻ X, f (swapSeq X) ∂(mu p) = ∫⁻ X, f X ∂(mu p) := by
  have hm_swap : Measurable swapSeq := (Var.mp_swap p).measurable
  have hemb : MeasurableEmbedding swapSeq :=
    (MeasurableEquiv.mk ⟨swapSeq, swapSeq, Var.swapSeq_swapSeq, Var.swapSeq_swapSeq⟩
      hm_swap hm_swap).measurableEmbedding
  exact (Var.mp_swap p).lintegral_comp_emb hemb f

lemma predO_swap (w : List Sym) : predO (w.map Sym.swap) ↔ predO w := by
  unfold predO
  rw [← List.map_reverse, Var.reduce_swap]
  simp [Var.swapR]

lemma predB_swap (w : List Sym) : predB (w.map Sym.swap) ↔ predB w := by
  unfold predB
  rw [Var.reduce_swap]
  simp [Var.swapR]

lemma dswap_inj : Function.Injective Var.dswap := by
  intro a b h
  rcases a with (_ | _) | _ <;> rcases b with (_ | _) | _ <;> simp_all [Var.dswap, Burger.swap]

lemma countH_swapR (r : Reduced) : (Var.swapR r).burgers.count Burger.H = r.burgers.count Burger.C :=
  List.count_map_of_injective _ _ Var.bswap_injective Burger.C

lemma counth_swapR (r : Reduced) :
    (Var.swapR r).orders.count (Demand.ord Burger.H) = r.orders.count (Demand.ord Burger.C) :=
  List.count_map_of_injective _ _ dswap_inj (Demand.ord Burger.C)

lemma lint_ge_event {Z : Seq → Reduced} (hZ : Measurable Z) (g : Reduced → ℕ) (r : Reduced) :
    (g r : ℝ≥0∞) * mu p {X | Z X = r} ≤ ∫⁻ X, (g (Z X) : ℝ≥0∞) ∂(mu p) := by
  rw [show {X | Z X = r} = Z ⁻¹' {r} from rfl,
    ← lintegral_indicator_const (hZ (measurableSet_singleton r))]
  apply lintegral_mono; intro X
  by_cases h : Z X = r
  · rw [Set.indicator_of_mem (show X ∈ Z ⁻¹' {r} from h)]; dsimp only; rw [h]
  · rw [Set.indicator_of_notMem (show X ∉ Z ⁻¹' {r} from h)]; exact zero_le

lemma zB_word_pos (o : Demand) (ho : 0 < symLaw p {o.toSym}) :
    0 < mu p {X | zR predB 0 X = ⟨[o], []⟩} := by
  have hT : [o.toSym] ∈ Tset predB [o.toSym].length := by
    refine ⟨⟨by simp, ?_⟩, fun k hk => ?_⟩
    · rcases o with (_ | _) | _ <;> rfl
    · simp at hk; subst hk; exact predB_nil
  have hsub : {X | pre [o.toSym].length (ZR X) = [o.toSym]} ⊆
      {X | zR predB 0 X = ⟨[o], []⟩} := by
    intro X hX
    obtain ⟨-, hb0⟩ := blk0_of_prefix hX hT
    show reduce (blk predB 0 (ZR X)) = _
    rw [blk_zero, hb0]; rcases o with (_ | _) | _ <;> rfl
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [muR_pre]
  simpa using ho

lemma no_c_ae (hp : (p : ℝ) = 1) (Q : List Sym → Prop) :
    ∀ᵐ X ∂(mu p), ∀ o ∈ (zR Q 0 X).orders, o = Demand.flex := by
  filter_upwards [ae_not_order p hp] with X hX
  intro o ho
  have := orders_subset _ _ ho
  unfold blk blk0 at this
  simp only [pre, List.mem_map, List.mem_range] at this
  obtain ⟨i, -, hi⟩ := this
  rcases o with b | _
  · exact absurd hi (hX _ b)
  · rfl

/-! ### The stack: `H` fraction `1/2` -/

lemma sum_count_sLO {X : Seq} (hA : AllD predO (ZL X)) (b : Burger) :
    ∀ m, (sL predO m X).burgers.count b = ∑ k ∈ Finset.range m, (zL predO k X).burgers.count b := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [burgers_sLO_succ hA, List.count_append, ih, Finset.sum_range_succ]; ring

lemma sum_len_sLO {X : Seq} (hA : AllD predO (ZL X)) :
    ∀ m, (sL predO m X).burgers.length = ∑ k ∈ Finset.range m, (zL predO k X).burgers.length := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [burgers_sLO_succ hA, List.length_append, ih, Finset.sum_range_succ]; ring

lemma stack_half (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    ∀ᵐ X ∂(mu p), Tendsto (pastFracH X) atTop (𝓝 (1 / 2)) := by
  obtain ⟨hO, hOfin⟩ := one_to_four p hE
  have hD : ∀ᵐ X ∂(mu p), ZL X ∈ Dset predO := by
    filter_upwards [hO] with X hj
    obtain ⟨j, hj⟩ := hj
    exact ⟨_, (Opred_iff X j).1 hj⟩
  obtain ⟨hind, hid, hall⟩ := iid_zL p hD
  have hz0 : ∫⁻ X, ((zL predO 0 X).length : ℝ≥0∞) ∂(mu p) < ∞ := by
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) hOfin
    filter_upwards [hD] with X hX
    rw [window_O hX]; unfold zL; rw [blk_zero]; rfl
  set gB : Reduced → ℕ := fun r => r.burgers.length with hgB
  set gH : Reduced → ℕ := fun r => r.burgers.count Burger.H with hgH
  set gC : Reduced → ℕ := fun r => r.burgers.count Burger.C with hgC
  have hfin : ∀ g : Reduced → ℕ, (∀ r, g r ≤ r.length) →
      ∫⁻ X, (g (zL predO 0 X) : ℝ≥0∞) ∂(mu p) < ∞ := by
    intro g hg
    refine lt_of_le_of_lt (lintegral_mono fun X => ?_) hz0
    exact Nat.cast_le.mpr (hg _)
  have hBfin := hfin gB (fun r => by simp [hgB, Reduced.length])
  have hHfin := hfin gH (fun r => count_le_length_b r _)
  have hSH := slln_count p (meas_zL predO) hind hid gH hHfin
  have hSB := slln_count p (meas_zL predO) hind hid gB hBfin
  -- the constants
  have hsym : ∫⁻ X, (gH (zL predO 0 X) : ℝ≥0∞) ∂(mu p) =
      ∫⁻ X, (gC (zL predO 0 X) : ℝ≥0∞) ∂(mu p) := by
    rw [← lint_swap p (fun X => (gH (zL predO 0 X) : ℝ≥0∞))]
    congr 1; funext X
    simp only [hgH, hgC, zL0_swap predO_swap, countH_swapR]
  have hsplit : ∫⁻ X, (gB (zL predO 0 X) : ℝ≥0∞) ∂(mu p) =
      2 * ∫⁻ X, (gH (zL predO 0 X) : ℝ≥0∞) ∂(mu p) := by
    have : ∀ X, (gB (zL predO 0 X) : ℝ≥0∞) = (gC (zL predO 0 X) : ℝ≥0∞) + gH (zL predO 0 X) := by
      intro X; simp only [hgB, hgC, hgH]; exact_mod_cast (len_burgers _).symm
    simp_rw [this]
    have hmC : Measurable (fun X => (gC (zL predO 0 X) : ℝ≥0∞)) :=
      (measurable_of_countable (fun r => (gC r : ℝ≥0∞))).comp (meas_zL predO 0)
    rw [lintegral_add_left hmC, ← hsym, two_mul]
  have hBpos : 0 < ∫⁻ X, (gB (zL predO 0 X) : ℝ≥0∞) ∂(mu p) := by
    refine lt_of_lt_of_le ?_ (lint_ge_event p (meas_zL predO 0) gB ⟨[], [Burger.C]⟩)
    simpa [hgB] using zO_C_pos p
  set β := (∫⁻ X, (gB (zL predO 0 X) : ℝ≥0∞) ∂(mu p)).toReal with hβ
  set α := (∫⁻ X, (gH (zL predO 0 X) : ℝ≥0∞) ∂(mu p)).toReal with hα
  have hβpos : 0 < β := ENNReal.toReal_pos hBpos.ne' hBfin.ne
  have hαβ : α / β = 1 / 2 := by
    have : β = 2 * α := by rw [hβ, hsplit, ENNReal.toReal_mul]; simp [hα]
    rw [this]; field_simp [show α ≠ 0 by intro h0; rw [h0] at this; linarith]
  filter_upwards [hall, ps_eq p, hSH, hSB] with X hA hps hS hN
  rw [← hαβ]
  have hL0 : (sL predO 0 X).burgers.reverse = [] := rfl
  have hLsucc : ∀ m, (sL predO m X).burgers.reverse <+: (sL predO (m + 1) X).burgers.reverse := by
    intro m; rw [burgers_sLO_succ hA, List.reverse_append]; exact List.prefix_append _ _
  have hs : ∀ m i (h : i < (sL predO m X).burgers.reverse.length),
      pastStackSeq X 0 i = ((sL predO m X).burgers.reverse)[i] := by
    intro m i h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hL0] at h
    · have h1 : m ≤ start predO m (ZL X) := (start_strictMono predO_nil hA).id_le m
      unfold sL at h ⊢
      generalize hj : start predO m (ZL X) = j at h ⊢
      obtain ⟨M, rfl⟩ : ∃ M, j = M + 1 := ⟨j - 1, by omega⟩
      exact hps M i h
  have hcount : ∀ m, (sL predO m X).burgers.reverse.count Burger.H =
      ∑ k ∈ Finset.range m, gH (zL predO k X) := by
    intro m
    rw [List.count_reverse, sum_count_sLO hA]
  have hlen : ∀ m, (sL predO m X).burgers.reverse.length =
      ∑ k ∈ Finset.range m, gB (zL predO k X) := by
    intro m
    rw [List.length_reverse, sum_len_sLO hA]
  have hS' : Tendsto (fun m => ((sL predO m X).burgers.reverse.count Burger.H : ℝ) / m) atTop
      (𝓝 α) := by
    refine hS.congr' (Eventually.of_forall fun m => ?_); simp only [hcount]
  have hN' : Tendsto (fun m => ((sL predO m X).burgers.reverse.length : ℝ) / m) atTop
      (𝓝 β) := by
    refine hN.congr' (Eventually.of_forall fun m => ?_); simp only [hlen]
  exact frac_limit (pastStackSeq X 0) Burger.H (fun m => (sL predO m X).burgers.reverse) hL0
    hLsucc hs hβpos hS' hN'

/-! ### The queue -/

lemma sum_count_sRB {X : Seq} (hA : AllD predB (ZR X)) (o : Demand) :
    ∀ m, (sR predB m X).orders.count o = ∑ k ∈ Finset.range m, (zR predB k X).orders.count o := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [orders_sRB_succ hA, List.count_append, ih, Finset.sum_range_succ]

lemma sum_len_sRB {X : Seq} (hA : AllD predB (ZR X)) :
    ∀ m, (sR predB m X).orders.length = ∑ k ∈ Finset.range m, (zR predB k X).orders.length := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [orders_sRB_succ hA, List.length_append, ih, Finset.sum_range_succ]

lemma hB_of (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    ∀ᵐ X ∂(mu p), ZR X ∈ Dset predB := by
  filter_upwards [(one_to_five p hE).1] with X hj
  obtain ⟨j, hj⟩ := hj
  exact ⟨_, (Bpred_iff X j).1 hj⟩

lemma zB0_fin (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) (g : Reduced → ℕ)
    (hg : ∀ r, g r ≤ r.length) : ∫⁻ X, (g (zR predB 0 X) : ℝ≥0∞) ∂(mu p) < ∞ := by
  have hz0 : ∫⁻ X, ((zR predB 0 X).length : ℝ≥0∞) ∂(mu p) < ∞ := by
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) (one_to_five p hE).2
    filter_upwards [hB_of p hE] with X hX
    rw [window_B hX]; unfold zR; rw [blk_zero]; rfl
  refine lt_of_le_of_lt (lintegral_mono fun X => ?_) hz0
  exact Nat.cast_le.mpr (hg _)

lemma zB0_len_pos : 0 < ∫⁻ X, ((zR predB 0 X).orders.length : ℝ≥0∞) ∂(mu p) := by
  obtain ⟨o, ho⟩ := zB_pos p
  refine lt_of_lt_of_le ?_ (lint_ge_event p (meas_zR predB 0) (fun r => r.orders.length) ⟨[o], []⟩)
  simpa using ho

lemma queue_frac (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) (o : Demand) :
    ∀ᵐ X ∂(mu p), Tendsto (queueFrac X o) atTop
      (𝓝 ((∫⁻ X, ((zR predB 0 X).orders.count o : ℝ≥0∞) ∂(mu p)).toReal /
        (∫⁻ X, ((zR predB 0 X).orders.length : ℝ≥0∞) ∂(mu p)).toReal)) := by
  obtain ⟨hind, hid, hall⟩ := iid_zR p (hB_of p hE)
  have hLfin := zB0_fin p hE (fun r => r.orders.length) (fun r => by simp [Reduced.length])
  have hOfin := zB0_fin p hE (fun r => r.orders.count o) (fun r => count_le_length_o r o)
  have hSO := slln_count p (meas_zR predB) hind hid (fun r => r.orders.count o) hOfin
  have hSL := slln_count p (meas_zR predB) hind hid (fun r => r.orders.length) hLfin
  have hβpos : 0 < (∫⁻ X, ((zR predB 0 X).orders.length : ℝ≥0∞) ∂(mu p)).toReal :=
    ENNReal.toReal_pos (zB0_len_pos p).ne' hLfin.ne
  filter_upwards [hall, fq_eq p, hSO, hSL] with X hA hfq hS hN
  have hL0 : (sR predB 0 X).orders = [] := rfl
  have hLsucc : ∀ m, (sR predB m X).orders <+: (sR predB (m + 1) X).orders := by
    intro m; rw [orders_sRB_succ hA]; exact List.prefix_append _ _
  have hs : ∀ m i (h : i < (sR predB m X).orders.length),
      futureQueueSeq X 1 i = ((sR predB m X).orders)[i] := fun m i h =>
    hfq (start predB m (ZR X)) i h
  have hS' : Tendsto (fun m => ((sR predB m X).orders.count o : ℝ) / m) atTop
      (𝓝 (∫⁻ X, ((zR predB 0 X).orders.count o : ℝ≥0∞) ∂(mu p)).toReal) := by
    refine hS.congr' (Eventually.of_forall fun m => ?_); simp only [sum_count_sRB hA]
  have hN' : Tendsto (fun m => ((sR predB m X).orders.length : ℝ) / m) atTop
      (𝓝 (∫⁻ X, ((zR predB 0 X).orders.length : ℝ≥0∞) ∂(mu p)).toReal) := by
    refine hN.congr' (Eventually.of_forall fun m => ?_); simp only [sum_len_sRB hA]
  exact frac_limit (futureQueueSeq X 1) o (fun m => (sR predB m X).orders) hL0 hLsucc hs
    hβpos hS' hN'

/-- Mean number of orders of type `o` in the first `B`-block. -/
def Iq (o : Demand) : ℝ≥0∞ := ∫⁻ X, ((zR predB 0 X).orders.count o : ℝ≥0∞) ∂(mu p)

/-- Mean length of the first `B`-block. -/
def Lq : ℝ≥0∞ := ∫⁻ X, ((zR predB 0 X).orders.length : ℝ≥0∞) ∂(mu p)

lemma stackfraction_fin
    (hp0 : (p : ℝ) = 0 → ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) = ∞)
    (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞) :
    (∀ᵐ X ∂(mu p), Tendsto (pastFracH X) atTop (𝓝 (1 / 2))) ∧
      ∃ a b f : ℝ, a = b ∧
        (∀ᵐ X ∂(mu p), Tendsto (queueFrac X (.ord .C)) atTop (𝓝 a) ∧
          Tendsto (queueFrac X (.ord .H)) atTop (𝓝 b) ∧
          Tendsto (queueFrac X .flex) atTop (𝓝 f)) ∧
        ((p : ℝ) < 1 → 0 < a ∧ 0 < b ∧ 0 < f) ∧
        ((p : ℝ) = 1 → a = 0 ∧ b = 0 ∧ f = 1) := by
  refine ⟨stack_half p hE, ?_⟩
  have hLfin : Lq p < ∞ := zB0_fin p hE (fun r => r.orders.length) (fun r => by simp [Reduced.length])
  have hβpos : 0 < (Lq p).toReal := ENNReal.toReal_pos (zB0_len_pos p).ne' hLfin.ne
  have hIfin : ∀ o, Iq p o < ∞ := fun o =>
    zB0_fin p hE (fun r => r.orders.count o) (fun r => count_le_length_o r o)
  have hsym : Iq p (Demand.ord Burger.C) = Iq p (Demand.ord Burger.H) := by
    unfold Iq
    rw [← lint_swap p (fun X => ((zR predB 0 X).orders.count (Demand.ord Burger.H) : ℝ≥0∞))]
    congr 1; funext X
    simp only [zR0_swap predB_swap, counth_swapR]
  have hIpos : ∀ o : Demand, 0 < symLaw p {o.toSym} → 0 < Iq p o := by
    intro o ho
    refine lt_of_lt_of_le ?_ (lint_ge_event p (meas_zR predB 0) (fun r => r.orders.count o)
      ⟨[o], []⟩)
    simpa using zB_word_pos p o ho
  refine ⟨(Iq p (Demand.ord Burger.C)).toReal / (Lq p).toReal,
    (Iq p (Demand.ord Burger.H)).toReal / (Lq p).toReal, (Iq p Demand.flex).toReal / (Lq p).toReal,
    by rw [hsym], ?_, ?_, ?_⟩
  · filter_upwards [queue_frac p hE (Demand.ord Burger.C), queue_frac p hE (Demand.ord Burger.H),
      queue_frac p hE Demand.flex] with X h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · intro hp
    have hC : 0 < (Iq p (Demand.ord Burger.C)).toReal :=
      ENNReal.toReal_pos (hIpos _ (symLaw_pos p hp _ (by simp [Demand.toSym]))).ne'
        (hIfin _).ne
    refine ⟨div_pos hC hβpos, by rw [← hsym]; exact div_pos hC hβpos, ?_⟩
    have hp0 : (p : ℝ) ≠ 0 := by
      intro h0
      have := hp0 h0
      rw [this] at hE; exact lt_irrefl _ hE
    have hF : 0 < symLaw p {Demand.flex.toSym} := by
      rw [symLaw_single]; simp only [symWeight, Demand.toSym]
      apply ENNReal.ofReal_pos.2
      have := p.2.1
      have : (0 : ℝ) < p := lt_of_le_of_ne this (Ne.symm hp0)
      linarith
    exact div_pos (ENNReal.toReal_pos (hIpos _ hF).ne' (hIfin _).ne) hβpos
  · intro hp
    have hall := no_c_ae p hp predB
    have hc0 : ∀ b : Burger, Iq p (Demand.ord b) = 0 := by
      intro b
      unfold Iq
      rw [lintegral_eq_zero_iff' (f := fun X => ((zR predB 0 X).orders.count (Demand.ord b) : ℝ≥0∞))
        ((measurable_of_countable
        (fun r : Reduced => (r.orders.count (Demand.ord b) : ℝ≥0∞))).comp
          (meas_zR predB 0)).aemeasurable]
      filter_upwards [hall] with X hX
      simp only [Pi.zero_apply, Function.comp, Nat.cast_eq_zero]
      exact List.count_eq_zero.2 fun h => by simpa using hX _ h
    have hF : Iq p Demand.flex = Lq p := by
      unfold Iq Lq
      apply lintegral_congr_ae
      filter_upwards [hall] with X hX
      rw [List.count_eq_length.2 (fun o ho => by rw [hX o ho])]
    refine ⟨by rw [hc0]; simp, by rw [hc0]; simp, ?_⟩
    rw [hF]; exact div_self hβpos.ne'

/-! ### The case `E|E| = ∞` -/

lemma slln_top {Z : ℕ → Seq → Reduced} (hZ : ∀ k, Measurable (Z k))
    (hind : iIndepFun Z (mu p)) (hid : ∀ k, IdentDistrib (Z k) (Z 0) (mu p) (mu p))
    (g : Reduced → ℕ) (hinf : ∫⁻ X, (g (Z 0 X) : ℝ≥0∞) ∂(mu p) = ∞) :
    ∀ᵐ X ∂(mu p), Tendsto (fun m => ((∑ k ∈ Finset.range m, g (Z k X) : ℕ) : ℝ) / m) atTop
      atTop := by
  have hM : ∀ M : ℕ, ∀ᵐ X ∂(mu p), Tendsto (fun m =>
      ((∑ k ∈ Finset.range m, min (g (Z k X)) M : ℕ) : ℝ) / m) atTop
      (𝓝 (∫⁻ X, (min (g (Z 0 X)) M : ℕ) ∂(mu p)).toReal) := by
    intro M
    refine slln_count p hZ hind hid (fun r => min (g r) M) ?_
    calc ∫⁻ X, ((min (g (Z 0 X)) M : ℕ) : ℝ≥0∞) ∂(mu p) ≤ ∫⁻ _X, (M : ℝ≥0∞) ∂(mu p) :=
          lintegral_mono fun X => Nat.cast_le.mpr (min_le_right _ _)
      _ < ∞ := by simp
  have hsup : ⨆ M : ℕ, ∫⁻ X, ((min (g (Z 0 X)) M : ℕ) : ℝ≥0∞) ∂(mu p) = ∞ := by
    rw [← lintegral_iSup (f := fun M X => ((min (g (Z 0 X)) M : ℕ) : ℝ≥0∞))
      (fun M => (measurable_of_countable (fun r => ((min (g r) M : ℕ) : ℝ≥0∞))).comp (hZ 0))]
    · rw [← hinf]; congr 1; funext X
      apply le_antisymm
      · exact iSup_le fun M => by exact_mod_cast min_le_left _ _
      · exact le_iSup_of_le (g (Z 0 X)) (by simp)
    · intro M M' h X; dsimp only; exact_mod_cast min_le_min_left _ h
  filter_upwards [ae_all_iff.2 hM] with X hX
  rw [tendsto_atTop]
  intro b
  obtain ⟨M, hMb⟩ : ∃ M : ℕ, ENNReal.ofReal (b + 1) <
      ∫⁻ X, ((min (g (Z 0 X)) M : ℕ) : ℝ≥0∞) ∂(mu p) := by
    have : ENNReal.ofReal (b + 1) < ⨆ M : ℕ, ∫⁻ X, ((min (g (Z 0 X)) M : ℕ) : ℝ≥0∞) ∂(mu p) := by
      rw [hsup]; exact ENNReal.ofReal_lt_top
    exact lt_iSup_iff.1 this
  have hfinM : ∫⁻ X, ((min (g (Z 0 X)) M : ℕ) : ℝ≥0∞) ∂(mu p) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := (M : ℝ≥0∞)) (by simp) ?_
    calc ∫⁻ X, ((min (g (Z 0 X)) M : ℕ) : ℝ≥0∞) ∂(mu p) ≤ ∫⁻ _X, (M : ℝ≥0∞) ∂(mu p) :=
          lintegral_mono fun X => Nat.cast_le.mpr (min_le_right _ _)
      _ = M := by simp
  have hc : b < (∫⁻ X, ((min (g (Z 0 X)) M : ℕ) : ℝ≥0∞) ∂(mu p)).toReal := by
    by_cases hb : 0 ≤ b + 1
    · have := (ENNReal.ofReal_lt_iff_lt_toReal hb hfinM).1 hMb
      linarith
    · push_neg at hb
      linarith [ENNReal.toReal_nonneg (a := ∫⁻ X, ((min (g (Z 0 X)) M : ℕ) : ℝ≥0∞) ∂(mu p))]
  filter_upwards [(hX M).eventually (lt_mem_nhds hc), eventually_gt_atTop 0] with m hm hm0
  refine hm.le.trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.sum_le_sum fun k _ => min_le_left _ _

lemma ratio_zero (N S : ℕ → ℕ) (hS : ∀ m, S m ≤ m)
    (hN : Tendsto (fun m => (N m : ℝ) / m) atTop atTop) :
    Tendsto (fun m => (S m : ℝ) / N (m + 1)) atTop (𝓝 0) ∧
      Tendsto (fun m => (S (m + 1) : ℝ) / N m) atTop (𝓝 0) ∧ Tendsto N atTop atTop := by
  have hinv : Tendsto (fun m : ℕ => (m : ℝ) / N m) atTop (𝓝 0) := by
    refine hN.inv_tendsto_atTop.congr' (Eventually.of_forall fun m => ?_)
    simp [inv_div]
  have hNge : ∀ᶠ m : ℕ in atTop, (m : ℝ) ≤ N m := by
    filter_upwards [hN.eventually_ge_atTop 1, eventually_gt_atTop 0] with m hm hm0
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
    rwa [le_div_iff₀ hm', one_mul] at hm
  have hNtop : Tendsto N atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' atTop hNge tendsto_natCast_atTop_atTop)
  have hpos : ∀ᶠ m : ℕ in atTop, (0 : ℝ) < N m := by
    filter_upwards [hNge, eventually_gt_atTop 0] with m hm hm0
    exact lt_of_lt_of_le (by exact_mod_cast hm0) hm
  have h2 : Tendsto (fun m : ℕ => ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 1) := by
    have := (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
    simp only [inv_one] at this
    refine this.congr' ?_
    filter_upwards with m; rw [inv_div]
  have hup : Tendsto (fun m : ℕ => ((m : ℝ) + 1) / N m) atTop (𝓝 0) := by
    have := h2.mul hinv
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hpos] with m hm hNp
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  refine ⟨?_, ?_, hNtop⟩
  · refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_
      (hup.comp (tendsto_add_atTop_nat 1))
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hpos] with m hNp
    simp only [Function.comp]
    have : (S m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (hS m).trans (Nat.le_succ m)
    have hNp' : (0 : ℝ) < N (m + 1) := hNp
    calc (S m : ℝ) / N (m + 1) ≤ ((m + 1 : ℕ) : ℝ) / N (m + 1) := by gcongr
      _ ≤ _ := by push_cast; gcongr; linarith
  · refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ hup
    filter_upwards [hpos] with m hNp
    have : (S (m + 1) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hS (m + 1)
    gcongr

lemma countF_step (r : Reduced) (x : Sym) :
    (r.step x).orders.count Demand.flex ≤
      r.orders.count Demand.flex + (if r.burgers = [] then 1 else 0) := by
  cases x with
  | burger b => simp [Reduced.step]
  | order b =>
    show (r.fill _).orders.count _ ≤ _
    rcases fill_cases r (.ord b) with ⟨hf, -⟩ | ⟨y, l1, l2, hb, hf, -, -⟩
    · rw [hf]; simp [List.count_append]
    · rw [hf]; simp
  | flex =>
    show (r.fill _).orders.count _ ≤ _
    rcases fill_cases r .flex with ⟨hf, hy⟩ | ⟨y, l1, l2, hb, hf, -, -⟩
    · rw [hf]
      have : r.burgers = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro b hb; have := hy b hb; simp [Demand.fills] at this
      simp [List.count_append, this]
    · rw [hf]; simp

lemma countF_pre (ω : ℕ → Sym) : ∀ n, (reduce (pre n ω)).orders.count Demand.flex ≤
    ((Finset.range n).filter (fun i => (reduce (pre i ω)).burgers = [])).card := by
  intro n
  induction n with
  | zero => simp [pre, reduce, Reduced.empty]
  | succ n ih =>
    rw [pre_succ, reduce_snoc, Finset.range_add_one, Finset.filter_insert]
    refine (countF_step _ _).trans ?_
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]; omega
    · omega

lemma countF_blk {X : Seq} (hA : AllD predB (ZR X)) (k : ℕ) :
    (zR predB k X).orders.count Demand.flex ≤ 1 := by
  set ω' := sh (start predB k (ZR X)) (ZR X)
  have hD : ω' ∈ Dset predB := hA k
  show (reduce (pre (tau predB ω') ω')).orders.count Demand.flex ≤ 1
  refine (countF_pre ω' _).trans ?_
  have hsub : (Finset.range (tau predB ω')).filter (fun i => (reduce (pre i ω')).burgers = []) ⊆
      {0} := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    by_contra h0
    simp only [Finset.mem_singleton] at h0
    exact (tau_spec hD).2 i hi.1 ⟨pre_ne_nil _ h0, hi.2⟩
  exact (Finset.card_le_card hsub).trans (by simp)

/-- The `F` count among the first `n` queue letters, bounded via a window containing them. -/
lemma countF_queue (X : Seq) (hfq : ∀ (M i : ℕ) (h : i < (reduce (pre M (ZR X))).orders.length),
      futureQueueSeq X 1 i = (reduce (pre M (ZR X))).orders[i]) (n M : ℕ)
    (hn : n ≤ (reduce (pre M (ZR X))).orders.length) :
    ((Finset.range n).filter (fun i => futureQueueSeq X 1 i = Demand.flex)).card ≤
      ((Finset.range M).filter (fun i => (reduce (pre i (ZR X))).burgers = [])).card := by
  have h1 : (((Finset.range n).filter (fun i => futureQueueSeq X 1 i = Demand.flex)).card : ℝ) =
      (((List.range n).map (futureQueueSeq X 1)).count Demand.flex : ℝ) := count_range_map _ _ _
  have h2 := map_range_eq_take (futureQueueSeq X 1) _ (hfq M) n hn
  have h3 : ((Finset.range n).filter (fun i => futureQueueSeq X 1 i = Demand.flex)).card =
      ((reduce (pre M (ZR X))).orders.take n).count Demand.flex := by
    rw [← h2]; exact_mod_cast h1
  rw [h3]
  refine le_trans ?_ (countF_pre (ZR X) M)
  exact (List.take_sublist _ _).count_le _

lemma frac_limit_zero {γ : Type*} [DecidableEq γ] (s : ℕ → γ) (o : γ) (L : ℕ → List γ)
    (hL0 : L 0 = []) (hLsucc : ∀ m, L m <+: L (m + 1))
    (hs : ∀ m i (h : i < (L m).length), s i = (L m)[i]) (hS : ∀ m, (L m).count o ≤ m)
    (hN : Tendsto (fun m => ((L m).length : ℝ) / m) atTop atTop) :
    Tendsto (fun n => (((Finset.range n).filter (fun i => s i = o)).card : ℝ) / n) atTop
      (𝓝 0) := by
  obtain ⟨hu, hv, hNtop⟩ := ratio_zero (fun m => (L m).length) (fun m => (L m).count o) hS hN
  have hNmono : Monotone (fun m => (L m).length) :=
    monotone_nat_of_le_succ fun m => (hLsucc m).length_le
  have hFS : ∀ m, ((List.range (L m).length).map s).count o = (L m).count o := by
    intro m
    rw [map_range_eq_take s (L m) (hs m) _ le_rfl, List.take_length]
  have := ratio_tendsto (fun m => (L m).length) (fun m => (L m).count o)
    (fun n => ((List.range n).map s).count o) (by simp [hL0]) hNmono hNtop
    (count_map_mono s o) hFS 0 hu hv
  refine this.congr' (Eventually.of_forall fun n => ?_)
  simp only
  rw [count_range_map]

lemma flex_case1 (hE : ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) = ∞)
    (hB : ∀ᵐ X ∂(mu p), ∃ j, Bpred X j) :
    ∀ᵐ X ∂(mu p), Tendsto (queueFrac X .flex) atTop (𝓝 0) := by
  have hD : ∀ᵐ X ∂(mu p), ZR X ∈ Dset predB := by
    filter_upwards [hB] with X hj
    obtain ⟨j, hj⟩ := hj
    exact ⟨_, (Bpred_iff X j).1 hj⟩
  obtain ⟨hind, hid, hall⟩ := iid_zR p hD
  have hinf : ∫⁻ X, ((zR predB 0 X).orders.length : ℝ≥0∞) ∂(mu p) = ∞ := by
    by_contra hfin
    have h5 : ∫⁻ X, ((window X 1 (Btime X 1)).length : ℝ≥0∞) ∂(mu p) < ∞ := by
      refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) (lt_top_iff_ne_top.2 hfin)
      filter_upwards [hall] with X hX
      rw [window_B (allD_mem hX)]
      have hb := (blk_P hX 0).2
      rw [blk_zero] at hb
      show ((reduce (pre (tau predB (ZR X)) (ZR X))).length : ℝ≥0∞) =
        ((reduce (blk predB 0 (ZR X))).orders.length : ℝ≥0∞)
      rw [blk_zero]
      unfold blk0 at hb ⊢
      simp [Reduced.length, hb]
    have := five_to_one p ⟨hB, h5⟩
    rw [hE] at this; exact lt_irrefl _ this
  have hSL := slln_top p (meas_zR predB) hind hid (fun r => r.orders.length) hinf
  filter_upwards [hall, fq_eq p, hSL] with X hA hfq hN
  have hL0 : (sR predB 0 X).orders = [] := rfl
  have hLsucc : ∀ m, (sR predB m X).orders <+: (sR predB (m + 1) X).orders := by
    intro m; rw [orders_sRB_succ hA]; exact List.prefix_append _ _
  have hs : ∀ m i (h : i < (sR predB m X).orders.length),
      futureQueueSeq X 1 i = ((sR predB m X).orders)[i] := fun m i h =>
    hfq (start predB m (ZR X)) i h
  have hS : ∀ m, (sR predB m X).orders.count Demand.flex ≤ m := by
    intro m
    rw [sum_count_sRB hA]
    calc ∑ k ∈ Finset.range m, (zR predB k X).orders.count Demand.flex ≤
        ∑ k ∈ Finset.range m, 1 := Finset.sum_le_sum fun k _ => countF_blk hA k
      _ = m := by simp
  have hN' : Tendsto (fun m => ((sR predB m X).orders.length : ℝ) / m) atTop atTop := by
    refine hN.congr' (Eventually.of_forall fun m => ?_); simp only [sum_len_sRB hA]
  exact frac_limit_zero (futureQueueSeq X 1) Demand.flex (fun m => (sR predB m X).orders) hL0
    hLsucc hs hS hN'

/-! ### Renewals that may fail: geometric number of renewals -/

section geom

variable {E : Type*} [MeasurableSpace E] [DiscreteMeasurableSpace E] [Countable E]
  (ν : Measure E) [IsProbabilityMeasure ν] (Q : List E → Prop)

lemma one_step_D {C : Set (ℕ → E)} (hC : MeasurableSet C) :
    mm ν (Dset Q ∩ {ω | sh (tau Q ω) ω ∈ C}) = mm ν (Dset Q) * mm ν C := by
  have hset : ∀ C : Set (ℕ → E), Dset Q ∩ {ω | sh (tau Q ω) ω ∈ C} =
      ⋃ n, {ω | pre n ω ∈ Tset Q n} ∩ (sh n) ⁻¹' C := by
    intro C
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨hD, h2⟩; exact ⟨tau Q ω, T_of_tau hD, h2⟩
    · rintro ⟨n, hT, h2⟩
      obtain ⟨hD, ht⟩ := tau_of_T hT
      exact ⟨hD, by rw [ht]; exact h2⟩
  have hdisj : ∀ C : Set (ℕ → E), Pairwise (Function.onFun Disjoint
      fun n => {ω | pre n ω ∈ Tset Q n} ∩ (sh n) ⁻¹' C) := by
    intro C n m hnm
    refine Set.disjoint_left.2 fun ω h1 h2 => hnm ?_
    rw [← (tau_of_T h1.1).2, (tau_of_T h2.1).2]
  have hmeas : ∀ C : Set (ℕ → E), MeasurableSet C → ∀ n,
      MeasurableSet ({ω | pre n ω ∈ Tset Q n} ∩ (sh n) ⁻¹' C) :=
    fun C hC n => (ms_pre n _).inter (measurable_sh n hC)
  have hsum : ∀ C : Set (ℕ → E), MeasurableSet C →
      mm ν (Dset Q ∩ {ω | sh (tau Q ω) ω ∈ C}) = (∑' n, mm ν {ω | pre n ω ∈ Tset Q n}) * mm ν C := by
    intro C hC
    rw [hset C, measure_iUnion (hdisj C) (hmeas C hC)]
    simp_rw [indep_pre_sh ν _ _ hC]; rw [ENNReal.tsum_mul_right]
  have hD : mm ν (Dset Q) = ∑' n, mm ν {ω | pre n ω ∈ Tset Q n} := by
    have := hsum Set.univ MeasurableSet.univ
    simp only [Set.mem_univ, Set.setOf_true, Set.inter_univ, measure_univ, mul_one] at this
    exact this
  rw [hsum C hC, hD]

lemma renew_geom : ∀ k, mm ν {ω | ∀ j < k, sh (start Q j ω) ω ∈ Dset Q} = (mm ν (Dset Q)) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hset : {ω | ∀ j < k + 1, sh (start Q j ω) ω ∈ Dset Q} =
        Dset Q ∩ {ω | sh (tau Q ω) ω ∈ {ω' | ∀ j < k, sh (start Q j ω') ω' ∈ Dset Q}} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨by simpa [start, sh_zero] using h 0 (by omega), fun j hj => ?_⟩
        have := h (j + 1) (by omega); rwa [sh_start_succ] at this
      · rintro ⟨h0, h⟩ j hj
        rcases j with _ | j
        · simpa [start, sh_zero] using h0
        · rw [sh_start_succ]; exact h j (by omega)
    have hm : MeasurableSet {ω' : ℕ → E | ∀ j < k, sh (start Q j ω') ω' ∈ Dset Q} := by
      have : {ω' : ℕ → E | ∀ j < k, sh (start Q j ω') ω' ∈ Dset Q} =
          ⋂ j ∈ Finset.range k, {ω' | sh (start Q j ω') ω' ∈ Dset Q} := by ext; simp
      rw [this]; exact Finset.measurableSet_biInter _ fun j _ => ms_sh_start j ms_D
    rw [hset, one_step_D ν Q hm, ih, pow_succ, mul_comm]

lemma inf_sub (hQ0 : ¬ Q []) (hren : ∀ u v, Q u → v ≠ [] → (Q (u ++ v) ↔ Q v)) :
    ∀ j (ω : ℕ → E), {n | Q (pre n ω)}.Infinite → sh (start Q j ω) ω ∈ Dset Q := by
  intro j
  induction j with
  | zero =>
    intro ω h
    obtain ⟨n, hn⟩ := h.nonempty
    rw [show start Q 0 ω = 0 from rfl, sh_zero]; exact ⟨n, hn⟩
  | succ j ih =>
    intro ω h
    obtain ⟨n0, hn0⟩ := h.nonempty
    have hD : ω ∈ Dset Q := ⟨n0, hn0⟩
    set t := tau Q ω
    have hinf' : {n | Q (pre n (sh t ω))}.Infinite := by
      have h1 : {n | Q (pre n ω)} ∩ Set.Ioi t ⊆ (fun m => t + m) '' {n | Q (pre n (sh t ω))} := by
        rintro n ⟨hn, hnt⟩
        simp only [Set.mem_Ioi] at hnt
        refine ⟨n - t, ?_, by simp only; omega⟩
        have e : pre n ω = pre t ω ++ pre (n - t) (sh t ω) := by
          rw [← pre_add]; congr 1; omega
        rw [Set.mem_setOf_eq, e] at hn
        exact (hren _ _ (tau_spec hD).1 (pre_ne_nil _ (by omega))).1 hn
      have h2 : ({n | Q (pre n ω)} ∩ Set.Ioi t).Infinite := by
        refine (h.diff (Set.finite_Iic t)).mono ?_
        rintro n ⟨hn1, hn2⟩
        refine ⟨hn1, ?_⟩
        simp only [Set.mem_Iic, not_le] at hn2
        exact hn2
      by_contra hfin
      rw [Set.not_infinite] at hfin
      exact h2 ((hfin.image _).subset h1)
    have := ih (sh t ω) hinf'
    rw [sh_start_succ]; exact this

lemma finite_ae (hQ0 : ¬ Q []) (hren : ∀ u v, Q u → v ≠ [] → (Q (u ++ v) ↔ Q v))
    (hq : mm ν (Dset Q) < 1) : ∀ᵐ ω ∂(mm ν), {n | Q (pre n ω)}.Finite := by
  have hsub : {ω : ℕ → E | ¬ {n | Q (pre n ω)}.Finite} ⊆
      ⋂ k, {ω | ∀ j < k, sh (start Q j ω) ω ∈ Dset Q} := by
    intro ω hω
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    intro k j _
    exact inf_sub Q hQ0 hren j ω hω
  have hle : ∀ k, mm ν (⋂ k, {ω | ∀ j < k, sh (start Q j ω) ω ∈ Dset Q}) ≤ (mm ν (Dset Q)) ^ k :=
    fun k => (measure_mono (Set.iInter_subset _ k)).trans (le_of_eq (renew_geom ν Q k))
  have h0 : mm ν (⋂ k, {ω | ∀ j < k, sh (start Q j ω) ω ∈ Dset Q}) = 0 :=
    le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) hle) zero_le
  rw [ae_iff]
  exact measure_mono_null hsub h0

end geom

lemma flex_case2 (hB : ¬ ∀ᵐ X ∂(mu p), ∃ j, Bpred X j) :
    ∀ᵐ X ∂(mu p), Tendsto (queueFrac X .flex) atTop (𝓝 0) := by
  have hset : {X : Seq | ∃ j, Bpred X j} = ZR ⁻¹' Dset predB := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j, (Bpred_iff X j).1 hj⟩
    · rintro ⟨n, hn⟩; exact ⟨n, (Bpred_iff X n).2 hn⟩
  have hq : mm (symLaw p) (Dset predB) < 1 := by
    rw [← map_ZR p, Measure.map_apply measurable_ZR ms_D, ← hset]
    rw [ae_iff] at hB
    have hm : MeasurableSet {X : Seq | ∃ j, Bpred X j} := by rw [hset]; exact measurable_ZR ms_D
    have := prob_compl_eq_one_sub (μ := mu p) hm
    rw [show {X : Seq | ¬ ∃ j, Bpred X j} = {X : Seq | ∃ j, Bpred X j}ᶜ from rfl, this] at hB
    by_contra hge; push_neg at hge
    apply hB
    have h1 : mu p {X : Seq | ∃ j, Bpred X j} = 1 := le_antisymm prob_le_one hge
    rw [h1, tsub_self]
  have hfin : ∀ᵐ X ∂(mu p), {n | predB (pre n (ZR X))}.Finite :=
    ae_of_ae_map measurable_ZR.aemeasurable (by
      rw [map_ZR p]; exact finite_ae (symLaw p) predB predB_nil ren_B hq)
  filter_upwards [hfin, fq_eq p, futureQueue_limit p] with X hX hfq hlim
  set C : ℕ := hX.toFinset.card + 1 with hC
  have hbound : ∀ n, ((Finset.range n).filter (fun i => futureQueueSeq X 1 i = Demand.flex)).card
      ≤ C := by
    intro n
    obtain ⟨m0, hm0⟩ := eventually_atTop.1 (hlim 1 n)
    set M : ℕ := max m0.toNat 0
    have h1 := hm0 (M : ℤ) (by omega)
    rw [window, seg_ZR] at h1
    have hlen : n < (reduce (pre M (ZR X))).orders.length := by
      by_contra hc; push_neg at hc
      rw [List.getElem?_eq_none hc] at h1; simp at h1
    refine (countF_queue X hfq n M hlen.le).trans ?_
    have hsub : (Finset.range M).filter (fun i => (reduce (pre i (ZR X))).burgers = []) ⊆
        insert 0 hX.toFinset := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp
      · apply Finset.mem_insert_of_mem
        rw [Set.Finite.mem_toFinset]
        exact ⟨pre_ne_nil _ hpos.ne', hi.2⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hC0 : Tendsto (fun n : ℕ => (C : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (C : ℝ)
  refine squeeze_zero (fun n => by unfold queueFrac; positivity) (fun n => ?_) hC0
  unfold queueFrac
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · gcongr
    exact_mod_cast hbound n

end L7

end Frac

open Frac in
/-- **L7** (`l.stackfraction`, l.551), assuming `E|E| = ∞` at `p = 0` (which is proved in
`Fractions2.lean` from L15). The verbatim statement is `stackfraction` in `Fractions2.lean`. -/
theorem stackfraction_aux (p : unitInterval)
    (hp0 : (p : ℝ) = 0 → ∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) = ∞) :
    (∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) < ∞ →
      (∀ᵐ X ∂(mu p), Tendsto (pastFracH X) atTop (𝓝 (1 / 2))) ∧
      ∃ a b f : ℝ, a = b ∧
        (∀ᵐ X ∂(mu p), Tendsto (queueFrac X (.ord .C)) atTop (𝓝 a) ∧
          Tendsto (queueFrac X (.ord .H)) atTop (𝓝 b) ∧
          Tendsto (queueFrac X .flex) atTop (𝓝 f)) ∧
        ((p : ℝ) < 1 → 0 < a ∧ 0 < b ∧ 0 < f) ∧
        ((p : ℝ) = 1 → a = 0 ∧ b = 0 ∧ f = 1)) ∧
    (∫⁻ X, ((excursion X).length : ℝ≥0∞) ∂(mu p) = ∞ →
      ∀ᵐ X ∂(mu p), Tendsto (queueFrac X .flex) atTop (𝓝 0)) := by
  refine ⟨stackfraction_fin p hp0, fun hE => ?_⟩
  by_cases hB : ∀ᵐ X ∂(mu p), ∃ j, Bpred X j
  · exact flex_case1 p hE hB
  · exact flex_case2 p hB

end Sheffield.Proved

