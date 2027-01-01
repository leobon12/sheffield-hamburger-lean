/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Proofs.Variance
import SheffieldHamburger.Proofs.Words

/-!
# Section 3.1, continued: V5 and V6

Proofs of `integral_disc_mul_disSeg_J`, `tendsto_integral_disc_mul_disSeg` (V5) and
`var_of_tailD`, `p12`, `chivalue` (V6) (l.391-406).

## The argument on paper

Write `d(k) = \dis(Y(k))`, `J = Jtime`, `D_J = 𝒟(-J,-1)`, `L = |X(-J,-1)|`, so `χ = E[L]`.

0. *No unresolved `F`.* On `J < ∞`, if `X(0) = F` then `X(-J,-1) = (b̄)^k b` with
   `X(-J) = b` (V1), the word `X(-J+1,-1) = (b̄)^k` has no burger, so by the four-case
   characterization of matches (U2(d)) the `F` at `0` consumes the burger at `-J`. Hence
   `Y(0) = b̄`-order, i.e. `Y(0) = order b`, and in particular `Y(0) ≠ F`. Since `J < ∞` a.s.,
   `Y(0) ≠ F` a.s.; by stationarity (`Y(θ^i X)(k) = Y(X)(k+i)`) `Y(k) ≠ F` for all `k` a.s.
   On this event `𝒟(a,b) = Σ_{k=a}^b d(k)` (the discrepancy is invariant under reduction of
   `F`-free words). We write `dsum X a m = Σ_{i<m} d(a+i)`.

1. *V5(a).* On `X(0) = F` (and `J < ∞`): `D_J = ±L` with sign `+` iff `b = H`, and
   `d(0) = \dis(order b) = ∓1`, so `d(0) D_J = -L`. On `X(0) ≠ F`: `d(0) = \dis(X(0))`. Hence
   a.s. `d(0) D_J = g(X(0)) D_J + h(X(0)) L` with `g = \dis·1_{≠F}`, `h = -1_{=F}`. Both `D_J`
   and `L` are functions of `(X(k))_{k<0}` (since `Y(k)` for `k<0` only looks at `X(≤k)`), hence
   independent of `X(0)`. So `E[d(0)D_J] = E[g] E[D_J] + E[h] E[L] = 0 - (p/2) χ` (V4).

2. *The conditional swap `T`.* Let `T X` be `X` with `H ↔ C` swapped on the indices
   `[-J, 0]`. `J(TX) = J(X)`, and on each event `{J = j}`, `T` is the coordinatewise swap on
   `[-j,0]`, which preserves `μ` and preserves `{J = j}`; summing over `j`, `T` preserves `μ`.
   `T` does not change `X(≤ -J-1)`, hence not `Y(k)` for `k ≤ -J-1`, while `d(0)(TX) = -d(0)(X)`
   (by step 0 when `X(0) = F`, since then `TX(-J) = b̄` is the burger consumed at `0`).

3. *V5(b).* For `J ≤ n`, a.s. `𝒟(-n,-1) = dsum(-n, n-J) + D_J`. So
   `E[d(0)𝒟(-n,-1)] = E[d(0)D_J 1_{J≤n}] + E[d(0) dsum(-n,n-J) 1_{J≤n}] + E[d(0)𝒟(-n,-1)1_{J>n}]`.
   The middle term is `0` because the integrand is odd under `T`. The first tends to
   `E[d(0)D_J] = -χp/2` by dominated convergence (`|D_J| ≤ L` integrable), the last is bounded
   by `tailD n → 0`.

4. *V6.* `𝒟_n = Σ_{m<n} d(1+m)` and `E[𝒟_n] = 0` (swap). Expanding
   `𝒟_{m+1}² = 𝒟_m² + 2 d(1+m)𝒟_m + d(1+m)²`, using `d² = 1` a.s. and stationarity
   (shift by `m+1`): `E[d(1+m)𝒟_m] = E[d(0)𝒟(-m,-1)] =: c_m`. Hence
   `Var 𝒟_n = n + 2 Σ_{m<n} c_m`, and `Var 𝒟_n - (n - χpn) = 2Σ_{m<n}(c_m + χp/2) = o(n)` by
   Cesàro, given V5(b). `p12` and `chivalue` follow from this and `χ ∈ [1,2]`, `Var ≥ 0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield.Proved.VC
open Sheffield Sheffield.Proved

/-! ## Finite sums of discrepancies -/

/-- `Σ_{i<m} \dis(Y(a+i))`. -/
def dsum (X : Seq) (a : ℤ) (m : ℕ) : ℤ := ∑ i ∈ Finset.range m, (Y X (a + i)).disc

/-- No unresolved `F` in `Y`. -/
def NF (X : Seq) : Prop := ∀ k, Y X k ≠ .flex

lemma list_sum_range (f : ℕ → ℤ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma disSeg_eq_dsum {X : Seq} (hX : NF X) (a : ℤ) (m : ℕ) :
    disSeg X a (a + m - 1) = dsum X a m := by
  unfold disSeg
  rw [segment_eq_segN, show (a + m - 1 - a + 1).toNat = m by omega, discW_reduce, discW_segN,
    list_sum_range]
  · rfl
  · intro h
    rw [mem_segN] at h
    obtain ⟨i, _, hi⟩ := h
    exact hX _ hi

lemma disSeg_past_eq_dsum {X : Seq} (hX : NF X) (n : ℕ) :
    disSeg X (-(n : ℤ)) (-1) = dsum X (-(n : ℤ)) n := by
  have := disSeg_eq_dsum hX (-(n : ℤ)) n
  rwa [show -(n : ℤ) + n - 1 = -1 by ring] at this

lemma abs_disc_le (s : Sym) : |s.disc| ≤ 1 := by
  rcases s with (_ | _) | (_ | _) | _ <;> simp [Sym.disc]

lemma abs_disc_le_R (s : Sym) : |(s.disc : ℝ)| ≤ 1 := by
  have := abs_disc_le s
  exact_mod_cast this

lemma abs_dsum_le (X : Seq) (a : ℤ) (m : ℕ) : |dsum X a m| ≤ m := by
  unfold dsum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range m, |(Y X (a + i)).disc| ≤ ∑ _i ∈ Finset.range m, (1 : ℤ) :=
        Finset.sum_le_sum fun i _ => abs_disc_le _
    _ = m := by simp

lemma abs_dsum_le_R (X : Seq) (a : ℤ) (m : ℕ) : |(dsum X a m : ℝ)| ≤ m := by
  have := abs_dsum_le X a m
  exact_mod_cast this

lemma measurable_dsum (a : ℤ) (m : ℕ) : Measurable fun X => dsum X a m := by
  have e : (fun X => dsum X a m) =
      (fun v : Fin m → Sym => ∑ i : Fin m, (v i).disc) ∘
        (fun X => fun i : Fin m => Y X (a + ((i : ℕ) : ℤ))) := by
    funext X
    simp only [dsum, Function.comp]
    rw [Finset.sum_range (fun i => (Y X (a + (i : ℤ))).disc)]
  rw [e]
  exact (measurable_of_countable _).comp (measurable_pi_iff.2 fun i => Var.measurable_Y _)

lemma measurable_d0 : Measurable fun X : Seq => ((Y X 0).disc : ℝ) :=
  (measurable_of_countable (fun s : Sym => (s.disc : ℝ))).comp (Var.measurable_Y 0)

/-! ## Shifts -/

/-- `(θ^i X)(n) = X(n+i)`. -/
def shiftBy (i : ℤ) (X : Seq) : Seq := fun n => X (n + i)

lemma segment_shiftBy (i : ℤ) (X : Seq) (a b : ℤ) :
    segment (shiftBy i X) a b = segment X (a + i) (b + i) := by
  unfold segment shiftBy
  rw [show b + i - (a + i) + 1 = b - a + 1 by ring]
  apply List.map_congr_left
  intro j _
  congr 1
  ring

lemma window_shiftBy (i : ℤ) (X : Seq) (a b : ℤ) :
    window (shiftBy i X) a b = window X (a + i) (b + i) := by
  unfold window; rw [segment_shiftBy]

lemma isMatch_shiftBy (i : ℤ) (X : Seq) (m n : ℤ) :
    IsMatch (shiftBy i X) m n ↔ IsMatch X (m + i) (n + i) := by
  unfold IsMatch
  simp only [window_shiftBy]
  have e : shiftBy i X m = X (m + i) := rfl
  rw [e]
  constructor
  · rintro ⟨h1, b, h2, h3, h4⟩
    refine ⟨by omega, b, h2, h3, fun n' a1 a2 => ?_⟩
    have := h4 (n' - i) (by omega) (by omega)
    rwa [sub_add_cancel] at this
  · rintro ⟨h1, b, h2, h3, h4⟩
    exact ⟨by omega, b, h2, h3, fun n' a1 a2 => h4 (n' + i) (by omega) (by omega)⟩

lemma Y_shiftBy (i : ℤ) (X : Seq) (k : ℤ) : Y (shiftBy i X) k = Y X (k + i) := by
  rw [Var.Y_eq_iff]
  have h := (Var.Y_eq_iff X (k + i) (Y X (k + i))).1 rfl
  have e : shiftBy i X k = X (k + i) := rfl
  rw [e]
  rcases h with h | ⟨h1, ⟨h2, h3⟩ | ⟨m, b, h2, h3, h4⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, Or.inl ⟨h2, fun ⟨m, hm⟩ => h3 ⟨m + i, (isMatch_shiftBy i X m k).1 hm⟩⟩⟩
  · refine Or.inr ⟨h1, Or.inr ⟨m - i, b, h2, ?_, ?_⟩⟩
    · rw [isMatch_shiftBy, sub_add_cancel]; exact h3
    · show X (m - i + i) = _
      rw [sub_add_cancel]; exact h4

lemma mp_shiftBy (p : unitInterval) (i : ℤ) : MeasurePreserving (shiftBy i) (mu p) (mu p) := by
  refine ⟨measurable_pi_iff.2 (fun n => measurable_pi_apply (n + i)), ?_⟩
  unfold mu
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => symLaw p)
    (f := fun n : ℤ => n + i) (add_left_injective i)

lemma integral_comp_mp {p : unitInterval} {f : Seq → Seq} (hf : MeasurePreserving f (mu p) (mu p))
    {G : Seq → ℝ} (hG : AEStronglyMeasurable G (mu p)) :
    ∫ X, G (f X) ∂(mu p) = ∫ X, G X ∂(mu p) := by
  rw [← integral_map hf.measurable.aemeasurable (by rw [hf.map_eq]; exact hG), hf.map_eq]

/-! ## Structure of `X(-J,-1)` and the match of an `F` at `0` -/

lemma J_struct {X : Seq} (h : Var.Jfin X) : ∃ (b : Burger) (k : ℕ),
    X (-(Jtime X : ℤ)) = .burger b ∧
    window X (-(Jtime X : ℤ)) (-1) = ⟨List.replicate k (.ord b.swap), [b]⟩ ∧
    window X (-(Jtime X : ℤ) + 1) (-1) = ⟨List.replicate k (.ord b.swap), []⟩ := by
  obtain ⟨h1, hne⟩ := Var.J_mem h
  obtain ⟨j, hj⟩ : ∃ j, Jtime X = j + 1 := ⟨Jtime X - 1, by omega⟩
  have hA : Var.Apre j X := (Var.lt_J_iff h j).1 (by omega)
  have h0 : (reduce (Var.segP j X)).burgers = [] := by
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · rfl
    · exact hA j hjp le_rfl
  have ej : -(Jtime X : ℤ) + 1 = -(j : ℤ) := by rw [hj]; push_cast; ring
  have ej' : -(Jtime X : ℤ) = -((j : ℤ) + 1) := by rw [hj]; push_cast; ring
  rw [Var.window_P] at hne
  rw [Var.window_P, ej, Var.window_P]
  rw [hj, Var.segP_succ] at hne ⊢
  obtain ⟨b, k, hxb, hred⟩ := first_burger_word _ _ h0 hne
  refine ⟨b, k, ?_, hred, ?_⟩
  · push_cast; exact hxb
  · rw [← stepLeft_reduce, hxb] at hred
    generalize reduce (Var.segP j X) = r at h0 hred ⊢
    obtain ⟨os, bs⟩ := r
    simp only [] at h0
    subst h0
    simp only [Reduced.stepLeft] at hred
    rcases hxe : extractFirst (fun o : Demand => o.fills b) os with _ | ⟨o, os'⟩
    · rw [hxe] at hred
      simp only [Reduced.mk.injEq] at hred
      rw [hred.1]
    · rw [hxe] at hred
      simp at hred

lemma isMatch_J_zero {X : Seq} (h : Var.Jfin X) (h0 : X 0 = .flex) :
    ∃ (b : Burger) (k : ℕ), X (-(Jtime X : ℤ)) = .burger b ∧
      window X (-(Jtime X : ℤ)) (-1) = ⟨List.replicate k (.ord b.swap), [b]⟩ ∧
      IsMatch X (-(Jtime X : ℤ)) 0 ∧ Y X 0 = .order b := by
  obtain ⟨b, k, hb, hw, hw'⟩ := J_struct h
  have h1 := (Var.J_mem h).1
  have hM : IsMatch X (-(Jtime X : ℤ)) 0 := by
    rw [isMatch_iff_cases]
    refine ⟨by omega, ?_⟩
    rw [show (0 : ℤ) - 1 = -1 by norm_num, hw']
    cases b with
    | C =>
      right; right; right
      refine ⟨hb, h0, fun s hs => ?_⟩
      simp [Reduced.toWord, List.mem_replicate, Demand.toSym, Burger.swap] at hs
      exact hs.2
    | H =>
      right; right; left
      refine ⟨hb, h0, fun s hs => ?_⟩
      simp [Reduced.toWord, List.mem_replicate, Demand.toSym, Burger.swap] at hs
      exact hs.2
  refine ⟨b, k, hb, hw, hM, ?_⟩
  rcases Var.Y_flex_cases X 0 h0 with ⟨_, hno⟩ | ⟨m, b', hIM, hm, hY⟩
  · exact absurd ⟨_, hM⟩ hno
  · have := Var.match_type_unique h0 hIM hM
    rw [hm, hb] at this
    rw [hY, Sym.burger.inj this]

lemma Y0_ne_flex {X : Seq} (h : Var.Jfin X) : Y X 0 ≠ .flex := by
  by_cases h0 : X 0 = .flex
  · obtain ⟨b, k, -, -, -, hY⟩ := isMatch_J_zero h h0
    rw [hY]; simp
  · rw [Var.Y_of_ne X 0 h0]; exact h0

/-- `d(0) D_J = -L` on `X(0) = F`. -/
lemma disc_mul_DJ_flex {X : Seq} (h : Var.Jfin X) (h0 : X 0 = .flex) :
    (Y X 0).disc * disSeg X (-(Jtime X : ℤ)) (-1) = -(Var.Lw X : ℤ) := by
  obtain ⟨b, k, -, hw, -, hY⟩ := isMatch_J_zero h h0
  have hnf : Sym.flex ∉ (window X (-(Jtime X : ℤ)) (-1)).toWord := by
    rw [hw]; simp [Reduced.toWord, List.mem_replicate, Demand.toSym]
  have hYW := YW X _ _ hnf
  unfold disSeg Var.Lw
  rw [hYW, hw, hY]
  cases b <;>
    simp [discW, Reduced.toWord, Reduced.length, Burger.swap, Sym.disc, Demand.toSym,
      List.sum_replicate] <;> ring

/-! ## A.s. absence of unresolved `F` -/

lemma ae_Y_ne_flex (p : unitInterval) (k : ℤ) : ∀ᵐ X ∂(mu p), Y X k ≠ .flex := by
  have h0 : ∀ᵐ X ∂(mu p), Y X 0 ≠ .flex := by
    filter_upwards [Var.ae_Jfin p] with X hX
    exact Y0_ne_flex hX
  have := (mp_shiftBy p k).quasiMeasurePreserving.ae h0
  filter_upwards [this] with X hX
  rwa [Y_shiftBy, zero_add] at hX

lemma ae_NF (p : unitInterval) : ∀ᵐ X ∂(mu p), NF X := ae_all_iff.2 (ae_Y_ne_flex p)

/-! ## Dependence on the past only -/

lemma Y_congr_le {X X' : Seq} {c : ℤ} (h : ∀ i ≤ c, X i = X' i) {k : ℤ} (hk : k ≤ c) :
    Y X k = Y X' k := by
  have hM : ∀ m, IsMatch X m k ↔ IsMatch X' m k := fun m =>
    isMatch_congr (fun i _ hi => h i (by omega))
  rw [eq_comm, Var.Y_eq_iff]
  have hh := (Var.Y_eq_iff X k (Y X k)).1 rfl
  rw [← h k hk]
  rcases hh with hh | ⟨h1, ⟨h2, h3⟩ | ⟨m, b, h2, h3, h4⟩⟩
  · exact Or.inl hh
  · exact Or.inr ⟨h1, Or.inl ⟨h2, fun ⟨m, hm⟩ => h3 ⟨m, (hM m).2 hm⟩⟩⟩
  · refine Or.inr ⟨h1, Or.inr ⟨m, b, h2, (hM m).1 h3, ?_⟩⟩
    rw [← h m (by have := h3.1; omega)]; exact h4

lemma disSeg_congr_le {X X' : Seq} {c : ℤ} (h : ∀ i ≤ c, X i = X' i) (a b : ℤ) (hb : b ≤ c) :
    disSeg X a b = disSeg X' a b := by
  unfold disSeg
  rw [segment_eq_range, segment_eq_range]
  congr 3
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact Y_congr_le h (by omega)

lemma dsum_congr_le {X X' : Seq} {c : ℤ} (h : ∀ i ≤ c, X i = X' i) (a : ℤ) (m : ℕ)
    (hm : a + m ≤ c + 1) : dsum X a m = dsum X' a m := by
  unfold dsum
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Y_congr_le h (by omega)]

lemma window_congr_le {X X' : Seq} {c : ℤ} (h : ∀ i ≤ c, X i = X' i) (a b : ℤ) (hb : b ≤ c) :
    window X a b = window X' a b :=
  window_congr (fun i _ hi => h i (by omega)) le_rfl

lemma Jtime_congr {X X' : Seq} (h : ∀ i ≤ (-1 : ℤ), X i = X' i) : Jtime X = Jtime X' := by
  unfold Jtime
  congr 1
  ext j
  simp only [Set.mem_setOf_eq]
  rw [window_congr_le h _ _ le_rfl]

/-- Forget the present and the future. -/
def pastExt (X : Seq) : Seq := fun k => if k < 0 then X k else .flex

lemma pastExt_eq (X : Seq) : ∀ i ≤ (-1 : ℤ), X i = pastExt X i := by
  intro i hi; simp [pastExt, show i < 0 by omega]

/-- The `σ`-algebra of the past `X(k), k < 0`. -/
def mPast : MeasurableSpace Seq :=
  ⨆ i ∈ {k : ℤ | k < 0}, MeasurableSpace.comap (fun X : Seq => X i) inferInstance

lemma measurable_pastExt : Measurable[mPast] pastExt := by
  refine (@measurable_pi_iff Seq ℤ (fun _ => Sym) mPast _ pastExt).2 fun k => ?_
  by_cases hk : k < 0
  · simp only [pastExt, hk, if_true]
    refine Measurable.of_comap_le ?_
    exact le_iSup₂ (f := fun i (_ : i ∈ {k : ℤ | k < 0}) =>
      MeasurableSpace.comap (fun X : Seq => X i) inferInstance) k hk
  · simp only [pastExt, hk, if_false]
    exact measurable_const

/-- A function of the past is independent of `X(0)`. -/
lemma integral_mul_past (p : unitInterval) {G : Seq → ℝ} (hG : Measurable G)
    (hGp : ∀ X, G X = G (pastExt X)) (f : Sym → ℝ) :
    ∫ X, f (X 0) * G X ∂(mu p) = (∫ X, f (X 0) ∂(mu p)) * ∫ X, G X ∂(mu p) := by
  have hi : iIndepFun (fun (i : ℤ) (X : Seq) => X i) (mu p) := by
    unfold mu
    exact iIndepFun_infinitePi (P := fun _ : ℤ => symLaw p) (X := fun _ => id)
      (fun _ => measurable_id)
  have hI := indep_iSup_of_disjoint
    (m := fun i => MeasurableSpace.comap (fun X : Seq => X i) inferInstance)
    (fun i => (measurable_pi_apply i).comap_le) hi.iIndep
    (S := {(0 : ℤ)}) (T := {k : ℤ | k < 0})
    (Set.disjoint_left.2 fun a ha hb => by
      simp only [Set.mem_singleton_iff] at ha; simp only [Set.mem_setOf_eq] at hb; omega)
  have hf : Measurable[⨆ i ∈ ({(0 : ℤ)} : Set ℤ),
      MeasurableSpace.comap (fun X : Seq => X i) inferInstance] (fun X : Seq => f (X 0)) := by
    refine (measurable_of_countable f).comp (Measurable.of_comap_le ?_)
    exact le_iSup₂ (f := fun i (_ : i ∈ ({(0 : ℤ)} : Set ℤ)) =>
      MeasurableSpace.comap (fun X : Seq => X i) inferInstance) 0 rfl
  have hGm : Measurable[mPast] G := by
    have : G = G ∘ pastExt := funext hGp
    rw [this]
    exact hG.comp measurable_pastExt
  have hind : IndepFun (fun X : Seq => f (X 0)) G (mu p) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hI hf.comap_le) hGm.comap_le
  have := hind.integral_mul_eq_mul_integral
    ((measurable_of_countable f).comp (measurable_pi_apply 0)).aestronglyMeasurable
    hG.aestronglyMeasurable
  simpa only [Pi.mul_apply] using this

lemma integral_flex_ind (p : unitInterval) :
    ∫ X, (if X 0 = Sym.flex then (-1 : ℝ) else 0) ∂(mu p) = -((p : ℝ) / 2) := by
  have hmap : (mu p).map (fun X : Seq => X 0) = symLaw p :=
    (measurePreserving_eval_infinitePi (fun _ : ℤ => symLaw p) 0).map_eq
  have := integral_map (μ := mu p) (measurable_pi_apply 0).aemeasurable
    (f := fun s : Sym => if s = Sym.flex then (-1 : ℝ) else 0)
    (measurable_of_countable _).aestronglyMeasurable
  rw [← this, hmap]
  have hI : ∀ (r : ℝ) (x : Sym), Integrable (fun s : Sym => if s = Sym.flex then (-1 : ℝ) else 0)
      (ENNReal.ofReal r • Measure.dirac x) :=
    fun r x => (Integrable.of_finite).smul_measure ENNReal.ofReal_ne_top
  unfold symLaw
  rw [integral_add_measure ((((hI _ _).add_measure (hI _ _)).add_measure (hI _ _)).add_measure
      (hI _ _)) (hI _ _),
    integral_add_measure (((hI _ _).add_measure (hI _ _)).add_measure (hI _ _)) (hI _ _),
    integral_add_measure ((hI _ _).add_measure (hI _ _)) (hI _ _),
    integral_add_measure (hI _ _) (hI _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  have h0 : (0 : ℝ) ≤ p := p.2.1
  have e3 : (ENNReal.ofReal (p / 2)).toReal = p / 2 := ENNReal.toReal_ofReal (by linarith)
  simp [e3]

/-! ## V5(a) -/

lemma measurable_DJ : Measurable fun X => (disSeg X (-(Jtime X : ℤ)) (-1) : ℝ) :=
  (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
    (Var.measurable_comp_J (fun j X => disSeg X (-(j : ℤ)) (-1))
      (fun j => Var.measurable_disSeg _ _))

lemma DJ_past (X : Seq) : (disSeg X (-(Jtime X : ℤ)) (-1) : ℝ) =
    (disSeg (pastExt X) (-(Jtime (pastExt X) : ℤ)) (-1) : ℝ) := by
  rw [← Jtime_congr (pastExt_eq X), disSeg_congr_le (pastExt_eq X) _ _ le_rfl]

lemma Lw_past (X : Seq) : (Var.Lw X : ℝ) = (Var.Lw (pastExt X) : ℝ) := by
  unfold Var.Lw
  rw [← Jtime_congr (pastExt_eq X), window_congr_le (pastExt_eq X) _ _ le_rfl]

end Sheffield.Proved.VC

namespace Sheffield.Proved
open Sheffield Sheffield.Proved.VC

/-- **V5, part (a)** (e.disexp, l.391): `E[𝒟(0) 𝒟(-J,-1)] = -χp/2`. -/
theorem _root_.Sheffield.integral_disc_mul_disSeg_J (p : unitInterval) :
    ∫ X, ((Y X 0).disc : ℝ) * (disSeg X (-(Jtime X : ℤ)) (-1) : ℝ) ∂(mu p) =
      -(chi p * p / 2) := by
  classical
  set g : Sym → ℝ := fun s => if s = Sym.flex then 0 else (s.disc : ℝ) with hg
  set h : Sym → ℝ := fun s => if s = Sym.flex then (-1 : ℝ) else 0 with hh
  have hDJi := (integral_disSeg_J p).1
  have hae : (fun X => ((Y X 0).disc : ℝ) * (disSeg X (-(Jtime X : ℤ)) (-1) : ℝ)) =ᵐ[mu p]
      fun X => g (X 0) * (disSeg X (-(Jtime X : ℤ)) (-1) : ℝ) + h (X 0) * (Var.Lw X : ℝ) := by
    filter_upwards [Var.ae_Jfin p] with X hX
    by_cases h0 : X 0 = .flex
    · have := disc_mul_DJ_flex hX h0
      simp only [hg, hh, h0, if_true]
      have : ((Y X 0).disc : ℝ) * (disSeg X (-(Jtime X : ℤ)) (-1) : ℝ) = -(Var.Lw X : ℝ) := by
        exact_mod_cast this
      rw [this]; ring
    · simp only [hg, hh, h0, if_false, Var.Y_of_ne X 0 h0]
      ring
  have hgi : Integrable (fun X => g (X 0) * (disSeg X (-(Jtime X : ℤ)) (-1) : ℝ)) (mu p) := by
    refine hDJi.abs.mono' (((measurable_of_countable g).comp (measurable_pi_apply 0)).mul
      measurable_DJ).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have : |g (X 0)| ≤ 1 := by
      simp only [hg]; split_ifs
      · simp
      · exact abs_disc_le_R _
    exact mul_le_of_le_one_left (abs_nonneg _) this
  have hhi : Integrable (fun X => h (X 0) * (Var.Lw X : ℝ)) (mu p) := by
    refine (Var.integrable_Lw p).mono' (((measurable_of_countable h).comp
      (measurable_pi_apply 0)).mul ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
        Var.measurable_Lw)).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (Var.Lw X : ℝ) from Nat.cast_nonneg _)]
    have : |h (X 0)| ≤ 1 := by simp only [hh]; split_ifs <;> simp
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) this
  rw [integral_congr_ae hae, integral_add hgi hhi,
    integral_mul_past p measurable_DJ DJ_past g,
    integral_mul_past p (G := fun X => (Var.Lw X : ℝ)) ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp Var.measurable_Lw)
      Lw_past h,
    (integral_disSeg_J p).2, ← Var.chi_eq_integral]
  have := integral_flex_ind p
  simp only [hh] at this ⊢
  rw [this]
  ring

end Sheffield.Proved

/-! ## The conditional swap `T` on `[-J, 0]` -/

namespace Sheffield.Proved.VC
open Sheffield Sheffield.Proved

/-- Swap `H ↔ C` on the indices `[-j, 0]`. -/
def swapOn (j : ℕ) (X : Seq) : Seq := fun k => if -(j : ℤ) ≤ k ∧ k ≤ 0 then (X k).swap else X k

/-- The conditional swap `T X = swapOn (J X) X`. -/
def Tm (X : Seq) : Seq := swapOn (Jtime X) X

lemma swapOn_swapOn (j : ℕ) (X : Seq) : swapOn j (swapOn j X) = X := by
  funext k
  simp only [swapOn]
  split_ifs <;> simp [Var.sswap_swap]

lemma window_swapOn (j : ℕ) (X : Seq) (i : ℕ) (hi : i ≤ j) :
    window (swapOn j X) (-(i : ℤ)) (-1) = Var.swapR (window X (-(i : ℤ)) (-1)) := by
  rw [← Var.window_swap]
  refine window_congr (fun k h1 h2 => ?_) le_rfl
  simp only [swapOn, swapSeq]
  rw [if_pos ⟨by omega, by omega⟩]

lemma mem_Jset_swapOn (j : ℕ) (X : Seq) (i : ℕ) (hi : i ≤ j) :
    i ∈ Var.Jset (swapOn j X) ↔ i ∈ Var.Jset X := by
  simp only [Var.Jset, Set.mem_setOf_eq, window_swapOn j X i hi, Var.swapR, ne_eq,
    List.map_eq_nil_iff]

lemma Jtime_swapOn {j : ℕ} {X : Seq} (h : Jtime X = j) : Jtime (swapOn j X) = j := by
  rcases (Var.Jtime_eq_iff X j).1 h with ⟨hj, hmin⟩ | ⟨rfl, -⟩
  · exact (Var.Jtime_eq_iff _ j).2 (Or.inl ⟨(mem_Jset_swapOn j X j le_rfl).2 hj,
      fun i hi => by rw [mem_Jset_swapOn j X i hi.le]; exact hmin i hi⟩)
  · rw [Jtime_congr (X := swapOn 0 X) (X' := X) (fun i hi => ?_), h]
    simp only [swapOn, Nat.cast_zero, neg_zero]
    rw [if_neg (by omega)]

lemma Jtime_swapOn_iff {j : ℕ} {X : Seq} : Jtime (swapOn j X) = j ↔ Jtime X = j :=
  ⟨fun h => by have := Jtime_swapOn h; rwa [swapOn_swapOn] at this, Jtime_swapOn⟩

lemma Jtime_Tm (X : Seq) : Jtime (Tm X) = Jtime X := Jtime_swapOn rfl

lemma Tm_apply_lt (X : Seq) {k : ℤ} (hk : k < -(Jtime X : ℤ)) : Tm X k = X k := by
  simp only [Tm, swapOn]; rw [if_neg (by omega)]

lemma Tm_apply_mem (X : Seq) {k : ℤ} (h1 : -(Jtime X : ℤ) ≤ k) (h2 : k ≤ 0) :
    Tm X k = (X k).swap := by
  simp only [Tm, swapOn]; rw [if_pos ⟨h1, h2⟩]

lemma Jfin_Tm {X : Seq} (h : Var.Jfin X) : Var.Jfin (Tm X) :=
  ⟨Jtime X, (mem_Jset_swapOn _ X _ le_rfl).2 (Var.J_mem h)⟩

lemma measurable_swapOn (j : ℕ) : Measurable (swapOn j) := by
  refine measurable_pi_iff.2 fun k => ?_
  by_cases hc : -(j : ℤ) ≤ k ∧ k ≤ 0
  · simp only [swapOn, if_pos hc]
    exact (measurable_of_countable Sym.swap).comp (measurable_pi_apply k)
  · simp only [swapOn, if_neg hc]
    exact measurable_pi_apply k

lemma measurable_Tm : Measurable Tm := by
  refine measurable_pi_iff.2 fun k => ?_
  have hs : MeasurableSet {X : Seq | -(Jtime X : ℤ) ≤ k ∧ k ≤ 0} :=
    Var.measurable_Jtime (MeasurableSet.of_discrete (s := {j : ℕ | -(j : ℤ) ≤ k ∧ k ≤ 0}))
  exact Measurable.ite hs ((measurable_of_countable Sym.swap).comp (measurable_pi_apply k))
    (measurable_pi_apply k)

lemma mp_swapOn (p : unitInterval) (j : ℕ) : MeasurePreserving (swapOn j) (mu p) (mu p) := by
  classical
  let f : ℤ → Sym → Sym := fun k => if -(j : ℤ) ≤ k ∧ k ≤ 0 then Sym.swap else id
  have hf : ∀ k, Measurable (f k) := fun k => measurable_of_countable _
  have e : swapOn j = fun X k => f k (X k) := by
    funext X k; simp only [swapOn, f]; split_ifs <;> rfl
  refine ⟨measurable_swapOn j, ?_⟩
  rw [e]
  unfold mu
  rw [Measure.infinitePi_map_pi (μ := fun _ : ℤ => symLaw p) (f := f) hf]
  congr 1
  funext k
  simp only [f]
  split_ifs
  · exact Var.symLaw_map_swap p
  · exact Measure.map_id

lemma map_Tm (p : unitInterval) : (mu p).map Tm = mu p := by
  ext A hA
  rw [Measure.map_apply measurable_Tm hA]
  have dec : ∀ B : Set Seq, MeasurableSet B → mu p B = ∑' j : ℕ, mu p (B ∩ Jtime ⁻¹' {j}) := by
    intro B hB
    rw [← measure_iUnion]
    · congr 1; ext X; simp
    · intro i j hij
      exact Set.disjoint_left.2 fun X h1 h2 =>
        hij ((Set.mem_singleton_iff.1 h1.2).symm.trans (Set.mem_singleton_iff.1 h2.2))
    · exact fun j => hB.inter (Var.measurable_Jtime (measurableSet_singleton j))
  rw [dec _ (measurable_Tm hA), dec _ hA]
  congr 1
  funext j
  have : Tm ⁻¹' A ∩ Jtime ⁻¹' {j} = swapOn j ⁻¹' (A ∩ Jtime ⁻¹' {j}) := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, Jtime_swapOn h2⟩
      unfold Tm at h1; rwa [h2] at h1
    · rintro ⟨h1, h2⟩
      have h2' : Jtime X = j := Jtime_swapOn_iff.1 h2
      refine ⟨?_, h2'⟩
      unfold Tm; rwa [h2']
  rw [this, (mp_swapOn p j).measure_preimage
    (hA.inter (Var.measurable_Jtime (measurableSet_singleton j))).nullMeasurableSet]

lemma mp_Tm (p : unitInterval) : MeasurePreserving Tm (mu p) (mu p) := ⟨measurable_Tm, map_Tm p⟩

lemma disc_Y0_Tm {X : Seq} (h : Var.Jfin X) : (Y (Tm X) 0).disc = -(Y X 0).disc := by
  have h1 := (Var.J_mem h).1
  have hT0 : Tm X 0 = (X 0).swap := Tm_apply_mem X (by omega) le_rfl
  by_cases h0 : X 0 = .flex
  · have hT0' : Tm X 0 = .flex := by rw [hT0, h0]; rfl
    obtain ⟨b, _k, hb, -, -, hY⟩ := isMatch_J_zero h h0
    obtain ⟨b', _k', hb', -, -, hY'⟩ := isMatch_J_zero (Jfin_Tm h) hT0'
    rw [Jtime_Tm, Tm_apply_mem X le_rfl (by omega), hb] at hb'
    have : b' = b.swap := by simp [Sym.swap] at hb'; exact hb'.symm
    rw [hY, hY', this]
    cases b <;> simp [Sym.disc, Burger.swap]
  · have hT : Tm X 0 ≠ .flex := by
      rw [hT0]; intro hc; apply h0
      rcases hx : X 0 with b | b | _ <;> rw [hx] at hc <;> simp_all [Sym.swap]
    rw [Var.Y_of_ne _ 0 hT, Var.Y_of_ne X 0 h0, hT0, Var.disc_swap]

lemma dsum_split (X : Seq) (a : ℤ) (m₁ m₂ : ℕ) :
    dsum X a (m₁ + m₂) = dsum X a m₁ + dsum X (a + m₁) m₂ := by
  unfold dsum
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring_nf

/-- The odd part `d(0) 𝒟(-n,-J-1) 1_{J ≤ n}`. -/
def Phi (n : ℕ) (X : Seq) : ℤ :=
  if Jtime X ≤ n then (Y X 0).disc * dsum X (-(n : ℤ)) (n - Jtime X) else 0

lemma Phi_Tm (n : ℕ) {X : Seq} (h : Var.Jfin X) : Phi n (Tm X) = -Phi n X := by
  unfold Phi
  rw [Jtime_Tm]
  split_ifs with hJ
  · rw [disc_Y0_Tm h, dsum_congr_le (c := -(Jtime X : ℤ) - 1)
      (fun i hi => Tm_apply_lt X (by omega)) _ _ (by omega)]
    ring
  · simp

lemma measurable_Phi (n : ℕ) : Measurable (Phi n) := by
  classical
  refine Var.measurable_comp_J (fun j X => if j ≤ n then (Y X 0).disc * dsum X (-(n : ℤ)) (n - j)
    else 0) (fun j => ?_)
  split_ifs
  · exact (measurable_of_countable (fun pr : Sym × ℤ => pr.1.disc * pr.2)).comp
      ((Var.measurable_Y 0).prodMk (measurable_dsum _ _))
  · exact measurable_const

lemma abs_Phi_le (n : ℕ) (X : Seq) : |(Phi n X : ℝ)| ≤ n := by
  unfold Phi
  split_ifs
  · push_cast
    rw [abs_mul]
    have h1 := abs_disc_le_R (Y X 0)
    have h2 := abs_dsum_le_R X (-(n : ℤ)) (n - Jtime X)
    have h3 : ((n - Jtime X : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (Jtime X)
    calc |((Y X 0).disc : ℝ)| * |(dsum X (-(n : ℤ)) (n - Jtime X) : ℝ)| ≤ 1 * n :=
          mul_le_mul h1 (h2.trans h3) (abs_nonneg _) zero_le_one
      _ = n := one_mul _
  · simp

lemma integral_Phi (p : unitInterval) (n : ℕ) : ∫ X, (Phi n X : ℝ) ∂(mu p) = 0 := by
  have hm : Measurable fun X => (Phi n X : ℝ) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_Phi n)
  have h1 := integral_comp_mp (mp_Tm p) hm.aestronglyMeasurable
  have h2 : (fun X => (Phi n (Tm X) : ℝ)) =ᵐ[mu p] fun X => -(Phi n X : ℝ) := by
    filter_upwards [Var.ae_Jfin p] with X hX
    rw [Phi_Tm n hX]; push_cast; ring
  rw [integral_congr_ae h2, integral_neg] at h1
  linarith

lemma measurable_Dn (n : ℕ) : Measurable fun X => (disSeg X (-(n : ℤ)) (-1) : ℝ) :=
  (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (Var.measurable_disSeg _ _)

lemma ae_abs_Dn_le (p : unitInterval) (n : ℕ) :
    ∀ᵐ X ∂(mu p), |(disSeg X (-(n : ℤ)) (-1) : ℝ)| ≤ n := by
  filter_upwards [ae_NF p] with X hX
  rw [disSeg_past_eq_dsum hX]
  exact abs_dsum_le_R X _ n

end Sheffield.Proved.VC

namespace Sheffield.Proved
open Sheffield Sheffield.Proved.VC

/-- **V5, part (b)** (e.disbound and e.varwithpast, l.394-396, in the form used at l.401). If
`E[|𝒟(-n,-1)| 1_{J>n}] → 0`, then `E[𝒟(0) 𝒟(-n,-1)] → -χp/2`. -/
theorem _root_.Sheffield.tendsto_integral_disc_mul_disSeg (p : unitInterval)
    (h : Tendsto (tailD p) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ X, ((Y X 0).disc : ℝ) * (disSeg X (-(n : ℤ)) (-1) : ℝ) ∂(mu p))
      atTop (𝓝 (-(chi p * p / 2))) := by
  classical
  have hDJi := (integral_disSeg_J p).1
  set A : ℕ → ℝ := fun n => ∫ X, (if Jtime X ≤ n then
    ((Y X 0).disc : ℝ) * (disSeg X (-(Jtime X : ℤ)) (-1) : ℝ) else 0) ∂(mu p) with hAdef
  set B : ℕ → ℝ := fun n => ∫ X, (if n < Jtime X then
    ((Y X 0).disc : ℝ) * (disSeg X (-(n : ℤ)) (-1) : ℝ) else 0) ∂(mu p) with hBdef
  have hd0DJ : Measurable fun X =>
      ((Y X 0).disc : ℝ) * (disSeg X (-(Jtime X : ℤ)) (-1) : ℝ) := measurable_d0.mul measurable_DJ
  have hbd0 : ∀ X, ‖((Y X 0).disc : ℝ) * (disSeg X (-(Jtime X : ℤ)) (-1) : ℝ)‖ ≤
      |(disSeg X (-(Jtime X : ℤ)) (-1) : ℝ)| := by
    intro X
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_disc_le_R _)
  have hsetle : ∀ n : ℕ, MeasurableSet {X : Seq | Jtime X ≤ n} :=
    fun n => Var.measurable_Jtime measurableSet_Iic
  have hsetlt : ∀ n : ℕ, MeasurableSet {X : Seq | n < Jtime X} :=
    fun n => Var.measurable_Jtime measurableSet_Ioi
  -- the first term
  have hA : Tendsto A atTop
      (𝓝 (∫ X, ((Y X 0).disc : ℝ) * (disSeg X (-(Jtime X : ℤ)) (-1) : ℝ) ∂(mu p))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun X => |(disSeg X (-(Jtime X : ℤ)) (-1) : ℝ)|)
      (fun n => (Measurable.ite (hsetle n) hd0DJ measurable_const).aestronglyMeasurable)
      hDJi.abs (fun n => Eventually.of_forall fun X => ?_) (Eventually.of_forall fun X => ?_)
    · split_ifs
      · exact hbd0 X
      · simp
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (Jtime X)] with n hn
      rw [if_pos hn]
  -- the last term
  have hB : Tendsto B atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) h
    simp only [hBdef]
    refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun X => ?_)
    · refine Integrable.of_bound (Measurable.ite (hsetlt n) (measurable_Dn n).abs
        measurable_const).aestronglyMeasurable n ?_
      filter_upwards [ae_abs_Dn_le p n] with X hX
      split_ifs
      · rw [Real.norm_eq_abs, abs_abs]; exact hX
      · simp
    · split_ifs
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_disc_le_R _)
      · simp
  -- the decomposition
  have hsplit : ∀ n : ℕ, ∫ X, ((Y X 0).disc : ℝ) * (disSeg X (-(n : ℤ)) (-1) : ℝ) ∂(mu p) =
      A n + B n := by
    intro n
    have hae : (fun X => ((Y X 0).disc : ℝ) * (disSeg X (-(n : ℤ)) (-1) : ℝ)) =ᵐ[mu p]
        fun X => ((if Jtime X ≤ n then
          ((Y X 0).disc : ℝ) * (disSeg X (-(Jtime X : ℤ)) (-1) : ℝ) else 0) +
          (Phi n X : ℝ)) + (if n < Jtime X then
          ((Y X 0).disc : ℝ) * (disSeg X (-(n : ℤ)) (-1) : ℝ) else 0) := by
      filter_upwards [ae_NF p] with X hX
      unfold Phi
      by_cases hJ : Jtime X ≤ n
      · rw [if_pos hJ, if_pos hJ, if_neg (by omega), disSeg_past_eq_dsum hX,
          disSeg_past_eq_dsum hX]
        have e := dsum_split X (-(n : ℤ)) (n - Jtime X) (Jtime X)
        rw [Nat.sub_add_cancel hJ, show -(n : ℤ) + ((n - Jtime X : ℕ) : ℤ) = -(Jtime X : ℤ) by
          omega] at e
        rw [e]
        push_cast
        ring
      · rw [if_neg hJ, if_neg hJ, if_pos (by omega)]
        simp
    have i1 : Integrable (fun X => if Jtime X ≤ n then
        ((Y X 0).disc : ℝ) * (disSeg X (-(Jtime X : ℤ)) (-1) : ℝ) else 0) (mu p) := by
      refine hDJi.abs.mono' (Measurable.ite (hsetle n) hd0DJ
        measurable_const).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
      split_ifs
      · exact hbd0 X
      · simp
    have i2 : Integrable (fun X => (Phi n X : ℝ)) (mu p) :=
      Integrable.of_bound ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
        (measurable_Phi n)).aestronglyMeasurable n
        (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact abs_Phi_le n X)
    have i3 : Integrable (fun X => if n < Jtime X then
        ((Y X 0).disc : ℝ) * (disSeg X (-(n : ℤ)) (-1) : ℝ) else 0) (mu p) := by
      refine Integrable.of_bound (Measurable.ite (hsetlt n) (measurable_d0.mul (measurable_Dn n))
        measurable_const).aestronglyMeasurable n ?_
      filter_upwards [ae_abs_Dn_le p n] with X hX
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_disc_le_R _)).trans hX
      · simp
    rw [integral_congr_ae hae]
    have e1 := integral_add (i1.add i2) i3
    have e2 := integral_add i1 i2
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2, integral_Phi, add_zero]
  have := hA.add hB
  rw [add_zero, integral_disc_mul_disSeg_J] at this
  exact this.congr fun n => (hsplit n).symm

end Sheffield.Proved

/-! ## V6: the variance of `𝒟_n` -/

namespace Sheffield.Proved.VC
open Sheffield Sheffield.Proved

/-- `c_m = E[d(0) 𝒟(-m,-1)]`. -/
def cc (p : unitInterval) (m : ℕ) : ℝ :=
  ∫ X, ((Y X 0).disc : ℝ) * (disSeg X (-(m : ℤ)) (-1) : ℝ) ∂(mu p)

lemma Dwalk_eq_dsum (X : Seq) (n : ℕ) : Dwalk X n = dsum X 1 n := by
  unfold Dwalk walk
  rw [if_pos (by positivity)]
  have := sum_Ioc_eq (fun k => (Y X k).disc) 0 n
  simp only [zero_add] at this
  rw [this, list_sum_range]
  rfl

lemma dsum_swap (X : Seq) (a : ℤ) (m : ℕ) : dsum (swapSeq X) a m = -dsum X a m := by
  unfold dsum
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Var.Y_swap, Var.disc_swap]

lemma dsum_shiftBy (i : ℤ) (X : Seq) (a : ℤ) (m : ℕ) :
    dsum (shiftBy i X) a m = dsum X (a + i) m := by
  unfold dsum
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Y_shiftBy]
  congr 2
  ring

lemma measurable_dsumR (a : ℤ) (m : ℕ) : Measurable fun X => (dsum X a m : ℝ) :=
  (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_dsum a m)

lemma measurable_dR (k : ℤ) : Measurable fun X : Seq => ((Y X k).disc : ℝ) :=
  (measurable_of_countable (fun s : Sym => (s.disc : ℝ))).comp (Var.measurable_Y k)

lemma intB (p : unitInterval) {G : Seq → ℝ} (hG : Measurable G) (C : ℝ) (h : ∀ X, |G X| ≤ C) :
    Integrable G (mu p) :=
  Integrable.of_bound hG.aestronglyMeasurable C
    (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact h X)

lemma integral_dsum (p : unitInterval) (a : ℤ) (n : ℕ) : ∫ X, (dsum X a n : ℝ) ∂(mu p) = 0 := by
  have := (Var.mp_swap p).integral_comp Var.measurableEmbedding_swap (fun X => (dsum X a n : ℝ))
  simp only [dsum_swap, Int.cast_neg, integral_neg] at this
  linarith

lemma integral_dsq (p : unitInterval) (k : ℤ) : ∫ X, ((Y X k).disc : ℝ) ^ 2 ∂(mu p) = 1 := by
  have : (fun X => ((Y X k).disc : ℝ) ^ 2) =ᵐ[mu p] fun _ => (1 : ℝ) := by
    filter_upwards [ae_NF p] with X hX
    have := hX k
    rcases hy : Y X k with (_ | _) | (_ | _) | _ <;> rw [hy] at this <;>
      simp_all [Sym.disc]
  rw [integral_congr_ae this]
  simp

lemma integral_cross (p : unitInterval) (m : ℕ) :
    ∫ X, ((Y X (1 + m)).disc : ℝ) * (dsum X 1 m : ℝ) ∂(mu p) = cc p m := by
  have hG : Measurable fun X => ((Y X 0).disc : ℝ) * (dsum X (-(m : ℤ)) m : ℝ) :=
    (measurable_dR 0).mul (measurable_dsumR _ _)
  have h1 := integral_comp_mp (mp_shiftBy p ((m : ℤ) + 1)) hG.aestronglyMeasurable
  simp only [Y_shiftBy, dsum_shiftBy, show (0 : ℤ) + ((m : ℤ) + 1) = 1 + m by ring,
    show -(m : ℤ) + ((m : ℤ) + 1) = 1 by ring] at h1
  rw [h1]
  unfold cc
  refine integral_congr_ae ?_
  filter_upwards [ae_NF p] with X hX
  rw [disSeg_past_eq_dsum hX]

lemma integral_sq_dsum (p : unitInterval) (n : ℕ) :
    ∫ X, (dsum X 1 n : ℝ) ^ 2 ∂(mu p) = n + 2 * ∑ m ∈ Finset.range n, cc p m := by
  induction n with
  | zero => simp [dsum]
  | succ m ih =>
    have e : ∀ X, (dsum X 1 (m + 1) : ℝ) ^ 2 = ((dsum X 1 m : ℝ) ^ 2 +
        2 * (((Y X (1 + m)).disc : ℝ) * (dsum X 1 m : ℝ))) + ((Y X (1 + m)).disc : ℝ) ^ 2 := by
      intro X
      unfold dsum
      rw [Finset.sum_range_succ]
      push_cast
      ring
    simp_rw [e]
    have hS := abs_dsum_le_R
    have hd := fun X => abs_disc_le_R (Y X (1 + m))
    have i1 : Integrable (fun X => (dsum X 1 m : ℝ) ^ 2) (mu p) :=
      intB p ((measurable_dsumR 1 m).pow_const 2) ((m : ℝ) ^ 2) fun X => by
        rw [abs_pow]
        have := hS X 1 m
        nlinarith [abs_nonneg (dsum X 1 m : ℝ)]
    have i2 : Integrable (fun X => 2 * (((Y X (1 + m)).disc : ℝ) * (dsum X 1 m : ℝ))) (mu p) :=
      intB p (((measurable_dR _).mul (measurable_dsumR 1 m)).const_mul 2) (2 * m) fun X => by
        rw [abs_mul, abs_mul, abs_two]
        have := hS X 1 m
        have := hd X
        nlinarith [abs_nonneg (dsum X 1 m : ℝ), abs_nonneg ((Y X (1 + m)).disc : ℝ)]
    have i3 : Integrable (fun X => ((Y X (1 + m)).disc : ℝ) ^ 2) (mu p) :=
      intB p ((measurable_dR _).pow_const 2) 1 fun X => by
        rw [abs_pow]
        have := hd X
        nlinarith [abs_nonneg ((Y X (1 + m)).disc : ℝ)]
    have e1 := integral_add (i1.add i2) i3
    have e2 := integral_add i1 i2
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2, ih, integral_const_mul, integral_cross,
      integral_dsq, Finset.sum_range_succ]
    push_cast
    ring

lemma varD_eq (p : unitInterval) (n : ℕ) :
    varD p n = n + 2 * ∑ m ∈ Finset.range n, cc p m := by
  have hD : (fun X => (Dwalk X n : ℝ)) = fun X => (dsum X 1 n : ℝ) := by
    funext X; rw [Dwalk_eq_dsum]
  unfold varD
  rw [show ((n : ℕ) : ℤ) = (n : ℤ) from rfl, hD]
  have hm : MemLp (fun X => (dsum X 1 n : ℝ)) 2 (mu p) :=
    MemLp.of_bound (measurable_dsumR 1 n).aestronglyMeasurable n
      (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact abs_dsum_le_R X 1 n)
  rw [variance_eq_sub hm, integral_dsum]
  simp only [Pi.pow_apply]
  rw [integral_sq_dsum]
  ring

end Sheffield.Proved.VC

namespace Sheffield.Proved
open Sheffield Sheffield.Proved.VC

/-- **V6, part (a)** (e.varwithpast2, l.405): if `E[|𝒟(-n,-1)| 1_{J>n}] → 0`, then
`Var[𝒟_n] = n - χpn + o(n)`. -/
theorem _root_.Sheffield.var_of_tailD (p : unitInterval) (h : Tendsto (tailD p) atTop (𝓝 0)) :
    (fun n : ℕ => varD p n - (n - chi p * p * n)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hc : Tendsto (cc p) atTop (𝓝 (-(chi p * p / 2))) := tendsto_integral_disc_mul_disSeg p h
  have hu : Tendsto (fun m => cc p m - -(chi p * p / 2)) atTop (𝓝 0) := by
    have := hc.sub_const (-(chi p * p / 2)); rwa [sub_self] at this
  have hces := hu.cesaro
  have hf : ∀ n : ℕ, varD p n - (n - chi p * p * n) =
      2 * ∑ m ∈ Finset.range n, (cc p m - -(chi p * p / 2)) := by
    intro n
    rw [varD_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [isLittleO_iff_tendsto]
  · have : (fun n : ℕ => (varD p n - (n - chi p * p * n)) / n) =
        fun n : ℕ => 2 * ((n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, (cc p m - -(chi p * p / 2))) := by
      funext n; rw [hf, div_eq_mul_inv]; ring
    rw [this]
    simpa using hces.const_mul 2
  · intro n hn
    have : n = 0 := by exact_mod_cast hn
    subst this
    rw [hf]; simp

/-- **V6, part (b)** (e.p12, l.400): `χ = 2` implies `p ≤ 1/2` and `Var[𝒟_n] = (1-2p)n + o(n)`. -/
theorem _root_.Sheffield.p12 (p : unitInterval) (h : chi p = 2) :
    (p : ℝ) ≤ 1 / 2 ∧
      (fun n : ℕ => varD p n - (1 - 2 * p) * n) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hv := var_of_tailD p (tailD_tendsto_of_chi_eq_two p h)
  have hv' : (fun n : ℕ => varD p n - (1 - 2 * p) * n) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
    refine hv.congr_left fun n => ?_
    rw [h]; ring
  refine ⟨?_, hv'⟩
  have ht := hv'.tendsto_div_nhds_zero
  have ht2 : Tendsto (fun n : ℕ => varD p n / n) atTop (𝓝 (1 - 2 * p)) := by
    have := ht.add_const (1 - 2 * (p : ℝ))
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
    ring
  have h0 : 0 ≤ 1 - 2 * (p : ℝ) :=
    ge_of_tendsto' ht2 fun n => div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _)
  linarith

/-- **V6, part (c)** (e.chivalue, l.406): `Var[𝒟_n] = o(n)` and `E[|𝒟(-n,-1)| 1_{J>n}] → 0`
together imply `1 - χp = 0`, hence `χ = 1/p` and `p ≥ 1/2`. -/
theorem _root_.Sheffield.chivalue (p : unitInterval)
    (hvar : (fun n : ℕ => varD p n) =o[atTop] (fun n : ℕ => (n : ℝ)))
    (htail : Tendsto (tailD p) atTop (𝓝 0)) :
    chi p * p = 1 ∧ chi p = 1 / p ∧ 1 / 2 ≤ (p : ℝ) := by
  have h1 := hvar.sub (var_of_tailD p htail)
  have ht := h1.tendsto_div_nhds_zero
  have ht2 : Tendsto (fun n : ℕ => (varD p n - (varD p n - (n - chi p * p * n))) / n) atTop
      (𝓝 (1 - chi p * p)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
    ring
  have hcp : chi p * p = 1 := by
    have := tendsto_nhds_unique ht2 ht
    linarith
  have hp0 : (p : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hcp; exact zero_ne_one hcp
  refine ⟨hcp, ?_, ?_⟩
  · field_simp; exact hcp
  · have h2 := (chi_mem_Icc p).2.2
    have h3 : (0 : ℝ) ≤ p := p.2.1
    nlinarith

end Sheffield.Proved
