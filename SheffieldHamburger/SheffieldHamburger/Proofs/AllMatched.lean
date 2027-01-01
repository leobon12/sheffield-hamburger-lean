/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Proofs.Variance

/-!
# P2 (`p.allmatched`): every symbol is matched, `μ`-a.s.

Proof of `allmatched` (P2).

## On-paper argument (a variant of the paper's, l.279-289)

We avoid the 0-1 law for shift-invariant events and use only Kolmogorov's 0-1 law.

Forward part (burgers). For a burger type `b` and a start `a ∈ ℤ` let
`Qf b a := sup_k #{orders of X(a, a+k-1) that can be filled by b} < ∞`.
* (`Qf_iff`) `Qf b a ↔ Qf b a'` for all `a, a'`: prepending one symbol to a word changes the
  number of `b`-fillable orders of its reduction by at most one (`reduce (x :: w) =
  stepLeft x (reduce w)`).  Hence `Qf b 1` only depends on `X(n), X(n+1), …` for every `n`,
  i.e. it is a tail event of the independent sequence `(X(n))_{n ∈ ℕ}`, so `μ(Qf b 1) ∈ {0,1}`.
* (`Qf_swap`) `Qf H a X ↔ Qf C a (swap X)`, so `μ(Qf H 1) = μ(Qf C 1)`.
* Every order can be filled by `C` or by `H`, so on `Qf C 1 ∩ Qf H 1` the number of orders in
  `X(1,k)` is bounded, so the forward walk `\cou(X(1..k)) = #burgers - #orders` is bounded
  below. This is a null event (recurrence; see below). So `μ(Qf C 1) = μ(Qf H 1) = 0`.
* (`good_of_unmatched`) If `X(m) = b` has no match, then by `isMatch_iff_bo` no order of
  `X(m+1, m+k)` can be filled by `b`, for every `k` (induction on `k` via `lemC`).
  So `Qf b (m+1)`, hence `Qf b 1`.

Backward part (orders). Symmetrically, with
`Rb b a := sup_k #{burgers of type b in X(a-k, a-1)} < ∞`:
* `Rb b a ↔ Rb b a'` (appending a symbol changes the burger count by at most one), so
  `Rb b 0` is a tail event of `(X(-n))_{n ∈ ℕ}`, `μ(Rb C 0) = μ(Rb H 0) ∈ {0,1}`, and
  `Rb C 0 ∩ Rb H 0` forces the backward walk `S_n = \cou(X(-n,-1))` to be bounded above.
* If the order `o = X(n)` has no match, then no burger of `X(n-j, n-1)` can fill `o`, for all
  `j` (induction on `j` via `stepLeft` and `isMatch_iff_bo`). So `Rb c 0` for some `c`.

Recurrence: a gambler's ruin bound for the walk `S` stopped on leaving `(-N, L)` (a two-sided
version of the argument of `Variance.lean`) gives `P(S never reaches L) ≤ L/(N+L) → 0` and
`P(S never reaches -N) ≤ N/(N+L) → 0`. The forward walk is the backward walk of the reflected
sequence `z ↦ X(-z)`, which has law `μ`.

Finally (`phi_of_isMatch`): matches are unique in both directions (`isMatch_unique`,
`isMatch_inj`), so if `IsMatch X m n` then `phi X m = some n` and `phi X n = some m`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield.Proved.AM
open Sheffield Sheffield.Proved Sheffield.Proved.Var

/-! ## Deterministic part: counts and shifts -/

/-- Number of orders of `r` that can be filled by a burger of type `b`. -/
def fcnt (b : Burger) (r : Reduced) : ℕ := r.orders.countP (fun d => d.fills b)

/-- Number of burgers of type `b` in `r`. -/
def bcnt (b : Burger) (r : Reduced) : ℕ := r.burgers.countP (fun y => y == b)

lemma countP_remove {α : Type*} (P : α → Bool) (l1 l2 : List α) (x : α) :
    (l1 ++ l2).countP P ≤ (l1 ++ x :: l2).countP P ∧
      (l1 ++ x :: l2).countP P ≤ (l1 ++ l2).countP P + 1 := by
  simp only [List.countP_append, List.countP_cons]
  split <;> omega

lemma fcnt_cons (b : Burger) (x : Sym) (w : List Sym) :
    fcnt b (reduce w) ≤ fcnt b (reduce (x :: w)) + 1 ∧
      fcnt b (reduce (x :: w)) ≤ fcnt b (reduce w) + 1 := by
  rw [← stepLeft_reduce]
  generalize reduce w = r
  obtain ⟨os, bs⟩ := r
  cases x with
  | burger y =>
    rcases hx : extractFirst (fun o : Demand => o.fills y) os with _ | ⟨o, os'⟩
    · simp only [Reduced.stepLeft, hx, fcnt]; omega
    · obtain ⟨l1, l2, rfl, rfl, -, -⟩ := extractFirst_spec _ _ _ _ hx
      simp only [Reduced.stepLeft, hx, fcnt]
      have := countP_remove (fun d : Demand => d.fills b) l1 l2 o
      omega
  | order c =>
    simp only [Reduced.stepLeft, fcnt, List.countP_cons]
    split <;> omega
  | flex =>
    simp only [Reduced.stepLeft, fcnt, List.countP_cons]
    split <;> omega

lemma bcnt_step (b : Burger) (r : Reduced) (x : Sym) :
    bcnt b r ≤ bcnt b (r.step x) + 1 ∧ bcnt b (r.step x) ≤ bcnt b r + 1 := by
  have key : ∀ o : Demand, bcnt b r ≤ bcnt b (r.fill o) + 1 ∧
      bcnt b (r.fill o) ≤ bcnt b r + 1 := by
    intro o
    rcases fill_cases r o with ⟨h1, -⟩ | ⟨y, l1, l2, hb, h1, -, -⟩
    · rw [h1]; simp only [bcnt]; omega
    · rw [h1]; simp only [bcnt, hb]
      have := countP_remove (fun y : Burger => y == b) l1 l2 y
      omega
  cases x with
  | burger y =>
    simp only [Reduced.step, bcnt, List.countP_append, List.countP_cons, List.countP_nil]
    split <;> omega
  | order c => exact key (.ord c)
  | flex => exact key .flex

/-- Forward boundedness of the `b`-fillable orders, started at `a`. -/
def Qf (b : Burger) (a : ℤ) (X : Seq) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, fcnt b (reduce (segN X a k)) ≤ B

/-- Backward boundedness of the `b`-burgers, ending at `a - 1`. -/
def Rb (b : Burger) (a : ℤ) (X : Seq) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, bcnt b (reduce (segN X (a - k) k)) ≤ B

lemma Qf_succ (b : Burger) (a : ℤ) (X : Seq) : Qf b a X ↔ Qf b (a + 1) X := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B + 1, fun k => ?_⟩
    have h1 := (fcnt_cons b (X a) (segN X (a + 1) k)).1
    have h2 := hB (k + 1)
    rw [segN_succ_left] at h2
    omega
  · rintro ⟨B, hB⟩
    refine ⟨B + 1, fun k => ?_⟩
    rcases k with _ | k
    · simp [segN, fcnt, reduce, Reduced.empty]
    · rw [segN_succ_left]
      have h1 := (fcnt_cons b (X a) (segN X (a + 1) k)).2
      have h2 := hB k
      omega

lemma Qf_iff (b : Burger) (X : Seq) (a : ℤ) : Qf b a X ↔ Qf b 0 X := by
  induction a using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [← Qf_succ]; exact ih
  | pred i ih =>
    rw [← ih, Qf_succ]
    simp

lemma segN_back (X : Seq) (a : ℤ) (k : ℕ) :
    segN X (a - ((k + 1 : ℕ) : ℤ)) (k + 1) = segN X (a - 1 - k) k ++ [X (a - 1)] := by
  rw [segN_succ_right]
  have e1 : a - ((k + 1 : ℕ) : ℤ) = a - 1 - k := by push_cast; ring
  have e2 : a - 1 - (k : ℤ) + (k : ℤ) = a - 1 := by ring
  rw [e1, e2]

lemma Rb_pred (b : Burger) (a : ℤ) (X : Seq) : Rb b a X ↔ Rb b (a - 1) X := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B + 1, fun k => ?_⟩
    have h1 := (bcnt_step b (reduce (segN X (a - 1 - k) k)) (X (a - 1))).1
    have h2 := hB (k + 1)
    rw [segN_back, reduce_snoc] at h2
    omega
  · rintro ⟨B, hB⟩
    refine ⟨B + 1, fun k => ?_⟩
    rcases k with _ | k
    · simp [segN, bcnt, reduce, Reduced.empty]
    · rw [segN_back, reduce_snoc]
      have h1 := (bcnt_step b (reduce (segN X (a - 1 - k) k)) (X (a - 1))).2
      have h2 := hB k
      omega

lemma Rb_iff (b : Burger) (X : Seq) (a : ℤ) : Rb b a X ↔ Rb b 0 X := by
  induction a using Int.induction_on with
  | zero => rfl
  | succ i ih =>
    rw [← ih, Rb_pred]
    simp
  | pred i ih =>
    rw [← ih, Rb_pred b (-(i : ℤ))]

/-! ## Unmatched symbols give bounded counts -/

lemma good_of_unmatched (X : Seq) (m : ℤ) (b : Burger) (hb : X m = .burger b)
    (hu : ¬ ∃ n, IsMatch X m n) :
    ∀ k, ∀ d ∈ (rr X (m + 1) k).orders, d.fills b = false := by
  intro k
  induction k with
  | zero => exact good_zero X (m + 1) b
  | succ k ih =>
    by_contra hng
    obtain ⟨o, ho, hfb, -, hy⟩ :=
      lemC b (rr X (m + 1) k) (X (m + 1 + k)) ih (by rw [← rr_succ]; exact hng)
    apply hu
    refine ⟨m + ((k : ℤ) + 1), (isMatch_iff_bo X m k).2 ⟨b, o, hb, ?_, hfb, ?_, ?_⟩⟩
    · rw [show m + ((k : ℤ) + 1) = m + 1 + k by ring]; exact ho
    · rw [window_succ']; exact ih
    · rw [window_succ']; exact hy

lemma Qf_of_unmatched (X : Seq) (m : ℤ) (b : Burger) (hb : X m = .burger b)
    (hu : ¬ ∃ n, IsMatch X m n) : Qf b 1 X := by
  rw [Qf_iff, ← Qf_iff b X (m + 1)]
  refine ⟨0, fun k => ?_⟩
  have := good_of_unmatched X m b hb hu k
  simp only [fcnt, Nat.le_zero, List.countP_eq_zero]
  intro d hd
  have := this d hd
  simp [this]

lemma bgood_of_unmatched (X : Seq) (n : ℤ) (o : Demand) (ho : X n = o.toSym)
    (hu : ¬ ∃ m, IsMatch X m n) :
    ∀ j : ℕ, ∀ y ∈ (reduce (segN X (n - j) j)).burgers, o.fills y = false := by
  intro j
  induction j with
  | zero => simp [segN, reduce, Reduced.empty]
  | succ j ih =>
    set m : ℤ := n - ((j + 1 : ℕ) : ℤ) with hm
    have e1 : m + 1 = n - j := by rw [hm]; push_cast; ring
    rw [segN_succ_left, e1, ← stepLeft_reduce]
    set r := reduce (segN X (n - j) j) with hr
    rcases hXm : X m with y' | c | _
    · rcases hx : extractFirst (fun o : Demand => o.fills y') r.orders with _ | ⟨d, os'⟩
      · simp only [Reduced.stepLeft, hx]
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · by_contra hf
          simp only [Bool.not_eq_false] at hf
          apply hu
          refine ⟨m, ?_⟩
          have e2 : m + ((j : ℤ) + 1) = n := by rw [hm]; push_cast; ring
          rw [← e2]
          refine (isMatch_iff_bo X m j).2 ⟨y, o, hXm, by rw [e2]; exact ho, hf, ?_, ?_⟩
          · rw [window_succ', rr, e1]
            exact extractFirst_none _ _ hx
          · rw [window_succ', rr, e1]
            exact ih
        · exact ih y hy
      · simp only [Reduced.stepLeft, hx]
        exact ih
    · simp only [Reduced.stepLeft]; exact ih
    · simp only [Reduced.stepLeft]; exact ih

lemma Rb_of_unmatched (X : Seq) (n : ℤ) (o : Demand) (ho : X n = o.toSym)
    (hu : ¬ ∃ m, IsMatch X m n) (c : Burger) (hc : o.fills c = true) : Rb c 0 X := by
  rw [← Rb_iff c X n]
  refine ⟨0, fun k => ?_⟩
  have := bgood_of_unmatched X n o ho hu k
  simp only [bcnt, Nat.le_zero, List.countP_eq_zero]
  intro y hy hyc
  have h := this y hy
  simp only [beq_iff_eq] at hyc
  subst hyc
  rw [hc] at h
  exact absurd h (by simp)

/-! ## Swap symmetry and walk bounds -/

lemma segN_swap (X : Seq) (a : ℤ) (k : ℕ) :
    segN (swapSeq X) a k = (segN X a k).map Sym.swap := by
  simp only [segN, List.map_map]; rfl

lemma fcnt_swapR (r : Reduced) : fcnt .C (swapR r) = fcnt .H r := by
  simp only [fcnt, swapR, List.countP_map]
  congr 1
  funext d
  rcases d with c | _ <;> (try cases c) <;> rfl

lemma bcnt_swapR (r : Reduced) : bcnt .C (swapR r) = bcnt .H r := by
  simp only [bcnt, swapR, List.countP_map]
  congr 1
  funext y
  cases y <;> rfl

lemma Qf_swap (a : ℤ) (X : Seq) : Qf .H a X ↔ Qf .C a (swapSeq X) := by
  simp only [Qf, segN_swap, reduce_swap, fcnt_swapR]

lemma Rb_swap (a : ℤ) (X : Seq) : Rb .H a X ↔ Rb .C a (swapSeq X) := by
  simp only [Rb, segN_swap, reduce_swap, bcnt_swapR]

lemma len_le_fcnt (l : List Demand) :
    l.length ≤ l.countP (fun d => d.fills .C) + l.countP (fun d => d.fills .H) := by
  induction l with
  | nil => simp
  | cons d l ih =>
    have hd : 1 ≤ (if d.fills .C = true then 1 else 0) + (if d.fills .H = true then 1 else 0) := by
      rcases d with c | _ <;> (try cases c) <;> decide
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    omega

lemma len_eq_bcnt (l : List Burger) :
    l.length = l.countP (fun y => y == .C) + l.countP (fun y => y == .H) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    cases y <;> simp [List.countP_cons] <;> omega

/-- The reflected sequence `z ↦ X(-z)`. -/
def refl (X : Seq) : Seq := fun z => X (-z)

lemma Sw_refl (X : Seq) (k : ℕ) : Sw k (refl X) = cntW (segN X 1 k) := by
  induction k with
  | zero => simp [Sw_zero, segN, cntW]
  | succ k ih =>
    rw [Sw_succ, ih, segN_succ_right]
    simp only [cntW, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, xi, refl, neg_neg]
    rw [add_comm (1 : ℤ) (k : ℤ)]

lemma fwd_bdd {X : Seq} (hC : Qf .C 1 X) (hH : Qf .H 1 X) :
    ∃ B : ℕ, ∀ k, -(B : ℤ) ≤ cntW (segN X 1 k) := by
  obtain ⟨B1, h1⟩ := hC
  obtain ⟨B2, h2⟩ := hH
  refine ⟨B1 + B2, fun k => ?_⟩
  rw [← cntW_reduce, cnt_toWord]
  have := len_le_fcnt (reduce (segN X 1 k)).orders
  have a := h1 k
  have b := h2 k
  simp only [fcnt] at a b
  push_cast
  omega

lemma bwd_bdd {X : Seq} (hC : Rb .C 0 X) (hH : Rb .H 0 X) :
    ∃ B : ℕ, ∀ k, Sw k X ≤ B := by
  obtain ⟨B1, h1⟩ := hC
  obtain ⟨B2, h2⟩ := hH
  refine ⟨B1 + B2, fun k => ?_⟩
  rw [Sw_eq_reduce]
  have e : segP k X = segN X (0 - k) k := by simp [segP]
  rw [e]
  have := len_eq_bcnt (reduce (segN X (0 - k) k)).burgers
  have a := h1 k
  have b := h2 k
  simp only [bcnt] at a b
  push_cast
  omega

/-! ## Measurability and the 0-1 law -/

lemma ms_bdd_of {m : MeasurableSpace Seq} (f : ℕ → ℕ → List Sym → Prop) (start : ℕ → ℤ)
    (hc : ∀ k i : ℕ, i < k → Measurable[m] (fun X : Seq => X (start k + i))) :
    MeasurableSet[m] {X : Seq | ∃ B : ℕ, ∀ k, f B k (segN X (start k) k)} := by
  have e : {X : Seq | ∃ B : ℕ, ∀ k, f B k (segN X (start k) k)} =
      ⋃ B, ⋂ k, {X | f B k (segN X (start k) k)} := by ext; simp
  rw [e]
  refine MeasurableSet.iUnion fun B => MeasurableSet.iInter fun k => ?_
  obtain ⟨φ, hφ⟩ := segN_factor id (start k) k
  have hV : Measurable[m] fun X : Seq => (fun i : Fin k => X (start k + ((i : ℕ) : ℤ))) :=
    measurable_pi_iff.2 (fun i => hc k i i.2)
  have e2 : {X | f B k (segN X (start k) k)} =
      (fun X : Seq => (fun i : Fin k => X (start k + ((i : ℕ) : ℤ)))) ⁻¹' {v | f B k (φ v)} := by
    ext X
    have := hφ X
    simp only [id] at this
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, this]
  rw [e2]
  exact hV (Set.to_countable _).measurableSet

lemma ms_bdd (f : ℕ → ℕ → List Sym → Prop) (start : ℕ → ℤ) :
    MeasurableSet {X : Seq | ∃ B : ℕ, ∀ k, f B k (segN X (start k) k)} :=
  ms_bdd_of f start (fun _ _ _ => measurable_pi_apply _)

lemma ms_Qf (b : Burger) (a : ℤ) : MeasurableSet {X : Seq | Qf b a X} :=
  ms_bdd (fun B _ w => fcnt b (reduce w) ≤ B) (fun _ => a)

lemma ms_Rb (b : Burger) (a : ℤ) : MeasurableSet {X : Seq | Rb b a X} :=
  ms_bdd (fun B _ w => bcnt b (reduce w) ≤ B) (fun k => a - k)

/-- `σ(X(g i))`. -/
def sG (g : ℕ → ℤ) (i : ℕ) : MeasurableSpace Seq :=
  MeasurableSpace.comap (fun X : Seq => X (g i)) inferInstance

lemma meas_coord_sup (g : ℕ → ℤ) (n j : ℕ) (hj : n ≤ j) :
    Measurable[⨆ i ≥ n, sG g i] (fun X : Seq => X (g j)) :=
  Measurable.mono (comap_measurable (fun X : Seq => X (g j)))
    (le_iSup₂_of_le (f := fun i (_ : i ≥ n) => sG g i) j hj le_rfl) le_rfl

lemma zero_one (p : unitInterval) (g : ℕ → ℤ) (hg : Function.Injective g) {t : Set Seq}
    (ht : ∀ n, MeasurableSet[⨆ i ≥ n, sG g i] t) : mu p t = 0 ∨ mu p t = 1 := by
  have hi : iIndepFun (fun (i : ℤ) (X : Seq) => X i) (mu p) := by
    unfold mu
    exact iIndepFun_infinitePi (P := fun _ : ℤ => symLaw p) (X := fun _ => id)
      (fun _ => measurable_id)
  have hind : iIndep (fun i => sG g i) (mu p) := Kernel.iIndepFun.precomp hg hi
  refine measure_zero_or_one_of_measurableSet_limsup_atTop
    (fun n => (measurable_pi_apply (g n)).comap_le) hind ?_
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  exact MeasurableSpace.measurableSet_iInf.2 ht

lemma zero_one_Qf (p : unitInterval) : mu p {X | Qf .C 1 X} = 0 ∨ mu p {X | Qf .C 1 X} = 1 := by
  refine zero_one p (fun i : ℕ => (i : ℤ)) Nat.cast_injective (fun n => ?_)
  have e : {X : Seq | Qf .C 1 X} =
      {X | ∃ B : ℕ, ∀ k, fcnt .C (reduce (segN X ((fun _ : ℕ => (n : ℤ)) k) k)) ≤ B} := by
    ext X
    simp only [Set.mem_ofPred_eq]
    rw [Qf_iff, ← Qf_iff _ X n]
    rfl
  rw [e]
  refine ms_bdd_of (fun B _ w => fcnt .C (reduce w) ≤ B) (fun _ => (n : ℤ)) (fun k i hi => ?_)
  have := meas_coord_sup (fun i : ℕ => (i : ℤ)) n (n + i) (by omega)
  simpa using this

lemma zero_one_Rb (p : unitInterval) : mu p {X | Rb .C 0 X} = 0 ∨ mu p {X | Rb .C 0 X} = 1 := by
  refine zero_one p (fun i : ℕ => -(i : ℤ)) (fun a b h => by simpa using h) (fun n => ?_)
  have e : {X : Seq | Rb .C 0 X} =
      {X | ∃ B : ℕ, ∀ k, bcnt .C (reduce (segN X ((fun k : ℕ => -(n : ℤ) - k) k) k)) ≤ B} := by
    ext X
    simp only [Set.mem_ofPred_eq]
    rw [← Rb_iff _ X (-(n : ℤ))]
    rfl
  rw [e]
  refine ms_bdd_of (fun B _ w => bcnt .C (reduce w) ≤ B) (fun k => -(n : ℤ) - k)
    (fun k i hi => ?_)
  have := meas_coord_sup (fun i : ℕ => -(i : ℤ)) n (n + k - i) (by omega)
  have e : -(n : ℤ) - (k : ℤ) + (i : ℤ) = -(((n + k - i : ℕ)) : ℤ) := by omega
  beta_reduce
  rw [e]
  exact this

lemma ae_not_of {μ : Measure Seq} [IsProbabilityMeasure μ] {A B : Set Seq}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (h01 : μ A = 0 ∨ μ A = 1) (heq : μ B = μ A)
    (hAB : ∀ᵐ X ∂μ, ¬ (X ∈ A ∧ X ∈ B)) : ∀ᵐ X ∂μ, X ∉ A ∧ X ∉ B := by
  rcases h01 with h0 | h1
  · have h1 : ∀ᵐ X ∂μ, X ∉ A := ae_iff.2 (by simpa using h0)
    have h2 : ∀ᵐ X ∂μ, X ∉ B := ae_iff.2 (by simpa [heq] using h0)
    filter_upwards [h1, h2] with X a b using ⟨a, b⟩
  · have h1' : ∀ᵐ X ∂μ, X ∈ A :=
      (ae_mem_iff_measure_eq hA.nullMeasurableSet).2 (by rw [h1, measure_univ])
    have h2' : ∀ᵐ X ∂μ, X ∈ B :=
      (ae_mem_iff_measure_eq hB.nullMeasurableSet).2 (by rw [heq, h1, measure_univ])
    have hf : ∀ᵐ X ∂μ, False := by
      filter_upwards [h1', h2', hAB] with X a b c using c ⟨a, b⟩
    exfalso
    have := ae_iff.1 hf
    simp at this

/-! ## Recurrence: gambler's ruin on `(-N, L)` -/

/-- Not yet stopped at time `k`: `S_j ∈ (-N, L)` for all `j ≤ k`. -/
def Ag (N L k : ℕ) (X : Seq) : Prop := ∀ j ≤ k, -(N : ℤ) < Sw j X ∧ Sw j X < L

lemma Ag_dep (N L k : ℕ) : DepPast k (Ag N L k) := by
  intro X X' hX
  have : ∀ j ≤ k, Sw j X = Sw j X' := fun j hj => (Sw_dep j).mono hj X X' hX
  unfold Ag
  exact propext (forall₂_congr fun j hj => by rw [this j hj])

lemma Ag_mono {N L k j : ℕ} {X : Seq} (h : Ag N L k X) (hj : j ≤ k) : Ag N L j X :=
  fun i hi => h i (hi.trans hj)

lemma ag_bound (N L n : ℕ) (X : Seq) :
    -(N : ℤ) ≤ stopSum (Ag N L) n X ∧ stopSum (Ag N L) n X ≤ L := by
  classical
  induction n with
  | zero => rw [stopSum_zero]; omega
  | succ n ih =>
    rw [stopSum_succ]
    by_cases hA : Ag N L n X
    · rw [if_pos hA, stopSum_eq_Sw _ _ _ (fun j hj => Ag_mono hA hj.le)]
      have := hA n le_rfl
      rcases xi_cases n X with h | h <;> rw [h] <;> omega
    · rw [if_neg hA]; simpa using ih

lemma ag_val (N L n : ℕ) (X : Seq) : ∃ j ≤ n, stopSum (Ag N L) n X = Sw j X := by
  classical
  induction n with
  | zero => exact ⟨0, le_rfl, by rw [stopSum_zero, Sw_zero]⟩
  | succ n ih =>
    rw [stopSum_succ]
    by_cases hA : Ag N L n X
    · refine ⟨n + 1, le_rfl, ?_⟩
      rw [if_pos hA, stopSum_eq_Sw _ _ _ (fun j hj => Ag_mono hA hj.le), Sw_succ]
    · obtain ⟨j, hj, e⟩ := ih
      exact ⟨j, by omega, by rw [if_neg hA, add_zero, e]⟩

lemma ag_exit (N L n : ℕ) (X : Seq) (hA : ¬ Ag N L n X) :
    stopSum (Ag N L) (n + 1) X = -(N : ℤ) ∨ stopSum (Ag N L) (n + 1) X = L := by
  classical
  induction n with
  | zero =>
    rw [stopSum_succ, stopSum_zero, if_neg hA]
    have : ¬ (-(N : ℤ) < 0 ∧ (0 : ℤ) < L) := fun hc => hA (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [Sw_zero]; exact hc)
    omega
  | succ n ih =>
    rw [stopSum_succ, if_neg hA, add_zero]
    by_cases hA' : Ag N L n X
    · rw [stopSum_eq_Sw _ _ _ (fun j hj => Ag_mono hA' (by omega))]
      have h1 : ¬ (-(N : ℤ) < Sw (n + 1) X ∧ Sw (n + 1) X < L) := by
        intro hc; apply hA
        intro j hj
        rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
        · exact hA' j (by omega)
        · obtain rfl : j = n + 1 := by omega
          exact hc
      have h3 := hA' n le_rfl
      rw [Sw_succ] at h1 ⊢
      rcases xi_cases n X with h | h <;> rw [h] at h1 ⊢ <;> omega
    · exact ih hA'

lemma integral_sq_ag (p : unitInterval) (N L n : ℕ) :
    ∫ X, ((stopSum (Ag N L) n X : ℝ)) ^ 2 ∂(mu p) =
      ∑ k ∈ Finset.range n, (mu p).real {X | Ag N L k X} := by
  classical
  induction n with
  | zero => simp [stopSum_zero]
  | succ n ih =>
    have e : ∀ X, ((stopSum (Ag N L) (n + 1) X : ℝ)) ^ 2 = ((stopSum (Ag N L) n X : ℝ)) ^ 2 +
        (2 * (stopSum (Ag N L) n X : ℝ) * (if Ag N L n X then (1 : ℝ) else 0)) * (xi n X : ℝ) +
        (if Ag N L n X then (1 : ℝ) else 0) := by
      intro X
      rw [stopSum_succ]
      split_ifs
      · rcases xi_cases n X with h | h <;> rw [h] <;> push_cast <;> ring
      · simp
    have hdM : DepPast n (fun X => ((stopSum (Ag N L) n X : ℝ))) :=
      (stopSum_dep _ (Ag_dep N L) n).comp _
    have hdA : DepPast n (fun X => if Ag N L n X then (1 : ℝ) else 0) := ite_dep (Ag_dep N L n)
    have hdMid : DepPast n (fun X => 2 * (stopSum (Ag N L) n X : ℝ) *
        (if Ag N L n X then (1 : ℝ) else 0)) := hdM.comp₂ hdA (fun a b => 2 * a * b)
    simp_rw [e]
    rw [integral_add, integral_add, ih, integral_mul_xi p n hdMid,
      integral_ind p (Ag_dep N L n).measurableSet,
      Finset.sum_range_succ]
    · ring
    · exact DepPast.integrable p (hdM.comp (fun a => a ^ 2))
    · exact DepPast.integrable p (DepPast.comp₂ (hdMid.mono (by omega)) (xi_dep n)
        (fun a (b : ℤ) => a * (b : ℝ)))
    · exact (DepPast.integrable p (hdM.comp (fun a => a ^ 2))).add
        (DepPast.integrable p (DepPast.comp₂ (hdMid.mono (by omega)) (xi_dep n)
          (fun a (b : ℤ) => a * (b : ℝ))))
    · exact DepPast.integrable p hdA

lemma meas_ag (p : unitInterval) (N L n : ℕ) :
    (mu p).real {X | Ag N L n X} ≤ ((N : ℝ) + L) ^ 2 / ((n : ℝ) + 1) := by
  classical
  have hsq := integral_sq_ag p N L (n + 1)
  have hle : ∫ X, ((stopSum (Ag N L) (n + 1) X : ℝ)) ^ 2 ∂(mu p) ≤ ((N : ℝ) + L) ^ 2 := by
    have : ∀ X, ((stopSum (Ag N L) (n + 1) X : ℝ)) ^ 2 ≤ ((N : ℝ) + L) ^ 2 := by
      intro X
      obtain ⟨h1, h2⟩ := ag_bound N L (n + 1) X
      have h1' : -(N : ℝ) ≤ (stopSum (Ag N L) (n + 1) X : ℝ) := by exact_mod_cast h1
      have h2' : (stopSum (Ag N L) (n + 1) X : ℝ) ≤ L := by exact_mod_cast h2
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ) + L - stopSum (Ag N L) (n + 1) X)
        (by linarith : (0 : ℝ) ≤ (N : ℝ) + L + stopSum (Ag N L) (n + 1) X)
      nlinarith
    calc _ ≤ ∫ _, ((N : ℝ) + L) ^ 2 ∂(mu p) :=
          integral_mono (DepPast.integrable p
            (((stopSum_dep _ (Ag_dep N L) (n + 1)).comp _).comp (fun a : ℝ => a ^ 2)))
            (integrable_const _) this
      _ = ((N : ℝ) + L) ^ 2 := by simp
  have hmono : ∀ k ∈ Finset.range (n + 1), (mu p).real {X | Ag N L n X} ≤
      (mu p).real {X | Ag N L k X} := by
    intro k hk
    exact measureReal_mono (fun X hX => Ag_mono hX (by simpa [Nat.lt_succ_iff] using hk))
  have hcard := Finset.card_nsmul_le_sum (Finset.range (n + 1)) _ _ hmono
  rw [Finset.card_range, nsmul_eq_mul] at hcard
  rw [le_div_iff₀ (by positivity)]
  push_cast at hcard
  linarith

lemma meas_bot (p : unitInterval) (N L n : ℕ) (h : 0 < N + L) :
    (mu p).real {X | stopSum (Ag N L) n X = -(N : ℤ)} ≤ (L : ℝ) / ((N : ℝ) + L) := by
  classical
  have hdM : DepPast n (fun X => ((stopSum (Ag N L) n X : ℝ))) :=
    (stopSum_dep _ (Ag_dep N L) n).comp _
  have hdE : DepPast n (fun X => stopSum (Ag N L) n X = -(N : ℤ)) :=
    (stopSum_dep _ (Ag_dep N L) n).comp (fun z => z = -(N : ℤ))
  have hpt : ∀ X, (stopSum (Ag N L) n X : ℝ) ≤
      L - ((N : ℝ) + L) * (if stopSum (Ag N L) n X = -(N : ℤ) then (1 : ℝ) else 0) := by
    intro X
    obtain ⟨h1, h2⟩ := ag_bound N L n X
    split_ifs with h
    · rw [h]; push_cast; linarith
    · have : (stopSum (Ag N L) n X : ℝ) ≤ L := by exact_mod_cast h2
      linarith
  have hI : Integrable (fun X => ((N : ℝ) + L) *
      (if stopSum (Ag N L) n X = -(N : ℤ) then (1 : ℝ) else 0)) (mu p) :=
    (DepPast.integrable p (ite_dep hdE)).const_mul _
  have hint := integral_mono (g := fun X => (L : ℝ) - ((N : ℝ) + L) *
      (if stopSum (Ag N L) n X = -(N : ℤ) then (1 : ℝ) else 0))
    (DepPast.integrable p hdM) ((integrable_const _).sub hI) hpt
  rw [integral_stopSum p _ (Ag_dep N L), integral_sub (integrable_const _) hI,
    integral_const_mul, integral_ind p hdE.measurableSet] at hint
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
  have hpos : (0 : ℝ) < (N : ℝ) + L := by exact_mod_cast h
  rw [le_div_iff₀ hpos]
  linarith

lemma meas_top (p : unitInterval) (N L n : ℕ) (h : 0 < N + L) :
    (mu p).real {X | stopSum (Ag N L) n X = (L : ℤ)} ≤ (N : ℝ) / ((N : ℝ) + L) := by
  classical
  have hdM : DepPast n (fun X => ((stopSum (Ag N L) n X : ℝ))) :=
    (stopSum_dep _ (Ag_dep N L) n).comp _
  have hdE : DepPast n (fun X => stopSum (Ag N L) n X = (L : ℤ)) :=
    (stopSum_dep _ (Ag_dep N L) n).comp (fun z => z = (L : ℤ))
  have hpt : ∀ X, -(N : ℝ) + ((N : ℝ) + L) *
      (if stopSum (Ag N L) n X = (L : ℤ) then (1 : ℝ) else 0) ≤ (stopSum (Ag N L) n X : ℝ) := by
    intro X
    obtain ⟨h1, h2⟩ := ag_bound N L n X
    split_ifs with h
    · rw [h]; push_cast; linarith
    · have : -(N : ℝ) ≤ (stopSum (Ag N L) n X : ℝ) := by exact_mod_cast h1
      linarith
  have hI : Integrable (fun X => ((N : ℝ) + L) *
      (if stopSum (Ag N L) n X = (L : ℤ) then (1 : ℝ) else 0)) (mu p) :=
    (DepPast.integrable p (ite_dep hdE)).const_mul _
  have hint := integral_mono (f := fun X => -(N : ℝ) + ((N : ℝ) + L) *
      (if stopSum (Ag N L) n X = (L : ℤ) then (1 : ℝ) else 0))
    ((integrable_const _).add hI) (DepPast.integrable p hdM) hpt
  rw [integral_stopSum p _ (Ag_dep N L), integral_add (integrable_const _) hI,
    integral_const_mul, integral_ind p hdE.measurableSet] at hint
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
  have hpos : (0 : ℝ) < (N : ℝ) + L := by exact_mod_cast h
  rw [le_div_iff₀ hpos]
  linarith

lemma lim1 {x C d : ℝ} (h : ∀ n : ℕ, x ≤ C / ((n : ℝ) + 1) + d) : x ≤ d := by
  have ht : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1) + d) atTop (𝓝 (C * 0 + d)) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C).congr fun n => ?_
    ring
  rw [mul_zero, zero_add] at ht
  exact ge_of_tendsto' ht h

lemma lim2 {x c : ℝ} (hc : 0 ≤ c) (h : ∀ M : ℕ, x ≤ c / ((M : ℝ) + 1 + c)) : x ≤ 0 := by
  have h' : ∀ M : ℕ, x ≤ c * (1 / ((M : ℝ) + 1)) := by
    intro M
    refine (h M).trans ?_
    rw [← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_left hc (by positivity) (by linarith)
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
  rw [mul_zero] at ht
  exact ge_of_tendsto' ht h'

lemma walk_up (p : unitInterval) (L : ℕ) : ∀ᵐ X ∂(mu p), ∃ j, (L : ℤ) ≤ Sw j X := by
  rw [ae_iff]
  set H := {X : Seq | ¬ ∃ j, (L : ℤ) ≤ Sw j X}
  have hb : ∀ M n : ℕ, (mu p).real H ≤ (((M + 1 : ℕ) : ℝ) + L) ^ 2 / ((n : ℝ) + 1) +
      (L : ℝ) / (((M + 1 : ℕ) : ℝ) + L) := by
    intro M n
    have hsub : H ⊆ {X | Ag (M + 1) L n X} ∪
        {X | stopSum (Ag (M + 1) L) (n + 1) X = -((M + 1 : ℕ) : ℤ)} := by
      intro X hX
      by_cases hA : Ag (M + 1) L n X
      · exact Or.inl hA
      · right
        rcases ag_exit (M + 1) L n X hA with h | h
        · exact h
        · exfalso
          obtain ⟨j, -, e⟩ := ag_val (M + 1) L (n + 1) X
          exact hX ⟨j, by rw [← e, h]⟩
    have h1 := meas_ag p (M + 1) L n
    have h2 := meas_bot p (M + 1) L (n + 1) (by omega)
    calc (mu p).real H ≤ (mu p).real ({X | Ag (M + 1) L n X} ∪
          {X | stopSum (Ag (M + 1) L) (n + 1) X = -((M + 1 : ℕ) : ℤ)}) := measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := add_le_add h1 h2
  have hM : ∀ M : ℕ, (mu p).real H ≤ (L : ℝ) / ((M : ℝ) + 1 + L) := by
    intro M
    have := lim1 (hb M)
    have e : ((M + 1 : ℕ) : ℝ) + L = (M : ℝ) + 1 + L := by push_cast; ring
    rwa [e] at this
  have h0 := lim2 (Nat.cast_nonneg L) hM
  exact (measureReal_eq_zero_iff).1 (le_antisymm h0 measureReal_nonneg)

lemma walk_down (p : unitInterval) (N : ℕ) : ∀ᵐ X ∂(mu p), ∃ j, Sw j X ≤ -(N : ℤ) := by
  rw [ae_iff]
  set H := {X : Seq | ¬ ∃ j, Sw j X ≤ -(N : ℤ)}
  have hb : ∀ M n : ℕ, (mu p).real H ≤ ((N : ℝ) + ((M + 1 : ℕ) : ℝ)) ^ 2 / ((n : ℝ) + 1) +
      (N : ℝ) / ((N : ℝ) + ((M + 1 : ℕ) : ℝ)) := by
    intro M n
    have hsub : H ⊆ {X | Ag N (M + 1) n X} ∪
        {X | stopSum (Ag N (M + 1)) (n + 1) X = ((M + 1 : ℕ) : ℤ)} := by
      intro X hX
      by_cases hA : Ag N (M + 1) n X
      · exact Or.inl hA
      · right
        rcases ag_exit N (M + 1) n X hA with h | h
        · exfalso
          obtain ⟨j, -, e⟩ := ag_val N (M + 1) (n + 1) X
          exact hX ⟨j, by rw [← e, h]⟩
        · exact h
    have h1 := meas_ag p N (M + 1) n
    have h2 := meas_top p N (M + 1) (n + 1) (by omega)
    calc (mu p).real H ≤ (mu p).real ({X | Ag N (M + 1) n X} ∪
          {X | stopSum (Ag N (M + 1)) (n + 1) X = ((M + 1 : ℕ) : ℤ)}) := measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := add_le_add h1 h2
  have hM : ∀ M : ℕ, (mu p).real H ≤ (N : ℝ) / ((M : ℝ) + 1 + N) := by
    intro M
    have := lim1 (hb M)
    have e : (N : ℝ) + ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 + N := by push_cast; ring
    rwa [e] at this
  have h0 := lim2 (Nat.cast_nonneg N) hM
  exact (measureReal_eq_zero_iff).1 (le_antisymm h0 measureReal_nonneg)

lemma mp_refl (p : unitInterval) : MeasurePreserving refl (mu p) (mu p) := by
  have hi : iIndepFun (fun (i : ℤ) (X : Seq) => X i) (mu p) := by
    unfold mu
    exact iIndepFun_infinitePi (P := fun _ : ℤ => symLaw p) (X := fun _ => id)
      (fun _ => measurable_id)
  have hi' : iIndepFun (fun (i : ℤ) (X : Seq) => X (-i)) (mu p) :=
    Kernel.iIndepFun.precomp neg_injective hi
  refine ⟨measurable_pi_iff.2 fun z => measurable_pi_apply _, ?_⟩
  have h := hi'.map_fun_eq_infinitePi_map (fun i => measurable_pi_apply _)
  have hm : ∀ i : ℤ, (mu p).map (fun X : Seq => X (-i)) = symLaw p := fun i => by
    unfold mu; exact Measure.infinitePi_map_eval _ _
  simp only [hm] at h
  exact h

lemma fwd_unbdd (p : unitInterval) :
    ∀ᵐ X ∂(mu p), ∀ N : ℕ, ∃ k, cntW (segN X 1 k) ≤ -(N : ℤ) := by
  have h := ae_all_iff.2 (fun N => walk_down p N)
  have := (mp_refl p).quasiMeasurePreserving.ae h
  filter_upwards [this] with X hX N
  obtain ⟨j, hj⟩ := hX N
  exact ⟨j, by rwa [Sw_refl] at hj⟩

lemma bwd_unbdd (p : unitInterval) : ∀ᵐ X ∂(mu p), ∀ L : ℕ, ∃ j, (L : ℤ) ≤ Sw j X :=
  ae_all_iff.2 (fun L => walk_up p L)

/-! ## The two a.s. statements -/

lemma ae_not_Qf (p : unitInterval) : ∀ᵐ X ∂(mu p), ¬ Qf .C 1 X ∧ ¬ Qf .H 1 X := by
  have heq : mu p {X | Qf .H 1 X} = mu p {X | Qf .C 1 X} := by
    have : {X | Qf .H 1 X} = swapSeq ⁻¹' {X | Qf .C 1 X} := by
      ext X; simp [Qf_swap]
    rw [this, (mp_swap p).measure_preimage (ms_Qf _ _).nullMeasurableSet]
  have hAB : ∀ᵐ X ∂(mu p), ¬ (X ∈ {X | Qf .C 1 X} ∧ X ∈ {X | Qf .H 1 X}) := by
    filter_upwards [fwd_unbdd p] with X hX
    rintro ⟨hC, hH⟩
    obtain ⟨B, hB⟩ := fwd_bdd hC hH
    obtain ⟨k, hk⟩ := hX (B + 1)
    have := hB k
    push_cast at hk
    omega
  exact ae_not_of (ms_Qf _ _) (ms_Qf _ _) (zero_one_Qf p) heq hAB

lemma ae_not_Rb (p : unitInterval) : ∀ᵐ X ∂(mu p), ¬ Rb .C 0 X ∧ ¬ Rb .H 0 X := by
  have heq : mu p {X | Rb .H 0 X} = mu p {X | Rb .C 0 X} := by
    have : {X | Rb .H 0 X} = swapSeq ⁻¹' {X | Rb .C 0 X} := by
      ext X; simp [Rb_swap]
    rw [this, (mp_swap p).measure_preimage (ms_Rb _ _).nullMeasurableSet]
  have hAB : ∀ᵐ X ∂(mu p), ¬ (X ∈ {X | Rb .C 0 X} ∧ X ∈ {X | Rb .H 0 X}) := by
    filter_upwards [bwd_unbdd p] with X hX
    rintro ⟨hC, hH⟩
    obtain ⟨B, hB⟩ := bwd_bdd hC hH
    obtain ⟨k, hk⟩ := hX (B + 1)
    have := hB k
    push_cast at hk
    omega
  exact ae_not_of (ms_Rb _ _) (ms_Rb _ _) (zero_one_Rb p) heq hAB

/-! ## Uniqueness of matches and `φ` -/

lemma toSym_inj {o o' : Demand} (h : o.toSym = o'.toSym) : o = o' := by
  cases o <;> cases o' <;> simp_all [Demand.toSym]

lemma isMatch_target (X : Seq) {m n : ℤ} (h : IsMatch X m n) : ∃ o : Demand, X n = o.toSym := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + ((k : ℤ) + 1) := ⟨(n - m - 1).toNat, by have := h.1; omega⟩
  obtain ⟨b, o, -, ho, -⟩ := (isMatch_iff_bo X m k).1 h
  exact ⟨o, ho⟩

lemma not_isMatch_of_target {X : Seq} {m n n' : ℤ} (h : IsMatch X m n) : ¬ IsMatch X n n' := by
  rintro ⟨-, b, hb, -⟩
  obtain ⟨o, ho⟩ := isMatch_target X h
  rw [ho] at hb
  exact toSym_ne_burger o b hb

/-- An order is matched to at most one burger. -/
lemma isMatch_inj (X : Seq) {m m' n : ℤ} (h : IsMatch X m n) (h' : IsMatch X m' n) : m = m' := by
  suffices H : ∀ m m', m < m' → IsMatch X m n → IsMatch X m' n → False by
    rcases lt_trichotomy m m' with hlt | heq | hgt
    · exact (H m m' hlt h h').elim
    · exact heq
    · exact (H m' m hgt h' h).elim
  intro m m' hlt h h'
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, m' = m + 1 + i := ⟨(m' - m - 1).toNat, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k' : ℕ, n = m + 1 + i + ((k' : ℤ) + 1) :=
    ⟨(n - (m + 1 + i) - 1).toNat, by have := h'.1; omega⟩
  obtain ⟨b', o', hb', ho', hf', hG', -⟩ := (isMatch_iff_bo X (m + 1 + i) k').1 h'
  have e : m + 1 + (i : ℤ) + ((k' : ℤ) + 1) = m + (((i + (k' + 1) : ℕ) : ℤ) + 1) := by
    push_cast; ring
  rw [e] at h ho'
  obtain ⟨b, o, hb, ho, -, -, hB⟩ := (isMatch_iff_bo X m (i + (k' + 1))).1 h
  have hoo : o = o' := toSym_inj (ho.symm.trans ho')
  rw [window_succ'] at hG' hB
  have hmem : b' ∈ (reduce (Sym.burger b' :: segN X (m + 1 + i + 1) k')).burgers :=
    (mem_R X (m + 1 + i + 1) b' k').2 (Or.inl hG')
  rw [← hb', ← segN_succ_left] at hmem
  have hsuf := burgers_suffix_reduce_append (segN X (m + 1) i) (segN X (m + 1 + i) (k' + 1))
  rw [← segN_add] at hsuf
  have := hB b' (by unfold rr; exact hsuf.subset hmem)
  rw [hoo, hf'] at this
  exact absurd this (by simp)

lemma phi_of_isMatch {X : Seq} {m n : ℤ} (h : IsMatch X m n) :
    phi X m = some n ∧ phi X n = some m := by
  constructor
  · rcases hp : phi X m with _ | n'
    · exact absurd ⟨n, Or.inl h⟩ (phi_none hp)
    · rcases phi_some hp with h' | h'
      · rw [isMatch_unique X h' h]
      · exact absurd h (not_isMatch_of_target h')
  · rcases hp : phi X n with _ | m'
    · exact absurd ⟨m, Or.inr h⟩ (phi_none hp)
    · rcases phi_some hp with h' | h'
      · exact absurd h' (not_isMatch_of_target h)
      · rw [isMatch_inj X h' h]

end Sheffield.Proved.AM

namespace Sheffield.Proved
open Sheffield

/-- **P2** (`p.allmatched`, l.279). `μ`-a.s. every `m ∈ ℤ` has a (finite) match, so `φ` is an
involution of `ℤ`. -/
theorem _root_.Sheffield.allmatched (p : unitInterval) :
    ∀ᵐ X ∂(mu p), ∀ m : ℤ, ∃ n, phi X m = some n ∧ phi X n = some m := by
  filter_upwards [AM.ae_not_Qf p, AM.ae_not_Rb p] with X hQ hR
  intro m
  have hord : ∀ o : Demand, X m = o.toSym → ∃ n, phi X m = some n ∧ phi X n = some m := by
    intro o ho
    by_cases hu : ∃ m', IsMatch X m' m
    · obtain ⟨m', hm'⟩ := hu
      exact ⟨m', (AM.phi_of_isMatch hm').2, (AM.phi_of_isMatch hm').1⟩
    · exfalso
      cases o with
      | ord c =>
        cases c with
        | C => exact hR.1 (AM.Rb_of_unmatched X m _ ho hu .C rfl)
        | H => exact hR.2 (AM.Rb_of_unmatched X m _ ho hu .H rfl)
      | flex => exact hR.1 (AM.Rb_of_unmatched X m _ ho hu .C rfl)
  rcases hX : X m with b | c | _
  · by_cases hu : ∃ n, IsMatch X m n
    · obtain ⟨n, hn⟩ := hu
      exact ⟨n, AM.phi_of_isMatch hn⟩
    · exfalso
      cases b with
      | C => exact hQ.1 (AM.Qf_of_unmatched X m _ hX hu)
      | H => exact hQ.2 (AM.Qf_of_unmatched X m _ hX hu)
  · exact hord (.ord c) hX
  · exact hord .flex hX

end Sheffield.Proved

/-! ## U4(c): `E[K] = ∞`

`K + 1` is the hitting time of `-1` by the forward walk, i.e. by the backward walk `S` of the
reflected sequence. With `A_m = {S_j ≥ 0 for j ≤ m}`, the walk stopped on leaving `A` has mean
`0` and equals `-1` off `A_m` and `S_{m+1} ≤ m + 1` on `A_m` (at time `m + 1`). Hence
`P(A_m) ≥ 1/(m+2)`. Since `K` is a.s. finite, `K ≥ Σ_{n<M} 1_{A_{n+1}}` a.s., so
`E[K] ≥ Σ_{n<M} 1/(n+3) → ∞`. -/

namespace Sheffield.Proved.AM
open Sheffield Sheffield.Proved Sheffield.Proved.Var

/-- `S_j ≥ 0` for all `j ≤ k`. -/
def Apos (k : ℕ) (X : Seq) : Prop := ∀ j ≤ k, 0 ≤ Sw j X

lemma Apos_dep (k : ℕ) : DepPast k (Apos k) := by
  intro X X' hX
  have : ∀ j ≤ k, Sw j X = Sw j X' := fun j hj => (Sw_dep j).mono hj X X' hX
  unfold Apos
  exact propext (forall₂_congr fun j hj => by rw [this j hj])

lemma Apos_mono {k j : ℕ} {X : Seq} (h : Apos k X) (hj : j ≤ k) : Apos j X :=
  fun i hi => h i (hi.trans hj)

lemma Sw_le (j : ℕ) (X : Seq) : Sw j X ≤ j := by
  induction j with
  | zero => simp [Sw_zero]
  | succ j ih =>
    rw [Sw_succ]
    rcases xi_cases j X with h | h <;> rw [h] <;> push_cast <;> omega

lemma apos_exit (m : ℕ) (X : Seq) (hA : ¬ Apos m X) : stopSum Apos (m + 1) X = -1 := by
  classical
  induction m with
  | zero =>
    exact absurd (fun j hj => by obtain rfl : j = 0 := by omega
                                 rw [Sw_zero]) hA
  | succ m ih =>
    rw [stopSum_succ, if_neg hA, add_zero]
    by_cases hA' : Apos m X
    · rw [stopSum_eq_Sw _ _ _ (fun j hj => Apos_mono hA' (by omega))]
      have h1 : Sw (m + 1) X < 0 := by
        by_contra hc
        push_neg at hc
        apply hA
        intro j hj
        rcases Nat.lt_or_ge j (m + 1) with hj' | hj'
        · exact hA' j (by omega)
        · obtain rfl : j = m + 1 := by omega
          exact hc
      have h3 := hA' m le_rfl
      rw [Sw_succ] at h1 ⊢
      rcases xi_cases m X with h | h <;> rw [h] at h1 ⊢ <;> omega
    · exact ih hA'

lemma meas_apos (p : unitInterval) (m : ℕ) : 1 / ((m : ℝ) + 2) ≤ (mu p).real {X | Apos m X} := by
  classical
  have hdM : DepPast (m + 1) (fun X => ((stopSum Apos (m + 1) X : ℝ))) :=
    (stopSum_dep _ Apos_dep (m + 1)).comp _
  have hpt : ∀ X, (stopSum Apos (m + 1) X : ℝ) ≤
      -1 + ((m : ℝ) + 2) * (if Apos m X then (1 : ℝ) else 0) := by
    intro X
    by_cases hA : Apos m X
    · rw [if_pos hA, stopSum_eq_Sw _ _ _ (fun j hj => Apos_mono hA (by omega))]
      have := Sw_le (m + 1) X
      have h' : (Sw (m + 1) X : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast this
      linarith
    · rw [if_neg hA, apos_exit m X hA]; simp
  have hI : Integrable (fun X => ((m : ℝ) + 2) * (if Apos m X then (1 : ℝ) else 0)) (mu p) :=
    (DepPast.integrable p (ite_dep (Apos_dep m))).const_mul _
  have hint := integral_mono (g := fun X => (-1 : ℝ) + ((m : ℝ) + 2) *
      (if Apos m X then (1 : ℝ) else 0)) (DepPast.integrable p hdM)
    ((integrable_const (-1 : ℝ)).add hI) hpt
  rw [integral_stopSum p _ Apos_dep, integral_add (integrable_const _) hI,
    integral_const_mul, integral_ind p (Apos_dep m).measurableSet] at hint
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma sum_ind_le (K M : ℕ) (P : ℕ → Prop) [DecidablePred P] (h : ∀ n, P n → n < K) :
    (∑ n ∈ Finset.range M, if P n then (1 : ℝ≥0∞) else 0) ≤ K := by
  rw [Finset.sum_boole]
  have : (Finset.range M).filter P ⊆ Finset.range K := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    exact Finset.mem_range.2 (h n hn.2)
  have := Finset.card_le_card this
  rw [Finset.card_range] at this
  exact_mod_cast this

end Sheffield.Proved.AM

namespace Sheffield.Proved
open Sheffield Sheffield.Proved.Var

/-- **U4(c)** (l.468): `E[K] = ∞`. -/
theorem _root_.Sheffield.lintegral_Ktime (p : unitInterval) : ∫⁻ X, (Ktime X : ℝ≥0∞) ∂(mu p) = ∞ := by
  classical
  have hK : ∀ X, Ktime X = sInf {k : ℕ | Sw (k + 1) (AM.refl X) < 0} := by
    intro X
    unfold Ktime
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq]
    rw [AM.Sw_refl, segment_eq_segN']
    rw [show ((k : ℤ) + 1 - 1 + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hfin : ∀ᵐ X ∂(mu p), ∃ k, Sw (k + 1) (AM.refl X) < 0 := by
    filter_upwards [AM.fwd_unbdd p] with X hX
    obtain ⟨k, hk⟩ := hX 1
    rcases k with _ | k
    · simp [segN, cntW] at hk
    · exact ⟨k, by rw [AM.Sw_refl]; push_cast at hk; omega⟩
  set S : ℕ → Set Seq := fun n => AM.refl ⁻¹' {Y | AM.Apos (n + 1) Y} with hS
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    (AM.mp_refl p).measurable (AM.Apos_dep (n + 1)).measurableSet
  have hSμ : ∀ n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 3)) ≤ mu p (S n) := by
    intro n
    rw [hS, (AM.mp_refl p).measure_preimage (AM.Apos_dep (n + 1)).measurableSet.nullMeasurableSet,
      ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have := AM.meas_apos p (n + 1)
    push_cast at this
    rw [show (n : ℝ) + 1 + 2 = (n : ℝ) + 3 by ring] at this
    exact this
  have hbound : ∀ M : ℕ, ∑ n ∈ Finset.range M, mu p (S n) ≤ ∫⁻ X, (Ktime X : ℝ≥0∞) ∂(mu p) := by
    intro M
    have e : ∑ n ∈ Finset.range M, mu p (S n) =
        ∫⁻ X, ∑ n ∈ Finset.range M, (S n).indicator 1 X ∂(mu p) := by
      rw [lintegral_finsetSum _ (fun n _ => (measurable_one.indicator (hSm n)))]
      exact Finset.sum_congr rfl fun n _ => (lintegral_indicator_one (hSm n)).symm
    rw [e]
    refine lintegral_mono_ae ?_
    filter_upwards [hfin] with X hX
    simp only [Set.indicator_apply, Pi.one_apply]
    refine AM.sum_ind_le _ M (fun n => X ∈ S n) (fun n hn => ?_)
    rw [hK]
    by_contra hc
    push_neg at hc
    have hmem := Nat.sInf_mem (s := {k : ℕ | Sw (k + 1) (AM.refl X) < 0}) hX
    have := hn (sInf {k : ℕ | Sw (k + 1) (AM.refl X) < 0} + 1) (by omega)
    exact absurd this (not_le.2 hmem)
  by_contra hne
  have hlt : (∫⁻ X, (Ktime X : ℝ≥0∞) ∂(mu p)).toReal + 1 > 0 := by positivity
  set c := (∫⁻ X, (Ktime X : ℝ≥0∞) ∂(mu p)).toReal
  have hM : ∀ M : ℕ, ∑ n ∈ Finset.range M, 1 / ((n : ℝ) + 1) ≤ 3 * c := by
    intro M
    have h1 : ENNReal.ofReal (∑ n ∈ Finset.range M, 1 / ((n : ℝ) + 3)) ≤
        ∫⁻ X, (Ktime X : ℝ≥0∞) ∂(mu p) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
      exact (Finset.sum_le_sum fun n _ => hSμ n).trans (hbound M)
    have h2 := (ENNReal.ofReal_le_iff_le_toReal hne).1 h1
    have h3 : ∑ n ∈ Finset.range M, 1 / ((n : ℝ) + 1) ≤
        ∑ n ∈ Finset.range M, 3 * (1 / ((n : ℝ) + 3)) := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [div_le_iff₀ (by positivity)]
      field_simp
      linarith
    rw [← Finset.mul_sum] at h3
    linarith
  obtain ⟨M, hM'⟩ :=
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop (3 * c)).exists
  exact absurd (hM M) (not_le.2 hM')

end Sheffield.Proved

