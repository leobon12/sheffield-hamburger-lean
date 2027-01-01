/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Defs
import SheffieldHamburger.DefsBlocksMaps
import SheffieldHamburger.Proofs.AllMatched

/-!
# U3: infinite stacks (l.293-309), and L14 (l.704)

The deterministic parts (a)-(c) come from the description of `X(m,n)` as the unmatched symbols
of `[m,n]` (`window_toWord_eq_unmatched`, copied from `Words.lean`, which cannot be imported
together with `Tails.lean` because of name clashes).

For (d), the number of burgers of `X(m,-1)` is at least `𝒞(m,-1)`, which is unbounded as
`m → -∞` (`bwd_unbdd`); the number of burgers of `X(m,n)` changes by at most one when `n`
changes by one. Symmetrically for orders. (e) and (f) follow deterministically from (a), (b), (d).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace Sheffield.Proved.IS
open Sheffield Sheffield.Proved

/-! ## Copies of `Words.lean` lemmas -/

lemma seg_eq (X : Seq) (a b : ℤ) : segment X a b = segN X a (b - a + 1).toNat := rfl

lemma flatMap_single {α β : Type*} (f : α → β) (l : List α) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, ih]

lemma idxRange_eq (a b : ℤ) :
    idxRange a b = (List.range (b - a + 1).toNat).map (fun i : ℕ => a + (i : ℤ)) := by
  unfold idxRange
  simp [flatMap_single]

lemma segment_eq_range (X : Seq) (a b : ℤ) :
    segment X a b = (List.range (b - a + 1).toNat).map (fun i : ℕ => X (a + i)) := by
  unfold segment
  simp [flatMap_single]

lemma segment_length' (X : Seq) (a b : ℤ) : (segment X a b).length = (b - a + 1).toNat := by
  simp [segment]

lemma pairs_lt (w : List Sym) : ∀ pr ∈ (matchRun w).pairs, pr.1 < pr.2 ∧ pr.2 < w.length := by
  induction w using List.reverseRecOn with
  | nil => intro pr h; simp [matchRun, MState.init] at h
  | append_singleton w x ih =>
    intro pr hpr
    rw [matchRun_snoc] at hpr
    have hBd := Bd_matchRun w
    have key : ∀ o : Demand, pr ∈ ((matchRun w).fill w.length o).pairs →
        pr.1 < pr.2 ∧ pr.2 < w.length + 1 := by
      intro o ho
      rcases fillM_cases (matchRun w) w.length o with ⟨e, -⟩ | ⟨j, b, l1, l2, hb, e, -, -⟩
      · rw [e] at ho
        have ho' : pr ∈ (matchRun w).pairs := ho
        have := ih pr ho'
        exact ⟨this.1, by omega⟩
      · rw [e] at ho
        have ho' : pr ∈ (matchRun w).pairs ++ [(j, w.length)] := ho
        rcases List.mem_append.1 ho' with ho | ho
        · have := ih pr ho
          exact ⟨this.1, by omega⟩
        · simp only [List.mem_singleton] at ho
          subst ho
          have hj : (j, b) ∈ (matchRun w).stack := by rw [hb]; simp
          exact ⟨hBd.2.1 _ hj, by simp⟩
    simp only [List.length_append, List.length_singleton]
    cases x with
    | burger b =>
      have hpr' : pr ∈ (matchRun w).pairs := hpr
      have := ih pr hpr'
      exact ⟨this.1, by omega⟩
    | order b => exact key (.ord b) hpr
    | flex => exact key .flex hpr

lemma finMatched_iff (X : Seq) (a b k : ℤ) (hk : a ≤ k) (hkb : k ≤ b) :
    FinMatched (segment X a b) (k - a).toNat ↔ ∃ l, a ≤ l ∧ l ≤ b ∧ Matched X k l := by
  have hlen := segment_length' X a b
  constructor
  · rintro ⟨j, hj | hj⟩
    · have h1 := pairs_lt _ _ hj
      simp only [] at h1
      rw [hlen] at h1
      have hlt : k < a + j := by omega
      refine ⟨a + j, by omega, by omega, Or.inl ?_⟩
      refine (isMatch_iff_finMatch X (m' := a) (n' := b) hk hlt (by omega)).2 ?_
      rw [show (a + (j:ℤ) - a).toNat = j by omega]
      exact hj
    · have h1 := pairs_lt _ _ hj
      simp only [] at h1
      rw [hlen] at h1
      have hlt : a + j < k := by omega
      refine ⟨a + j, by omega, by omega, Or.inr ?_⟩
      refine (isMatch_iff_finMatch X (m' := a) (n' := b) (by omega) hlt hkb).2 ?_
      rw [show (a + (j:ℤ) - a).toNat = j by omega]
      exact hj
  · rintro ⟨l, hal, hlb, h | h⟩
    · exact ⟨_, Or.inl ((isMatch_iff_finMatch X (m' := a) (n' := b) hk h.1 hlb).1 h)⟩
    · exact ⟨_, Or.inr ((isMatch_iff_finMatch X (m' := a) (n' := b) hal h.1 hkb).1 h)⟩

lemma zipIdx_range_map (g : ℕ → Sym) (n : ℕ) :
    ((List.range n).map g).zipIdx = (List.range n).map (fun i => (g i, i)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_zipIdx]

lemma zipIdx_filter_map (w : List Sym) (g : ℕ → Sym) (n : ℕ) (hw : w = (List.range n).map g)
    (p : Sym × ℕ → Bool) :
    ((w.zipIdx.filter p).map Prod.fst) = ((List.range n).filter (fun i => p (g i, i))).map g := by
  subst hw
  rw [zipIdx_range_map, List.filter_map, List.map_map]
  rfl

lemma idxRange_filter_map (a b : ℤ) (p : ℤ → Bool) (h : ℤ → Sym) :
    ((idxRange a b).filter p).map h =
      ((List.range (b - a + 1).toNat).filter (fun i : ℕ => p (a + i))).map
        (fun i : ℕ => h (a + i)) := by
  rw [idxRange_eq, List.filter_map, List.map_map]
  rfl

open scoped Classical in
theorem window_toWord_eq_unmatched (X : Seq) (a b : ℤ) :
    (window X a b).toWord =
      ((idxRange a b).filter fun k =>
          !(X k).isBurger && decide (¬ ∃ l, a ≤ l ∧ l ≤ b ∧ Matched X k l)).map X ++
      ((idxRange a b).filter fun k =>
          (X k).isBurger && decide (¬ ∃ l, a ≤ l ∧ l ≤ b ∧ Matched X k l)).map X := by
  have h := reduce_toWord_eq_unmatched (segment X a b)
  refine h.trans ?_
  rw [zipIdx_filter_map (segment X a b) (fun i : ℕ => X (a + i)) (b - a + 1).toNat (segment_eq_range _ _ _),
    zipIdx_filter_map (segment X a b) (fun i : ℕ => X (a + i)) (b - a + 1).toNat (segment_eq_range _ _ _),
    idxRange_filter_map, idxRange_filter_map]
  have e1 : (List.range (b - a + 1).toNat).filter (fun i : ℕ =>
      (!(X (a + i)).isBurger && decide (¬ FinMatched (segment X a b) i))) =
      (List.range (b - a + 1).toNat).filter (fun i : ℕ =>
      (!(X (a + i)).isBurger && decide (¬ ∃ l, a ≤ l ∧ l ≤ b ∧ Matched X (a + i) l))) := by
    apply List.filter_congr
    intro i hi
    have hi' := List.mem_range.1 hi
    have hiff := finMatched_iff X a b (a + i) (by omega) (by omega)
    rw [show (a + (i:ℤ) - a).toNat = i by omega] at hiff
    simp only [hiff]
  have e2 : (List.range (b - a + 1).toNat).filter (fun i : ℕ =>
      ((X (a + i)).isBurger && decide (¬ FinMatched (segment X a b) i))) =
      (List.range (b - a + 1).toNat).filter (fun i : ℕ =>
      ((X (a + i)).isBurger && decide (¬ ∃ l, a ≤ l ∧ l ≤ b ∧ Matched X (a + i) l))) := by
    apply List.filter_congr
    intro i hi
    have hi' := List.mem_range.1 hi
    have hiff := finMatched_iff X a b (a + i) (by omega) (by omega)
    rw [show (a + (i:ℤ) - a).toNat = i by omega] at hiff
    simp only [hiff]
  simp only []
  rw [e1, e2]

/-! ## Membership in `X(-∞,n)` and `X(m,∞)` -/

lemma mem_idxRange {a b k : ℤ} (hk : k ∈ idxRange a b) : a ≤ k ∧ k ≤ b := by
  rw [idxRange_eq] at hk
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
  have := List.mem_range.1 hi
  omega

lemma nodup_idxRange (a b : ℤ) : (idxRange a b).Nodup := by
  rw [idxRange_eq]
  refine List.Nodup.map (fun i j h => ?_) List.nodup_range
  have h' : a + (i : ℤ) = a + j := h
  omega

lemma not_burger_of_target {X : Seq} {l k : ℤ} (h : IsMatch X l k) : (X k).isBurger = false := by
  obtain ⟨o, ho⟩ := AM.isMatch_target X h
  rw [ho]; exact isBurger_toSym o

lemma burger_of_source {X : Seq} {k l : ℤ} (h : IsMatch X k l) : (X k).isBurger = true := by
  obtain ⟨-, b, hb, -⟩ := h
  rw [hb]; rfl

lemma mem_pastStack_iff (X : Seq) (m n k : ℤ) (hmk : m ≤ k) (hkn : k ≤ n) :
    ((X k).isBurger = true ∧ ¬ ∃ l, m ≤ l ∧ l ≤ n ∧ Matched X k l) ↔ k ∈ pastStack X n := by
  rw [pastStack, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hb, hno⟩
    refine ⟨hkn, ?_⟩
    rcases hp : phi X k with _ | m'
    · exact Or.inl ⟨rfl, hb⟩
    · right
      refine ⟨m', rfl, ?_⟩
      by_contra hle
      push Not at hle
      rcases Var.phi_some hp with h | h
      · exact hno ⟨m', by have := h.1; omega, hle, Or.inl h⟩
      · rw [not_burger_of_target h] at hb; exact absurd hb (by simp)
  · rintro ⟨-, ⟨hp, hb⟩ | ⟨m', hp, hlt⟩⟩
    · exact ⟨hb, fun ⟨l, _, _, h⟩ => Var.phi_none hp ⟨l, h⟩⟩
    · have hM := Var.phi_some hp
      have hkm : IsMatch X k m' := by
        rcases hM with h | h
        · exact h
        · have := h.1; omega
      refine ⟨burger_of_source hkm, ?_⟩
      rintro ⟨l, -, hl, h | h⟩
      · have := isMatch_unique X h hkm; omega
      · have h1 := burger_of_source hkm
        rw [not_burger_of_target h] at h1; exact absurd h1 (by simp)

lemma mem_futureQueue_iff (X : Seq) (m n k : ℤ) (hmk : m ≤ k) (hkn : k ≤ n) :
    ((X k).isBurger = false ∧ ¬ ∃ l, m ≤ l ∧ l ≤ n ∧ Matched X k l) ↔ k ∈ futureQueue X m := by
  rw [futureQueue, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hb, hno⟩
    refine ⟨hmk, ?_⟩
    rcases hp : phi X k with _ | m'
    · exact Or.inl ⟨rfl, hb⟩
    · right
      refine ⟨m', rfl, ?_⟩
      by_contra hle
      push Not at hle
      rcases Var.phi_some hp with h | h
      · rw [burger_of_source h] at hb; exact absurd hb (by simp)
      · exact hno ⟨m', hle, by have := h.1; omega, Or.inr h⟩
  · rintro ⟨-, ⟨hp, hb⟩ | ⟨m', hp, hlt⟩⟩
    · exact ⟨hb, fun ⟨l, _, _, h⟩ => Var.phi_none hp ⟨l, h⟩⟩
    · have hM := Var.phi_some hp
      have hkm : IsMatch X m' k := by
        rcases hM with h | h
        · have := h.1; omega
        · exact h
      refine ⟨not_burger_of_target hkm, ?_⟩
      rintro ⟨l, hl, -, h | h⟩
      · have h1 := not_burger_of_target hkm
        rw [burger_of_source h] at h1; exact absurd h1 (by simp)
      · have := AM.isMatch_inj X h hkm; omega

lemma filter_burger_toWord (r : Reduced) :
    r.toWord.filter (fun s : Sym => s.isBurger) = r.burgers.map Sym.burger := by
  unfold Reduced.toWord
  rw [List.filter_append, List.filter_map, List.filter_map]
  have e1 : r.orders.filter ((fun s : Sym => s.isBurger) ∘ Demand.toSym) = [] :=
    List.filter_eq_nil_iff.2 (fun o _ => by simp [isBurger_toSym])
  have e2 : r.burgers.filter ((fun s : Sym => s.isBurger) ∘ Sym.burger) = r.burgers :=
    List.filter_eq_self.2 (fun b _ => rfl)
  rw [e1, e2]; simp

lemma filter_order_toWord (r : Reduced) :
    r.toWord.filter (fun s : Sym => !s.isBurger) = r.orders.map Demand.toSym := by
  unfold Reduced.toWord
  rw [List.filter_append, List.filter_map, List.filter_map]
  have e1 : r.orders.filter ((fun s : Sym => !s.isBurger) ∘ Demand.toSym) = r.orders :=
    List.filter_eq_self.2 (fun o _ => by simp [isBurger_toSym])
  have e2 : r.burgers.filter ((fun s : Sym => !s.isBurger) ∘ Sym.burger) = [] :=
    List.filter_eq_nil_iff.2 (fun b _ => by simp [Sym.isBurger])
  rw [e1, e2]; simp

lemma filter_map_nil (X : Seq) (L : List ℤ) (q : ℤ → Bool) (P : Sym → Bool)
    (h : ∀ k, q k = true → P (X k) = false) : ((L.filter q).map X).filter P = [] := by
  rw [List.filter_eq_nil_iff]
  intro s hs
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hs
  simp [h k (List.mem_filter.1 hk).2]

lemma filter_map_self (X : Seq) (L : List ℤ) (q : ℤ → Bool) (P : Sym → Bool)
    (h : ∀ k, q k = true → P (X k) = true) : ((L.filter q).map X).filter P = (L.filter q).map X := by
  rw [List.filter_eq_self]
  intro s hs
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hs
  exact h k (List.mem_filter.1 hk).2

lemma burgers_map_burgerOf (l : List Burger) : (l.map Sym.burger).map Sym.burgerOf = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, ih]; rfl

lemma orders_map_demandOf (l : List Demand) : (l.map Demand.toSym).map Sym.demandOf = l := by
  induction l with
  | nil => rfl
  | cons o l ih => simp only [List.map_cons, ih]; cases o <;> rfl

end Sheffield.Proved.IS

namespace Sheffield.Proved
open Sheffield

/-! ## U3 (a)-(c) -/

open scoped Classical in
/-- **U3, part (a)** (l.309, deterministic). The burger stack of `X(m,n)` consists of the burgers
`X(k)`, `k ∈ [m,n] ∩ X(-∞,n)`, in order of appearance. So `X(-∞,n)` restricted to `[m,n]` is the
burger stack of `X(m,n)`. -/
theorem _root_.Sheffield.window_burgers_eq_pastStack (X : Seq) (m n : ℤ) :
    (window X m n).burgers =
      ((idxRange m n).filter (fun k => decide (k ∈ pastStack X n))).map (fun k => (X k).burgerOf) := by
  have h := IS.window_toWord_eq_unmatched X m n
  have h2 := congrArg (List.filter (fun s : Sym => s.isBurger)) h
  rw [IS.filter_burger_toWord, List.filter_append,
    IS.filter_map_nil X _ _ _ (fun k hk => by simp at hk; simp [hk.1]),
    IS.filter_map_self X _ _ _ (fun k hk => by simp at hk; exact hk.1), List.nil_append] at h2
  have h3 := congrArg (List.map Sym.burgerOf) h2
  rw [IS.burgers_map_burgerOf, List.map_map] at h3
  rw [h3]
  congr 1
  apply List.filter_congr
  intro k hk
  have hk' := IS.mem_idxRange hk
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact IS.mem_pastStack_iff X m n k hk'.1 hk'.2

open scoped Classical in
/-- **U3, part (b)** (l.309, deterministic). The order stack of `X(m,n)` consists of the orders
`X(k)`, `k ∈ [m,n] ∩ X(m,∞)`, in order of appearance. -/
theorem _root_.Sheffield.window_orders_eq_futureQueue (X : Seq) (m n : ℤ) :
    (window X m n).orders =
      ((idxRange m n).filter (fun k => decide (k ∈ futureQueue X m))).map
        (fun k => (X k).demandOf) := by
  have h := IS.window_toWord_eq_unmatched X m n
  have h2 := congrArg (List.filter (fun s : Sym => !s.isBurger)) h
  rw [IS.filter_order_toWord, List.filter_append,
    IS.filter_map_self X _ _ _ (fun k hk => by simp at hk; simp [hk.1]),
    IS.filter_map_nil X _ _ _ (fun k hk => by simp at hk; simp [hk.1]), List.append_nil] at h2
  have h3 := congrArg (List.map Sym.demandOf) h2
  rw [IS.orders_map_demandOf, List.map_map] at h3
  rw [h3]
  congr 1
  apply List.filter_congr
  intro k hk
  have hk' := IS.mem_idxRange hk
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  exact IS.mem_futureQueue_iff X m n k hk'.1 hk'.2

/-- **U3, part (c)** (l.309): the burger stack of `X(m,n)` only grows as `m` decreases, with new
burgers added on the left; the order stack of `X(n,m)` only grows as `m` increases, with new
orders added on the right. -/
theorem _root_.Sheffield.window_stacks_monotone (X : Seq) (m n : ℤ) :
    (window X m n).burgers <:+ (window X (m - 1) n).burgers ∧
      (window X n m).orders <+: (window X n (m + 1)).orders := by
  constructor
  · by_cases hmn : m - 1 ≤ n
    · have e : segment X (m - 1) n = X (m - 1) :: segment X m n := by
        rw [IS.seg_eq, IS.seg_eq, show (n - (m - 1) + 1).toNat = (n - m + 1).toNat + 1 by omega,
          segN_succ_left, sub_add_cancel]
      unfold window; rw [e]
      exact burgers_suffix_reduce_append [X (m - 1)] (segment X m n)
    · have e : segment X m n = [] := by
        rw [IS.seg_eq, show (n - m + 1).toNat = 0 by omega]; rfl
      unfold window; rw [e]
      exact List.nil_suffix
  · by_cases hmn : n ≤ m + 1
    · have e : segment X n (m + 1) = segment X n m ++ [X (n + ((m - n + 1).toNat : ℕ))] := by
        rw [IS.seg_eq, IS.seg_eq, show (m + 1 - n + 1).toNat = (m - n + 1).toNat + 1 by omega,
          segN_succ_right]
      unfold window; rw [e]
      exact orders_prefix_reduce_append _ _
    · have e : segment X n m = [] := by
        rw [IS.seg_eq, show (m - n + 1).toNat = 0 by omega]; rfl
      have e' : segment X n (m + 1) = [] := by
        rw [IS.seg_eq, show (m + 1 - n + 1).toNat = 0 by omega]; rfl
      unfold window; rw [e, e']

/-! ## U3 (d) -/

namespace IS

lemma len_step_burgers (r : Reduced) (x : Sym) :
    r.burgers.length ≤ (r.step x).burgers.length + 1 ∧
      (r.step x).burgers.length ≤ r.burgers.length + 1 := by
  have key : ∀ o : Demand, r.burgers.length ≤ (r.fill o).burgers.length + 1 ∧
      (r.fill o).burgers.length ≤ r.burgers.length + 1 := by
    intro o
    rcases fill_cases r o with ⟨e, -⟩ | ⟨y, l1, l2, hb, e, -, -⟩
    · rw [e]; simp
    · rw [e, hb]; simp; omega
  cases x with
  | burger b => simp [Reduced.step]; omega
  | order b => exact key (.ord b)
  | flex => exact key .flex

lemma len_stepLeft_orders (r : Reduced) (x : Sym) :
    r.orders.length ≤ (Reduced.stepLeft x r).orders.length + 1 ∧
      (Reduced.stepLeft x r).orders.length ≤ r.orders.length + 1 := by
  cases x with
  | order b => simp [Reduced.stepLeft]; omega
  | flex => simp [Reduced.stepLeft]; omega
  | burger b =>
    simp only [Reduced.stepLeft]
    rcases h : extractFirst (fun o : Demand => o.fills b) r.orders with _ | ⟨y, l'⟩
    · simp
    · obtain ⟨l1, l2, h1, h2, -, -⟩ := extractFirst_spec _ _ _ _ h
      simp only [h1, h2, List.length_append, List.length_cons]; omega

lemma window_succ_right (X : Seq) {m n : ℤ} (h : m ≤ n + 1) :
    window X m (n + 1) = (window X m n).step (X (n + 1)) := by
  unfold window
  rw [seg_eq, seg_eq, show (n + 1 - m + 1).toNat = (n - m + 1).toNat + 1 by omega,
    segN_succ_right, reduce_snoc, show m + (((n - m + 1).toNat : ℕ) : ℤ) = n + 1 by omega]

lemma window_succ_left (X : Seq) {n m : ℤ} (h : n ≤ m) :
    window X n m = Reduced.stepLeft (X n) (window X (n + 1) m) := by
  unfold window
  rw [seg_eq, seg_eq, show (m - n + 1).toNat = (m - (n + 1) + 1).toNat + 1 by omega,
    segN_succ_left, stepLeft_reduce]

lemma window_empty (X : Seq) {m n : ℤ} (h : n < m) : window X m n = Reduced.empty := by
  unfold window
  rw [seg_eq, show (n - m + 1).toNat = 0 by omega]; rfl

/-- The burger stacks of `X(m,n)` are unbounded as `m → -∞`. -/
def Ub (X : Seq) (n : ℤ) : Prop := ∀ L : ℕ, ∃ m, L ≤ (window X m n).burgers.length

/-- The order stacks of `X(n,m)` are unbounded as `m → ∞`. -/
def Vo (X : Seq) (n : ℤ) : Prop := ∀ L : ℕ, ∃ m, L ≤ (window X n m).orders.length

lemma Ub_succ (X : Seq) (n : ℤ) : Ub X n ↔ Ub X (n + 1) := by
  constructor
  · intro h L
    obtain ⟨m, hm⟩ := h (L + 1)
    by_cases hmn : m ≤ n
    · refine ⟨m, ?_⟩
      rw [window_succ_right X (by omega)]
      have := (len_step_burgers (window X m n) (X (n + 1))).1
      omega
    · rw [window_empty X (by omega)] at hm; simp [Reduced.empty] at hm
  · intro h L
    obtain ⟨m, hm⟩ := h (L + 1)
    by_cases hmn : m ≤ n + 1
    · refine ⟨m, ?_⟩
      rw [window_succ_right X hmn] at hm
      have := (len_step_burgers (window X m n) (X (n + 1))).2
      omega
    · rw [window_empty X (by omega)] at hm; simp [Reduced.empty] at hm

lemma Vo_succ (X : Seq) (n : ℤ) : Vo X n ↔ Vo X (n + 1) := by
  constructor
  · intro h L
    obtain ⟨m, hm⟩ := h (L + 1)
    by_cases hmn : n ≤ m
    · refine ⟨m, ?_⟩
      rw [window_succ_left X hmn] at hm
      have := (len_stepLeft_orders (window X (n + 1) m) (X n)).2
      omega
    · rw [window_empty X (by omega)] at hm; simp [Reduced.empty] at hm
  · intro h L
    obtain ⟨m, hm⟩ := h (L + 1)
    by_cases hmn : n + 1 ≤ m
    · refine ⟨m, ?_⟩
      rw [window_succ_left X (by omega)]
      have := (len_stepLeft_orders (window X (n + 1) m) (X n)).1
      omega
    · rw [window_empty X (by omega)] at hm; simp [Reduced.empty] at hm

lemma all_of_succ {P : ℤ → Prop} (h : ∀ n, P n ↔ P (n + 1)) (a : ℤ) (ha : P a) (n : ℤ) :
    P n := by
  have up : ∀ k : ℕ, P (a + k) := by
    intro k
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      have := (h (a + k)).1 ih
      rwa [show a + ((k + 1 : ℕ) : ℤ) = a + k + 1 by push_cast; ring]
  have down : ∀ k : ℕ, P (a - k) := by
    intro k
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      apply (h (a - ((k + 1 : ℕ) : ℤ))).2
      rwa [show a - ((k + 1 : ℕ) : ℤ) + 1 = a - k by push_cast; ring]
  rcases le_or_gt a n with hn | hn
  · have := up (n - a).toNat
    rwa [show a + ((n - a).toNat : ℤ) = n by omega] at this
  · have := down (a - n).toNat
    rwa [show a - ((a - n).toNat : ℤ) = n by omega] at this

lemma length_le_of_finite {s : Set ℤ} (hs : s.Finite) (l : List ℤ) (hl : l.Nodup)
    (hsub : ∀ k ∈ l, k ∈ s) : l.length ≤ hs.toFinset.card := by
  rw [← List.toFinset_card_of_nodup hl]
  exact Finset.card_le_card (fun k hk => hs.mem_toFinset.2 (hsub k (List.mem_toFinset.1 hk)))

lemma pastStack_infinite_of (X : Seq) (n : ℤ) (h : Ub X n) : (pastStack X n).Infinite := by
  intro hfin
  obtain ⟨m, hm⟩ := h (hfin.toFinset.card + 1)
  classical
  rw [window_burgers_eq_pastStack, List.length_map] at hm
  have := length_le_of_finite hfin _ ((nodup_idxRange m n).filter (fun k => decide (k ∈ pastStack X n)))
    (fun k hk => by simpa using (List.mem_filter.1 hk).2)
  omega

lemma futureQueue_infinite_of (X : Seq) (n : ℤ) (h : Vo X n) : (futureQueue X n).Infinite := by
  intro hfin
  obtain ⟨m, hm⟩ := h (hfin.toFinset.card + 1)
  classical
  rw [window_orders_eq_futureQueue, List.length_map] at hm
  have := length_le_of_finite hfin _ ((nodup_idxRange n m).filter (fun k => decide (k ∈ futureQueue X n)))
    (fun k hk => by simpa using (List.mem_filter.1 hk).2)
  omega

lemma Ub_neg_one (X : Seq) (h : ∀ L : ℕ, ∃ j, (L : ℤ) ≤ Var.Sw j X) : Ub X (-1) := by
  intro L
  obtain ⟨j, hj⟩ := h L
  refine ⟨-(j : ℤ), ?_⟩
  rw [Var.window_P]
  rw [Var.Sw_eq_reduce] at hj
  omega

lemma Vo_one (X : Seq) (h : ∀ N : ℕ, ∃ k, cntW (segN X 1 k) ≤ -(N : ℤ)) : Vo X 1 := by
  intro L
  obtain ⟨k, hk⟩ := h L
  refine ⟨k, ?_⟩
  have e : window X 1 (k : ℤ) = reduce (segN X 1 k) := by
    unfold window; rw [seg_eq, show ((k : ℤ) - 1 + 1).toNat = k by omega]
  rw [e]
  rw [← Var.cntW_reduce, Var.cnt_toWord] at hk
  omega

end IS

/-- **U3, part (d)** (l.298): `μ`-a.s., for every `n`, `X(-∞,n)` and `X(n,∞)` are infinite. -/
theorem _root_.Sheffield.infinite_stacks_ae (p : unitInterval) :
    ∀ᵐ X ∂(mu p), ∀ n : ℤ, (pastStack X n).Infinite ∧ (futureQueue X n).Infinite := by
  filter_upwards [AM.bwd_unbdd p, AM.fwd_unbdd p] with X hb hf
  intro n
  exact ⟨IS.pastStack_infinite_of X n (IS.all_of_succ (IS.Ub_succ X) (-1) (IS.Ub_neg_one X hb) n),
    IS.futureQueue_infinite_of X n (IS.all_of_succ (IS.Vo_succ X) 1 (IS.Vo_one X hf) n)⟩

/-! ## U3 (e), (f) -/

namespace IS

lemma filter_range_getElem? (P : ℕ → Prop) (q : ℕ → Bool) (hq : ∀ d, q d = true ↔ P d)
    (hP : (Set.ofPred P).Infinite) :
    ∀ (N i : ℕ), Nat.nth P i < N → ((List.range N).filter q)[i]? = some (Nat.nth P i) := by
  classical
  have hlen : ∀ N, ((List.range N).filter q).length = Nat.count P N := by
    intro N
    rw [Nat.count, List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro d _
    rw [Bool.eq_iff_iff, hq]
    simp
  intro N
  induction N with
  | zero => intro i h; omega
  | succ N ih =>
    intro i hi
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
    · have hc : i < Nat.count P N := by
        have := Nat.count_strict_mono (p := P) (Nat.nth_mem_of_infinite hP i) hlt
        rwa [Nat.count_nth_of_infinite hP] at this
      rw [List.getElem?_append_left (by rw [hlen]; exact hc)]
      exact ih i hlt
    · have hpN : P N := heq ▸ Nat.nth_mem_of_infinite hP i
      have hc : Nat.count P N = i := by rw [← heq]; exact Nat.count_nth_of_infinite hP i
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, hc, Nat.sub_self]
      simp [(hq N).2 hpN, heq]

lemma reverse_idxRange (m n : ℤ) :
    (idxRange m n).reverse = (List.range (n - m + 1).toNat).map (fun d : ℕ => n - d) := by
  rw [idxRange_eq]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_range,
      List.length_map, List.length_range]
    simp only [List.length_map, List.length_range, List.length_reverse] at h1
    omega

end IS

/-- **U3, part (e)** (l.309): `μ`-a.s., `X(-∞,n)` is the limit of the burger stacks of `X(m,n)` as
`m → -∞`: for each depth `i` (counted from the top), the `i`-th burger from the top of `X(m,n)` is
eventually the `i`-th element of `X(-∞,n)`. -/
theorem _root_.Sheffield.pastStack_limit (p : unitInterval) :
    ∀ᵐ X ∂(mu p), ∀ (n : ℤ) (i : ℕ), ∀ᶠ m in atBot,
      (window X m n).burgers.reverse[i]? = some (pastStackSeq X n i) := by
  filter_upwards [infinite_stacks_ae p] with X hX
  intro n i
  classical
  have hP : (Set.ofPred fun d : ℕ => n - (d : ℤ) ∈ pastStack X n).Infinite := by
    intro hfin
    apply (hX n).1
    refine (hfin.image (fun d : ℕ => n - (d : ℤ))).subset ?_
    intro k hk
    have hkn : k ≤ n := hk.1
    refine ⟨(n - k).toNat, ?_, ?_⟩
    · show n - ((n - k).toNat : ℤ) ∈ pastStack X n
      rw [show n - ((n - k).toNat : ℤ) = k by omega]; exact hk
    · show n - ((n - k).toNat : ℤ) = k
      omega
  rw [Filter.eventually_atBot]
  refine ⟨n - Nat.nth (fun d : ℕ => n - (d : ℤ) ∈ pastStack X n) i, fun m hm => ?_⟩
  rw [window_burgers_eq_pastStack, ← List.map_reverse, ← List.filter_reverse,
    IS.reverse_idxRange, List.filter_map, List.getElem?_map, List.getElem?_map,
    IS.filter_range_getElem? _ _ ?_ hP _ i (by omega)]
  · rfl
  · intro d; simp

/-- **U3, part (f)** (l.309): `μ`-a.s., `X(n,∞)` is the limit of the order stacks of `X(n,m)` as
`m → ∞`. -/
theorem _root_.Sheffield.futureQueue_limit (p : unitInterval) :
    ∀ᵐ X ∂(mu p), ∀ (n : ℤ) (i : ℕ), ∀ᶠ m in atTop,
      (window X n m).orders[i]? = some (futureQueueSeq X n i) := by
  filter_upwards [infinite_stacks_ae p] with X hX
  intro n i
  classical
  have hP : (Set.ofPred fun d : ℕ => n + (d : ℤ) ∈ futureQueue X n).Infinite := by
    intro hfin
    apply (hX n).2
    refine (hfin.image (fun d : ℕ => n + (d : ℤ))).subset ?_
    intro k hk
    have hkn : n ≤ k := hk.1
    refine ⟨(k - n).toNat, ?_, ?_⟩
    · show n + ((k - n).toNat : ℤ) ∈ futureQueue X n
      rw [show n + ((k - n).toNat : ℤ) = k by omega]; exact hk
    · show n + ((k - n).toNat : ℤ) = k
      omega
  rw [Filter.eventually_atTop]
  refine ⟨n + Nat.nth (fun d : ℕ => n + (d : ℤ) ∈ futureQueue X n) i, fun m hm => ?_⟩
  rw [window_orders_eq_futureQueue, IS.idxRange_eq, List.filter_map, List.getElem?_map, List.getElem?_map,
    IS.filter_range_getElem? _ _ ?_ hP _ i (by omega)]
  · rfl
  · intro d; simp

end Sheffield.Proved

/-! ## L14 (l.704)

`Tails.lean` (which contains `translateprob`) imports `Stacks.lean`, and `Stacks.lean` and
`Reduction.lean` both declare `Sheffield.Proved.inv_step`, so `translateprob` cannot be imported
together with `allmatched`. We therefore prove L14 from the *statement* of `translateprob`, taken
as a hypothesis (`zerovariancemeansmaximumdnsmall_of_translateprob`).

Plan. On the event `G_M` that every order in `(s, s+L]` is matched to a burger at a position
`≥ s - M`, the increments `𝒟_{s+j} - 𝒟_s` (`j ≤ L`) are the tip increments of the embedded stack
whose top is the burger stack of `X(s-M, s)` (and alternating below), run on `X(s+1), …`
(`bridge`). That stack depends on `X(s-M..s)` only, hence is independent of `X(s+1..s+L)`; by
translation invariance and `translateprob` the block event has probability `≤ C₁ e^{-C₂ a}`.
`μ(G_Mᶜ) → 0` by `allmatched`. Then Chebyshev at the block starts plus a union bound. -/

namespace Sheffield.Proved.IS
open Sheffield Sheffield.Proved Sheffield.EStack

/-! ### Walk increments -/

lemma walk_succ (f : ℤ → ℤ) (n : ℤ) : walk f (n + 1) = walk f n + f (n + 1) := by
  rcases lt_trichotomy n (-1) with h | h | h
  · have h1 : ¬ 0 ≤ n := by omega
    have h2 : ¬ 0 ≤ n + 1 := by omega
    have e : Finset.Ioc n 0 = insert (n + 1) (Finset.Ioc (n + 1) 0) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hn : n + 1 ∉ Finset.Ioc (n + 1) 0 := by simp
    unfold walk
    rw [if_neg h1, if_neg h2, e, Finset.sum_insert hn]; ring
  · subst h
    have e : Finset.Ioc (-1 : ℤ) 0 = {0} := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    simp [walk, e]
  · have h1 : 0 ≤ n := by omega
    have h2 : 0 ≤ n + 1 := by omega
    have e : Finset.Ioc 0 (n + 1) = insert (n + 1) (Finset.Ioc 0 n) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hn : n + 1 ∉ Finset.Ioc 0 n := by simp
    unfold walk
    rw [if_pos h1, if_pos h2, e, Finset.sum_insert hn]; ring

lemma Dwalk_succ (X : Seq) (n : ℤ) : Dwalk X (n + 1) = Dwalk X n + (Y X (n + 1)).disc :=
  walk_succ _ n

lemma Dwalk_zero (X : Seq) : Dwalk X 0 = 0 := by simp [Dwalk, walk]

lemma disc_abs_le (x : Sym) : |x.disc| ≤ 1 := by
  rcases x with (_ | _) | (_ | _) | _ <;> simp [Sym.disc]

lemma abs_Dwalk_le (X : Seq) (s : ℕ) : |Dwalk X s| ≤ s := by
  induction s with
  | zero => simp [Dwalk_zero]
  | succ s ih =>
    push_cast
    rw [Dwalk_succ]
    have := disc_abs_le (Y X ((s : ℤ) + 1))
    calc |Dwalk X s + (Y X ((s : ℤ) + 1)).disc| ≤ |Dwalk X s| + |(Y X ((s : ℤ) + 1)).disc| :=
          abs_add_le _ _
      _ ≤ s + 1 := by linarith

lemma disc_burger (b : Burger) : (Sym.burger b).disc = b.dx := by cases b <;> rfl

lemma disc_order (b : Burger) : (Sym.order b).disc = -b.dx := by cases b <;> rfl

/-! ### Embedded stacks agreeing with a burger list on top -/

/-- The top of `S` is the burger list `L` (read from its last element). -/
def TopAgree (S : EStack) (L : List Burger) : Prop :=
  ∀ i < L.length, L.reverse[i]? = some (S.stack i)

lemma push_top {S : EStack} {L : List Burger} (hS : TopAgree S L) (b : Burger) :
    TopAgree (S.push b) (L ++ [b]) := by
  intro i hi
  rw [List.reverse_append]
  cases i with
  | zero => rfl
  | succ i =>
    simp only [List.length_append, List.length_singleton] at hi
    show ([b].reverse ++ L.reverse)[i + 1]? = some (S.stack i)
    simp only [List.reverse_singleton, List.singleton_append, List.getElem?_cons_succ]
    exact hS i (by omega)

lemma consume_eq' (S : EStack) (P : Burger → Bool) (h : ∃ k, P (S.stack k) = true) :
    ∃ m, P (S.stack m) = true ∧ (∀ i < m, P (S.stack i) = false) ∧
      S.consume P = ⟨removeAt S.stack m, (S.tip.1 - (S.stack m).dx, S.tip.2 - 1)⟩ := by
  unfold EStack.consume
  rw [dif_pos h]
  exact ⟨_, Nat.find_spec h, fun i hi => by simpa using Nat.find_min h hi, rfl⟩

lemma step_toSym_stack (S : EStack) (o : Demand) : S.step o.toSym = S.consume o.fills := by
  cases o with
  | ord b =>
    show S.consume (· == b) = S.consume (Demand.ord b).fills
    congr 1; funext b'; cases b <;> cases b' <;> rfl
  | flex => rfl

lemma consume_top {S : EStack} {L : List Burger} (hS : TopAgree S L) (o : Demand) (y : Burger)
    (l' : List Burger) (he : extractLast o.fills L = some (y, l')) :
    (S.step o.toSym).tip.1 = S.tip.1 - y.dx ∧ TopAgree (S.step o.toSym) l' := by
  obtain ⟨l1, l2, rfl, rfl, hy, hl2⟩ := extractLast_spec _ _ _ _ he
  have hrev : (l1 ++ y :: l2).reverse = l2.reverse ++ y :: l1.reverse := by simp
  have hk : S.stack l2.length = y := by
    have := hS l2.length (by simp; omega)
    rw [hrev, List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self,
      List.getElem?_cons_zero] at this
    exact (Option.some_inj.1 this).symm
  have hlow : ∀ i < l2.length, l2.reverse[i]? = some (S.stack i) := by
    intro i hi
    have := hS i (by simp; omega)
    rwa [hrev, List.getElem?_append_left (by simpa using hi)] at this
  have hfalse : ∀ i < l2.length, o.fills (S.stack i) = false := by
    intro i hi
    apply hl2
    rw [← List.mem_reverse]
    exact List.mem_of_getElem? (hlow i hi)
  obtain ⟨m, hm1, hm2, hm3⟩ := consume_eq' S o.fills ⟨l2.length, by rw [hk]; exact hy⟩
  have hmk : m = l2.length := by
    rcases lt_trichotomy m l2.length with h | h | h
    · rw [hfalse m h] at hm1; exact absurd hm1 (by simp)
    · exact h
    · have := hm2 _ h
      rw [hk, hy] at this; exact absurd this (by simp)
  subst hmk
  rw [step_toSym_stack, hm3]
  refine ⟨by show S.tip.1 - (S.stack l2.length).dx = _; rw [hk], ?_⟩
  intro i hi
  show (l1 ++ l2).reverse[i]? = some (removeAt S.stack l2.length i)
  rw [List.reverse_append]
  unfold removeAt
  by_cases hil : i < l2.length
  · rw [if_pos hil, List.getElem?_append_left (by simpa using hil)]
    exact hlow i hil
  · rw [if_neg hil, List.getElem?_append_right (by simp; omega)]
    have := hS (i + 1) (by simp at hi ⊢; omega)
    rw [hrev, List.getElem?_append_right (by simp; omega), List.length_reverse,
      show i + 1 - l2.length = (i - l2.length) + 1 by omega, List.getElem?_cons_succ] at this
    rw [List.length_reverse]; exact this

/-- The stack with top `L` and the alternating stack below, with tip at the origin. -/
def topStack (L : List Burger) : EStack :=
  ⟨fun i => if h : i < L.length then L.reverse[i]'(by simpa using h)
    else (EStack.alternating .C).stack (i - L.length), (0, 0)⟩

lemma topStack_agree (L : List Burger) : TopAgree (topStack L) L := by
  intro i hi
  show L.reverse[i]? = some (if h : i < L.length then L.reverse[i]'(by simpa using h)
    else (EStack.alternating .C).stack (i - L.length))
  rw [dif_pos hi]
  exact List.getElem?_eq_getElem _

lemma topStack_valid (L : List Burger) : (topStack L).Valid := by
  refine ⟨fun b N => ?_, ⟨0, rfl⟩⟩
  have key : ∀ j, (topStack L).stack (L.length + j) = (EStack.alternating .C).stack j := by
    intro j
    show (if h : L.length + j < L.length then L.reverse[L.length + j]'(by simpa using h)
      else (EStack.alternating .C).stack (L.length + j - L.length)) = _
    rw [dif_neg (by omega), Nat.add_sub_cancel_left]
  cases b
  · refine ⟨L.length + 2 * N, by omega, ?_⟩
    rw [key]
    simp only [EStack.alternating]
    rw [if_pos ⟨N, by ring⟩]
  · refine ⟨L.length + (2 * N + 1), by omega, ?_⟩
    rw [key]
    simp only [EStack.alternating]
    rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨N, rfl⟩)]
    rfl

/-! ### The deterministic bridge between `𝒟` and the stack dynamics -/

lemma window_burgers_suffix (X : Seq) (n : ℤ) : ∀ (d : ℕ) (l : ℤ),
    (window X l n).burgers <:+ (window X (l - d) n).burgers := by
  intro d
  induction d with
  | zero => intro l; simp
  | succ d ih =>
    intro l
    refine (ih l).trans ?_
    have := (window_stacks_monotone X (l - d) n).1
    rwa [show l - (d : ℤ) - 1 = l - ((d + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-- An order at `k` whose burger is at `l ≥ m` finds a burger in `X(m, k-1)`, and `𝒟` moves by
minus the `dx` of that burger. -/
lemma disc_Y (X : Seq) (m l k : ℤ) (o : Demand) (hk : X k = o.toSym) (hml : m ≤ l)
    (hM : IsMatch X l k) :
    ∃ y l', extractLast o.fills (window X m (k - 1)).burgers = some (y, l') ∧
      (Y X k).disc = -y.dx := by
  have hlk := hM.1
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = l + ((d : ℤ) + 1) := ⟨(k - l - 1).toNat, by omega⟩
  obtain ⟨b, o', hb, ho', hfb, hG, -⟩ := (isMatch_iff_bo X l d).1 hM
  have hoo : o' = o := AM.toSym_inj (ho'.symm.trans hk)
  subst hoo
  have e1 : l + ((d : ℤ) + 1) - 1 = l + d := by ring
  rw [e1]
  have hbmem : b ∈ (window X l (l + d)).burgers := by
    rw [window_succ_left X (by omega), hb]
    exact (mem_stepLeft_burger b _).2 (Or.inl hG)
  have hsuf : (window X l (l + d)).burgers <:+ (window X m (l + d)).burgers := by
    have := window_burgers_suffix X (l + d) (l - m).toNat l
    rwa [show l - ((l - m).toNat : ℤ) = m by omega] at this
  rcases he : extractLast o'.fills (window X m (l + d)).burgers with _ | ⟨y, l'⟩
  · exact absurd (extractLast_none _ _ he b (hsuf.subset hbmem)) (by rw [hfb]; simp)
  · refine ⟨y, l', rfl, ?_⟩
    obtain ⟨l1, l2, hL, -, hy, hl2⟩ := extractLast_spec _ _ _ _ he
    cases o' with
    | ord c =>
      have hyc : y = c := by cases c <;> cases y <;> simp_all [Demand.fills]
      rw [Var.Y_of_ne X _ (by rw [hk]; simp [Demand.toSym]), hk, hyc]
      exact disc_order c
    | flex =>
      have hl2nil : l2 = [] := by
        rcases l2 with _ | ⟨z, l2⟩
        · rfl
        · exact absurd (hl2 z (by simp)) (by simp [Demand.fills])
      subst hl2nil
      obtain ⟨b', hb', hlast⟩ := Var.match_last X hM hk (d + 1) (by push_cast; ring)
      have hlast' : (window X l (l + d)).burgers.getLast? = some b' := by
        rw [show window X l (l + d) = reduce (segN X l (d + 1)) by
          unfold window; rw [seg_eq, show (l + (d : ℤ) - l + 1).toNat = d + 1 by omega]]
        exact hlast
      have h2 := Var.getLast?_suffix hsuf hlast'
      rw [hL] at h2
      simp at h2
      rcases Var.Y_flex_cases X _ hk with ⟨_, hno⟩ | ⟨m', b'', hIM, hm', hY⟩
      · exact absurd ⟨l, hM⟩ hno
      · have := AM.isMatch_inj X hIM hM
        subst this
        rw [hb'] at hm'
        rw [hY, ← Sym.burger.inj hm', ← h2]
        exact disc_order y

lemma segment_succ' (X : Seq) (s : ℤ) (j : ℕ) :
    segment X (s + 1) (s + ((j + 1 : ℕ) : ℤ)) = segment X (s + 1) (s + j) ++ [X (s + 1 + j)] := by
  rw [seg_eq, seg_eq, show (s + ((j + 1 : ℕ) : ℤ) - (s + 1) + 1).toNat = j + 1 by omega,
    show (s + (j : ℤ) - (s + 1) + 1).toNat = j by omega, segN_succ_right]

lemma run_snoc (S : EStack) (l : List Sym) (x : Sym) : S.run (l ++ [x]) = (S.run l).step x := by
  simp [EStack.run, List.foldl_append]

lemma bridge (X : Seq) (s m : ℤ) (hm : m ≤ s) (L : ℕ)
    (hG : ∀ k : ℕ, k < L → (X (s + 1 + k)).isBurger = false →
      ∃ l, m ≤ l ∧ IsMatch X l (s + 1 + k))
    (S : EStack) (hS : TopAgree S (window X m s).burgers) :
    ∀ j ≤ L, TopAgree (S.run (segment X (s + 1) (s + j))) (window X m (s + j)).burgers ∧
      (S.run (segment X (s + 1) (s + j))).tip.1 - S.tip.1 = Dwalk X (s + j) - Dwalk X s := by
  intro j
  induction j with
  | zero =>
    intro _
    have e : segment X (s + 1) (s + ((0 : ℕ) : ℤ)) = [] := by
      rw [seg_eq, show (s + ((0 : ℕ) : ℤ) - (s + 1) + 1).toNat = 0 by omega]; rfl
    rw [e]
    simp only [Nat.cast_zero, add_zero]
    exact ⟨hS, by simp [EStack.run]⟩
  | succ j ih =>
    intro hj
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [segment_succ', run_snoc,
      show s + ((j + 1 : ℕ) : ℤ) = s + j + 1 by push_cast; ring,
      window_succ_right X (by omega), Dwalk_succ, show s + (j : ℤ) + 1 = s + 1 + j by ring]
    by_cases hbx : (X (s + 1 + j)).isBurger = true
    · obtain ⟨b, hb⟩ : ∃ b, X (s + 1 + j) = .burger b := by
        cases h : X (s + 1 + j) with
        | burger b => exact ⟨b, rfl⟩
        | order c => rw [h] at hbx; exact absurd hbx (by simp [Sym.isBurger])
        | flex => rw [h] at hbx; exact absurd hbx (by simp [Sym.isBurger])
      rw [Var.Y_of_ne X _ (by rw [hb]; simp), hb]
      refine ⟨push_top ih1 b, ?_⟩
      show (S.run (segment X (s + 1) (s + j))).tip.1 + b.dx - S.tip.1 = _
      rw [disc_burger]; linarith
    · obtain ⟨o, ho⟩ : ∃ o : Demand, X (s + 1 + j) = o.toSym := by
        cases h : X (s + 1 + j) with
        | burger b => rw [h] at hbx; exact absurd rfl hbx
        | order c => exact ⟨.ord c, rfl⟩
        | flex => exact ⟨.flex, rfl⟩
      obtain ⟨l, hl, hIM⟩ := hG j (by omega) (by simpa using hbx)
      obtain ⟨y, l', he, hdisc⟩ := disc_Y X m l (s + 1 + j) o ho hl hIM
      rw [show s + 1 + (j : ℤ) - 1 = s + j by ring] at he
      rw [hdisc, ho]
      obtain ⟨h1, h2⟩ := consume_top ih1 o y l' he
      have hr : ((window X m (s + j)).step o.toSym).burgers = l' := by
        rw [step_toSym]; simp only [Reduced.fill, he]
      refine ⟨by rw [hr]; exact h2, by rw [h1]; linarith⟩

/-! ### Measure-theoretic tools -/

/-- Translation by `s`. -/
def shiftBy (s : ℤ) (X : Seq) : Seq := fun i => X (i + s)

lemma mp_shiftBy (p : unitInterval) (s : ℤ) : MeasurePreserving (shiftBy s) (mu p) (mu p) := by
  refine ⟨measurable_pi_iff.2 (fun n => measurable_pi_apply (n + s)), ?_⟩
  unfold mu
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => symLaw p)
    (f := fun n : ℤ => n + s) (add_left_injective s)

lemma seg_shift (X : Seq) (s : ℤ) (j : ℕ) :
    segment (shiftBy s X) 1 (j : ℤ) = segment X (s + 1) (s + j) := by
  rw [segment_eq_range, segment_eq_range, show ((j : ℤ) - 1 + 1).toNat = j by omega,
    show (s + (j : ℤ) - (s + 1) + 1).toNat = j by omega]
  apply List.map_congr_left
  intro i _
  simp only [shiftBy]
  congr 1; ring

/-- `A` depends only on the coordinates in `T`. -/
def DepOn (T : Finset ℤ) (A : Set Seq) : Prop :=
  ∀ X X' : Seq, (∀ i ∈ T, X i = X' i) → (X ∈ A ↔ X' ∈ A)

/-- The coordinates in `T`. -/
def proj (T : Finset ℤ) (X : Seq) : T → Sym := fun i => X i

/-- A sequence with given coordinates on `T`. -/
def extT (T : Finset ℤ) (v : T → Sym) : Seq := fun i => if h : i ∈ T then v ⟨i, h⟩ else .flex

lemma proj_extT (T : Finset ℤ) (X : Seq) : ∀ i ∈ T, extT T (proj T X) i = X i :=
  fun i hi => by simp [extT, proj, hi]

lemma DepOn.eq_preimage {T : Finset ℤ} {A : Set Seq} (hA : DepOn T A) :
    A = proj T ⁻¹' {v | extT T v ∈ A} := by
  ext X
  exact hA X (extT T (proj T X)) (fun i hi => (proj_extT T X i hi).symm)

lemma measurable_proj (T : Finset ℤ) : Measurable (proj T) :=
  measurable_pi_iff.2 (fun i => measurable_pi_apply _)

lemma DepOn.measurableSet {T : Finset ℤ} {A : Set Seq} (hA : DepOn T A) : MeasurableSet A := by
  rw [hA.eq_preimage]; exact measurable_proj T (Set.to_countable _).measurableSet

lemma indep_inter (p : unitInterval) {S T : Finset ℤ} (hST : Disjoint S T) {A B : Set Seq}
    (hA : DepOn S A) (hB : DepOn T B) : mu p (A ∩ B) = mu p A * mu p B := by
  have hi : iIndepFun (fun (i : ℤ) (X : Seq) => X i) (mu p) := by
    unfold mu
    exact iIndepFun_infinitePi (P := fun _ : ℤ => symLaw p) (X := fun _ => id)
      (fun _ => measurable_id)
  have h := hi.indepFun_finset S T hST (fun i => measurable_pi_apply i)
  rw [hA.eq_preimage, hB.eq_preimage]
  exact h.measure_inter_preimage_eq_mul _ _ (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet

lemma depOn_Phi (L : ℕ) (S₀ : EStack) (P : ℤ → Prop) :
    DepOn (Finset.Icc (1 : ℤ) L) {X | ∃ j ≤ L, P (S₀.Dfrom X j - S₀.tip.1)} := by
  intro X X' h
  have hseg : ∀ j ≤ L, segment X 1 (j : ℤ) = segment X' 1 j := by
    intro j hj
    rw [segment_eq_range, segment_eq_range]
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.1 hi
    apply h; simp only [Finset.mem_Icc]; omega
  simp only [Set.mem_ofPred_eq, EStack.Dfrom]
  constructor
  · rintro ⟨j, hj, hP⟩; exact ⟨j, hj, by rwa [← hseg j hj]⟩
  · rintro ⟨j, hj, hP⟩; exact ⟨j, hj, by rwa [hseg j hj]⟩

/-- The good event: every order in `(s, s+L]` is matched to a burger at a position `≥ s - M`. -/
def Gset (s : ℤ) (M L : ℕ) : Set Seq :=
  {X | ∀ k : ℕ, k < L → (X (s + 1 + k)).isBurger = false →
    ∃ l, s - M ≤ l ∧ IsMatch X l (s + 1 + k)}

lemma measurableSet_Gset (s : ℤ) (M L : ℕ) : MeasurableSet (Gset s M L) := by
  unfold Gset
  refine measurableSet_setOfPred.2 (Measurable.forall fun k => Measurable.imp measurable_const
    (Measurable.imp ?_ (Measurable.exists fun l =>
      measurable_const.and (Var.measurable_isMatch _ _))))
  exact (measurable_of_countable (fun t : Sym => t.isBurger = false)).comp (measurable_pi_apply _)

lemma Gset_mono (s : ℤ) (L : ℕ) : Monotone (fun M => Gset s M L) := by
  intro M M' h X hX k hk hb
  obtain ⟨l, hl, h'⟩ := hX k hk hb
  exact ⟨l, by omega, h'⟩

lemma exists_Gset (X : Seq) (hX : ∀ m : ℤ, ∃ n, phi X m = some n ∧ phi X n = some m) (s : ℤ) :
    ∀ L : ℕ, ∃ M : ℕ, X ∈ Gset s M L := by
  intro L
  induction L with
  | zero => exact ⟨0, fun k hk => by omega⟩
  | succ L ih =>
    obtain ⟨M, hM⟩ := ih
    by_cases hb : (X (s + 1 + L)).isBurger = false
    · obtain ⟨n, hn, -⟩ := hX (s + 1 + L)
      have hIM : IsMatch X n (s + 1 + L) := by
        rcases Var.phi_some hn with h | h
        · rw [burger_of_source h] at hb; exact absurd hb (by simp)
        · exact h
      refine ⟨max M (s - n).toNat, fun k hk hbk => ?_⟩
      have h1 := le_max_left M (s - n).toNat
      have h2 := le_max_right M (s - n).toNat
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · obtain ⟨l, hl, h⟩ := hM k hk hbk
        exact ⟨l, by omega, h⟩
      · exact ⟨n, by omega, hIM⟩
    · refine ⟨M, fun k hk hbk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact hM k hk hbk
      · exact absurd hbk hb

/-- The block estimate: `translateprob` transferred to `𝒟` on a block `[s, s+L]`. -/
lemma block_bound (p : unitInterval) (C₁ C₂ : ℝ)
    (htp : ∀ S₀ : EStack, S₀.Valid → ∀ a : ℝ, 0 < a → ∀ n : ℕ, 1 ≤ n →
        mu p {X | ∃ j ≤ n, a * Real.sqrt n < |((S₀.Dfrom X j - S₀.tip.1 : ℤ) : ℝ)|} ≤
          ENNReal.ofReal (C₁ * Real.exp (-C₂ * a)))
    (s : ℤ) (L : ℕ) (hL : 1 ≤ L) (a : ℝ) (ha : 0 < a) :
    mu p {X | ∃ j ≤ L, a * Real.sqrt L < |((Dwalk X (s + j) - Dwalk X s : ℤ) : ℝ)|} ≤
      ENNReal.ofReal (C₁ * Real.exp (-C₂ * a)) := by
  set c := ENNReal.ofReal (C₁ * Real.exp (-C₂ * a)) with hc
  set A := {X : Seq | ∃ j ≤ L, a * Real.sqrt L < |((Dwalk X (s + j) - Dwalk X s : ℤ) : ℝ)|}
    with hA
  let Φ : EStack → Set Seq := fun S₀ =>
    {X | ∃ j ≤ L, a * Real.sqrt L < |((S₀.Dfrom X j - S₀.tip.1 : ℤ) : ℝ)|}
  let B : ℕ → Set Seq := fun M =>
    {X | shiftBy s X ∈ Φ (topStack (window X (s - M) s).burgers)}
  have h1 : ∀ M : ℕ, A ∩ Gset s M L ⊆ B M := by
    rintro M X ⟨⟨j, hj, hlt⟩, hG⟩
    have hbr := (bridge X s (s - M) (by omega) L hG _ (topStack_agree _) j hj).2
    refine ⟨j, hj, ?_⟩
    have : ((topStack (window X (s - M) s).burgers).Dfrom (shiftBy s X) j -
        (topStack (window X (s - M) s).burgers).tip.1 : ℤ) = Dwalk X (s + j) - Dwalk X s := by
      unfold EStack.Dfrom; rw [seg_shift]; exact hbr
    rw [this]; exact hlt
  have h2 : ∀ M : ℕ, mu p (B M) ≤ c := by
    intro M
    let Ss : Finset ℤ := Finset.Icc (s - M) s
    let Ts : Finset ℤ := Finset.Icc (s + 1) (s + L)
    have hST : Disjoint Ss Ts := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      simp only [Ss, Ts, Finset.mem_Icc] at hi hi'
      omega
    let w : (Ss → Sym) → EStack := fun v => topStack (window (extT Ss v) (s - M) s).burgers
    have hwin : ∀ X, window X (s - M) s = window (extT Ss (proj Ss X)) (s - M) s := by
      intro X
      unfold window
      congr 1
      rw [segment_eq_range, segment_eq_range]
      apply List.map_congr_left
      intro i hi
      have hi' := List.mem_range.1 hi
      rw [proj_extT]
      simp only [Ss, Finset.mem_Icc]
      omega
    have hsub : B M ⊆ ⋃ v, (proj Ss ⁻¹' {v} ∩ shiftBy s ⁻¹' Φ (w v)) := by
      intro X hX
      refine Set.mem_iUnion.2 ⟨proj Ss X, rfl, ?_⟩
      show shiftBy s X ∈ Φ (topStack (window (extT Ss (proj Ss X)) (s - M) s).burgers)
      rw [← hwin]; exact hX
    have hdepΦ : ∀ v, DepOn (Finset.Icc (1 : ℤ) L) (Φ (w v)) := fun v =>
      depOn_Phi L (w v) (fun z => a * Real.sqrt L < |(z : ℝ)|)
    have hΦ : ∀ v, mu p (shiftBy s ⁻¹' Φ (w v)) ≤ c := by
      intro v
      rw [(mp_shiftBy p s).measure_preimage (hdepΦ v).measurableSet.nullMeasurableSet]
      exact htp (w v) (topStack_valid _) a ha L hL
    have hdepT : ∀ v, DepOn Ts (shiftBy s ⁻¹' Φ (w v)) := by
      intro v X X' h
      exact hdepΦ v (shiftBy s X) (shiftBy s X') (fun i hi => by
        simp only [Finset.mem_Icc] at hi
        exact h (i + s) (by simp only [Ts, Finset.mem_Icc]; omega))
    have hdepS : ∀ v, DepOn Ss (proj Ss ⁻¹' {v}) := by
      intro v X X' h
      have : proj Ss X = proj Ss X' := funext fun i => h i i.2
      simp only [Set.mem_preimage, this]
    calc mu p (B M) ≤ mu p (⋃ v, (proj Ss ⁻¹' {v} ∩ shiftBy s ⁻¹' Φ (w v))) := measure_mono hsub
      _ ≤ ∑ v, mu p (proj Ss ⁻¹' {v} ∩ shiftBy s ⁻¹' Φ (w v)) := measure_iUnion_fintype_le _ _
      _ = ∑ v, mu p (proj Ss ⁻¹' {v}) * mu p (shiftBy s ⁻¹' Φ (w v)) :=
          Finset.sum_congr rfl (fun v _ => indep_inter p hST (hdepS v) (hdepT v))
      _ ≤ ∑ v, mu p (proj Ss ⁻¹' {v}) * c :=
          Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hΦ v) zero_le)
      _ = (∑ v, mu p (proj Ss ⁻¹' {v})) * c := (Finset.sum_mul _ _ _).symm
      _ = c := by
          rw [sum_measure_preimage_singleton _
            (fun y _ => measurable_proj Ss (measurableSet_singleton y))]
          simp
  have h3 : ∀ M : ℕ, mu p A ≤ c + mu p (Gset s M L)ᶜ := fun M =>
    (measure_le_inter_add_sdiff _ A (Gset s M L)).trans
      (add_le_add ((measure_mono (h1 M)).trans (h2 M)) (measure_mono (fun X hX => hX.2)))
  have h4 : Tendsto (fun M => mu p (Gset s M L)ᶜ) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := mu p) (s := fun M => (Gset s M L)ᶜ)
      (fun M => (measurableSet_Gset s M L).compl.nullMeasurableSet)
      (fun M M' h => Set.compl_subset_compl.2 (Gset_mono s L h)) ⟨0, measure_ne_top _ _⟩
    have h0 : mu p (⋂ M, (Gset s M L)ᶜ) = 0 := by
      refine measure_mono_null (fun X hX => ?_) (ae_iff.1 (allmatched p))
      simp only [Set.mem_ofPred_eq]
      intro hP
      obtain ⟨M, hM⟩ := exists_Gset X hP s L
      exact (Set.mem_iInter.1 hX M) hM
    rw [h0] at this
    exact this
  have h5 : Tendsto (fun M => c + mu p (Gset s M L)ᶜ) atTop (𝓝 (c + 0)) :=
    tendsto_const_nhds.add h4
  rw [add_zero] at h5
  exact ge_of_tendsto' h5 h3

/-! ### Mean, measurability, Chebyshev -/

lemma Dwalk_swap (X : Seq) (n : ℤ) : Dwalk (swapSeq X) n = -Dwalk X n := by
  unfold Dwalk walk
  simp only [Var.Y_swap, Var.disc_swap, Finset.sum_neg_distrib]
  split_ifs <;> ring

lemma measurable_Dwalk (s : ℕ) : Measurable (fun X : Seq => (Dwalk X s : ℝ)) := by
  have e : (fun X : Seq => (Dwalk X s : ℝ)) =
      fun X => ∑ k ∈ Finset.Ioc (0 : ℤ) s, (((Y X k).disc : ℤ) : ℝ) := by
    funext X; simp [Dwalk, walk]
  rw [e]
  exact Finset.measurable_sum _ (fun k _ =>
    (measurable_of_countable (fun t : Sym => ((t.disc : ℤ) : ℝ))).comp (Var.measurable_Y k))

lemma integral_Dwalk (p : unitInterval) (s : ℕ) : ∫ X, (Dwalk X s : ℝ) ∂(mu p) = 0 := by
  have := (Var.mp_swap p).integral_comp Var.measurableEmbedding_swap (fun X => (Dwalk X s : ℝ))
  simp only [Dwalk_swap, Int.cast_neg, integral_neg] at this
  linarith

lemma memLp_Dwalk (p : unitInterval) (s : ℕ) : MemLp (fun X => (Dwalk X s : ℝ)) 2 (mu p) :=
  MemLp.of_bound (measurable_Dwalk s).aestronglyMeasurable s
    (Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs]; exact_mod_cast abs_Dwalk_le X s)

lemma cheb (p : unitInterval) (s : ℕ) (c : ℝ) (hc : 0 < c) :
    mu p {X | c ≤ |(Dwalk X s : ℝ)|} ≤ ENNReal.ofReal (varD p s / c ^ 2) := by
  have := meas_ge_le_variance_div_sq (memLp_Dwalk p s) hc
  simp only [integral_Dwalk, sub_zero] at this
  exact this

lemma tendsto_K_exp (c : ℝ) (hc : 0 < c) :
    Tendsto (fun K : ℕ => (K : ℝ) * Real.exp (-(c * Real.sqrt K))) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h2 : Tendsto (fun K : ℕ => c * Real.sqrt K) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have h3 := (h1.comp h2).div_const (c ^ 2)
  rw [zero_div] at h3
  refine h3.congr (fun K => ?_)
  simp only [Function.comp_apply]
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

end Sheffield.Proved.IS

namespace Sheffield.Proved
open Sheffield

/-- **L14** (`l.zerovariancemeansmaximumdnsmall`, l.704), from the statement of L11
(`translateprob`, proved in `Tails.lean`, which cannot be imported here: see the module
docstring of this section). -/
theorem zerovariancemeansmaximumdnsmall_of_translateprob (p : unitInterval)
    (htp : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ S₀ : EStack, S₀.Valid → ∀ a : ℝ, 0 < a →
      ∀ n : ℕ, 1 ≤ n →
        mu p {X | ∃ j ≤ n, a * Real.sqrt n < |((S₀.Dfrom X j - S₀.tip.1 : ℤ) : ℝ)|} ≤
          ENNReal.ofReal (C₁ * Real.exp (-C₂ * a)))
    (h : (fun n : ℕ => varD p n) =o[atTop] (fun n : ℕ => (n : ℝ))) (t : ℝ) (ht : 0 < t) :
    TendstoInMeasure (mu p) (fun (n : ℕ) X => (maxAbsD X n t : ℝ) / Real.sqrt n) atTop
      (fun _ => 0) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hTP⟩ := htp
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨r, hr, hrη⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ η := by
    by_cases hη' : η = ⊤
    · exact ⟨1, one_pos, by rw [hη']; exact le_top⟩
    · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' hη', by rw [ENNReal.ofReal_toReal hη']⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = C₂ * (ε / (2 * Real.sqrt (2 * t))) := ⟨_, rfl⟩
  have hc₀pos : 0 < c₀ := by rw [hc₀]; positivity
  obtain ⟨K, hK1, hK⟩ : ∃ K : ℕ, 1 ≤ K ∧
      (K : ℝ) * Real.exp (-(c₀ * Real.sqrt K)) < r / (2 * C₁) := by
    have := (IS.tendsto_K_exp c₀ hc₀pos).eventually (Iio_mem_nhds (show (0 : ℝ) < r / (2 * C₁) by positivity))
    exact ((eventually_ge_atTop 1).and this).exists
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = r * ε ^ 2 / (16 * K * t) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; positivity
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ℕ, ∀ s ≥ S₀, varD p s ≤ δ * s := by
    have := h.def hδpos
    rw [Filter.eventually_atTop] at this
    obtain ⟨S₀, hS⟩ := this
    refine ⟨S₀, fun s hs => ?_⟩
    have := hS s hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast] at this
    exact (le_abs_self _).trans this
  rw [Filter.eventually_atTop]
  refine ⟨⌈(2 * S₀ / ε + 1) ^ 2 + (1 + K) / t + 1⌉₊, fun n hn => ?_⟩
  have hn' : (2 * S₀ / ε + 1) ^ 2 + (1 + K) / t + 1 ≤ (n : ℝ) := Nat.ceil_le.1 hn
  have hsq0 : (0 : ℝ) ≤ (2 * S₀ / ε + 1) ^ 2 := sq_nonneg _
  have hKt : (0 : ℝ) ≤ (1 + K) / t := by positivity
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hnt : 1 + (K : ℝ) ≤ n * t := by
    have : (1 + K) / t ≤ n := by linarith
    rwa [div_le_iff₀ ht] at this
  have hS₀lt : (S₀ : ℝ) < ε * Real.sqrt n / 2 := by
    have h1 : 2 * S₀ / ε + 1 ≤ Real.sqrt n :=
      (Real.le_sqrt (by positivity) (by linarith)).2 (by linarith)
    have h2 : ε * (2 * S₀ / ε + 1) = 2 * S₀ + ε := by field_simp
    nlinarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈(n : ℝ) * t⌉₊ := ⟨_, rfl⟩
  have hNle : (N : ℝ) < n * t + 1 := by rw [hN]; exact Nat.ceil_lt_add_one (by positivity)
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = N / K + 1 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hLdef]; exact Nat.le_add_left 1 _
  have hLpos : 0 < L := hL1
  have hNKL : N < K * L := by rw [hLdef]; exact Nat.lt_mul_div_succ N (by omega)
  have hKL : (K : ℝ) * L ≤ 2 * n * t := by
    have h1 : K * L ≤ N + K := by
      rw [hLdef, Nat.mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le N K) K
    have h2 : ((K * L : ℕ) : ℝ) ≤ N + K := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hLreal : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.2 hLreal
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ε * Real.sqrt n / (2 * Real.sqrt L) := ⟨_, rfl⟩
  have hapos : 0 < a := by rw [ha]; positivity
  have haL : a * Real.sqrt L = ε * Real.sqrt n / 2 := by rw [ha]; field_simp
  have hexp : -C₂ * a ≤ -(c₀ * Real.sqrt K) := by
    have hsq : Real.sqrt K * Real.sqrt L ≤ Real.sqrt (2 * t) * Real.sqrt n := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2t : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.2 (by positivity)
    have hge : ε * Real.sqrt K / (2 * Real.sqrt (2 * t)) ≤ a := by
      rw [ha, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hsq, hε]
    have : c₀ * Real.sqrt K = C₂ * (ε * Real.sqrt K / (2 * Real.sqrt (2 * t))) := by
      rw [hc₀]; ring
    rw [this]
    nlinarith [hge, hC₂]
  -- the events
  let E1 : ℕ → Set Seq := fun k =>
    {X | ε * Real.sqrt n / 2 ≤ |(Dwalk X ((k * L : ℕ) : ℤ) : ℝ)|}
  let E2 : ℕ → Set Seq := fun k =>
    {X | ∃ j ≤ L, a * Real.sqrt L <
      |((Dwalk X (((k * L : ℕ) : ℤ) + j) - Dwalk X ((k * L : ℕ) : ℤ) : ℤ) : ℝ)|}
  have hsub : {X | ε ≤ dist ((maxAbsD X n t : ℝ) / Real.sqrt n) ((fun _ => (0 : ℝ)) X)} ⊆
      ⋃ k ∈ Finset.range K, (E1 k ∪ E2 k) := by
    intro X hX
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hX
    have hM : ε * Real.sqrt n ≤ (maxAbsD X n t : ℝ) := by
      rw [abs_of_nonneg (by positivity), le_div_iff₀ hsqrt] at hX; exact hX
    unfold maxAbsD at hM
    rw [← hN] at hM
    have hne : (Finset.Ico 1 N).Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      rw [hc, Finset.sup_empty] at hM
      simp only [Nat.bot_eq_zero, Nat.cast_zero] at hM
      nlinarith
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup _ hne (fun j : ℕ => (Dwalk X j).natAbs)
    have hDj : ε * Real.sqrt n ≤ |(Dwalk X j : ℝ)| := by
      have key : (((Dwalk X j).natAbs : ℕ) : ℝ) = |(Dwalk X j : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [← key, ← hjeq]; exact hM
    have hjN : j < N := (Finset.mem_Ico.1 hj).2
    have hjk : j = j / L * L + j % L := (Nat.div_add_mod' j L).symm
    have hkK : j / L < K := (Nat.div_lt_iff_lt_mul hLpos).2 (lt_trans hjN hNKL)
    have hiL : j % L < L := Nat.mod_lt _ hLpos
    refine Set.mem_iUnion₂.2 ⟨j / L, Finset.mem_range.2 hkK, ?_⟩
    by_cases h1 : ε * Real.sqrt n / 2 ≤ |(Dwalk X ((j / L * L : ℕ) : ℤ) : ℝ)|
    · exact Or.inl h1
    · right
      refine ⟨j % L, hiL.le, ?_⟩
      have e : ((j / L * L : ℕ) : ℤ) + ((j % L : ℕ) : ℤ) = (j : ℤ) := by
        rw [← Nat.cast_add, ← hjk]
      rw [e, haL, Int.cast_sub]
      push Not at h1
      have := abs_sub_abs_le_abs_sub (Dwalk X j : ℝ) (Dwalk X ((j / L * L : ℕ) : ℤ) : ℝ)
      linarith
  have hE1 : ∀ k < K, mu p (E1 k) ≤ ENNReal.ofReal (r / (2 * K)) := by
    intro k hk
    by_cases hs : k * L < S₀
    · have : E1 k = ∅ := by
        ext X
        simp only [E1, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have h1 := IS.abs_Dwalk_le X (k * L)
        have h2 : ((k * L : ℕ) : ℝ) < S₀ := by exact_mod_cast hs
        have h3 : |(Dwalk X ((k * L : ℕ) : ℤ) : ℝ)| ≤ ((k * L : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      rw [this, measure_empty]; exact zero_le
    · push Not at hs
      refine (IS.cheb p (k * L) _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hv := hS₀ (k * L) hs
      have hkl : ((k * L : ℕ) : ℝ) ≤ 2 * n * t := by
        have : k * L ≤ K * L := Nat.mul_le_mul_right _ hk.le
        have : ((k * L : ℕ) : ℝ) ≤ ((K * L : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this ⊢
        linarith
      rw [div_le_iff₀ (by positivity)]
      calc varD p (k * L) ≤ δ * ((k * L : ℕ) : ℝ) := hv
        _ ≤ δ * (2 * n * t) := by gcongr
        _ = r / (2 * K) * (ε * Real.sqrt n / 2) ^ 2 := by
          rw [hδ, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
          field_simp
          ring
  have hE2 : ∀ k, mu p (E2 k) ≤ ENNReal.ofReal (C₁ * Real.exp (-(c₀ * Real.sqrt K))) := by
    intro k
    refine (IS.block_bound p C₁ C₂ hTP ((k * L : ℕ) : ℤ) L hL1 a hapos).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hC₁.le
  calc mu p {X | ε ≤ dist ((maxAbsD X n t : ℝ) / Real.sqrt n) ((fun _ => (0 : ℝ)) X)}
      ≤ mu p (⋃ k ∈ Finset.range K, (E1 k ∪ E2 k)) := measure_mono hsub
    _ ≤ ∑ k ∈ Finset.range K, mu p (E1 k ∪ E2 k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range K, (ENNReal.ofReal (r / (2 * K)) +
          ENNReal.ofReal (C₁ * Real.exp (-(c₀ * Real.sqrt K)))) :=
        Finset.sum_le_sum (fun k hk => (measure_union_le _ _).trans
          (add_le_add (hE1 k (Finset.mem_range.1 hk)) (hE2 k)))
    _ = ENNReal.ofReal (K * (r / (2 * K) + C₁ * Real.exp (-(c₀ * Real.sqrt K)))) := by
        rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal r := by
        apply ENNReal.ofReal_le_ofReal
        have e1 : (K : ℝ) * (r / (2 * K)) = r / 2 := by field_simp
        have e2 : (K : ℝ) * (C₁ * Real.exp (-(c₀ * Real.sqrt K))) =
            C₁ * ((K : ℝ) * Real.exp (-(c₀ * Real.sqrt K))) := by ring
        have e3 : C₁ * (r / (2 * C₁)) = r / 2 := by field_simp
        rw [mul_add, e1, e2]
        have := mul_lt_mul_of_pos_left hK hC₁
        linarith
    _ ≤ η := hrη

end Sheffield.Proved
