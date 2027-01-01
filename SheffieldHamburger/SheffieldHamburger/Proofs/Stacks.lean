/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Defs

/-!
# Section 3.4: monotonicity of embedded stacks (L8, L9 core, L12a)
-/

namespace Sheffield.Proved

open EStack

/-! ### Basic path lemmas -/

lemma dx_cases (b : Burger) : b.dx = 1 ∨ b.dx = -1 := by cases b <;> simp [Burger.dx]

lemma dx_of_ne {b b' : Burger} (h : b' ≠ b) : b'.dx = -b.dx := by
  cases b <;> cases b' <;> simp_all [Burger.dx]

lemma pathX_zero (S : EStack) : S.pathX 0 = S.tip.1 := by simp [EStack.pathX]

lemma pathX_succ (S : EStack) (j : ℕ) : S.pathX (j + 1) = S.pathX j - (S.stack j).dx := by
  simp only [EStack.pathX, Finset.sum_range_succ]; ring

lemma push_tip (S : EStack) (b : Burger) : (S.push b).tip = (S.tip.1 + b.dx, S.tip.2 + 1) := rfl
lemma push_stack_zero (S : EStack) (b : Burger) : (S.push b).stack 0 = b := rfl
lemma push_stack_succ (S : EStack) (b : Burger) (i : ℕ) : (S.push b).stack (i + 1) = S.stack i :=
  rfl

lemma push_pathX_zero (S : EStack) (b : Burger) : (S.push b).pathX 0 = S.tip.1 + b.dx := by
  rw [pathX_zero, push_tip]

lemma push_pathX_succ (S : EStack) (b : Burger) (j : ℕ) : (S.push b).pathX (j + 1) = S.pathX j := by
  induction j with
  | zero => rw [pathX_succ, pathX_zero, pathX_zero, push_stack_zero, push_tip]; ring
  | succ j ih => rw [pathX_succ, ih, push_stack_succ, pathX_succ]

/-- The explicit result of consuming the burger at depth `m`. -/
def consAt (S : EStack) (m : ℕ) : EStack :=
  ⟨removeAt S.stack m, (S.tip.1 - (S.stack m).dx, S.tip.2 - 1)⟩

lemma consAt_tip2 (S : EStack) (m : ℕ) : (consAt S m).tip.2 = S.tip.2 - 1 := rfl
lemma consAt_stack (S : EStack) (m i : ℕ) : (consAt S m).stack i = removeAt S.stack m i := rfl

lemma consAt_pathX_le (S : EStack) (m j : ℕ) (hj : j ≤ m) :
    (consAt S m).pathX j = S.pathX j - (S.stack m).dx := by
  induction j with
  | zero => rw [pathX_zero, pathX_zero]; rfl
  | succ j ih =>
    rw [pathX_succ, ih (by omega), pathX_succ]
    have : (consAt S m).stack j = S.stack j := by
      simp [consAt, removeAt, show j < m by omega]
    rw [this]; ring

lemma consAt_pathX_ge (S : EStack) (m j : ℕ) (hj : m ≤ j) :
    (consAt S m).pathX j = S.pathX (j + 1) := by
  induction j, hj using Nat.le_induction with
  | base => rw [consAt_pathX_le S m m le_rfl, pathX_succ]
  | succ j hmj ih =>
    rw [pathX_succ, ih, pathX_succ S (j + 1)]
    have : (consAt S m).stack j = S.stack (j + 1) := by
      simp [consAt, removeAt, show ¬ j < m by omega]
    rw [this]

lemma consume_eq (S : EStack) (P : Burger → Bool) (h : ∃ k, P (S.stack k) = true) :
    ∃ m, P (S.stack m) = true ∧ (∀ i < m, P (S.stack i) = false) ∧
      S.consume P = consAt S m := by
  unfold EStack.consume
  rw [dif_pos h]
  exact ⟨_, Nat.find_spec h, fun i hi => by simpa using Nat.find_min h hi, rfl⟩

/-! ### Validity -/

lemma push_valid {S : EStack} (hS : S.Valid) (b : Burger) : (S.push b).Valid := by
  refine ⟨fun b' N => ?_, ?_⟩
  · obtain ⟨k, hk, hk'⟩ := hS.1 b' N
    exact ⟨k + 1, by omega, hk'⟩
  · have := hS.2
    rw [Int.even_iff] at *
    show (S.tip.1 + b.dx + (S.tip.2 + 1)) % 2 = 0
    rcases dx_cases b with h | h <;> rw [h] <;> omega

lemma consAt_valid {S : EStack} (hS : S.Valid) (m : ℕ) : (consAt S m).Valid := by
  refine ⟨fun b' N => ?_, ?_⟩
  · obtain ⟨k, hk, hk'⟩ := hS.1 b' (N + m + 1)
    refine ⟨k - 1, by omega, ?_⟩
    show removeAt S.stack m (k - 1) = b'
    simp only [removeAt, show ¬ (k - 1 < m) by omega, if_false, show k - 1 + 1 = k by omega, hk']
  · have := hS.2
    rw [Int.even_iff] at *
    show (S.tip.1 - (S.stack m).dx + (S.tip.2 - 1)) % 2 = 0
    rcases dx_cases (S.stack m) with h | h <;> rw [h] <;> omega

lemma step_cases (x : Sym) : (∃ b, x = .burger b) ∨ ∃ o : Demand, x = o.toSym := by
  rcases x with b | b | _
  · exact Or.inl ⟨b, rfl⟩
  · exact Or.inr ⟨.ord b, rfl⟩
  · exact Or.inr ⟨.flex, rfl⟩

lemma step_demand {T : EStack} (hT : T.Valid) (o : Demand) :
    ∃ m, o.fills (T.stack m) = true ∧ (∀ i < m, o.fills (T.stack i) = false) ∧
      T.step o.toSym = consAt T m := by
  have hP : T.step o.toSym = T.consume o.fills := by
    cases o with
    | ord b =>
      show T.consume (· == b) = T.consume (Demand.ord b).fills
      congr 1; funext b'; cases b <;> cases b' <;> rfl
    | flex => rfl
  have hw : ∃ k, o.fills (T.stack k) = true := by
    cases o with
    | ord b =>
      obtain ⟨k, -, hk⟩ := hT.1 b 0
      exact ⟨k, by rw [hk]; cases b <;> rfl⟩
    | flex => exact ⟨0, rfl⟩
  rw [hP]
  exact consume_eq T o.fills hw

lemma step_valid {S : EStack} (hS : S.Valid) (x : Sym) : (S.step x).Valid := by
  rcases step_cases x with ⟨b, rfl⟩ | ⟨o, rfl⟩
  · exact push_valid hS b
  · obtain ⟨m, -, -, h⟩ := step_demand hS o
    rw [h]; exact consAt_valid hS m

lemma run_cons (S : EStack) (x : Sym) (l : List Sym) : S.run (x :: l) = (S.step x).run l := rfl

lemma run_append (S : EStack) (l₁ l₂ : List Sym) : S.run (l₁ ++ l₂) = (S.run l₁).run l₂ := by
  simp [EStack.run, List.foldl_append]

lemma run_valid {S : EStack} (hS : S.Valid) (xs : List Sym) : (S.run xs).Valid := by
  induction xs generalizing S with
  | nil => exact hS
  | cons x xs ih => rw [run_cons]; exact ih (step_valid hS x)

/-! ### Monotonicity -/

lemma parity_pathX {S S' : EStack} (hS : S.Valid) (hS' : S'.Valid) (h2 : S.tip.2 = S'.tip.2) :
    ∀ j, (S'.pathX j - S.pathX j) % 2 = 0 := by
  intro j
  induction j with
  | zero =>
    rw [pathX_zero, pathX_zero]
    have a := hS.2
    have b := hS'.2
    rw [Int.even_iff] at a b
    omega
  | succ j ih =>
    rw [pathX_succ, pathX_succ]
    rcases dx_cases (S.stack j) with h | h <;> rcases dx_cases (S'.stack j) with h' | h' <;>
      rw [h, h'] <;> omega

lemma squeeze (g G : ℕ → ℤ) (j : ℕ) (hg : ∀ i < j, g (i + 1) = g i - 1)
    (hG : ∀ i, G i - 1 ≤ G (i + 1)) (hle : ∀ i, g i ≤ G i) (heq : G j = g j) :
    ∀ i < j, G (i + 1) = G i - 1 := by
  have key : ∀ n ≤ j, G (j - n) = g (j - n) := by
    intro n
    induction n with
    | zero => intro _; simpa using heq
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have e : j - n = (j - (n + 1)) + 1 := by omega
      rw [e] at h1
      have := hg (j - (n + 1)) (by omega)
      have := hG (j - (n + 1))
      have := hle (j - (n + 1))
      omega
  intro i hi
  have h1 := key (j - i) (by omega)
  have h2 := key (j - (i + 1)) (by omega)
  rw [show j - (j - i) = i by omega] at h1
  rw [show j - (j - (i + 1)) = i + 1 by omega] at h2
  rw [h1, h2]; exact hg i hi

lemma push_le {S S' : EStack} (hle : S.le S') (b : Burger) : (S.push b).le (S'.push b) := by
  refine ⟨by rw [push_tip, push_tip]; simp [hle.1], fun j => ?_⟩
  cases j with
  | zero =>
    rw [push_pathX_zero, push_pathX_zero]
    have := hle.2 0
    rw [pathX_zero, pathX_zero] at this
    omega
  | succ j => rw [push_pathX_succ, push_pathX_succ]; exact hle.2 j

lemma consAt_le {S S' : EStack} (hS : S.Valid) (hS' : S'.Valid) (hle : S.le S')
    (P : Burger → Bool) (m M : ℕ) (hm : P (S.stack m) = true)
    (hm' : ∀ i < m, P (S.stack i) = false)
    (hM : P (S'.stack M) = true) (hM' : ∀ i < M, P (S'.stack i) = false) :
    (consAt S m).le (consAt S' M) := by
  refine ⟨by rw [consAt_tip2, consAt_tip2, hle.1], fun j => ?_⟩
  have hpar := parity_pathX hS hS' hle.1 j
  have A := hle.2 j
  have B := hle.2 (j + 1)
  have C1 := pathX_succ S j
  have C2 := pathX_succ S' j
  have D1 := dx_cases (S.stack j)
  have D2 := dx_cases (S'.stack j)
  cases hPC : P .C <;> cases hPH : P .H
  · exfalso
    cases h : S.stack m <;> rw [h] at hm <;> simp_all
  · -- only `H` satisfies `P`
    have fH : ∀ b, P b = true → b.dx = 1 := by
      intro b hb; cases b
      · rw [hPC] at hb; exact absurd hb (by simp)
      · rfl
    have fC : ∀ b, P b = false → b.dx = -1 := by
      intro b hb; cases b
      · rfl
      · rw [hPH] at hb; exact absurd hb (by simp)
    have em := fH _ hm
    have eM := fH _ hM
    rcases le_or_gt j m with hjm | hjm <;> rcases le_or_gt j M with hjM | hjM
    · rw [consAt_pathX_le _ _ _ hjm, consAt_pathX_le _ _ _ hjM, em, eM]; omega
    · rw [consAt_pathX_le _ _ _ hjm, consAt_pathX_ge _ _ _ hjM.le, em]; omega
    · rw [consAt_pathX_ge _ _ _ hjm.le, consAt_pathX_le _ _ _ hjM, eM]
      have hne : S'.pathX j ≠ S.pathX j := by
        intro heq
        have : -S.pathX (m + 1) = -S.pathX m - 1 := squeeze (fun i => -S'.pathX i) (fun i => -S.pathX i) j
          (fun i hi => by
            show -S'.pathX (i + 1) = -S'.pathX i - 1
            have := pathX_succ S' i
            rw [fC _ (hM' i (by omega))] at this
            omega)
          (fun i => by
            show -S.pathX i - 1 ≤ -S.pathX (i + 1)
            have := pathX_succ S i
            rcases dx_cases (S.stack i) with h | h <;> rw [h] at this <;> omega)
          (fun i => by show -S'.pathX i ≤ -S.pathX i; have := hle.2 i; omega)
          (by show -S.pathX j = -S'.pathX j; omega) m hjm
        have h2 := pathX_succ S m
        rw [em] at h2
        omega
      omega
    · rw [consAt_pathX_ge _ _ _ hjm.le, consAt_pathX_ge _ _ _ hjM.le]; exact B
  · -- only `C` satisfies `P`
    have fC : ∀ b, P b = true → b.dx = -1 := by
      intro b hb; cases b
      · rfl
      · rw [hPH] at hb; exact absurd hb (by simp)
    have fH : ∀ b, P b = false → b.dx = 1 := by
      intro b hb; cases b
      · rw [hPC] at hb; exact absurd hb (by simp)
      · rfl
    have em := fC _ hm
    have eM := fC _ hM
    rcases le_or_gt j m with hjm | hjm <;> rcases le_or_gt j M with hjM | hjM
    · rw [consAt_pathX_le _ _ _ hjm, consAt_pathX_le _ _ _ hjM, em, eM]; omega
    · rw [consAt_pathX_le _ _ _ hjm, consAt_pathX_ge _ _ _ hjM.le, em]
      have hne : S'.pathX j ≠ S.pathX j := by
        intro heq
        have : S'.pathX (M + 1) = S'.pathX M - 1 := squeeze (fun i => S.pathX i) (fun i => S'.pathX i) j
          (fun i hi => by
            show S.pathX (i + 1) = S.pathX i - 1
            have := pathX_succ S i
            rw [fH _ (hm' i (by omega))] at this
            omega)
          (fun i => by
            show S'.pathX i - 1 ≤ S'.pathX (i + 1)
            have := pathX_succ S' i
            rcases dx_cases (S'.stack i) with h | h <;> rw [h] at this <;> omega)
          (fun i => hle.2 i) heq M hjM
        have h2 := pathX_succ S' M
        rw [eM] at h2
        omega
      omega
    · rw [consAt_pathX_ge _ _ _ hjm.le, consAt_pathX_le _ _ _ hjM, eM]; omega
    · rw [consAt_pathX_ge _ _ _ hjm.le, consAt_pathX_ge _ _ _ hjM.le]; exact B
  · -- `P` is constantly true, so both consume the top
    have hm0 : m = 0 := by
      by_contra hne
      have := hm' 0 (by omega)
      cases h : S.stack 0 <;> rw [h] at this <;> simp_all
    have hM0 : M = 0 := by
      by_contra hne
      have := hM' 0 (by omega)
      cases h : S'.stack 0 <;> rw [h] at this <;> simp_all
    subst hm0 hM0
    rw [consAt_pathX_ge _ _ _ (Nat.zero_le _), consAt_pathX_ge _ _ _ (Nat.zero_le _)]
    exact B

lemma step_le {S S' : EStack} (hS : S.Valid) (hS' : S'.Valid) (hle : S.le S') (x : Sym) :
    (S.step x).le (S'.step x) := by
  rcases step_cases x with ⟨b, rfl⟩ | ⟨o, rfl⟩
  · exact push_le hle b
  · obtain ⟨m, h1, h2, h3⟩ := step_demand hS o
    obtain ⟨M, h1', h2', h3'⟩ := step_demand hS' o
    rw [h3, h3']
    exact consAt_le hS hS' hle _ m M h1 h2 h1' h2'

/-- **L8** (`l.monotonicity`, l.608): if `S₀ ≤ S̃₀` and both evolve under the same symbols, then
`S_n ≤ S̃_n` for all `n`. -/
theorem _root_.Sheffield.monotonicity (S S' : EStack) (hS : S.Valid) (hS' : S'.Valid) (hle : S.le S')
    (xs : List Sym) : (S.run xs).le (S'.run xs) := by
  induction xs generalizing S S' with
  | nil => exact hle
  | cons x xs ih =>
    rw [run_cons, run_cons]
    exact ih _ _ (step_valid hS x) (step_valid hS' x) (step_le hS hS' hle x)

/-! ### Changing one symbol -/

lemma translate_pathX (S : EStack) (v : ℤ × ℤ) (j : ℕ) :
    (S.translate v).pathX j = S.pathX j + v.1 := by
  simp only [EStack.pathX, EStack.translate, Prod.fst_add]; ring

lemma translate_valid {S : EStack} (hS : S.Valid) (v : ℤ × ℤ) (hv : Even (v.1 + v.2)) :
    (S.translate v).Valid := by
  refine ⟨hS.1, ?_⟩
  have := hS.2
  show Even ((S.tip + v).1 + (S.tip + v).2)
  rw [Prod.fst_add, Prod.snd_add]
  rw [Int.even_iff] at *
  omega

lemma push_translate (S : EStack) (v : ℤ × ℤ) (b : Burger) :
    (S.translate v).push b = (S.push b).translate v := by
  obtain ⟨s, t⟩ := S
  simp only [EStack.push, EStack.translate, EStack.mk.injEq, true_and]
  ext
  · simp only [Prod.fst_add]; ring
  · simp only [Prod.snd_add]; ring

lemma consume_translate (S : EStack) (v : ℤ × ℤ) (P : Burger → Bool) :
    (S.translate v).consume P = (S.consume P).translate v := by
  obtain ⟨s, t⟩ := S
  unfold EStack.consume EStack.translate
  simp only
  split_ifs with h
  · simp only [EStack.mk.injEq, true_and]
    ext
    · simp only [Prod.fst_add]; ring
    · simp only [Prod.snd_add]; ring
  · rfl

lemma step_translate (S : EStack) (v : ℤ × ℤ) (x : Sym) :
    (S.translate v).step x = (S.step x).translate v := by
  rcases x with b | b | _
  · exact push_translate S v b
  · show (S.translate v).consume (· == b) = (S.consume (· == b)).translate v
    exact consume_translate S v _
  · show (S.translate v).consume (fun _ => true) = (S.consume (fun _ => true)).translate v
    exact consume_translate S v _

lemma run_translate (S : EStack) (v : ℤ × ℤ) (xs : List Sym) :
    (S.translate v).run xs = (S.run xs).translate v := by
  induction xs generalizing S with
  | nil => rfl
  | cons x xs ih => rw [run_cons, run_cons, step_translate, ih]

lemma consAt_near (T : EStack) (m j : ℕ) :
    T.pathX j - 1 ≤ (consAt T m).pathX j ∧ (consAt T m).pathX j ≤ T.pathX j + 1 := by
  have hj := pathX_succ T j
  have hd := dx_cases (T.stack j)
  have hm := dx_cases (T.stack m)
  rcases le_or_gt j m with h | h
  · rw [consAt_pathX_le T m j h]; omega
  · rw [consAt_pathX_ge T m j h.le]; omega

lemma push_near (T : EStack) (b : Burger) (j : ℕ) :
    T.pathX j - 1 ≤ (T.push b).pathX j ∧ (T.push b).pathX j ≤ T.pathX j + 1 := by
  cases j with
  | zero => rw [push_pathX_zero, pathX_zero]; have := dx_cases b; omega
  | succ j =>
    rw [push_pathX_succ]; have := pathX_succ T j; have := dx_cases (T.stack j); omega

lemma step_near {T : EStack} (hT : T.Valid) (x : Sym) (j : ℕ) :
    T.pathX j - 1 ≤ (T.step x).pathX j ∧ (T.step x).pathX j ≤ T.pathX j + 1 := by
  rcases step_cases x with ⟨b, rfl⟩ | ⟨o, rfl⟩
  · exact push_near T b j
  · obtain ⟨m, -, -, h⟩ := step_demand hT o
    rw [h]; exact consAt_near T m j

lemma step_tip2 {T : EStack} (hT : T.Valid) (x : Sym) :
    (T.step x).tip.2 = T.tip.2 + x.cnt := by
  rcases step_cases x with ⟨b, rfl⟩ | ⟨o, rfl⟩
  · rfl
  · obtain ⟨m, -, -, h⟩ := step_demand hT o
    rw [h, consAt_tip2]
    have : o.toSym.cnt = -1 := by cases o <;> rfl
    rw [this]; ring

lemma cnt_cases (x : Sym) : x.cnt = 1 ∨ x.cnt = -1 := by
  rcases x with b | b | _ <;> simp [Sym.cnt]

/-- **L9, deterministic core** (proof of `l.condexpbound`, l.624): changing one symbol `X(j)`
changes `𝒟_N` by at most `2`. -/
theorem _root_.Sheffield.dis_change_le_two (S₀ : EStack) (hS₀ : S₀.Valid) (xs : List Sym) (j : ℕ)
    (y : Sym) : |(S₀.run (xs.set j y)).tip.1 - (S₀.run xs).tip.1| ≤ 2 := by
  rcases lt_or_ge j xs.length with hj | hj
  · have e1 : S₀.run xs = ((S₀.run (xs.take j)).step xs[j]).run (xs.drop (j + 1)) := by
      rw [← run_cons, ← run_append, ← List.drop_eq_getElem_cons hj, List.take_append_drop]
    have e2 : S₀.run (xs.set j y) = ((S₀.run (xs.take j)).step y).run (xs.drop (j + 1)) := by
      rw [List.set_eq_take_append_cons_drop, if_pos hj, run_append, run_cons]
    rw [e1, e2]
    have hT : (S₀.run (xs.take j)).Valid := run_valid hS₀ _
    have hA : ((S₀.run (xs.take j)).step xs[j]).Valid := step_valid hT _
    have hB : ((S₀.run (xs.take j)).step y).Valid := step_valid hT _
    have nA := step_near hT xs[j]
    have nB := step_near hT y
    have tA := step_tip2 hT xs[j]
    have tB := step_tip2 hT y
    have cA := cnt_cases xs[j]
    have cB := cnt_cases y
    generalize (S₀.run (xs.take j)) = T at *
    generalize T.step xs[j] = A at *
    generalize T.step y = B at *
    generalize xs.drop (j + 1) = post at *
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = B.tip.2 - A.tip.2 := ⟨_, rfl⟩
    have hδe : Even δ := by
      rcases cA with h | h <;> rcases cB with h' | h'
      · exact ⟨0, by omega⟩
      · exact ⟨-1, by omega⟩
      · exact ⟨1, by omega⟩
      · exact ⟨0, by omega⟩
    have hev : ∀ c : ℤ, Even c → Even (c + δ) := fun c hc => hc.add hδe
    have le1 : (A.translate (-2, δ)).le B := by
      refine ⟨?_, fun k => ?_⟩
      · show (A.tip + (-2, δ)).2 = B.tip.2
        rw [Prod.snd_add]; omega
      · rw [translate_pathX]
        have := nA k; have := nB k
        show A.pathX k + -2 ≤ B.pathX k
        omega
    have le2 : B.le (A.translate (2, δ)) := by
      refine ⟨?_, fun k => ?_⟩
      · show B.tip.2 = (A.tip + (2, δ)).2
        rw [Prod.snd_add]; omega
      · rw [translate_pathX]
        have := nA k; have := nB k
        show B.pathX k ≤ A.pathX k + 2
        omega
    have m1 := (monotonicity _ _ (translate_valid hA _ (hev (-2) ⟨-1, by norm_num⟩)) hB le1
      post).2 0
    have m2 := (monotonicity _ _ hB (translate_valid hA _ (hev 2 ⟨1, by norm_num⟩)) le2
      post).2 0
    rw [run_translate, translate_pathX, pathX_zero, pathX_zero] at m1 m2
    simp only at m1 m2
    rw [abs_le]
    constructor <;> omega
  · rw [List.set_eq_of_length_le hj]; simp

/-! ### The alternating stack and the word-length bound -/

lemma alt_valid (b₀ : Burger) : (EStack.alternating b₀).Valid := by
  refine ⟨fun b N => ?_, ⟨0, rfl⟩⟩
  have he : Even (2 * N) := ⟨N, by ring⟩
  have ho : ¬ Even (2 * N + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨N, rfl⟩
  by_cases h : b = b₀
  · exact ⟨2 * N, by omega, by simp only [EStack.alternating, if_pos he, h]⟩
  · refine ⟨2 * N + 1, by omega, ?_⟩
    simp only [EStack.alternating, if_neg ho]
    cases b <;> cases b₀ <;> simp_all [Burger.swap]

lemma alt_pathX (b₀ : Burger) (k : ℕ) :
    (EStack.alternating b₀).pathX k = if Even k then 0 else -b₀.dx := by
  induction k with
  | zero => simp [pathX_zero, EStack.alternating]
  | succ k ih =>
    rw [pathX_succ, ih]
    simp only [EStack.alternating]
    by_cases hk : Even k
    · have : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
      rw [if_pos hk, if_pos hk, if_neg this]; ring
    · have : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
      rw [if_neg hk, if_neg hk, if_pos this]
      cases b₀ <;> simp [Burger.dx, Burger.swap]

lemma alt_pathX_bound (b₀ : Burger) (k : ℕ) :
    -1 ≤ (EStack.alternating b₀).pathX k ∧ (EStack.alternating b₀).pathX k ≤ 1 := by
  rw [alt_pathX]
  have := dx_cases b₀
  split_ifs <;> omega

lemma top_run (S : EStack) (b : Burger) (t : ℕ) (h : ∀ i < t, S.stack i ≠ b) :
    ∀ n ≤ t, S.pathX n = S.tip.1 + n * b.dx := by
  intro n
  induction n with
  | zero => intro _; simp [pathX_zero]
  | succ n ih =>
    intro hn
    rw [pathX_succ, ih (by omega), dx_of_ne (h n (by omega))]
    push_cast; ring

lemma shift_hyp (a : Burger) (l : List Burger) (s : ℕ → Burger)
    (hs : ∀ i < (a :: l).length, (a :: l)[(a :: l).length - 1 - i]? = some (s i)) :
    (∀ i < l.length, l[l.length - 1 - i]? = some (s i)) ∧ s l.length = a := by
  constructor
  · intro i hi
    have := hs i (by simp only [List.length_cons]; omega)
    rwa [show (a :: l).length - 1 - i = (l.length - 1 - i) + 1 by
      simp only [List.length_cons]; omega, List.getElem?_cons_succ] at this
  · have := hs l.length (by simp)
    rw [show (a :: l).length - 1 - l.length = 0 by simp, List.getElem?_cons_zero] at this
    exact (Option.some_inj.mp this).symm

lemma el_none (P : Burger → Bool) : ∀ (l : List Burger) (s : ℕ → Burger),
    (∀ i < l.length, l[l.length - 1 - i]? = some (s i)) → extractLast P l = none →
    ∀ i < l.length, P (s i) = false := by
  intro l
  induction l with
  | nil => intro s _ _ i hi; simp at hi
  | cons a l ih =>
    intro s hs he i hi
    obtain ⟨hs', hsa⟩ := shift_hyp a l s hs
    cases hl : extractLast P l with
    | some p => simp [extractLast, hl] at he
    | none =>
      simp only [extractLast, hl] at he
      by_cases ha : P a = true
      · rw [if_pos ha] at he; simp at he
      · simp only [List.length_cons] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · exact ih s hs' hl i hi
        · subst hi; rw [hsa]; simpa using ha

lemma el_some (P : Burger → Bool) : ∀ (l : List Burger) (s : ℕ → Burger) (x : Burger)
    (l' : List Burger),
    (∀ i < l.length, l[l.length - 1 - i]? = some (s i)) → extractLast P l = some (x, l') →
    ∃ m < l.length, P (s m) = true ∧ (∀ i < m, P (s i) = false) ∧ l'.length + 1 = l.length ∧
      ∀ i < l'.length, l'[l'.length - 1 - i]? = some (removeAt s m i) := by
  intro l
  induction l with
  | nil => intro s x l' _ he; simp [extractLast] at he
  | cons a l ih =>
    intro s x l' hs he
    obtain ⟨hs', hsa⟩ := shift_hyp a l s hs
    cases hl : extractLast P l with
    | some p =>
      obtain ⟨x', l''⟩ := p
      simp only [extractLast, hl, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨m, hm, h1, h2, h3, h4⟩ := ih s x' l'' hs' hl
      obtain ⟨-, rfl⟩ := he
      refine ⟨m, by simp only [List.length_cons]; omega, h1, h2,
        by simp only [List.length_cons]; omega, ?_⟩
      intro i hi
      simp only [List.length_cons] at hi ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · rw [show l''.length + 1 - 1 - i = (l''.length - 1 - i) + 1 by omega,
          List.getElem?_cons_succ]
        exact h4 i hi
      · subst hi
        rw [show l''.length + 1 - 1 - l''.length = 0 by omega, List.getElem?_cons_zero]
        simp only [removeAt, show ¬ l''.length < m by omega, if_false]
        rw [show l''.length + 1 = l.length by omega, hsa]
    | none =>
      simp only [extractLast, hl] at he
      by_cases ha : P a = true
      · rw [if_pos ha] at he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨-, rfl⟩ := he
        have hn := el_none P l s hs' hl
        refine ⟨l.length, by simp, by rw [hsa]; exact ha, hn, by simp, ?_⟩
        intro i hi
        simp only [removeAt, hi, if_true]
        exact hs' i hi
      · rw [if_neg ha] at he; simp at he

/-- Joint invariant of the alternating-start stack dynamics and the reduced word. -/
def Inv (b₀ : Burger) (d₀ : ℕ) (S : EStack) (r : Reduced) : Prop :=
  S.Valid ∧ S.tip.2 = (r.burgers.length : ℤ) - r.orders.length ∧
  (∀ i < r.burgers.length, r.burgers[r.burgers.length - 1 - i]? = some (S.stack i)) ∧
  r.orders.length ≤ d₀ ∧
  S.pathX (r.burgers.length + (d₀ - r.orders.length)) = (EStack.alternating b₀).pathX d₀ ∧
  ∀ i, S.stack (r.burgers.length + (d₀ - r.orders.length) + i) =
    (EStack.alternating b₀).stack (d₀ + i)

lemma inv_init (b₀ : Burger) (d₀ : ℕ) : Inv b₀ d₀ (EStack.alternating b₀) Reduced.empty := by
  refine ⟨alt_valid b₀, rfl, fun i hi => by simp [Reduced.empty] at hi, by simp [Reduced.empty],
    ?_, ?_⟩
  · simp [Reduced.empty]
  · intro i; simp [Reduced.empty]

lemma consAt_deep (S : EStack) (m t : ℕ) (hmt : m < t) (v : ℤ) (hv : S.pathX t = v)
    (f : ℕ → Burger) (hf : ∀ i, S.stack (t + i) = f i) :
    (consAt S m).pathX (t - 1) = v ∧ ∀ i, (consAt S m).stack (t - 1 + i) = f i := by
  refine ⟨?_, fun i => ?_⟩
  · rw [consAt_pathX_ge _ _ _ (by omega), show t - 1 + 1 = t by omega, hv]
  · rw [consAt_stack]
    simp only [removeAt, show ¬ (t - 1 + i < m) by omega, if_false]
    rw [show t - 1 + i + 1 = t + i by omega, hf]

lemma stk_inv_step (b₀ : Burger) (d₀ : ℕ) (S : EStack) (r : Reduced) (hI : Inv b₀ d₀ S r)
    (hb1 : S.tip.1 + 2 ≤ S.tip.2 + d₀) (hb2 : -S.tip.1 + 2 ≤ S.tip.2 + d₀) (x : Sym) :
    Inv b₀ d₀ (S.step x) (r.step x) := by
  obtain ⟨hV, h2, h3, h4, h5, h6⟩ := hI
  rcases step_cases x with ⟨b, rfl⟩ | ⟨o, rfl⟩
  · refine ⟨push_valid hV b, ?_, ?_, h4, ?_, ?_⟩
    · show S.tip.2 + 1 = ((r.burgers ++ [b]).length : ℤ) - r.orders.length
      rw [List.length_append, List.length_singleton]; push_cast; omega
    · intro i hi
      show (r.burgers ++ [b])[(r.burgers ++ [b]).length - 1 - i]? = some ((S.push b).stack i)
      cases i with
      | zero => simp [push_stack_zero]
      | succ i =>
        have hi' : i < r.burgers.length := by
          simp only [Reduced.step, List.length_append, List.length_singleton] at hi; omega
        rw [List.length_append, List.length_singleton,
          show r.burgers.length + 1 - 1 - (i + 1) = r.burgers.length - 1 - i by omega,
          List.getElem?_append_left (by omega), push_stack_succ]
        exact h3 i hi'
    · show (S.push b).pathX ((r.burgers ++ [b]).length + (d₀ - r.orders.length)) = _
      rw [List.length_append, List.length_singleton,
        show r.burgers.length + 1 + (d₀ - r.orders.length) =
          (r.burgers.length + (d₀ - r.orders.length)) + 1 by omega, push_pathX_succ, h5]
    · intro i
      show (S.push b).stack ((r.burgers ++ [b]).length + (d₀ - r.orders.length) + i) = _
      rw [List.length_append, List.length_singleton,
        show r.burgers.length + 1 + (d₀ - r.orders.length) + i =
          (r.burgers.length + (d₀ - r.orders.length) + i) + 1 by omega, push_stack_succ, h6]
  · obtain ⟨m, hm1, hm2, hm3⟩ := step_demand hV o
    rw [hm3]
    set t := r.burgers.length + (d₀ - r.orders.length) with ht_def
    have ht : (t : ℤ) = S.tip.2 + d₀ := by omega
    have hmt : m < t := by
      by_contra hc
      push_neg at hc
      cases o with
      | flex =>
        have := hm2 0 (by omega)
        simp [Demand.fills] at this
      | ord b =>
        have hne : ∀ i < t, S.stack i ≠ b := by
          intro i hi heq
          have := hm2 i (by omega)
          rw [heq] at this
          cases b <;> simp [Demand.fills] at this
        have hp := top_run S b t hne t le_rfl
        rw [h5] at hp
        have := alt_pathX_bound b₀ d₀
        rcases dx_cases b with hd | hd <;> rw [hd] at hp <;> omega
    have hstep : r.step o.toSym = r.fill o := by cases o <;> rfl
    rw [hstep]
    have hdeep := consAt_deep S m t hmt _ h5 _ h6
    cases hl : extractLast o.fills r.burgers with
    | none =>
      simp only [Reduced.fill, hl]
      have hn := el_none _ r.burgers S.stack h3 hl
      have hnm : r.burgers.length ≤ m := by
        by_contra hc
        push_neg at hc
        rw [hn m hc] at hm1
        exact absurd hm1 (by simp)
      have hidx : r.burgers.length + (d₀ - (r.orders ++ [o]).length) = t - 1 := by
        rw [List.length_append, List.length_singleton]; omega
      refine ⟨consAt_valid hV m, ?_, ?_, ?_, ?_, ?_⟩
      · rw [consAt_tip2, List.length_append, List.length_singleton]; push_cast; omega
      · intro i hi
        have hi' : i < r.burgers.length := hi
        rw [h3 i hi', consAt_stack]
        simp only [removeAt, show i < m by omega, if_true]
      · rw [List.length_append, List.length_singleton]; omega
      · rw [hidx]; exact hdeep.1
      · intro i; rw [hidx]; exact hdeep.2 i
    | some p =>
      obtain ⟨y, l'⟩ := p
      simp only [Reduced.fill, hl]
      obtain ⟨m', hm', g1, g2, g3, g4⟩ := el_some _ r.burgers S.stack y l' h3 hl
      have hmm : m = m' := by
        rcases lt_trichotomy m m' with h | h | h
        · rw [g2 m h] at hm1; exact absurd hm1 (by simp)
        · exact h
        · rw [hm2 m' h] at g1; exact absurd g1 (by simp)
      subst hmm
      have hidx : l'.length + (d₀ - r.orders.length) = t - 1 := by omega
      refine ⟨consAt_valid hV m, ?_, ?_, h4, ?_, ?_⟩
      · show (consAt S m).tip.2 = (l'.length : ℤ) - r.orders.length
        rw [consAt_tip2]; omega
      · intro i hi
        rw [g4 i hi, consAt_stack]
      · rw [hidx]; exact hdeep.1
      · intro i; rw [hidx]; exact hdeep.2 i

lemma reduce_append_single (l : List Sym) (x : Sym) :
    reduce (l ++ [x]) = (reduce l).step x := by
  simp [reduce, List.foldl_append]

lemma inv_all (b₀ : Burger) (d₀ : ℕ) (xs : List Sym)
    (hb : ∀ k < xs.length,
      ((EStack.alternating b₀).run (xs.take k)).tip.1 + 2 ≤
        ((EStack.alternating b₀).run (xs.take k)).tip.2 + d₀ ∧
      -((EStack.alternating b₀).run (xs.take k)).tip.1 + 2 ≤
        ((EStack.alternating b₀).run (xs.take k)).tip.2 + d₀) :
    ∀ k ≤ xs.length, Inv b₀ d₀ ((EStack.alternating b₀).run (xs.take k)) (reduce (xs.take k)) := by
  intro k
  induction k with
  | zero => intro _; simpa [EStack.run, reduce] using inv_init b₀ d₀
  | succ k ih =>
    intro hk
    have hk' : k < xs.length := by omega
    have e : xs.take (k + 1) = xs.take k ++ [xs[k]] := by
      rw [List.take_succ, List.getElem?_eq_getElem hk']; rfl
    rw [e, run_append, reduce_append_single]
    exact stk_inv_step b₀ d₀ _ _ (ih hk'.le) (hb k hk').1 (hb k hk').2 xs[k]

lemma int_bounds (b₀ : Burger) (xs : List Sym) (M : ℝ)
    (h : ∀ k ≤ xs.length, |(((EStack.alternating b₀).run (xs.take k)).tip.1 : ℝ)| ≤ M ∧
      |(((EStack.alternating b₀).run (xs.take k)).tip.2 : ℝ)| ≤ M) :
    ∀ k < xs.length,
      ((EStack.alternating b₀).run (xs.take k)).tip.1 + 2 ≤
        ((EStack.alternating b₀).run (xs.take k)).tip.2 + (⌈2 * M + 2⌉₊ : ℕ) ∧
      -((EStack.alternating b₀).run (xs.take k)).tip.1 + 2 ≤
        ((EStack.alternating b₀).run (xs.take k)).tip.2 + (⌈2 * M + 2⌉₊ : ℕ) := by
  intro k hk
  obtain ⟨h1, h2⟩ := h k hk.le
  rw [abs_le] at h1 h2
  have hd : (2 * M + 2 : ℝ) ≤ (⌈2 * M + 2⌉₊ : ℝ) := Nat.le_ceil _
  constructor
  · have : ((((EStack.alternating b₀).run (xs.take k)).tip.1 + 2 : ℤ) : ℝ) ≤
        ((((EStack.alternating b₀).run (xs.take k)).tip.2 + (⌈2 * M + 2⌉₊ : ℕ) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · have : ((-((EStack.alternating b₀).run (xs.take k)).tip.1 + 2 : ℤ) : ℝ) ≤
        ((((EStack.alternating b₀).run (xs.take k)).tip.2 + (⌈2 * M + 2⌉₊ : ℕ) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this

/-- **L12a, part (a)** (deterministic half of `l.wordlength`, l.690). Start from the alternating
stack. If `|𝒟_k|, |𝒞_k| ≤ M` for all `k ≤ n`, then no burger of `S₀` at depth `≥ 2M + 2` is
consumed. Precisely, let `d₀ = ⌈2M+2⌉`. At every time `k`, the part of the embedded stack `S_k`
below height `-d₀` is exactly the part of `S₀` below depth `d₀`: the same burgers, at the same
positions in the plane. The depth of height `-d₀` in `S_k` is `𝒞_k + d₀`.

FAITHFULNESS NOTE (constant correction): the paper (with `M = a√n/5`) claims that no burger
strictly below height `-2a√n/5` is consumed. Its argument is off by `O(1)`: the bottom of the
consumed burger's edge and the `±1` zigzag of the alternating stack are ignored. We use depth
`2M + 2`, for which the argument goes through. -/
theorem _root_.Sheffield.wordlength_det_stack (b₀ : Burger) (xs : List Sym) (M : ℝ)
    (h : ∀ k ≤ xs.length, |(((EStack.alternating b₀).run (xs.take k)).tip.1 : ℝ)| ≤ M ∧
      |(((EStack.alternating b₀).run (xs.take k)).tip.2 : ℝ)| ≤ M) :
    ∀ k ≤ xs.length,
      let S := (EStack.alternating b₀).run (xs.take k)
      let t := (S.tip.2 + ⌈2 * M + 2⌉₊).toNat
      S.pathX t = (EStack.alternating b₀).pathX ⌈2 * M + 2⌉₊ ∧
        ∀ i : ℕ, S.stack (t + i) = (EStack.alternating b₀).stack (⌈2 * M + 2⌉₊ + i) := by
  intro k hk
  obtain ⟨-, h2, -, h4, h5, h6⟩ := inv_all b₀ _ xs (int_bounds b₀ xs M h) k hk
  dsimp only
  have ht : (((EStack.alternating b₀).run (xs.take k)).tip.2 + (⌈2 * M + 2⌉₊ : ℕ)).toNat =
      (reduce (xs.take k)).burgers.length +
      (⌈2 * M + 2⌉₊ - (reduce (xs.take k)).orders.length) := by
    omega
  rw [ht]
  exact ⟨h5, h6⟩

/-- **L12a, part (b)** (deterministic half of `l.wordlength`, l.690): under the same hypothesis,
`|X(1,i)| ≤ 5M + 6` for all `i ≤ n`.

FAITHFULNESS NOTE (constant correction): the paper claims `|X(1,i)| < a√n = 5M`. The `O(1)`
slack in its argument (see `wordlength_det_stack`) gives `5M + 6`. This makes no difference to
`l.wordlength`, whose constants absorb it. -/
theorem _root_.Sheffield.wordlength_det (b₀ : Burger) (xs : List Sym) (M : ℝ)
    (h : ∀ k ≤ xs.length, |(((EStack.alternating b₀).run (xs.take k)).tip.1 : ℝ)| ≤ M ∧
      |(((EStack.alternating b₀).run (xs.take k)).tip.2 : ℝ)| ≤ M) :
    ∀ i ≤ xs.length, ((reduce (xs.take i)).length : ℝ) ≤ 5 * M + 6 := by
  intro i hi
  have hM0 : (0 : ℝ) ≤ M := by
    have := (h 0 (Nat.zero_le _)).1
    simp only [List.take_zero, EStack.run, List.foldl_nil, EStack.alternating] at this
    simpa using this
  obtain ⟨-, h2, -, h4, -, -⟩ := inv_all b₀ _ xs (int_bounds b₀ xs M h) i hi
  have hlen : ((reduce (xs.take i)).length : ℝ) =
      ((reduce (xs.take i)).orders.length : ℝ) + (reduce (xs.take i)).burgers.length := by
    simp [Reduced.length]
  have h2r : (((EStack.alternating b₀).run (xs.take i)).tip.2 : ℝ) =
      ((reduce (xs.take i)).burgers.length : ℝ) - (reduce (xs.take i)).orders.length := by
    exact_mod_cast h2
  have h4r : ((reduce (xs.take i)).orders.length : ℝ) ≤ (⌈2 * M + 2⌉₊ : ℝ) := by
    exact_mod_cast h4
  have hc : (⌈2 * M + 2⌉₊ : ℝ) < 2 * M + 2 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hM2 := (abs_le.mp (h i hi).2).2
  linarith

end Sheffield.Proved
