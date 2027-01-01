/- Written by Shreya Dhar (repository sheffield-hamburger-lean, commit 0f10972); adapted to Lean 4.34.0-rc2. -/
import SheffieldHamburger.Proofs.Words
import SheffieldHamburger.DefsBlocksMaps

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace Sheffield.Proved
open Sheffield

/-! ## Algebra -/

/-- **U13, part (e)** (l.879): `√q^ℓ = q^{ℓ/2}`. -/
theorem _root_.Sheffield.sqrt_pow_eq_rpow (q : ℝ) (hq : 0 ≤ q) (ℓ : ℕ) :
    Real.sqrt q ^ ℓ = q ^ ((ℓ : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq]
  congr 1; ring

/-- **U13, part (d)** (l.879): for `q > 0`, `p = √q/(2+√q)` iff `2p/(1-p) = √q`. (At `p = 1` both
sides are false, also with Lean's convention `x/0 = 0`.) -/
theorem _root_.Sheffield.p_eq_iff_sqrt_q (p q : ℝ) (hq : 0 < q) :
    p = Real.sqrt q / (2 + Real.sqrt q) ↔ 2 * p / (1 - p) = Real.sqrt q := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  generalize Real.sqrt q = s at hs ⊢
  have h2 : (2 + s) ≠ 0 := by positivity
  constructor
  · intro h
    have h1 : 1 - p = 2 / (2 + s) := by rw [h]; field_simp; ring
    have h3 : 1 - p ≠ 0 := by rw [h1]; positivity
    rw [div_eq_iff h3, h1, h]; field_simp
  · intro h
    have h1 : 1 - p ≠ 0 := by
      intro h0; rw [h0, div_zero] at h; linarith
    rw [div_eq_iff h1] at h
    rw [eq_div_iff h2]; linear_combination h

/-! ## Reduction helpers -/

lemma reduce_append_right_red (a l : List Sym) :
    reduce (a ++ l) = reduce (a ++ (reduce l).toWord) := by
  apply toG_toWord_inj
  simp only [toG_reduce, toG_append]

lemma reduce_append_left_red (l a : List Sym) :
    reduce (l ++ a) = reduce ((reduce l).toWord ++ a) := by
  apply toG_toWord_inj
  simp only [toG_reduce, toG_append]

lemma reduce_append_reduce (u v : List Sym) :
    reduce (u ++ v) = reduce ((reduce u).toWord ++ (reduce v).toWord) := by
  apply toG_toWord_inj
  simp only [toG_reduce, toG_append]

lemma reduce_append_key (a b : List Sym) : reduce (a ++ b) = b.foldl Reduced.step (reduce a) := by
  simp [reduce, List.foldl_append]

lemma foldl_step_toSym (os : List Demand) : ∀ s : Reduced,
    (os.map Demand.toSym).foldl Reduced.step s = os.foldl Reduced.fill s := by
  induction os with
  | nil => intro s; rfl
  | cons o os ih =>
    intro s
    simp only [List.map_cons, List.foldl_cons, step_toSym]
    exact ih _

lemma foldl_burgers_orders (bs : List Burger) : ∀ s : Reduced,
    ((bs.map Sym.burger).foldl Reduced.step s).orders = s.orders := by
  induction bs with
  | nil => intro s; rfl
  | cons b bs ih =>
    intro s
    simp only [List.map_cons, List.foldl_cons]
    rw [ih]; rfl

lemma fold_fill_count (os : List Demand) (hos : Demand.flex ∉ os) : ∀ r : Reduced,
    (os.foldl Reduced.fill r).orders.count (.ord .H) =
        r.orders.count (.ord .H) + (os.count (.ord .H) - r.burgers.count .H) ∧
    (os.foldl Reduced.fill r).burgers.count .H = r.burgers.count .H - os.count (.ord .H) := by
  induction os with
  | nil => intro r; simp
  | cons o os ih =>
    intro r
    have hne : o ≠ Demand.flex := fun h => hos (by subst h; simp)
    have hos' : Demand.flex ∉ os := fun h => hos (List.mem_cons_of_mem _ h)
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih hos' (r.fill o)
    rw [h1, h2]
    rcases fill_cases r o with ⟨hf, hy⟩ | ⟨y, l1, l2, hb, hf, hfy, -⟩
    · rw [hf]
      rcases o with b | _
      · cases b
        · simp [List.count_append, List.count_cons] <;> omega
        · have h0 : r.burgers.count .H = 0 := List.count_eq_zero.2 (fun hm => by
            have := hy _ hm; simp [Demand.fills] at this)
          simp [List.count_append, List.count_cons, h0] <;> omega
      · exact absurd rfl hne
    · rw [hf]
      rw [hb]
      rcases o with b | _
      · cases b <;> cases y <;> simp [Demand.fills] at hfy <;>
          simp [List.count_append, List.count_cons] <;> omega
      · exact absurd rfl hne

/-- **e.deltahm, general form** (l.526, deterministic). If `V̄` has no `F` orders, then the number
of `h` orders in `\overline{UV}` is `max(#h(V̄) - #H(Ū), 0) + #h(Ū)`. -/
theorem _root_.Sheffield.count_ordH_reduce_append (u v : List Sym) (hv : Demand.flex ∉ (reduce v).orders) :
    ((reduce (u ++ v)).orders.count (.ord .H) : ℤ) =
      max (((reduce v).orders.count (.ord .H) : ℤ) - (reduce u).burgers.count .H) 0 +
        (reduce u).orders.count (.ord .H) := by
  rw [reduce_append_reduce, reduce_append_key, reduce_toWord]
  unfold Reduced.toWord
  rw [List.foldl_append, foldl_step_toSym, foldl_burgers_orders]
  obtain ⟨h1, -⟩ := fold_fill_count _ hv (reduce u)
  rw [h1]
  omega

/-! ## Segments -/

lemma segment_append (X : Seq) (a c b : ℤ) (h1 : a ≤ c + 1) (h2 : c ≤ b) :
    segment X a b = segment X a c ++ segment X (c + 1) b := by
  rw [segment_eq_segN X a b, segment_eq_segN X a c, segment_eq_segN X (c + 1) b,
    show (b - a + 1).toNat = (c - a + 1).toNat + (b - (c + 1) + 1).toNat by omega, segN_add]
  have : a + ((c - a + 1).toNat : ℤ) = c + 1 := by omega
  rw [this]

lemma segment_snoc (X : Seq) (a b : ℤ) (h : a ≤ b) :
    segment X a b = segment X a (b - 1) ++ [X b] := by
  rw [segment_append X a (b - 1) b (by omega) (by omega)]
  congr 1
  simp [segment]

/-! ## Left records -/

def HL (X : Seq) (k : ℕ) : ℤ := cntW (segN X (1 - (k : ℤ)) k)

lemma HL_zero (X : Seq) : HL X 0 = 0 := by simp [HL, segN, cntW]

lemma HL_succ (X : Seq) (k : ℕ) : HL X (k + 1) = (X (-(k : ℤ))).cnt + HL X k := by
  unfold HL
  rw [show (1 - ((k + 1 : ℕ) : ℤ)) = -(k : ℤ) by push_cast; ring, segN_succ_left,
    show -(k : ℤ) + 1 = 1 - (k : ℤ) by ring]
  simp [cntW]

lemma cnt_le_one (x : Sym) : x.cnt ≤ 1 := by cases x <;> simp [Sym.cnt]

lemma HL_le (X : Seq) (k : ℕ) : HL X (k + 1) ≤ HL X k + 1 := by
  rw [HL_succ]; have := cnt_le_one (X (-(k : ℤ))); omega

lemma cnt_seg_left (X : Seq) (j : ℕ) : cntW (segment X (-(j : ℤ)) 0) = HL X (j + 1) := by
  unfold HL
  rw [segment_eq_segN, show (1 - ((j + 1 : ℕ) : ℤ)) = -(j : ℤ) by push_cast; ring,
    show (0 - -(j : ℤ) + 1).toNat = j + 1 by omega]

lemma ivt (H : ℕ → ℤ) (h0 : H 0 = 0) (hs : ∀ i, H (i + 1) ≤ H i + 1) :
    ∀ (n : ℕ) (m : ℤ), 0 ≤ m → m ≤ H n → ∃ i ≤ n, H i = m := by
  intro n
  induction n with
  | zero => intro m hm hmn; exact ⟨0, le_rfl, by omega⟩
  | succ n ih =>
    intro m hm hmn
    by_cases h : m ≤ H n
    · obtain ⟨i, hi, e⟩ := ih m hm h
      exact ⟨i, by omega, e⟩
    · exact ⟨n + 1, le_rfl, by have := hs n; omega⟩

lemma cntW_append (a b : List Sym) : cntW (a ++ b) = cntW a + cntW b := by simp [cntW]

/-- At a backward record minimum, `X(-j,0)` has no `F` orders (used implicitly at l.526). -/
theorem _root_.Sheffield.no_flex_at_left_record (X : Seq) (j : ℕ) (h : IsLeftRecord X j) :
    Demand.flex ∉ (window X (-(j : ℤ)) 0).orders := by
  obtain ⟨m, hm, hl⟩ := h
  intro hf
  have hw : Sym.flex ∈ (reduce (segment X (-(j : ℤ)) 0)).toWord := (mem_toWord_flex _).2 hf
  obtain ⟨i, hi, hneg⟩ := flex_neg_prefix _ hw
  have hseg : segment X (-(j : ℤ)) 0 = segN X (-(j : ℤ)) (j + 1) := by
    rw [segment_eq_segN, show (0 - -(j : ℤ) + 1).toNat = j + 1 by omega]
  have htot : cntW (segN X (-(j : ℤ)) (j + 1)) = (m : ℤ) := by
    rw [← hseg]; exact hl.1
  rw [hseg, segN_length] at hi
  rw [hseg, take_segN X _ _ _ hi] at hneg
  have hadd := segN_add X (-(j : ℤ)) i (j + 1 - i)
  rw [show i + (j + 1 - i) = j + 1 by omega] at hadd
  have hi0 : i ≠ 0 := by rintro rfl; simp [segN, cntW] at hneg
  have hHL : HL X (j + 1 - i) = cntW (segN X (-(j : ℤ) + i) (j + 1 - i)) := by
    unfold HL
    rw [show (1 - ((j + 1 - i : ℕ) : ℤ)) = -(j : ℤ) + i by omega]
  have hge : (m : ℤ) ≤ HL X (j + 1 - i) := by
    rw [hHL]
    have := cntW_append (segN X (-(j : ℤ)) i) (segN X (-(j : ℤ) + i) (j + 1 - i))
    rw [← hadd, htot] at this
    omega
  obtain ⟨i', hi', e⟩ := ivt (HL X) (HL_zero X) (HL_le X) (j + 1 - i) m (by omega) hge
  have hi'0 : i' ≠ 0 := by rintro rfl; rw [HL_zero] at e; omega
  have hmem : (i' - 1) ∈ {j : ℕ | cntW (segment X (-(j : ℤ)) 0) = (m : ℤ)} := by
    simp only [Set.mem_setOf_eq]
    rw [cnt_seg_left, Nat.sub_add_cancel (by omega)]; exact e
  have := hl.2 hmem
  omega

/-! ## Record times -/

lemma Ltime_pos (X : Seq) {m : ℕ} (hm : m ≠ 0) :
    Ltime X m = ((sInf {j : ℕ | cntW (segment X (-(j : ℤ)) 0) = (m : ℤ)} : ℕ) : ℤ) := by
  simp [Ltime, hm]

lemma Ltime_zero (X : Seq) : Ltime X 0 = -1 := by simp [Ltime]

lemma Lprev (X : Seq) (m j : ℕ) (hm : 2 ≤ m) (hj : cntW (segment X (-(j : ℤ)) 0) = (m : ℤ)) :
    ∃ j' < j, cntW (segment X (-(j' : ℤ)) 0) = ((m - 1 : ℕ) : ℤ) := by
  rw [cnt_seg_left] at hj
  obtain ⟨i, hi, e⟩ := ivt (HL X) (HL_zero X) (HL_le X) (j + 1) ((m - 1 : ℕ) : ℤ)
    (by omega) (by omega)
  have hi0 : i ≠ 0 := by rintro rfl; rw [HL_zero] at e; omega
  have hij : i ≠ j + 1 := by rintro rfl; omega
  refine ⟨i - 1, by omega, ?_⟩
  rw [cnt_seg_left, Nat.sub_add_cancel (by omega)]; exact e

lemma Ltime_lt (X : Seq) (m : ℕ) (hm : 1 ≤ m)
    (hL : ∃ j : ℕ, cntW (segment X (-(j : ℤ)) 0) = (m : ℤ)) :
    Ltime X (m - 1) < Ltime X m := by
  have hmem := Nat.sInf_mem (s := {j : ℕ | cntW (segment X (-(j : ℤ)) 0) = (m : ℤ)}) hL
  rw [Ltime_pos X (m := m) (by omega)]
  by_cases h1 : m = 1
  · subst h1
    show Ltime X 0 < _
    rw [Ltime_zero]
    omega
  · obtain ⟨j', hj', e'⟩ := Lprev X m _ (by omega) hmem
    rw [Ltime_pos X (by omega : m - 1 ≠ 0)]
    have : sInf {j : ℕ | cntW (segment X (-(j : ℤ)) 0) = ((m - 1 : ℕ) : ℤ)} ≤ j' :=
      Nat.sInf_le e'
    exact_mod_cast lt_of_le_of_lt this hj'

lemma Ltime_ge (X : Seq) (m : ℕ) : -1 ≤ Ltime X m := by
  by_cases h : m = 0
  · subst h; rw [Ltime_zero]
  · rw [Ltime_pos X h]; omega

/-! ## Right records -/

def GR (X : Seq) (k : ℕ) : ℤ := cntW (segN X 1 k)

lemma GR_succ (X : Seq) (k : ℕ) : GR X (k + 1) = GR X k + (X (1 + k)).cnt := by
  unfold GR; rw [segN_succ_right]; simp [cntW]

lemma cnt_seg_right (X : Seq) (j : ℕ) : cntW (segment X 1 (j : ℤ)) = GR X j := by
  unfold GR; rw [segment_one_natCast]

lemma Rtime_pos (X : Seq) {m : ℕ} (hm : m ≠ 0) :
    Rtime X m = ((sInf {j : ℕ | 1 ≤ j ∧ cntW (segment X 1 j) = -(m : ℤ)} : ℕ) : ℤ) := by
  simp [Rtime, hm]

lemma Rtime_zero (X : Seq) : Rtime X 0 = 0 := by simp [Rtime]

lemma Rprev (X : Seq) (m j : ℕ) (hm : 2 ≤ m)
    (hj : 1 ≤ j ∧ cntW (segment X 1 (j : ℤ)) = -(m : ℤ)) :
    ∃ j', 1 ≤ j' ∧ j' < j ∧ cntW (segment X 1 (j' : ℤ)) = -((m - 1 : ℕ) : ℤ) := by
  obtain ⟨hj1, hj2⟩ := hj
  rw [cnt_seg_right] at hj2
  have hs : ∀ i, (fun k => -GR X k) (i + 1) ≤ (fun k => -GR X k) i + 1 := by
    intro i
    simp only [GR_succ]
    have := cnt_ge (X (1 + i))
    omega
  have h0 : (fun k => -GR X k) 0 = 0 := by simp [GR, segN, cntW]
  obtain ⟨i, hi, e0⟩ := ivt (fun k => -GR X k) h0 hs j ((m - 1 : ℕ) : ℤ) (by omega)
    (show ((m - 1 : ℕ) : ℤ) ≤ -GR X j by omega)
  have e : -GR X i = ((m - 1 : ℕ) : ℤ) := e0
  have hi0 : i ≠ 0 := by
    rintro rfl
    have : GR X 0 = 0 := by simp [GR, segN, cntW]
    omega
  have hij : i ≠ j := by rintro rfl; omega
  refine ⟨i, by omega, by omega, ?_⟩
  rw [cnt_seg_right]; omega

lemma Rtime_lt (X : Seq) (m : ℕ) (hm : 1 ≤ m)
    (hR : ∃ j : ℕ, 1 ≤ j ∧ cntW (segment X 1 (j : ℤ)) = -(m : ℤ)) :
    Rtime X (m - 1) < Rtime X m := by
  have hmem := Nat.sInf_mem (s := {j : ℕ | 1 ≤ j ∧ cntW (segment X 1 j) = -(m : ℤ)}) hR
  rw [Rtime_pos X (m := m) (by omega)]
  by_cases h1 : m = 1
  · subst h1
    show Rtime X 0 < _
    rw [Rtime_zero]
    have := hmem.1
    omega
  · obtain ⟨j', hj1, hj', e'⟩ := Rprev X m _ (by omega) hmem
    rw [Rtime_pos X (by omega : m - 1 ≠ 0)]
    have : sInf {j : ℕ | 1 ≤ j ∧ cntW (segment X 1 j) = -((m - 1 : ℕ) : ℤ)} ≤ j' :=
      Nat.sInf_le ⟨hj1, e'⟩
    exact_mod_cast lt_of_le_of_lt this hj'

/-- **U6, part (a)** (l.505-506, deterministic): `X(-L_m, -L_{m-1}-1) = V_{-m} E_{-m}` and
`X(R_{m-1}+1, R_m) = E_m V_m` (as reduced words), when the record times exist. -/
theorem _root_.Sheffield.record_blocks_eq (X : Seq) (m : ℕ) (hm : 1 ≤ m) :
    ((∃ j : ℕ, cntW (segment X (-(j : ℤ)) 0) = (m : ℤ)) →
        window X (-Ltime X m) (-Ltime X (m - 1) - 1) = reduce (Vleft X m :: (Eleft X m).toWord)) ∧
      ((∃ j : ℕ, 1 ≤ j ∧ cntW (segment X 1 j) = -(m : ℤ)) →
        window X (Rtime X (m - 1) + 1) (Rtime X m) = reduce ((Eright X m).toWord ++ [Vright X m])) := by
  constructor
  · intro hL
    have hlt := Ltime_lt X m hm hL
    have hac : -Ltime X m ≤ -Ltime X (m - 1) - 1 := by omega
    show reduce (segment X (-Ltime X m) (-Ltime X (m - 1) - 1)) =
      reduce (X (-Ltime X m) ::
        (reduce (segment X (-Ltime X m + 1) (-Ltime X (m - 1) - 1))).toWord)
    rw [segment_cons X _ _ hac]
    exact reduce_append_right_red [X (-Ltime X m)] _
  · intro hR
    have hlt := Rtime_lt X m hm hR
    show reduce (segment X (Rtime X (m - 1) + 1) (Rtime X m)) =
      reduce ((reduce (segment X (Rtime X (m - 1) + 1) (Rtime X m - 1))).toWord ++
        [X (Rtime X m)])
    rw [segment_snoc X _ _ (by omega)]
    exact reduce_append_left_red _ _

/-- **e.deltahm** (l.526): `H(m) = max{H(m-1) - h_m, 0} + o_m`, where `H(m)` is the number of
hamburger orders in `X(-L_m, 0)`, and `h_m`, `o_m` are the numbers of hamburgers and hamburger
orders in `X(-L_m, -L_{m-1}-1) = \overline{V_{-m} E_{-m}}`.

FAITHFULNESS NOTE: the paper states this for `m > 1`. It also holds at `m = 1` (with
`H(0) = 0`), and we state it for all `m ≥ 1` on the event that `L_m` exists. -/
theorem _root_.Sheffield.deltahm (X : Seq) (m : ℕ) (hm : 1 ≤ m)
    (hL : ∃ j : ℕ, cntW (segment X (-(j : ℤ)) 0) = (m : ℤ)) :
    ((window X (-Ltime X m) 0).orders.count (.ord .H) : ℤ) =
      max (((window X (-Ltime X (m - 1)) 0).orders.count (.ord .H) : ℤ) -
          (leftBlock Ltime X (m - 1)).burgers.count .H) 0 +
        (leftBlock Ltime X (m - 1)).orders.count (.ord .H) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hlt := Ltime_lt X (n + 1) hm hL
  simp only [Nat.add_sub_cancel] at hlt
  have hn1 := Ltime_ge X n
  have hv : Demand.flex ∉ (window X (-Ltime X n) 0).orders := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Ltime_zero, window, segment, reduce, Reduced.empty]
    · have hLn : ∃ j : ℕ, cntW (segment X (-(j : ℤ)) 0) = (n : ℤ) := by
        obtain ⟨j', _, e⟩ := Lprev X (n + 1) _ (by omega)
          (Nat.sInf_mem (s := {j : ℕ | cntW (segment X (-(j : ℤ)) 0) = ((n + 1 : ℕ) : ℤ)}) hL)
        exact ⟨j', by simpa using e⟩
      rw [Ltime_pos X (by omega)]
      apply no_flex_at_left_record
      exact ⟨n, hn, Nat.sInf_mem hLn, fun j hj => Nat.sInf_le hj⟩
  have hc : -Ltime X n - 1 + 1 = -Ltime X n := by ring
  have hsplit : segment X (-Ltime X (n + 1)) 0 =
      segment X (-Ltime X (n + 1)) (-Ltime X n - 1) ++ segment X (-Ltime X n) 0 := by
    have := segment_append X (-Ltime X (n + 1)) (-Ltime X n - 1) 0 (by omega) (by omega)
    rwa [hc] at this
  have key := count_ordH_reduce_append (segment X (-Ltime X (n + 1)) (-Ltime X n - 1))
    (segment X (-Ltime X n) 0) hv
  show ((reduce (segment X (-Ltime X (n + 1)) 0)).orders.count (.ord .H) : ℤ) = _
  rw [hsplit]
  exact key

/-! ## Probability of cylinder words -/

def segSet (N : ℕ) : Finset ℤ := (Finset.range N).image (fun i : ℕ => (1 : ℤ) + i)

lemma ev_eq (N : ℕ) (w : List Sym) (hw : w.length = N) :
    {X : Seq | segN X 1 N = w} =
      Set.pi (segSet N : Set ℤ) (fun j => {w.getD (j - 1).toNat Sym.flex}) := by
  ext X
  simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe, segSet, Finset.mem_image,
    Finset.mem_range, Set.mem_singleton_iff]
  constructor
  · intro h j ⟨i, hi, hij⟩
    subst hij
    have := segN_getElem X 1 N i hi
    rw [h] at this
    have e : (1 + (i : ℤ) - 1).toNat = i := by omega
    rw [e]
    simp [List.getD_eq_getElem?_getD, this]
  · intro h
    apply List.ext_getElem?
    intro i
    by_cases hi : i < N
    · rw [segN_getElem X 1 N i hi]
      have := h (1 + (i : ℤ)) ⟨i, hi, rfl⟩
      have e : (1 + (i : ℤ) - 1).toNat = i := by omega
      rw [e] at this
      rw [this]
      have hi' : i < w.length := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    · rw [List.getElem?_eq_none (by rw [segN_length]; omega), List.getElem?_eq_none (by omega)]

lemma measurableSet_ev (N : ℕ) (w : List Sym) : MeasurableSet {X : Seq | segN X 1 N = w} := by
  by_cases hw : w.length = N
  · rw [ev_eq N w hw]
    exact MeasurableSet.pi (Finset.countable_toSet _) (fun j _ => measurableSet_singleton _)
  · have : {X : Seq | segN X 1 N = w} = ∅ := by
      ext X
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      apply hw
      rw [← h, segN_length]
    rw [this]; exact MeasurableSet.empty

lemma meas_red (N : ℕ) : MeasurableSet {X : Seq | reduce (segN X 1 N) = Reduced.empty} := by
  have : {X : Seq | reduce (segN X 1 N) = Reduced.empty} =
      ⋃ w ∈ {w : List Sym | reduce w = Reduced.empty}, {X : Seq | segN X 1 N = w} := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact hw
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) (fun w _ => measurableSet_ev N w)

lemma prod_range_getD {M : Type*} [CommMonoid M] (g : Sym → M) (w : List Sym) :
    ∏ i ∈ Finset.range w.length, g (w.getD i Sym.flex) = (w.map g).prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, Finset.prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.map_cons, List.prod_cons]
    exact mul_comm _ _

lemma mu_segN (p : unitInterval) (N : ℕ) (w : List Sym) (hw : w.length = N) :
    mu p {X | segN X 1 N = w} = (w.map fun s => symLaw p {s}).prod := by
  rw [ev_eq N w hw]
  unfold mu
  rw [Measure.infinitePi_pi (μ := fun _ : ℤ => symLaw p) (s := segSet N)
    (t := fun j => {w.getD (j - 1).toNat Sym.flex}) (fun j _ => measurableSet_singleton _)]
  unfold segSet
  rw [Finset.prod_image (fun a _ b _ h => by simpa using h)]
  subst hw
  have e : ∀ i : ℕ, (1 + (i : ℤ) - 1).toNat = i := fun i => by omega
  simp only [e]
  exact prod_range_getD (fun s => symLaw p {s}) w

lemma symWeight_nonneg (p : unitInterval) (s : Sym) : 0 ≤ symWeight (p : ℝ) s := by
  have h1 : (p : ℝ) ≤ 1 := p.2.2
  have h0 : (0 : ℝ) ≤ p := p.2.1
  cases s <;> simp only [symWeight] <;> linarith

lemma symLaw_singleton (p : unitInterval) (s : Sym) :
    symLaw p {s} = ENNReal.ofReal (symWeight (p : ℝ) s) := by
  cases s with
  | burger b => cases b <;> simp [symLaw, symWeight, Measure.dirac_apply, Set.indicator]
  | order b => cases b <;> simp [symLaw, symWeight, Measure.dirac_apply, Set.indicator]
  | flex => simp [symLaw, symWeight, Measure.dirac_apply, Set.indicator]

lemma prod_symLaw (p : unitInterval) (w : List Sym) :
    (w.map fun s => symLaw p {s}).prod =
      ENNReal.ofReal ((w.map (symWeight (p : ℝ))).prod) := by
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, symLaw_singleton,
      ENNReal.ofReal_mul (symWeight_nonneg p s)]

def isOrd : Sym → Bool
  | .order _ => true
  | _ => false

lemma weight_prod (p : ℝ) (w : List Sym) :
    (w.map (symWeight p)).prod =
      (1 / 4) ^ (w.countP Sym.isBurger) * ((1 - p) / 4) ^ (w.countP isOrd) *
        (p / 2) ^ (w.count Sym.flex) := by
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [List.map_cons, List.prod_cons, ih]
    cases s <;> simp [symWeight, List.countP_cons, List.count_cons, Sym.isBurger, isOrd, pow_succ]
      <;> ring

lemma len_count (w : List Sym) :
    w.length = w.countP Sym.isBurger + w.countP isOrd + w.count Sym.flex := by
  induction w with
  | nil => simp
  | cons s w ih =>
    cases s <;> simp [List.countP_cons, List.count_cons, Sym.isBurger, isOrd] <;> omega

lemma cnt_sum (w : List Sym) :
    cntW w = (w.countP Sym.isBurger : ℤ) - w.countP isOrd - w.count Sym.flex := by
  induction w with
  | nil => simp [cntW]
  | cons s w ih =>
    have : cntW (s :: w) = s.cnt + cntW w := by simp [cntW]
    rw [this, ih]
    cases s <;> simp [List.countP_cons, List.count_cons, Sym.isBurger, isOrd, Sym.cnt] <;> omega

lemma word_counts (w : List Sym) (n : ℕ) (hlen : w.length = 2 * n)
    (hred : reduce w = Reduced.empty) :
    w.countP Sym.isBurger = n ∧ w.countP isOrd = n - w.count Sym.flex ∧
      w.count Sym.flex ≤ n := by
  have h0 : cntW w = 0 := by
    rw [← cntW_reduce, hred]; simp [Reduced.empty, Reduced.toWord, cntW]
  have h1 := cnt_sum w
  have h2 := len_count w
  omega

lemma seg_two_mul (n : ℕ) (X : Seq) : segment X 1 (2 * (n : ℤ)) = segN X 1 (2 * n) := by
  rw [segment_eq_segN]; congr 1; omega

/-- **U13, part (a)** (from e.pell, l.878): a word `w` of length `2n` with `w̄ = ∅` and `ℓ` symbols
`F` has `μ`-probability `(1/4)^n ((1-p)/4)^{n-ℓ} (p/2)^ℓ` (it has `n` burgers and `n` orders). -/
theorem _root_.Sheffield.prob_segment_eq (p : unitInterval) (n : ℕ) (w : List Sym) (hlen : w.length = 2 * n)
    (hred : reduce w = Reduced.empty) :
    mu p {X | segment X 1 (2 * n) = w} =
      ENNReal.ofReal ((1 / 4) ^ n * ((1 - p) / 4) ^ (n - w.count .flex) *
        (p / 2) ^ w.count .flex) := by
  simp only [seg_two_mul]
  rw [mu_segN p (2 * n) w hlen, prod_symLaw, weight_prod]
  obtain ⟨hb, ho, -⟩ := word_counts w n hlen hred
  rw [hb, ho]

/-- **U13, part (b)** (e.pell, l.878). Fix `p ∈ [0,1)` and `n`. Conditioned on `X(1)…X(2n)` reducing
to `∅`, a word with `ℓ` symbols `F` has probability proportional to `(2p/(1-p))^ℓ`. -/
theorem _root_.Sheffield.fk_weight_word (p : unitInterval) (hp : (p : ℝ) < 1) (n : ℕ) :
    ∃ c : ℝ≥0∞, ∀ w : List Sym, w.length = 2 * n → reduce w = Reduced.empty →
      ProbabilityTheory.cond (mu p) {X | reduce (segment X 1 (2 * n)) = Reduced.empty}
          {X | segment X 1 (2 * n) = w} =
        c * ENNReal.ofReal (2 * p / (1 - p)) ^ w.count .flex := by
  have hms : MeasurableSet {X : Seq | reduce (segment X 1 (2 * n)) = Reduced.empty} := by
    simp only [seg_two_mul]; exact meas_red _
  have h0 : (0 : ℝ) ≤ p := p.2.1
  have hq : 0 < (1 - (p : ℝ)) / 4 := by linarith
  have hne : 1 - (p : ℝ) ≠ 0 := (by linarith : 0 < 1 - (p : ℝ)).ne'
  refine ⟨(mu p {X | reduce (segment X 1 (2 * n)) = Reduced.empty})⁻¹ *
    ENNReal.ofReal ((1 / 4) ^ n * ((1 - p) / 4) ^ n), ?_⟩
  intro w hlen hred
  rw [cond_apply hms]
  have hinter : {X : Seq | reduce (segment X 1 (2 * n)) = Reduced.empty} ∩
      {X | segment X 1 (2 * n) = w} = {X | segment X 1 (2 * n) = w} := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h]; exact hred, h⟩
  have key : ENNReal.ofReal ((1 / 4) ^ n * ((1 - (p : ℝ)) / 4) ^ (n - w.count Sym.flex) *
        ((p : ℝ) / 2) ^ w.count Sym.flex) =
      ENNReal.ofReal ((1 / 4) ^ n * ((1 - (p : ℝ)) / 4) ^ n) *
        ENNReal.ofReal (2 * p / (1 - p)) ^ w.count Sym.flex := by
    have hr : 0 ≤ 2 * (p : ℝ) / (1 - p) := div_nonneg (by linarith) (by linarith)
    rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul
      (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hq.le _))]
    congr 1
    obtain ⟨-, -, hle⟩ := word_counts w n hlen hred
    generalize w.count Sym.flex = ℓ at hle ⊢
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk, Nat.add_sub_cancel_left]
    have e : ((1 - (p : ℝ)) / 4) * (2 * p / (1 - p)) = p / 2 := by
      field_simp <;> ring
    have e2 : ((p : ℝ) / 2) ^ ℓ = ((1 - (p : ℝ)) / 4) ^ ℓ * (2 * p / (1 - p)) ^ ℓ := by
      rw [← mul_pow, e]
    rw [e2]
    ring
  rw [hinter, prob_segment_eq p n w hlen hred, key, mul_assoc]

end Sheffield.Proved
