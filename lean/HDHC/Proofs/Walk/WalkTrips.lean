module

public import HDHC.Statements.Walk.WalkTrips
public import HDHC.Proofs.Walk.WalkTrips.Geometric
public import HDHC.Proofs.Walk.WalkInvariance
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# One lifetime as a geometric number of shorter ones: proof

Target `HDHC.WalkTrips.Stmt`. Clause 1 is `WalkW2.tsum_geomWeight_mul_joinedWeight`. Clause 2 uses
the invariance of the mass under `R_{t₀}`; clauses 3 and 4 follow from it.
-/

public section

open scoped ENNReal NNReal Pointwise

namespace HDHC.WalkW2

variable {ι V : Type*} {W : KilledWalk ι V}

/-! ## Visited cells -/

theorem positions_append (x : V) (l l' : List (WalkStep ι V)) :
    WalkPath.positions x (l ++ l') =
      WalkPath.positions x l ++ (WalkPath.positions (WalkPath.endpoint x l) l').tail := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    have h := ih s.2
    simp only [WalkPath.positions] at h ⊢
    simp only [List.cons_append, List.map_cons, WalkPath.endpoint]
    rw [h]
    rfl

theorem endpoint_mem_positions (x : V) (l : List (WalkStep ι V)) :
    WalkPath.endpoint x l ∈ WalkPath.positions x l := by
  induction l generalizing x with
  | nil => simp [WalkPath.positions, WalkPath.endpoint]
  | cons s l ih => exact List.mem_cons_of_mem _ (ih s.2)

theorem tripStart_cons_succ (x : V) (l : List (WalkStep ι V)) (L : List (List (WalkStep ι V)))
    (i : ℕ) : WalkPath.tripStart x (l :: L) (i + 1) =
      WalkPath.tripStart (WalkPath.endpoint x l) L i := by
  rw [WalkPath.tripStart, List.take_succ_cons, List.flatten_cons, endpoint_append]
  rfl

/-- A cell visited by the joined path is visited by one of the trips. -/
theorem exists_trip_of_mem_visited {I : Type*} (cell : V → I) (x : V)
    (L : List (List (WalkStep ι V))) (hL : L ≠ []) (z : I)
    (hz : z ∈ WalkPath.visited cell x L.flatten) :
    ∃ i < L.length, z ∈ WalkPath.visited cell (WalkPath.tripStart x L i) (L.getD i []) := by
  induction L generalizing x with
  | nil => exact absurd rfl hL
  | cons l L ih =>
    obtain ⟨y, hy, rfl⟩ := hz
    rw [List.flatten_cons, positions_append, List.mem_append] at hy
    rcases hy with hy | hy
    · exact ⟨0, Nat.succ_pos _, y, hy, rfl⟩
    · have hy' := List.mem_of_mem_tail hy
      by_cases h : L = []
      · subst h
        have : y ∈ WalkPath.positions x l := by
          simp [WalkPath.positions] at hy
        exact ⟨0, Nat.succ_pos _, y, this, rfl⟩
      · obtain ⟨i, hi, hz⟩ := ih (WalkPath.endpoint x l) h ⟨y, hy', rfl⟩
        refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
        rw [tripStart_cons_succ]
        exact hz

/-- While the trips before the `i`-th one are good, the start of the trip `i` moves by at most `i`
steps of `Q`. -/
theorem cell_tripStart_mem {G : Type*} [AddCommGroup G] [DecidableEq G] (cell : V → G)
    (Q B : Finset G) (x : V) (L : List (List (WalkStep ι V))) (hx : cell x ∈ B) (i : ℕ)
    (hi : i ≤ L.length)
    (hgood : ∀ k < i, ∀ z ∈ WalkPath.visited cell (WalkPath.tripStart x L k) (L.getD k []),
      z - cell (WalkPath.tripStart x L k) ∈ Q) :
    cell (WalkPath.tripStart x L i) ∈ (fun C => C + Q)^[i] B := by
  induction i with
  | zero => simpa [WalkPath.tripStart, WalkPath.endpoint] using hx
  | succ i ih =>
    have hil : i < L.length := hi
    have h1 := ih hil.le fun k hk => hgood k (Nat.lt_succ_of_lt hk)
    have h2 : WalkPath.tripStart x L (i + 1) =
        WalkPath.endpoint (WalkPath.tripStart x L i) (L.getD i []) := by
      rw [WalkPath.tripStart, WalkPath.tripStart, List.take_succ_eq_append_getElem hil,
        List.flatten_append, endpoint_append, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hil]
      simp
    have h3 : cell (WalkPath.tripStart x L (i + 1)) ∈
        WalkPath.visited cell (WalkPath.tripStart x L i) (L.getD i []) := by
      rw [h2]
      exact ⟨_, endpoint_mem_positions _ _, rfl⟩
    have h4 := hgood i (Nat.lt_succ_self i) _ h3
    rw [Function.iterate_succ_apply']
    refine Finset.mem_add.2 ⟨_, h1, _, h4, ?_⟩
    abel

theorem subset_iterate_add {G : Type*} [AddCommGroup G] [DecidableEq G] (Q B : Finset G)
    (h0 : (0 : G) ∈ Q) {i j : ℕ} (hij : i ≤ j) :
    (fun C => C + Q)^[i] B ⊆ (fun C => C + Q)^[j] B := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j _ ih =>
    refine ih.trans fun a ha => ?_
    rw [Function.iterate_succ_apply']
    exact Finset.mem_add.2 ⟨a, ha, 0, h0, add_zero a⟩

/-- On the good event at most `n |Q|` cells are visited. -/
theorem ncard_visited_le {G : Type*} [AddCommGroup G] [DecidableEq G] (cell : V → G)
    (Q : Finset G) (n : ℕ) (h0 : (0 : G) ∈ Q) (hn : 1 ≤ n) (x : V)
    (L : List (List (WalkStep ι V))) (h : WalkPath.IsGoodTrips cell n Q x L) :
    (WalkPath.visited cell x L.flatten).ncard ≤ n * Q.card := by
  by_cases hL : L = []
  · subst hL
    have hv : WalkPath.visited cell x ([] : List (List (WalkStep ι V))).flatten = {cell x} := by
      ext z
      simp [WalkPath.visited, WalkPath.positions, eq_comm]
    rw [hv, Set.ncard_singleton]
    exact Nat.mul_pos hn (Finset.card_pos.2 ⟨0, h0⟩)
  · set S : Finset G := (Finset.range L.length).biUnion fun i =>
      Q.image fun a => cell (WalkPath.tripStart x L i) + a with hS
    have hsub : WalkPath.visited cell x L.flatten ⊆ (S : Set G) := by
      intro z hz
      obtain ⟨i, hi, hz⟩ := exists_trip_of_mem_visited cell x L hL z hz
      refine Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, Finset.mem_image.2
        ⟨_, h.2 i hi z hz, ?_⟩⟩
      abel
    refine (Set.ncard_le_ncard hsub S.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ Q.card fun i _ => Finset.card_image_le).trans ?_
    rw [Finset.card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ h.1

/-! ## Expectations over the trips -/

theorem lifetimesWeight_eq_zero (W : KilledWalk ι V) (q : ℕ) (x : V)
    (L : List (List (WalkStep ι V))) (h : L.length ≠ q) : W.lifetimesWeight q x L = 0 := by
  induction q generalizing x L with
  | zero =>
    cases L with
    | nil => exact absurd rfl h
    | cons l L => rfl
  | succ q ih =>
    cases L with
    | nil => rfl
    | cons l L =>
      rw [KilledWalk.lifetimesWeight, ih _ L (fun e => h (by rw [List.length_cons, e])),
        mul_zero]

/-- A function of the lists of length `q + 1` may be changed on the other lists. -/
theorem tsum_lifetimesWeight_congr_le (W : KilledWalk ι V) (q : ℕ) (x : V)
    {F G : List (List (WalkStep ι V)) → ℝ≥0∞} (h : ∀ L, L.length = q → F L ≤ G L) :
    ∑' L, W.lifetimesWeight q x L * F L ≤ ∑' L, W.lifetimesWeight q x L * G L := by
  refine ENNReal.tsum_le_tsum fun L => ?_
  by_cases hL : L.length = q
  · exact mul_le_mul_right (h L hL) _
  · simp [lifetimesWeight_eq_zero W q x L hL]

theorem tripExpect_eq (W : KilledWalk ι V) (t₀ : ℝ) (x : V)
    (F : List (List (WalkStep ι V)) → ℝ≥0∞) :
    W.tripExpect t₀ x F = ∑' q : ℕ, geomWeight (t₀ / W.time) q *
      ∑' L, ({ W with time := t₀ } : KilledWalk ι V).lifetimesWeight (q + 1) x L * F L := rfl

theorem tripExpect_mono (W : KilledWalk ι V) (t₀ : ℝ) (x : V)
    {F G : List (List (WalkStep ι V)) → ℝ≥0∞} (h : ∀ L, L ≠ [] → F L ≤ G L) :
    W.tripExpect t₀ x F ≤ W.tripExpect t₀ x G := by
  refine ENNReal.tsum_le_tsum fun q => mul_le_mul_right
    (tsum_lifetimesWeight_congr_le _ _ _ fun L hL => h L fun e => ?_) _
  rw [e] at hL
  exact Nat.succ_ne_zero q hL.symm

theorem tripExpect_add (W : KilledWalk ι V) (t₀ : ℝ) (x : V)
    (F G : List (List (WalkStep ι V)) → ℝ≥0∞) :
    W.tripExpect t₀ x (fun L => F L + G L) = W.tripExpect t₀ x F + W.tripExpect t₀ x G := by
  simp only [tripExpect_eq, mul_add, ENNReal.tsum_add]

theorem tripExpect_sum (W : KilledWalk ι V) (t₀ : ℝ) (x : V) (s : Finset ℕ)
    (F : ℕ → List (List (WalkStep ι V)) → ℝ≥0∞) :
    W.tripExpect t₀ x (fun L => ∑ i ∈ s, F i L) = ∑ i ∈ s, W.tripExpect t₀ x (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tripExpect_eq]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [tripExpect_add, ih]

/-- The start of the trip `i` has the density `(1 - p)^i`; first for a fixed number of trips. -/
theorem tsum_mass_trip {W : KilledWalk ι V} (hW : W.IsAdmissible)
    (Ψ : V → List (WalkStep ι V) → ℝ≥0∞) (i q : ℕ) (hiq : i ≤ q) :
    ∑' x, ENNReal.ofReal (W.mass x) * ∑' L, W.lifetimesWeight (q + 1) x L *
        (if i < L.length then Ψ (WalkPath.tripStart x L i) (L.getD i []) else 0) =
      ∑' y, ENNReal.ofReal (W.mass y) * W.lexpect y (Ψ y) := by
  induction i generalizing q with
  | zero =>
    refine tsum_congr fun x => congrArg _ ?_
    rw [tsum_list]
    simp only [KilledWalk.lifetimesWeight, zero_mul, zero_add, List.length_cons,
      Nat.succ_pos, ite_true, KilledWalk.lexpect]
    refine tsum_congr fun l => ?_
    simp only [WalkPath.tripStart, List.take_zero, List.flatten_nil, WalkPath.endpoint,
      List.getD_cons_zero]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, KilledWalk.tsum_lifetimesWeight hW,
      mul_one]
  | succ i ih =>
    cases q with
    | zero => omega
    | succ q =>
      set g : V → ℝ≥0∞ := fun z => ∑' L, W.lifetimesWeight (q + 1) z L *
        (if i < L.length then Ψ (WalkPath.tripStart z L i) (L.getD i []) else 0) with hg
      have h : ∀ x, ∑' L, W.lifetimesWeight (q + 1 + 1) x L *
          (if i + 1 < L.length then Ψ (WalkPath.tripStart x L (i + 1)) (L.getD (i + 1) [])
            else 0) = W.lresolvent g x := by
        intro x
        rw [tsum_list, KilledWalk.lresolvent, KilledWalk.lexpect]
        have h0 : W.lifetimesWeight (q + 1 + 1) x [] = 0 := rfl
        rw [h0, zero_mul, zero_add]
        refine tsum_congr fun l => ?_
        rw [hg]
        dsimp only
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun L => ?_
        rw [KilledWalk.lifetimesWeight, tripStart_cons_succ, List.getD_cons_succ, mul_assoc]
        simp only [List.length_cons, Nat.add_lt_add_iff_right]
      simp only [h]
      rw [tsum_mass_lresolvent hW]
      exact ih q (Nat.le_of_succ_le_succ hiq)

/-- Clause 2 of (5.5)-trips. -/
theorem tsum_mass_tripExpect (hW : W.IsAdmissible) {t₀ : ℝ} (ht₀ : 0 < t₀) (htt : t₀ ≤ W.time)
    (i : ℕ) (Ψ : V → List (WalkStep ι V) → ℝ≥0∞) :
    ∑' x, ENNReal.ofReal (W.mass x) * W.tripExpect t₀ x (fun L =>
        if i < L.length then Ψ (WalkPath.tripStart x L i) (L.getD i []) else 0) =
      ENNReal.ofReal ((1 - t₀ / W.time) ^ i) *
        ∑' y, ENNReal.ofReal (W.mass y) *
          ({ W with time := t₀ } : KilledWalk ι V).lexpect y (Ψ y) := by
  set W₀ : KilledWalk ι V := { W with time := t₀ } with hW₀
  set p := t₀ / W.time with hpdef
  have hp : 0 < p := div_pos ht₀ hW.time_pos
  have hp1 : p ≤ 1 := (div_le_one hW.time_pos).2 htt
  have hW₀a : W₀.IsAdmissible :=
    { regular := hW.regular, mass_pos := hW.mass_pos, clock_pos := hW.clock_pos
      time_pos := ht₀, rate_le := hW.rate_le }
  set F : V → List (List (WalkStep ι V)) → ℝ≥0∞ := fun x L =>
    if i < L.length then Ψ (WalkPath.tripStart x L i) (L.getD i []) else 0 with hF
  set S := ∑' y, ENNReal.ofReal (W.mass y) * W₀.lexpect y (Ψ y) with hS
  have hq : ∀ q, ∑' x, ENNReal.ofReal (W.mass x) *
      ∑' L, W₀.lifetimesWeight (q + 1) x L * F x L = if i ≤ q then S else 0 := by
    intro q
    split_ifs with hiq
    · exact tsum_mass_trip hW₀a Ψ i q hiq
    · refine ENNReal.tsum_eq_zero.2 fun x => ?_
      refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun L => ?_)
      by_cases hL : L.length = q + 1
      · have : ¬ i < L.length := by omega
        simp only [hF, ite_eq_right this, mul_zero]
      · rw [lifetimesWeight_eq_zero W₀ _ _ _ hL, zero_mul]
  calc ∑' x, ENNReal.ofReal (W.mass x) * W.tripExpect t₀ x (F x)
      = ∑' q, geomWeight p q * ∑' x, ENNReal.ofReal (W.mass x) *
          ∑' L, W₀.lifetimesWeight (q + 1) x L * F x L := by
        simp only [tripExpect_eq, ← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun q => tsum_congr fun x => tsum_congr fun L => ?_
        simp only [← hpdef, ← hW₀]
        ring
    _ = ∑' q, (if i ≤ q then geomWeight p q else 0) * S := by
        refine tsum_congr fun q => ?_
        rw [hq q]
        split_ifs <;> simp
    _ = _ := by rw [ENNReal.tsum_mul_right, tsum_geomWeight_tail hp hp1]

/-- Clause 3 of (5.5)-trips, the law of the number of trips. -/
theorem tripExpect_length_tail (hW : W.IsAdmissible) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (htt : t₀ ≤ W.time) (x : V) (n : ℕ) :
    W.tripExpect t₀ x (fun L => if n < L.length then 1 else 0) =
      ENNReal.ofReal ((1 - t₀ / W.time) ^ n) := by
  have hp : 0 < t₀ / W.time := div_pos ht₀ hW.time_pos
  have hp1 : t₀ / W.time ≤ 1 := (div_le_one hW.time_pos).2 htt
  have hW₀a : ({ W with time := t₀ } : KilledWalk ι V).IsAdmissible :=
    { regular := hW.regular, mass_pos := hW.mass_pos, clock_pos := hW.clock_pos
      time_pos := ht₀, rate_le := hW.rate_le }
  rw [tripExpect_eq, ← tsum_geomWeight_tail hp hp1]
  refine tsum_congr fun q => ?_
  have h : ∑' L, ({ W with time := t₀ } : KilledWalk ι V).lifetimesWeight (q + 1) x L *
      (if n < L.length then 1 else 0) = if n ≤ q then 1 else 0 := by
    have e : ∀ L, ({ W with time := t₀ } : KilledWalk ι V).lifetimesWeight (q + 1) x L *
        (if n < L.length then 1 else 0) =
        ({ W with time := t₀ } : KilledWalk ι V).lifetimesWeight (q + 1) x L *
          (if n ≤ q then 1 else 0) := fun L => by
      by_cases hL : L.length = q + 1
      · simp only [hL, Nat.lt_succ_iff]
      · rw [lifetimesWeight_eq_zero _ _ _ _ hL, zero_mul, zero_mul]
    rw [tsum_congr e, ENNReal.tsum_mul_right, KilledWalk.tsum_lifetimesWeight hW₀a, one_mul]
  rw [h]
  split_ifs <;> simp

end HDHC.WalkW2

namespace HDHC

open WalkW2 in
theorem WalkTrips.proof : WalkTrips.Stmt := by
  intro ι V G _ _ _ _ _ W hW t₀ ht₀ htt W₀ p M
  have ht0 : 0 < t₀ := lt_of_lt_of_le one_pos ht₀
  have hp : 0 < p := div_pos ht0 hW.time_pos
  have hp1 : p ≤ 1 := (div_le_one hW.time_pos).2 htt
  have hW₀a : W₀.IsAdmissible :=
    { regular := hW.regular, mass_pos := hW.mass_pos, clock_pos := hW.clock_pos
      time_pos := ht0, rate_le := hW.rate_le }
  have c2 : ∀ (i : ℕ) (Ψ : V → List (WalkStep ι V) → ℝ≥0∞),
      ∑' x, M x * W.tripExpect t₀ x (fun L =>
          if i < L.length then Ψ (WalkPath.tripStart x L i) (L.getD i []) else 0) =
        ENNReal.ofReal ((1 - p) ^ i) * ∑' y, M y * W₀.lexpect y (Ψ y) :=
    tsum_mass_tripExpect hW ht0 htt
  refine ⟨fun x Φ => ?_, c2, fun x n => ⟨tripExpect_length_tail hW ht0 htt x n, ?_⟩,
    fun cell Q n h0 hn => ⟨fun x L h => ncard_visited_le cell Q n h0 hn x L h,
      fun B => ?_, fun Q' z => ?_⟩⟩
  · -- clause 1
    have h : ∀ q, ∑' L, W₀.lifetimesWeight (q + 1) x L * Φ L.flatten =
        ∑' l, joinedWeight W₀ (q + 1) x l * Φ l := fun q =>
      lexpectLifetimes_eq_tsum W₀ (q + 1) x Φ
    change ∑' q, geomWeight p q * ∑' L, W₀.lifetimesWeight (q + 1) x L * Φ L.flatten = _
    simp only [h, ← ENNReal.tsum_mul_left, ← mul_assoc]
    rw [ENNReal.tsum_comm, KilledWalk.lexpect]
    refine tsum_congr fun l => ?_
    rw [ENNReal.tsum_mul_right]
    exact congrArg (· * Φ l) (tsum_geomWeight_mul_joinedWeight hW ht0 htt l x)
  · -- clause 3
    have h : 1 - p ≤ Real.exp (-p) := by linarith only [Real.add_one_le_exp (-p)]
    refine (pow_le_pow_left₀ (sub_nonneg.2 hp1) h n).trans_eq ?_
    rw [← Real.exp_nat_mul, mul_neg]
  · -- clause 4, the exceptional starts
    classical
    set Bn := (fun C => C + Q)^[n - 1] B with hBn
    set Ψ : V → List (WalkStep ι V) → ℝ≥0∞ := fun y l =>
      if cell y ∈ Bn ∧ ∃ z ∈ WalkPath.visited cell y l, z - cell y ∉ Q then 1 else 0 with hΨ
    set F : ℕ → V → List (List (WalkStep ι V)) → ℝ≥0∞ := fun i x L =>
      if i < L.length then Ψ (WalkPath.tripStart x L i) (L.getD i []) else 0 with hF
    have hpt : ∀ x, cell x ∈ B → ∀ L : List (List (WalkStep ι V)),
        ({L | ¬ WalkPath.IsGoodTrips cell n Q x L}.indicator 1 L : ℝ≥0∞) ≤
          (if n < L.length then 1 else 0) + ∑ i ∈ Finset.range n, F i x L := by
      intro x hx L
      by_cases hg : WalkPath.IsGoodTrips cell n Q x L
      · rw [Set.indicator_of_notMem (by simpa using hg)]
        exact zero_le
      rw [Set.indicator_of_mem (by exact hg), Pi.one_apply]
      by_cases hlen : n < L.length
      · rw [ite_eq_left hlen]
        exact le_self_add
      have hbad : ∃ i, i < L.length ∧
          ∃ z ∈ WalkPath.visited cell (WalkPath.tripStart x L i) (L.getD i []),
            z - cell (WalkPath.tripStart x L i) ∉ Q := by
        by_contra hcon
        refine hg ⟨not_lt.1 hlen, fun i hi z hz => ?_⟩
        by_contra hz'
        exact hcon ⟨i, hi, z, hz, hz'⟩
      set i := Nat.find hbad with hi
      obtain ⟨hil, hibad⟩ := Nat.find_spec hbad
      have hin : i < n := lt_of_lt_of_le hil (not_lt.1 hlen)
      have hmem : cell (WalkPath.tripStart x L i) ∈ Bn := by
        refine subset_iterate_add Q B h0 (Nat.le_sub_one_of_lt hin)
          (cell_tripStart_mem cell Q B x L hx i hil.le fun k hk z hz => ?_)
        by_contra hz'
        exact Nat.find_min hbad hk ⟨lt_trans hk hil, z, hz, hz'⟩
      have hFi : F i x L = 1 := by
        rw [hF]
        dsimp only
        rw [ite_eq_left hil, hΨ]
        exact ite_eq_left ⟨hmem, hibad⟩
      refine le_trans ?_ le_add_self
      rw [← hFi]
      exact Finset.single_le_sum (f := fun j => F j x L) (fun _ _ => zero_le)
        (Finset.mem_range.2 hin)
    have hstart : ∀ x : {x // cell x ∈ B},
        M x * W.tripExpect t₀ x ({L | ¬ WalkPath.IsGoodTrips cell n Q x L}.indicator 1) ≤
          M x * ENNReal.ofReal ((1 - p) ^ n) +
            ∑ i ∈ Finset.range n, M x * W.tripExpect t₀ x (F i x) := by
      rintro ⟨x, hx⟩
      rw [← Finset.mul_sum, ← mul_add]
      refine mul_le_mul_right ?_ _
      refine (tripExpect_mono W t₀ x fun L _ => hpt x hx L).trans_eq ?_
      rw [tripExpect_add, tripExpect_sum, tripExpect_length_tail hW ht0 htt]
    refine (ENNReal.tsum_le_tsum hstart).trans ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    refine add_le_add le_rfl ?_
    set S := ∑' y : {y // cell y ∈ Bn},
      M y * W₀.prob y {l | ∃ z ∈ WalkPath.visited cell (y : V) l, z - cell y ∉ Q} with hS
    have hSΨ : ∑' y, M y * W₀.lexpect y (Ψ y) = S := by
      have hsup : Function.support (fun y => M y * W₀.lexpect y (Ψ y)) ⊆ {y | cell y ∈ Bn} := by
        intro y hy
        by_contra hc
        have h : Ψ y = fun _ => 0 := funext fun l => ite_eq_right fun h => hc h.1
        exact hy (by simp [h, KilledWalk.lexpect])
      rw [hS, ← tsum_subtype_eq_of_support_subset hsup]
      refine tsum_congr fun y => congrArg _ ?_
      have hy : cell (y : V) ∈ Bn := y.2
      refine congrArg _ (funext fun l => ?_)
      simp only [hΨ, hy, true_and, Set.mem_ofPred_eq]
    have hi : ∀ i ∈ Finset.range n,
        ∑' x : {x // cell x ∈ B}, M x * W.tripExpect t₀ x (F i x) ≤ S := by
      intro i _
      refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
        fun x => M x * W.tripExpect t₀ x (F i x)).trans ?_
      rw [c2 i Ψ, hSΨ]
      refine mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 ?_)
      exact pow_le_one₀ (sub_nonneg.2 hp1) (by linarith only [hp])
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine (Finset.sum_le_card_nsmul _ _ S hi).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul]
  · -- clause 4, the visits near a cell
    classical
    set P : V → Prop := fun y => ∃ a ∈ Q, ∃ b ∈ Q', cell y = z - a - b with hP
    set Ψ : V → List (WalkStep ι V) → ℝ≥0∞ := fun y _ => if P y then 1 else 0 with hΨ
    set F : ℕ → V → List (List (WalkStep ι V)) → ℝ≥0∞ := fun i x L =>
      if i < L.length then Ψ (WalkPath.tripStart x L i) (L.getD i []) else 0 with hF
    have hpt : ∀ (x : V) (L : List (List (WalkStep ι V))), L ≠ [] →
        ({L | WalkPath.IsGoodTrips cell n Q x L ∧
          ∃ z' ∈ WalkPath.visited cell x L.flatten, z - z' ∈ Q'}.indicator 1 L : ℝ≥0∞) ≤
          ∑ i ∈ Finset.range n, F i x L := by
      intro x L hL
      by_cases hg : WalkPath.IsGoodTrips cell n Q x L ∧
          ∃ z' ∈ WalkPath.visited cell x L.flatten, z - z' ∈ Q'
      swap
      · rw [Set.indicator_of_notMem (by exact hg)]
        exact zero_le
      rw [Set.indicator_of_mem (by exact hg), Pi.one_apply]
      obtain ⟨hgood, z', hz', hzQ⟩ := hg
      obtain ⟨i, hil, hiz⟩ := exists_trip_of_mem_visited cell x L hL z' hz'
      have hin : i < n := lt_of_lt_of_le hil hgood.1
      have hFi : F i x L = 1 := by
        rw [hF]
        dsimp only
        rw [ite_eq_left hil, hΨ]
        refine ite_eq_left ⟨_, hgood.2 i hil z' hiz, _, hzQ, ?_⟩
        abel
      rw [← hFi]
      exact Finset.single_le_sum (f := fun j => F j x L) (fun _ _ => zero_le)
        (Finset.mem_range.2 hin)
    have hle : ∑' x, M x * W.tripExpect t₀ x ({L | WalkPath.IsGoodTrips cell n Q x L ∧
          ∃ z' ∈ WalkPath.visited cell x L.flatten, z - z' ∈ Q'}.indicator 1) ≤
        ∑ i ∈ Finset.range n, ∑' x, M x * W.tripExpect t₀ x (F i x) := by
      rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      refine ENNReal.tsum_le_tsum fun x => ?_
      rw [← Finset.mul_sum, ← tripExpect_sum]
      exact mul_le_mul_right (tripExpect_mono W t₀ x (hpt x)) _
    set S := ∑' y : {y // P y}, M y with hS
    have hSΨ : ∑' y, M y * W₀.lexpect y (Ψ y) = S := by
      have h : ∀ y, M y * W₀.lexpect y (Ψ y) = {y | P y}.indicator M y := fun y => by
        have e : W₀.lexpect y (Ψ y) = if P y then 1 else 0 := by
          simp only [hΨ, KilledWalk.lexpect]
          rw [ENNReal.tsum_mul_right, KilledWalk.tsum_pathWeight hW₀a, one_mul]
        rw [e, Set.indicator_apply]
        simp only [Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
      rw [tsum_congr h]
      exact (tsum_subtype {y | P y} M).symm
    have hi : ∀ i ∈ Finset.range n, ∑' x, M x * W.tripExpect t₀ x (F i x) ≤ S := by
      intro i _
      rw [c2 i Ψ, hSΨ]
      refine mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 ?_)
      exact pow_le_one₀ (sub_nonneg.2 hp1) (by linarith only [hp])
    refine hle.trans ((Finset.sum_le_card_nsmul _ _ S hi).trans_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]

end HDHC
