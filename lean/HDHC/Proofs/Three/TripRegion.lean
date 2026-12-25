module

public import HDHC.Statements.Three.TripRegion
public import HDHC.Proofs.Three.EllipsoidExit.Shape

/-!
# The region of good trips: proof

Target `HDHC.TripRegion.Stmt`. A good list of trips has at most `n_* ≤ 2 T^{1+δ}` trips, and each
one moves the cell index by at most the diameter of `Q`, which is `T^{δ+q}` because `‖S_U A_U‖ ≤
(2KU)^q`.
-/

public section

open Matrix
open scoped ENNReal

namespace HDHC.H4

section Paths

variable {ι V : Type*}

theorem endpoint_append (x : V) (l l' : List (WalkStep ι V)) :
    WalkPath.endpoint x (l ++ l') = WalkPath.endpoint (WalkPath.endpoint x l) l' := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih => exact ih _

theorem endpoint_mem (x : V) (l : List (WalkStep ι V)) :
    WalkPath.endpoint x l ∈ WalkPath.positions x l := by
  induction l generalizing x with
  | nil => simp [WalkPath.endpoint, WalkPath.positions]
  | cons s l ih => exact List.mem_cons_of_mem _ (ih s.2)

theorem mem_positions_append {x p : V} {l l' : List (WalkStep ι V)}
    (h : p ∈ WalkPath.positions x (l ++ l')) :
    p ∈ WalkPath.positions x l ∨ p ∈ WalkPath.positions (WalkPath.endpoint x l) l' := by
  simp only [WalkPath.positions, List.map_append, ← List.cons_append] at h
  rcases List.mem_append.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_cons_of_mem _ h)

theorem tripStart_succ (x : V) (L : List (List (WalkStep ι V))) {i : ℕ} (hi : i < L.length) :
    WalkPath.tripStart x L (i + 1) =
      WalkPath.endpoint (WalkPath.tripStart x L i) (L.getD i []) := by
  rw [WalkPath.tripStart, WalkPath.tripStart, List.take_succ_eq_append_getElem hi,
    List.flatten_append, endpoint_append]
  simp [hi]

/-- A position of the joined path is the start or lies on one of the trips. -/
theorem mem_positions_flatten {x p : V} {L : List (List (WalkStep ι V))}
    (h : p ∈ WalkPath.positions x L.flatten) :
    p = x ∨ ∃ i < L.length, p ∈ WalkPath.positions (WalkPath.tripStart x L i) (L.getD i []) := by
  induction L generalizing x with
  | nil => exact Or.inl (by simpa [WalkPath.positions] using h)
  | cons l L ih =>
    rw [List.flatten_cons] at h
    rcases mem_positions_append h with h | h
    · exact Or.inr ⟨0, by simp, by simpa [WalkPath.tripStart, WalkPath.endpoint] using h⟩
    · have e : ∀ i, WalkPath.tripStart x (l :: L) (i + 1) =
          WalkPath.tripStart (WalkPath.endpoint x l) L i := fun i => by
        rw [WalkPath.tripStart, List.take_succ_cons, List.flatten_cons, endpoint_append]
        rfl
      rcases ih h with h | ⟨i, hi, h⟩
      · refine Or.inr ⟨0, by simp, ?_⟩
        rw [h]
        simpa [WalkPath.tripStart, WalkPath.endpoint] using endpoint_mem x l
      · exact Or.inr ⟨i + 1, by simpa using hi, by rw [e]; simpa using h⟩

/-- Good trips with steps of size at most `B` visit only cells within `n B` of the start. -/
theorem abs_visited_sub_le {d : ℕ} {cell : V → Fin d → ℤ} {N : ℕ} {Q : Finset (Fin d → ℤ)}
    {x : V} {L : List (List (WalkStep ι V))} (h : WalkPath.IsGoodTrips cell N Q x L) {B : ℝ}
    (hB : 0 ≤ B) (hQ : ∀ z ∈ Q, ∀ j, |(z j : ℝ)| ≤ B) {z : Fin d → ℤ}
    (hz : z ∈ WalkPath.visited cell x L.flatten) (j : Fin d) :
    |(z j : ℝ) - cell x j| ≤ N * B := by
  have step : ∀ i < L.length, ∀ p ∈ WalkPath.positions (WalkPath.tripStart x L i) (L.getD i []),
      |(cell p j : ℝ) - cell (WalkPath.tripStart x L i) j| ≤ B := by
    intro i hi p hp
    have := hQ _ (h.2 i hi (cell p) ⟨p, hp, rfl⟩) j
    simpa using this
  have start : ∀ i ≤ L.length, |(cell (WalkPath.tripStart x L i) j : ℝ) - cell x j| ≤ i * B := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [WalkPath.tripStart, WalkPath.endpoint]
    | succ i ih =>
      intro hi
      have hi' : i < L.length := hi
      have h1 := step i hi' _ (endpoint_mem _ _)
      rw [← tripStart_succ x L hi'] at h1
      refine (abs_sub_le _ (cell (WalkPath.tripStart x L i) j : ℝ) _).trans ?_
      refine (add_le_add h1 (ih hi'.le)).trans_eq ?_
      push_cast
      ring
  obtain ⟨p, hp, rfl⟩ := hz
  rcases mem_positions_flatten hp with rfl | ⟨i, hi, hp⟩
  · rw [sub_self, abs_zero]
    positivity
  · refine (abs_sub_le _ (cell (WalkPath.tripStart x L i) j : ℝ) _).trans ?_
    refine (add_le_add (step i hi p hp) (start i hi.le)).trans ?_
    have h1 : ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi.trans_le h.1
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h1 hB)
    push_cast
    ring

end Paths

/-- The maximum norm is at most `b` if all entries are. -/
theorem latticeSize_le {d : ℕ} {z : Fin d → ℤ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, |(z i : ℝ)| ≤ b) :
    (latticeSize z : ℝ) ≤ b := by
  have h1 : latticeSize z ≤ ⌊b⌋₊ := Finset.sup_le fun i _ => by
    refine Nat.le_floor ?_
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h i
  exact (Nat.cast_le.2 h1).trans (Nat.floor_le hb)

theorem abs_le_latticeSize {d : ℕ} (z : Fin d → ℤ) (i : Fin d) :
    |(z i : ℝ)| ≤ latticeSize z := by
  have h : (z i).natAbs ≤ latticeSize z :=
    Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h

/-- The cells that meet `x₀ = 0 + s L B(0,1)` have norm at most `s ‖L‖ + 1/2`. -/
theorem abs_le_of_mem_cellsMeeting_ellipsoid {d : ℕ} {L : Mat d} {s : ℝ} (hs : 0 ≤ s)
    {z : Fin d → ℤ} (hz : z ∈ cellsMeeting (ellipsoid 0 (s • L))) (i : Fin d) :
    |(z i : ℝ)| ≤ s * opNorm L + 1 / 2 := by
  obtain ⟨y, hy, w, hw, e⟩ := hz
  have hb : 0 ≤ s * opNorm L := mul_nonneg hs (opNorm_nonneg L)
  have h1 : vecNormSq (intVec z + y) ≤ (s * opNorm L) ^ 2 := by
    rw [e, zero_add, smul_mulVec]
    have h2 : vecNormSq (s • (L *ᵥ w)) = s ^ 2 * vecNormSq (L *ᵥ w) := by
      simp only [vecNormSq_eq_sum_sq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [h2, mul_pow]
    refine mul_le_mul_of_nonneg_left ((vecNormSq_mulVec_le L w).trans ?_) (sq_nonneg s)
    exact mul_le_of_le_one_right (sq_nonneg _) hw.le
  have h3 := abs_le.1 (abs_le_of_vecNormSq_le hb h1 i)
  have h4 := abs_le.1 (hy i)
  simp only [Pi.add_apply, intVec] at h3
  exact abs_le.2 ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩

end HDHC.H4

namespace HDHC

theorem TripRegion.proof : TripRegion.Stmt := by
  intro d 𝔟 E₀ β e c E M M' δ ρ _ _ hth hsh hc hE hM hM' hδ
  obtain ⟨q, hq0, hq⟩ := H4.exists_opNorm_L_le hth hsh hc hE
  obtain ⟨m, hm⟩ : ∃ m, m = max (max M' ρ) (2 * δ + q + 4) := ⟨_, rfl⟩
  have hmM : M' ≤ m := hm ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hmρ : (ρ : ℝ) ≤ m := hm ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hmq : 2 * δ + q + 4 ≤ m := hm ▸ le_max_right _ _
  refine ⟨m + 2, by linarith, ?_⟩
  intro n S _ _ V K hn hK hV F hF T t₀ t ht₀ htT Q hQ z₀ y L hy hgood z hz
  have hU := hF.one_le
  have hrad := (hth.one_level β e c E hsh hc hE n S V K hn hK hV F hF).1
  have ht₀1 : 1 ≤ t₀ := hU.trans (H4.one_le_radius hsh hU hrad).2
  obtain ⟨h2, hbT⟩ := H4.two_le_timeBound hK hU hM
  have hbT' : 2 * K * F.U ≤ T := hbT
  have hT2 : 2 ≤ T := h2.trans hbT'
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hLq : opNorm (F.L β e E K) ≤ T ^ q :=
    (hq n S V K hn hK hV F hF).trans (Real.rpow_le_rpow (by linarith) hbT' hq0)
  have hQb : ∀ w ∈ Q, ∀ j, |(w j : ℝ)| ≤ 3 * T ^ (δ + q) := by
    intro w hw j
    have hw' : w ∈ (Q : Set (Fin d → ℤ)) := hw
    rw [hQ] at hw'
    have h1 := H4.abs_le_of_mem_cellsMeeting_ellipsoid
      (mul_nonneg zero_le_two (Real.rpow_nonneg hT0.le _)) hw' j
    have h3 : 2 * T ^ δ * opNorm (F.L β e E K) ≤ 2 * T ^ (δ + q) := by
      rw [Real.rpow_add hT0, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hLq (mul_nonneg zero_le_two (Real.rpow_nonneg hT0.le _))
    have h4 : 1 ≤ T ^ (δ + q) := Real.one_le_rpow hT1 (by linarith)
    linarith
  have hN : (tripNumber T δ t t₀ : ℝ) ≤ 2 * T ^ (δ + 1) := by
    have h0 : 0 ≤ 1 + T ^ δ * t / t₀ := by
      have : 0 ≤ t := by linarith
      have : 0 ≤ t₀ := by linarith
      positivity
    refine (Nat.floor_le h0).trans ?_
    have h1 : T ^ δ * t / t₀ ≤ T ^ (δ + 1) := by
      rw [Real.rpow_add hT0, Real.rpow_one, div_le_iff₀ (by linarith)]
      have h2 : t ≤ T * t₀ := htT.trans (le_mul_of_one_le_right hT0.le ht₀1)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hT0.le _)
    have h3 : 1 ≤ T ^ (δ + 1) := Real.one_le_rpow hT1 (by linarith)
    linarith
  obtain ⟨z', hz', hzz⟩ := hz
  have hmono : ∀ a : ℝ, a ≤ m → T ^ a ≤ T ^ m := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hT1 ha
  have hNB : (tripNumber T δ t t₀ : ℝ) * (3 * T ^ (δ + q)) ≤ T ^ m := by
    have h8 : (6 : ℝ) ≤ T ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      have := pow_le_pow_left₀ zero_le_two hT2 3
      linarith
    refine (mul_le_mul_of_nonneg_right hN (by positivity)).trans ?_
    refine le_trans ?_ (hmono _ hmq)
    have e1 : 2 * δ + q + 4 = (δ + 1) + (δ + q) + 3 := by ring
    rw [e1, Real.rpow_add hT0 _ 3, Real.rpow_add hT0 (δ + 1)]
    have h9 : 0 ≤ T ^ (δ + 1) * T ^ (δ + q) := by positivity
    calc 2 * T ^ (δ + 1) * (3 * T ^ (δ + q)) = T ^ (δ + 1) * T ^ (δ + q) * 6 := by ring
      _ ≤ T ^ (δ + 1) * T ^ (δ + q) * T ^ (3 : ℝ) := mul_le_mul_of_nonneg_left h8 h9
  have hρ : (ρ : ℝ) ≤ T ^ m := by
    refine le_trans ?_ (hmono _ hmρ)
    rw [Real.rpow_natCast]
    have h1 : ρ ≤ 2 ^ ρ := Nat.lt_two_pow_self.le
    calc (ρ : ℝ) ≤ 2 ^ ρ := by exact_mod_cast h1
      _ ≤ T ^ ρ := pow_le_pow_left₀ zero_le_two hT2 ρ
  have hyb : (latticeSize (y.1 - z₀) : ℝ) ≤ T ^ m := hy.trans (hmono _ hmM)
  have hfin : ∀ j, |((z - z₀) j : ℝ)| ≤ T ^ (m + 2) := by
    intro j
    have h1 : |(z j : ℝ) - z' j| ≤ ρ := by
      have h := hzz j
      have : |((z j : ℝ) - z' j)| = ((|z j - z' j| : ℤ) : ℝ) := by push_cast; rfl
      rw [this]
      exact_mod_cast h
    have h2' : |(z' j : ℝ) - y.1 j| ≤ T ^ m :=
      (H4.abs_visited_sub_le hgood (by positivity) hQb hz' j).trans hNB
    have h3 : |(y.1 j : ℝ) - z₀ j| ≤ T ^ m := by
      refine le_trans (le_of_eq ?_) ((H4.abs_le_latticeSize (y.1 - z₀) j).trans hyb)
      simp
    have h4 : |((z - z₀) j : ℝ)| ≤ 3 * T ^ m := by
      have e1 : ((z - z₀) j : ℝ) = ((z j : ℝ) - z' j) + ((z' j : ℝ) - y.1 j) +
          ((y.1 j : ℝ) - z₀ j) := by
        push_cast [Pi.sub_apply]
        ring
      rw [e1]
      refine (abs_add_three _ _ _).trans ?_
      linarith
    refine h4.trans ?_
    rw [Real.rpow_add hT0, Real.rpow_two, mul_comm (T ^ m)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hT0.le _)
    have := pow_le_pow_left₀ zero_le_two hT2 2
    linarith
  exact H4.latticeSize_le (Real.rpow_nonneg hT0.le _) hfin

end HDHC
