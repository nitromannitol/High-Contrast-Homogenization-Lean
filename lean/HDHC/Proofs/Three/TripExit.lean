module

public import HDHC.Statements.Three.TripExit
public import HDHC.Statements.Three.EllipsoidExit
public import HDHC.Proofs.Three.TripVolume.Cells
import HDHC.Proofs.Walk.AdjointObservation.Glue
import HDHC.Proofs.Walk.AffineEnvironment.Moments
import HDHC.Proofs.Walk.Displacement.Transport
import HDHC.Proofs.Walk.FluxVariance.Mass
import HDHC.Proofs.Walk.GlobalNetwork
import HDHC.Proofs.Walk.WalkMeasurable
import HDHC.Proofs.Walk.WalkTrips
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# `TripExit.Stmt`: the exceptional trips

The second clause of `WalkTrips.proof` bounds the sum over the starts in the box by the tail of the
number of trips and by the exits of single trips. An exit from `Q` is an exit from the ellipsoid
`T^δ L_U B(0,1)`, which `EllipsoidExit` at the time `T_*` makes small. Hypothesis (statement of
another packet): `EllipsoidExit.Stmt`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal Pointwise

namespace HDHC.H3

variable {d n : ℕ}

/-- A sum over the terminals whose cells lie in a finite set. -/
theorem tsum_subtype_cells_eq (B : Finset (Fin d → ℤ)) (f : Contact d n → ℝ≥0∞) :
    ∑' y : {y : Contact d n // y.1 ∈ B}, f y = ∑ z ∈ B, ∑ a : FacePlace d n, f (z, a) := by
  classical
  rw [← Finset.sum_product' B Finset.univ fun z a => f (z, a)]
  have h : ∀ y : Contact d n, y ∈ B ×ˢ (Finset.univ : Finset (FacePlace d n)) ↔ y.1 ∈ B :=
    fun y => by simp [Finset.mem_product]
  rw [← (Equiv.subtypeEquivRight h).tsum_eq fun y : {y : Contact d n // y.1 ∈ B} => f y]
  exact Finset.tsum_subtype (B ×ˢ Finset.univ) f

/-- The iterated sum sets of the start box stay near the box. -/
theorem abs_le_of_mem_iterate (B Q : Finset (Fin d → ℤ)) (c : Fin d → ℤ) {A R : ℝ}
    (hB : ∀ z ∈ B, ∀ i, |(z i : ℝ) - c i| ≤ A) (hQ : ∀ q ∈ Q, ∀ i, |(q i : ℝ)| ≤ R) (k : ℕ) :
    ∀ z ∈ (fun C => C + Q)^[k] B, ∀ i, |(z i : ℝ) - c i| ≤ A + k * R := by
  induction k with
  | zero => simpa using hB
  | succ k ih =>
    intro z hz i
    rw [Function.iterate_succ_apply'] at hz
    obtain ⟨y, hy, q, hq, rfl⟩ := Finset.mem_add.1 hz
    have e : ((y + q) i : ℝ) - c i = ((y i : ℝ) - c i) + q i := by
      rw [Pi.add_apply, Int.cast_add]; ring
    rw [e, Nat.cast_add_one, add_one_mul, ← add_assoc]
    exact (abs_add_le _ _).trans (add_le_add (ih y hy i) (hQ q hq i))

/-- The number of cells within distance `ρ` of a cell. -/
theorem card_le_of_abs_le (Z : Finset (Fin d → ℤ)) (c : Fin d → ℤ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ z ∈ Z, ∀ i, |(z i : ℝ) - c i| ≤ ρ) : (Z.card : ℝ) ≤ (2 * ρ + 1) ^ d := by
  set N : ℤ := ⌊ρ⌋ with hN
  have hN0 : 0 ≤ N := Int.floor_nonneg.2 hρ
  have hsub : Z ⊆ Finset.Icc (fun i => c i - N) fun i => c i + N := by
    intro z hz
    have h1 : ∀ i, |z i - c i| ≤ N := fun i => by
      rw [hN, Int.le_floor, Int.cast_abs, Int.cast_sub]
      exact h z hz i
    refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩ <;> have h2 := abs_le.1 (h1 i) <;>
      dsimp only <;> omega
  have hcard : (Finset.Icc (fun i => c i - N) fun i => c i + N).card = (2 * N + 1).toNat ^ d := by
    have e : ∀ i : Fin d, (Finset.Icc (c i - N) (c i + N)).card = (2 * N + 1).toNat := fun i => by
      rw [Int.card_Icc]; congr 1; ring
    rw [Pi.card_Icc]
    simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 := Finset.card_le_card hsub
  rw [hcard] at h1
  refine (Nat.cast_le.2 h1).trans ?_
  rw [Nat.cast_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
  have h2 : (((2 * N + 1).toNat : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  rw [h2]
  have := Int.floor_le ρ
  rw [← hN] at this
  linarith

/-- The number of cells of a box of side at most `ℓ`. -/
theorem card_Icc_le_pow (lo hi : Fin d → ℤ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h : ∀ i, (hi i : ℝ) - lo i + 1 ≤ ℓ) : ((Finset.Icc lo hi).card : ℝ) ≤ ℓ ^ d := by
  rw [Pi.card_Icc, Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (g := fun _ => ℓ) (fun _ _ => Nat.cast_nonneg _)
    fun i _ => ?_).trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  rw [Int.card_Icc]
  rcases le_total (hi i + 1 - lo i) 0 with h0 | h0
  · rw [Int.toNat_of_nonpos h0, Nat.cast_zero]
    exact hℓ
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    push_cast
    linarith [h i]

/-- The exit from the set `x + M B(0,1)`. -/
@[expose] def exitSet (M : Mat d) (y : Contact d n) :
    Set (List (WalkStep (Fin d → ℤ) (Contact d n))) :=
  {l | ∃ y' ∈ WalkPath.positions y l, Contact.point y' ∉ ellipsoid (Contact.point y) M}

/-- A path that leaves the cells (cell of its start) + `Q` leaves the ellipsoid `τ L B(0,1)`. -/
theorem mem_exitSet_of_not_mem {L : Mat d} (hd : 1 ≤ d) (hL : L.PosDef)
    (hr : HasRadiusGE L (10 * d)) {τ : ℝ} (hτ : 1 ≤ τ) {Q : Finset (Fin d → ℤ)}
    (hQ : (Q : Set (Fin d → ℤ)) = cellsMeeting (ellipsoid 0 ((2 * τ) • L))) (y : Contact d n)
    (l : List (WalkStep (Fin d → ℤ) (Contact d n)))
    (h : ∃ z ∈ WalkPath.visited Prod.fst y l, z - y.1 ∉ Q) : l ∈ exitSet (τ • L) y := by
  obtain ⟨z, ⟨y', hy', rfl⟩, hz⟩ := h
  refine ⟨y', hy', fun hmem => hz ?_⟩
  rw [← Finset.mem_coe, hQ, mem_cellsMeeting_iff]
  obtain ⟨w, hw, he⟩ := hmem
  set a : Terminal d n := ⟨y.2.1, true, y.2.2⟩
  set a' : Terminal d n := ⟨y'.2.1, true, y'.2.2⟩
  have ey : Contact.point y = intVec y.1 + a.point := rfl
  have ey' : Contact.point y' = intVec y'.1 + a'.point := rfl
  obtain ⟨u, hu, hun⟩ := exists_small_preimage hd hL hr (u := a.point) (s := 1 / 2)
    (by norm_num) (Terminal.point_mem a)
  have hτ0 : 0 < τ := by linarith
  have h2τ : 0 < 2 * τ := by linarith
  refine ⟨a'.point, Terminal.point_mem a', (2 * τ)⁻¹ • (τ • w + u), ?_, ?_⟩
  · have h3 : ‖WithLp.toLp 2 ((2 * τ)⁻¹ • (τ • w + u))‖ < 1 := by
      have e3 : WithLp.toLp 2 ((2 * τ)⁻¹ • (τ • w + u)) =
          (2 * τ)⁻¹ • (τ • WithLp.toLp 2 w + WithLp.toLp 2 u) := rfl
      rw [e3, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h2τ.le), inv_mul_lt_iff₀ h2τ, mul_one]
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      rw [norm_smul, Real.norm_of_nonneg hτ0.le]
      have h4 := mul_le_of_le_one_right hτ0.le (norm_toLp_lt_one hw).le
      linarith
    rw [← norm_toLp_sq]
    exact (sq_lt_one_iff₀ (norm_nonneg _)).2 h3
  · rw [mulVec_smul, smul_mulVec, smul_smul, inv_mul_cancel₀ h2τ.ne', one_smul, mulVec_add,
      mulVec_smul, hu, ← smul_mulVec]
    rw [ey, ey'] at he
    funext i
    have h5 := congrFun he i
    simp only [intVec, Pi.add_apply, Pi.sub_apply, Int.cast_sub] at h5 ⊢
    linarith

/-! ## The shift of the sample -/

variable {S : Type} [MeasurableSpace S]

/-- The probability of leaving `x + M B(0,1)` from a terminal of `C_z` is that from the terminal of
`C_0` in the shifted sample. -/
theorem prob_exit_shift {E : WalkEnv d n S}
    (hm : ∀ a x y, E.mass (shiftSample a x) y = E.mass x (shiftContact a y)) (t : ℝ)
    (z : Fin d → ℤ) (x : Sample d S) (a : FacePlace d n) (M : Mat d) :
    (E.walk t (shiftSample z x)).prob (0, a) (exitSet M (0, a)) =
      (E.walk t x).prob (z, a) (exitSet M (z, a)) := by
  classical
  have e0 : shiftContact z ((0, a) : Contact d n) = (z, a) := by
    simp only [shiftContact, zero_add]
  have hpos : ∀ l : List (WalkStep (Fin d → ℤ) (Contact d n)),
      WalkPath.positions ((z, a) : Contact d n) (WalkW7.shiftPathEquiv z l) =
        (WalkPath.positions (0, a) l).map (shiftContact z) := by
    intro l
    simp only [WalkPath.positions, List.map_cons, e0]
    refine congrArg _ ?_
    change (l.map (WalkW7.shiftStepEquiv z)).map Prod.snd = (l.map Prod.snd).map (shiftContact z)
    rw [List.map_map, List.map_map]
    rfl
  have hell : ∀ y' : Contact d n,
      Contact.point (shiftContact z y') ∈ ellipsoid (Contact.point ((z, a) : Contact d n)) M ↔
        y'.point ∈ ellipsoid (Contact.point ((0, a) : Contact d n)) M := by
    intro y'
    rw [← e0, WalkW7.point_shiftContact, WalkW7.point_shiftContact]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    rw [add_right_comm, add_left_inj]
  have hmem : ∀ l, WalkW7.shiftPathEquiv z l ∈ exitSet M ((z, a) : Contact d n) ↔
      l ∈ exitSet M (0, a) := by
    intro l
    simp only [exitSet, Set.mem_ofPred_eq, hpos, List.mem_map, exists_exists_and_eq_and, hell]
  unfold KilledWalk.prob
  rw [← e0, ← WalkW7.lexpect_shiftSample hm, e0]
  refine congrArg _ (funext fun l => ?_)
  simp only [hmem]

theorem measurable_prob {s : WalkConst} {K U : ℝ} {E : WalkEnv d n S}
    (hE : E.IsEnvironment s K U) (t : ℝ) (y : Contact d n)
    (A : Set (List (WalkStep (Fin d → ℤ) (Contact d n)))) :
    Measurable fun x => (E.walk t x).prob y A := by
  classical
  exact (WalkMeasurable.proof (Fin d → ℤ) (Contact d n) (Sample d S) (fun x => E.walk t x)
    (fun c y z => WalkW7.measurable_rate hE c y z) hE.measurable_mass measurable_const
    measurable_const).2.2.1 y (fun _ l => if l ∈ A then 1 else 0) fun _ => measurable_const

theorem measurable_tripExpect {s : WalkConst} {K U : ℝ} {E : WalkEnv d n S}
    (hE : E.IsEnvironment s K U) (t t₀ : ℝ) (y : Contact d n)
    (Φ : List (List (WalkStep (Fin d → ℤ) (Contact d n))) → ℝ≥0∞) :
    Measurable fun x => (E.walk t x).tripExpect t₀ y Φ := by
  have h := (WalkMeasurable.proof (Fin d → ℤ) (Contact d n) (Sample d S)
    (fun x => E.walk t₀ x) (fun c y z => WalkW7.measurable_rate hE c y z) hE.measurable_mass
    measurable_const measurable_const).2.1
  change Measurable fun x => ∑' q : ℕ, ENNReal.ofReal (t₀ / t * (1 - t₀ / t) ^ q) *
    ∑' L, (E.walk t₀ x).lifetimesWeight (q + 1) y L * Φ L
  exact Measurable.tsum fun q => measurable_const.mul
    (Measurable.tsum fun L => (h (q + 1) y L).mul measurable_const)

end HDHC.H3

namespace HDHC

open H3 in
/-- AC18b.1: the exceptional trips from a box are rare. -/
theorem TripExit.proof_of (hExit : EllipsoidExit.Stmt) : TripExit.Stmt := by
  intro d 𝔟 E₀ β e m₀ hd h2000 hE hβ hm₀ hcb s c E M M' δ w₀ hc hEE hM hM' hδ hw₀
  obtain ⟨CL, hCL0, hCL⟩ := hE.two_levels e c 0 hβ.quarter_le hβ.le_half hc
  have hE0 : 0 ≤ E := (hE.nonneg _ _).trans hEE
  obtain ⟨cm, hcm0, hcm⟩ := W8.lintegral_faceSum_mass_rpow d s (q := 1) le_rfl
  set r₁ : ℝ := δ + CL + E + 7 with hr₁
  set r₂ : ℝ := M' + δ + r₁ + 3 with hr₂
  set r₃ : ℝ := (r₂ + 2) * d + δ + 2 with hr₃
  have hr₁0 : 0 ≤ r₁ := by positivity
  have hr₂0 : 0 ≤ r₂ := by positivity
  have hr₃0 : 0 ≤ r₃ := by positivity
  obtain ⟨Cx, hCx0, hCx⟩ := hExit d 𝔟 E₀ β e m₀ hd h2000 hE hβ hm₀ hcb s c E M δ (w₀ + r₃) hc
    hEE hM hδ (by linarith)
  set k : ℕ := ⌈(w₀ + M' * d) / δ⌉₊ with hk
  set C : ℝ := (k.factorial : ℝ) + cm + Cx + 1 with hC
  refine ⟨C, by positivity, fun n S _ _ V K hn hK F m κ₀ hm => ?_⟩
  intro T t₀ t ht htT side Q hQ lo hi hbox
  have hF := hm.level
  have hV := hm.cellEnv
  have hU : 1 ≤ F.U := hF.one_le
  obtain ⟨hr, hLpd, hLr⟩ := level_shape hd hE hβ hc hEE hn hK hV hF
  have hd1 : 1 ≤ d := by omega
  set r : ℝ := F.radius β e E K with hrr
  set L : Mat d := F.L β e E K with hL
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2KU : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K1 hU
  have hTU : 2 * K * F.U ≤ T := by
    refine le_trans (le_of_eq (Real.rpow_one _).symm) ?_
    exact Real.rpow_le_rpow_of_exponent_le h2KU hM
  have h2KT : 2 * K ≤ T := le_trans (le_mul_of_one_le_right (by linarith) hU) hTU
  have hUT : F.U ≤ T := le_trans (le_mul_of_one_le_left (by linarith) h2K1) hTU
  have hT2 : 2 ≤ T := h2K.trans h2KT
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have h4T : (4 : ℝ) ≤ T ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact le_trans (le_of_eq (by norm_num)) (pow_le_pow_left₀ zero_le_two hT2 2)
  set τ : ℝ := T ^ δ with hτ
  have hτ1 : 1 ≤ τ := Real.one_le_rpow hT1 hδ.le
  have ht₀1 : 1 ≤ t₀ := one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ hr)
  have ht₀0 : 0 < t₀ := by linarith
  have ht1 : 1 ≤ t := ht₀1.trans ht
  have ht0 : 0 < t := by linarith
  set nT : ℕ := tripNumber T δ t t₀ with hnT
  have htt : 1 ≤ t / t₀ := (one_le_div ht₀0).2 ht
  have httT : t / t₀ ≤ T := (div_le_self ht0.le ht₀1).trans htT
  have hx : 1 ≤ τ * t / t₀ := by
    rw [mul_div_assoc]
    exact one_le_mul_of_one_le_of_one_le hτ1 htt
  have hnT1 : 1 ≤ nT := Nat.le_floor (by rw [← hτ, Nat.cast_one]; linarith)
  have hnTle : (nT : ℝ) ≤ T ^ (δ + 2) := by
    have h1 : (nT : ℝ) ≤ 1 + τ * t / t₀ := by
      refine le_trans (Nat.floor_le ?_) (le_of_eq ?_) <;> rw [← hτ]
      linarith
    have h2 : τ * t / t₀ ≤ τ * T := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left httT (by linarith)
    have h3 : 1 ≤ τ * T := one_le_mul_of_one_le_of_one_le hτ1 hT1
    have h5 : τ * T * 2 ≤ τ * T * T := mul_le_mul_of_nonneg_left hT2 (by positivity)
    rw [Real.rpow_add hT0, ← hτ, Real.rpow_two]
    exact le_trans (by linarith) (le_of_eq (by ring : τ * T * T = τ * T ^ 2))
  -- the size of `Q`
  have hop : opNorm L ≤ T ^ (CL + E + 5) := by
    have h1 : opNorm L ≤ (2 * K) ^ (CL + E) * F.U ^ (β + 1 / 2) :=
      (hCL β E hβ hEE n S V K hn hK hV F F hF rfl).2.2.2.2.2
    have h2 : (2 * K) ^ (CL + E) ≤ T ^ (CL + E) :=
      Real.rpow_le_rpow (by linarith) h2KT (by positivity)
    have h3 : F.U ^ (β + 1 / 2) ≤ T ^ (5 : ℝ) :=
      (Real.rpow_le_rpow (by linarith) hUT (by linarith [hβ.half_lt])).trans
        (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [hβ.le_four]))
    rw [Real.rpow_add hT0 (CL + E)]
    exact h1.trans (mul_le_mul h2 h3 (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg hT0.le _))
  have hQle : ∀ q ∈ Q, ∀ i, |(q i : ℝ)| ≤ T ^ r₁ := by
    intro q hq i
    rw [← Finset.mem_coe, hQ, mem_cellsMeeting_iff] at hq
    obtain ⟨v, hv, w, hw, he⟩ := hq
    have h1 := congrFun he i
    rw [smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : |(q i : ℝ)| ≤ 1 / 2 + 2 * τ * opNorm L := by
      have e1 : (q i : ℝ) = 2 * τ * (L *ᵥ w) i - v i := eq_sub_of_add_eq h1
      rw [e1]
      refine (abs_sub _ _).trans ?_
      rw [add_comm (1 / 2 : ℝ), abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * τ)]
      exact add_le_add (mul_le_mul_of_nonneg_left (LongRecord.abs_mulVec_le L w hw i)
        (by linarith)) (hv i)
    have h3 : τ * opNorm L ≤ T ^ (δ + (CL + E + 5)) := by
      rw [Real.rpow_add hT0 δ]
      exact mul_le_mul_of_nonneg_left hop (by linarith)
    have h4 : 1 ≤ T ^ (δ + (CL + E + 5)) := Real.one_le_rpow hT1 (by positivity)
    have e2 : T ^ r₁ = T ^ (2 : ℝ) * T ^ (δ + (CL + E + 5)) := by
      rw [← Real.rpow_add hT0]
      congr 1
      rw [hr₁]; ring
    have h5 := mul_le_mul_of_nonneg_right h4T (zero_le_one.trans h4)
    rw [e2]
    linarith
  have h0Q : (0 : Fin d → ℤ) ∈ Q := by
    rw [← Finset.mem_coe, hQ]
    exact zero_mem_cellsMeeting _
  -- the cells of the starts of the trips
  set B : Finset (Fin d → ℤ) := Finset.Icc lo hi with hB
  have hBcard : (B.card : ℝ) ≤ T ^ (M' * d) := by
    rw [Real.rpow_mul hT0.le, Real.rpow_natCast]
    exact card_Icc_le_pow lo hi (Real.rpow_nonneg hT0.le _) hbox
  set Z : Finset (Fin d → ℤ) := (fun C => C + Q)^[nT - 1] B with hZ
  have hZcard : (nT : ℝ) * (Z.card : ℝ) ≤ T ^ r₃ := by
    have hBd : ∀ z ∈ B, ∀ i, |(z i : ℝ) - lo i| ≤ T ^ M' := by
      intro z hz i
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hz
      have h3 : (lo i : ℝ) ≤ z i := by exact_mod_cast h1 i
      have h4 : (z i : ℝ) ≤ hi i := by exact_mod_cast h2 i
      rw [abs_of_nonneg (by linarith)]
      linarith [hbox i]
    have hfar : ∀ z ∈ Z, ∀ i, |(z i : ℝ) - lo i| ≤ T ^ r₂ := by
      intro z hz i
      refine (abs_le_of_mem_iterate B Q lo hBd hQle _ z hz i).trans ?_
      have h1 : ((nT - 1 : ℕ) : ℝ) * T ^ r₁ ≤ T ^ (δ + 2 + r₁) := by
        rw [Real.rpow_add hT0 (δ + 2)]
        exact mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.2 (Nat.sub_le _ _)) hnTle)
          (Real.rpow_nonneg hT0.le _)
      have h2 : T ^ M' ≤ T ^ (M' + δ + r₁ + 2) :=
        Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      have h3 : T ^ (δ + 2 + r₁) ≤ T ^ (M' + δ + r₁ + 2) :=
        Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      have h4 : T ^ (M' + δ + r₁ + 2) * 2 ≤ T ^ r₂ := by
        have e : T ^ r₂ = T ^ (M' + δ + r₁ + 2) * T := by
          rw [← Real.rpow_add_one hT0.ne']
          congr 1
          rw [hr₂]; ring
        rw [e]
        exact mul_le_mul_of_nonneg_left hT2 (Real.rpow_nonneg hT0.le _)
      linarith
    have h1 : (Z.card : ℝ) ≤ T ^ ((r₂ + 2) * d) := by
      refine (card_le_of_abs_le Z lo (Real.rpow_nonneg hT0.le _) hfar).trans ?_
      rw [Real.rpow_mul hT0.le, Real.rpow_natCast]
      refine pow_le_pow_left₀ (add_nonneg (mul_nonneg zero_le_two
        (Real.rpow_nonneg hT0.le _)) zero_le_one) ?_ d
      have h2 : 1 ≤ T ^ r₂ := Real.one_le_rpow hT1 hr₂0
      have h3 := mul_le_mul_of_nonneg_right h4T (zero_le_one.trans h2)
      rw [add_comm r₂, Real.rpow_add hT0 2 r₂]
      linarith
    have e : T ^ r₃ = T ^ (δ + 2) * T ^ ((r₂ + 2) * d) := by
      rw [← Real.rpow_add hT0]
      congr 1
      rw [hr₃]; ring
    rw [e]
    exact mul_le_mul hnTle h1 (Nat.cast_nonneg _) (Real.rpow_nonneg hT0.le _)
  -- the environment
  obtain ⟨hEs, hlaw, hmass⟩ := isEnvironment_side hm.environment side
  set Es := F.sideEnv V m κ₀ side with hEsdef
  set p : ℝ := t₀ / t with hp
  have hp1 : p ≤ 1 := (div_le_one ht0).2 ht
  set ε : ℝ := (1 - p) ^ nT with hε
  have hε0 : 0 ≤ ε := pow_nonneg (by linarith) _
  have hmm : ∀ y, Measurable fun x => ENNReal.ofReal (m x y) := fun y => by
    have h := (hEs.measurable_mass y).ennreal_ofReal
    rwa [hmass] at h
  set G : Sample d S → ℝ≥0∞ := fun x => ∑ a : FacePlace d n,
    ENNReal.ofReal (m x (0, a)) * (Es.walk t₀ x).prob (0, a) (exitSet (τ • L) (0, a)) with hG
  have hGa : ∀ a : FacePlace d n, Measurable fun x =>
      ENNReal.ofReal (m x (0, a)) * (Es.walk t₀ x).prob (0, a) (exitSet (τ • L) (0, a)) :=
    fun a => (hmm _).mul (measurable_prob hEs _ _ _)
  have hGm : Measurable G := Finset.measurable_sum _ fun a _ => hGa a
  have hGint : ∫⁻ x, G x ∂V.law ≤ ENNReal.ofReal ((2 * K) ^ Cx * T ^ (-(w₀ + r₃))) := by
    have h := hCx n S V K hn hK F m κ₀ hm t₀ le_rfl (ht.trans htT) side
    have e : (T ^ δ * √(t₀ / F.U)) • F.A = τ • L := by
      have h1 : √(t₀ / F.U) = r := by
        change √(F.U * r ^ 2 / F.U) = r
        rw [mul_div_cancel_left₀ _ (by linarith : F.U ≠ 0), Real.sqrt_sq (by linarith)]
      rw [h1, ← hτ, mul_smul]
      rfl
    change ∑ a : FacePlace d n, ∫⁻ x, ENNReal.ofReal (m x (0, a)) *
      (Es.walk t₀ x).prob (0, a) (exitSet ((T ^ δ * √(t₀ / F.U)) • F.A) (0, a)) ∂V.law ≤
        ENNReal.ofReal ((2 * K) ^ Cx * T ^ (-(w₀ + r₃))) at h
    rw [e] at h
    rw [hG, lintegral_finsetSum _ fun a _ => hGa a]
    exact h
  -- the sum over the starts, in one sample
  have hpt : ∀ᵐ x ∂V.law,
      ∑ z ∈ B, ∑ a : FacePlace d n, ENNReal.ofReal (m x (z, a)) *
        (Es.walk t x).tripExpect t₀ (z, a)
          ({L' | ¬ WalkPath.IsGoodTrips Prod.fst nT Q (z, a) L'}.indicator 1) ≤
      (∑ z ∈ B, ENNReal.ofReal (faceSum z (m x))) * ENNReal.ofReal ε +
        nT * ∑ z ∈ Z, G (shiftSample z x) := by
    rw [← hlaw]
    filter_upwards [hEs.isNetworkField, hEs.isSpeedMass] with x hfield hspeed
    set W := Es.walk t x with hW
    have hmx : Es.mass x = m x := by rw [hmass]
    rw [hmx] at hspeed
    have hm0 : ∀ y, 0 ≤ m x y := fun y =>
      (AdjointObservation.contactArea_pos d n).le.trans (hspeed.area_le y)
    have hadm : W.IsAdmissible := by
      rw [hW, WalkEnv.walk, hmx]
      exact AdjointObservation.isAdmissible_fieldWalk GlobalNetwork.proof hd1 hfield ht0
        hspeed.area_le
    have hWm : W.mass = m x := hmx
    have htr := (WalkTrips.proof (Fin d → ℤ) (Contact d n) (Fin d → ℤ) W hadm t₀ ht₀1 ht).2.2.2
      Prod.fst Q nT h0Q hnT1
    have h2 := htr.2.1 B
    rw [hWm, tsum_subtype_cells_eq B fun y => ENNReal.ofReal (m x y) *
        W.tripExpect t₀ y ({L' | ¬ WalkPath.IsGoodTrips Prod.fst nT Q y L'}.indicator 1),
      tsum_subtype_cells_eq B fun y => ENNReal.ofReal (m x y)] at h2
    have e1 : ∀ z ∈ B, ∑ a : FacePlace d n, ENNReal.ofReal (m x (z, a)) =
        ENNReal.ofReal (faceSum z (m x)) := fun z _ =>
      (ENNReal.ofReal_sum_of_nonneg fun a _ => hm0 _).symm
    rw [Finset.sum_congr rfl e1] at h2
    have hW₀ : ({ net := W.net, mass := m x, clock := W.clock, time := t₀ } :
        KilledWalk (Fin d → ℤ) (Contact d n)) = Es.walk t₀ x := by
      rw [← hmx]; rfl
    rw [hW₀] at h2
    refine h2.trans (add_le_add le_rfl (mul_le_mul' le_rfl ?_))
    rw [← hZ]
    have h3 := tsum_subtype_cells_eq Z fun y => ENNReal.ofReal (m x y) *
      (Es.walk t₀ x).prob y {l | ∃ z ∈ WalkPath.visited Prod.fst y l, z - y.1 ∉ Q}
    refine h3.le.trans (Finset.sum_le_sum fun z _ => ?_)
    refine Finset.sum_le_sum fun a _ => ?_
    have hmz : m (shiftSample z x) (0, a) = m x (z, a) := by
      have h := hEs.mass_shift z x (0, a)
      rw [hmass] at h
      rw [h]
      simp only [shiftContact, zero_add]
    rw [hmz]
    refine mul_le_mul' le_rfl ?_
    rw [prob_exit_shift hEs.mass_shift]
    refine ENNReal.tsum_le_tsum fun l => mul_le_mul' le_rfl ?_
    beta_reduce
    split_ifs with h4 h5
    · exact le_rfl
    · exact absurd (mem_exitSet_of_not_mem hd1 hLpd hLr hτ1 hQ (z, a) l h4) h5
    · exact zero_le
    · exact le_rfl
  -- the integrals
  have hIm : ∀ z, Measurable fun x => ENNReal.ofReal (faceSum z (m x)) := fun z => by
    have h := W8.measurable_ofReal_faceSum_mass hEs z
    rwa [hmass] at h
  have hIint : ∀ z, ∫⁻ x, ENNReal.ofReal (faceSum z (m x)) ∂V.law ≤
      ENNReal.ofReal ((2 * K) ^ cm) := fun z => by
    have h := hcm n S Es K F.U hK.le hEs z
    rw [hlaw, hmass] at h
    simpa only [ENNReal.rpow_one] using h
  have hGshift : ∀ z, ∫⁻ x, G (shiftSample z x) ∂V.law = ∫⁻ x, G x ∂V.law := fun z => by
    rw [← hlaw]
    exact WalkW7.lintegral_comp_shift hEs z hGm
  have hGsm : ∀ z, Measurable fun x => G (shiftSample z x) := fun z =>
    hGm.comp (WalkW7.measurePreserving_shift hEs z).measurable
  have hmeas : ∀ z a, Measurable fun x => ENNReal.ofReal (m x (z, a)) *
      (Es.walk t x).tripExpect t₀ (z, a)
        ({L' | ¬ WalkPath.IsGoodTrips Prod.fst nT Q (z, a) L'}.indicator 1) := fun z a =>
    (hmm _).mul (measurable_tripExpect hEs _ _ _ _)
  have hL1 : ∑ z ∈ B, ∑ a : FacePlace d n, ∫⁻ x, ENNReal.ofReal (m x (z, a)) *
        (Es.walk t x).tripExpect t₀ (z, a)
          ({L' | ¬ WalkPath.IsGoodTrips Prod.fst nT Q (z, a) L'}.indicator 1) ∂V.law ≤
      (∑ z ∈ B, ∫⁻ x, ENNReal.ofReal (faceSum z (m x)) ∂V.law) * ENNReal.ofReal ε +
        nT * ∑ z ∈ Z, ∫⁻ x, G (shiftSample z x) ∂V.law := by
    have e1 : ∑ z ∈ B, ∑ a : FacePlace d n, ∫⁻ x, ENNReal.ofReal (m x (z, a)) *
          (Es.walk t x).tripExpect t₀ (z, a)
            ({L' | ¬ WalkPath.IsGoodTrips Prod.fst nT Q (z, a) L'}.indicator 1) ∂V.law =
        ∫⁻ x, ∑ z ∈ B, ∑ a : FacePlace d n, ENNReal.ofReal (m x (z, a)) *
          (Es.walk t x).tripExpect t₀ (z, a)
            ({L' | ¬ WalkPath.IsGoodTrips Prod.fst nT Q (z, a) L'}.indicator 1) ∂V.law := by
      rw [lintegral_finsetSum _ fun z _ => Finset.measurable_sum _ fun a _ => hmeas z a]
      exact Finset.sum_congr rfl fun z _ => (lintegral_finsetSum _ fun a _ => hmeas z a).symm
    rw [e1]
    refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
    rw [lintegral_add_left ((Finset.measurable_sum _ fun z _ => hIm z).mul_const _),
      lintegral_mul_const _ (Finset.measurable_sum _ fun z _ => hIm z),
      lintegral_finsetSum _ fun z _ => hIm z,
      lintegral_const_mul _ (Finset.measurable_sum _ fun z _ => hGsm z),
      lintegral_finsetSum _ fun z _ => hGsm z]
  refine hL1.trans ?_
  -- the tail of the number of trips
  have hεle : ε ≤ (k.factorial : ℝ) * T ^ (-(w₀ + M' * d)) := by
    have h1 : τ ≤ nT * p := by
      have h2 : τ * t / t₀ ≤ nT := by
        have h3 := Nat.lt_floor_add_one (1 + T ^ δ * t / t₀)
        rw [← hτ] at h3
        have e : nT = ⌊1 + τ * t / t₀⌋₊ := rfl
        rw [← e] at h3
        linarith
      have e : τ * t / t₀ * p = τ := by
        rw [hp]; field_simp
      calc τ = τ * t / t₀ * p := e.symm
        _ ≤ nT * p := mul_le_mul_of_nonneg_right h2 (by positivity)
    have h2 : ε ≤ Real.exp (-τ) := by
      refine (pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg p) nT).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith)
    have h3 : T ^ (w₀ + M' * d) ≤ τ ^ k := by
      rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
      refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
      have h4 := Nat.le_ceil ((w₀ + M' * d) / δ)
      rw [← hk, div_le_iff₀ hδ] at h4
      linarith
    have h4 : τ ^ k / (k.factorial : ℝ) ≤ Real.exp τ :=
      Real.pow_div_factorial_le_exp τ (by linarith) k
    have hk0 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    rw [Real.rpow_neg hT0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hT0 _)]
    rw [div_le_iff₀ hk0] at h4
    calc ε * T ^ (w₀ + M' * d) ≤ Real.exp (-τ) * (Real.exp τ * k.factorial) :=
          mul_le_mul h2 (h3.trans h4) (Real.rpow_nonneg hT0.le _) (Real.exp_nonneg _)
      _ = k.factorial := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hA : (∑ z ∈ B, ∫⁻ x, ENNReal.ofReal (faceSum z (m x)) ∂V.law) * ENNReal.ofReal ε ≤
      ENNReal.ofReal ((k.factorial : ℝ) * (2 * K) ^ cm * T ^ (-w₀)) := by
    have h1 : ∑ z ∈ B, ∫⁻ x, ENNReal.ofReal (faceSum z (m x)) ∂V.law ≤
        ENNReal.ofReal (T ^ (M' * d) * (2 * K) ^ cm) := by
      refine (Finset.sum_le_sum fun z _ => hIint z).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hBcard (Real.rpow_nonneg (by linarith) _))
    refine (mul_le_mul' h1 (ENNReal.ofReal_le_ofReal hεle)).trans ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hT0.le _)
      (Real.rpow_nonneg (by linarith) _))]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have e : T ^ (M' * d) * T ^ (-(w₀ + M' * d)) = T ^ (-w₀) := by
      rw [← Real.rpow_add hT0]
      congr 1
      ring
    rw [← e]
    ring
  have hBt : (nT : ℝ≥0∞) * ∑ z ∈ Z, ∫⁻ x, G (shiftSample z x) ∂V.law ≤
      ENNReal.ofReal ((2 * K) ^ Cx * T ^ (-w₀)) := by
    rw [Finset.sum_congr rfl fun z _ => hGshift z, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      ← Nat.cast_mul]
    refine (mul_le_mul' le_rfl hGint).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : T ^ r₃ * T ^ (-(w₀ + r₃)) = T ^ (-w₀) := by
      rw [← Real.rpow_add hT0]
      congr 1
      ring
    refine (mul_le_mul_of_nonneg_right hZcard (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg hT0.le _))).trans (le_of_eq ?_)
    rw [← e]
    ring
  refine (add_le_add hA hBt).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hT0.le _))
    (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hT0.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hT0.le _)
  -- the constants
  have hfac : (k.factorial : ℝ) ≤ (2 * K) ^ (k.factorial : ℝ) :=
    W8.le_two_mul_rpow_self (Nat.cast_nonneg _) hK.le
  have h1 : (k.factorial : ℝ) * (2 * K) ^ cm ≤ (2 * K) ^ ((k.factorial : ℝ) + cm) := by
    rw [Real.rpow_add (by linarith : (0 : ℝ) < 2 * K)]
    exact mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg (by linarith) _)
  have h2 : (2 * K) ^ ((k.factorial : ℝ) + cm) ≤ (2 * K) ^ ((k.factorial : ℝ) + cm + Cx) :=
    Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)
  have h3 : (2 * K) ^ Cx ≤ (2 * K) ^ ((k.factorial : ℝ) + cm + Cx) :=
    Real.rpow_le_rpow_of_exponent_le h2K1 (by
      have : (0 : ℝ) ≤ k.factorial := Nat.cast_nonneg _
      linarith)
  have h4 : (2 * K) ^ ((k.factorial : ℝ) + cm + Cx) * 2 ≤ (2 * K) ^ C := by
    rw [hC, Real.rpow_add_one (by linarith : (2 * K : ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left h2K (Real.rpow_nonneg (by linarith) _)
  linarith

end HDHC
