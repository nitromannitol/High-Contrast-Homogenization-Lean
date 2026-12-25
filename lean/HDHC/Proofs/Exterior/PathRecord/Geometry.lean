module

public import HDHC.Defs.Exterior.Cut
import HDHC.Defs.Network.Facts
import HDHC.Proofs.Compact.ShapeAxioms.Forms

/-!
# The faces that meet the region of the datum

The set `Z_0` of the cells `z` for which the face `P_z` meets `x_0 + R 𝓑`, `𝓑 = n_t A_U B(0,1)`, has
at least `V_t` and at most `16 (R+1)^4 V_t` elements if `𝓑` contains balls of radius two. Only the
volume and two bounds for `n_t A_U` are used.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtG

variable {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)

/-- `n_t A_U`. -/
noncomputable def shapeMap : Mat 4 := D.timeLength • D.F.A

theorem region_eq (r : ℝ) : D.region r = ellipsoid D.x₀ (r • shapeMap D) := by
  rw [ThinData.region, shapeMap, smul_smul]

theorem mem_region_of {r : ℝ} (hr : 0 < r) {u : Vec 4} (hu : vecNormSq u < r ^ 2) :
    D.x₀ + shapeMap D *ᵥ u ∈ D.region r := by
  rw [region_eq]
  refine ⟨r⁻¹ • u, ?_, ?_⟩
  · have h : vecNormSq (r⁻¹ • u) = (r ^ 2)⁻¹ * vecNormSq u := by
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h, inv_mul_lt_iff₀ (by positivity), mul_one]
    exact hu
  · rw [smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

theorem exists_of_mem_region {r : ℝ} (hr : 0 < r) {x : Vec 4} (hx : x ∈ D.region r) :
    ∃ u : Vec 4, vecNormSq u < r ^ 2 ∧ x = D.x₀ + shapeMap D *ᵥ u := by
  rw [region_eq] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  refine ⟨r • w, ?_, by rw [smul_mulVec, mulVec_smul]⟩
  have h : vecNormSq (r • w) = r ^ 2 * vecNormSq w := by
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  exact mul_lt_of_lt_one_right (by positivity) hw

theorem vecNormSq_add_lt {u v : Vec 4} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : vecNormSq u < a ^ 2) (hv : vecNormSq v ≤ b ^ 2) : vecNormSq (u + v) < (a + b) ^ 2 := by
  have h0 : ∀ w : Vec 4, 0 ≤ vecNormSq w := fun w => by
    unfold vecNormSq vecDot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have h1 : (vecDot u v) ^ 2 ≤ (a * b) ^ 2 := by
    refine (vecDot_sq_le u v).trans ?_
    rw [mul_pow]
    exact mul_le_mul hu.le hv (h0 v) (sq_nonneg _)
  have h2 : vecDot u v ≤ a * b := le_of_sq_le_sq h1 (mul_nonneg ha hb)
  have h3 : vecNormSq (u + v) = vecNormSq u + 2 * vecDot u v + vecNormSq v := by
    simp only [vecNormSq, vecDot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3]
  nlinarith

/-! ## Volumes -/

/-- The cube of side one about the center of a cell. -/
def cube (z : Fin 4 → ℤ) : Set (Vec 4) :=
  Set.univ.pi fun i => Set.Ico ((z i : ℝ) - 1 / 2) ((z i : ℝ) + 1 / 2)

theorem measurableSet_cube (z : Fin 4 → ℤ) : MeasurableSet (cube z) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem volume_cube (z : Fin 4 → ℤ) : volume (cube z) = 1 := by
  rw [cube, volume_pi_pi]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Real.volume_Ico, show (z i : ℝ) + 1 / 2 - ((z i : ℝ) - 1 / 2) = 1 by ring,
    ENNReal.ofReal_one]

theorem pairwiseDisjoint_cube (F : Set (Fin 4 → ℤ)) : F.PairwiseDisjoint cube := by
  intro z _ z' _ hne
  refine Set.disjoint_left.2 fun p hp hp' => hne (funext fun i => ?_)
  have h1 := hp i (Set.mem_univ _)
  have h2 := hp' i (Set.mem_univ _)
  have h3 : (z i : ℝ) < z' i + 1 := by linarith [h1.1, h2.2]
  have h4 : (z' i : ℝ) < z i + 1 := by linarith [h2.1, h1.2]
  have h5 : z i < z' i + 1 := by exact_mod_cast h3
  have h6 : z' i < z i + 1 := by exact_mod_cast h4
  omega

/-- The open unit ball of `ℝ^4`. -/
def unitBall : Set (Vec 4) := {w | vecNormSq w < 1}

theorem one_le_volume_unitBall : 1 ≤ volume unitBall := by
  have h : (Set.univ.pi fun _ : Fin 4 => Set.Ioo (-(1 / 2) : ℝ) (1 / 2)) ⊆ unitBall := by
    intro w hw
    have h1 : ∀ i, w i * w i < 1 / 4 := fun i => by
      have h2 := hw i (Set.mem_univ _)
      nlinarith [h2.1, h2.2]
    change ∑ i, w i * w i < 1
    rw [Fin.sum_univ_four]
    linarith [h1 0, h1 1, h1 2, h1 3]
  refine le_trans (le_of_eq ?_) (measure_mono h)
  rw [volume_pi_pi, Finset.prod_eq_one]
  intro i _
  rw [Real.volume_Ioo, show (1 / 2 : ℝ) - -(1 / 2) = 1 by ring, ENNReal.ofReal_one]

theorem volume_unitBall_le : volume unitBall ≤ 16 := by
  have h : unitBall ⊆ Set.univ.pi fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1 := by
    intro w hw i _
    have h1 : w i * w i ≤ vecNormSq w :=
      Finset.single_le_sum (f := fun i => w i * w i) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    have h2 : w i * w i < 1 := h1.trans_lt hw
    exact ⟨by nlinarith, by nlinarith⟩
  refine (measure_mono h).trans (le_of_eq ?_)
  rw [volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show (1 : ℝ) - -1 = 2 by ring, ENNReal.ofReal_ofNat]
  norm_num

theorem volume_region {r : ℝ} (hr : 0 ≤ r) (hV : 0 < D.vol) :
    volume (D.region r) = ENNReal.ofReal (r ^ 4 * D.vol) * volume unitBall := by
  have h : D.region r = (fun y => D.x₀ + y) '' (Matrix.toLin' (r • shapeMap D) '' unitBall) := by
    rw [region_eq, Set.image_image]
    ext x
    simp only [ellipsoid, unitBall, Matrix.toLin'_apply, Set.mem_image, Set.mem_ofPred_eq]
    exact exists_congr fun w => and_congr_right fun _ => eq_comm
  have hdet : LinearMap.det (Matrix.toLin' (r • shapeMap D)) = r ^ 4 * D.vol := by
    rw [LinearMap.det_toLin', Matrix.det_smul, Fintype.card_fin]
    rfl
  rw [h, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, hdet,
    abs_of_nonneg (mul_nonneg (pow_nonneg hr _) hV.le)]

/-! ## The starting cells -/

/-- The position of a contact of the cell `z` differs from every point of the cube of `z` by a
vector of square at most four. -/
theorem vecNormSq_sub_le {z : Fin 4 → ℤ} (s : FacePlace 4 n) {p : Vec 4} (hp : p ∈ cube z) :
    vecNormSq (p - Contact.point (z, s)) ≤ 4 ∧
      vecNormSq (Contact.point (z, s) - p) ≤ 4 := by
  have h : ∀ i, (p i - Contact.point (z, s) i) * (p i - Contact.point (z, s) i) ≤ 1 := by
    intro i
    have h1 := hp i (Set.mem_univ _)
    have h2 := abs_le.1 (Terminal.point_mem (⟨s.1, true, s.2⟩ : Terminal 4 n) i)
    have h3 : Contact.point (z, s) i =
        (z i : ℝ) + (⟨s.1, true, s.2⟩ : Terminal 4 n).point i := rfl
    rw [h3]
    have h4 : -1 ≤ p i - ((z i : ℝ) + (⟨s.1, true, s.2⟩ : Terminal 4 n).point i) := by
      linarith [h1.1, h2.2]
    have h5 : p i - ((z i : ℝ) + (⟨s.1, true, s.2⟩ : Terminal 4 n).point i) ≤ 1 := by
      linarith [h1.2, h2.1]
    nlinarith
  have h6 : vecNormSq (p - Contact.point (z, s)) ≤ 4 := by
    change ∑ i, (p i - Contact.point (z, s) i) * (p i - Contact.point (z, s) i) ≤ 4
    exact (Finset.sum_le_sum fun i _ => h i).trans (by simp)
  refine ⟨h6, le_trans (le_of_eq ?_) h6⟩
  unfold vecNormSq vecDot
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

/-- What is used about `n_t A_U`: it is invertible and does not shorten a vector. -/
structure ShapeBig : Prop where
  vol_pos : 0 < D.vol
  low : ∀ u : Vec 4, 4 * vecNormSq u ≤ vecNormSq (shapeMap D *ᵥ u)

theorem exists_shift {D : ThinData n S} (h : ShapeBig D) {v : Vec 4} (hv : vecNormSq v ≤ 4) :
    ∃ u : Vec 4, vecNormSq u ≤ 1 ^ 2 ∧ shapeMap D *ᵥ u = v := by
  have hdet : IsUnit (shapeMap D).det := isUnit_iff_ne_zero.2 (ne_of_gt h.vol_pos)
  have hv' : shapeMap D *ᵥ ((shapeMap D)⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  refine ⟨(shapeMap D)⁻¹ *ᵥ v, ?_, hv'⟩
  have h1 := h.low ((shapeMap D)⁻¹ *ᵥ v)
  rw [hv'] at h1
  linarith

theorem exists_startCells {D : ThinData n S} (h : ShapeBig D) {R : ℝ} (hR : 2 ≤ R) :
    ∃ Z : Finset (Fin 4 → ℤ),
      (∀ z, z ∈ Z ↔ ∃ s : FacePlace 4 n, Contact.point (z, s) ∈ D.region R) ∧
      Z.Nonempty ∧ D.vol ≤ Z.card ∧ (Z.card : ℝ) ≤ 16 * (R + 1) ^ 4 * D.vol := by
  set Y : Set (Fin 4 → ℤ) := {z | ∃ s : FacePlace 4 n, Contact.point (z, s) ∈ D.region R} with hY
  have hR0 : 0 < R := by linarith
  -- the cubes of the starting cells are in the larger region
  have hup : ∀ z ∈ Y, cube z ⊆ D.region (R + 1) := by
    rintro z ⟨s, hs⟩ p hp
    obtain ⟨u, hu, hq⟩ := exists_of_mem_region D hR0 hs
    obtain ⟨v, hv, hpq⟩ := exists_shift h (vecNormSq_sub_le s hp).1
    have h1 : p = D.x₀ + shapeMap D *ᵥ (u + v) := by
      rw [mulVec_add, ← add_assoc, ← hq, hpq]
      abel
    rw [h1]
    exact mem_region_of D (by linarith) (vecNormSq_add_lt hR0.le zero_le_one hu hv)
  have hcard : ∀ F : Finset (Fin 4 → ℤ), ↑F ⊆ Y →
      (F.card : ℝ) ≤ 16 * (R + 1) ^ 4 * D.vol := by
    intro F hF
    have h1 : (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (16 * (R + 1) ^ 4 * D.vol) := by
      have h2 : volume (⋃ z ∈ F, cube z) = F.card := by
        rw [measure_biUnion_finset (pairwiseDisjoint_cube _) fun z _ => measurableSet_cube z]
        simp [volume_cube]
      rw [← h2]
      refine (measure_mono (Set.iUnion₂_subset fun z hz => hup z (hF hz))).trans ?_
      rw [volume_region D (by linarith) h.vol_pos,
        show 16 * (R + 1) ^ 4 * D.vol = (R + 1) ^ 4 * D.vol * 16 by ring,
        ENNReal.ofReal_mul (mul_nonneg (by positivity) h.vol_pos.le), ENNReal.ofReal_ofNat]
      exact mul_le_mul_right volume_unitBall_le _
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal
      (mul_nonneg (by positivity) h.vol_pos.le)] at h3
  have hfin : Y.Finite := by
    by_contra hinf
    obtain ⟨F, hF, hFc⟩ := Set.Infinite.exists_subset_card_eq hinf
      (⌈16 * (R + 1) ^ 4 * D.vol⌉₊ + 1)
    have h1 := hcard F hF
    rw [hFc] at h1
    push_cast at h1
    linarith [Nat.le_ceil (16 * (R + 1) ^ 4 * D.vol)]
  have hmem : ∀ z, z ∈ hfin.toFinset ↔ ∃ s, Contact.point (z, s) ∈ D.region R :=
    fun z => hfin.mem_toFinset
  have hlow : D.vol ≤ hfin.toFinset.card := by
    have hcover : D.region 1 ⊆ ⋃ z ∈ hfin.toFinset, cube z := by
      intro p hp
      set z : Fin 4 → ℤ := fun i => ⌊p i + 1 / 2⌋ with hz
      have hpz : p ∈ cube z := fun i _ => by
        have h1 := Int.floor_le (p i + 1 / 2)
        have h2 := Int.lt_floor_add_one (p i + 1 / 2)
        exact ⟨by simp only [hz]; linarith, by simp only [hz]; linarith⟩
      have s : FacePlace 4 n := ⟨0, fun _ => ⟨0, by positivity⟩⟩
      obtain ⟨u, hu, hq⟩ := exists_of_mem_region D one_pos hp
      obtain ⟨v, hv, hpq⟩ := exists_shift h (vecNormSq_sub_le s hpz).2
      have h1 : Contact.point (z, s) = D.x₀ + shapeMap D *ᵥ (u + v) := by
        rw [mulVec_add, ← add_assoc, ← hq, hpq]
        abel
      have h2 : Contact.point (z, s) ∈ D.region R := by
        rw [h1]
        refine mem_region_of D hR0 ((vecNormSq_add_lt zero_le_one zero_le_one hu hv).trans_le ?_)
        nlinarith
      exact Set.mem_biUnion ((hmem z).2 ⟨s, h2⟩) hpz
    have h1 : ENNReal.ofReal D.vol ≤ (hfin.toFinset.card : ℝ≥0∞) := by
      calc ENNReal.ofReal D.vol ≤ ENNReal.ofReal D.vol * volume unitBall :=
            le_mul_of_one_le_right' one_le_volume_unitBall
        _ = volume (D.region 1) := by
            rw [volume_region D zero_le_one h.vol_pos, one_pow, one_mul]
        _ ≤ volume (⋃ z ∈ hfin.toFinset, cube z) := measure_mono hcover
        _ ≤ ∑ z ∈ hfin.toFinset, volume (cube z) := measure_biUnion_finset_le _ _
        _ = _ := by simp [volume_cube]
    have h3 := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h1
    rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal h.vol_pos.le] at h3
  refine ⟨hfin.toFinset, hmem, ?_, hlow, hcard _ (by rw [Set.Finite.coe_toFinset])⟩
  rw [← Finset.card_pos]
  exact_mod_cast h.vol_pos.trans_le hlow

/-! ## Norm bounds -/

/-- The maximum norm of `x - x_0` for `x ∈ x_0 + r 𝓑`. -/
theorem norm_sub_le_of_mem_region {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 ≤ Λ)
    (hup : ∀ u : Vec 4, vecNormSq (shapeMap D *ᵥ u) ≤ Λ * vecNormSq u) {x : Vec 4}
    (hx : x ∈ D.region r) : ‖x - D.x₀‖ ≤ r * √Λ := by
  obtain ⟨u, hu, rfl⟩ := exists_of_mem_region D hr hx
  rw [add_sub_cancel_left]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hr.le (Real.sqrt_nonneg _))).2 fun i => ?_
  have h1 : (shapeMap D *ᵥ u) i * (shapeMap D *ᵥ u) i ≤ vecNormSq (shapeMap D *ᵥ u) :=
    Finset.single_le_sum (f := fun i => (shapeMap D *ᵥ u) i * (shapeMap D *ᵥ u) i)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h2 : ((shapeMap D *ᵥ u) i) ^ 2 ≤ (r * √Λ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hΛ, pow_two, mul_comm (r ^ 2)]
    exact h1.trans ((hup u).trans (mul_le_mul_of_nonneg_left hu.le hΛ))
  rw [Real.norm_eq_abs]
  exact abs_le_of_sq_le_sq h2 (mul_nonneg hr.le (Real.sqrt_nonneg _))

/-- The center of a starting cell is near `x_0`. -/
theorem norm_cell_le {R M : ℝ} {z : Fin 4 → ℤ} (s : FacePlace 4 n)
    (h : ‖Contact.point (z, s) - D.x₀‖ ≤ M) (_hR : 0 ≤ R) : ‖intVec z - D.x₀‖ ≤ M + 1 / 2 := by
  have h1 : ‖intVec z - Contact.point (z, s)‖ ≤ 1 / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    have h2 : Contact.point (z, s) i =
        (z i : ℝ) + (⟨s.1, true, s.2⟩ : Terminal 4 n).point i := rfl
    rw [Pi.sub_apply, h2, Real.norm_eq_abs]
    have h3 : intVec z i - ((z i : ℝ) + (⟨s.1, true, s.2⟩ : Terminal 4 n).point i) =
        -(⟨s.1, true, s.2⟩ : Terminal 4 n).point i := by
      simp [intVec]
    rw [h3, abs_neg]
    exact Terminal.point_mem _ i
  have h4 := norm_sub_le_norm_sub_add_norm_sub (intVec z) (Contact.point (z, s)) D.x₀
  linarith

end HDHC.ExtG
