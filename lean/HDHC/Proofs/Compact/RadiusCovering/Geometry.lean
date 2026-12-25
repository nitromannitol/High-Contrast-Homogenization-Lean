module

public import HDHC.Defs.Compact.SanityCarrier
public import HDHC.Proofs.Compact.RadiusCovering.Partition
public import HDHC.Defs.Network.Facts
public import HDHC.Defs.SanityLinear
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Ellipsoids, lattice counts and constants

Helpers of `RadiusCovering.Stmt`, `CompactOneRadius.Stmt` and `MomentAmplification.Stmt`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK2

variable {d n : ℕ} {S : Type*}

/-! ## The Euclidean length -/

/-- The Euclidean length of a vector of `Vec d`, whose own norm is the maximum norm. -/
noncomputable def eLen (v : Vec d) : ℝ := ‖WithLp.toLp 2 v‖

theorem eLen_nonneg (v : Vec d) : 0 ≤ eLen v := norm_nonneg _

theorem vecNormSq_eq_eLen_sq (v : Vec d) : vecNormSq v = eLen v ^ 2 := by
  rw [eLen, EuclideanSpace.norm_sq_eq]
  simp [vecNormSq, vecDot, sq]

theorem eLen_add_le (v w : Vec d) : eLen (v + w) ≤ eLen v + eLen w := by
  simp only [eLen, WithLp.toLp_add]
  exact norm_add_le _ _

theorem eLen_sub_comm (v w : Vec d) : eLen (v - w) = eLen (w - v) := by
  simp only [eLen, WithLp.toLp_sub]
  exact norm_sub_rev _ _

theorem eLen_sub_le (u v w : Vec d) : eLen (u - w) ≤ eLen (u - v) + eLen (v - w) := by
  have h := eLen_add_le (u - v) (v - w)
  rwa [sub_add_sub_cancel] at h

theorem eLen_lt_iff {v : Vec d} {t : ℝ} (ht : 0 ≤ t) : eLen v < t ↔ vecNormSq v < t ^ 2 := by
  rw [vecNormSq_eq_eLen_sq, pow_lt_pow_iff_left₀ (eLen_nonneg v) ht two_ne_zero]

theorem eLen_le_iff {v : Vec d} {t : ℝ} (ht : 0 ≤ t) : eLen v ≤ t ↔ vecNormSq v ≤ t ^ 2 := by
  rw [vecNormSq_eq_eLen_sq, pow_le_pow_iff_left₀ (eLen_nonneg v) ht two_ne_zero]

theorem abs_apply_le_eLen (v : Vec d) (i : Fin d) : |v i| ≤ eLen v := by
  have h : v i ^ 2 ≤ eLen v ^ 2 := by
    rw [← vecNormSq_eq_eLen_sq, vecNormSq, vecDot, sq]
    exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq h (eLen_nonneg v)

/-- A point of the closed unit cell has length at most `√d / 2`. -/
theorem eLen_le_of_mem_closedCell {y : Vec d} (hy : y ∈ closedCell d) : eLen y ≤ √d / 2 := by
  have h0 : 0 ≤ √(d : ℝ) / 2 := by positivity
  rw [eLen_le_iff h0, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have h1 : ∀ i, y i * y i ≤ 1 / 4 := by
    intro i
    have h2 := abs_le.1 (hy i)
    nlinarith [h2.1, h2.2]
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  refine h.trans (le_of_eq ?_)
  simp
  ring

/-! ## Lattice counts -/

/-- A finite set of points of `ϱ ℤ^d` within `R` of a point, in each coordinate. -/
theorem card_le_of_forall_abs_le {ϱ R : ℝ} (hϱ : 0 < ϱ) (hR : 0 ≤ R) (η : Vec d)
    (T : Finset (Fin d → ℤ)) (h : ∀ k ∈ T, ∀ i, |ϱ * k i - η i| ≤ R) :
    (T.card : ℝ) ≤ (2 * R / ϱ + 1) ^ d := by
  have hsub : T ⊆ Fintype.piFinset fun i =>
      Finset.Icc ⌈(η i - R) / ϱ⌉ ⌊(η i + R) / ϱ⌋ := by
    intro k hk
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨?_, ?_⟩
    · rw [Int.ceil_le, div_le_iff₀ hϱ]
      have := (abs_le.1 (h k hk i)).1
      linarith
    · rw [Int.le_floor, le_div_iff₀ hϱ]
      have := (abs_le.1 (h k hk i)).2
      linarith
  have h1 : ∀ i, ((Finset.Icc ⌈(η i - R) / ϱ⌉ ⌊(η i + R) / ϱ⌋).card : ℝ) ≤ 2 * R / ϱ + 1 := by
    intro i
    have h0 : 0 ≤ 2 * R / ϱ + 1 := by positivity
    have h2 : (η i + R) / ϱ = (η i - R) / ϱ + 2 * R / ϱ := by ring
    rw [Int.card_Icc]
    have h3 := Int.floor_le ((η i + R) / ϱ)
    have h4 := Int.le_ceil ((η i - R) / ϱ)
    rcases le_or_gt 0 (⌊(η i + R) / ϱ⌋ + 1 - ⌈(η i - R) / ϱ⌉) with h5 | h5
    · have h6 : (((⌊(η i + R) / ϱ⌋ + 1 - ⌈(η i - R) / ϱ⌉).toNat : ℕ) : ℝ) =
          (⌊(η i + R) / ϱ⌋ : ℝ) + 1 - ⌈(η i - R) / ϱ⌉ := by
        have h7 := Int.toNat_of_nonneg h5
        exact_mod_cast h7
      rw [h6]
      linarith
    · rw [Int.toNat_of_nonpos h5.le]
      simpa using h0
  refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans ?_
  rw [Fintype.card_piFinset, Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => h1 i).trans ?_
  simp

/-! ## Matrices with a shortest radius at least one -/

theorem det_ne_zero_of_hasRadiusGE {L : Mat d} (h : HasRadiusGE L 1) : L.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hLv⟩ := exists_mulVec_eq_zero_iff.2 h0
  have h1 := h v
  rw [hLv, one_pow, one_mul] at h1
  have h2 : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
  have h3 : eLen v ^ 2 = 0 := by
    rw [← vecNormSq_eq_eLen_sq]
    exact le_antisymm (h1.trans h2.le) (by rw [vecNormSq_eq_eLen_sq]; positivity)
  refine hv (funext fun i => ?_)
  have h4 := abs_apply_le_eLen v i
  rw [pow_eq_zero_iff two_ne_zero |>.1 h3] at h4
  exact abs_nonpos_iff.1 h4

theorem inv_mulVec_mulVec {L : Mat d} (h : L.det ≠ 0) (v : Vec d) : L⁻¹ *ᵥ (L *ᵥ v) = v := by
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h), one_mulVec]

theorem mulVec_inv_mulVec {L : Mat d} (h : L.det ≠ 0) (v : Vec d) : L *ᵥ (L⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), one_mulVec]

theorem eLen_inv_mulVec_le {L : Mat d} (h : HasRadiusGE L 1) (v : Vec d) :
    eLen (L⁻¹ *ᵥ v) ≤ eLen v := by
  have h1 := h (L⁻¹ *ᵥ v)
  rw [mulVec_inv_mulVec (det_ne_zero_of_hasRadiusGE h), one_pow, one_mul] at h1
  rw [eLen_le_iff (eLen_nonneg v), ← vecNormSq_eq_eLen_sq]
  exact h1

/-- A positive multiple of the matrix of a level, with shortest radius at least one, forces the
matrix to be positive definite. -/
theorem posDef_of_hasRadiusGE (F : Level d n S) {r : ℝ} (h : HasRadiusGE (r • F.A) 1) :
    F.A.PosDef := by
  have h1 : F.A.det ≠ 0 := by
    have h2 := det_ne_zero_of_hasRadiusGE h
    rw [det_smul] at h2
    exact right_ne_zero_of_mul h2
  exact (psdSqrt_posSemidef F.M).posDef_iff_det_ne_zero.2 h1

/-! ## Ellipsoids -/

theorem mem_ellipsoid_smul_iff {L : Mat d} (hL : L.det ≠ 0) {t : ℝ} (ht : 0 < t)
    (x₀ x : Vec d) : x ∈ ellipsoid x₀ (t • L) ↔ eLen (L⁻¹ *ᵥ (x - x₀)) < t := by
  have hq : ∀ (s : ℝ) (w : Vec d), vecNormSq (s • w) = s ^ 2 * vecNormSq w := by
    intro s w
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [eLen_lt_iff ht.le]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [add_sub_cancel_left, smul_mulVec, ← mulVec_smul, inv_mulVec_mulVec hL, hq]
    exact mul_lt_of_lt_one_right (by positivity) hw
  · intro h
    refine ⟨t⁻¹ • (L⁻¹ *ᵥ (x - x₀)), ?_, ?_⟩
    · rw [hq, inv_pow, inv_mul_lt_one₀ (by positivity)]
      exact h
    · rw [smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul,
        mulVec_inv_mulVec hL, add_sub_cancel]

/-- The volume of an ellipsoid does not depend on the centre and is homogeneous in the radius. -/
theorem volume_ellipsoid_smul (x₀ x₁ : Vec d) (L : Mat d) {t : ℝ} (ht : 0 ≤ t) :
    volume (ellipsoid x₀ (t • L)) = ENNReal.ofReal (t ^ d) * volume (ellipsoid x₁ L) := by
  have h : ∀ (x : Vec d) (M : Mat d), volume (ellipsoid x M) =
      ENNReal.ofReal |M.det| * volume {w : Vec d | vecNormSq w < 1} := by
    intro x M
    have h1 : ellipsoid x M =
        (fun y => -x + y) ⁻¹' (Matrix.toLin' M '' {w | vecNormSq w < 1}) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, by simp [Matrix.toLin'_apply]⟩
      · rintro ⟨w, hw, h⟩
        refine ⟨w, hw, ?_⟩
        rw [Matrix.toLin'_apply] at h
        rw [h, add_neg_cancel_left]
    rw [h1, measure_preimage_add, Measure.addHaar_image_linearMap, LinearMap.det_toLin']
  rw [h, h, det_smul, Fintype.card_fin, abs_mul, abs_of_nonneg (pow_nonneg ht d),
    ENNReal.ofReal_mul (pow_nonneg ht d), mul_assoc]

/-! ## Cells -/

/-- A cell that meets the ellipsoid of radius `Γ` has its centre within `Γ + √d / 2` of the centre
of the ellipsoid, in the linear coordinates. -/
theorem eLen_lt_of_mem_cellsMeeting {L : Mat d} (hL : HasRadiusGE L 1) {Γ : ℝ} (hΓ : 0 < Γ)
    {x₁ : Vec d} {z : Fin d → ℤ} (hz : z ∈ cellsMeeting (ellipsoid x₁ (Γ • L))) :
    eLen (L⁻¹ *ᵥ (intVec z - x₁)) < Γ + √d / 2 := by
  obtain ⟨y, hy, h⟩ := hz
  rw [mem_ellipsoid_smul_iff (det_ne_zero_of_hasRadiusGE hL) hΓ] at h
  have h1 := (eLen_inv_mulVec_le hL y).trans (eLen_le_of_mem_closedCell hy)
  have h2 := eLen_sub_le (L⁻¹ *ᵥ (intVec z - x₁)) (L⁻¹ *ᵥ (intVec z + y - x₁)) 0
  rw [sub_zero, sub_zero, ← mulVec_sub] at h2
  have h3 : intVec z - x₁ - (intVec z + y - x₁) = -y := by abel
  have h4 : eLen (L⁻¹ *ᵥ (-y)) = eLen (L⁻¹ *ᵥ y) := by
    simp only [mulVec_neg, eLen, WithLp.toLp_neg, norm_neg]
  rw [h3, h4] at h2
  linarith

/-! ## Cutoffs -/

/-- A cutoff vanishes outside its ellipsoid. -/
theorem eLen_lt_of_cutoff_ne_zero {L : Mat d} (hL : L.det ≠ 0) {t : ℝ} (ht : 0 < t) {x₀ : Vec d}
    {m : ℕ} {θ : Vec d → ℝ} (h : IsCutoff (t • L) x₀ m θ) {x : Vec d} (hx : θ x ≠ 0) :
    eLen (L⁻¹ *ᵥ (x - x₀)) < t :=
  (mem_ellipsoid_smul_iff hL ht x₀ x).1 (h.support (subset_tsupport θ hx))

/-! ## Samples -/

theorem ae_isNetwork_isIrreducible [MeasurableSpace S] {V : CellEnv d S} {c : ℝ}
    {F : Level d n S} (hF : IsLevel V c F) :
    ∀ᵐ x ∂V.law, ∀ z, IsNetwork (F.net (x z)) ∧ IsIrreducible (F.net (x z)) := by
  have hU : 0 < √F.U := Real.sqrt_pos.2 (lt_of_lt_of_le one_pos hF.one_le)
  filter_upwards [hF.inClass] with x hx z
  exact ⟨(hx z).isNetwork hU, (hx z).isIrreducible⟩

/-! ## Constants -/

/-- A nonnegative constant is absorbed into a power of `2K`. -/
theorem le_two_mul_rpow {K a : ℝ} (hK : 1 ≤ K) (ha : 0 ≤ a) : a ≤ (2 * K) ^ a := by
  have h1 : a ≤ (2 : ℝ) ^ a := by
    have h2 := one_add_mul_self_le_rpow_one_add (s := (1 : ℝ)) (p := a)
    rcases le_total 1 a with h | h
    · have h3 := h2 (by norm_num) h
      norm_num at h3
      linarith
    · exact h.trans (Real.one_le_rpow one_le_two ha)
  exact h1.trans (Real.rpow_le_rpow two_pos.le (by linarith) ha)

end HDHC.CompactK2
