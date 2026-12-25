import HDHCPlane.Defs.Kernel
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The matrix `𝐪`

Helpers for `GaussKernel.Stmt` and the other kernel statements. A matrix with `IsShape q Λ`, that
is, symmetric with `I ≤ 𝐪 ≤ Λ I`, has `1 ≤ det 𝐪 ≤ Λ²`, `|𝐪⁻¹ x| ≤ |x| ≤ Λ |𝐪⁻¹ x|`, and the change
of variables `x = 𝐪 u`.
-/

open MeasureTheory Matrix

namespace HDHC.Plane.P7

variable {q : Mat 2} {Λ : ℝ}

theorem vecNormSq_two (x : Vec 2) : vecNormSq x = x 0 ^ 2 + x 1 ^ 2 := by
  simp [vecNormSq, vecDot, Fin.sum_univ_two, sq]

theorem vecNormSq_nonneg' (x : Vec 2) : 0 ≤ vecNormSq x := by
  rw [vecNormSq_two]; positivity

theorem vecNormSq_le_two_mul_norm_sq (x : Vec 2) : vecNormSq x ≤ 2 * ‖x‖ ^ 2 := by
  have h (i : Fin 2) : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    have := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at this
    exact (sq_abs (x i)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) this 2)
  rw [vecNormSq_two]
  linarith [h 0, h 1]

theorem norm_sq_le_vecNormSq (x : Vec 2) : ‖x‖ ^ 2 ≤ vecNormSq x := by
  have h : ‖x‖ ≤ √(vecNormSq x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    rw [vecNormSq_two]
    fin_cases i
    · simpa using sq_nonneg (x 1)
    · simpa using sq_nonneg (x 0)
  calc ‖x‖ ^ 2 ≤ √(vecNormSq x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = vecNormSq x := Real.sq_sqrt (vecNormSq_nonneg' x)

theorem symm_apply (h : IsShape q Λ) (i j : Fin 2) : q i j = q j i := by
  conv_lhs => rw [← h.isSymm]
  rfl

theorem one_le_lambda (h : IsShape q Λ) : 1 ≤ Λ := by
  have h1 := h.one_le ![1, 0]
  have h2 := h.le ![1, 0]
  have e : vecNormSq (![1, 0] : Vec 2) = 1 := by simp [vecNormSq_two]
  rw [e] at h1 h2
  linarith

theorem one_le_det (h : IsShape q Λ) : 1 ≤ q.det := by
  have hs : q 1 0 = q 0 1 := symm_apply h 1 0
  have key : ∀ s t : ℝ, 0 ≤ (q 0 0 - 1) * s ^ 2 + 2 * q 0 1 * s * t + (q 1 1 - 1) * t ^ 2 := by
    intro s t
    have := h.one_le ![s, t]
    simp [vecNormSq_two, vecDot, matVecMul, Fin.sum_univ_two, hs] at this
    nlinarith [this]
  have ha : 0 ≤ q 0 0 - 1 := by simpa using key 1 0
  have hc : 0 ≤ q 1 1 - 1 := by simpa using key 0 1
  have hb : q 0 1 ^ 2 ≤ (q 0 0 - 1) * (q 1 1 - 1) := by
    have hd : discrim (q 0 0 - 1) (2 * q 0 1) (q 1 1 - 1) ≤ 0 := by
      refine discrim_le_zero fun s => ?_
      have := key s 1
      nlinarith [this]
    unfold discrim at hd
    nlinarith [hd]
  rw [det_fin_two, hs]
  nlinarith [ha, hc, hb]

theorem det_pos' (h : IsShape q Λ) : 0 < q.det := lt_of_lt_of_le one_pos (one_le_det h)

theorem isUnit_det' (h : IsShape q Λ) : IsUnit q.det := isUnit_iff_ne_zero.2 (det_pos' h).ne'

theorem det_le (h : IsShape q Λ) : q.det ≤ Λ ^ 2 := by
  have e : ∀ x : Vec 2, vecNormSq x = x 0 ^ 2 + x 1 ^ 2 := vecNormSq_two
  have h00 := h.le ![1, 0]
  have h11 := h.le ![0, 1]
  have l00 := h.one_le ![1, 0]
  have l11 := h.one_le ![0, 1]
  simp [e, vecDot, matVecMul, Fin.sum_univ_two] at h00 h11 l00 l11
  rw [det_fin_two, symm_apply h 1 0]
  nlinarith [mul_le_mul h00 h11 (le_trans zero_le_one l11)
      (le_trans (le_trans zero_le_one l00) h00),
    sq_nonneg (q 0 1)]

theorem mulVec_inv_mulVec (h : IsShape q Λ) (x : Vec 2) :
    matVecMul q (matVecMul q⁻¹ x) = x := by
  change q *ᵥ (q⁻¹ *ᵥ x) = x
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det' h), one_mulVec]

theorem gaugeSq_nonneg (q : Mat 2) (x : Vec 2) : 0 ≤ gaugeSq q x := vecNormSq_nonneg' _

/-- `|𝐪⁻¹ x| ≤ |x|`. -/
theorem gaugeSq_le (h : IsShape q Λ) (x : Vec 2) : gaugeSq q x ≤ vecNormSq x := by
  set y := matVecMul q⁻¹ x with hy
  have h1 := h.one_le y
  rw [hy, mulVec_inv_mulVec h, ← hy] at h1
  have h2 : 2 * vecDot y x ≤ vecNormSq y + vecNormSq x := by
    simp only [vecNormSq_two, vecDot, Fin.sum_univ_two]
    nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]
  change vecNormSq y ≤ vecNormSq x
  linarith

/-- `|𝐪 y|² ≤ Λ² |y|²`. -/
theorem vecNormSq_mulVec_le (h : IsShape q Λ) (y : Vec 2) :
    vecNormSq (matVecMul q y) ≤ Λ ^ 2 * vecNormSq y := by
  have hs : q 1 0 = q 0 1 := symm_apply h 1 0
  set v := matVecMul q y with hv
  have pos : ∀ x : Vec 2, 0 ≤ vecDot x (matVecMul q x) := fun x =>
    le_trans (vecNormSq_nonneg' x) (h.one_le x)
  have cs : vecDot y (matVecMul q v) ^ 2 ≤
      vecDot y (matVecMul q y) * vecDot v (matVecMul q v) := by
    have hd : discrim (vecDot v (matVecMul q v)) (-(2 * vecDot y (matVecMul q v)))
        (vecDot y (matVecMul q y)) ≤ 0 := by
      refine discrim_le_zero fun s => ?_
      have := pos (y - s • v)
      have e : vecDot (y - s • v) (matVecMul q (y - s • v)) =
          vecDot v (matVecMul q v) * (s * s) + -(2 * vecDot y (matVecMul q v)) * s +
            vecDot y (matVecMul q y) := by
        simp [vecDot, matVecMul, Fin.sum_univ_two, hs]
        ring
      linarith
    unfold discrim at hd
    nlinarith [hd]
  have e1 : vecDot y (matVecMul q v) = vecNormSq v := by
    rw [hv]
    simp [vecNormSq_two, vecDot, matVecMul, Fin.sum_univ_two, hs]
    ring
  rw [e1] at cs
  have hΛ : 1 ≤ Λ := one_le_lambda h
  have h3 : vecNormSq v ^ 2 ≤ vecDot y (matVecMul q y) * (Λ * vecNormSq v) :=
    cs.trans (mul_le_mul_of_nonneg_left (h.le v) (pos y))
  rcases eq_or_lt_of_le (vecNormSq_nonneg' v) with h0 | h0
  · rw [← h0]
    exact mul_nonneg (sq_nonneg _) (vecNormSq_nonneg' y)
  have h4 : vecNormSq v ≤ Λ * vecDot y (matVecMul q y) := by
    refine le_of_mul_le_mul_right ?_ h0
    nlinarith [h3]
  calc vecNormSq v ≤ Λ * vecDot y (matVecMul q y) := h4
    _ ≤ Λ * (Λ * vecNormSq y) := mul_le_mul_of_nonneg_left (h.le y) (by linarith)
    _ = Λ ^ 2 * vecNormSq y := by ring

/-- `|x| ≤ Λ |𝐪⁻¹ x|`. -/
theorem vecNormSq_le_gaugeSq (h : IsShape q Λ) (x : Vec 2) :
    vecNormSq x ≤ Λ ^ 2 * gaugeSq q x := by
  have := vecNormSq_mulVec_le h (matVecMul q⁻¹ x)
  rwa [mulVec_inv_mulVec h] at this

theorem norm_sq_le_gaugeSq (h : IsShape q Λ) (x : Vec 2) : ‖x‖ ^ 2 ≤ Λ ^ 2 * gaugeSq q x :=
  (norm_sq_le_vecNormSq x).trans (vecNormSq_le_gaugeSq h x)

theorem gaugeSq_le_norm (h : IsShape q Λ) (x : Vec 2) : gaugeSq q x ≤ 2 * ‖x‖ ^ 2 :=
  (gaugeSq_le h x).trans (vecNormSq_le_two_mul_norm_sq x)

theorem gaugeSq_neg (q : Mat 2) (x : Vec 2) : gaugeSq q (-x) = gaugeSq q x := by
  simp [gaugeSq, vecNormSq_two, matVecMul]
  ring

theorem continuous_gaugeSq (q : Mat 2) : Continuous (gaugeSq q) := by
  unfold gaugeSq vecNormSq vecDot matVecMul
  fun_prop

theorem contDiff_gaugeSq (q : Mat 2) {n : ℕ∞} : ContDiff ℝ n (gaugeSq q) := by
  unfold gaugeSq vecNormSq vecDot matVecMul
  refine ContDiff.sum fun i _ => ContDiff.mul ?_ ?_
  all_goals
    exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply ℝ ℝ j)

/-! ## The change of variables `x = 𝐪 u` -/

/-- `x ↦ 𝐪⁻¹ x` as a continuous linear equivalence. -/
noncomputable def invEquiv (h : IsShape q Λ) : Vec 2 ≃L[ℝ] Vec 2 :=
  (Matrix.toLinearEquiv' q⁻¹ (invertibleOfIsUnitDet q⁻¹
    (isUnit_nonsing_inv_det q (isUnit_det' h)))).toContinuousLinearEquiv

theorem invEquiv_apply (h : IsShape q Λ) (x : Vec 2) : invEquiv h x = matVecMul q⁻¹ x := rfl

theorem map_invEquiv_volume (h : IsShape q Λ) :
    Measure.map (invEquiv h) volume = ENNReal.ofReal q.det • volume := by
  have hd : q⁻¹.det ≠ 0 := (isUnit_nonsing_inv_det q (isUnit_det' h)).ne_zero
  have e : (invEquiv h : Vec 2 → Vec 2) = Matrix.toLin' q⁻¹ := rfl
  rw [e, Real.map_matrix_volume_pi_eq_smul_volume_pi hd, det_nonsing_inv, Ring.inverse_eq_inv',
    inv_inv, abs_of_pos (det_pos' h)]

theorem integral_comp_inv (h : IsShape q Λ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Vec 2 → E) : ∫ x, F (matVecMul q⁻¹ x) = q.det • ∫ u, F u := by
  have := (invEquiv h).toHomeomorph.measurableEmbedding.integral_map (μ := volume) F
  change ∫ y, F y ∂(Measure.map (invEquiv h) volume) = ∫ x, F (matVecMul q⁻¹ x) at this
  rw [← this, map_invEquiv_volume h, integral_smul_measure,
    ENNReal.toReal_ofReal (det_pos' h).le]

theorem integrable_comp_inv (h : IsShape q Λ) {E : Type*} [NormedAddCommGroup E]
    {F : Vec 2 → E} (hF : Integrable F) : Integrable fun x => F (matVecMul q⁻¹ x) := by
  have : Integrable F (Measure.map (invEquiv h) volume) := by
    rw [map_invEquiv_volume h]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  exact (invEquiv h).toHomeomorph.measurableEmbedding.integrable_map_iff.1 this

end HDHC.Plane.P7
