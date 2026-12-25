import HDHCPlane.Dictionary.Analysis
import HDHCPlane.Proofs.Cube.EllipseFacts
import HCPoly.Analytic.ConvexDomains
import HCPoly.Analytic.EllipsoidGeometry
import Mathlib.Analysis.Convex.Measure

/-!
# The open and the closed ellipsoid

Target `HDHC.Plane.EllipsoidClosed.Stmt`, and the volumes of `E_r = ellipse (shape s) 0 r` that the
other statements of `Dictionary/Analysis.lean` use. The geometry of `E_r` is in
`Proofs/Cube/EllipseFacts.lean`.
-/

open MeasureTheory Matrix

namespace HDHC.Plane

noncomputable section

theorem P1.ellipsoid_eq {abar : Mat 2} (hs : (symmPart abar).PosDef) (r : ℝ) :
    Homogenization.HighContrast.ellipsoid abar r =
      {x | vecDot x (matVecMul (symmPart abar)⁻¹ x) ≤
        opNorm (symmPart abar)⁻¹ * r ^ 2} := by
  have h : Homogenization.HighContrast.specBound (symmPart abar)⁻¹ =
      opNorm (symmPart abar)⁻¹ := specBound_eq_opNorm hs.inv.posSemidef
  rw [← h]
  rfl

/-! ## The closed ellipsoid -/

variable {abar : Mat 2} {r : ℝ}

/-- The closed ellipsoid is star shaped with respect to `0`, with interior `E_r`. -/
theorem P1.smul_mem_ellipse_of_mem_ellipsoid (hs : (symmPart abar).PosDef) (hr : 0 < r)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {x : Vec 2}
    (hx : x ∈ Homogenization.HighContrast.ellipsoid abar r) :
    t • x ∈ ellipse (shape (symmPart abar)) 0 r := by
  rw [P1.ellipsoid_eq hs] at hx
  rw [P1.ellipse_shape_eq hs]
  have hc : 0 < opNorm (symmPart abar)⁻¹ * r ^ 2 :=
    mul_pos (P1.opNorm_inv_pos hs) (pow_pos hr 2)
  have h : vecDot (t • x) (matVecMul (symmPart abar)⁻¹ (t • x)) =
      t ^ 2 * vecDot x (matVecMul (symmPart abar)⁻¹ x) := by
    simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec, mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  change vecDot (t • x) (matVecMul (symmPart abar)⁻¹ (t • x)) < _
  rw [h]
  have ht2 : t ^ 2 < 1 := pow_lt_one₀ ht0 ht1 two_ne_zero
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx (sq_nonneg t)) ?_
  exact mul_lt_of_lt_one_left hc ht2

theorem EllipsoidClosed.proof : EllipsoidClosed.Stmt := by
  intro abar r hs hr
  have hsub : ellipse (shape (symmPart abar)) 0 r ⊆
      Homogenization.HighContrast.ellipsoid abar r := by
    rw [P1.ellipsoid_eq hs, P1.ellipse_shape_eq hs]
    intro x hx
    change vecDot x (matVecMul (symmPart abar)⁻¹ x) ≤ _
    exact le_of_lt hx
  refine ⟨hsub, ?_⟩
  refine measure_mono_null ?_
    ((P1.convex_ellipse (shape (symmPart abar)) r).addHaar_frontier volume)
  rintro x ⟨hx, hxE⟩
  rw [(P1.isOpen_ellipse _ _ _).frontier_eq]
  refine ⟨?_, hxE⟩
  have hlim : Filter.Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 1)) • x) Filter.atTop
      (nhds x) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at h
    simpa using h.smul_const x
  refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  have h2 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  exact P1.smul_mem_ellipse_of_mem_ellipsoid hs hr (by linarith) (by linarith) hx

theorem P1.volume_restrict_ellipsoid (hs : (symmPart abar).PosDef) (hr : 0 < r) :
    volume.restrict (Homogenization.HighContrast.ellipsoid abar r) =
      volume.restrict (ellipse (shape (symmPart abar)) 0 r) := by
  obtain ⟨h1, h2⟩ := EllipsoidClosed.proof abar r hs hr
  refine Measure.restrict_congr_set ?_
  exact Filter.EventuallyLE.antisymm (ae_le_set.2 h2) h1.eventuallyLE

theorem P1.volume_ellipsoid_eq (hs : (symmPart abar).PosDef) (hr : 0 < r) :
    volume (Homogenization.HighContrast.ellipsoid abar r) =
      volume (ellipse (shape (symmPart abar)) 0 r) := by
  have h := congrArg (fun μ : Measure (Vec 2) => μ Set.univ) (P1.volume_restrict_ellipsoid hs hr)
  simpa using h

/-! ## Volumes -/

theorem P1.sq_le_volume_euclideanBall {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ 2) ≤ volume (Homogenization.HighContrast.euclideanBall 2 r) := by
  have hsub : Set.univ.pi (fun _ : Fin 2 => Set.Ioo (-(r / 2)) (r / 2)) ⊆
      Homogenization.HighContrast.euclideanBall 2 r := by
    intro x hx
    change Homogenization.vecNormSq (x - 0) < r ^ 2
    rw [sub_zero]
    have h : ∀ i, x i * x i < (r / 2) * (r / 2) := fun i =>
      mul_self_lt_mul_self_iff (abs_nonneg _) (by positivity) |>.1
        (abs_lt.2 (hx i (Set.mem_univ i))) |> (abs_mul_abs_self (x i) ▸ ·)
    simp only [Homogenization.vecNormSq, Homogenization.vecDot, Fin.sum_univ_two]
    nlinarith [h 0, h 1]
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  have h2 : r / 2 - -(r / 2) = r := by ring
  rw [volume_pi_pi]
  simp [Real.volume_Ioo, h2, pow_two, ENNReal.ofReal_mul hr.le]

theorem P1.volume_euclideanBall_le {r : ℝ} (hr : 0 < r) :
    volume (Homogenization.HighContrast.euclideanBall 2 r) ≤ ENNReal.ofReal (4 * r ^ 2) := by
  have hsub : Homogenization.HighContrast.euclideanBall 2 r ⊆
      Set.univ.pi (fun _ : Fin 2 => Set.Ioo (-r) r) := by
    intro x hx i _
    have h : Homogenization.vecNormSq (x - 0) < r ^ 2 := hx
    rw [sub_zero] at h
    have hi : x i ^ 2 ≤ Homogenization.vecNormSq x := Homogenization.sq_apply_le_vecNormSq x i
    exact abs_lt.1 (abs_lt_of_sq_lt_sq (hi.trans_lt h) hr.le)
  refine (measure_mono hsub).trans (le_of_eq ?_)
  have h2 : r - -r = 2 * r := by ring
  have h3 : 4 * r ^ 2 = (2 * r) * (2 * r) := by ring
  rw [volume_pi_pi, h3, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * r)]
  simp only [Real.volume_Ioo, h2, Fin.prod_univ_two]

theorem P1.sq_le_volume_ellipse (hs : (symmPart abar).PosDef) (hr : 0 < r) :
    r ^ 2 ≤ (volume (ellipse (shape (symmPart abar)) 0 r)).toReal := by
  have h : ENNReal.ofReal (r ^ 2) ≤ volume (ellipse (shape (symmPart abar)) 0 r) := by
    rw [← P1.volume_ellipsoid_eq hs hr]
    exact (P1.sq_le_volume_euclideanBall hr).trans
      (measure_mono (Homogenization.HighContrast.euclideanBallAt_zero_subset_ellipsoid abar r))
  have h' := ENNReal.toReal_mono (P1.isBounded_ellipse hs r).measure_lt_top.ne h
  rwa [ENNReal.toReal_ofReal (sq_nonneg r)] at h'

end

end HDHC.Plane
