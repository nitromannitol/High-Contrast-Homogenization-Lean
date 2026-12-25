module

public import HDHC.Defs.Exterior.Cut
import HDHC.Proofs.Closing.Walk
import HDHC.Proofs.Compact.EarlierDecay.Matrices
import HDHC.Proofs.Compact.ShapeAxioms.Forms
import HDHC.Proofs.Three.DeterminantRatio.LevelComparison

/-!
# The extent of the near region along the first eigenvector

The coordinate `v · (z - x₀)` of a cell whose center is in `x₀ + r 𝓑` is at most `r` times `(2K)^C
U^(1 + α/2)`, since `𝓑 = n_t A_U B(0,1)` and `v` is an eigenvector of `M_U`. This is used with `r =
U^τ` to show that the near cells of Section 11 lie in no end slab, Proposition E50.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.ExtE

/-- The coordinates of a point of `x₀ + r 𝓑` in an orthonormal frame of eigenvectors. -/
theorem abs_frame_le_of_mem_region {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)
    (hM : D.F.M.PosSemidef) (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (he : ∀ i, D.F.M *ᵥ D.e i = D.eig i • D.e i) {r : ℝ} (hr : 0 ≤ r) {x : Vec 4}
    (hx : x ∈ D.region r) (i : Fin 4) :
    |vecDot (D.e i) (x - D.x₀)| ≤ r * (D.timeLength * √(D.eig i)) := by
  have hee : vecNormSq (D.e i) = 1 := by
    rw [vecNormSq, ho i i, ite_eq_left rfl]
  have hquad : D.e i ⬝ᵥ (D.F.M *ᵥ D.e i) = D.eig i := by
    rw [he i, dotProduct_smul, ← vecDot_eq_dotProduct, ho i i, ite_eq_left rfl, smul_eq_mul,
      mul_one]
  obtain ⟨w, hw, hxw⟩ := hx
  have hcoord : vecDot (D.e i) (x - D.x₀) =
      (r * D.timeLength) * vecDot (D.F.A *ᵥ D.e i) w := by
    have hA : (D.F.A)ᵀ = D.F.A := psdSqrt_transpose D.F.M
    rw [hxw, add_sub_cancel_left, smul_mulVec, vecDot_eq_dotProduct, vecDot_eq_dotProduct,
      dotProduct_smul, smul_eq_mul, dotProduct_mulVec, ← mulVec_transpose, hA]
  have hAe : vecNormSq (D.F.A *ᵥ D.e i) = D.eig i := by
    rw [← hquad]
    exact CompactK1.vecNormSq_psdSqrt hM (D.e i)
  have hdot : |vecDot (D.F.A *ᵥ D.e i) w| ≤ √(D.eig i) := by
    refine Real.abs_le_sqrt ((vecDot_sq_le _ _).trans ?_)
    rw [hAe]
    exact mul_le_of_le_one_right (hAe ▸ CompactK1.vecNormSq_nonneg' _) hw.le
  have htl0 : 0 ≤ D.timeLength := Real.sqrt_nonneg _
  rw [hcoord, abs_mul, abs_of_nonneg (mul_nonneg hr htl0), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdot htl0) hr

theorem abs_coord_le_of_mem_region (q : ThinConst) (hq : q.IsValid) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (D : ThinData n S), IsThinSetting q D → ∀ r : ℝ, 0 ≤ r → ∀ z : Fin 4 → ℤ,
      intVec z ∈ D.region r →
      |D.coord z| ≤ r * ((2 * D.K) ^ C * D.F.U ^ (1 + Exterior.alp / 2)) := by
  obtain ⟨κ, hκ, hform⟩ := K13.exists_level_form_bounds LimitVoltage.proof 4 q.𝔟 q.c
    (by norm_num) hq.one_le_c
  refine ⟨(1 + κ) / 2, by positivity, fun n S _ _ D h r hr z hz => ?_⟩
  have hm := h.level.massLevel
  have hF := hm.level
  have hU1 : 1 ≤ D.F.U := hF.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU1
  have h2K : (0 : ℝ) < 2 * D.K := by linarith [h.one_lt]
  have hMF : D.F.M.PosDef := ThreeRatio.posDef_M hF
  -- the eigenvalue of `v`
  have hee : vecNormSq (D.e 0) = 1 := by
    rw [vecNormSq, h.orthonormal 0 0, ite_eq_left rfl]
  have hquad : D.e 0 ⬝ᵥ (D.F.M *ᵥ D.e 0) = D.eig 0 := by
    rw [h.eigenvector 0, dotProduct_smul, ← vecDot_eq_dotProduct, h.orthonormal 0 0,
      ite_eq_left rfl,
      smul_eq_mul, mul_one]
  have heig : D.eig 0 ≤ (2 * D.K) ^ κ * D.F.U := by
    have h1 := (hform n S D.V D.K h.mesh h.one_lt hm.cellEnv D.F hF (D.e 0)).2
    rwa [hquad, hee, mul_one] at h1
  have hcoord : |D.coord z| ≤ r * (D.timeLength * √(D.eig 0)) :=
    abs_frame_le_of_mem_region D hMF.posSemidef h.orthonormal h.eigenvector hr hz 0
  have htl : D.timeLength ≤ √2 * D.F.U ^ ((1 + Exterior.alp) / 2) := by
    have hsplit : D.F.U ^ (2 + Exterior.alp) = D.F.U ^ (1 + Exterior.alp) * D.F.U := by
      rw [← Real.rpow_add_one hU0.ne']; congr 1; ring
    have hroot : √(D.F.U ^ (1 + Exterior.alp)) = D.F.U ^ ((1 + Exterior.alp) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hU0.le]; congr 1; ring
    rw [ThinData.timeLength, ← hroot, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    refine Real.sqrt_le_sqrt ((div_le_iff₀ hU0).2 ?_)
    rw [mul_assoc, ← hsplit]
    exact h.time_le
  have htl0 : 0 ≤ D.timeLength := Real.sqrt_nonneg _
  have hconst : √2 * √((2 * D.K) ^ κ) ≤ (2 * D.K) ^ ((1 + κ) / 2) := by
    have h1 : √2 ≤ √(2 * D.K) := Real.sqrt_le_sqrt (by linarith [h.one_lt])
    refine (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h2K.le, ← Real.rpow_add h2K]
    congr 1; ring
  have hpow : D.F.U ^ ((1 + Exterior.alp) / 2) * √D.F.U = D.F.U ^ (1 + Exterior.alp / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hU0]; congr 1; ring
  refine hcoord.trans (mul_le_mul_of_nonneg_left ?_ hr)
  refine (mul_le_mul htl (Real.sqrt_le_sqrt heig) (Real.sqrt_nonneg _) (by positivity)).trans ?_
  rw [Real.sqrt_mul (Real.rpow_nonneg h2K.le _), ← hpow]
  calc √2 * D.F.U ^ ((1 + Exterior.alp) / 2) * (√((2 * D.K) ^ κ) * √D.F.U)
      = (√2 * √((2 * D.K) ^ κ)) * (D.F.U ^ ((1 + Exterior.alp) / 2) * √D.F.U) := by ring
    _ ≤ (2 * D.K) ^ ((1 + κ) / 2) * (D.F.U ^ ((1 + Exterior.alp) / 2) * √D.F.U) :=
        mul_le_mul_of_nonneg_right hconst (mul_nonneg (Real.rpow_nonneg hU0.le _)
          (Real.sqrt_nonneg _))

end HDHC.ExtE
