module

public import HDHC.Defs.Compact.Level
import HDHC.Defs.SanityLinear
import HDHC.Proofs.Compact.ShapeAxioms.Forms
import HDHC.Proofs.Three.DeterminantRatio.LevelComparison

/-!
# The matrices `A_U`, `K_U` of two levels

Helper of the target `GainThree.Stmt`: for a reduction `W` of `U` `|A_W v|² ≤ C |A_U v|²`, `|A_W⁻¹
v|² ≤ C (U/W) |A_U⁻¹ v|²` and `|A_W⁻¹ (K_U - K_W) v|² ≤ C |A_U v|² / W`, the last one being (C:KK).
-/

public section

open MeasureTheory Matrix

namespace HDHC.ThreeGain

open ThreeRatio

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ} {F W : Level d n S}

/-- `|A_U v|² = v · M_U v`. -/
theorem vecNormSq_A (hF : IsLevel V c F) (v : Vec d) :
    vecNormSq (F.A *ᵥ v) = v ⬝ᵥ (F.M *ᵥ v) :=
  CompactK1.vecNormSq_psdSqrt (posDef_M hF).posSemidef v

private theorem isUnit_det_A (hF : IsLevel V c F) : IsUnit F.A.det :=
  CompactK1.isUnit_det_psdSqrt (posDef_M hF)

/-- `|A_U⁻¹ z|² = z · M_U⁻¹ z`. -/
private theorem vecNormSq_inv_A (hF : IsLevel V c F) (z : Vec d) :
    vecNormSq (F.A⁻¹ *ᵥ z) = z ⬝ᵥ (F.M⁻¹ *ᵥ z) := by
  have hA : F.A * F.A = F.M := psdSqrt_mul_self (posDef_M hF).posSemidef
  have ht : (F.A⁻¹)ᵀ = F.A⁻¹ := by
    rw [transpose_nonsing_inv]
    exact congrArg (·⁻¹) (psdSqrt_transpose F.M)
  rw [CompactK1.vecNormSq_eq_dotProduct', ← hA, Matrix.mul_inv_rev, ← mulVec_mulVec,
    dotProduct_mulVec z, ← mulVec_transpose, ht]

/-- `|A_W⁻¹ v|² ≤ t |A_U⁻¹ v|²` if `M_U ≤ t M_W`. -/
theorem vecNormSq_inv_A_le (hF : IsLevel V c F) (hW : IsLevel V c W) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ a : Vec d, a ⬝ᵥ (F.M *ᵥ a) ≤ t * (a ⬝ᵥ (W.M *ᵥ a))) (v : Vec d) :
    vecNormSq (W.A⁻¹ *ᵥ v) ≤ t * vecNormSq (F.A⁻¹ *ᵥ v) := by
  have h1 : opNorm (W.A⁻¹ * F.A) ≤ √t :=
    CompactK1.opNorm_inv_psdSqrt_mul (posDef_M hW) (posDef_M hF) ht h
  have h2 := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (W.A⁻¹ * F.A)).le_of_opNorm_le h1
    (WithLp.toLp 2 (F.A⁻¹ *ᵥ v))
  have h3 : (W.A⁻¹ * F.A) *ᵥ (F.A⁻¹ *ᵥ v) = W.A⁻¹ *ᵥ v := by
    rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_det_A hF), Matrix.mul_one]
  rw [Matrix.toEuclideanCLM_toLp, h3] at h2
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rwa [mul_pow, Real.sq_sqrt ht, norm_toLp_sq, norm_toLp_sq] at h4

/-- (C:KK): `|A_W⁻¹ (K_U - K_W) v|² ≤ P |A_U v|² / W` if `𝒢_W ≤ P (U/W) 𝒢_U`. -/
theorem vecNormSq_inv_A_skew_le (hF : IsLevel V c F) (hW : IsLevel V c W) {P : ℝ}
    (h : ∀ b : BlockVec d, W.form b ≤ P * (F.U / W.U) * F.form b) (v : Vec d) :
    vecNormSq (W.A⁻¹ *ᵥ ((F.Km - W.Km) *ᵥ v)) ≤ P * vecNormSq (F.A *ᵥ v) / W.U := by
  have hU : 0 < F.U := zero_lt_one.trans_le hF.one_le
  have hW0 : 0 < W.U := zero_lt_one.trans_le hW.one_le
  have hsU : 0 < √F.U := Real.sqrt_pos.2 hU
  have hsW : 0 < √W.U := Real.sqrt_pos.2 hW0
  set z : Vec d := (F.Km - W.Km) *ᵥ v with hz
  have hinv : W.M⁻¹ = (√W.U)⁻¹ • W.T⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [Level.M, smul_mul_smul_comm, mul_inv_cancel₀ hsW.ne',
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hW.isMeanMatrix.posDef.isUnit), one_smul]
  have h1 := h (v, F.Km *ᵥ v)
  have e1 : F.form (v, F.Km *ᵥ v) = v ⬝ᵥ (F.T *ᵥ v) / √F.U := by
    simp [Level.form, meanForm]
  have e2 : W.form (v, F.Km *ᵥ v) = v ⬝ᵥ (W.T *ᵥ v) / √W.U + z ⬝ᵥ (W.M⁻¹ *ᵥ z) := by
    have : F.Km *ᵥ v - W.Km *ᵥ v = z := by rw [hz, sub_mulVec]
    rw [Level.form, meanForm, this, hinv, smul_mulVec, dotProduct_smul, smul_eq_mul, add_div,
      div_eq_inv_mul (z ⬝ᵥ _)]
  have e3 : v ⬝ᵥ (F.M *ᵥ v) = √F.U * v ⬝ᵥ (F.T *ᵥ v) := by
    rw [Level.M, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h2 : 0 ≤ v ⬝ᵥ (W.T *ᵥ v) / √W.U := by
    have := hW.isMeanMatrix.posDef.posSemidef.dotProduct_mulVec_nonneg v
    rw [star_trivial] at this
    exact div_nonneg this hsW.le
  rw [vecNormSq_inv_A hW, vecNormSq_A hF, e3]
  rw [e1, e2] at h1
  have h3 : z ⬝ᵥ (W.M⁻¹ *ᵥ z) ≤ P * (F.U / W.U) * (v ⬝ᵥ (F.T *ᵥ v) / √F.U) := by
    linarith
  refine h3.trans (le_of_eq ?_)
  have hsq := Real.sq_sqrt hU.le
  field_simp
  rw [hsq]
  ring

end HDHC.ThreeGain
