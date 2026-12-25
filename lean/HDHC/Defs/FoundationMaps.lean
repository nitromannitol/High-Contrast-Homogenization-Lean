module

public import HDHC.Defs.Foundation
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The dilated and the transposed coefficient field

Two maps of the coefficient space, given by formulas almost everywhere:
`dilateCoeff c r` sends `𝐚` to `x ↦ 𝐚(c + r x)` and `transposeCoeff` sends `𝐚` to `𝐚ᵀ`.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

noncomputable section

variable {d : ℕ}

/-! ## Dilation -/

theorem quasiMeasurePreserving_affine (c : Vec d) {r : ℝ} (hr : 0 < r) :
    Measure.QuasiMeasurePreserving (fun x : Vec d => c + r • x) volume volume := by
  have h : Measure.QuasiMeasurePreserving (fun x : Vec d => r • x) volume volume := by
    refine ⟨measurable_const_smul r, ?_⟩
    rw [Measure.map_addHaar_smul volume hr.ne']
    exact Measure.smul_absolutelyContinuous
  exact (measurePreserving_add_left volume c).quasiMeasurePreserving.comp h

/-- The field `x ↦ 𝐚(c + r x)` for a real shift `c` and `r > 0`. -/
def dilateCoeff (c : Vec d) (r : ℝ) (hr : 0 < r) (a : CoeffSpace d) : CoeffSpace d :=
  ⟨a.1.compQuasiMeasurePreserving (fun x : Vec d => c + r • x)
      (quasiMeasurePreserving_affine c hr), by
    intro R hR
    obtain ⟨lam, Lam, hlam, hle, h⟩ := a.2 (‖c‖ + r * R) (by positivity)
    refine ⟨lam, Lam, hlam, hle, ?_⟩
    filter_upwards [AEEqFun.coeFn_compQuasiMeasurePreserving a.1
      (quasiMeasurePreserving_affine c hr),
      (quasiMeasurePreserving_affine c hr).tendsto_ae h] with x hx hell hxR
    rw [hx]
    refine hell (mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_))
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    gcongr
    exact mem_ball_zero_iff.1 hxR⟩

theorem dilateCoeff_field (c : Vec d) (r : ℝ) (hr : 0 < r) (a : CoeffSpace d) :
    (dilateCoeff c r hr a).field =ᵐ[volume] fun x => a.field (c + r • x) :=
  AEEqFun.coeFn_compQuasiMeasurePreserving a.1 (quasiMeasurePreserving_affine c hr)

/-- For `r = 1` and an integer shift this is the translation of (P1). -/
theorem dilateCoeff_intVec_one (z : Fin d → ℤ) (a : CoeffSpace d) :
    dilateCoeff (intVec z) 1 one_pos a = translateCoeff z a := by
  refine Subtype.ext (AEEqFun.ext ?_)
  filter_upwards [dilateCoeff_field (intVec z) 1 one_pos a, translateField_ae z a.1] with x h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [one_smul, add_comm]
  rfl

/-! ## Transposition -/

theorem IsEllipticMatrix.transpose {lam Lam : ℝ} {A : Mat d} (hA : IsEllipticMatrix lam Lam A) :
    IsEllipticMatrix lam Lam A.transpose := by
  have h : ∀ (B : Mat d) (ξ : Vec d),
      vecDot ξ (matVecMul B.transpose ξ) = vecDot ξ (matVecMul B ξ) := fun B ξ => by
    rw [vecDot_eq_dotProduct, vecDot_eq_dotProduct, matVecMul_eq_mulVec, matVecMul_eq_mulVec,
      Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]
  refine ⟨hA.1, hA.2.1, fun ξ => ?_, fun ξ => ?_⟩
  · rw [h]
    exact hA.2.2.1 ξ
  · rw [← Matrix.transpose_nonsing_inv, h]
    exact hA.2.2.2 ξ

/-- The transposed field `𝐚ᵀ`. -/
def transposeCoeff (a : CoeffSpace d) : CoeffSpace d :=
  ⟨a.1.comp Matrix.transpose continuous_id.matrix_transpose, by
    intro R hR
    obtain ⟨lam, Lam, hlam, hle, h⟩ := a.2 R hR
    refine ⟨lam, Lam, hlam, hle, ?_⟩
    filter_upwards [h, AEEqFun.coeFn_comp Matrix.transpose
      continuous_id.matrix_transpose a.1] with x hx hcomp hxR
    rw [hcomp]
    exact (hx hxR).transpose⟩

theorem transposeCoeff_field (a : CoeffSpace d) :
    (transposeCoeff a).field =ᵐ[volume] fun x => (a.field x).transpose :=
  AEEqFun.coeFn_comp Matrix.transpose continuous_id.matrix_transpose a.1

theorem transposeCoeff_transposeCoeff (a : CoeffSpace d) :
    transposeCoeff (transposeCoeff a) = a := by
  refine Subtype.ext (AEEqFun.ext ?_)
  filter_upwards [transposeCoeff_field (transposeCoeff a), transposeCoeff_field a] with x h1 h2
  refine h1.trans ?_
  rw [h2, Matrix.transpose_transpose]
  rfl

end

end HDHC
