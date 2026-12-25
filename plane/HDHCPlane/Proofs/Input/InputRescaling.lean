import HDHC.Proofs.Foundation.RescaledLaw
import HDHCPlane.Proofs.Input.InputRescaling.Skew
import HDHCPlane.Statements.Input.InputRescaling

/-!
# Change of units in the input

Target `HDHC.Plane.InputRescaling.Stmt`. The field `t (𝐚 - H)` has the matrix `t (ā - H)`, the same
ellipses, the same radius and the same correctors: the equation does not see the constant skew
matrix, and the two sides of (c) and (d) are multiplied by `√t`. The measurability and the
translations of the change of units are those of `HDHC.RescaledLaw.proof`.
-/

open MeasureTheory Matrix
open scoped ENNReal MatrixOrder

namespace HDHC.Plane

/-! ## The matrix `t (ā - H)` -/

private theorem symmPart_rescale (t : ℝ) {H : Mat 2} (hH : IsSkewMat H) (A : Mat 2) :
    symmPart (t • (A - H)) = t • symmPart A := by
  funext i j
  have h : H j i = -H i j := by simpa using congrFun (congrFun hH i) j
  simp only [symmPart, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, h]
  ring

private theorem skewPart_rescale (t : ℝ) {H : Mat 2} (hH : IsSkewMat H) (A : Mat 2) :
    skewPart (t • (A - H)) = t • (skewPart A - H) := by
  funext i j
  have h : H j i = -H i j := by simpa using congrFun (congrFun hH i) j
  simp only [skewPart, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, h]
  ring

private theorem psdSqrt_smul_two {t : ℝ} (ht : 0 ≤ t) {s : Mat 2} (hs : s.PosSemidef) :
    psdSqrt (t • s) = √t • psdSqrt s := by
  refine CFC.sqrt_unique ?_ ((psdSqrt_posSemidef s).smul (Real.sqrt_nonneg t)).nonneg
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt ht, psdSqrt_mul_self hs]

/-- The shape `𝐪` of the ellipses does not change if `s` is multiplied by a positive number. -/
theorem P4.shape_smul {t : ℝ} (ht : 0 < t) {s : Mat 2} (hs : s.PosSemidef) :
    shape (t • s) = shape s := by
  have h : opNorm (t • s)⁻¹ = t⁻¹ * opNorm s⁻¹ := by
    rw [F1.inv_smul_mat t ht.ne', opNorm, opNorm, map_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
  rw [shape, shape, h, psdSqrt_smul_two ht.le hs, smul_smul,
    Real.sqrt_mul (inv_nonneg.2 ht.le), mul_right_comm, Real.sqrt_inv,
    inv_mul_cancel₀ (Real.sqrt_pos.2 ht).ne', one_mul]

/-! ## One sample -/

/-- The skew matrix drops out of the weak form, for a gradient `g` such that `div (H g) = 0`. -/
private theorem setIntegral_rescale {t : ℝ} (ht : 0 < t) {H : Mat 2} (hH : IsSkewMat H)
    (a : CoeffSpace 2) (U : Set (Vec 2)) (g G : Vec 2 → Vec 2)
    (hi : Integrable (fun x => vecDot (matVecMul H (g x)) (G x)) (volume.restrict U))
    (h0 : ∫ x in U, vecDot (matVecMul H (g x)) (G x) = 0) :
    ∫ x in U, vecDot (matVecMul ((rescaleCoeff t ht H hH a).field x) (g x)) (G x) =
      t * ∫ x in U, vecDot (matVecMul (a.field x) (g x)) (G x) := by
  set f := fun x => vecDot (matVecMul (a.field x) (g x)) (G x) with hf
  set h := fun x => vecDot (matVecMul H (g x)) (G x) with hh
  have h1 : ∫ x in U, vecDot (matVecMul ((rescaleCoeff t ht H hH a).field x) (g x)) (G x) =
      ∫ x in U, t * (f x - h x) := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [rescaleCoeff_field t ht H hH a] with x hx
    rw [hx]
    simp only [hf, hh, vecDot_eq_dotProduct, matVecMul_eq_mulVec, Matrix.smul_mulVec,
      Matrix.sub_mulVec, smul_dotProduct, sub_dotProduct, smul_eq_mul]
  rw [h1, integral_const_mul]
  congr 1
  by_cases hfi : Integrable f (volume.restrict U)
  · rw [integral_sub hfi hi, h0, sub_zero]
  · have hfh : ¬Integrable (fun x => f x - h x) (volume.restrict U) := fun hc => hfi <| by
      have e : (fun x => f x - h x) + h = f := funext fun x => sub_add_cancel (f x) (h x)
      exact e ▸ hc.add hi
    rw [integral_undef hfh, integral_undef hfi]

/-- The equation for `t (𝐚 - H)` is that for `𝐚`, for the gradient of an `H¹` function. -/
private theorem isWeakSol_rescale_iff {t : ℝ} (ht : 0 < t) {H : Mat 2} (hH : IsSkewMat H)
    (a : CoeffSpace 2) {U : Set (Vec 2)} (w : H1Function U) :
    IsWeakSol (rescaleCoeff t ht H hH a).field U w.grad ↔ IsWeakSol a.field U w.grad := by
  have h : ∀ ψ, IsLocalTest U ψ →
      ∫ x in U, vecDot (matVecMul ((rescaleCoeff t ht H hH a).field x) (w.grad x)) (grad ψ x) =
        t * ∫ x in U, vecDot (matVecMul (a.field x) (w.grad x)) (grad ψ x) := by
    intro ψ hψ
    have hw := P4.integral_skew_grad (g := w.grad) (u := w.toFun) hH
      (fun K _ hKU => MemLp.of_eval fun j =>
        (w.gradMemL2 j).mono_measure (Measure.restrict_mono hKU le_rfl))
      w.hasWeakGradient hψ
    exact setIntegral_rescale ht hH a U _ _ hw.1 hw.2
  refine forall_congr' fun ψ => forall_congr' fun hψ => ?_
  rw [h ψ hψ, mul_eq_zero, or_iff_right ht.ne']

/-- The corrector equation is the same for `t (𝐚 - H)`. -/
private theorem equation_rescale {t : ℝ} (ht : 0 < t) {H : Mat 2} (hH : IsSkewMat H)
    (a : CoeffSpace 2) {φ : Potential} (hφ : ∀ i, IsH1Loc Set.univ (φ.val i) (φ.grad i))
    (e : Vec 2) (h : IsWeakSol a.field Set.univ fun x => e + φ.gradAt e x) :
    IsWeakSol (rescaleCoeff t ht H hH a).field Set.univ fun x => e + φ.gradAt e x := by
  intro ψ hψ
  have h1 := P4.integral_skew_const hH e hψ
  have h2 := fun i => P4.integral_skew_grad hH (hφ i).gradMemL2 (hφ i).hasWeakGradient hψ
  have hsum : (fun x => vecDot (matVecMul H (e + φ.gradAt e x)) (grad ψ x)) =
      fun x => vecDot (matVecMul H e) (grad ψ x) +
        ∑ i, e i * vecDot (matVecMul H (φ.grad i x)) (grad ψ x) := by
    funext x
    simp only [Potential.gradAt, vecDot_eq_dotProduct, matVecMul_eq_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_sum, Matrix.mulVec_smul, add_dotProduct, sum_dotProduct, smul_dotProduct,
      smul_eq_mul]
  have h3 : Integrable (fun x => ∑ i, e i * vecDot (matVecMul H (φ.grad i x)) (grad ψ x))
      (volume.restrict Set.univ) :=
    integrable_finsetSum _ fun i _ => (h2 i).1.const_mul _
  have hi : Integrable (fun x => vecDot (matVecMul H (e + φ.gradAt e x)) (grad ψ x))
      (volume.restrict Set.univ) := by
    rw [hsum]
    exact h1.1.add h3
  have h0 : ∫ x in Set.univ, vecDot (matVecMul H (e + φ.gradAt e x)) (grad ψ x) = 0 := by
    rw [hsum, integral_add h1.1 h3, h1.2, zero_add,
      integral_finsetSum _ fun i _ => (h2 i).1.const_mul _]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, (h2 i).2, mul_zero]
  rw [setIntegral_rescale ht hH a _ _ _ hi h0, h ψ hψ, mul_zero]

private theorem energyNorm_rescale {t : ℝ} (ht : 0 < t) {H : Mat 2} (hH : IsSkewMat H)
    (a : CoeffSpace 2) (U : Set (Vec 2)) (g : Vec 2 → Vec 2) :
    energyNorm (rescaleCoeff t ht H hH a).field U g = √t * energyNorm a.field U g := by
  have h : ∫ x in U, vecDot (g x)
        (matVecMul (symmPart ((rescaleCoeff t ht H hH a).field x)) (g x)) =
      t * ∫ x in U, vecDot (g x) (matVecMul (symmPart (a.field x)) (g x)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [rescaleCoeff_field t ht H hH a] with x hx
    rw [hx, symmPart_rescale t hH]
    simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  rw [energyNorm, energyNorm, ← Real.sqrt_mul ht.le, volumeAverage, volumeAverage, h,
    mul_left_comm]

/-- (b), (c) and (d) for the field `t (𝐚 - H)` with the matrix `t (ā - H)`. -/
theorem P4.isCorrector_rescale {κ C X t : ℝ} (ht : 0 < t) {H : Mat 2} (hH : IsSkewMat H)
    {abar : Mat 2} (hs : (symmPart abar).PosSemidef) {φ : Potential} {a : CoeffSpace 2}
    (h : IsCorrector κ C abar X φ a) :
    IsCorrector κ C (t • (abar - H)) X φ (rescaleCoeff t ht H hH a) := by
  have hS : symmPart (t • (abar - H)) = t • symmPart abar := symmPart_rescale t hH abar
  have hq : shape (symmPart (t • (abar - H))) = shape (symmPart abar) := by
    rw [hS, P4.shape_smul ht hs]
  have hsqt : 0 < √t := Real.sqrt_pos.2 ht
  have hsq : psdSqrt (t • symmPart abar) = √t • psdSqrt (symmPart abar) :=
    psdSqrt_smul_two ht.le hs
  refine ⟨h.one_le, h.isH1Loc, fun e => equation_rescale ht hH a h.isH1Loc e (h.equation e),
    ?_, ?_, ?_⟩
  · rw [hq]
    exact h.growth
  · rw [hq, hS, hsq, skewPart_rescale t hH]
    intro r hr ψ η e
    have h1 : ∫ x in ellipse (shape (symmPart abar)) 0 r, ψ.toFun x *
          vecDot η (matVecMul (√t • psdSqrt (symmPart abar)) (φ.gradAt e x)) =
        √t * ∫ x in ellipse (shape (symmPart abar)) 0 r, ψ.toFun x *
          vecDot η (matVecMul (psdSqrt (symmPart abar)) (φ.gradAt e x)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
      ring
    have h2 : ∫ x in ellipse (shape (symmPart abar)) 0 r, ψ.toFun x *
          vecDot η (matVecMul (√t • psdSqrt (symmPart abar))⁻¹
            (matVecMul ((rescaleCoeff t ht H hH a).field x - t • (skewPart abar - H))
              (e + φ.gradAt e x) - matVecMul (t • symmPart abar) e)) =
        √t * ∫ x in ellipse (shape (symmPart abar)) 0 r, ψ.toFun x *
          vecDot η (matVecMul (psdSqrt (symmPart abar))⁻¹
            (matVecMul (a.field x - skewPart abar) (e + φ.gradAt e x) -
              matVecMul (symmPart abar) e)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [rescaleCoeff_field t ht H hH a] with x hx
      have hA : (rescaleCoeff t ht H hH a).field x - t • (skewPart abar - H) =
          t • (a.field x - skewPart abar) := by
        rw [hx, ← smul_sub, sub_sub_sub_cancel_right]
      have hc : t * (√t)⁻¹ = √t := by
        rw [mul_inv_eq_iff_eq_mul₀ hsqt.ne', Real.mul_self_sqrt ht.le]
      rw [hA, F1.inv_smul_mat _ hsqt.ne']
      simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec, Matrix.smul_mulVec, ← smul_sub,
        Matrix.mulVec_smul, smul_smul, dotProduct_smul, smul_eq_mul]
      rw [hc]
      ring
    have h3 : √(vecDot e (matVecMul (t • symmPart abar) e)) =
        √t * √(vecDot e (matVecMul (symmPart abar) e)) := by
      rw [← Real.sqrt_mul ht.le]
      simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
    rw [h1, h2, h3, abs_mul, abs_mul, abs_of_pos hsqt, ← mul_add]
    refine (mul_le_mul_of_nonneg_left (h.weak r hr ψ η e) hsqt.le).trans_eq ?_
    ring
  · rw [hq]
    intro ϱ hϱ w hw
    obtain ⟨ξ, hξ⟩ := h.regularity ϱ hϱ w ((isWeakSol_rescale_iff ht hH a w).1 hw)
    refine ⟨ξ, fun r hr hr' => ?_⟩
    rw [energyNorm_rescale, energyNorm_rescale, mul_left_comm _ (√t)]
    exact mul_le_mul_of_nonneg_left (hξ r hr hr') hsqt.le

/-! ## The law -/

private theorem rescaleCoeff_cancel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s * t = 1)
    {H K : Mat 2} (hH : IsSkewMat H) (hK : IsSkewMat K) (hKH : K = -(t • H)) (a : CoeffSpace 2) :
    rescaleCoeff s hs K hK (rescaleCoeff t ht H hH a) = a := by
  refine Subtype.ext (AEEqFun.ext ?_)
  filter_upwards [rescaleCoeff_field s hs K hK (rescaleCoeff t ht H hH a),
    rescaleCoeff_field t ht H hH a] with x h1 h2
  change (rescaleCoeff s hs K hK (rescaleCoeff t ht H hH a)).field x = a.field x
  rw [h1, h2, hKH, sub_neg_eq_add, ← smul_add, smul_smul, hst, one_smul, sub_add_cancel]

theorem InputRescaling.proof : InputRescaling.Stmt := by
  intro κ C m M Pi P S S' I t ht H hH hI hS
  have hH' : IsSkewMat (-(t • H)) := by
    unfold IsSkewMat at *
    rw [Matrix.transpose_neg, Matrix.transpose_smul, hH, smul_neg]
  have ht' : 0 < t⁻¹ := inv_pos.2 ht
  set f := rescaleCoeff t ht H hH with hf
  set g := rescaleCoeff t⁻¹ ht' (-(t • H)) hH' with hg
  have hgf : ∀ a, g (f a) = a := rescaleCoeff_cancel ht' ht (inv_mul_cancel₀ ht.ne') hH hH' rfl
  have hfg : ∀ a, f (g a) = a := rescaleCoeff_cancel ht ht' (mul_inv_cancel₀ ht.ne') hH' hH
    (by rw [smul_neg, neg_neg, inv_smul_smul₀ ht.ne'])
  have hfm : Measurable f := ((RescaledLaw.proof 2 t ht H hH).1 Set.univ)
  have hgm : Measurable g := ((RescaledLaw.proof 2 t⁻¹ ht' _ hH').1 Set.univ)
  have hgt : ∀ (n : Fin 2 → ℤ) a, g (translateCoeff n a) = translateCoeff n (g a) :=
    (RescaledLaw.proof 2 t⁻¹ ht' _ hH').2.1
  let E : CoeffSpace 2 ≃ᵐ CoeffSpace 2 := ⟨⟨f, g, hgf, hfg⟩, hfm, hgm⟩
  refine ⟨⟨t • (I.abar - H), g ⁻¹' I.Ω, fun a => I.X (g a), fun a => I.phi (g a)⟩, rfl,
    fun a => by simp only [Set.mem_preimage, hgf], fun a => by simp only [hgf],
    fun a => by simp only [hgf], ?_⟩
  have hXm : Measurable fun a => I.X (g a) := hI.measurable_X.comp hgm
  refine ⟨?_, hgm hI.measurableSet, ?_, fun n => ?_, hXm, fun a => ?_, fun p hp hp' => ?_,
    fun a ha n i => ?_, fun a ha => ?_⟩
  · dsimp only
    rw [symmPart_rescale t hH]
    exact hI.posDef.smul ht
  · refine (E.measurableEmbedding.ae_map_iff).2 (hI.ae_mem.mono fun a ha => ?_)
    change g (f a) ∈ I.Ω
    rwa [hgf]
  · ext a
    have h := Set.ext_iff.1 (hI.invariant n) (g a)
    simpa only [Set.mem_preimage, hgt] using h
  · have h1 := hS (g a)
    change S' (f (g a)) = _ at h1
    rw [hfg] at h1
    exact h1.le.trans (hI.source_le _)
  · rw [eLpNorm_map_measure hXm.aestronglyMeasurable hfm.aemeasurable]
    simp only [Function.comp_def, hgf]
    exact hI.moment p hp hp'
  · simp only [hgt]
    exact hI.stationary (g a) ha n i
  · have h := P4.isCorrector_rescale ht hH hI.posDef.posSemidef (hI.isCorrector (g a) ha)
    change IsCorrector κ C _ _ _ (f (g a)) at h
    rwa [hfg] at h

end HDHC.Plane
