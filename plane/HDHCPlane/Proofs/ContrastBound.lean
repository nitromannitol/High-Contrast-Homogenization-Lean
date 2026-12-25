import HDHC.Defs.SanityLinear
import HDHC.Proofs.Foundation.Closing
import HDHC.Proofs.Foundation.RescaledLaw
import HDHC.Statements.Foundation.ContrastBoundPlane
import HDHCPlane.Statements.Boundary.BoundaryTerms
import HDHCPlane.Statements.Boundary.Cutoffs
import HDHCPlane.Statements.Boundary.InteriorTerm
import HDHCPlane.Statements.Boundary.Splitting
import HDHCPlane.Statements.Cube.Euler
import HDHCPlane.Statements.Cube.Ohm
import HDHCPlane.Statements.Input.Data
import HDHCPlane.Statements.Input.MeanBound
import HDHCPlane.Statements.Input.TransposedLaw

/-!
# The bound on `Θ_L` in the plane, from the named statements

The theorem `ContrastBoundPlane.of_statements` has the statements of the plane as hypotheses and no
others.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

variable {c : Consts} {M : ℝ≥0∞ → ℝ} {Λ : ℝ} {P : Measure (CoeffSpace 2)} {D : HomData}

/-- `Ω₀` is not empty, so the bounds of `s̄` in (D2) hold. -/
theorem IsHomLaw.isHomMatrix (h : IsHomLaw c M Λ P D) : IsHomMatrix Λ D.sbar := by
  have := h.isProbabilityMeasure
  obtain ⟨a, ha⟩ := h.ae_mem.exists
  exact (h.isHomSample a ha).isHomMatrix

theorem integrable_sq_of_lintegral {B : CoeffSpace 2 → ℝ} (hB : Measurable B) {b : ℝ} (hb : 0 ≤ b)
    (h : ∫⁻ a, ENNReal.ofReal (B a ^ 2) ∂P ≤ ENNReal.ofReal b) :
    Integrable (fun a => B a ^ 2) P ∧ ∫ a, B a ^ 2 ∂P ≤ b := by
  have hm : AEStronglyMeasurable (fun a => B a ^ 2) P := (hB.pow_const 2).aestronglyMeasurable
  have h0 : 0 ≤ᵐ[P] fun a => B a ^ 2 := Filter.Eventually.of_forall fun a => sq_nonneg _
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal h0]
    exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
    exact ENNReal.toReal_le_of_le_ofReal hb h

/-- The step `Y² = ℓ(v) ≤ Y (𝓑_1 + 𝓑_2)`, for one sample. -/
theorem response_le (hE : Euler.Stmt) (hS : Splitting.Stmt) (hc : c.IsValid)
    (h : IsHomLaw c M Λ P D) {C₀ : ℝ} {L : ℕ} {t η : Vec 2 → ℝ} (hL : 5 ≤ L)
    (hcut : IsCutoff C₀ L t η) (p : Vec 2) {a : CoeffSpace 2} (ha : a ∈ D.Ω) {B₁ B₂ : ℝ}
    (h₁ : ∀ v : H1Function (centeredCube 2 L).toSet,
      IsWeakSol (transposeCoeff a).field (centeredCube 2 L).toSet v.grad →
        |ellOne L (transposeCoeff a).field D.sbar η p v.grad| +
            |ellThree L (transposeCoeff a).field D.q η ((D.phi a).valAt p)
              ((D.sig a).valAt p) v.grad| ≤
          energyNorm (transposeCoeff a).field (centeredCube 2 L).toSet v.grad * B₁)
    (h₂ : ∀ v : H1Function (centeredCube 2 L).toSet,
      IsWeakSol (transposeCoeff a).field (centeredCube 2 L).toSet v.grad →
        |ellTwo L (transposeCoeff a).field D.q t η ((D.phi a).valAt p)
            ((D.sig a).valAt p) v.grad| ≤
          energyNorm (transposeCoeff a).field (centeredCube 2 L).toSet v.grad * B₂) :
    responseForm (centeredCube 2 L).toSet a.field (p, matVecMul D.sbar p) -
      2 * vecDot p (matVecMul D.sbar p) ≤ 2 * B₁ ^ 2 + 2 * B₂ ^ 2 := by
  have hside : 0 < (centeredCube 2 (L : ℝ)).side := by
    change (0 : ℝ) < L
    exact_mod_cast (by omega : 0 < L)
  obtain ⟨v, hv, e₁, e₂⟩ := hE (centeredCube 2 L) hside (transposeCoeff a) D.sbar
    h.isHomMatrix.isSymm p
  rw [transposeCoeff_transposeCoeff] at e₁
  have e₃ := hS c hc Λ D.sbar a (D.phi a) (D.sig a) _ _ (h.isHomSample a ha) C₀ L t η hL hcut p v hv
  have b₁ := h₁ v hv
  have b₂ := h₂ v hv
  rw [e₁]
  set E := volumeAverage (centeredCube 2 (L : ℝ)).toSet fun x =>
    vecDot (v.grad x) (matVecMul (symmPart ((transposeCoeff a).field x)) (v.grad x)) with hEdef
  have hY : energyNorm (transposeCoeff a).field (centeredCube 2 (L : ℝ)).toSet v.grad = √E := rfl
  rw [hY] at b₁ b₂
  rcases le_or_gt E 0 with h0 | h0
  · nlinarith [sq_nonneg B₁, sq_nonneg B₂]
  · have hs : 0 < √E := Real.sqrt_pos.2 h0
    have hsq : √E * √E = E := Real.mul_self_sqrt h0.le
    have h3 : E ≤ √E * (B₁ + B₂) := by
      have e₄ := e₂.trans e₃
      have k₁ := le_abs_self (ellOne L (transposeCoeff a).field D.sbar η p v.grad)
      have k₂ := le_abs_self (ellTwo L (transposeCoeff a).field (shape D.sbar) t η
        ((D.phi a).valAt p) ((D.sig a).valAt p) v.grad)
      have k₃ := le_abs_self (ellThree L (transposeCoeff a).field (shape D.sbar) η
        ((D.phi a).valAt p) ((D.sig a).valAt p) v.grad)
      rw [HomData.q] at b₁ b₂
      rw [mul_add]
      linarith
    have h4 : √E ≤ B₁ + B₂ := le_of_mul_le_mul_left (by rw [hsq]; exact h3) hs
    nlinarith [sq_nonneg (B₁ - B₂)]

/-- The expected error in Ohm's law for one field: `𝓔_𝐚(p, s̄ p) ≤ C Λ^m / L` for `|p| = 1`. -/
theorem error_le (hE : Euler.Stmt) (hS : Splitting.Stmt) (hB : BoundaryTerms.Stmt)
    (hI : InteriorTerm.Stmt) (hK : Cutoffs.Stmt) (c : Consts) (hc : c.IsValid) :
    ∃ m : ℕ, ∀ M : ℝ≥0∞ → ℝ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Λ : ℝ) (P : Measure (CoeffSpace 2)) (D : HomData), IsHomLaw c M Λ P D →
        ∀ L : ℕ, Odd L → 5 ≤ L → HasFiniteResponse P (centeredCube 2 L).toSet →
          ∀ p : Vec 2, vecLen p = 1 →
            blockForm (meanResponse P (centeredCube 2 L).toSet) (p, matVecMul D.sbar p) -
              2 * vecDot p (matVecMul D.sbar p) ≤ C * Λ ^ m / L := by
  obtain ⟨C₀, -, hcut⟩ := hK
  obtain ⟨m₁, h₁⟩ := hB c hc
  obtain ⟨m₂, h₂⟩ := hI c hc
  refine ⟨m₁ + m₂, fun M => ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ M C₀
  obtain ⟨C₂, hC₂, h₂⟩ := h₂ M C₀
  refine ⟨2 * C₁ + 2 * C₂, by linarith, fun Λ P D h L hodd hL hfin p hp => ?_⟩
  have := h.isProbabilityMeasure
  obtain ⟨t, η, htη⟩ := hcut L hL
  obtain ⟨B₁, mB₁, -, iB₁, hB₁⟩ := h₁ Λ P D h L t η p hodd hL htη hp
  obtain ⟨B₂, mB₂, -, iB₂, hB₂⟩ := h₂ Λ P D h L t η p hodd hL htη hp
  have hΛ : 1 ≤ Λ := h.isHomMatrix.one_le
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hside : 0 < (centeredCube 2 (L : ℝ)).side := hL0
  obtain ⟨j₁, k₁⟩ := integrable_sq_of_lintegral mB₁ (by positivity) iB₁
  obtain ⟨j₂, k₂⟩ := integrable_sq_of_lintegral mB₂ (by positivity) iB₂
  rw [MeanSubadditive.blockForm_meanResponse _ hside hfin.integrable]
  have hint : Integrable (fun a : CoeffSpace 2 =>
      responseForm (centeredCube 2 (L : ℝ)).toSet a.field (p, matVecMul D.sbar p)) P := by
    simp only [← blockForm_responseMatrix _ _ hside]
    exact (MeanSubadditive.integral_blockForm hfin.integrable _).1
  have hle : ∫ a : CoeffSpace 2, (responseForm (centeredCube 2 (L : ℝ)).toSet a.field
      (p, matVecMul D.sbar p) - 2 * vecDot p (matVecMul D.sbar p)) ∂P ≤
      ∫ a, (2 * B₁ a ^ 2 + 2 * B₂ a ^ 2) ∂P := by
    refine integral_mono_ae (hint.sub (integrable_const _))
      ((j₁.const_mul 2).add (j₂.const_mul 2)) ?_
    filter_upwards [h.ae_mem] with a ha
    exact response_le hE hS hc h hL htη p ha (hB₁ a ha) (hB₂ a ha)
  rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_add (j₁.const_mul 2) (j₂.const_mul 2), integral_const_mul, integral_const_mul] at hle
  have p₁ : Λ ^ m₁ ≤ Λ ^ (m₁ + m₂) := pow_le_pow_right₀ hΛ (by omega)
  have p₂ : Λ ^ m₂ ≤ Λ ^ (m₁ + m₂) := pow_le_pow_right₀ hΛ (by omega)
  have q₁ : C₁ * Λ ^ m₁ / L ≤ C₁ * Λ ^ (m₁ + m₂) / L := by gcongr
  have q₂ : C₂ * Λ ^ m₂ / L ≤ C₂ * Λ ^ (m₁ + m₂) / L := by gcongr
  have q₃ : (2 * C₁ + 2 * C₂) * Λ ^ (m₁ + m₂) / L =
      2 * (C₁ * Λ ^ (m₁ + m₂) / L) + 2 * (C₂ * Λ ^ (m₁ + m₂) / L) := by ring
  linarith

/-! ## Algebra -/

theorem blockForm_flipBlock {d : ℕ} (E : BlockMat d) (p q : Vec d) :
    blockForm (flipBlock E) (p, q) = blockForm E (p, -q) := by
  simp only [blockForm, blockVecDot, blockMatVecMul, flipBlock, vecDot_eq_dotProduct,
    matVecMul_eq_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, dotProduct_add, dotProduct_neg,
    neg_dotProduct, neg_neg]

theorem blockForm_smul {d : ℕ} (E : BlockMat d) (s : ℝ) (p q : Vec d) :
    blockForm E (s • p, s • q) = s ^ 2 * blockForm E (p, q) := by
  simp only [blockForm, blockVecDot, blockMatVecMul, vecDot_eq_dotProduct,
    matVecMul_eq_mulVec, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

theorem IsHomMatrix.posDef {sbar : Mat 2} (h : IsHomMatrix Λ sbar) : sbar.PosDef := by
  have hΛ : 0 < Λ := one_pos.trans_le h.one_le
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h.isSymm
  · have h1 := h.ge x
    have h2 : 0 < vecNormSq x := by
      refine (vecNormSq_nonneg x).lt_of_ne fun h0 => hx ?_
      rw [vecNormSq, vecDot_eq_dotProduct] at h0
      exact dotProduct_self_eq_zero.1 h0.symm
    rw [star_trivial]
    exact (mul_pos (inv_pos.2 hΛ) h2).trans_le h1

/-- Both fields together: `√Θ_L ≤ 1 + δ/2` with `δ = C Λ^{m+1} / L`. -/
theorem sqrt_contrast_le (hO : Ohm.Stmt) (hT : TransposedLaw.Stmt) {D' : HomData} {C : ℝ} {m L : ℕ}
    (h : IsHomLaw c M Λ P D) (hs : D'.sbar = D.sbar) (hC : 0 ≤ C) (hL : 0 < L)
    (hfin : HasFiniteResponse P (centeredCube 2 L).toSet)
    (e : ∀ p : Vec 2, vecLen p = 1 →
      blockForm (meanResponse P (centeredCube 2 L).toSet) (p, matVecMul D.sbar p) -
        2 * vecDot p (matVecMul D.sbar p) ≤ C * Λ ^ m / L)
    (e' : ∀ p : Vec 2, vecLen p = 1 →
      blockForm (meanResponse (P.map transposeCoeff) (centeredCube 2 L).toSet)
          (p, matVecMul D'.sbar p) -
        2 * vecDot p (matVecMul D'.sbar p) ≤ C * Λ ^ m / L) :
    √(sampleContrast P L) ≤ 1 + C * Λ ^ (m + 1) / L / 2 := by
  have hP := h.isProbabilityMeasure
  have hs0 := h.isHomMatrix
  have hΛ : 0 < Λ := one_pos.trans_le hs0.one_le
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hside : 0 < (centeredCube 2 (L : ℝ)).side := hL0
  have hflip := (((hT 2).2.2 P hP).2.1 (centeredCube 2 L) hside hfin).2
  refine hO 2 _ D.sbar _ hfin.isSymm hfin.posDef hs0.posDef (by positivity) fun p => ?_
  by_cases hp : p = 0
  · subst hp
    simp [blockForm, blockVecDot, blockMatVecMul, vecDot, matVecMul]
  -- reduce to a unit vector
  have hN : 0 < vecNormSq p := by
    refine (vecNormSq_nonneg p).lt_of_ne fun h0 => hp ?_
    rw [vecNormSq, vecDot_eq_dotProduct] at h0
    exact dotProduct_self_eq_zero.1 h0.symm
  set s : ℝ := vecLen p with hsdef
  have hs1 : 0 < s := Real.sqrt_pos.2 hN
  have hs2 : s ^ 2 = vecNormSq p := Real.sq_sqrt hN.le
  set u : Vec 2 := s⁻¹ • p with hu
  have hpu : p = s • u := by rw [hu, smul_smul, mul_inv_cancel₀ hs1.ne', one_smul]
  have hNu : vecNormSq u = 1 := by
    have : vecNormSq u = s⁻¹ ^ 2 * vecNormSq p := by
      simp only [hu, vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, ← hs2]
    field_simp
  have hu1 : vecLen u = 1 := by rw [vecLen, hNu, Real.sqrt_one]
  have f := e u hu1
  have f' := e' u hu1
  rw [hflip, blockForm_flipBlock, hs] at f'
  have g : 1 ≤ Λ * vecDot u (matVecMul D.sbar u) := by
    have := hs0.ge u
    rw [hNu, mul_one] at this
    rwa [inv_le_iff_one_le_mul₀' hΛ] at this
  have k₁ : matVecMul D.sbar p = s • matVecMul D.sbar u := by
    rw [hpu, matVecMul_eq_mulVec, Matrix.mulVec_smul, ← matVecMul_eq_mulVec]
  have k₂ : vecDot p (matVecMul D.sbar p) = s ^ 2 * vecDot u (matVecMul D.sbar u) := by
    rw [k₁]
    nth_rw 1 [hpu]
    simp only [vecDot_eq_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  have k₃ : -matVecMul D.sbar p = s • -matVecMul D.sbar u := by rw [k₁, smul_neg]
  have k₄ : blockForm (meanResponse P (centeredCube 2 (L : ℝ)).toSet) (p, matVecMul D.sbar p) =
      s ^ 2 * blockForm (meanResponse P (centeredCube 2 (L : ℝ)).toSet)
        (u, matVecMul D.sbar u) := by
    rw [k₁, ← blockForm_smul, ← hpu]
  have k₅ : blockForm (meanResponse P (centeredCube 2 (L : ℝ)).toSet) (p, -matVecMul D.sbar p) =
      s ^ 2 * blockForm (meanResponse P (centeredCube 2 (L : ℝ)).toSet)
        (u, -matVecMul D.sbar u) := by
    rw [k₃, ← blockForm_smul, ← hpu]
  rw [k₄, k₅, k₂]
  have hq : 0 ≤ C * Λ ^ m / L := by positivity
  have r : C * Λ ^ m / L ≤ C * Λ ^ (m + 1) / L * vecDot u (matVecMul D.sbar u) := by
    calc C * Λ ^ m / L = C * Λ ^ m / L * 1 := (mul_one _).symm
      _ ≤ C * Λ ^ m / L * (Λ * vecDot u (matVecMul D.sbar u)) := mul_le_mul_of_nonneg_left g hq
      _ = _ := by ring
  have r' := mul_le_mul_of_nonneg_left (add_le_add (f.trans r) (f'.trans r)) (sq_nonneg s)
  linarith

/-- S34. The bound of `Θ_L` in the plane follows from the named statements. -/
theorem ContrastBoundPlane.of_statements (hD : Data.Stmt) (hM : MeanBound.Stmt)
    (hT : TransposedLaw.Stmt) (hO : Ohm.Stmt) (hE : Euler.Stmt) (hK : Cutoffs.Stmt)
    (hS : Splitting.Stmt) (hB : BoundaryTerms.Stmt) (hI : InteriorTerm.Stmt) :
    HDHC.ContrastBoundPlane.Stmt := by
  intro γ hγ₀ hγ₁
  obtain ⟨c, C₁, hc, -, hC₁, hD⟩ := hD γ hγ₀ hγ₁
  obtain ⟨m, herr⟩ := error_le hE hS hB hI hK c hc
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  refine ⟨3 / 2 * (m + 1) + 1, by linarith, fun K hK₁ => ?_⟩
  obtain ⟨M, hD⟩ := hD K hK₁
  obtain ⟨Cₑ, hCₑ, herr⟩ := herr M
  obtain ⟨Cₘ, hCₘ, hM⟩ := hM K hK₁
  refine ⟨3 * Cₘ + Cₑ * C₁ ^ (m + 1) * (Cₘ + 2), by positivity, fun P E₀ Ψ S h L hL => ?_⟩
  have hP := h.isProbabilityMeasure
  set Pi := referenceContrast E₀ with hPi
  have hPi1 : 1 ≤ Pi := ReferenceContrastGeOne.proof 2 P E₀ γ K Ψ S hP h.coarse
  have hPi0 : 0 < Pi := one_pos.trans_le hPi1
  have hL1 : 0 < L := hL.pos
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hfin₀ := FiniteResponse.proof 2 P E₀ γ K Ψ S h L hL
  have hΘ : sampleContrast P L ≤ Cₘ * Pi := (hM γ P E₀ Ψ S h L hL).2
  have hpow : Pi ≤ Pi ^ (3 / 2 * (m + 1) + 1 : ℝ) :=
    Real.self_le_rpow_of_one_le hPi1 (by linarith)
  have hrest : 0 ≤ Cₑ * C₁ ^ (m + 1) * (Cₘ + 2) := by positivity
  rcases lt_or_ge L 5 with h5 | h5
  · -- `L = 1, 3`
    have hL3 : (L : ℝ) ≤ 3 := by
      have : L ≤ 3 := by
        obtain ⟨l, rfl⟩ := hL
        omega
      exact_mod_cast this
    rw [le_div_iff₀ hL0]
    have h1 : 0 ≤ Cₘ * Pi := by positivity
    calc (sampleContrast P L - 1) * L ≤ Cₘ * Pi * L := by
          exact mul_le_mul_of_nonneg_right (by linarith) hL0.le
      _ ≤ Cₘ * Pi * 3 := mul_le_mul_of_nonneg_left hL3 h1
      _ = 3 * Cₘ * Pi := by ring
      _ ≤ 3 * Cₘ * Pi ^ (3 / 2 * (m + 1) + 1 : ℝ) := by gcongr
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hPi0.le _)
  · obtain ⟨t, ht, H, hH, D, D', hDl, hDl', hs, -⟩ := hD P E₀ Ψ S h
    obtain ⟨-, -, hR⟩ := RescaledLaw.proof 2 t ht H hH
    obtain ⟨-, -, hR₁, hR₂⟩ := hR P hP
    set Λ := C₁ * Pi ^ (3 / 2 : ℝ) with hΛdef
    set P' := P.map (rescaleCoeff t ht H hH) with hP'
    have hside : 0 < (centeredCube 2 (L : ℝ)).side := hL0
    have hfin : HasFiniteResponse P' (centeredCube 2 L).toSet := hR₁ _ hside hfin₀
    have hΘ' : sampleContrast P' L = sampleContrast P L := hR₂ L hL1 hfin₀
    have hP'p := hDl.isProbabilityMeasure
    have hfin' := (((hT 2).2.2 P' hP'p).2.1 (centeredCube 2 L) hside hfin).1
    have hsq := sqrt_contrast_le hO hT hDl hs (one_pos.trans_le hCₑ).le hL1 hfin
      (herr Λ P' D hDl L hL h5 hfin) (herr Λ _ D' hDl' L hL h5 hfin')
    rw [hΘ'] at hsq
    have hΛ0 : 0 < Λ := one_pos.trans_le hDl.isHomMatrix.one_le
    set δ := Cₑ * Λ ^ (m + 1) / L with hδ
    have hδ0 : 0 ≤ δ := by positivity
    set θ := sampleContrast P L with hθ
    have hθ0 : 0 ≤ θ := by
      rw [hθ, sampleContrast, blockContrast]
      exact Real.sInf_nonneg (by rintro _ ⟨H, -, rfl⟩; exact opNorm_nonneg _)
    have hr : √θ * √θ = θ := Real.mul_self_sqrt hθ0
    have hr0 := Real.sqrt_nonneg θ
    have hr1 : √θ + 1 ≤ (Cₘ + 2) * Pi := by nlinarith [sq_nonneg (√θ - 1)]
    have hΛpow : Λ ^ (m + 1) = C₁ ^ (m + 1) * Pi ^ (3 / 2 * (m + 1) : ℝ) := by
      rw [hΛdef, mul_pow, ← Real.rpow_natCast (Pi ^ (3 / 2 : ℝ)), ← Real.rpow_mul hPi0.le]
      push_cast
      rfl
    have hone : θ - 1 ≤ δ * ((Cₘ + 2) * Pi) := by
      calc θ - 1 = (√θ - 1) * (√θ + 1) := by linear_combination -hr
        _ ≤ δ * (√θ + 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ ≤ δ * ((Cₘ + 2) * Pi) := mul_le_mul_of_nonneg_left hr1 hδ0
    have hPp : Pi ^ (3 / 2 * (m + 1) + 1 : ℝ) = Pi ^ (3 / 2 * (m + 1) : ℝ) * Pi := by
      rw [Real.rpow_add hPi0, Real.rpow_one]
    calc θ - 1 ≤ δ * ((Cₘ + 2) * Pi) := hone
      _ = Cₑ * C₁ ^ (m + 1) * (Cₘ + 2) * Pi ^ (3 / 2 * (m + 1) + 1 : ℝ) / L := by
          rw [hδ, hΛpow, hPp]
          ring
      _ ≤ _ := by
          have h3 : 0 ≤ 3 * Cₘ := by linarith
          have h4 : 0 ≤ Pi ^ (3 / 2 * (m + 1) + 1 : ℝ) := Real.rpow_nonneg hPi0.le _
          gcongr
          linarith

end HDHC.Plane
