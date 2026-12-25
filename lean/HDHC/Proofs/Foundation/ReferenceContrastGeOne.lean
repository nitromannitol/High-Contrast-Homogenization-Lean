module

public import HDHC.Statements.Foundation.ReferenceContrastGeOne
public import HDHC.Proofs.Foundation.ContrastMinimizers.Quotient
public import HDHC.Bridge.Response
public import HDHC.Defs.Foundation
public import Homogenization.CoarseGraining.MuAdmissibility
public import Homogenization.CoarseGraining.BlockResponse.Foundations.BasicIdentities

/-!
# `Π ≥ 1`

Proof of `ReferenceContrastGeOne.Stmt`. The conclusion is that of `HighContrastHomogenization`,
`HCPoly/Geometry/ReferenceAspectRatio.lean:54`: `E₀` dominates `A(Q)` for one sample and one large
cube. Here the Schur blocks are replaced by the inequality `A(Q)[(p, q)] ≥ 2 |p · q|`, tested at the
loads `(p, H p ± t p)`.
-/

public section

open MeasureTheory Homogenization.Book.Ch02

namespace HDHC

open Matrix

variable {d : ℕ}

/-- `A(Q)[(p, q)] ≥ 2 |p · q|`. -/
theorem F4.two_mul_abs_vecDot_le_responseForm (a : CoeffSpace d) (Q : Cube d) (hQ : 0 < Q.side)
    (p q : Vec d) : 2 * |vecDot p q| ≤ responseForm Q.toSet a.field (p, q) := by
  obtain ⟨A, hA⟩ := a.exists_coeffOn Q hQ
  set b : CoeffField d := Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField (Q.domain hQ) A
    with hb
  have hEll : Homogenization.IsEllipticFieldOn A.lam A.Lam Q.toSet b :=
    Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField_isEllipticFieldOn (Q.domain hQ) A
  have hae : a.field =ᵐ[volume.restrict Q.toSet] b := by
    rw [← hA]
    exact (Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField_ae_eq (Q.domain hQ) A).symm
  have : IsFiniteMeasure (Homogenization.volumeMeasureOn Q.toSet) := ⟨by
    change volume.restrict Q.toSet Set.univ < ⊤
    rw [Measure.restrict_apply_univ, lt_top_iff_ne_top]
    exact Q.volume_ne_top⟩
  have hreg : Homogenization.IsSobolevRegularDomain Q.toSet :=
    ⟨Q.measurableSet, Homogenization.Bornology.IsBounded.isBoundedDomain Q.isBounded⟩
  have hvol : (volume Q.toSet).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2
      ⟨(Q.isOpen.measure_pos volume ⟨_, Q.center_mem hQ⟩).ne', Q.volume_ne_top⟩
  have key : ∀ (c : CoeffField d), Homogenization.IsEllipticFieldOn A.lam A.Lam Q.toSet c →
      ∀ q' : Vec d, 2 * vecDot p q' ≤ responseForm Q.toSet c (p, q') := by
    intro c hc q'
    rw [responseForm_eq_two_mul_Mu]
    open Homogenization.IsBlockMuAdmissible in
    exact mul_le_mul_of_nonneg_left
      (mu_ge_vecDot_of_isEllipticFieldOn_of_isSobolevRegularDomain
        (P := (p, q')) hreg hc hvol) zero_le_two
  have h1 := key b hEll q
  have h2 := key _ (Homogenization.isEllipticFieldOn_adjointCoeffField hEll) (-q)
  have e : responseForm Q.toSet (Homogenization.adjointCoeffField b) (p, -q) =
      responseForm Q.toSet b (p, q) := by
    refine (responseForm_transpose Q.toSet b p (-q)).trans ?_
    rw [neg_neg]
  have hneg : vecDot p (-q) = -vecDot p q := by
    rw [vecDot_eq_dotProduct, vecDot_eq_dotProduct, dotProduct_neg]
  rw [e, hneg] at h2
  rw [responseForm_congr_ae hae]
  rcases abs_cases (vecDot p q) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  exacts [h1, h2]

theorem ReferenceContrastGeOne.proof : ReferenceContrastGeOne.Stmt := by
  intro d _ P E₀ γ K Ψ S hP hC
  have hE := hC.E₀_isSymm
  have hpos := hC.E₀_posDef
  obtain ⟨a, ha⟩ := hC.bound.exists
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (S a) (by norm_num : (1 : ℝ) < 3)
  set Q := centeredCube d ((3 : ℝ) ^ (m : ℤ))
  have hQ : 0 < Q.side := by
    change (0 : ℝ) < 3 ^ (m : ℤ)
    positivity
  have hle := ha m (by rw [zpow_natCast]; exact hm.le) Q .refl
  have hone : ((3 : ℝ) ^ (m : ℤ) / Q.side) ^ γ = 1 := by
    change ((3 : ℝ) ^ (m : ℤ) / (3 : ℝ) ^ (m : ℤ)) ^ γ = 1
    rw [div_self (by positivity), Real.one_rpow]
  rw [hone] at hle
  have hdom : ∀ p q : Vec d, 2 * |vecDot p q| ≤ blockForm E₀ (p, q) := by
    intro p q
    refine (F4.two_mul_abs_vecDot_le_responseForm a Q hQ p q).trans ?_
    rw [← blockForm_responseMatrix a Q hQ]
    refine (hle (p, q)).trans (le_of_eq ?_)
    simp only [blockForm, blockScale, blockVecDot, blockMatVecMul, one_smul]
  obtain ⟨H, hH, hmin⟩ := F4.exists_referenceMinimizer hE hpos
  set e : Vec d := Pi.single 0 1
  have he : vecNormSq e = 1 := by simp [e, vecNormSq, vecDot_eq_dotProduct]
  have he0 : e ≠ 0 := by simp [e]
  have hΛ : blockForm E₀ (e, matVecMul H e) ≤ referenceLambda E₀ := by
    rw [F4.blockForm_skew hE hpos]
    have h := (opNorm_le_iff (posSemidef_skewShift hE hpos H) (opNorm_nonneg _)).1 le_rfl e
    rwa [he, mul_one, hmin] at h
  have hn : blockForm E₀ (0, e) ≤ opNorm E₀.lowerRight := by
    rw [F4.blockForm_zero_left]
    have h := (opNorm_le_iff (posDef_lowerRight hE hpos).posSemidef (opNorm_nonneg _)).1 le_rfl e
    rwa [he, mul_one] at h
  have hb : 0 < blockForm E₀ (0, e) := hpos _ fun h => he0 (congrArg Prod.snd h)
  have ha0 : 0 ≤ blockForm E₀ (e, matVecMul H e) :=
    (hpos _ fun h => he0 (congrArg Prod.fst h)).le
  have hpar : ∀ t : ℝ, blockForm E₀ (e, matVecMul H e + t • e) +
      blockForm E₀ (e, matVecMul H e + (-t) • e) =
        2 * blockForm E₀ (e, matVecMul H e) + 2 * t ^ 2 * blockForm E₀ (0, e) := by
    intro t
    simp only [blockForm, blockVecDot, blockMatVecMul, vecDot_eq_dotProduct,
      matVecMul_eq_mulVec, mulVec_add, mulVec_smul, mulVec_zero, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, zero_dotProduct, smul_eq_mul, zero_add]
    ring
  have hcross : ∀ t : ℝ, vecDot e (matVecMul H e + t • e) = t := by
    intro t
    have h0 := vecDot_skew hH e
    rw [vecDot_eq_dotProduct] at h0 ⊢
    rw [vecNormSq, vecDot_eq_dotProduct] at he
    rw [dotProduct_add, dotProduct_smul, h0, he, zero_add, smul_eq_mul, mul_one]
  set x := blockForm E₀ (e, matVecMul H e)
  set y := blockForm E₀ (0, e)
  have h1 := hdom e (matVecMul H e + y⁻¹ • e)
  have h2 := hdom e (matVecMul H e + (-y⁻¹) • e)
  rw [hcross, abs_of_pos (inv_pos.2 hb)] at h1
  rw [hcross, abs_neg, abs_of_pos (inv_pos.2 hb)] at h2
  have h3 := hpar y⁻¹
  have h4 : y⁻¹ ^ 2 * y = y⁻¹ := by
    rw [sq, mul_assoc, inv_mul_cancel₀ hb.ne', mul_one]
  have h5 : y⁻¹ ≤ x := by
    rw [mul_assoc 2, h4] at h3
    linarith
  have h6 : 1 ≤ x * y := by
    have h := mul_le_mul_of_nonneg_right h5 hb.le
    rwa [inv_mul_cancel₀ hb.ne'] at h
  exact h6.trans (mul_le_mul hΛ hn hb.le (referenceLambda_nonneg E₀))

end HDHC
