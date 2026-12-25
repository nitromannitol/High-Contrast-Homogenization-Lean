module

public import HDHC.Statements.Walk.MassVariance
public import HDHC.Proofs.Walk.IterationChoice.Facts
public import HDHC.Proofs.Walk.IterationLimit.Constant

/-!
# The variance of the averages over a box

Helpers for `IterationChoice.Stmt`: (6.4) for the uniform weights on the box of radius `l`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.W9

/-- (VAR): `t'⁻¹ Var F_π(t) ≤ (2K)^c t'^δ √U t' l^{-d} e_t` for `t ≤ t'`. -/
theorem box_variance (hvar : MassVariance.Stmt) (d : ℕ) (s : WalkConst) (δ : ℝ) (hd1 : 1 ≤ d)
    (hδ0 : 0 < δ) : ∃ cX : ℝ, 0 ≤ cX ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (p : Vec d) (l : ℕ), 1 ≤ l →
      ∀ t t' : ℝ, U ≤ t → t ≤ t' → 2 * (l : ℝ) + 1 ≤ 16 * t →
        ENNReal.ofReal t'⁻¹ * E.averageVar p (boxWeight l) t ≤
          ENNReal.ofReal ((2 * K) ^ cX * t' ^ δ * (√U * t' / (l : ℝ) ^ d)) *
            E.slopeEnergy p t := by
  obtain ⟨cv, hvar⟩ := hvar d s 4 hd1 δ hδ0
  set cX : ℝ := max cv 0 with hcX
  refine ⟨cX, le_max_right _ _, ?_⟩
  intro n S _ _ E K U hK hU hE p l hl1 t t' hUt htt hside
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have ht1 : 1 ≤ t := hU.trans hUt
  have ht0 : 0 < t := by linarith
  have ht'0 : 0 < t' := lt_of_lt_of_le ht0 htt
  have hbox : latticeBox (d := d) (l) 0 =
      Finset.Icc (fun _ => -(l : ℤ)) fun _ => (l : ℤ) := by
    simp only [latticeBox, Pi.zero_apply, zero_sub, zero_add]
  have h := (hvar n S E K U hK hU hE p t (boxWeight (l)) (fun _ => -(l : ℤ))
    (fun _ => (l : ℤ)) hUt (fun _ => by
      have h16 : (16 : ℝ) ≤ (2 * K) ^ (4 : ℝ) :=
        le_trans (by norm_num) (Real.rpow_le_rpow (by norm_num) h2K
          (by norm_num : (0 : ℝ) ≤ 4))
      refine le_trans (le_of_eq ?_) (hside.trans
        (mul_le_mul_of_nonneg_right h16 ht0.le))
      push_cast
      ring)
    (fun z hz => boxWeight_of_notMem (hbox ▸ hz))).2.2
  rw [WalkEnv.averageVar]
  refine (mul_le_mul_right h _).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [lossFactor, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (inv_nonneg.2 ht'0.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum : ∑ z ∈ Finset.Icc (fun _ => -(l : ℤ)) (fun _ => (l : ℤ)),
      boxWeight (d := d) (l) z ^ 2 ≤ ((l : ℝ) ^ d)⁻¹ := by
    rw [← hbox]
    exact sum_sq_boxWeight_le hl1
  have h1 : (2 * K) ^ cv ≤ (2 * K) ^ cX :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
  have h2 : t ^ δ ≤ t' ^ δ := Real.rpow_le_rpow ht0.le htt hδ0.le
  have h3 : t'⁻¹ * t ^ 2 ≤ t' := by
    rw [inv_mul_le_iff₀ ht'0, ← sq]
    exact pow_le_pow_left₀ ht0.le htt 2
  have hsum0 : 0 ≤ ∑ z ∈ Finset.Icc (fun _ => -(l : ℤ)) (fun _ => (l : ℤ)),
      boxWeight (d := d) (l) z ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc t'⁻¹ * ((2 * K) ^ cv * t ^ δ * (√U * t ^ 2 *
        ∑ z ∈ Finset.Icc (fun _ => -(l : ℤ)) (fun _ => (l : ℤ)),
          boxWeight (d := d) (l) z ^ 2))
      = (2 * K) ^ cv * t ^ δ * (√U * (t'⁻¹ * t ^ 2) *
          ∑ z ∈ Finset.Icc (fun _ => -(l : ℤ)) (fun _ => (l : ℤ)),
            boxWeight (d := d) (l) z ^ 2) := by ring
    _ ≤ (2 * K) ^ cX * t' ^ δ * (√U * t' * ((l : ℝ) ^ d)⁻¹) := by
        refine mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)) hsum hsum0
            (mul_nonneg (Real.sqrt_nonneg _) ht'0.le))
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
            (mul_nonneg (inv_nonneg.2 ht'0.le) (sq_nonneg _))) hsum0)
          (mul_nonneg (by positivity) (Real.rpow_nonneg ht'0.le _))
    _ = _ := by rw [← div_eq_mul_inv]

end HDHC.W9
