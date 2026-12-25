module

public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Defs.Network.CellFacts
public import HDHC.Proofs.Walk.UnitPriceBounds.DualEnergy
public import HDHC.Statements.Walk.UnitPriceBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The price at a level

Target `UnitPriceBounds.Stmt`.

The first three parts are (2.4) after scaling the currents. The last one uses the voltage bound and
the Poincaré bound of the regular cell map.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

theorem UnitPriceBounds.proof : UnitPriceBounds.Stmt := by
  intro d c₁ _
  refine ⟨2 * (|c₁| + 1), by nlinarith [abs_nonneg c₁], ?_⟩
  intro n U H hU hH A hA
  have hn := hA.isNetwork
  have hi := hA.isIrreducible
  have hU0 : (0 : ℝ) < U := zero_lt_one.trans_le hU
  have hsU : 0 < √U := Real.sqrt_pos.2 hU0
  have hz : ∀ h : Terminal d n → ℝ, IsZeroTotal h → IsZeroTotal ((√U)⁻¹ • h) :=
    fun h hh => PriceN2.isZeroTotal_smul hh _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v h v' h' hh hh'
    have h1 := (PriceDuality.proof (Terminal d n) A hn hi v _ (hz h hh)).2.2.2 v' _ (hz h' hh')
    have h2 : pairPairing v ((√U)⁻¹ • h) v' ((√U)⁻¹ • h') =
        (√U)⁻¹ * pairPairing v h v' h' := by
      simp only [pairPairing, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    have h3 := Real.abs_le_sqrt h1
    rw [h2, abs_mul, abs_of_pos (inv_pos.2 hsU), inv_mul_eq_div] at h3
    exact h3
  · intro v
    rw [unitPrice, smul_smul, inv_mul_cancel₀ hsU.ne', one_smul]
    exact (((PriceValues.proof (Terminal d n) A hn hi).1 v).1)
  · intro v h hh
    exact (((PriceValues.proof (Terminal d n) A hn hi).1 v).2.2).2 ⟨_, hz h hh, rfl⟩
  · intro ℓ h b hb hℓ hh
    set M : ℝ := (|c₁| + 1) * H ^ (|c₁| + 1) with hM
    have hH0 : (0 : ℝ) ≤ H := zero_le_one.trans hH
    have hM0 : 0 ≤ M := mul_nonneg (by positivity) (Real.rpow_nonneg hH0 _)
    have hMle : c₁ * H ^ c₁ ≤ M := by
      refine (mul_le_mul_of_nonneg_right (le_abs_self c₁) (Real.rpow_nonneg hH0 _)).trans ?_
      refine mul_le_mul (by linarith) ?_ (Real.rpow_nonneg hH0 _) (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le hH (by linarith [le_abs_self c₁])
    have hbd := hA.bounds.mono hn hU0.le le_rfl hMle
    have h1 := WalkW5.price_le_two_add hn hi ℓ (hz h hh)
    have h2 := hbd.voltage ℓ b hb hℓ
    have h3 := WalkW5.dualEnergy_le_currentNormSq (M := M * U) hn hi (mul_nonneg hM0 hU0.le)
      hbd.mean (hz h hh)
    have h4 : currentNormSq ((√U)⁻¹ • h) = U⁻¹ * currentNormSq h := by
      rw [WalkW5.currentNormSq_smul, inv_pow, Real.sq_sqrt hU0.le]
    have h5 : M * U * (U⁻¹ * currentNormSq h) = M * currentNormSq h := by
      field_simp
    rw [h4, h5] at h3
    have h6 : (2 * (|c₁| + 1)) * H ^ (2 * (|c₁| + 1)) * (b ^ 2 + currentNormSq h) ≥
        2 * M * (b ^ 2 + currentNormSq h) := by
      refine mul_le_mul_of_nonneg_right ?_
        (add_nonneg (sq_nonneg _) (WalkW5.currentNormSq_nonneg _))
      rw [hM, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hH (by linarith [abs_nonneg c₁])) (by positivity)
    rw [unitPrice]
    linarith

end HDHC
