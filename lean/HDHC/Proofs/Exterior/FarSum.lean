module

public import HDHC.Proofs.Exterior.FarSumCost
public import HDHC.Proofs.Exterior.FarSumEnergy

/-!
# The weighted sums of the costs and energies far from the data

Outside a ball of radius `(2K)^C₀ U^5` around the centre of the data, every `L^s` norm of the sum of
the local costs and energies, with the powers of the weights and of the distance, is smaller than
every negative power of the level. The costs are estimated by T3.12(a) from their total sum, the
energies by the moments of the range of the walk and the bound of the energy of a cell by masses.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtE

/-- Far from the data the sums of the costs and energies, with the powers of the weights and of the
distance, are negligible in every `L^s`. -/
theorem exists_farSum_le (hT : ThinScales.Stmt) (q : ThinConst) (hq : q.IsValid) (ρ : ℕ)
    {w a s j : ℝ} (hw : 0 ≤ w) (_ha : 0 ≤ a) (hs : 1 ≤ s) (_hj : 0 ≤ j) :
    ∃ C₀ C : ℝ, 0 ≤ C₀ ∧ 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
        IsThinSetting q D → ∀ r₁ : ℝ, (2 * D.K) ^ C₀ * D.F.U ^ (5 : ℝ) ≤ r₁ →
          lqNorm s (fun x => ∑' z : ↥((D.ball r₁)ᶜ),
              ENNReal.ofReal ((1 + ‖intVec z.1 - D.x₀‖) ^ a) * D.nearCost ρ w x z.1) D.V.law ≤
            ENNReal.ofReal ((2 * D.K) ^ C * D.F.U ^ (-j) * min 1 D.testVol⁻¹) ∧
          lqNorm s (fun x => ∑' z : ↥((D.ball r₁)ᶜ),
              ENNReal.ofReal ((1 + ‖intVec z.1 - D.x₀‖) ^ a) * D.nearEnergy ρ w x z.1) D.V.law ≤
            ENNReal.ofReal ((2 * D.K) ^ C * D.F.U ^ (-j)) := by
  obtain ⟨A₀, A, hA₀, hA, hcost⟩ := FarSum.exists_farCost_le hT q hq ρ (a := a) (j := j) hw hs
  obtain ⟨B₀, B, -, -, hene⟩ := FarSum.exists_farEnergy_le hT q hq ρ (a := a) (j := j) hw hs
  refine ⟨max A₀ B₀, max A B, hA₀.trans (le_max_left _ _), hA.trans (le_max_left _ _),
    fun n S _ _ D h r₁ hr₁ => ?_⟩
  have hU : 1 ≤ D.F.U := (FarSum.thin_time h).1
  have hU0 : 0 ≤ D.F.U := zero_le_one.trans hU
  have hκ : 1 ≤ 2 * D.K := by linarith [h.one_lt]
  have hr : ∀ E ≤ max A₀ B₀, (2 * D.K) ^ E * D.F.U ^ (5 : ℝ) ≤ r₁ := fun E hE =>
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hκ hE)
      (Real.rpow_nonneg hU0 _)).trans hr₁
  have hC : ∀ E ≤ max A B, (2 * D.K) ^ E * D.F.U ^ (-j) ≤ (2 * D.K) ^ max A B * D.F.U ^ (-j) :=
    fun E hE => mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hκ hE)
      (Real.rpow_nonneg hU0 _)
  have hmin : 0 ≤ min 1 D.testVol⁻¹ := by
    obtain ⟨CT, -, hsc⟩ := hT q hq
    exact le_min zero_le_one (inv_nonneg.2 (hsc n S D h).1.le)
  exact ⟨(hcost n S D h r₁ (hr _ (le_max_left _ _))).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hC _ (le_max_left _ _)) hmin)),
    (hene n S D h r₁ (hr _ (le_max_right _ _))).trans
      (ENNReal.ofReal_le_ofReal (hC _ (le_max_right _ _)))⟩

end HDHC.ExtE
