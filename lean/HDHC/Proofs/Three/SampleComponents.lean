module

public import HDHC.Statements.Three.SampleComponents
public import HDHC.Proofs.Compact.SampleVarianceSplit

/-!
# `SampleComponents`: the second moment of cell samples from the variances of tests

Target `HDHC.SampleComponents.Stmt`, node C18, needed for AC18f and AC20d. The split
into the observations of `u₊` and `u₋` is `CompactK12.sampleVariance_le_of_bound`; here the common
bound on each side is `X 𝒟(u_±)`, and `𝒟(u₊) + 𝒟(u₋) = 1/2`. The constant is `2 d`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

open CompactK12 in
theorem SampleComponents.proof : SampleComponents.Stmt := by
  intro d hd
  refine ⟨2 * d, by positivity, ?_⟩
  intro 𝔟 s c n S _ _ V K _ hK F W m κ₀ hF hW b u₁ u₂ hb hu r χ y X _ hχ ψ hX
  set D : Bool → ℝ≥0∞ := fun side =>
    (F.sideEnv V m κ₀ side).meanEnergy (sideVolt u₁ u₂ side) with hD
  refine (sampleVariance_le_of_bound (m := m) (κ₀ := κ₀) hd hK.le hF hW hu r χ y hχ.support
    (fun side => X * D side) fun side i κ => ?_).trans_eq ?_
  · exact hX side (testLoad W side i κ) (sideForm_testLoad hW side i κ).le _ _
      (isSolution_side hu side)
  have hsum : D false + D true = ENNReal.ofReal (1 / 2) := meanEnergy_side_add hF.level hu hb
  have hC : ENNReal.ofReal (4 * d) * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (2 * d) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [← mul_add, hsum, ← mul_assoc, mul_comm _ X, mul_assoc, hC, mul_comm]

end HDHC
