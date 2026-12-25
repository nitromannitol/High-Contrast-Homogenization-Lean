module

public import HDHC.Defs.Compact.Level
public import HDHC.Statements.Walk.LimitVoltage
import HDHC.Defs.SanityLinear
import HDHC.Proofs.Three.DeterminantRatio.LevelComparison

/-!
# The mean matrix of a level from below

Bridge of (6.22) for the target `ComparisonLevel.Stmt`: `‖M_U‖ ≥ (2K)^{-C}` for every level of a
class. `IsThreshold` bounds `‖M_U‖` from above only.
-/

public section

open Matrix MeasureTheory

namespace HDHC.ThreeRatio

/-- (6.22) from below: `‖M_U‖ ≥ (2K)^{-C}` for every level of the class `c`. -/
theorem exists_le_opNorm_M (hlim : LimitVoltage.Stmt) (d : ℕ) (𝔟 : CompactBase) (c : ℝ)
    (hd : 3 ≤ d) (h𝔟 : 1 ≤ 𝔟.compare) (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (V : CellEnv d S) (K : ℝ), 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      (2 * K) ^ (-C) ≤ opNorm F.M := by
  obtain ⟨κ, hκ, h⟩ := exists_level_comparison hlim d 𝔟 c hd h𝔟 hc
  refine ⟨κ, hκ, fun n S _ _ V K hK hV F hF => ?_⟩
  set e : Vec d := Pi.single ⟨0, by omega⟩ 1 with he
  have hne : vecNormSq e = 1 := by
    rw [vecNormSq, vecDot_eq_dotProduct, he, single_one_dotProduct, Pi.single_eq_same]
  have h1 := (opNorm_le_iff (posDef_M hF).posSemidef (opNorm_nonneg _)).1 le_rfl e
  rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, hne, mul_one] at h1
  have h2 := (h n S V K hK hV F hF).1 e
  rw [hne, mul_one] at h2
  exact h2.trans h1

end HDHC.ThreeRatio
