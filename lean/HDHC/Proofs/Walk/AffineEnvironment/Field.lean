module

public import HDHC.Defs.Walk.Environment
public import HDHC.Defs.Network.CellFacts

/-!
# The structure constant of an environment may be taken at least one

Helpers of packet W7: the samplewise statements about a network field and a speed mass ask for a
constant `c ≥ 1`; both properties hold with `max c 1` if they hold with `c`.
-/

public section

open scoped ENNReal

namespace HDHC.WalkW7

variable {d n k : ℕ} {U c κ₀ : ℝ} {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
  {m : Contact d n → ℝ}

theorem mul_rpow_le_max_one {h : ℝ} (hh : 1 ≤ h) (c : ℝ) :
    c * h ^ c ≤ max c 1 * h ^ max c 1 := by
  have h0 : 0 ≤ h := by linarith
  rcases le_total c 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg h0 _)).trans
      (mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (Real.rpow_nonneg h0 _))
  · exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hh (le_max_left _ _))
      (Real.rpow_nonneg h0 _) (le_trans zero_le_one (le_max_right _ _))

theorem networkField_max_one (hA : IsNetworkField U c κ₀ A H) :
    IsNetworkField U (max c 1) κ₀ A H where
  one_le_U := hA.one_le_U
  one_le_H := hA.one_le_H
  regular z := ⟨(hA.regular z).isNetwork, (hA.regular z).isIrreducible,
    (hA.regular z).bounds.mono (hA.regular z).isNetwork (zero_le_one.trans hA.one_le_U)
      (le_max_left _ _) (mul_rpow_le_max_one (hA.one_le_H z) c)⟩
  rate_le := hA.rate_le

theorem speedMass_max_one (hA : IsNetworkField U c κ₀ A H) (hm : IsSpeedMass c k A H m) :
    IsSpeedMass (max c 1) k A H m where
  area_le := hm.area_le
  mass_le z h hwb := by
    refine (hm.mass_le z h hwb).trans (mul_rpow_le_max_one ((hA.one_le_H z).trans (hwb z ?_)) c)
    exact Finset.mem_Icc.2 ⟨fun i => by dsimp only; omega, fun i => by dsimp only; omega⟩
  plates := hm.plates
  plates_transpose := hm.plates_transpose

end HDHC.WalkW7
