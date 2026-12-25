import HDHCPlane.Statements.Iteration.Exponents

/-!
# Lemma `l:exp`, proof
-/

namespace HDHC.Plane

theorem Exponents.proof : Exponents.Stmt := by
  intro κ α hκ hκ' h₁ h₂
  have hα : 0 < α := hκ.trans_le h₁
  have hp : 0 < κ * α := mul_pos hκ hα
  have e₁ : κ * α ≤ κ * (3 / 5) := mul_le_mul_of_nonneg_left h₂ hκ.le
  have e₂ : κ * κ ≤ κ * (1 / 4) := mul_le_mul_of_nonneg_left hκ' hκ.le
  have e₃ : κ * α * α ≤ κ * (3 / 5) * (3 / 5) := by
    calc κ * α * α ≤ κ * (3 / 5) * α := mul_le_mul_of_nonneg_right e₁ hα.le
      _ ≤ κ * (3 / 5) * (3 / 5) := mul_le_mul_of_nonneg_left h₂ (by positivity)
  have h38 : 3 / 8 * (κ / 2) ≤ κ / 2 - expShort κ α := by unfold expShort; nlinarith
  refine ⟨by unfold expShort; positivity, by unfold expShort; nlinarith, h38, by nlinarith, ?_, ?_,
    ?_, by nlinarith⟩
  · unfold expShort
    nlinarith
  · unfold expShort
    nlinarith
  · have h3 : 2 / (κ / 2) ≤ ⌈2 / (κ / 2)⌉₊ := Nat.le_ceil _
    have h4 : 3 / 4 ≤ 2 / (κ / 2) * (κ / 2 - expShort κ α) := by
      calc (3 / 4 : ℝ) = 2 / (κ / 2) * (3 / 8 * (κ / 2)) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left h38 (by positivity)
    have h5 : 0 ≤ κ / 2 - expShort κ α := le_trans (by positivity) h38
    have h6 := mul_le_mul_of_nonneg_right h3 h5
    linarith

end HDHC.Plane
