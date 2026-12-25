module

public import HDHC.Defs.Network.CellFacts
public import HDHC.Statements.Cell.RobinCellBounds
public import HDHC.Statements.Cell.RobinClass
public import HDHC.Statements.Network.ClassCellBounds

/-!
# The statements fit together: (4.2) for the Robin map

`RobinCellBounds_of`: (4.1) for the Robin map and the general form of (4.2) for the class give the
regular cell maps that Sections 5 and 6 start from.
-/

@[expose] public section

open Matrix

namespace HDHC

/-- (4.2) for the Robin map from (4.1) for the Robin map and (4.2) for the class. -/
theorem RobinCellBounds_of (h1 : RobinClass.Stmt) (h2 : ClassCellBounds.Stmt) :
    RobinCellBounds.Stmt := by
  intro d hd γ hγ hγ'
  obtain ⟨c₁, hc₁, h1⟩ := h1 d hd γ hγ hγ'
  obtain ⟨c₂, hc₂, h2⟩ := h2 d (by omega)
  -- one number for the factor `c₂ c₁²` and the exponent `2 c₁`
  refine ⟨2 * c₂ * c₁ ^ 2, by nlinarith [one_le_pow₀ hc₁ (n := 2)], ?_⟩
  intro R H hR hH z a hB n hn Λ hΛ
  have hR' : 1 ≤ √R := Real.one_le_sqrt.2 hR
  have hp : 1 ≤ H ^ c₁ := Real.one_le_rpow hH (by linarith)
  obtain ⟨hN, hI, hb, hbT⟩ := h2 n R (c₁ * H ^ c₁) hR (by nlinarith) Λ
    (h1 _ H hR' hH z a hB n hn Λ hΛ _ le_rfl)
  have hs : 0 ≤ (√R)⁻¹ := by positivity
  have hs' : (√R)⁻¹ ≠ 0 := by positivity
  have hsq := one_le_pow₀ hc₁ (n := 2)
  have hc : c₂ ≤ 2 * c₂ * c₁ ^ 2 := by nlinarith
  have hM : c₂ * (c₁ * H ^ c₁) ^ 2 ≤ 2 * c₂ * c₁ ^ 2 * H ^ (2 * c₂ * c₁ ^ 2) := by
    have e : (H ^ c₁) ^ 2 = H ^ (c₁ * 2) := by
      rw [Real.rpow_mul (by linarith)]; norm_cast
    have h3 : H ^ (c₁ * 2) ≤ H ^ (2 * c₂ * c₁ ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le hH (by
        have h5 : c₁ ≤ c₁ ^ 2 := by nlinarith
        have h6 : c₁ ^ 2 ≤ c₂ * c₁ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hc₂
        linarith)
    have h4 : 0 ≤ H ^ (2 * c₂ * c₁ ^ 2) := Real.rpow_nonneg (by linarith) _
    calc c₂ * (c₁ * H ^ c₁) ^ 2 = c₂ * c₁ ^ 2 * H ^ (c₁ * 2) := by rw [mul_pow, e]; ring
      _ ≤ c₂ * c₁ ^ 2 * H ^ (2 * c₂ * c₁ ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ c₂) (sq_nonneg c₁)) h4]
  have hsmul : ∀ (Γ : CellMap d n) (f : Terminal d n → ℝ),
      energy ((√R)⁻¹ • Γ) f = (√R)⁻¹ * energy Γ f := fun Γ f => by
    simp only [energy, pairing, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hIT : IsIrreducible Λᵀ := fun f hf => hI f (by
    rw [← hf]; exact (pairing_transpose Λ f f).symm)
  have key : ∀ Γ : CellMap d n, IsNetwork Γ → IsIrreducible Γ →
      HasCellBounds R c₂ (c₂ * (c₁ * H ^ c₁) ^ 2) ((√R)⁻¹ • Γ) →
        IsRegularCellMap R (2 * c₂ * c₁ ^ 2) H ((√R)⁻¹ • Γ) := fun Γ g1 g2 g3 =>
    ⟨g1.smul hs, fun f hf => g2 f ((mul_eq_zero.1 ((hsmul Γ f).symm.trans hf)).resolve_left hs'),
      g3.mono (g1.smul hs) (by linarith) hc hM⟩
  exact ⟨key Λ hN hI hb, key Λᵀ hN.transpose hIT hbT⟩

end HDHC
