module

public import HDHC.Statements.Main
public import HDHC.Defs.SanityUnit

/-!
# Checks of the four main statements

None of this proves a main theorem; the file uses the statements as a reader would.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- The data of Theorem `r:1.1` are fed in the order `d, γ`, then `K`, then the law. -/
theorem UpperBoundHigh.at_unitField (h : UpperBoundHigh.Stmt) : ∃ C₀ : ℝ, ∃ C ≤ (2 * 2 : ℝ) ^ C₀,
    sampleContrast (Measure.dirac (unitField 4)) 5 - 1 ≤ C * 1 / 5 := by
  obtain ⟨C₀, h⟩ := h 4 le_rfl 0 le_rfl one_pos
  obtain ⟨C, _, hC, h⟩ := h 2 one_lt_two
  have h := (h _ _ _ _ (satisfiesP123_unitField le_rfl one_pos one_lt_two)).1 5 (by decide)
  rw [referenceContrast_blockOne] at h
  exact ⟨C₀, C, hC, by exact_mod_cast h.2⟩

/-- The conclusions of the three upper bounds hold at the constant field, with constant one. -/
theorem upperBounds_unitField (d : ℕ) [NeZero d] (p : ℝ) :
    (∀ L : ℕ, Odd L → HasFiniteResponse (Measure.dirac (unitField d)) (centeredCube d L).toSet ∧
      sampleContrast (Measure.dirac (unitField d)) L - 1 ≤
        1 * referenceContrast (blockOne d) ^ p / L) ∧
    ∀ σ : ℝ, 0 < σ → σ ≤ 1 → sampleLength (Measure.dirac (unitField d)) σ ≤
      ENNReal.ofReal (1 * referenceContrast (blockOne d) ^ p / σ) := by
  refine ⟨fun L hL => ⟨hasFiniteResponse_unitField L hL, ?_⟩, fun σ h0 h1 => ?_⟩
  · rw [sampleContrast_unitField L hL.pos, sub_self]
    have := referenceContrast_nonneg (blockOne d)
    positivity
  · rw [sampleLength_unitField h0, referenceContrast_blockOne, Real.one_rpow, one_mul,
      ENNReal.one_le_ofReal]
    exact (one_le_div h0).2 h1

/-- The remark after Theorem `r:1.2`: the example has `L_σ ≥ Π / (128 σ)` for all tolerances. -/
theorem LowerBound.sampleLength_ge (h : LowerBound.Stmt) (d : ℕ) (hd : 2 ≤ d) (Pi₀ : ℝ)
    (hPi : 3 ≤ Pi₀) :
    ∃ a : CoeffSpace d, ∀ σ > 0,
      ENNReal.ofReal (Pi₀ / (128 * σ)) ≤ sampleLength (Measure.dirac a) σ := by
  obtain ⟨a, _, E₀, Ψ, S, _, _, h⟩ := h d hd 0 le_rfl one_pos 2 one_lt_two Pi₀ hPi
  refine ⟨a, fun σ hσ => le_sInf ?_⟩
  rintro _ ⟨m, rfl, hm⟩
  have h1 := (h (3 ^ m) (Odd.pow (by decide))).2
  have h2 := hm m le_rfl
  have h3 : (3 : ENNReal) ^ m = ENNReal.ofReal ((3 : ℝ) ^ m) := by
    rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
  rw [h3]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : Pi₀ / (128 * (3 : ℝ) ^ m) ≤ σ := by push_cast at h1; linarith
  rw [div_le_iff₀ (by positivity)] at h4 ⊢
  linarith

end HDHC
