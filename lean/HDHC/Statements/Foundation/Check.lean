module

public import HDHC.Statements.Foundation.ContrastBoundHigh
public import HDHC.Statements.Foundation.ContrastBoundPlane
public import HDHC.Statements.Foundation.ContrastBoundThree
public import HDHC.Statements.Foundation.FiniteResponse
public import HDHC.Statements.Foundation.LengthBound
public import HDHC.Statements.Foundation.ReferenceContrastGeOne
public import HDHC.Statements.Main

/-!
# The statements on `Θ_L` give the main theorems

A check that the foundation statements fit those of `Statements/Main.lean`: the bound on `L_σ`
follows from the bound on `Θ_L`, with the constant `3 max(C, 1)`.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- The second clause of the upper bounds from the first, for one law. -/
theorem upperBound_of_contrastBound {d : ℕ} [NeZero d] (hF : FiniteResponse.Stmt)
    (hLen : LengthBound.Stmt) (hPi : ReferenceContrastGeOne.Stmt) {γ K C p : ℝ} (hp : 0 ≤ p)
    {P : Measure (CoeffSpace d)} {E₀ : BlockMat d} {Ψ : ℝ → ℝ} {S : CoeffSpace d → ℝ}
    (h : SatisfiesP123 P E₀ γ K Ψ S)
    (hC : ∀ L : ℕ, Odd L → sampleContrast P L - 1 ≤ C * referenceContrast E₀ ^ p / L) :
    (∀ L : ℕ, Odd L → HasFiniteResponse P (centeredCube d L).toSet ∧
      sampleContrast P L - 1 ≤ 3 * max C 1 * referenceContrast E₀ ^ p / L) ∧
    ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
      sampleLength P σ ≤ ENNReal.ofReal (3 * max C 1 * referenceContrast E₀ ^ p / σ) := by
  have h1 : 1 ≤ referenceContrast E₀ ^ p :=
    Real.one_le_rpow (hPi d P E₀ γ K Ψ S h.isProbabilityMeasure h.coarse) hp
  have h0 : 0 ≤ referenceContrast E₀ ^ p := zero_le_one.trans h1
  have hm : 1 ≤ max C 1 := le_max_right _ _
  have hB : ∀ L : ℕ, Odd L →
      sampleContrast P L - 1 ≤ max C 1 * referenceContrast E₀ ^ p / L := fun L hL =>
    (hC L hL).trans (by gcongr; exact le_max_left _ _)
  refine ⟨fun L hL => ⟨hF d P E₀ γ K Ψ S h L hL, (hB L hL).trans ?_⟩, fun σ h2 h3 => ?_⟩
  · gcongr
    linarith
  · have h4 := hLen d P _ (one_le_mul_of_one_le_of_one_le hm h1) hB σ h2 h3
    rwa [← mul_assoc] at h4

/-- The size of the new constant. -/
theorem three_mul_max_le {K C C₀ : ℝ} (hK : 1 < K) (hC : C ≤ (2 * K) ^ C₀) :
    3 * max C 1 ≤ (2 * K) ^ (max C₀ 0 + 2) := by
  have h2 : 1 ≤ 2 * K := by linarith
  have h3 : max C 1 ≤ (2 * K) ^ max C₀ 0 := max_le
    (hC.trans (Real.rpow_le_rpow_of_exponent_le h2 (le_max_left _ _)))
    (Real.one_le_rpow h2 (le_max_right _ _))
  have h4 : (3 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  rw [Real.rpow_add (by linarith), mul_comm]
  exact mul_le_mul h3 h4 (by norm_num) (by positivity)

theorem UpperBoundHigh.of_contrastBound (h : ContrastBoundHigh.Stmt) (hF : FiniteResponse.Stmt)
    (hLen : LengthBound.Stmt) (hPi : ReferenceContrastGeOne.Stmt) : UpperBoundHigh.Stmt := by
  intro d hd γ h0 h1
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C₀, hC₀⟩ := h d hd γ h0 h1
  refine ⟨max C₀ 0 + 2, fun K hK => ?_⟩
  obtain ⟨C, -, hC, hB⟩ := hC₀ K hK
  refine ⟨3 * max C 1, by positivity, three_mul_max_le hK hC, fun P E₀ Ψ S hP => ?_⟩
  have := upperBound_of_contrastBound hF hLen hPi (p := 1) zero_le_one hP
    (by simpa only [Real.rpow_one] using hB P E₀ Ψ S hP)
  simpa only [Real.rpow_one] using this

theorem UpperBoundPlane.of_contrastBound (h : ContrastBoundPlane.Stmt)
    (hF : FiniteResponse.Stmt) (hLen : LengthBound.Stmt) (hPi : ReferenceContrastGeOne.Stmt) :
    UpperBoundPlane.Stmt := by
  intro γ h0 h1
  obtain ⟨p, hp, hp'⟩ := h γ h0 h1
  refine ⟨p, hp, fun K hK => ?_⟩
  obtain ⟨C, -, hB⟩ := hp' K hK
  exact ⟨3 * max C 1, by positivity, fun P E₀ Ψ S hP =>
    upperBound_of_contrastBound hF hLen hPi (zero_le_one.trans hp) hP (hB P E₀ Ψ S hP)⟩

theorem UpperBoundThree.of_contrastBound (h : ContrastBoundThree.Stmt)
    (hF : FiniteResponse.Stmt) (hLen : LengthBound.Stmt) (hPi : ReferenceContrastGeOne.Stmt) :
    UpperBoundThree.Stmt := by
  intro ε hε γ h0 h1
  obtain ⟨C₀, hC₀⟩ := h ε hε γ h0 h1
  refine ⟨max C₀ 0 + 2, fun K hK => ?_⟩
  obtain ⟨C, -, hC, hB⟩ := hC₀ K hK
  exact ⟨3 * max C 1, by positivity, three_mul_max_le hK hC, fun P E₀ Ψ S hP =>
    upperBound_of_contrastBound hF hLen hPi (by positivity) hP (hB P E₀ Ψ S hP)⟩

end HDHC
