module

public import HDHC.Statements.Exterior.LocalEnergy
public import HDHC.Statements.Exterior.LocalEnergyNodes
public import HDHC.Statements.Exterior.LocalEnergyRobin

/-!
# Assembly: the local bound of the energy from the two cases of the class
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC

/-- A larger function `𝔠` gives a weaker loss profile. -/
theorem HasLossProfile.mono {Ω : Type*} [MeasurableSpace Ω] {prof prof' : ℝ → ℝ → ℝ} {K T : ℝ}
    {Z : Ω → ℝ≥0∞} {Y : ℝ≥0∞} {Q : Measure Ω} (hK : 1 < K) (hT : 0 ≤ T)
    (h : HasLossProfile prof K T Z Y Q) (hp : ∀ q δ, prof q δ ≤ prof' q δ) :
    HasLossProfile prof' K T Z Y Q := by
  intro q δ hq hδ
  refine (h q δ hq hδ).trans (mul_le_mul_left ?_ _)
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hT _))
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (hp q δ)

theorem HasLocalEnergy.mono {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S}
    {prof prof' : ℝ → ℝ → ℝ} (hK : 1 < D.K) (hU : 0 ≤ D.F.U) (h : HasLocalEnergy prof D)
    (hp : ∀ q δ, prof q δ ≤ prof' q δ) : HasLocalEnergy prof' D := by
  obtain ⟨J, h1, h2, h3, h4, h5⟩ := h
  exact ⟨J, h1, h2, h3, fun y => (h4 y).mono hK hU hp, h5⟩

/-- `LocalEnergy` from the cases `U = R` and `U < R`. -/
theorem localEnergy_of (hr : LocalEnergyRobin.Stmt) (hn : LocalEnergyNodes.Stmt) :
    LocalEnergy.Stmt := by
  intro q hq
  obtain ⟨p₁, C₁, hC₁, h₁⟩ := hr q hq
  obtain ⟨p₂, C₂, hC₂, h₂⟩ := hn q hq
  refine ⟨fun a δ => max (p₁ a δ) (p₂ a δ), max C₁ C₂, le_max_of_le_left hC₁, ?_⟩
  intro n S _ _ D hD hU
  have hK := hD.one_lt
  have hU0 : 0 ≤ D.F.U := by linarith [hD.level.massLevel.level.one_le]
  have h2K : 1 ≤ 2 * D.K := by linarith
  rcases hD.thin.1 with h | h
  · exact (h₂ n S D hD ((Real.rpow_le_rpow_of_exponent_le h2K (le_max_right _ _)).trans hU) h).mono
      hK hU0 fun _ _ => le_max_right _ _
  · exact (h₁ n S D hD ((Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)).trans hU) h).mono
      hK hU0 fun _ _ => le_max_left _ _

end HDHC
