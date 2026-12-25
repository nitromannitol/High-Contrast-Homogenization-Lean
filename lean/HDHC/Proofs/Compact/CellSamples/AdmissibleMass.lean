module

public import HDHC.Proofs.Compact.CellSamples.Environment
public import HDHC.Proofs.Compact.FieldBounds.AdmissibleMass

/-!
# Convolutions and cell samples, for an admissible mass

With the hypotheses on a walk environment that `FieldMeans.Stmt` has: the mass is admissible, and
`DEC` is not assumed. `DEC` is Lemma 6.2, so `LimitVoltage.Stmt` is a hypothesis.

Main result: `WalkEnv.cellSamples_of_limitVoltage`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- **C5**, (7.7), for a walk environment with an admissible mass. -/
theorem WalkEnv.cellSamples_of_limitVoltage (hlim : LimitVoltage.Stmt) (d : ℕ) (hd : 3 ≤ d)
    (s : WalkConst) :
    ∀ ρ : Vec d → ℝ, IsBump ρ → ∀ r δ : ℝ, 0 ≤ r → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S)
      (K U : ℝ), 1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ T Km, E.IsMeanMatrix U T Km → ∀ b u₁ u₂, E.IsMinPair U T Km b u₁ u₂ →
      ∀ (L : Mat d) (l : ℝ) (χ : Vec d → ℝ) (y : Vec d), L.PosDef → 1 ≤ l → HasRadiusGE L l →
        IsKernel 2 χ → ∀ z' : Fin d → ℤ,
        let ψ : (Fin d → ℤ) → ℝ := fun z => L.det⁻¹ * χ (L⁻¹ *ᵥ (y - intVec z))
        ∫⁻ x, ENNReal.ofReal (E.weight (x z') ^ r) *
            (ENNReal.ofReal (vecNormSq (kernelMean χ L (gradField b.1 (u₁ x + u₂ x)) y -
                ∑' z, ψ z • (cellSlope (cellVolt (u₁ x + u₂ x) z) - b.1))) +
              ENNReal.ofReal (vecNormSq (kernelMean χ L
                  (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) y -
                ∑' z, ψ z • (cellMoment (E.pairCurrent U u₁ u₂ x z) - b.2)))) ∂E.law ≤
          lossFactor K U C δ *
            ENNReal.ofReal (U * (meanForm T Km b.1 b.2 / √U) / l ^ 2) := by
  obtain ⟨C₀, δ₁, cw, hδ₁, D⟩ := WalkEnv.exists_hasDecay_of_limitVoltage hlim d hd s
  intro ρ hρ r δ hr hδ
  obtain ⟨C, hC, H⟩ := WalkEnv.cellSamples d s (1 / 4) C₀ δ₁ cw (le_trans (by norm_num) hd)
    (by norm_num) hδ₁ ρ hρ r δ hr hδ
  refine ⟨C, hC, ?_⟩
  intro n S _ _ E K U hK hU hE hm T Km hM b u₁ u₂ hu L l χ y hL hl hrad hχ z' ψ
  obtain ⟨T₀, hdec⟩ := D n S E K U hK hU hE hm
  exact H n S E K U T₀ hK hU hE T Km hM hdec b u₁ u₂ hu L l χ y hL hl hrad hχ z'

end HDHC
