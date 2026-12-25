module

public import HDHC.Defs.Exterior.Trial

/-!
# Returning the last mean, prices
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E30b for the top level `F`: for `S_U U^{s₀/2} ≤ l ≤ U^M`, the band of the length `l` with the
multiplier `r - 1`, where `r` is a ramp of width `(2K)^{C_l} l √m_U^+`, costs together with one
correction on the cube at most `(2K)^C U^δ U^{1-s₀/4} 𝒢_U(b)` per area. The skew matrix is `K_U`.
The exponent `C_l` comes after the class and before `M` and the loss. -/
def BandPrice.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (m₀ : ℕ), 4 ≤ d → 2000 ≤ 𝔟.compare →
    IsThreshold d 𝔟 E₀ → 2 ≤ m₀ → CompactBound d 𝔟 E₀ Exterior.bet (1 / 4) m₀ →
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∀ c E : ℝ, 1 ≤ c → E₀ (1 / 4) c ≤ E →
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (Cl M δ : ℝ) (M' : ℕ → ℝ), C₁ ≤ Cl → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      HasChildren 𝔟 (LevelClass.all d) c V K F → (2 * K) ^ C ≤ F.U →
      ∀ W : Level d n S, IsLevel V c W → IsReduction V 𝔟.compare W F →
      W.U = F.U ^ (1 - Exterior.eta) → ∀ b u₁ u₂, IsMinimizer V F b u₁ u₂ →
      ∀ (z₀ : Fin d → ℤ) (L : ℕ) (l : ℝ) (r : Vec d → ℝ), 1 ≤ L →
        F.radius Exterior.bet (1 / 4) E K * F.U ^ (Exterior.sig / 2) ≤ l → l ≤ F.U ^ M →
        IsRamp z₀ L ((2 * K) ^ Cl * l * √(opNorm F.M)) M' r →
        ∃ (y : Sample d S → Contact d n → ℝ) (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
          IsCubeCorrection V z₀ L y h ∧
          HasCost V F z₀ L
            (fun x z a => cellVolt (bandVolt (fun y' => r y' - 1)
              (minBandPot χ W.A l b u₁ u₂ x)) z a + cellVolt (y x) z a)
            (fun x z a => bandCurrent (fun y' => r y' - 1)
              (minBandTensor F ρ χ W.A l F.Km b u₁ u₂ x) z a + h x z a)
            (lossFactor K F.U C δ * ENNReal.ofReal
              (F.U ^ (1 - Exterior.sig / 4) * F.form b * (L : ℝ) ^ (d - 1)))

end HDHC
