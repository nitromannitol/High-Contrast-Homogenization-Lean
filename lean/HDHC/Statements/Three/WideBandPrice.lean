module

public import HDHC.Defs.Three.Trial

/-!
# Returning the last mean at the lengths below a power of `2KU`, for `e = 1/2`

The bands `n < n₀`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC16, (f), (g), for the top level `F`, every `d ≥ 3` and every shape with `e = 1/2`: for
`S_U ≤ l ≤ (2KU)^M` the band of the length `l` with the multiplier `r - 1`, where `r` is a ramp of
width `w_U l / S_U`, costs together with one correction on the cube at most `(2K)^C U^δ w_U 𝒢_U(b)`
per area. The means are over `l A_U`, and the skew matrix is `K_U`. The exponent `C_w` comes after
the class and before `M` and the loss.

The proof is that of `BandPrice`, with `LongWaves` for `M + 1` at the lengths `l`, `2l` in place of
`LastFields`: the second moments are smaller by the factor `S_U / l`. So `FaceLoads` holds with
`X ≲ S_U / l`, `Z_max = U`, and costs `(U^{β+1/2} + w_U l / S_U) S_U / l ≤ 2 w_U`; the factor
`S_U / l` compensates the width. The sampling errors cost `U (S_U / l) l^{-2}` per cell. -/
def WideBandPrice.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β : ℝ) (m₀ : ℕ), 3 ≤ d → 2000 ≤ 𝔟.compare →
    IsThreshold d 𝔟 E₀ → IsShape β (1 / 2) → 2 ≤ m₀ → CompactBound d 𝔟 E₀ β (1 / 2) m₀ →
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∀ c E : ℝ, 1 ≤ c → E₀ (1 / 2) c ≤ E →
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (Cw M δ : ℝ) (M' : ℕ → ℝ), C₁ ≤ Cw → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      HasChildren 𝔟 (LevelClass.all d) c V K F → (2 * K) ^ C ≤ F.U →
      ∀ b u₁ u₂, IsMinimizer V F b u₁ u₂ →
      ∀ (z₀ : Fin d → ℤ) (L : ℕ) (l : ℝ) (r : Vec d → ℝ), 1 ≤ L →
        F.radius β (1 / 2) E K ≤ l → l ≤ (2 * K * F.U) ^ M →
        IsRamp z₀ L (F.rampWidth β Cw K * (l / F.radius β (1 / 2) E K)) M' r →
        ∃ (y : Sample d S → Contact d n → ℝ) (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
          IsCubeCorrection V z₀ L y h ∧
          HasCost V F z₀ L
            (fun x z a => cellVolt (bandVolt (fun y' => r y' - 1)
              (minBandPot χ F.A l b u₁ u₂ x)) z a + cellVolt (y x) z a)
            (fun x z a => bandCurrent (fun y' => r y' - 1)
              (minBandTensor F ρ χ F.A l F.Km b u₁ u₂ x) z a + h x z a)
            (lossFactor K F.U C δ * ENNReal.ofReal
              (F.rampWidth β Cw K * F.form b * (L : ℝ) ^ (d - 1)))

end HDHC
