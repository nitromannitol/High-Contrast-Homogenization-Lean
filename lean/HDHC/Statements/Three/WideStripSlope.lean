module

public import HDHC.Defs.Three.Trial

/-!
# The terms of the first slope of a strip, for `e = 1/2`

(a) for `i = 0`, (b), (c).
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC16, (c), with the term `I - P_{L_1}` and the face errors of the fields `B_{i,ς}`, for every
`d ≥ 3` and every shape with `e = 1/2`: the terms of the first slope of the strip of the level `U`,
together with one correction `Y^e` on the cube, cost at most `(2K)^C U^δ w_U 𝒢_U(b)` per area. The
order of the constants is that of `WideStripLocal`.

The proof is that of `StripSlope` for the first list, up to `W = U`; the second list is absent, and
neither (9.3) nor a class of levels is needed. The width `R` of `PotentialPrice` is
`w_U / √m_Z^+`, `Z = Z_i`. As `S_Z² m_Z^+ = (2K)^{2E} Z^{2β+1}` exactly for `e = 1/2`, a cell costs
`(U / Z) S_Z² m_Z^+ U^{2 C₂₀ / N} / w_U² ≤ (Z / U)^{2β} U^{2 C₂₀ / N}`. -/
def WideStripSlope.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β : ℝ) (m₀ : ℕ), 3 ≤ d → 2000 ≤ 𝔟.compare →
    IsThreshold d 𝔟 E₀ → IsShape β (1 / 2) → 2 ≤ m₀ → CompactBound d 𝔟 E₀ β (1 / 2) m₀ →
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, 1 ≤ N₀ ∧
    ∀ (N : ℕ) (c E : ℝ), N₀ ≤ N → 1 ≤ c → E₀ (1 / 2) c ≤ E → ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ (Cw : ℝ) (M : ℕ → ℝ), C₁ ≤ Cw → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F → (2 * K) ^ C ≤ F.U →
      ∀ G : ℕ → Level d n S, IsLevelList 𝔟 V c N F G →
      ∀ b u₁ u₂, IsMinimizer V F b u₁ u₂ → ∀ (z₀ : Fin d → ℤ) (L : ℕ) (ξ : Vec d → ℝ), 1 ≤ L →
      let w := F.rampWidth β Cw K
      IsWideStrip z₀ L w M ξ →
      let X := listCut F β (1 / 2) E K N G ρ χ ξ b u₁ u₂
      ∃ (y : Sample d S → Contact d n → ℝ) (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
        IsCubeCorrection V z₀ L y h ∧
        HasCost V F z₀ L
          (fun x z a => (X x).slopeVolt z a + cellVolt (y x) z a)
          (fun x z a => (X x).slopeCurrent z a + h x z a)
          (lossFactor K F.U C δ * ENNReal.ofReal (w * F.form b * (L : ℝ) ^ (d - 1)))

end HDHC
