module

public import HDHC.Defs.Three.Trial

/-!
# Local terms and the last pair of a strip, for `e = 1/2`
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC16, (a), (b), (d), for every `d ≥ 3` and every shape with `e = 1/2`: the terms of the strip of
the level `U` without those of the first slope, together with one correction `Y^d` on the cube, cost
at most `(2K)^C U^δ w_U 𝒢_U(b)` per area, `w_U = (2K)^{C_w} U^{β+1/2}`. The number `N` of steps of
the list comes after the loss `δ`, as in `WideStripSlope`; it plays no role in these terms, because
without the first slope only the mean at the length `S_U` of the last level remains.

The proof is that of `StripLocal`, with these changes. There is no second list; the last level is
`U` itself, so `FaceLoads` is used with `Z_max = U` and `l = 6 w_U`, and its number `X` is only
bounded by a loss: `LowerLevelMeans` at the length `S_U`, no gain. C20a (`DifferenceCost`) is not
used. As there, `ξ` need not have compact support; for one cell it is multiplied by a smooth
function that is one near the cell. -/
def WideStripLocal.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β : ℝ) (m₀ : ℕ), 3 ≤ d → 2000 ≤ 𝔟.compare →
    IsThreshold d 𝔟 E₀ → IsShape β (1 / 2) → 2 ≤ m₀ → CompactBound d 𝔟 E₀ β (1 / 2) m₀ →
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, 1 ≤ N₀ ∧
    ∀ (N : ℕ) (c E : ℝ), N₀ ≤ N → 1 ≤ c → E₀ (1 / 2) c ≤ E → ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ (Cw : ℝ) (M : ℕ → ℝ), C₁ ≤ Cw → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      HasChildren 𝔟 (LevelClass.all d) c V K F → (2 * K) ^ C ≤ F.U →
      ∀ G : ℕ → Level d n S, IsLevelList 𝔟 V c N F G →
      ∀ b u₁ u₂, IsMinimizer V F b u₁ u₂ → ∀ (z₀ : Fin d → ℤ) (L : ℕ) (ξ : Vec d → ℝ), 1 ≤ L →
      let w := F.rampWidth β Cw K
      IsWideStrip z₀ L w M ξ →
      let X := listCut F β (1 / 2) E K N G ρ χ ξ b u₁ u₂
      ∃ (y : Sample d S → Contact d n → ℝ) (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
        IsCubeCorrection V z₀ L y h ∧
        HasCost V F z₀ L
          (fun x z a => (X x).stripVolt z a - (X x).slopeVolt z a + cellVolt (y x) z a)
          (fun x z a => (X x).stripCurrent z a - (X x).slopeCurrent z a + h x z a)
          (lossFactor K F.U C δ * ENNReal.ofReal (w * F.form b * (L : ℝ) ^ (d - 1)))

end HDHC
