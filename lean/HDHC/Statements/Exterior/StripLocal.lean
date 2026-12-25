module

public import HDHC.Defs.Exterior.Trial

/-!
# Local terms and the last pair of a strip
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E28: the terms of the strip of the level `U` without those of the first slope, that is, the
items (a)-(d) of the node, together with one correction `Y^d` on the cube cost at most `(2K)^C U^δ
w_U 𝒢_U(b)` per area. The number `N₁` of steps of the first list is at least a number `N₀` that
depends on `d` and `m₀` (and on the bumps) only; the exponent `C_w` of the width `w_U = (2K)^{C_w}
U^{1-η₉/8}` comes after the class and before the loss. The load is arbitrary. -/
def StripLocal.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (m₀ : ℕ), 4 ≤ d → 2000 ≤ 𝔟.compare →
    IsThreshold d 𝔟 E₀ → 2 ≤ m₀ → CompactBound d 𝔟 E₀ Exterior.bet (1 / 4) m₀ →
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N₁ : ℕ) (c E : ℝ), N₀ ≤ N₁ →
    1 ≤ c → E₀ (1 / 4) c ≤ E → ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (Cw : ℝ) (M : ℕ → ℝ) (δ : ℝ), C₁ ≤ Cw →
    0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      HasChildren 𝔟 (LevelClass.all d) c V K F → (2 * K) ^ C ≤ F.U →
      ∀ (G : ℕ → Level d n S) (i₀ : ℕ), IsStripChain 𝔟 V c E K N₁ F G i₀ →
      ∀ b u₁ u₂, IsMinimizer V F b u₁ u₂ → ∀ (z₀ : Fin d → ℤ) (L : ℕ) (ξ : Vec d → ℝ), 1 ≤ L →
      let w := (2 * K) ^ Cw * F.U ^ (1 - Exterior.eta / 8)
      IsStrip z₀ L w M ξ →
      let X := stripCut F ρ χ ξ b u₁ u₂ E K N₁ G i₀
      ∃ (y : Sample d S → Contact d n → ℝ) (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
        IsCubeCorrection V z₀ L y h ∧
        HasCost V F z₀ L
          (fun x z a => (X x).stripVolt z a - (X x).slopeVolt z a + cellVolt (y x) z a)
          (fun x z a => (X x).stripCurrent z a - (X x).slopeCurrent z a + h x z a)
          (lossFactor K F.U C δ * ENNReal.ofReal (w * F.form b * (L : ℝ) ^ (d - 1)))

end HDHC
