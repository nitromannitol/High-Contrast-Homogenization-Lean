module

public import HDHC.Defs.Walk.Pairs
public import HDHC.Defs.Cube.Basic

/-!
# The quadratic identity on a cube
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- (6.23): a random admissible pair `(f, h)` at the load `(p, q)` on a cube of `L^d` cells, not
necessarily stationary, against the stationary pair `X_U` of `MeanPrice`. -/
def CubeIdentity.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst) (c₀ : ℝ), 1 ≤ d →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasSolutions K U c₀ →
      ∀ T Km, E.IsMeanMatrix U T Km → ∀ (p q : Vec d) (u₁ u₂ : Sample d S → Contact d n → ℝ),
        E.IsSolution U (splitSlope T Km p q 1) u₁ →
        E.transpose.IsSolution U (splitSlope T Km p q (-1)) u₂ →
        ∀ (z₀ : Fin d → ℤ) (L : ℕ) (f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ), 1 ≤ L →
          (∀ z a, Measurable fun x => f x z a) → (∀ z a, Measurable fun x => h x z a) →
          (∀ᵐ x ∂E.law, IsAdmissiblePair (cubeCells z₀ L) (p, q) (f x) (h x)) →
          let price := fun (f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ) =>
            ∫⁻ x, ∑ z ∈ cubeCells z₀ L,
              ENNReal.ofReal (unitPrice U (E.field x z) (f x z) (h x z)) ∂E.law
          price f h < ∞ →
          price f h = ENNReal.ofReal ((L : ℝ) ^ d * (meanForm T Km p q / √U)) +
            price (fun x z => f x z - cellVolt ((u₁ + u₂) x) z)
              (h - (E.physCurrent U u₁ - E.transpose.physCurrent U u₂))

end HDHC
