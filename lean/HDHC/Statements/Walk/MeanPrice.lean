module

public import HDHC.Defs.Walk.Pairs

/-!
# The mean price
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- (6.20): existence and uniqueness of the matrices `T_U`, `K_U`, and the mean price `G_U` of a
load `(p, q)`. The pair `X_U = X_+ + X_-` is built from any solutions `u_±` of slopes `p_±`; it has
the load, its mean price is `G_U`, and it minimizes the mean price among the stationary pairs with
the same load. Here `X_- = (u_-, -√U 𝖠^T u_-)` and `X_U^♯ = X_+ - X_-`. -/
def MeanPrice.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst) (c₀ : ℝ), 1 ≤ d →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasSolutions K U c₀ →
      (∃ T Km, E.IsMeanMatrix U T Km ∧ ∀ T' Km', E.IsMeanMatrix U T' Km' → T' = T ∧ Km' = Km) ∧
      ∀ T Km, E.IsMeanMatrix U T Km → ∀ (p q : Vec d) (u₁ u₂ : Sample d S → Contact d n → ℝ),
        E.IsSolution U (splitSlope T Km p q 1) u₁ →
        E.transpose.IsSolution U (splitSlope T Km p q (-1)) u₂ →
        let h₁ := E.physCurrent U u₁
        let h₂ := E.transpose.physCurrent U u₂
        let G := ENNReal.ofReal (meanForm T Km p q)
        IsStationaryPair E.law p (u₁ + u₂) (h₁ - h₂) ∧
        ∫ x, cellMoment ((h₁ - h₂) x 0) ∂E.law = q ∧
        E.meanPrice U (u₁ + u₂) (h₁ - h₂) = G ∧
        2 * ENNReal.ofReal (√U) * (E.meanEnergy u₁ + E.transpose.meanEnergy u₂) = G ∧
        ∀ u h, IsStationaryPair E.law p u h → ∫ x, cellMoment (h x 0) ∂E.law = q →
          ∫ x, pairPairing (cellVolt (u x) 0) (h x 0) (cellVolt ((u₁ - u₂) x) 0)
              ((h₁ + h₂) x 0) ∂E.law = meanForm T Km p q ∧
          G ≤ E.meanPrice U u h

end HDHC
