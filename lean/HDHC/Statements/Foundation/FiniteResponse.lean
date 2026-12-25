module

public import HDHC.Defs.Foundation

/-!
# `𝔼 A(Q_L)` is finite and positive definite
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- Under (P1)-(P3), `𝔼 A(Q_L)` is finite, symmetric and positive definite for every odd `L`. -/
def FiniteResponse.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (P : Measure (CoeffSpace d)) (E₀ : BlockMat d) (γ K : ℝ) (Ψ : ℝ → ℝ)
    (S : CoeffSpace d → ℝ), SatisfiesP123 P E₀ γ K Ψ S →
      ∀ L : ℕ, Odd L → HasFiniteResponse P (centeredCube d L).toSet

end HDHC
