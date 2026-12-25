module

public import HDHC.Defs.Cell.Contacts

/-!
# The energy of the Robin map

For every contact system.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

/-- For the Robin map `Λ` and any forward extension `u` of `f`, with trace `g`:
`Λ f(x) = σ_x ∫_{patch x} (f(x) - g)`, and
`S(f) = ∫_O ∇u · 𝐚 ∇u + Σ_x σ_x ∫_{patch x} |f(x) - g|² ≤ Σ_x σ_x |patch x| f(x)²`.
Here `∇u · 𝐚 ∇u = ∇u · s ∇u`. For a unit cell the last sum is `ε⁻¹ ‖f‖²_ω`. -/
def RobinEnergy.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (O : Box d), O.IsNondegenerate → ∀ a : CoeffField d,
    IsEllipticOn O.toSet a → ∀ (X : Type) [Fintype X] (𝒦 : ContactSystem d X), 𝒦.IsValid O →
      ∀ Λ : Matrix X X ℝ, IsRobinMap O 𝒦 a Λ →
        ∀ (f : X → ℝ) (u : H1Function O.toSet) (g : Vec d → ℝ), IsForwardExtension O 𝒦 a f u g →
          (∀ x, (Λ *ᵥ f) x = 𝒦.cond x * ∫ y in 𝒦.patch x, (f x - g y) ∂O.surface) ∧
          energy Λ f = (∫ y in O.toSet, vecDot (u.grad y) (matVecMul (a y) (u.grad y))) +
            ∑ x, 𝒦.cond x * ∫ y in 𝒦.patch x, (f x - g y) ^ 2 ∂O.surface ∧
          energy Λ f ≤ ∑ x, 𝒦.cond x * O.surface.real (𝒦.patch x) * f x ^ 2

end HDHC
