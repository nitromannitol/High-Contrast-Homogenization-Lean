module

public import HDHC.Defs.Cell.Patch

/-!
# (3.2): the Poincaré inequality with the coarse constant
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- (3.2), squared. Let `O` be a box made of at most `N` descendants of side `r` of a unit cell
with (2.1), and `(∇u, j)` a compatible pair on `O`. For `m` the mean of `u` on `O`, or the mean of
its trace `g` on a part of `∂O` with area at least `r^{d-1} / N`, `∫_O (u - m)² + r ∫_{∂O} (g - m)²
≤ c ρ H r^{2-γ} ∫_O |(∇u, j)|²_𝓜`. -/
def BoxPoincare.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ N : ℕ, 1 ≤ N → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ (z : Fin d → ℤ) (a : CoeffSpace d),
      HasDescendantBound γ ρ H (unitCell z) a →
        ∀ (k : ℕ) (O : Box d), O.IsNondegenerate → IsCellUnion (unitCell z) (mesh k) N O →
          ∀ (u : H1Function O.toSet) (g : Vec d → ℝ) (j : Vec d → Vec d), IsTrace O u g →
            IsCompatiblePair O.toSet (fun x => (u.grad x, j x)) → ∀ m : ℝ,
              (m = volumeAverage O.toSet u.toFun ∨
                ∃ T ⊆ O.boundary, MeasurableSet T ∧ mesh k ^ (d - 1) / N ≤ O.surface.real T ∧
                  m = (O.surface.real T)⁻¹ * ∫ y in T, g y ∂O.surface) →
                (∫ x in O.toSet, (u.toFun x - m) ^ 2) + mesh k * ∫ y, (g y - m) ^ 2 ∂O.surface ≤
                  c * ρ * H * mesh k ^ (2 - γ) *
                    ∫ x in O.toSet, pairEnergy (a.field x) (u.grad x, j x)

end HDHC
