module

public import HDHC.Defs.Network.Class

/-!
# Minimizers of a perturbed convex function
-/

@[expose] public section

open Matrix

namespace HDHC

/-- Let `𝓗 - |·|²/2` be convex and let `Ψ(y, ·)` have the gradient `g(y, ·)`, with Lipschitz
constant `1/4`. The function `𝓗(u) + a · u + Ψ(y, u)` has a unique minimizer `u(y, a)`. It is
2-Lipschitz in `a`, it is the gradient in `a` of the minimum value `φ(y, a)`, its dependence on `y`
is controlled by the change of `g` at the old minimizer, and it is `v` if `-(a + g(y, v))` is a
subgradient of `𝓗` at `v`. The set `Y` of parameters has no structure. -/
def PerturbedMinimizer.Stmt : Prop :=
  ∀ (m : ℕ) (H : Volt m → ℝ), ConvexOn ℝ Set.univ (fun u => H u - ‖u‖ ^ 2 / 2) →
    ∀ (Y : Type) (Ψ : Y → Volt m → ℝ) (g : Y → Volt m → Volt m),
      (∀ y a, HasGradientAt (Ψ y) (g y a) a) →
      (∀ y a b, ‖g y a - g y b‖ ≤ 1 / 4 * ‖a - b‖) →
      ∃ (u : Y → Volt m → Volt m) (φ : Y → Volt m → ℝ),
        (∀ y a, φ y a = H (u y a) + inner ℝ a (u y a) + Ψ y (u y a)) ∧
        (∀ y a w, w ≠ u y a → φ y a < H w + inner ℝ a w + Ψ y w) ∧
        (∀ y a b, ‖u y a - u y b‖ ≤ 2 * ‖a - b‖) ∧
        (∀ y a, HasGradientAt (φ y) (u y a) a) ∧
        (∀ x y a, ‖u x a - u y a‖ ≤ 2 * ‖g x (u y a) - g y (u y a)‖) ∧
        ∀ y a v, (∀ w, H v - inner ℝ (a + g y v) (w - v) ≤ H w) → u y a = v

end HDHC
