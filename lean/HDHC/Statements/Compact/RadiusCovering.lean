module

public import HDHC.Defs.Compact.Minimum

/-!
# Change of the radius

Used. -/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- C1b: a cutoff at a large radius is covered by cutoffs at a small radius, chosen before the
sample, and a cutoff at a small radius is one at a large radius after division by `σ^m`. Both parts
hold for every sample of networks. The centers are different points of the lattice `x₀ + ϱ r A_U
ℤ^d`, `ϱ = 1 / (4 √d)`; `MomentAmplification` needs this to divide them into a bounded number of
classes of distant patches. -/
def RadiusCovering.Stmt : Prop :=
  ∀ d m : ℕ, 1 ≤ d → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) (F : Level d n S) (r Γ : ℝ) (x₀ : Vec d) (θ : Vec d → ℝ),
      1 ≤ F.U → 0 < r → HasRadiusGE (r • F.A) 1 → 1 ≤ Γ →
      (∀ s : ℝ, 1 ≤ s → IsCutoff ((s * r) • F.A) x₀ m θ →
        ∃ (N : ℕ) (k : Fin N → Fin d → ℤ) (θs : Fin N → Vec d → ℝ), Function.Injective k ∧
          let xs : Fin N → Vec d := fun i =>
            x₀ + ((4 * √d)⁻¹ * r) • (F.A *ᵥ intVec (k i))
          (N : ℝ) ≤ C * s ^ d ∧
          (∀ i, IsCutoff (r • F.A) (xs i) m (θs i)) ∧
          ∀ x : Sample d S, (∀ z, IsNetwork (F.net (x z)) ∧ IsIrreducible (F.net (x z))) →
            ∀ b, localMin F x (s * r) x₀ θ b (Γ + 2) ≤
              ENNReal.ofReal (C * (Γ + 1) ^ d * (s ^ d)⁻¹) *
                ∑ i, localMin F x r (xs i) (θs i) b Γ) ∧
      ∀ σ : ℝ, 1 ≤ σ → IsCutoff ((r / σ) • F.A) x₀ m θ →
        IsCutoff (r • F.A) x₀ m (fun x => (σ ^ m)⁻¹ * θ x) ∧
        ∀ x : Sample d S, (∀ z, IsNetwork (F.net (x z)) ∧ IsIrreducible (F.net (x z))) →
          ∀ b, localMin F x (r / σ) x₀ θ b (σ * Γ) ≤
            ENNReal.ofReal (σ ^ (2 * m + d + 2)) *
              localMin F x r x₀ (fun x => (σ ^ m)⁻¹ * θ x) b Γ

end HDHC
