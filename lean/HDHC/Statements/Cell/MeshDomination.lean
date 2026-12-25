module

public import HDHC.Defs.Cell.Contacts
public import HDHC.Defs.Cube.Basic

/-!
# Lemma 2.2: the bound uniform in the mesh The first bound does not use (2.1).
-/

@[expose] public section


namespace HDHC

/-- `0 ≤ M_{ε,L}[b] ≤ L^{-d} Σ_C A(C)[b] + 2 d² ε |b|²`: use in each cell the minimizer of (1.1).
The last term is the energy of the contacts for the terminal data `p · x`, `ω_x q · n`. If (2.1)
holds in the cells with the constant `ρ` and the weights `H_C ≥ 1`, then `M_{ε,L}[b] ≤ 3 d² ρ |b|²
L^{-d} Σ_C H_C`. Here the cube has any corner and any integer side. -/
def MeshDomination.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (a : CoeffSpace d) (o : Fin d → ℤ) (L : ℕ), 0 < L →
    ∀ (n : ℕ) (Λ : (Fin d → ℤ) → CellMap d n), (∀ z, IsCellRobinMap a.field z (Λ z)) →
      ∀ b : BlockVec d,
        0 ≤ cubePrice Λ (cubeCells o L) b ∧
        cubePrice Λ (cubeCells o L) b ≤
          ((L : ℝ) ^ d)⁻¹ * ∑ z ∈ cubeCells o L, responseForm (unitCell z).toSet a.field b +
            2 * d ^ 2 * mesh n * (vecNormSq b.1 + vecNormSq b.2) ∧
        ∀ (γ ρ : ℝ) (H : (Fin d → ℤ) → ℝ), 1 ≤ ρ → (∀ z, 1 ≤ H z) →
          (∀ z ∈ cubeCells o L, HasDescendantBound γ ρ (H z) (unitCell z) a) →
            cubePrice Λ (cubeCells o L) b ≤
              3 * d ^ 2 * ρ * (vecNormSq b.1 + vecNormSq b.2) *
                (((L : ℝ) ^ d)⁻¹ * ∑ z ∈ cubeCells o L, H z)

end HDHC
