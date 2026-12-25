module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Sums of norms for maps of finite rank

Node E38, parts a and b.
-/

@[expose] public section



namespace HDHC

/-- E38(a), (b). For a linear map of rank at most `r` from `ℓ^∞` to a Hilbert space the norms of
the images of the unit vectors have a sum at most `r` times the norm. For a subspace of codimension
`r` of `ℓ^∞` there is a linear map `B` of rank at most `r` and norm at most `r` so that `φ - B φ`
is in the subspace. -/
def RankBound.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : (ι → ℝ) →ₗ[ℝ] E) (r : ℕ)
      (M : ℝ), Module.finrank ℝ (LinearMap.range T) ≤ r →
      (∀ φ : ι → ℝ, (∀ i, |φ i| ≤ 1) → ‖T φ‖ ≤ M) → ∑ i, ‖T (Pi.single i 1)‖ ≤ r * M) ∧
    ∀ (𝒴 : Submodule ℝ (ι → ℝ)) (r : ℕ), Module.finrank ℝ ((ι → ℝ) ⧸ 𝒴) ≤ r →
      ∃ B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), Module.finrank ℝ (LinearMap.range B) ≤ r ∧
        (∀ φ, φ - B φ ∈ 𝒴) ∧ ∀ φ : ι → ℝ, (∀ i, |φ i| ≤ 1) → ∀ i, |B φ i| ≤ r

end HDHC
