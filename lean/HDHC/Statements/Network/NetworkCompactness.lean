module

public import HDHC.Defs.Network.Reduction

/-!
# Compactness for linear conditions on finitely many networks

The change of contrast P4.1(iii) has one unknown network, Proposition 4.1(i)-(ii) has several.
-/

@[expose] public section

open Matrix

namespace HDHC

/-- Let `T = (T_k)` be a finite family of unknown networks, on finite sets `X_k` that may differ.
Any set of conditions `0 ≤ L_i(T) + b_i`, linear in the whole family, holds for some family of
networks if every finite subset does, provided that a finite subset `S₀` bounds the diagonal
entries of all `T_k`. The diagonal bounds the other entries, since `0 ≤ -T_k(x,y) ≤ T_k(x,x)`. -/
def NetworkCompactness.Stmt : Prop :=
  ∀ (κ : Type) [Fintype κ] (X : κ → Type) [∀ k, Fintype (X k)] (ι : Type)
    (L : ι → (∀ k, Matrix (X k) (X k) ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ) (S₀ : Finset ι) (M : ℝ),
    (∀ T : ∀ k, Matrix (X k) (X k) ℝ, (∀ k, IsNetwork (T k)) → (∀ i ∈ S₀, 0 ≤ L i T + b i) →
      ∀ k x, T k x x ≤ M) →
    (∀ S : Finset ι, ∃ T : ∀ k, Matrix (X k) (X k) ℝ,
      (∀ k, IsNetwork (T k)) ∧ ∀ i ∈ S, 0 ≤ L i T + b i) →
      ∃ T : ∀ k, Matrix (X k) (X k) ℝ, (∀ k, IsNetwork (T k)) ∧ ∀ i, 0 ≤ L i T + b i

end HDHC
