module

public import HDHC.Defs.Network.Reduction

/-!
# Separation for finitely many linear conditions on finitely many networks

The change of contrast P4.1(iii) has one unknown network, Proposition 4.1(i)-(ii) has several.
-/

@[expose] public section

open Matrix

namespace HDHC

/-- Let `T = (T_k)` be a finite family of unknown networks, on finite sets `X_k` that may differ.
Finitely many conditions `0 ≤ L_i(T) + b_i`, linear in the whole family, either hold for some family
of networks, or there are multipliers `s_i ≥ 0` with `Σ s_i b_i < 0` and `Σ s_i L_i ≤ 0` on every
family that has the network of a permutation at one place `k` and zero at the others.

This is Farkas' lemma in `ℝ^ι` for the point `-b` and the generators `(L_i(permutation at k))_i` and
`- e_i`. The lemma for finitely many generators has a short algebraic proof by induction on their
number, without topology. The nearest theorem of Mathlib,
`ProperCone.hyperplane_separation_point`, needs a closed cone, and Mathlib does not contain that a
finitely generated cone is closed. -/
def NetworkSeparation.Stmt : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (X : κ → Type) [∀ k, Fintype (X k)]
    [∀ k, DecidableEq (X k)] (ι : Type) [Fintype ι]
    (L : ι → (∀ k, Matrix (X k) (X k) ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ),
    (∃ T : ∀ k, Matrix (X k) (X k) ℝ, (∀ k, IsNetwork (T k)) ∧ ∀ i, 0 ≤ L i T + b i) ∨
    ∃ s : ι → ℝ, (∀ i, 0 ≤ s i) ∧ ∑ i, s i * b i < 0 ∧
      ∀ (k : κ) (σ : Equiv.Perm (X k)), ∑ i, s i * L i (Pi.single k (permNetwork σ)) ≤ 0

end HDHC
