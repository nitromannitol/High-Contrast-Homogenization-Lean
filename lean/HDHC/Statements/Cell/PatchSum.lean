module

public import HDHC.Defs.Cell.Patch

/-!
# (3.6): the sum over the patches

Equation (3.6) and the bound after it.
-/

@[expose] public section

open Matrix

namespace HDHC

/-- (3.6). Let `v` be a terminal voltage with values in `ℝ^m`, `E_P(v) ≤ 1` and `‖v‖²_ω ≤ A H`; the
paper takes `v = (1, z)`, which satisfies this by (3.3). On each patch `O_i` add new contacts, any
finite partition of the cut with any positive conductances, and let `Λ_i` be the map of the cut
patch, with energy `S_i`. Let `y_i = ψ_i v` on the old terminals and `0` on the new ones. For all
`w_i`, and for both choices `k_i = Λ_i w_i` and `k_i = - Λ_iᵀ w_i`, `Σ_i |⟨y_i, k_i⟩ + ⟨ψ_i Λ v,
w_i⟩| ≤ c H^c r^{-ζ} ((ρ Σ_i S_i(w_i))^{1/2} + (Σ_i ‖w_i‖²_{ω,T_i})^{1/2})`, and `Σ_i S_i(y_i) ≤ c
H^c ρ r^{-2ζ}`. The constant does not depend on `m`, on the number of patches or on the new
contacts. -/
def PatchSum.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ κ A : ℝ, 1 ≤ κ → 1 ≤ A → ∀ N N' : ℕ,
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ (z : Fin d → ℤ) (a : CoeffSpace d),
      HasDescendantBound γ ρ H (unitCell z) a → ∀ n k : ℕ, 1 ≤ n → k ≤ n → ∀ Λ : CellMap d n,
        IsCellRobinMap a.field z Λ → ∀ (ι : Type) [Fintype ι] (ψ : ι → Vec d → ℝ) (O : ι → Box d),
          (∀ i, IsPatchFunction (unitCell z) κ (mesh k) (ψ i)) →
          IsPatchCover (unitCell z) N N' (mesh k) ψ O →
          ∀ (J : ι → Type) [∀ i, Fintype (J i)] (P : ∀ i, J i → Set (Vec d)) (τ : ∀ i, J i → ℝ)
            (Λ' : ∀ i, Matrix (cutTerminals (unitCell z) n (O i) ⊕ J i)
              (cutTerminals (unitCell z) n (O i) ⊕ J i) ℝ),
            (∀ i, (cutContacts (unitCell z) n (O i) (P i) (τ i)).IsValid (O i)) →
            (∀ i, IsRobinMap (O i) (cutContacts (unitCell z) n (O i) (P i) (τ i)) a.field (Λ' i)) →
            ∀ (m : ℕ) (v : Terminal d n → EuclideanSpace ℝ (Fin m)), energy (ρ • Λ) v ≤ 1 →
              areaNormSq v ≤ A * H →
              let y := fun i => cutVoltage (unitCell z) n (O i) (J i) (ψ i) v
              (∀ w : ∀ i, cutTerminals (unitCell z) n (O i) ⊕ J i → EuclideanSpace ℝ (Fin m),
                let old := fun i => ∑ x : cutTerminals (unitCell z) n (O i),
                  ψ i ((unitCell z).position x.1) *
                    inner ℝ (∑ x', Λ x.1 x' • v x') (w i (Sum.inl x))
                let bound := c * H ^ c * mesh k ^ (-((1 + γ) / 2)) *
                  (√(ρ * ∑ i, energy (Λ' i) (w i)) +
                    √(∑ i, ∑ x : cutTerminals (unitCell z) n (O i),
                      contactArea d n * ‖w i (Sum.inl x)‖ ^ 2))
                ∑ i, |pairing (Λ' i) (y i) (w i) + old i| ≤ bound ∧
                  ∑ i, |-pairing (Λ' i)ᵀ (y i) (w i) + old i| ≤ bound) ∧
              ∑ i, energy (Λ' i) (y i) ≤ c * H ^ c * ρ * mesh k ^ (-(1 + γ))

end HDHC
