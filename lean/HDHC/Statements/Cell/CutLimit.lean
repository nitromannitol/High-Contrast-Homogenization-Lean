module

public import HDHC.Defs.Cell.Patch

/-!
# (3.7): the limit of the cut
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

/-- (3.7). Fix the field, the mesh and a box `O` made of descendants of side `r ≥ ε`. There is a
sequence of cut patches, with maps `Λ_N`, and of matrices `R_N` from the voltages of the cell to
those of the patch, such that every row of `R_N` is a probability vector, `R_N f = f` on the old
terminals, and for every `f`: `Λ_N R_N f → Λ f` on the old terminals, and `S_N(R_N f) → ∫_O ∇F · 𝐚
∇F + ε⁻¹ ∫_Σ |f - F|²` for the forward extension `F` of `f`, with trace `g`. In the paper `R_N f`
is the average of `F` over the new contacts. Only the listed properties are used. -/
def CutLimit.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (z : Fin d → ℤ) (a : CoeffSpace d) (n k N : ℕ), k ≤ n → ∀ Λ : CellMap d n,
    IsCellRobinMap a.field z Λ → ∀ O : Box d, O.IsNondegenerate →
      IsCellUnion (unitCell z) (mesh k) N O →
        ∃ (J : ℕ → ℕ) (P : ∀ s, Fin (J s) → Set (Vec d)) (τ : ∀ s, Fin (J s) → ℝ)
          (Λ' : ∀ s, Matrix (cutTerminals (unitCell z) n O ⊕ Fin (J s))
            (cutTerminals (unitCell z) n O ⊕ Fin (J s)) ℝ)
          (R : ∀ s, Matrix (cutTerminals (unitCell z) n O ⊕ Fin (J s)) (Terminal d n) ℝ),
          (∀ s, (cutContacts (unitCell z) n O (P s) (τ s)).IsValid O ∧
            IsRobinMap O (cutContacts (unitCell z) n O (P s) (τ s)) a.field (Λ' s) ∧
            (∀ ξ x, 0 ≤ R s ξ x) ∧ (∀ ξ, ∑ x, R s ξ x = 1) ∧
            ∀ f x, (R s *ᵥ f) (Sum.inl x) = f x.1) ∧
          ∀ f : Terminal d n → ℝ,
            (∀ x, Filter.Tendsto (fun s => (Λ' s *ᵥ (R s *ᵥ f)) (Sum.inl x)) Filter.atTop
              (nhds ((Λ *ᵥ f) x.1))) ∧
            ∀ (u : H1Function (unitCell z).toSet) (g : Vec d → ℝ),
              IsForwardExtension (unitCell z).toBox ((unitCell z).contacts n (mesh n)⁻¹) a.field
                f u g →
              Filter.Tendsto (fun s => energy (Λ' s) (R s *ᵥ f)) Filter.atTop
                (nhds ((∫ y in O.toSet, vecDot (u.grad y) (matVecMul (a.field y) (u.grad y))) +
                  ∑ x : cutTerminals (unitCell z) n O,
                    (mesh n)⁻¹ * ∫ y in (unitCell z).square x.1, (f x.1 - g y) ^ 2
                      ∂(unitCell z).toBox.surface))

end HDHC
