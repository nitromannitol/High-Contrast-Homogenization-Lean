module

public import HDHC.Defs.Cell.RefinedNodes
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Elimination of the nodes
-/

@[expose] public section

open Matrix

namespace HDHC

/-- Let `T` be a network on the disjoint union of `X` and `Y`.
* `Elim(T)` exists, is unique, is a network, and `Elim(Tᵀ) = Elim(T)ᵀ`.
* Maximum principle: if `X` is not empty, every `f` on `X` has an extension with `T fh = 0` on `Y`
  that takes values between the minimum and the maximum of `f`. So `f ≥ 0` gives `fh ≥ 0`, and a
  constant extends as a constant. (On the components of `T` that do not meet `X` the text takes 0;
  here take a value of `f`.)
* For every such extension, `⟨g, T fh⟩ = ⟨g|_X, Elim(T) f⟩`, and `E_T(fh)` is the energy of `f`.
* There is a Borel map that gives `Elim(T)` for every network `T`. -/
def Elimination.Stmt : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y],
    (∀ T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ, IsNetwork T →
      (Nonempty X → ∀ f : X → ℝ, ∃ fh, IsNodeExtension T f fh ∧
        ∀ r r' : ℝ, (∀ x, r ≤ f x ∧ f x ≤ r') → ∀ q, r ≤ fh q ∧ fh q ≤ r') ∧
      (∃! Λ : Matrix X X ℝ, IsElimination T Λ) ∧
      ∀ Λ : Matrix X X ℝ, IsElimination T Λ → IsNetwork Λ ∧ IsElimination Tᵀ Λᵀ ∧
        ∀ (m : ℕ) (f : X → Volt m), (∃ fh, IsNodeExtension T f fh) ∧
          ∀ fh, IsNodeExtension T f fh → energy T fh = energy Λ f ∧
            ∀ g : X ⊕ Y → Volt m, pairing T g fh = pairing Λ (fun x => g (Sum.inl x)) f) ∧
    ∃ elim : Matrix (X ⊕ Y) (X ⊕ Y) ℝ → Matrix X X ℝ, Measurable elim ∧
      ∀ T, IsNetwork T → IsElimination T (elim T)

end HDHC
