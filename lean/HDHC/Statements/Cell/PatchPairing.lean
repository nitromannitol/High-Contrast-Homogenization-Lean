module

public import HDHC.Defs.Cell.Patch

/-!
# (3.5): the pairing on one patch
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- (3.5). On a patch `O` take two pairs `(∇V, j)`, `(∇W, m)`, with traces `g`, `e`, divergence-free
currents with normal traces `b`, `q` on `Σ = ∂O ∩ ∂Q`, terminal voltages `v`, `w` and the currents
`∫ b`, `∫ q` through the squares. If `ψ` vanishes on `∂O ∖ ∂Q`, then
`|⟨ψ v, ∫ q⟩ + ⟨ψ ∫ b, w⟩| ≤ c H^c r^{-ζ} (ρ ‖X‖ ‖Y‖ + √ρ (‖v‖_{ω,T} ‖Y‖ + ‖w‖_{ω,T} ‖X‖))`,
`ζ = (1 + γ) / 2`. The energies contain the contacts on `Σ`. -/
def PatchPairing.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ κ : ℝ, 1 ≤ κ → ∀ N : ℕ, ∃ c : ℝ, 1 ≤ c ∧
    ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ (z : Fin d → ℤ) (a : CoeffSpace d),
      HasDescendantBound γ ρ H (unitCell z) a → ∀ n k : ℕ, 1 ≤ n → k ≤ n →
        ∀ O : Box d, O.IsNondegenerate → IsCellUnion (unitCell z) (mesh k) N O →
          ∀ ψ : Vec d → ℝ, IsPatchFunction (unitCell z) κ (mesh k) ψ →
            (∀ x ∈ O.boundary \ (unitCell z).toBox.boundary, ψ x = 0) →
              ∀ (V W : H1Function O.toSet) (g e : Vec d → ℝ) (j m : Vec d → Vec d)
                (b q : Vec d → ℝ) (v w : cutTerminals (unitCell z) n O → ℝ),
                IsTrace O V g → IsTrace O W e →
                IsNormalTraceOff O (O.boundary \ (unitCell z).toBox.boundary) j b →
                IsNormalTraceOff O (O.boundary \ (unitCell z).toBox.boundary) m q →
                let X := contactEnergy O (oldContacts (unitCell z) n O) a.field
                  (fun x => (V.grad x, j x)) v g b
                let Y := contactEnergy O (oldContacts (unitCell z) n O) a.field
                  (fun x => (W.grad x, m x)) w e q
                |∑ x, ψ ((unitCell z).position x.1) *
                    (v x * ∫ y in (unitCell z).square x.1, q y ∂O.surface +
                      (∫ y in (unitCell z).square x.1, b y ∂O.surface) * w x)| ≤
                  c * H ^ c * mesh k ^ (-((1 + γ) / 2)) * (ρ * (√X * √Y) + √ρ *
                    (√(∑ x, contactArea d n * v x ^ 2) * √Y +
                      √(∑ x, contactArea d n * w x ^ 2) * √X))

end HDHC
