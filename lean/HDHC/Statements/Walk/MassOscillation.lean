module

public import HDHC.Defs.Walk.Space

/-!
# Oscillation in the mass norm

The mass is an admissible one, and `A` is either orientation. -/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

/-- (5.6): if `𝖠u = m F` on `𝒯_{B⁺}`, `B⁺` the box `[lo, hi]` enlarged by `k` cells, then the
voltage minus its area mean on `𝒯_B` is bounded in the mass norm by the energy and by `F`. -/
def MassOscillation.Stmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ k : ℕ, ∀ (D₀ N : ℕ) (c₁ : ℝ), 1 ≤ c₁ → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
      IsNetworkField U c₁ κ₀ A H → ∀ D : MassData d n N, D.IsAdmissible U c₁ A H →
      ∀ (lo hi : Fin d → ℤ) (B : Finset (Fin d → ℤ)), (∀ i, hi i - lo i ≤ D₀) → B.Nonempty →
        B ⊆ Finset.Icc lo hi →
        let Bp := Finset.Icc (fun i => lo i - k) fun i => hi i + k
        ∀ h : ℝ, (∀ z ∈ Bp, H z ≤ h) → ∀ u F : Contact d n → ℝ,
          (∀ x, x.1 ∈ Bp → (globalNet A).op u x = D.mass x * F x) →
          ∑ z ∈ B, faceSum z (fun x => D.mass x * (u x - boxMean B u) ^ 2) ≤
            c * h ^ c * (U * ∑ z ∈ Bp, cellE A z u +
              ∑ z ∈ Bp, faceSum z fun x => D.mass x * F x ^ 2)

end HDHC
