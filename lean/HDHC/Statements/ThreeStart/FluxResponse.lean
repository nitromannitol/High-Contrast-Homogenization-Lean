module

public import HDHC.Defs.ThreeStart.Basic

/-!
# Flux against effective response on a cube

Part (a) is `PairMassCube.Stmt`.
-/

@[expose] public section

open Matrix

namespace HDHC

/-- T3.7(b), for one sample and every `d`: `|⨍_D F_C(v)|²` on a cube of `s^d` cells with `M ≤ (1 +
ε) G`, for `𝖠v = m f` at the interior terminals. `T`, `K` are any matrices with the sizes `τ`,
`τ²`; for the matrices of `IsMeanMatrix` one may take `τ = (2KU)^c`, by `MeanComparison.Stmt`. The
number `h` bounds the weights near the cube. -/
def FluxResponse.Stmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ k : ℕ, ∀ (N : ℕ) (c₁ : ℝ), 1 ≤ c₁ → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
      IsNetworkField U c₁ κ₀ A H → ∀ D : MassData d n N, D.IsAdmissible U c₁ A H →
      ∀ (T Km : Mat d) (τ : ℝ), T.PosDef → Kmᵀ = -Km → 1 ≤ τ →
      (∀ a : Vec d, a ⬝ᵥ T *ᵥ a ≤ τ * vecNormSq a ∧ vecNormSq (Km *ᵥ a) ≤ τ ^ 2 * vecNormSq a) →
      ∀ (z₀ : Fin d → ℤ) (s : ℕ), 1 ≤ s →
        let Q := cubeCells z₀ s
        ∀ h ε : ℝ, (∀ z ∈ Q, WeightBound H k z h) → 0 ≤ ε → IsGoodCube U ε A T Km Q →
        ∀ v f : Contact d n → ℝ,
          (∀ x, contactCells x ⊆ Q → (globalNet A).op v x = D.mass x * f x) →
          vecNormSq (((s : ℝ) ^ d)⁻¹ • ∑ z ∈ Q, fluxDefect U (T + Km) (A z) (cellVolt v z)) ≤
            c * (τ * U) ^ c * (1 + ε) *
              (ε * (((s : ℝ) ^ d)⁻¹ * ∑ z ∈ Q, cellE A z v) +
                h ^ c * s ^ 2 * (((s : ℝ) ^ d)⁻¹ * ∑ z ∈ Q, faceSum z fun x =>
                  if contactCells x ⊆ Q then D.mass x * f x ^ 2 else 0))

end HDHC
