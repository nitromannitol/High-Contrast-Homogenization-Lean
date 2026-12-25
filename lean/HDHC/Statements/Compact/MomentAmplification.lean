module

public import HDHC.Defs.Compact.Minimum

/-!
# From the first moment to all moments
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- C13a: independence on distant patches. If at the radius `r U^{-b₀}` the minimum has a bounded
first moment and all moments are at most `U^ξ`, `ξ < d b₀`, up to losses, then at the radius `r` all
moments are bounded up to losses. The loss profiles of the two hypotheses are given before `K`. The
normalization `𝒢_U(b) = 1` is replaced by the factor `𝒢_U(b)`, which is the same by homogeneity. -/
def MomentAmplification.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (c b₀ ξ G : ℝ) (m : ℕ) (prof₁ : ℝ → ℝ) (prof₂ : ℝ → ℝ → ℝ),
    1 ≤ d → 1 ≤ c → 0 < b₀ → 0 ≤ ξ → ξ < d * b₀ → 0 ≤ G →
    ∀ q δ : ℝ, 1 ≤ q → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      ∀ r : ℝ, 0 < r → HasRadiusGE ((r * F.U ^ (-b₀)) • F.A) 1 →
      (∀ δ' : ℝ, 0 < δ' → ∀ (x₀ : Vec d) (θ : Vec d → ℝ) (b : BlockVec d),
        IsCutoff ((r * F.U ^ (-b₀)) • F.A) x₀ m θ →
        ∫⁻ x, localMin F x (r * F.U ^ (-b₀)) x₀ θ b ((2 * K) ^ G) ∂V.law ≤
          lossFactor K F.U (prof₁ δ') δ' * ENNReal.ofReal (F.form b)) →
      (∀ q' δ' : ℝ, 1 ≤ q' → 0 < δ' → ∀ (x₀ : Vec d) (θ : Vec d → ℝ) (b : BlockVec d),
        IsCutoff ((r * F.U ^ (-b₀)) • F.A) x₀ m θ →
        lqNorm q' (fun x => localMin F x (r * F.U ^ (-b₀)) x₀ θ b ((2 * K) ^ G)) V.law ≤
          lossFactor K F.U (prof₂ q' δ') δ' * ENNReal.ofReal (F.U ^ ξ * F.form b)) →
      ∀ (x₀ : Vec d) (θ : Vec d → ℝ) (b : BlockVec d), IsCutoff (r • F.A) x₀ m θ →
        lqNorm q (fun x => localMin F x r x₀ θ b ((2 * K) ^ G + 2)) V.law ≤
          lossFactor K F.U C δ * ENNReal.ofReal (F.form b)

end HDHC
