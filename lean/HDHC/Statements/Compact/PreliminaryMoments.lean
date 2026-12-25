module

public import HDHC.Defs.Compact.Minimum

/-!
# All moments at a smaller radius, with a power
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- C23a, bound (A2): at the radius `S_U U^{-β ξ}` all moments are at most `U^ξ`, up to losses. It
uses C3a at the level `Z = U^{1-ξ}`, for which `S_Z ≤ C_K S_U U^{-β ξ}` and `𝒢_Z ≤ C_K U^ξ 𝒢_U`; so
the class constant is that of chains of depth one. -/
def PreliminaryMoments.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (cN : ℝ → ℕ → ℝ) (β e ξ : ℝ) (m₀ : ℕ),
    3 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsChainConst d 𝔟 cN → IsShape β e →
    2 ≤ m₀ → 0 < ξ → ξ < 1 → CompactBound d 𝔟 E₀ β e m₀ →
    ∀ c E : ℝ, 1 ≤ c → E₀ e (cN c 1) ≤ E → ∃ G : ℝ, 0 ≤ G ∧
      ∀ q δ : ℝ, 1 ≤ q → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      ∀ (x₀ : Vec d) (θ : Vec d → ℝ) (b : BlockVec d),
        let r := F.radius β e E K * F.U ^ (-(β * ξ))
        IsCutoff (r • F.A) x₀ (m₀ + d + 1) θ →
        lqNorm q (fun x => localMin F x r x₀ θ b ((2 * K) ^ G)) V.law ≤
          lossFactor K F.U C δ * ENNReal.ofReal (F.U ^ ξ * F.form b)

end HDHC
