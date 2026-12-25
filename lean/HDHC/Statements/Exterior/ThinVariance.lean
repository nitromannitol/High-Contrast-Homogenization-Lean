module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Defs.Exterior.NodalClass
public import HDHC.Defs.Walk.Variance

/-!
# Proposition 9.1
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- **Proposition 9.1.** Let `d = 4`, `Λ_U` in the class `𝔑₄`, `m_U^+ > U^{1-θ₀}` and `m_U^{(2)} <
U^κ`. For the mass with all assignments, `W = U^{1-η₉}`, `S_W ≤ l ≤ 2 U^{1/2+s₀}`, `U^{2+α} ≤ t ≤ 2
U^{2+α}`, a slope with `|A_U p|² ≤ U`, a load `b₁` of price at most one at the level `W` and the
weight `ψ` of a kernel at the matrix `l A_W`, the variance of the observation `F_b` is at most
`(2K)^C U^{-1/200}`. This is for both orientations; for the reversed walk, `σ = -1`, the price of
the load is that of `(b₁.1, -b₁.2)`, as in C18. The scales `a₀`, `b` of the nodes and all class
constants come before `C`. -/
def ThinVariance.Stmt : Prop :=
  ∀ (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (m₀ : ℕ), 2000 ≤ 𝔟.compare → IsThreshold 4 𝔟 E₀ →
    2 ≤ m₀ → CompactBound 4 𝔟 E₀ Exterior.bet (1 / 4) m₀ →
    ∀ (γ : ℝ) (a₀ b : ℕ) (c₄ : ℝ), 0 ≤ γ → γ < 1 → IsNodeScales 4 γ a₀ b → 1 ≤ c₄ →
    ∀ (c c₁ E : ℝ) (s : WalkConst), 1 ≤ c → 1 ≤ c₁ → E₀ (1 / 4) c ≤ E → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv 4 S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F W G : Level 4 n S) (m : Sample 4 S → Contact 4 n → ℝ) (κ₀ : ℝ),
      IsPairLevel 𝔟 s K c c₁ V F G m κ₀ → IsLevel V c W → IsReduction V 𝔟.compare W F →
      W.U = F.U ^ (1 - Exterior.eta) → LevelClass.thin 4 γ b c₄ n S V K F →
      F.U ^ (1 - Exterior.the) < opNorm F.M →
      ∀ (l : ℝ) (χ : Vec 4 → ℝ) (y : Vec 4) (t : ℝ), IsKernel (m₀ + 6) χ →
        W.radius Exterior.bet (1 / 4) E K ≤ l → l ≤ 2 * F.U ^ (1 / 2 + Exterior.sig) →
        F.U ^ (2 + Exterior.alp) ≤ t → t ≤ 2 * F.U ^ (2 + Exterior.alp) →
        ∀ σ ∈ ({1, -1} : Set ℝ), ∀ b₁ : BlockVec 4, W.form (b₁.1, σ • b₁.2) ≤ 1 →
        ∀ p : Vec 4, vecNormSq (F.A *ᵥ p) ≤ F.U →
          let 𝓦 := if σ = 1 then F.walkEnv V m κ₀ else (F.walkEnv V m κ₀).transpose
          ProbabilityTheory.evariance
              (𝓦.observe F.U p t (testFlux (sampleWeight χ (l • W.A) y) b₁)) V.law ≤
            ENNReal.ofReal ((2 * K) ^ C * F.U ^ (-(1 / 200) : ℝ))

end HDHC
