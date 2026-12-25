module

public import HDHC.Defs.Three.FirstSize

/-!
# The change of a unit test when the layers of a grid are redrawn
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC19c: averaged over the phases `a` of the grid of side `l`, the mean of `|F(x₁) - F(x₂)|` is
`≲_T (√U / l) (e V_r / V_S)^{1/2}`. For each phase the pair `(x₁, x₂)` has any joint law `γ a` for
which both arrays have the law of the environment and agree on the interiors; nothing else on the
joint law is used. In general the arrays differ in infinitely many cells, so the change estimate
(6.7) is used for an infinite set. All data lie in one ball; so `AdjointFar` suffices far away. -/
def LayerChange.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ) (c E M : ℝ),
    IsStandard d 𝔟 E₀ β e m₀ c E M → ∀ (s : WalkConst) (Ce δ : ℝ), 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ)
      (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ t : ℝ) (side : Bool)
      (χ : Vec d → ℝ) (b : BlockVec d),
      IsUnitSetting 𝔟 s β e c E M K (m₀ + d + 2) V F m κ₀ t side χ b →
      let r := F.radius β e E K
      let T := F.timeBound K M
      let W := F.sideEnv V m κ₀ side
      ∀ l : ℕ, 2 ≤ l → (l : ℝ) ≤ T → ∀ x₀ p : Vec d,
        W.slopeEnergy p t ≤ ENNReal.ofReal ((2 * K) ^ Ce * F.slopeSq p) →
        ∀ γ : (Fin d → Fin l) → Measure (Sample d S × Sample d S),
          (∀ a, (γ a).map Prod.fst = V.law ∧ (γ a).map Prod.snd = V.law ∧
            ∀ᵐ x ∂γ a, gridData l (fun i => (a i : ℤ)) x.1 = gridData l (fun i => (a i : ℤ)) x.2) →
          let f := W.observe F.U p t (F.unitTest r χ x₀ b)
          ((l : ℝ≥0∞) ^ d)⁻¹ * ∑ a, ∫⁻ x, ENNReal.ofReal |f x.1 - f x.2| ∂γ a ≤
            lossFactor K T C δ * ENNReal.ofReal
              (√F.U / l * √(F.slopeSq p * (t / (F.U * r ^ 2)) ^ (d / 2 : ℝ)))


end HDHC
