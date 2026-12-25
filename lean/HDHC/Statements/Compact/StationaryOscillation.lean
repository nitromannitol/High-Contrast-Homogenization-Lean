module

public import HDHC.Defs.Compact.Oscillation

/-!
# Oscillation of stationary solutions
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC

/-- C16a, for the walk and the reversed walk. The function `v - p · x` is stationary; for a
stationary `v` take `p = 0`. The second bound has the form of (OSC) in the iteration. -/
def StationaryOscillation.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ),
    3 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ →
    CompactBound d 𝔟 E₀ β e m₀ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E →
    ∀ (s : WalkConst) (N : ℕ) (A M δ : ℝ), 0 ≤ A → 0 ≤ M → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → ∀ (F W : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ t : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → IsLevel V c W → IsChainBelow V 𝔟.compare c N F W →
      F.U ≤ t → (2 * K) ^ (-A) * (F.U * W.radius β e E K ^ 2) ≤ t →
      ∀ 𝓦 ∈ ({F.walkEnv V m κ₀, (F.walkEnv V m κ₀).transpose} : Set (WalkEnv d n S)),
      ∀ (v f : Sample d S → Contact d n → ℝ) (p : Vec d) (𝓔 : ℝ≥0∞),
        (∀ y, Measurable fun x => v x y) → (∀ y, Measurable fun x => f x y) →
        IsStationaryFun V.law (fun x y => v x y - vecDot p y.point) → IsStationaryFun V.law f →
        (∀ᵐ x ∂V.law, ∀ y, (globalNet (𝓦.field x)).op (v x) y = m x y * f x y) →
        𝓦.meanEnergy v + ENNReal.ofReal t * 𝓦.meanSq f ≤ 𝓔 →
        lqNorm 2 (fun x => ENNReal.ofReal (cellE (𝓦.field x) 0 (v x))) V.law +
            ENNReal.ofReal t * lqNorm 2 (fun x => ENNReal.ofReal
              (faceSum 0 fun y => m x y * f x y ^ 2)) V.law ≤
          ENNReal.ofReal ((2 * K * t) ^ M) * 𝓔 →
        ∀ r : ℝ, W.radius β e E K ≤ r → r ≤ (2 * K * t) ^ M →
        ∀ z : Fin d → ℤ, intVec z ∈ ellipsoid 0 (r • W.A) →
          let b : Sample d S → (Fin d → ℤ) → ℝ := fun x z' => areaMean (cellVolt (v x) z')
          let bound := lossFactor K t C δ * ENNReal.ofReal (F.U * r ^ 2) * 𝓔
          ∫⁻ x, ENNReal.ofReal ((b x z - b x 0 - vecDot p (intVec z)) ^ 2) ∂V.law ≤ bound ∧
          ∫⁻ x, ENNReal.ofReal (faceSum z fun y =>
            m x y * (v x y - vecDot p (intVec z) - b x 0) ^ 2) ∂V.law ≤ bound

end HDHC
