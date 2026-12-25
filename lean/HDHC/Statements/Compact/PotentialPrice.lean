module

public import HDHC.Defs.Compact.Oscillation

/-!
# Price and slope of the potential terms
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

/-- C21 for any random fields `φ`, `σ` with the bounds of C20 in the coordinates of `r A_Z`, `r ≥
S_Z`: on the first list `r = S_Z`, on the second `r = n`. All bounds are in `L^q` of the squares.
The case `q = 1` is the price and the slope; the case `q = 1 + ζ`, with a polynomial number in place
of `D`, gives the moment hypothesis of `RandomLoads`, if `D` and `R⁻¹` are at least a negative power
of `2KU`. -/
def PotentialPrice.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e c E : ℝ) (h : ℕ), 3 ≤ d → IsThreshold d 𝔟 E₀ →
    IsShape β e → 1 ≤ c → E₀ e c ≤ E → 1 ≤ h → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ W : Level d n S, IsLevel V c W →
      ∀ (q U D Θ R w r : ℝ) (θ : Vec d → ℝ) (φ : Sample d S → Vec d → ℝ)
        (σ : Sample d S → Vec d → Mat d), 1 ≤ q → W.U ≤ U → 0 < D → 0 ≤ Θ → 0 < R → 0 < w →
        W.radius β e E K ≤ r → ContDiff ℝ ∞ θ →
        (∀ y, Measurable fun x => φ x y) → (∀ y i j, Measurable fun x => σ x y i j) →
        (∀ x, ContDiff ℝ ∞ (φ x)) → (∀ x i j, ContDiff ℝ ∞ fun y => σ x y i j) →
        (∀ y ν, vecNormSq ν = 1 → ∀ k ≤ h, ∀ j : Fin k → Fin d,
          lqNorm q (fun x => ENNReal.ofReal (coordDeriv (r • W.A) j (φ x) y ^ 2)) V.law ≤
            ENNReal.ofReal (U * D ^ 2) ∧
          lqNorm q (fun x => ENNReal.ofReal (vecNormSq (coordDeriv (r • W.A) j
              (fun y' => (W.A⁻¹ * σ x y' * W.A⁻¹) *ᵥ ν) y))) V.law ≤
            ENNReal.ofReal (U / W.U * D ^ 2)) →
        (∀ y, ∀ k ≤ h, ∀ j : Fin k → Fin d,
          √(vecNormSq (coordDeriv (W.L β e E K) j (fun y' => W.A *ᵥ vecGrad θ y') y)) ≤ Θ / R ∧
          ∀ i, √(vecNormSq (coordDeriv (W.L β e E K) j (fun y' => W.A *ᵥ hessCol θ i y') y)) ≤
            Θ / (R * w)) →
        let a : Sample d S → Vec d → Vec d := fun x y => φ x y • vecGrad θ y
        let B : Sample d S → Vec d → Vec d := fun x y =>
          φ x y • (W.Km *ᵥ vecGrad θ y) + σ x y *ᵥ vecGrad θ y
        ∀ y, (∀ k ≤ h, ∀ j : Fin k → Fin d,
          lqNorm q (fun x => ENNReal.ofReal
              (W.form (coordDeriv (W.L β e E K) j (fun y' => (a x y', B x y')) y))) V.law ≤
            ENNReal.ofReal ((2 * K) ^ C * (Θ ^ 2 * (U / W.U) * D ^ 2 / R ^ 2))) ∧
          ∀ i, lqNorm q (fun x => ENNReal.ofReal
              (vecNormSq (fderiv ℝ (a x) y (Pi.single i 1)) +
                vecNormSq (fderiv ℝ (B x) y (Pi.single i 1)))) V.law ≤
            ENNReal.ofReal ((2 * K) ^ C * (Θ ^ 2 * U * D ^ 2 / R ^ 2 * (1 / r + 1 / w) ^ 2))

end HDHC
