module

public import HDHC.Defs.Compact.Oscillation

/-!
# Cost of a difference of means, second list
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- C20b, for the means over `r A_W B(0,1)` and `2r A_W B(0,1)`. The hypothesis is a bound for all
kernels at both lengths; for `d ≥ 4` it is `LongMeans`. The cutoff `θ` occurs only because it is
a part of `CutData`. -/
def DifferenceCostLong.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (m₀ : ℕ) (c : ℝ), 3 ≤ d → 1 ≤ c → ∀ ρ χ₀ : Vec d → ℝ,
    IsBump ρ → IsBump χ₀ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F W : Level d n S, IsLevel V c F → IsLevel V c W →
      W.U ≤ F.U → ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ (θ : Vec d → ℝ) (r D : ℝ), 0 < r → HasRadiusGE (r • W.A) 1 → 0 < D →
        (∀ r' ∈ ({r, 2 * r} : Set ℝ), ∀ χ : Vec d → ℝ, IsKernel (m₀ + d + 2) χ → ∀ y,
          ENNReal.ofReal (r ^ 2) * meanNormSq V
              (fun x => W.A *ᵥ kernelMean χ (r' • W.A) (minGrad b u₁ u₂ x) y) ≤
            ENNReal.ofReal (F.U * D ^ 2) ∧
          ENNReal.ofReal (r ^ 2) * meanNormSq V (fun x => W.A⁻¹ *ᵥ kernelMean χ (r' • W.A)
              (fun y' => minFlux F ρ b u₁ u₂ x y' - W.Km *ᵥ minGrad b u₁ u₂ x y') y) ≤
            ENNReal.ofReal (F.U / W.U * D ^ 2)) →
        let L : Fin 2 → Mat d := ![r • W.A, (2 * r) • W.A]
        let K' : Fin 1 → Bool → Mat d := fun _ _ => W.Km
        let X := minCut F ρ χ₀ θ b u₁ u₂ L K'
        ∀ (y ν : Vec d) (ς : Bool), vecNormSq ν = 1 →
        ∀ k ≤ m₀ + d + 2, ∀ j : Fin k → Fin d,
          let T := chainTerm L K' (some (0, ς))
          ∫⁻ x, ENNReal.ofReal
              (coordDeriv (r • W.A) j ((X x).termPot (some (0, ς))) y ^ 2) ∂V.law ≤
            ENNReal.ofReal ((2 * K) ^ C * (F.U * D ^ 2)) ∧
          meanNormSq V (fun x => coordDeriv (r • W.A) j (fun y' => (W.A⁻¹ *
              skewPotential χ₀ T.outer (driftField χ₀ T.inner T.skew (X x).F (X x).J) y' *
              W.A⁻¹) *ᵥ ν) y) ≤
            ENNReal.ofReal ((2 * K) ^ C * (F.U / W.U * D ^ 2))

end HDHC
