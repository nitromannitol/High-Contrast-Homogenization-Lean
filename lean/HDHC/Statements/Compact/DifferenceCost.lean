module

public import HDHC.Defs.Compact.Oscillation

/-!
# Cost of a difference of means, first list
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- C20a. The levels `G 0, …, G N₁`, with `Z_0 = 1` and `Z_{N₁} = W`, are successive reductions, and
`G N₁` is a reduction of `Λ_U`; all have the class constant `c`. The means are those of `chainTerm`
with `L i = L_{Z_i}`, and both terms of the difference `i` have the skew matrix `K_{Z_i}`. The
exponent `C₂₀` is chosen before `N₁`, `c` and `E`. The matrix `A⁻¹ σ A⁻¹` is applied to a unit
vector `ν`. The cutoff `θ` occurs only because it is a part of `CutData`. -/
def DifferenceCost.Stmt : Prop :=
  ∀ (d : ℕ) (β e : ℝ) (m₀ : ℕ), 3 ≤ d → IsShape β e → 2 ≤ m₀ → ∃ C₂₀ : ℝ, 0 ≤ C₂₀ ∧
    ∀ (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ), 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ →
    CompactBound d 𝔟 E₀ β e m₀ → ∀ (N₁ : ℕ) (c E : ℝ), 1 ≤ N₁ → 1 ≤ c → E₀ e c ≤ E →
    ∀ ρ χ₀ : Vec d → ℝ, IsBump ρ → IsBump χ₀ → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ (F : Level d n S) (G : ℕ → Level d n S),
      IsLevel V c F → (∀ i ≤ N₁, IsLevel V c (G i)) → (G 0).U = 1 →
      (∀ i < N₁, IsReduction V 𝔟.compare (G i) (G (i + 1)) ∧
        (G (i + 1)).U ≤ F.U ^ (1 / (N₁ : ℝ)) * (G i).U) →
      IsReduction V 𝔟.compare (G N₁) F →
      ∀ (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (θ : Vec d → ℝ), F.form b = 1 →
        IsMinimizer V F b u₁ u₂ →
        let L : Fin (N₁ + 1) → Mat d := fun i => (G i).L β e E K
        let K' : Fin N₁ → Bool → Mat d := fun i _ => (G i).Km
        let X := minCut F ρ χ₀ θ b u₁ u₂ L K'
        let σ : Option (Fin N₁ × Bool) → Sample d S → Vec d → Mat d := fun k x =>
          let T := chainTerm L K' k
          skewPotential χ₀ T.outer (driftField χ₀ T.inner T.skew (X x).F (X x).J)
        let loss := lossFactor K F.U C δ
        let large := F.U ^ (2 * C₂₀ / N₁) * F.U
        ∀ (y ν : Vec d), vecNormSq ν = 1 →
        (∀ (i : Fin N₁) (ς : Bool), ∀ k ≤ m₀ + d + 2, ∀ j : Fin k → Fin d,
          let R := (G i).radius β e E K
          ∫⁻ x, ENNReal.ofReal
              (coordDeriv (L i.castSucc) j ((X x).termPot (some (i, ς))) y ^ 2) ∂V.law ≤
            loss * ENNReal.ofReal (large * R ^ 2) ∧
          meanNormSq V (fun x => coordDeriv (L i.castSucc) j
              (fun y' => ((G i).A⁻¹ * σ (some (i, ς)) x y' * (G i).A⁻¹) *ᵥ ν) y) ≤
            loss * ENNReal.ofReal (large / (G i).U * R ^ 2)) ∧
        ∫⁻ x, ENNReal.ofReal ((X x).termPot none y ^ 2) ∂V.law ≤ loss * ENNReal.ofReal F.U ∧
        (∀ k ≤ 1, ∀ j : Fin k → Fin d,
          meanNormSq V (fun x => coordDeriv 1 j (fun y' => σ none x y' *ᵥ ν) y) ≤
            loss * ENNReal.ofReal F.U) ∧
        ∫⁻ x, ENNReal.ofReal (((X x).Φ y - (X x).meanPot y) ^ 2) ∂V.law ≤
          loss * ENNReal.ofReal (large * (G N₁).radius β e E K ^ 2)

end HDHC
