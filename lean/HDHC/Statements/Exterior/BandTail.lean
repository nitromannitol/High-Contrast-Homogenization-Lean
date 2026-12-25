module

public import HDHC.Defs.Exterior.Trial

/-!
# The tail of the bands
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E31, for every `d ≥ 3` and from TAIL(ζ) alone: for every length `l` such that the shortest
radius of `l A` is at least one, the band of the length `l` with the multiplier `r - 1`, `r` a ramp
of width `l`, and the skew matrix zero costs at most `(2KU)^C l^{-ζ} 𝒢_U(b)` per area, uniformly in
the size of the cube. The remaining pair `ℛ` at the length `l`, which has no multiplier, costs at
most `(2KU)^C l^{-1-ζ} 𝒢_U(b)` per cell. So the sum over the lengths `2^j l₀` is at most one if `l₀
≥ U^M` with a number `M` that depends on `c`, `ζ` only, and `ℛ` disappears in the limit. -/
def BandTail.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (h : ℕ) (ζ c M₁ : ℝ), 3 ≤ d → 0 < ζ → ζ < 1 → 1 ≤ c → 0 ≤ M₁ →
    HasTail d 𝔟 h ζ c → ∀ (ρ χ : Vec d → ℝ) (M' : ℕ → ℝ), IsBump ρ → IsBump χ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      ∀ b u₁ u₂, IsMinimizer V F b u₁ u₂ → ∀ (A : Mat d) (l : ℝ), A.PosDef →
        opNorm A + opNorm A⁻¹ ≤ (2 * K * F.U) ^ M₁ → 1 ≤ l → HasRadiusGE (l • A) 1 →
        ∀ (z₀ : Fin d → ℤ) (L : ℕ), 1 ≤ L →
        (∀ r : Vec d → ℝ, IsRamp z₀ L l M' r → HasCost V F z₀ L
          (fun x => cellVolt (bandVolt (fun y => r y - 1) (minBandPot χ A l b u₁ u₂ x)))
          (fun x => bandCurrent (fun y => r y - 1) (minBandTensor F ρ χ A l 0 b u₁ u₂ x))
          (ENNReal.ofReal
            ((2 * K * F.U) ^ C * l ^ (-ζ) * F.form b * (L : ℝ) ^ (d - 1)))) ∧
        HasCost V F z₀ L
          (fun x z a => kernelMean χ (l • A) (potential b.1 (u₁ x + u₂ x)) (intVec z + a.point))
          (fun x => faceFlux (kernelMean χ (l • A) (minFlux F ρ b u₁ u₂ x)))
          (ENNReal.ofReal ((2 * K * F.U) ^ C * l ^ (-1 - ζ) * F.form b * (L : ℝ) ^ d))

end HDHC
