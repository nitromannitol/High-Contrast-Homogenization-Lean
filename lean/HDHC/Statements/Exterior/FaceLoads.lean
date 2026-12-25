module

public import HDHC.Defs.Exterior.Class

/-!
# A correction that reaches a face
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E26, (9.5), for every `d ≥ 3` and every admissible shape. The random field of loads `b'` on the
cube `Q` of `L^d` cells vanishes at the points of `Q` at distance at least `l` from the boundary;
its derivatives in the coordinates of all levels `Z` of a dyadic list up to `Z_max` have the mean
price at most `X`. There is a correction on `Q`, that is, supported in the cells of `Q`; it then
vanishes at the exterior terminals. The correction depends on the power `a` of the weights and on
the loss `δ`; the constant depends neither on `L` nor on `l`. -/
def FaceLoads.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ), 3 ≤ d → 2000 ≤ 𝔟.compare →
    IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ → CompactBound d 𝔟 E₀ β e m₀ →
    ∀ c E ζ M a δ : ℝ, 1 ≤ c → E₀ e c ≤ E → 0 < ζ → 0 ≤ M → 1 ≤ a → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
    ∀ (Zmax : ℝ) (G : ℝ → Level d n S), 1 ≤ Zmax → Zmax ≤ F.U →
    let 𝒵 : Set ℝ := {Z | Z = Zmax ∨ Z < Zmax ∧ ∃ i : ℕ, Z = 2 ^ i}
    (∀ Z ∈ 𝒵, (G Z).U = Z ∧ IsLevel V c (G Z) ∧ IsReduction V 𝔟.compare (G Z) F) →
    ∀ (z₀ : Fin d → ℤ) (L : ℕ) (l X : ℝ) (b' : Sample d S → Vec d → BlockVec d),
      1 ≤ L → 1 ≤ l → 0 < X → (∀ y, Measurable fun x => b' x y) →
      (∀ x, ContDiff ℝ (m₀ + d + 1) (b' x)) →
      (∀ x y, (∀ i, z₀ i - 1 / 2 + l ≤ y i ∧ y i ≤ z₀ i + L - 1 / 2 - l) → b' x y = 0) →
      (∀ Z ∈ 𝒵, ∀ k ≤ m₀ + d + 1, ∀ (j : Fin k → Fin d) (y : Vec d),
        (∀ i, z₀ i - 1 / 2 ≤ y i ∧ y i ≤ z₀ i + L - 1 / 2) →
        let g := fun x => ENNReal.ofReal (F.form (coordDeriv ((G Z).L β e E K) j (b' x) y))
        ∫⁻ x, g x ∂V.law ≤ ENNReal.ofReal X ∧
          lqNorm (1 + ζ) g V.law ≤ ENNReal.ofReal ((2 * K * F.U) ^ M * X)) →
      ∃ (y : Sample d S → Contact d n → ℝ) (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
        (∀ y', Measurable fun x => y x y') ∧ (∀ z i, Measurable fun x => h x z i) ∧
        (∀ᵐ x ∂V.law, IsCorrection (cubeCells z₀ L : Set (Fin d → ℤ)) (y x) (h x)) ∧
        ∫⁻ x, ∑ z ∈ cubeCells z₀ L,
            ENNReal.ofReal (V.weight (x z) ^ a) * loadPrice F x (b' x) (y x) (h x) z ∂V.law ≤
          lossFactor K F.U C δ * ENNReal.ofReal
            ((F.U ^ (β + 1 / 2) + l * F.U / Zmax) * X * (L : ℝ) ^ (d - 1))

end HDHC
