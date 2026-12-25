module

public import HDHC.Defs.Three.Change

/-!
# The smoothing of a voltage under a cutoff

Theorem `th:ac17`, steps 2, 3 and 5, and the mass of the smoothing in step 7. Second part.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC17, steps 2, 3, 5. The voltage `v` solves an equation with a load in the sample `x`; its
smoothing `v̂ = P_L c_v` is compared with the mass of a second sample `x'`. If the energy of `v` on
the enlargement of `D` is at most `P`, the bounds of `IsCutSmoothing` hold with `(2K)^C T^δ P`. One
event serves both orientations, all sets `D`, all voltages and both samples. The Lipschitz constant
of the cutoff is `C_K / S_U ≤ (2K)^C / √U`.

The enlargement `G` comes before the exponent `w₀` of the probability, as in C15. The proof uses
C14 and C15 at the level `U`, `r = S_U`, in the sample `x`, and only `m(P_z) ≤ (2K)^C T^δ` in the
sample `x'`. -/
def SmoothedVoltage.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ), 3 ≤ d → 2000 ≤ 𝔟.compare →
    IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ → CompactBound d 𝔟 E₀ β e m₀ →
    ∀ χ₀ : Vec d → ℝ, IsBump χ₀ →
    ∀ (s : WalkConst) (c E M M' δ : ℝ), 1 ≤ c → E₀ e c ≤ E → 1 ≤ M → 1 ≤ M' → 0 < δ →
    ∃ G : ℝ, 0 ≤ G ∧ ∀ w₀ : ℝ, 0 < w₀ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ →
      let T := (2 * K * F.U) ^ M
      let L := F.L β e E K
      ∀ t : ℝ, F.U * F.radius β e E K ^ 2 ≤ t → t ≤ T → ∀ z₀ : Fin d → ℤ,
      ∃ good : Set (Sample d S), MeasurableSet good ∧
        V.law goodᶜ ≤ ENNReal.ofReal ((2 * K) ^ C * T ^ (-w₀)) ∧
        ∀ D ⊆ latticeBall z₀ (T ^ M'),
          let D' := enlargeCells ((2 * K) ^ G • L) D
          let χ := ellipsoidCut χ₀ L D
          IsCellCut D D' ((2 * K) ^ C / √F.U) χ ∧
          ∀ x ∈ good, ∀ x' ∈ good, ∀ (side : Bool) (v f : Contact d n → ℝ)
            (l k : (Fin d → ℤ) → Terminal d n → ℝ) (p : Vec d) (P : ℝ),
            let A := (F.sideEnv V m κ₀ side).field x
            SolvesLoaded F.U A (m x) v f l k Set.univ → 0 ≤ P →
            ∑' z : D', ENNReal.ofReal (sourceEnergy F.U t A (m x) v f l k p z) ≤
              ENNReal.ofReal P →
            IsCutSmoothing (F.sideSkew side) p t ((2 * K) ^ C * T ^ δ * P) χ
              (kernelMean χ₀ L (cellStep v)) (m x') v

end HDHC
