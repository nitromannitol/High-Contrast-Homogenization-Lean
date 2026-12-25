module

public import HDHC.Defs.Three.Change

/-!
# The corrections of the slopes of a smoothed voltage

Third part.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC17, step 4, (th:tprice). The voltage `v` solves an equation with a load in the sample `x`, in
the orientation `side`. The flat data with the slopes `a_v(C)` and the currents `-K a_v(C)` are
corrected in the sample `x'`, for the transposed orientation. Here `K` is the skew matrix of the
orientation of `v`; for the transposed one it is `-K_U`, so the current is then `K_U a_v(C)`.

The load is the sum of `χ ∇v̂`, corrected at the level `U`, of the differences of the smoothings
along a chain of levels `U^{i/N}`, `N = N(δ)`, times `∇χ`, each corrected at its lower level, and of
a last term without correction. The number `G` depends on `δ` through the chain, and comes before
`w₀`. The bounds C2, C3a hold in the sample `x'` for all loads at once, so the load may come from
`x`. The sample `x'` need not be related to `x`. The slope `p` occurs in the hypothesis only, as in
`SmoothedVoltage`. -/
def SlopeCorrection.Stmt : Prop :=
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
          ∀ x ∈ good, ∀ x' ∈ good, ∀ (side : Bool) (v f : Contact d n → ℝ)
            (l k : (Fin d → ℤ) → Terminal d n → ℝ) (p : Vec d) (P : ℝ),
            let A := (F.sideEnv V m κ₀ side).field
            SolvesLoaded F.U (A x) (m x) v f l k Set.univ → 0 ≤ P →
            ∑' z : D', ENNReal.ofReal (sourceEnergy F.U t (A x) (m x) v f l k p z) ≤
              ENNReal.ofReal P →
            let a := cutSlope (ellipsoidCut χ₀ L D) (kernelMean χ₀ L (cellStep v)) v
            ∃ (y : Contact d n → ℝ) (h : (Fin d → ℤ) → Terminal d n → ℝ),
              IsSlopeCorrection F.U t ((2 * K) ^ C * T ^ δ * P) (fun z => (A x' z)ᵀ) (m x') a
                (fun z => -(F.sideSkew side *ᵥ a z)) D' y h

end HDHC
