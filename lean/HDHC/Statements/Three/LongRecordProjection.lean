module

public import HDHC.Defs.Three.Tests

/-!
# Projection on the record of a long walk
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC18c, for every `d ≥ 3`: `𝔼 Σ_{y ∈ 𝓑} m_y |𝔼[F - 𝔼F | W_y]|² ≲_T e_t B_F H_t²`, `H_t = V_S t /
T_*`, for a mass test or a unit test `F` with data in the box `𝓑` of side at most `T^{M'}`. The
orientations of `F` and of the walk are independent. The record `W_y` is that of a geometric number
of successive lifetimes of mean `T_*`, which by `WalkTrips` is one lifetime of mean `t`; it contains
the trips and the path, and reads the array at distance at most `R` from the visited cells. -/
def LongRecordProjection.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ), 3 ≤ d → 2000 ≤ 𝔟.compare →
    IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ → CompactBound d 𝔟 E₀ β e m₀ →
    ∀ (s : WalkConst) (c E M M' δ : ℝ) (R : ℕ), 1 ≤ c → E₀ e c ≤ E → 1 ≤ M → 1 ≤ M' → 0 < δ →
    s.k ≤ R → 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ →
      let r := F.radius β e E K
      let T := (2 * K * F.U) ^ M
      let t₀ := F.U * r ^ 2
      ∀ t : ℝ, t₀ ≤ t → t ≤ T → ∀ (side side' : Bool) (o : Observation d) (B : ℝ),
        F.IsTest side (m₀ + d + 2) r T t o B →
        ∀ lo hi : Fin d → ℤ, (∀ i, (hi i : ℝ) - lo i + 1 ≤ T ^ M') →
        o.SupportedIn (Set.Icc lo hi) → ∀ p : Vec d,
        let W := F.sideEnv V m κ₀ side
        ∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
          (P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S)
          (path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) →
            List (List (WalkStep (Fin d → ℤ) (Contact d n)))),
          (∀ y, RecordsWalk ν ((F.sideEnv V m κ₀ side').walk t₀) (fun y' => latticeBox R y'.1)
            (tripLaw (t₀ / t)) y (P y) (path y)) →
          ∑ z ∈ Finset.Icc lo hi, ∑ a : FacePlace d n,
            ∫⁻ x, ENNReal.ofReal (m x.2 (z, a) *
              ((ν.prod V.law)[fun x => W.observe F.U p t o x.2 -
                  ∫ x', W.observe F.U p t o x' ∂V.law |
                MeasurableSpace.comap (P (z, a)).recordMap inferInstance] x) ^ 2) ∂ν.prod V.law ≤
            lossFactor K T C δ * ENNReal.ofReal (B * F.visitVolume r t ^ 2) * W.slopeEnergy p t

end HDHC
