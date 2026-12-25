module

public import HDHC.Defs.Walk.Variance
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Pairing with the mark

PAIR.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- (6.6)-pair. For every start `y` there is a procedure, and a measurable function `path y` of its
record that has the law of one lifetime of the reversed walk from `y`; the product of the mass at
`y` with the mark is a measurable function `mz y` of the record. A path with trips is allowed. Then
`F_b` is the pairing of the mark with `f - f(x₀)`, and against a function `G` of the array only the
projection of `G` on the record enters. The formula holds for every set `D` of starts with the part
of `F_b` that belongs to `D`; for all starts this part is `F_b`. -/
def MarkPairing.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst), 1 ≤ d →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (p x₀ : Vec d) (t : ℝ) (a c : (Fin d → ℤ) → Vec d)
      (B : Set (Fin d → ℤ)), 1 ≤ t → B.Finite → (Observation.flux a c).SupportedIn B →
      ∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
        (P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S)
        (path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) →
          List (WalkStep (Fin d → ℤ) (Contact d n)))
        (mz : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) → ℝ),
        (∀ y, Measurable (P y).recordMap) → (∀ y l, MeasurableSet (path y ⁻¹' {l})) →
        (∀ y, Measurable (mz y)) →
        (∀ y, ∀ᵐ x ∂E.law, ∀ l, ν {ξ | path y ((P y).record ξ x) = l} =
          (E.transpose.walk t x).pathWeight y l) →
        (∀ y, ∀ᵐ x ∂ν.prod E.law, mz y ((P y).recordMap x) =
          E.mass x.2 y * E.fluxMark U t a c x.2 y (path y ((P y).recordMap x))) →
        ∀ G : Sample d S → ℝ, Measurable G → MemLp G 2 E.law →
        let f₀ : Contact d n → ℝ := fun y => vecDot p (y.point - x₀)
        let F : Set (Contact d n) → Sample d S → ℝ := fun D x =>
          t⁻¹ * ∑' y : D, E.mass x y * f₀ y * E.adjoint U t (Observation.flux a c) x y
        ∑' y, ∫⁻ x, ENNReal.ofReal (|mz y ((P y).recordMap x)| * |f₀ y| * |G x.2|)
          ∂ν.prod E.law < ∞ ∧
        (∀ᵐ x ∂E.law, F Set.univ x = E.observe U p t (Observation.flux a c) x) ∧
        ∀ D : Set (Contact d n), ∫ x, F D x * G x ∂E.law =
          t⁻¹ * ∑' y : D, ∫ x, mz y ((P y).recordMap x) * f₀ y *
            ((ν.prod E.law)[fun x => G x.2 |
              MeasurableSpace.comap (P y).recordMap inferInstance] x) ∂ν.prod E.law

end HDHC
