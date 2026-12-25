module

public import HDHC.Defs.Compact.Minimum
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The minimizer of the local problem

Used in C2 and C3.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC

/-- The cost in (7.3) on a finite set `Z` of cells, for any load `D z` on each cell, with the number
`s` before the area term. -/
noncomputable def regionCost {d n : ℕ} (Z : Finset (Fin d → ℤ)) (U s : ℝ)
    (A : (Fin d → ℤ) → CellMap d n) (D : Z → BlockVec d) (y : Contact d n → ℝ)
    (h : (Fin d → ℤ) → Terminal d n → ℝ) : ℝ :=
  ∑ z : Z, (unitPrice U (A z) (cellFlatVolt (D z).1 + cellVolt y z)
    (flatCurrent (D z).2 + h z) + s * areaNormSq (cellVolt y z))

/-- D7, facts. For a finite region `Z` there is one correction `(y, j)` that is a linear function of
the loads on the cells of `Z` and a jointly measurable function of the cell maps in `Z` and of these
loads. It depends on nothing else. For networks it is the unique minimizer among all corrections
supported in `Z`, and the minimum is a quadratic form `q` in the loads. The last part identifies
`localMin` with this minimum. For cell maps that are not networks the correction has no meaning. The
flat upper bound of D7 is `FlatPriceMoments`, the monotonicity in `Γ` is `localMin_anti`. -/
def LocalMinimizer.Stmt : Prop :=
  ∀ (d n : ℕ) (Z : Finset (Fin d → ℤ)) (U s : ℝ), 1 ≤ d → 0 < U → 0 < s →
    ∃ (y : (Z → CellMap d n) → (Z → BlockVec d) →ₗ[ℝ] (Contact d n → ℝ))
      (j : (Z → CellMap d n) → (Z → BlockVec d) →ₗ[ℝ] ((Fin d → ℤ) → Terminal d n → ℝ))
      (q : (Z → CellMap d n) → QuadraticForm ℝ (Z → BlockVec d)),
      (∀ a, Measurable fun M : (Z → CellMap d n) × (Z → BlockVec d) => y M.1 M.2 a) ∧
      (∀ z a, Measurable fun M : (Z → CellMap d n) × (Z → BlockVec d) => j M.1 M.2 z a) ∧
      (Measurable fun M : (Z → CellMap d n) × (Z → BlockVec d) => q M.1 M.2) ∧
      (∀ M D, IsCorrection (Z : Set (Fin d → ℤ)) (y M D) (j M D)) ∧
      (∀ A : (Fin d → ℤ) → CellMap d n, (∀ z ∈ Z, IsNetwork (A z) ∧ IsIrreducible (A z)) →
        ∀ D : Z → BlockVec d,
          let M : Z → CellMap d n := fun z => A z
          regionCost Z U s A D (y M D) (j M D) = q M D ∧
          ∀ y' j', IsCorrection (Z : Set (Fin d → ℤ)) y' j' →
            q M D ≤ regionCost Z U s A D y' j' ∧
            (regionCost Z U s A D y' j' = q M D → y' = y M D ∧ j' = j M D)) ∧
      ∀ (S : Type) (F : Level d n S) (x : Sample d S) (r Γ : ℝ) (x₀ : Vec d) (θ : Vec d → ℝ)
        (b : BlockVec d), F.U = U → s = (U * r ^ 2)⁻¹ → 0 < r → 1 ≤ Γ → F.A.PosDef →
        (Z : Set (Fin d → ℤ)) = cellsMeeting (ellipsoid x₀ ((Γ * r) • F.A)) →
        (∀ y' ∉ ellipsoid x₀ (r • F.A), θ y' = 0) →
        (∀ z ∈ Z, IsNetwork (F.field x z) ∧ IsIrreducible (F.field x z)) →
          localMin F x r x₀ θ b Γ = (volume (ellipsoid x₀ (r • F.A)))⁻¹ *
            ENNReal.ofReal (q (fun z => F.field x z) fun z => θ (intVec z) • b)

end HDHC
