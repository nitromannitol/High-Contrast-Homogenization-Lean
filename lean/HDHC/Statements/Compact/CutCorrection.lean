module

public import HDHC.Defs.Compact.Cutoff

/-!
# The compatible correction
-/

@[expose] public section


namespace HDHC

/-- C10. For every function `G` the pair `(θ̄(φ - G), h)` is a correction, supported within `k`
cells of the support of `θ`. The voltages are decomposed for the two closings `G = c₀` and `G = PΦ`,
up to a constant `κ` on each cell. The decomposition of the current is the definition of
`CutData.current`. -/
def CutCorrection.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k : ℕ, ∀ (n m : ℕ) (X : CutData d n m), X.IsAdmissible →
    (∀ G : Vec d → ℝ, IsCorrection {z | ∃ z' ∈ cellsMeeting (tsupport X.θ), z ∈ latticeBox k z'}
      (X.voltage G) X.current) ∧
    ∀ z : Fin d → ℤ,
      let main : Terminal d n → ℝ := fun a =>
        X.θbar (intVec z + a.point) * (X.v (glue z a) - X.cellValue z) +
          (X.θ (intVec z) - X.θbar (intVec z + a.point)) * cellFlatVolt X.a a +
          ∑ i, (chainTerm X.L X.K i).sign * X.termPot i (intVec z) *
            cellFlatVolt (vecGrad X.θ (intVec z)) a
      (∀ c₀ : ℝ, ∃ κ : ℝ, ∀ a, X.θ (intVec z) * cellFlatVolt X.a a +
          cellVolt (X.voltage fun _ => c₀) z a =
        main a + (X.meanPot (intVec z) - c₀) * cellFlatVolt (vecGrad X.θ (intVec z)) a +
          X.residualConst c₀ z a + κ) ∧
      ∃ κ : ℝ, ∀ a, X.θ (intVec z) * cellFlatVolt X.a a + cellVolt (X.voltage X.meanPot) z a =
        main a - X.θ (intVec z) * cellFlatVolt (vecGrad X.meanPot (intVec z)) a +
          X.residualMean z a + κ

end HDHC
