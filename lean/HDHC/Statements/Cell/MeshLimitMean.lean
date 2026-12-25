module

public import HDHC.Defs.Cell.Contacts
public import HDHC.Defs.Cube.Basic

/-!
# Lemma 2.2: the limit of the mesh in `L¹`

The hypotheses are what the proof uses: a stationary law with `𝔼 A(Q_1)` and `𝔼 A(Q_L)` finite. A
law with (P1)-(P3) has them by `FiniteResponse.Stmt`, and they pass to the units of Section 2 by
`RescaledLaw.Stmt`, which does not transport (P3). `Statements/Cell/CheckMean.lean` proves the case
that Theorem 1.1 uses.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- **Lemma 2.2, in expectation.** For every odd `L` and every load, `M_{ε,L}[b]` and `A(Q_L)[b]`
are integrable and `𝔼 |M_{ε,L}[b] - A(Q_L)[b]| → 0`. The convergence for almost every (indeed
every) field is `MeshLimit.Stmt`. Measurability comes from `RobinMeasurable` and `CubeMeasurable`,
integrability from `MeshDomination`, stationarity and the finiteness of the means. -/
def MeshLimitMean.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (P : Measure (CoeffSpace d)), IsProbabilityMeasure P → IsStationaryLaw P →
    HasFiniteResponse P (unitCell 0).toSet → ∀ L : ℕ, Odd L →
      HasFiniteResponse P (centeredCube d L).toSet →
        ∀ Λ : ∀ n : ℕ, CoeffSpace d → (Fin d → ℤ) → CellMap d n,
          (∀ n a z, IsCellRobinMap a.field z (Λ n a z)) → ∀ b : BlockVec d,
            let M : ℕ → CoeffSpace d → ℝ := fun n a =>
              cubePrice (Λ n a) (cubeCells (centeredBase d L) L) b
            let A : CoeffSpace d → ℝ := fun a => responseForm (centeredCube d L).toSet a.field b
            (∀ n, Integrable (M n) P) ∧ Integrable A P ∧
              Filter.Tendsto (fun n => ∫ a, |M n a - A a| ∂P) Filter.atTop (nhds 0)

end HDHC
