module

public import HDHC.Defs.Exterior.Cut
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Bounded levels in Proposition 9.1

Setup of Part C.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

/-- The crude bound for `U ≤ (2K)^{C₀}`, uniform in the mesh. By the bound (5.11)-s of the walk for
one sample, `E_{C_z}(u_t) ≤ C H_*^C t² |p|²`, the pairing with the data, `Σ_C |ψ(z_C)| ≤ C` and the
moments of the weights the second moment of `F_b` is at most `(2KU)^C`. -/
def ThinCrude.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → D.F.U ≤ (2 * D.K) ^ C₀ →
        evariance D.observed D.V.law ≤ ENNReal.ofReal ((2 * D.K) ^ C)

end HDHC
