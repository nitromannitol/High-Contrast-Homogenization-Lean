module

public import HDHC.Defs.Walk.Iteration

/-!
# The energy identity for the increments
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- (6.15) and the triangle inequalities of the iteration. The function `F_j = m⁻¹ 𝖠v_j` is written
out; for `j = 0` it is `m⁻¹ 𝖠u_{T_0}`, and the last clause is the equation `𝖠u_{T_0} = -m φ_{T_0} /
T_0`. -/
def EnergyIdentity.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst), 1 ≤ d →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (p : Vec d) (T₀ : ℝ), 1 ≤ T₀ →
      (∀ j, ENNReal.ofReal (dyadicTime T₀ j) * E.meanEnergy (E.increment p T₀ (j + 1)) +
          E.meanSq (fun x y => E.increment p T₀ (j + 1) x y -
            E.corr p (dyadicTime T₀ (j + 1)) x y / 4) =
        E.meanSq (E.corr p (dyadicTime T₀ (j + 1))) / 16) ∧
      (∀ j, 1 ≤ j → E.meanEnergy (E.increment p T₀ j) ≤ E.corrLevel p T₀ j / 8) ∧
      (∀ j, ENNReal.ofReal (dyadicTime T₀ (j + 1)) *
          E.meanSq (fun x y =>
            (globalNet (E.field x)).op (E.increment p T₀ (j + 1) x) y / E.mass x y) ≤
        2 * E.corrLevel p T₀ (j + 1) + 4 * E.corrLevel p T₀ j) ∧
      (∀ j, E.corrLevel p T₀ j ≤ E.slopeEnergy p (dyadicTime T₀ j)) ∧
      (∀ j, E.corrLevel p T₀ j ^ (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range (j + 1),
        ENNReal.ofReal (2 ^ (-((j : ℝ) - i) / 2)) * E.incrLevel p T₀ i ^ (1 / 2 : ℝ)) ∧
      (∀ j, E.slopeEnergy p (dyadicTime T₀ j) ≤
        (E.meanEnergy (E.volt p T₀) ^ (1 / 2 : ℝ) +
          ∑ i ∈ Finset.Icc 1 j, E.meanEnergy (E.increment p T₀ i) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) +
          E.corrLevel p T₀ j) ∧
      ∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (E.volt p T₀ x) y =
        -(T₀⁻¹ * E.mass x y * E.corr p T₀ x y)

end HDHC
