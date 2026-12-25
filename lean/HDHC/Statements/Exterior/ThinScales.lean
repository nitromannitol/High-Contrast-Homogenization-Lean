module

public import HDHC.Defs.Exterior.ThinSetting

/-!
# The scales of Section 10
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E33, with the bounds for the slope. `eig i` are the eigenvalues of `M_U`, so the radii of `𝓑`
are `n_t √(eig i)`. For the volumes the proof uses only `l ≥ S_W ≥ C_K⁻¹ W^{1/2}`, not `S_W ≥ √U`;
this costs the exponent `4 η₉`. -/
def ThinScales.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → let κ := (2 * D.K) ^ C
        let U := D.F.U
        0 < D.testVol ∧ 0 < D.vol ∧
        D.vol ≤ κ * U ^ (2 * Exterior.alp + 4 * Exterior.eta) * D.testVol ∧
        D.t ≤ κ * U ^ (-(1 / 2) - Exterior.alp + Exterior.the / 2) * D.vol ∧
        (∀ z, sampleWeight D.χ (D.l • D.W.A) D.x₀ z ≠ 0 → intVec z ∈ D.region κ) ∧
        U ^ (1 + (Exterior.alp - Exterior.the) / 2) ≤ D.timeLength * √(D.eig 0) ∧
        (∀ i, i ≠ 0 → κ⁻¹ * √U ≤ D.timeLength * √(D.eig i) ∧
          D.timeLength * √(D.eig i) ≤ 2 * U ^ ((1 + Exterior.alp + Exterior.kap) / 2)) ∧
        |vecDot D.p (D.e 0)| ≤ U ^ (Exterior.the / 2) ∧ vecNormSq D.p ≤ κ * U ∧
        (∀ x : Contact 4 n, |D.datum x| ≤ D.datumBound) ∧
        ∀ᵐ x ∂D.V.law, ∀ y, |D.volt x y| ≤ D.datumBound

end HDHC
