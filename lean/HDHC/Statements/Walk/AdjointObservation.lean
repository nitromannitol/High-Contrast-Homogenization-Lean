module

public import HDHC.Defs.Walk.Observation

/-!
# The adjoint solution of an observation

Polynomial moments and parts (b), (c). Part (a) is `AdjointSolution`.
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

/-- For a source `g` of finite support all polynomial moments of `w = t R*_t (m⁻¹ g)` in `ℓ¹(m)` are
finite (no bound is claimed). For the two observations: the value of the observation is a pairing of
`w` with `f(x) = p · x`, and in the mass case the sum of the costs is at most `t Σ_z (1 + m(P_z))
r_z²`. -/
def AdjointObservation.Stmt : Prop :=
  ∀ (d n k : ℕ) (U κ₀ c₁ c₂ t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ)
    (m : Contact d n → ℝ), 1 ≤ d → 1 ≤ t → IsNetworkField U c₁ κ₀ A H → IsSpeedMass c₂ k A H m →
    (∀ (g : Contact d n → ℝ) (q : ℕ), g.support.Finite →
      ∑' x, ENNReal.ofReal (m x * (1 + ‖x.point‖) ^ q *
        |t * (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).resolvent (fun y => g y / m y) x|) < ∞) ∧
    (∀ (a c : (Fin d → ℤ) → Vec d) (B : Set (Fin d → ℤ)) (p : Vec d), B.Finite →
      (Observation.flux a c).SupportedIn B →
      (Observation.flux a c).value U A m (affineVolt κ₀ t A m p) (affineCorr κ₀ t A m p) =
        t⁻¹ * ∑' x, m x * (Observation.flux a c).adjoint κ₀ U t A m x * vecDot p x.point) ∧
    ∀ (r : (Fin d → ℤ) → ℝ), r.support.Finite →
      (∀ p : Vec d,
        (Observation.mass r).value U A m (affineVolt κ₀ t A m p) (affineCorr κ₀ t A m p) =
          t⁻¹ * ∑' x, m x * (Observation.mass r).adjoint κ₀ U t A m x * vecDot p x.point -
            ∑' z, r z * faceSum z fun x => m x * vecDot p x.point) ∧
      ∑' z, ENNReal.ofReal ((Observation.mass r).cost κ₀ U t A m z) ≤
        ENNReal.ofReal (t * ∑' z, (1 + faceSum z m) * r z ^ 2)

end HDHC
