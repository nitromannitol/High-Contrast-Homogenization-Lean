module

public import HDHC.Defs.Walk.Variance
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Projection on a walk record
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- (6.12): `𝔼 Σ_{y ∈ 𝓑} m_y |𝔼[F - 𝔼F | W_y]|² ≲_t U e_t B t²`, for either orientation of the walk,
independently of the orientation in `F`. `𝓑` is a deterministic box of side at most `(2Kt)^b`; the
record `W_y` contains `q` lifetimes from `y` and reads the array at distance at most `r`. The
constant depends on `𝔰, b, 𝔠, q, r` and on the loss `δ`. -/
def WalkProjection.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst) (b : ℝ) (prof : ℝ → ℝ → ℝ) (q r : ℕ), 1 ≤ d → s.k ≤ r → 1 ≤ r →
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (p : Vec d) (t B : ℝ) (o : Observation d)
      (lo hi : Fin d → ℤ), IsVarianceSetting E K U b t B prof o lo hi →
      ∀ E' ∈ ({E, E.transpose} : Set (WalkEnv d n S)),
      ∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
        (P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S)
        (path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) →
          List (List (WalkStep (Fin d → ℤ) (Contact d n)))), RecordsEnvWalk E' t r q ν P path →
      ∀ lo' hi' : Fin d → ℤ, (∀ i, ((hi' i : ℝ) - lo' i + 1) ≤ (2 * K * t) ^ b) →
        ∑ z ∈ Finset.Icc lo' hi', ∑ a : FacePlace d n,
          ∫⁻ x, ENNReal.ofReal (E.mass x.2 (z, a) *
            ((ν.prod E.law)[fun x => E.observe U p t o x.2 - ∫ x', E.observe U p t o x' ∂E.law |
              MeasurableSpace.comap (P (z, a)).recordMap inferInstance] x) ^ 2) ∂ν.prod E.law ≤
          lossFactor K t c δ * ENNReal.ofReal (U * B * t ^ 2) * E.slopeEnergy p t

end HDHC
