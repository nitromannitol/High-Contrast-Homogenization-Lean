module

public import HDHC.Defs.Walk.Environment
public import HDHC.Defs.Walk.Observation
public import HDHC.Defs.Walk.Recording
public import Mathlib.Probability.Moments.Variance

/-!
# The setting of the variance estimates

The hypotheses (V) of Part E. -/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

noncomputable section

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

namespace WalkEnv

variable (E : WalkEnv d n S)

/-- The observation `F_m` or `F_b` of (6.1) as a random variable. -/
def observe (U : ℝ) (p : Vec d) (t : ℝ) (o : Observation d) (x : Sample d S) : ℝ :=
  o.value U (E.field x) (E.mass x) (E.volt p t x) (E.corr p t x)

/-- `Σ_z d_z`, the sum of the costs (6.2). -/
def totalCost (U t : ℝ) (o : Observation d) (x : Sample d S) : ℝ≥0∞ :=
  ∑' z, ENNReal.ofReal (o.cost E.rateBound U t (E.field x) (E.mass x) z)

/-- The adjoint solution `w` of an observation. -/
def adjoint (U t : ℝ) (o : Observation d) (x : Sample d S) : Contact d n → ℝ :=
  o.adjoint E.rateBound U t (E.field x) (E.mass x)

/-- The mark `Z` of (6.13) for a flux observation, on a path of the reversed walk. -/
def fluxMark (U t : ℝ) (a c : (Fin d → ℤ) → Vec d) (x : Sample d S) (y : Contact d n)
    (l : List (WalkStep (Fin d → ℤ) (Contact d n))) : ℝ :=
  (E.transpose.walk t x).mark (fun z y => vecDot (a z) (y.point - intVec z))
    (glueSum fun z => (√U)⁻¹ • flatCurrent (c z)) y l

end WalkEnv

/-- The hypotheses (V): the data of the observation are supported in the deterministic box `[lo,
hi]` of side at most `(2K)^b t`, `t ≥ U`, and the total cost has the loss profile `prof` with the
number `B > 0`. -/
structure IsVarianceSetting (E : WalkEnv d n S) (K U b t B : ℝ) (prof : ℝ → ℝ → ℝ)
    (o : Observation d) (lo hi : Fin d → ℤ) : Prop where
  level_le : U ≤ t
  pos : 0 < B
  side : ∀ i, ((hi i : ℝ) - lo i + 1) ≤ (2 * K) ^ b * t
  supported : o.SupportedIn (Set.Icc lo hi)
  profile : HasLossProfile prof K t (E.totalCost U t o) (ENNReal.ofReal B) E.law

/-- For every terminal `y` the procedure `P y` records `q` lifetimes of the walk in the environment
`E` from `y`. It reads the array at distance at most `r` from the cells of the visited terminals. -/
def RecordsEnvWalk {Ξ : Type*} [MeasurableSpace Ξ] (E : WalkEnv d n S) (t : ℝ) (r q : ℕ)
    (ν : Measure Ξ) (P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S)
    (path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) →
      List (List (WalkStep (Fin d → ℤ) (Contact d n)))) : Prop :=
  ∀ y, RecordsWalk ν (E.walk t) (fun y' => latticeBox r y'.1) (Pi.single q 1) y (P y) (path y)

end

end HDHC
