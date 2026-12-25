module

public import HDHC.Defs.Three.Tests
public import HDHC.Defs.ThreeStart.Orientation
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Elementary facts on the definitions for tests and trips

The price form for the transposed orientation, and the law of the number of trips.
-/

@[expose] public section

open scoped ENNReal

namespace HDHC

variable {d n : ℕ} {S : Type*}

/-- For the transposed orientation the price form is that of the matrices `T_U`, `-K_U`. -/
theorem Level.sideForm_true (F : Level d n S) (b : BlockVec d) :
    F.sideForm true b = meanForm F.T (-F.Km) b.1 b.2 / √F.U := by
  simp only [Level.sideForm, Level.form]
  rw [meanForm_neg]

/-- `tripLaw p` is a probability law, as `WalkRecord` requires. -/
theorem tsum_tripLaw {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) : ∑' q, tripLaw p q = 1 := by
  have hq : 0 ≤ 1 - p := by linarith
  have hs : HasSum (fun q : ℕ => p * (1 - p) ^ q) 1 := by
    have h := (hasSum_geometric_of_lt_one hq (by linarith)).mul_left p
    rwa [sub_sub_cancel, mul_inv_cancel₀ h0.ne'] at h
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [tripLaw, zero_add]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => by positivity) hs.summable, hs.tsum_eq,
    ENNReal.ofReal_one]

/-- The expectation over the trips is the one over successive lifetimes whose number has the law
`tripLaw`. So a record in the sense of `RecordsWalk` with this law records the walk with trips. -/
theorem KilledWalk.tripExpect_eq {ι V : Type*} (W : KilledWalk ι V) (t₀ : ℝ) (x : V)
    (Φ : List (List (WalkStep ι V)) → ℝ≥0∞) :
    W.tripExpect t₀ x Φ = ∑' q, tripLaw (t₀ / W.time) q *
      ∑' L, ({ W with time := t₀ } : KilledWalk ι V).lifetimesWeight q x L * Φ L := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp [tripLaw, KilledWalk.tripExpect]

end HDHC
