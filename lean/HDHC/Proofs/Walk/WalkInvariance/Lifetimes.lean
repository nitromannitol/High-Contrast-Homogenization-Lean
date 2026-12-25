module

public import HDHC.Proofs.Walk.WalkInvariance.Paths

/-!
# Successive lifetimes

Helpers for `HDHC.WalkInvariance.Stmt` and `HDHC.WalkTrips.Stmt`: the expectation over `q`
lifetimes, decomposed at the first and at the last of them.
-/

public section

open scoped ENNReal NNReal

namespace HDHC.WalkW2

variable {ι V : Type*} (W : KilledWalk ι V)

theorem lexpectLifetimes_zero (x : V) (Φ : List (WalkStep ι V) → ℝ≥0∞) :
    W.lexpectLifetimes 0 x Φ = Φ [] := by
  rw [KilledWalk.lexpectLifetimes, tsum_eq_single []]
  · simp [KilledWalk.lifetimesWeight]
  · rintro (_ | ⟨l, L⟩) h
    · exact absurd rfl h
    · simp [KilledWalk.lifetimesWeight]

theorem lexpectLifetimes_succ (q : ℕ) (x : V) (Φ : List (WalkStep ι V) → ℝ≥0∞) :
    W.lexpectLifetimes (q + 1) x Φ =
      W.lexpect x fun l =>
        W.lexpectLifetimes q (WalkPath.endpoint x l) fun l' => Φ (l ++ l') := by
  rw [KilledWalk.lexpectLifetimes, tsum_list, KilledWalk.lexpect]
  simp only [KilledWalk.lifetimesWeight, zero_mul, zero_add]
  refine tsum_congr fun l => ?_
  rw [KilledWalk.lexpectLifetimes, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun L => by rw [List.flatten_cons, mul_assoc]

theorem lexpectLifetimes_succ' (q : ℕ) (x : V) (Φ : List (WalkStep ι V) → ℝ≥0∞) :
    W.lexpectLifetimes (q + 1) x Φ =
      W.lexpectLifetimes q x fun l =>
        W.lexpect (WalkPath.endpoint x l) fun l' => Φ (l ++ l') := by
  induction q generalizing x Φ with
  | zero =>
    rw [lexpectLifetimes_succ, lexpectLifetimes_zero]
    simp only [lexpectLifetimes_zero, List.append_nil, List.nil_append, WalkPath.endpoint]
  | succ q ih =>
    rw [lexpectLifetimes_succ, lexpectLifetimes_succ]
    refine congrArg _ (funext fun l => ?_)
    rw [ih]
    simp only [endpoint_append, List.append_assoc]

end HDHC.WalkW2
