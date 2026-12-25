module

public import HDHC.Proofs.Walk.WalkRecord.Run
public import HDHC.Defs.Walk.SanityChain
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The weights of the moves of a walk

Helpers for `WalkRecord`: the law of one move of a walk with several lifetimes, and the identity
between the product of these weights and `KilledWalk.lifetimesWeight`.
-/

public section

open scoped ENNReal NNReal

namespace HDHC

namespace WalkRecord

variable {ι V : Type*}

/-- The law of one move at `y`: the current lifetime ends, or the walk makes the step `a`. -/
@[expose] noncomputable def moveWeight (W : KilledWalk ι V) (y : V) : Option (WalkStep ι V) → ℝ≥0∞
  | none => ENNReal.ofReal (1 - W.theta)
  | some a => ENNReal.ofReal W.theta * W.stepWeight y a

theorem tsum_moveWeight {W : KilledWalk ι V} (hW : W.IsAdmissible) (y : V) :
    ∑' m, moveWeight W y m = 1 := by
  obtain ⟨h0, h1⟩ := KilledWalk.theta_mem hW
  rw [tsum_option_ennreal]
  simp only [moveWeight]
  rw [ENNReal.tsum_mul_left, KilledWalk.tsum_stepWeight hW, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.2 h1.le) h0.le, sub_add_cancel, ENNReal.ofReal_one]

theorem movesWeight_append (w : V → Option (WalkStep ι V) → ℝ≥0∞) (s : RunState ι V)
    (a b : List (Option (WalkStep ι V))) :
    movesWeight w s (a ++ b) = movesWeight w s a * movesWeight w (runMoves s a) b := by
  induction a generalizing s with
  | nil => simp [movesWeight, runMoves]
  | cons m a ih =>
    rw [List.cons_append, movesWeight, movesWeight, ih, mul_assoc]
    rfl

theorem movesWeight_lifetime (W : KilledWalk ι V) {r : ℕ} (hr : r ≠ 0) (y : V)
    (cur l : List (WalkStep ι V)) (done : List (List (WalkStep ι V))) :
    movesWeight (moveWeight W) (r, y, cur, done) (l.map some ++ [none]) = W.pathWeight y l := by
  induction l generalizing y cur with
  | nil => simp [movesWeight, moveWeight, KilledWalk.pathWeight]
  | cons a l ih =>
    have h : nextState (r, y, cur, done) (some a) = (r, a.2, cur ++ [a], done) := by
      simp [nextState, hr]
    rw [List.map_cons, List.cons_append, movesWeight, h, ih, KilledWalk.pathWeight]
    rfl

theorem movesWeight_movesOf (W : KilledWalk ι V) (x : V) (L done : List (List (WalkStep ι V))) :
    movesWeight (moveWeight W) (L.length, x, [], done) (movesOf L) =
      W.lifetimesWeight L.length x L := by
  induction L generalizing x done with
  | nil => simp [movesOf, movesWeight, KilledWalk.lifetimesWeight]
  | cons l L ih =>
    have h0 : (l :: L).length ≠ 0 := by simp
    have h : runMoves ((l :: L).length, x, [], done) (l.map some ++ [none]) =
        (L.length, WalkPath.endpoint x l, [], done ++ [l]) := by
      rw [runMoves, List.foldl_append]
      change runMoves (runMoves _ _) _ = _
      rw [runMoves_map_some h0]
      simp [runMoves, nextState]
    have h' : movesOf (l :: L) = (l.map some ++ [none]) ++ movesOf L := by
      simp [movesOf]
    rw [h', movesWeight_append, movesWeight_lifetime W h0, h, ih]
    rfl

theorem lifetimesWeight_of_ne (W : KilledWalk ι V) {q : ℕ} {x : V}
    {L : List (List (WalkStep ι V))} (h : L.length ≠ q) : W.lifetimesWeight q x L = 0 := by
  induction q generalizing x L with
  | zero =>
    cases L with
    | nil => exact absurd rfl h
    | cons l L => rfl
  | succ q ih =>
    cases L with
    | nil => rfl
    | cons l L =>
      rw [KilledWalk.lifetimesWeight, ih (fun e => h (congrArg Nat.succ e)), mul_zero]

/-- The law of the lists of lifetimes, their number drawn with `ρ`, has total weight one. -/
theorem tsum_length_mul_lifetimesWeight {W : KilledWalk ι V} (hW : W.IsAdmissible)
    {ρ : ℕ → ℝ≥0∞} (hρ : ∑' q, ρ q = 1) (x : V) :
    ∑' L : List (List (WalkStep ι V)), ρ L.length * W.lifetimesWeight L.length x L = 1 := by
  have h : ∀ L : List (List (WalkStep ι V)),
      ρ L.length * W.lifetimesWeight L.length x L = ∑' q, ρ q * W.lifetimesWeight q x L := by
    intro L
    refine (tsum_eq_single (f := fun q => ρ q * W.lifetimesWeight q x L) L.length
      fun q hq => ?_).symm
    rw [lifetimesWeight_of_ne W hq.symm, mul_zero]
  rw [tsum_congr h, ENNReal.tsum_comm, ← hρ]
  refine tsum_congr fun q => ?_
  rw [ENNReal.tsum_mul_left, KilledWalk.tsum_lifetimesWeight hW, mul_one]

theorem moveWeight_congr {W W' : KilledWalk ι V} {y : V} (hclock : W.clock = W'.clock)
    (htime : W.time = W'.time) (hmass : W.mass y = W'.mass y)
    (hrate : ∀ c z, W.net.rate c y z = W'.net.rate c y z) :
    moveWeight W y = moveWeight W' y := by
  have hθ : W.theta = W'.theta := by simp only [KilledWalk.theta, hclock, htime]
  have htot : W.net.totalRate y = W'.net.totalRate y :=
    tsum_congr fun e => by rw [hrate]
  funext m
  match m with
  | none => simp only [moveWeight, hθ]
  | some (some c, z) => simp only [moveWeight, KilledWalk.stepWeight, hθ, hclock, hmass, hrate]
  | some (none, z) => simp only [moveWeight, KilledWalk.stepWeight, hθ, hclock, hmass, htot]

theorem measurable_moveWeight [Countable ι] [Countable V] {Z : Type*} [MeasurableSpace Z]
    {W : Z → KilledWalk ι V} {κ t : ℝ} (hk : ∀ z, (W z).clock = κ ∧ (W z).time = t)
    (hrate : ∀ c x y, Measurable fun z => (W z).net.rate c x y)
    (hmass : ∀ x, Measurable fun z => (W z).mass x) (y : V) (m : Option (WalkStep ι V)) :
    Measurable fun z => moveWeight (W z) y m := by
  classical
  have hθ : ∀ z, (W z).theta = κ / (κ + 1 / t) := fun z => by
    simp only [KilledWalk.theta, (hk z).1, (hk z).2]
  have hden : Measurable fun z => ENNReal.ofReal (κ * (W z).mass y) :=
    ((hmass y).const_mul κ).ennreal_ofReal
  have htot : Measurable fun z => (W z).net.totalRate y :=
    Measurable.tsum fun e => (hrate _ _ _).coe_nnreal_ennreal
  match m with
  | none =>
    simp only [moveWeight, hθ]
    exact measurable_const
  | some (some c, x) =>
    simp only [moveWeight, KilledWalk.stepWeight, hθ, (hk _).1]
    exact ((hrate _ _ _).coe_nnreal_ennreal.div hden).const_mul _
  | some (none, x) =>
    simp only [moveWeight, KilledWalk.stepWeight, hθ, (hk _).1]
    split_ifs
    · exact (measurable_const.sub (htot.div hden)).const_mul _
    · exact measurable_const

end WalkRecord

end HDHC
