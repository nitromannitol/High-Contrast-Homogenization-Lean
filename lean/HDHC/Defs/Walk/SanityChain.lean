module

public import HDHC.Defs.Walk.Chain
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Checks of the discrete chain

The weights of the killed paths have sum one, and the first-step equation of an expectation. The
proofs use only the recursion of `KilledWalk.pathWeight`; this is the pattern for the statements in
`HDHC/Statements/Walk/`.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace HDHC

/-- A sum over `Option α` is the term of `none` plus the sum over `α`. -/
theorem tsum_option_ennreal {α : Type*} (f : Option α → ℝ≥0∞) :
    ∑' o, f o = f none + ∑' a, f (some a) := by
  classical
  rw [ENNReal.tsum_eq_add_tsum_ite none]
  congr 1
  refine (Function.Injective.tsum_eq (Option.some_injective α) ?_).symm.trans
    (tsum_congr fun a => by simp)
  intro o ho
  rcases o with _ | a
  · simp at ho
  · exact ⟨a, rfl⟩

/-- A sum over lists is the term of the empty list plus the sum over the first element and the rest.
-/
theorem tsum_list {α : Type*} (f : List α → ℝ≥0∞) :
    ∑' l, f l = f [] + ∑' (s : α) (l : List α), f (s :: l) := by
  let e : Option (α × List α) ≃ List α :=
    { toFun := fun o => o.elim [] fun p => p.1 :: p.2
      invFun := fun l => match l with
        | [] => none
        | s :: l => some (s, l)
      left_inv := fun o => by rcases o with _ | ⟨s, l⟩ <;> rfl
      right_inv := fun l => by cases l <;> rfl }
  rw [← e.tsum_eq f, tsum_option_ennreal, ENNReal.tsum_prod']
  rfl

namespace KilledWalk

variable {ι V : Type*} (W : KilledWalk ι V)

/-- The transition probabilities from `x` have sum one. -/
theorem tsum_stepWeight {W : KilledWalk ι V} (hW : W.IsAdmissible) (x : V) :
    ∑' s, W.stepWeight x s = 1 := by
  classical
  have hpos : 0 < W.clock * W.mass x := mul_pos hW.clock_pos (hW.mass_pos x)
  have h0 : ENNReal.ofReal (W.clock * W.mass x) ≠ 0 := (ENNReal.ofReal_pos.2 hpos).ne'
  have hle : W.net.totalRate x / ENNReal.ofReal (W.clock * W.mass x) ≤ 1 :=
    ENNReal.div_le_of_le_mul (by simpa using hW.rate_le x)
  have h1 : ∑' y, W.stepWeight x (none, y) =
      1 - W.net.totalRate x / ENNReal.ofReal (W.clock * W.mass x) := by
    simp only [stepWeight]
    exact tsum_ite_eq x _
  have h2 : ∑' (c : ι) (y : V), W.stepWeight x (some c, y) =
      W.net.totalRate x / ENNReal.ofReal (W.clock * W.mass x) := by
    rw [RateNetwork.totalRate, ENNReal.tsum_prod', ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun c => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun y => by rw [stepWeight, ENNReal.div_eq_inv_mul]
  rw [ENNReal.tsum_prod', tsum_option_ennreal, h1, h2, tsub_add_cancel_of_le hle]

/-- The first-step equation. -/
theorem lexpect_eq (x : V) (Φ : List (WalkStep ι V) → ℝ≥0∞) :
    W.lexpect x Φ = ENNReal.ofReal (1 - W.theta) * Φ [] +
      ENNReal.ofReal W.theta *
        ∑' s : WalkStep ι V, W.stepWeight x s * W.lexpect s.2 fun l => Φ (s :: l) := by
  rw [lexpect, tsum_list, ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun s => ?_
  rw [lexpect, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun l => by rw [pathWeight]; ring

theorem theta_mem {W : KilledWalk ι V} (hW : W.IsAdmissible) : 0 < W.theta ∧ W.theta < 1 := by
  have h1 := hW.clock_pos
  have h2 : 0 < 1 / W.time := one_div_pos.2 hW.time_pos
  exact ⟨by unfold theta; positivity, (div_lt_one (by positivity)).2 (by linarith only [h2])⟩

/-- The number of steps is geometric: `ℙ_x(N = n) = (1 - θ) θ^n`. -/
theorem prob_length {W : KilledWalk ι V} (hW : W.IsAdmissible) (n : ℕ) (x : V) :
    W.lexpect x (fun l => if l.length = n then 1 else 0) =
      ENNReal.ofReal (1 - W.theta) * ENNReal.ofReal W.theta ^ n := by
  induction n generalizing x with
  | zero =>
    rw [lexpect_eq]
    simp [lexpect]
  | succ n ih =>
    rw [lexpect_eq]
    simp only [List.length_nil, List.length_cons, Nat.add_right_cancel_iff, ih]
    rw [ENNReal.tsum_mul_right, tsum_stepWeight hW, ite_eq_right (by omega)]
    ring

/-- The weights of the killed paths from `x` have sum one. -/
theorem tsum_pathWeight {W : KilledWalk ι V} (hW : W.IsAdmissible) (x : V) :
    ∑' l, W.pathWeight x l = 1 := by
  obtain ⟨h0, h1⟩ := theta_mem hW
  have h : ∑' l, W.pathWeight x l =
      ∑' (n : ℕ), W.lexpect x (fun l => if l.length = n then 1 else 0) := by
    simp only [lexpect]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun l => ?_
    rw [ENNReal.tsum_mul_left]
    simp
  rw [h]
  simp only [prob_length hW]
  have h2 : ENNReal.ofReal (1 - W.theta) = 1 - ENNReal.ofReal W.theta := by
    rw [ENNReal.ofReal_sub _ h0.le, ENNReal.ofReal_one]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← h2]
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 (by linarith only [h1])).ne'
    ENNReal.ofReal_ne_top

/-- The same for `q` successive lifetimes. -/
theorem tsum_lifetimesWeight {W : KilledWalk ι V} (hW : W.IsAdmissible) (q : ℕ) (x : V) :
    ∑' L, W.lifetimesWeight q x L = 1 := by
  induction q generalizing x with
  | zero => rw [tsum_list]; simp [lifetimesWeight]
  | succ q ih =>
    rw [tsum_list]
    simp only [lifetimesWeight, ENNReal.tsum_mul_left, ih, mul_one, zero_add, tsum_pathWeight hW]

end KilledWalk

end HDHC
