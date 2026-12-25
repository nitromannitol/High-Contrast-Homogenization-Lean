module

public import HDHC.Proofs.Walk.WalkResolvent.FirstStep

/-!
# The probability that the walk leaves a set of terminals

Helper of `HDHC.EllipsoidExit.Stmt`. The function `v(x) = ℙ_x(the path leaves D before it is
killed)` lies between zero and one and solves `(𝖠 + μ m) v = 0` at the terminals of `D`.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace HDHC.H4

variable {ι V : Type*} {W : KilledWalk ι V}

/-- `ℙ_x(some position of the path is outside D)`. -/
noncomputable def exitProb (W : KilledWalk ι V) (D : Set V) (x : V) : ℝ≥0∞ :=
  W.prob x {l | ∃ z ∈ WalkPath.positions x l, z ∉ D}

theorem exitProb_le_one (hW : W.IsAdmissible) (D : Set V) (x : V) : exitProb W D x ≤ 1 := by
  classical
  rw [← KilledWalk.tsum_pathWeight hW x]
  refine ENNReal.tsum_le_tsum fun l => ?_
  refine (mul_le_mul_right ?_ _).trans_eq (mul_one _)
  dsimp only
  split_ifs <;> simp

theorem exitProb_ne_top (hW : W.IsAdmissible) (D : Set V) (x : V) : exitProb W D x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (exitProb_le_one hW D x)

/-- The real function `v` of the exit probabilities. -/
noncomputable def exitFun (W : KilledWalk ι V) (D : Set V) (x : V) : ℝ := (exitProb W D x).toReal

theorem exitFun_nonneg (W : KilledWalk ι V) (D : Set V) (x : V) : 0 ≤ exitFun W D x :=
  ENNReal.toReal_nonneg

theorem exitFun_le_one (hW : W.IsAdmissible) (D : Set V) (x : V) : exitFun W D x ≤ 1 := by
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (exitProb_le_one hW D x)
  rwa [ENNReal.toReal_one] at h

/-- The first-step equation inside `D`. -/
theorem exitProb_eq_step (W : KilledWalk ι V) {D : Set V} {x : V} (hx : x ∈ D) :
    exitProb W D x = ENNReal.ofReal W.theta *
      ∑' s : WalkStep ι V, W.stepWeight x s * exitProb W D s.2 := by
  classical
  rw [exitProb, KilledWalk.prob, KilledWalk.lexpect_eq]
  have h0 : ([] : List (WalkStep ι V)) ∉ {l | ∃ z ∈ WalkPath.positions x l, z ∉ D} := by
    simp [WalkPath.positions, hx]
  rw [ite_eq_right h0, mul_zero, zero_add]
  congr 1
  refine tsum_congr fun s => ?_
  congr 1
  rw [exitProb, KilledWalk.prob]
  congr 1
  funext l
  have e : (l ∈ {l | ∃ z ∈ WalkPath.positions s.2 l, z ∉ D}) ↔
      s :: l ∈ {l | ∃ z ∈ WalkPath.positions x l, z ∉ D} := by
    change (∃ z ∈ s.2 :: l.map Prod.snd, z ∉ D) ↔ ∃ z ∈ x :: s.2 :: l.map Prod.snd, z ∉ D
    rw [List.exists_mem_cons_iff (l := s.2 :: l.map Prod.snd)]
    simp only [hx, not_true_eq_false, false_or]
  by_cases h : l ∈ {l | ∃ z ∈ WalkPath.positions s.2 l, z ∉ D}
  · rw [ite_eq_left h, ite_eq_left (e.1 h)]
  · rw [ite_eq_right h, ite_eq_right (mt e.2 h)]

/-- `(𝖠 + μ m) v = 0` at the terminals of `D`. -/
theorem op_exitFun (hW : W.IsAdmissible) {D : Set V} {x : V} (hx : x ∈ D) :
    W.net.op (exitFun W D) x + W.time⁻¹ * W.mass x * exitFun W D x = 0 := by
  have hfin : ∀ s : WalkStep ι V, W.stepWeight x s * exitProb W D s.2 ≠ ∞ := fun s =>
    ENNReal.mul_ne_top
      (ne_top_of_le_ne_top (by rw [KilledWalk.tsum_stepWeight hW x]; exact ENNReal.one_ne_top)
        (ENNReal.le_tsum s)) (exitProb_ne_top hW D _)
  have h := congrArg ENNReal.toReal (exitProb_eq_step W hx)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (KilledWalk.theta_mem hW).1.le,
    ENNReal.tsum_toReal_eq hfin] at h
  simp only [ENNReal.toReal_mul] at h
  change exitFun W D x = W.theta *
    ∑' s : WalkStep ι V, (W.stepWeight x s).toReal * exitFun W D s.2 at h
  rw [(WalkW2.tsum_stepWeight_mul hW (exitFun W D) x).2, KilledWalk.theta] at h
  have ht := hW.time_pos
  have hc := hW.clock_pos
  have hm := hW.mass_pos x
  have hs : W.clock + 1 / W.time ≠ 0 := by positivity
  have hs' : W.clock * W.time + 1 ≠ 0 := by positivity
  field_simp at h ⊢
  linear_combination h

end HDHC.H4
