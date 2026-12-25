module

public import HDHC.Defs.Walk.SanityChain
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Reversal, splitting and weights of killed paths

Helpers for `HDHC.WalkInvariance.Stmt`, used also for the other statements on the walk:

* reversal of a path is an involution (`WalkW2.revEquiv`);
* the reversed walk is admissible, and `m_x w_x(l)` is symmetric under reversal
  (`WalkW2.mass_mul_pathWeight`);
* the weight of a path factors at every cut (`WalkW2.pathWeight_append`);
* a sum over pairs of paths is a sum over the cuts of one path (`WalkW2.tsum_tsum_append`);
* the sum of `g` over the positions is `R_t g` divided by the killing probability
  (`WalkW2.lexpect_occupation`);
* the real resolvent is bounded by the resolvent of the absolute value
  (`WalkW2.abs_resolvent_le`).
-/

public section

open scoped ENNReal NNReal

namespace HDHC.WalkW2

variable {ι V : Type*}

/-! ## Operations on paths -/

theorem endpoint_append (x : V) (l l' : List (WalkStep ι V)) :
    WalkPath.endpoint x (l ++ l') = WalkPath.endpoint (WalkPath.endpoint x l) l' := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih => exact ih s.2

theorem endpoint_reverse (x : V) (l : List (WalkStep ι V)) :
    WalkPath.endpoint (WalkPath.endpoint x l) (WalkPath.reverse x l) = x := by
  cases l with
  | nil => rfl
  | cons s l =>
    change WalkPath.endpoint _ (WalkPath.reverse s.2 l ++ [(s.1, x)]) = x
    rw [endpoint_append]
    rfl

theorem reverse_append (x : V) (l l' : List (WalkStep ι V)) :
    WalkPath.reverse x (l ++ l') =
      WalkPath.reverse (WalkPath.endpoint x l) l' ++ WalkPath.reverse x l := by
  induction l generalizing x with
  | nil => simp [WalkPath.reverse, WalkPath.endpoint]
  | cons s l ih =>
    change WalkPath.reverse s.2 (l ++ l') ++ [(s.1, x)] = _
    rw [ih]
    simp [WalkPath.reverse, WalkPath.endpoint]

theorem reverse_reverse (x : V) (l : List (WalkStep ι V)) :
    WalkPath.reverse (WalkPath.endpoint x l) (WalkPath.reverse x l) = l := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    change WalkPath.reverse (WalkPath.endpoint s.2 l) (WalkPath.reverse s.2 l ++ [(s.1, x)]) = _
    rw [reverse_append, ih, endpoint_reverse]
    rfl

/-- Reversal of paths together with their start, an involution. -/
@[expose] def revEquiv : V × List (WalkStep ι V) ≃ V × List (WalkStep ι V) where
  toFun p := (WalkPath.endpoint p.1 p.2, WalkPath.reverse p.1 p.2)
  invFun p := (WalkPath.endpoint p.1 p.2, WalkPath.reverse p.1 p.2)
  left_inv _ := Prod.ext (endpoint_reverse _ _) (reverse_reverse _ _)
  right_inv _ := Prod.ext (endpoint_reverse _ _) (reverse_reverse _ _)

/-- The pairs of lists are the lists with a cut. -/
@[expose] def cutEquiv (α : Type*) : (Σ l : List α, Fin (l.length + 1)) ≃ List α × List α where
  toFun p := (p.1.take p.2, p.1.drop p.2)
  invFun q := ⟨q.1 ++ q.2, ⟨q.1.length, by rw [List.length_append]; omega⟩⟩
  left_inv := by
    rintro ⟨l, i, hi⟩
    have h : (l.take i).length = i := by rw [List.length_take]; omega
    refine Sigma.ext (List.take_append_drop i l) ((Fin.heq_ext_iff ?_).2 h)
    change (l.take i ++ l.drop i).length + 1 = l.length + 1
    rw [List.take_append_drop]
  right_inv := fun ⟨a, b⟩ => by simp

/-- A sum over pairs of lists is the sum over all lists of the sum over their cuts. -/
theorem tsum_tsum_append {α : Type*} (f : List α → List α → ℝ≥0∞) :
    ∑' (a : List α) (b : List α), f a b =
      ∑' l : List α, ∑ i ∈ Finset.range (l.length + 1), f (l.take i) (l.drop i) := by
  rw [← ENNReal.tsum_prod' (f := fun q : List α × List α => f q.1 q.2),
    ← (cutEquiv α).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun l => ?_
  rw [tsum_fintype]
  exact Fin.sum_univ_eq_sum_range (fun i => f (l.take i) (l.drop i)) (l.length + 1)

/-- The sum over the positions is the sum over the ends of the initial pieces. -/
theorem sum_map_positions {M : Type*} [AddCommMonoid M] (g : V → M) (x : V)
    (l : List (WalkStep ι V)) :
    ((WalkPath.positions x l).map g).sum =
      ∑ i ∈ Finset.range (l.length + 1), g (WalkPath.endpoint x (l.take i)) := by
  induction l generalizing x with
  | nil => simp [WalkPath.positions, WalkPath.endpoint]
  | cons s l ih =>
    have h : ((WalkPath.positions x (s :: l)).map g).sum =
        g x + ((WalkPath.positions s.2 l).map g).sum := by
      simp [WalkPath.positions]
    rw [h, ih, List.length_cons, Finset.sum_range_succ' _ (l.length + 1), add_comm]
    rfl

/-! ## Weights -/

variable {W : KilledWalk ι V}

theorem isAdmissible_transpose (hW : W.IsAdmissible) : W.transpose.IsAdmissible where
  regular :=
    { finite_out := hW.regular.finite_in
      finite_in := hW.regular.finite_out
      rate_self := hW.regular.rate_self
      balance := fun x => (hW.regular.balance x).symm }
  mass_pos := hW.mass_pos
  clock_pos := hW.clock_pos
  time_pos := hW.time_pos
  rate_le := fun x => (hW.regular.balance x).symm.trans_le (hW.rate_le x)

/-- Detailed balance between the walk and the reversed walk, one step. -/
theorem mass_mul_stepWeight (hW : W.IsAdmissible) (x : V) (s : WalkStep ι V) :
    ENNReal.ofReal (W.mass x) * W.stepWeight x s =
      ENNReal.ofReal (W.mass s.2) * W.transpose.stepWeight s.2 (s.1, x) := by
  obtain ⟨c, y⟩ := s
  have h : ∀ z, ENNReal.ofReal (W.mass z) ≠ 0 := fun z =>
    (ENNReal.ofReal_pos.2 (hW.mass_pos z)).ne'
  have h' : ∀ z, ENNReal.ofReal (W.mass z) ≠ ∞ := fun z => ENNReal.ofReal_ne_top
  cases c with
  | none =>
    by_cases hy : y = x
    · subst hy
      simp only [KilledWalk.stepWeight, KilledWalk.transpose, ite_true]
      rw [hW.regular.balance y]
    · simp [KilledWalk.stepWeight, hy, Ne.symm hy]
  | some c =>
    have key : ∀ z (r : ℝ≥0∞), ENNReal.ofReal (W.mass z) *
        (r / ENNReal.ofReal (W.clock * W.mass z)) = r / ENNReal.ofReal W.clock := fun z r => by
      rw [ENNReal.ofReal_mul hW.clock_pos.le, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inr (h' z)) (Or.inr (h z))]
      calc _ = r * (ENNReal.ofReal W.clock)⁻¹ *
            (ENNReal.ofReal (W.mass z) * (ENNReal.ofReal (W.mass z))⁻¹) := by ring
        _ = _ := by rw [ENNReal.mul_inv_cancel (h z) (h' z), mul_one]
    simp only [KilledWalk.stepWeight, KilledWalk.transpose, RateNetwork.transpose]
    rw [key, key]

/-- The weight of the steps of a path without the killing at its end. -/
@[expose] noncomputable def stemWeight (W : KilledWalk ι V) : V → List (WalkStep ι V) → ℝ≥0∞
  | _, [] => 1
  | x, s :: l => ENNReal.ofReal W.theta * W.stepWeight x s * stemWeight W s.2 l

theorem pathWeight_append (x : V) (l l' : List (WalkStep ι V)) :
    W.pathWeight x (l ++ l') =
      stemWeight W x l * W.pathWeight (WalkPath.endpoint x l) l' := by
  induction l generalizing x with
  | nil => simp [stemWeight, WalkPath.endpoint]
  | cons s l ih =>
    change _ * _ * W.pathWeight s.2 (l ++ l') = _ * _ * _ * _
    rw [ih]
    simp only [WalkPath.endpoint]
    ring

theorem pathWeight_eq_stemWeight (x : V) (l : List (WalkStep ι V)) :
    W.pathWeight x l = stemWeight W x l * ENNReal.ofReal (1 - W.theta) := by
  have h := pathWeight_append (W := W) x l []
  rwa [List.append_nil] at h

/-- Reversal of a path: `m_x w_x(l) = m_y w^T_y(l^T)`, `y` the end of `l`. -/
theorem mass_mul_pathWeight (hW : W.IsAdmissible) (x : V) (l : List (WalkStep ι V)) :
    ENNReal.ofReal (W.mass x) * W.pathWeight x l =
      ENNReal.ofReal (W.mass (WalkPath.endpoint x l)) *
        W.transpose.pathWeight (WalkPath.endpoint x l) (WalkPath.reverse x l) := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    have e1 : W.transpose.pathWeight (WalkPath.endpoint s.2 l) (WalkPath.reverse s.2 l) =
        stemWeight W.transpose (WalkPath.endpoint s.2 l) (WalkPath.reverse s.2 l) *
          ENNReal.ofReal (1 - W.theta) := pathWeight_eq_stemWeight _ _
    have e2 := ih s.2
    rw [e1] at e2
    change _ * (ENNReal.ofReal W.theta * W.stepWeight x s * W.pathWeight s.2 l) =
      ENNReal.ofReal (W.mass (WalkPath.endpoint s.2 l)) *
        W.transpose.pathWeight (WalkPath.endpoint s.2 l) (WalkPath.reverse s.2 l ++ [(s.1, x)])
    rw [pathWeight_append, endpoint_reverse]
    change _ = _ * (_ * (ENNReal.ofReal W.theta * W.transpose.stepWeight s.2 (s.1, x) *
      ENNReal.ofReal (1 - W.theta)))
    calc _ = ENNReal.ofReal W.theta * (ENNReal.ofReal (W.mass x) * W.stepWeight x s) *
          W.pathWeight s.2 l := by ring
      _ = ENNReal.ofReal W.theta * W.transpose.stepWeight s.2 (s.1, x) *
          (ENNReal.ofReal (W.mass s.2) * W.pathWeight s.2 l) := by
        rw [mass_mul_stepWeight hW]; ring
      _ = _ := by rw [e2]; ring

/-! ## The occupation of a path -/

/-- `𝔼_x Σ_{i ≤ N} g(X_i) = (1 - θ)⁻¹ 𝔼_x g(X_N)`, with `(1 - θ)⁻¹ = (κ + μ) t`. -/
theorem lexpect_occupation (hW : W.IsAdmissible) (g : V → ℝ≥0∞) (x : V) :
    W.lexpect x (fun l => ((WalkPath.positions x l).map g).sum) =
      ENNReal.ofReal ((W.clock + 1 / W.time) * W.time) * W.lresolvent g x := by
  have hθ := (KilledWalk.theta_mem hW).2
  have key : W.lexpect x (fun l => ((WalkPath.positions x l).map g).sum) =
      ∑' a : List (WalkStep ι V), stemWeight W x a * g (WalkPath.endpoint x a) := by
    have h : ∀ a : List (WalkStep ι V), stemWeight W x a * g (WalkPath.endpoint x a) =
        ∑' b : List (WalkStep ι V),
          W.pathWeight x (a ++ b) * g (WalkPath.endpoint x a) := fun a => by
      simp only [pathWeight_append]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, KilledWalk.tsum_pathWeight hW, mul_one]
    rw [tsum_congr h, tsum_tsum_append]
    refine tsum_congr fun l => ?_
    dsimp only
    rw [sum_map_positions, Finset.mul_sum]
    simp only [List.take_append_drop]
  have hR : W.lresolvent g x = ENNReal.ofReal (1 - W.theta) *
      ∑' a : List (WalkStep ι V), stemWeight W x a * g (WalkPath.endpoint x a) := by
    rw [← ENNReal.tsum_mul_left, KilledWalk.lresolvent, KilledWalk.lexpect]
    exact tsum_congr fun a => by rw [pathWeight_eq_stemWeight]; ring
  have h1 : (W.clock + 1 / W.time) * W.time * (1 - W.theta) = 1 := by
    have ht := hW.time_pos
    have hc := hW.clock_pos
    have : W.clock + 1 / W.time ≠ 0 := by positivity
    unfold KilledWalk.theta
    field_simp
    ring
  have h0 : 0 ≤ (W.clock + 1 / W.time) * W.time := by
    have ht := hW.time_pos
    have hc := hW.clock_pos
    positivity
  rw [key, hR, ← mul_assoc, ← ENNReal.ofReal_mul h0, h1, ENNReal.ofReal_one, one_mul]

/-! ## The real resolvent -/

theorem pathWeight_ne_top (hW : W.IsAdmissible) (x : V) (l : List (WalkStep ι V)) :
    W.pathWeight x l ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [KilledWalk.tsum_pathWeight hW x]; exact ENNReal.one_ne_top)
    (ENNReal.le_tsum l)

theorem enorm_toReal_mul (hW : W.IsAdmissible) (x : V) (l : List (WalkStep ι V)) (r : ℝ) :
    ‖(W.pathWeight x l).toReal * r‖ₑ = W.pathWeight x l * ENNReal.ofReal |r| := by
  rw [enorm_mul, Real.enorm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (pathWeight_ne_top hW x l), Real.enorm_eq_ofReal_abs]

/-- The expectation of an integrable function converges absolutely. -/
theorem summable_expect (hW : W.IsAdmissible) (x : V) {Φ : List (WalkStep ι V) → ℝ}
    (h : W.Integrable x Φ) : Summable fun l => (W.pathWeight x l).toReal * Φ l := by
  refine Summable.of_enorm (ne_of_lt ?_)
  simp only [enorm_toReal_mul hW]
  exact h

theorem abs_expect_le (hW : W.IsAdmissible) (x : V) (Φ : List (WalkStep ι V) → ℝ) :
    |W.expect x Φ| ≤ (W.lexpect x fun l => ENNReal.ofReal |Φ l|).toReal := by
  by_cases h : W.Integrable x Φ
  · have h1 : ‖W.expect x Φ‖ₑ ≤ W.lexpect x fun l => ENNReal.ofReal |Φ l| := by
      refine (enorm_tsum_le_tsum_enorm).trans_eq (tsum_congr fun l => ?_)
      exact enorm_toReal_mul hW x l (Φ l)
    have h2 := ENNReal.toReal_mono (ne_of_lt h) h1
    rwa [toReal_enorm, Real.norm_eq_abs] at h2
  · have h0 : W.expect x Φ = 0 := by
      refine tsum_eq_zero_of_not_summable fun hs => h ?_
      have h3 : ∑' l, ‖(W.pathWeight x l).toReal * Φ l‖ₑ ≠ ∞ := by
        have := hs.abs.tsum_ofReal_ne_top
        simpa only [Real.enorm_eq_ofReal_abs] using this
      simp only [enorm_toReal_mul hW] at h3
      exact lt_top_iff_ne_top.2 h3
    rw [h0, abs_zero]
    exact ENNReal.toReal_nonneg

theorem abs_resolvent_le (hW : W.IsAdmissible) (g : V → ℝ) (x : V) :
    |W.resolvent g x| ≤ (W.lresolvent (fun y => ENNReal.ofReal |g y|) x).toReal :=
  abs_expect_le hW x _

end HDHC.WalkW2
