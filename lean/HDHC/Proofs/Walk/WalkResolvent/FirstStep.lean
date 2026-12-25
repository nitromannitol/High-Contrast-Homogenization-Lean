module

public import HDHC.Proofs.Walk.WalkInvariance.Paths
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# The first step of the killed walk

Helpers for `HDHC.WalkResolvent.Stmt`, used also for the other statements on the walk:

* the mean of `v` after one step is `v - 𝖠v / (κ m)` (`WalkW2.tsum_stepWeight_mul`);
* the first-step equations of `R_t`, for functions with values in `[0, ∞]`
  (`WalkW2.lresolvent_eq_step`) and for real functions (`WalkW2.resolvent_eq_step`);
* linearity of the real expectation and its relation to the one with values in `[0, ∞]`.
-/

public section

open scoped ENNReal NNReal

namespace HDHC.WalkW2

variable {ι V : Type*} {W : KilledWalk ι V}

/-! ## One step -/

/-- At `x` only finitely many rates out are not zero: sums against the rates are finite sums. -/
theorem summable_rate_mul (hW : W.IsAdmissible) (x : V) (f : ι × V → ℝ) :
    Summable fun e : ι × V => (W.net.rate e.1 x e.2 : ℝ) * f e := by
  refine summable_of_hasFiniteSupport ((hW.regular.finite_out x).subset fun e he h0 => he ?_)
  simp [h0]

theorem toReal_totalRate (W : KilledWalk ι V) (x : V) :
    (W.net.totalRate x).toReal = ∑' e : ι × V, (W.net.rate e.1 x e.2 : ℝ) := by
  rw [RateNetwork.totalRate, ENNReal.tsum_toReal_eq fun _ => ENNReal.coe_ne_top]
  rfl

theorem totalRate_ne_top (hW : W.IsAdmissible) (x : V) : W.net.totalRate x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hW.rate_le x)

/-- The mean of `v` after one step from `x`. -/
theorem tsum_stepWeight_mul (hW : W.IsAdmissible) (v : V → ℝ) (x : V) :
    Summable (fun s : WalkStep ι V => (W.stepWeight x s).toReal * v s.2) ∧
      ∑' s : WalkStep ι V, (W.stepWeight x s).toReal * v s.2 =
        v x - W.net.op v x / (W.clock * W.mass x) := by
  classical
  have hkm : 0 < W.clock * W.mass x := mul_pos hW.clock_pos (hW.mass_pos x)
  set k := W.clock * W.mass x with hk
  set T := (W.net.totalRate x).toReal with hT
  have hTk : T ≤ k := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hW.rate_le x)
    rwa [ENNReal.toReal_ofReal hkm.le] at h
  have hsome : ∀ (c : ι) (y : V), (W.stepWeight x (some c, y)).toReal =
      (W.net.rate c x y : ℝ) / k := fun c y => by
    simp only [KilledWalk.stepWeight, ← hk, ENNReal.toReal_div, ENNReal.toReal_ofReal hkm.le,
      ENNReal.coe_toReal]
  have hnone : ∀ y : V, (W.stepWeight x (none, y)).toReal = if y = x then 1 - T / k else 0 := by
    intro y
    simp only [KilledWalk.stepWeight, ← hk]
    split_ifs
    · have h1 : W.net.totalRate x / ENNReal.ofReal k ≤ 1 :=
        ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hW.rate_le x)
      rw [ENNReal.toReal_sub_of_le h1 ENNReal.one_ne_top, ENNReal.toReal_one,
        ENNReal.toReal_div, ENNReal.toReal_ofReal hkm.le]
    · rfl
  set f : WalkStep ι V → ℝ := fun s => (W.stepWeight x s).toReal * v s.2 with hf
  have hf1 : HasSum (fun y => f (none, y)) ((1 - T / k) * v x) := by
    have h : (fun y => f (none, y)) = fun y => if y = x then (1 - T / k) * v x else 0 := by
      funext y
      simp only [hf, hnone]
      split_ifs with hy
      · rw [hy]
      · rw [zero_mul]
    rw [h]
    exact hasSum_ite_eq x _
  have h2 : (fun e : ι × V => f (some e.1, e.2)) =
      fun e => (W.net.rate e.1 x e.2 : ℝ) * v e.2 / k := by
    funext e
    simp only [hf, hsome]
    ring
  have hf2 : HasSum (fun e : ι × V => f (some e.1, e.2))
      ((∑' e : ι × V, (W.net.rate e.1 x e.2 : ℝ) * v e.2) / k) := by
    rw [h2]
    exact (summable_rate_mul hW x fun e => v e.2).hasSum.div_const k
  have hinj1 : Function.Injective fun y : V => ((none, y) : WalkStep ι V) := fun a b h =>
    (Prod.ext_iff.1 h).2
  have hinj2 : Function.Injective fun e : ι × V => ((some e.1, e.2) : WalkStep ι V) :=
    fun a b h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact Prod.ext (Option.some_injective _ h1) h2
  have hsum : HasSum f ((1 - T / k) * v x +
      (∑' e : ι × V, (W.net.rate e.1 x e.2 : ℝ) * v e.2) / k) := by
    have a := (hinj1.hasSum_range_iff (f := f)).2 hf1
    have b := (hinj2.hasSum_range_iff (f := f)).2 hf2
    refine a.add_isCompl ?_ b
    refine ⟨Set.disjoint_left.2 ?_, codisjoint_iff.2 (Set.eq_univ_of_forall ?_)⟩
    · rintro s ⟨y, rfl⟩ ⟨e, he⟩
      exact Option.some_ne_none _ (Prod.ext_iff.1 he).1
    · rintro ⟨_ | c, y⟩
      · exact Or.inl ⟨y, rfl⟩
      · exact Or.inr ⟨(c, y), rfl⟩
  refine ⟨hsum.summable, ?_⟩
  have hop : W.net.op v x =
      T * v x - ∑' e : ι × V, (W.net.rate e.1 x e.2 : ℝ) * v e.2 := by
    rw [RateNetwork.op, hT, toReal_totalRate W x, ← tsum_mul_right,
      ← (summable_rate_mul hW x fun _ => v x).tsum_sub (summable_rate_mul hW x fun e => v e.2)]
    exact tsum_congr fun e => by ring
  rw [hsum.tsum_eq, hop]
  field_simp
  ring

/-! ## First-step equations of the resolvent -/

theorem lresolvent_eq_step (W : KilledWalk ι V) (g : V → ℝ≥0∞) (x : V) :
    W.lresolvent g x = ENNReal.ofReal (1 - W.theta) * g x +
      ENNReal.ofReal W.theta * ∑' s : WalkStep ι V, W.stepWeight x s * W.lresolvent g s.2 := by
  rw [KilledWalk.lresolvent, KilledWalk.lexpect_eq]
  rfl

/-- A summable series over lists, split at the first element. -/
theorem tsum_list_of_summable {α : Type*} {f : List α → ℝ} (hf : Summable f) :
    ∑' l, f l = f [] + ∑' (s : α) (l : List α), f (s :: l) := by
  classical
  have hinj : Function.Injective fun p : α × List α => p.1 :: p.2 := fun a b h => by
    obtain ⟨h1, h2⟩ := List.cons_eq_cons.1 h
    exact Prod.ext h1 h2
  rw [hf.tsum_eq_add_tsum_ite []]
  congr 1
  refine Eq.trans ?_ (hf.comp_injective hinj).tsum_prod
  refine (hinj.tsum_eq (f := fun l => if l = [] then 0 else f l) ?_).symm.trans
    (tsum_congr fun p => by simp)
  rintro (_ | ⟨s, l⟩) h
  · simp at h
  · exact ⟨(s, l), rfl⟩

/-- The first-step equation of the real resolvent, at a point where it converges. -/
theorem resolvent_eq_step (hW : W.IsAdmissible) (g : V → ℝ) (x : V)
    (h : W.lresolvent (fun y => ENNReal.ofReal |g y|) x < ∞) :
    W.resolvent g x = (1 - W.theta) * g x +
      W.theta * ∑' s : WalkStep ι V, (W.stepWeight x s).toReal * W.resolvent g s.2 := by
  obtain ⟨h0, h1⟩ := KilledWalk.theta_mem hW
  have hs : Summable fun l => (W.pathWeight x l).toReal * g (WalkPath.endpoint x l) :=
    summable_expect hW x (Φ := fun l => g (WalkPath.endpoint x l)) h
  rw [KilledWalk.resolvent, KilledWalk.expect, tsum_list_of_summable hs, ← tsum_mul_left]
  congr 1
  · rw [KilledWalk.pathWeight, ENNReal.toReal_ofReal (by linarith only [h1])]
    rfl
  · refine tsum_congr fun s => ?_
    rw [KilledWalk.resolvent, KilledWalk.expect, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [KilledWalk.pathWeight, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal h0.le, WalkPath.endpoint]
    ring

/-- `(𝖠 + μ m) R_t g = μ m g`. -/
theorem op_resolvent (hW : W.IsAdmissible) (g : V → ℝ) (x : V)
    (h : W.lresolvent (fun y => ENNReal.ofReal |g y|) x < ∞) :
    W.net.op (W.resolvent g) x + 1 / W.time * W.mass x * W.resolvent g x =
      1 / W.time * W.mass x * g x := by
  have e := resolvent_eq_step hW g x h
  rw [(tsum_stepWeight_mul hW (W.resolvent g) x).2, KilledWalk.theta] at e
  have ht := hW.time_pos
  have hc := hW.clock_pos
  have hm := hW.mass_pos x
  have hs : W.clock + 1 / W.time ≠ 0 := by positivity
  have hs' : W.clock * W.time + 1 ≠ 0 := by positivity
  field_simp at e ⊢
  linear_combination e

/-! ## The real expectation -/

theorem expect_eq_toReal (hW : W.IsAdmissible) (x : V) {Φ : List (WalkStep ι V) → ℝ}
    (h : ∀ l, 0 ≤ Φ l) :
    W.expect x Φ = (W.lexpect x fun l => ENNReal.ofReal (Φ l)).toReal := by
  rw [KilledWalk.lexpect, ENNReal.tsum_toReal_eq fun l =>
    ENNReal.mul_ne_top (pathWeight_ne_top hW x l) ENNReal.ofReal_ne_top]
  exact tsum_congr fun l => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h l)]

theorem expect_sub (hW : W.IsAdmissible) (x : V) {Φ Ψ : List (WalkStep ι V) → ℝ}
    (hΦ : W.Integrable x Φ) (hΨ : W.Integrable x Ψ) :
    W.expect x (fun l => Φ l - Ψ l) = W.expect x Φ - W.expect x Ψ := by
  rw [KilledWalk.expect, KilledWalk.expect, KilledWalk.expect,
    ← (summable_expect hW x hΦ).tsum_sub (summable_expect hW x hΨ)]
  exact tsum_congr fun l => mul_sub _ _ _

theorem expect_add (hW : W.IsAdmissible) (x : V) {Φ Ψ : List (WalkStep ι V) → ℝ}
    (hΦ : W.Integrable x Φ) (hΨ : W.Integrable x Ψ) :
    W.expect x (fun l => Φ l + Ψ l) = W.expect x Φ + W.expect x Ψ := by
  rw [KilledWalk.expect, KilledWalk.expect, KilledWalk.expect,
    ← (summable_expect hW x hΦ).tsum_add (summable_expect hW x hΨ)]
  exact tsum_congr fun l => mul_add _ _ _

theorem expect_const_mul (x : V) (a : ℝ) (Φ : List (WalkStep ι V) → ℝ) :
    W.expect x (fun l => a * Φ l) = a * W.expect x Φ := by
  rw [KilledWalk.expect, KilledWalk.expect, ← tsum_mul_left]
  exact tsum_congr fun l => by ring

theorem expect_const (hW : W.IsAdmissible) (x : V) (a : ℝ) : W.expect x (fun _ => a) = a := by
  have h1 : ∑' l, (W.pathWeight x l).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun l => pathWeight_ne_top hW x l,
      KilledWalk.tsum_pathWeight hW, ENNReal.toReal_one]
  rw [KilledWalk.expect, tsum_mul_right, h1, one_mul]

/-- A bounded function is integrable, with `[0, ∞]`-resolvent bounded by the same constant. -/
theorem lresolvent_le_const (hW : W.IsAdmissible) {g : V → ℝ≥0∞} {b : ℝ≥0∞} (h : ∀ y, g y ≤ b)
    (x : V) : W.lresolvent g x ≤ b := by
  refine (ENNReal.tsum_le_tsum fun l => mul_le_mul_right (h _) _).trans_eq ?_
  rw [ENNReal.tsum_mul_right, KilledWalk.tsum_pathWeight hW, one_mul]

end HDHC.WalkW2
