module

public import HDHC.Defs.Walk.SanityChain
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# First-step equations and the second moment of an occupation number

Helpers for `WalkMark`: the first-step equation for the expectation of a real function, and `𝔼_x N²
≤ 2 C 𝔼_x N` for `N = Σ_{i ≤ N} 1_D(X_i)` if `sup_x 𝔼_x N ≤ C`.
-/

public section

open scoped ENNReal NNReal

namespace HDHC

namespace WalkMark

variable {ι V : Type*} {W : KilledWalk ι V}

/-! ## The transition probabilities -/

theorem stepWeight_ne_top (hW : W.IsAdmissible) (x : V) (s : WalkStep ι V) :
    W.stepWeight x s ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.le_tsum s).trans_eq (KilledWalk.tsum_stepWeight hW x))

theorem pathWeight_ne_top (hW : W.IsAdmissible) (x : V) (l : List (WalkStep ι V)) :
    W.pathWeight x l ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.le_tsum l).trans_eq (KilledWalk.tsum_pathWeight hW x))

/-- The jumps out of `x` that have a nonzero rate. -/
noncomputable abbrev jumps (hW : W.IsAdmissible) (x : V) : Finset (ι × V) :=
  (hW.regular.finite_out x).toFinset

theorem tsum_jumps (hW : W.IsAdmissible) (x : V) (F : ι × V → ℝ) :
    ∑' e : ι × V, (W.net.rate e.1 x e.2 : ℝ) * F e =
      ∑ e ∈ jumps hW x, (W.net.rate e.1 x e.2 : ℝ) * F e :=
  tsum_eq_sum fun e he => by
    have h : W.net.rate e.1 x e.2 = 0 := by simpa using he
    rw [h, NNReal.coe_zero, zero_mul]

open Classical in
/-- The steps from `x` that can have a positive probability. -/
noncomputable def stepSet (hW : W.IsAdmissible) (x : V) : Finset (WalkStep ι V) :=
  insert (none, x) ((jumps hW x).image fun e => (some e.1, e.2))

theorem stepWeight_eq_zero (hW : W.IsAdmissible) (x : V) (s : WalkStep ι V)
    (hs : s ∉ stepSet hW x) : W.stepWeight x s = 0 := by
  classical
  obtain ⟨c, y⟩ := s
  cases c with
  | none =>
    have h : y ≠ x := fun h => hs (h ▸ Finset.mem_insert_self _ _)
    simp [KilledWalk.stepWeight, h]
  | some c =>
    have h : W.net.rate c x y = 0 := by
      by_contra h
      exact hs (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(c, y), by simpa using h, rfl⟩))
    simp [KilledWalk.stepWeight, h]

theorem sum_stepSet (hW : W.IsAdmissible) (x : V) (F : WalkStep ι V → ℝ) :
    ∑ s ∈ stepSet hW x, F s = F (none, x) + ∑ e ∈ jumps hW x, F (some e.1, e.2) := by
  classical
  rw [stepSet, Finset.sum_insert (by simp), Finset.sum_image]
  intro a _ b _ h
  simp only [Prod.mk.injEq, Option.some.injEq] at h
  exact Prod.ext h.1 h.2

theorem sum_toReal_stepWeight (hW : W.IsAdmissible) (x : V) :
    ∑ s ∈ stepSet hW x, (W.stepWeight x s).toReal = 1 := by
  have h : ∑' s, W.stepWeight x s = ∑ s ∈ stepSet hW x, W.stepWeight x s :=
    tsum_eq_sum (stepWeight_eq_zero hW x)
  rw [← ENNReal.toReal_sum fun s _ => stepWeight_ne_top hW x s, ← h,
    KilledWalk.tsum_stepWeight hW, ENNReal.toReal_one]

/-! ## Expectations of real functions -/

theorem summable_of_integrable {x : V} {Φ : List (WalkStep ι V) → ℝ}
    (h : W.Integrable x Φ) : Summable fun l => (W.pathWeight x l).toReal * Φ l := by
  refine Summable.of_norm ((ENNReal.summable_toReal h.ne).congr fun l => ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs, abs_mul,
    abs_of_nonneg ENNReal.toReal_nonneg]

theorem hasSum_toReal_pathWeight (hW : W.IsAdmissible) (x : V) :
    HasSum (fun l => (W.pathWeight x l).toReal) 1 := by
  have h := ENNReal.tsum_toReal_eq (pathWeight_ne_top hW x)
  rw [KilledWalk.tsum_pathWeight hW, ENNReal.toReal_one] at h
  rw [h]
  refine (ENNReal.summable_toReal ?_).hasSum
  rw [KilledWalk.tsum_pathWeight hW]
  exact ENNReal.one_ne_top

theorem expect_of_nonneg (hW : W.IsAdmissible) (x : V) {Φ : List (WalkStep ι V) → ℝ}
    (hΦ : ∀ l, 0 ≤ Φ l) :
    W.expect x Φ = (W.lexpect x fun l => ENNReal.ofReal (Φ l)).toReal := by
  rw [KilledWalk.lexpect, ENNReal.tsum_toReal_eq fun l =>
    ENNReal.mul_ne_top (pathWeight_ne_top hW x l) ENNReal.ofReal_ne_top]
  exact tsum_congr fun l => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hΦ l)]

theorem expect_add_const (hW : W.IsAdmissible) {x : V} {Φ : List (WalkStep ι V) → ℝ}
    (h : Summable fun l => (W.pathWeight x l).toReal * Φ l) (c : ℝ) :
    W.expect x (fun l => c + Φ l) = c + W.expect x Φ := by
  have hs := ((hasSum_toReal_pathWeight hW x).mul_right c).add h.hasSum
  rw [one_mul] at hs
  exact (hs.congr_fun fun l => by ring).tsum_eq

theorem expect_sq_add_const (hW : W.IsAdmissible) {x : V} {Φ : List (WalkStep ι V) → ℝ}
    (h : Summable fun l => (W.pathWeight x l).toReal * Φ l)
    (h2 : Summable fun l => (W.pathWeight x l).toReal * Φ l ^ 2) (c : ℝ) :
    W.expect x (fun l => (c + Φ l) ^ 2) =
      c ^ 2 + 2 * c * W.expect x Φ + W.expect x (fun l => Φ l ^ 2) := by
  have hp := hasSum_toReal_pathWeight hW x
  have hs := ((hp.mul_right (c ^ 2)).add (h.hasSum.mul_left (2 * c))).add h2.hasSum
  rw [one_mul] at hs
  exact (hs.congr_fun fun l => by ring).tsum_eq

theorem summable_sq_add_const (hW : W.IsAdmissible) {x : V} {Φ : List (WalkStep ι V) → ℝ}
    (h : Summable fun l => (W.pathWeight x l).toReal * Φ l)
    (h2 : Summable fun l => (W.pathWeight x l).toReal * Φ l ^ 2) (c : ℝ) :
    Summable fun l => (W.pathWeight x l).toReal * (c + Φ l) ^ 2 := by
  have hp := hasSum_toReal_pathWeight hW x
  exact (((hp.summable.mul_right (c ^ 2)).add (h.mul_left (2 * c))).add h2).congr
    fun l => by ring

theorem tsum_list_of_summable {α : Type*} {f : List α → ℝ} (hf : Summable f) :
    ∑' l, f l = f [] + ∑' (s : α) (l : List α), f (s :: l) := by
  classical
  have hinj : Function.Injective fun p : α × List α => p.1 :: p.2 := fun a b h => by
    obtain ⟨h1, h2⟩ := List.cons_eq_cons.1 h
    exact Prod.ext h1 h2
  have h2 : Summable fun p : α × List α => f (p.1 :: p.2) := hf.comp_injective hinj
  rw [hf.tsum_eq_add_tsum_ite [], ← h2.tsum_prod]
  congr 1
  refine (hinj.tsum_eq (f := fun l => if l = [] then 0 else f l) fun l hl => ?_).symm.trans
    (tsum_congr fun p => by simp)
  cases l with
  | nil => simp at hl
  | cons s l => exact ⟨(s, l), rfl⟩

/-- The first-step equation for the expectation of a real function. -/
theorem expect_eq_step (hW : W.IsAdmissible) {x : V} {Φ : List (WalkStep ι V) → ℝ}
    (h : W.Integrable x Φ) :
    W.expect x Φ = (1 - W.theta) * Φ [] + W.theta *
      ∑ s ∈ stepSet hW x, (W.stepWeight x s).toReal * W.expect s.2 fun l => Φ (s :: l) := by
  obtain ⟨h0, h1⟩ := KilledWalk.theta_mem hW
  rw [KilledWalk.expect, tsum_list_of_summable (summable_of_integrable h), KilledWalk.pathWeight,
    ENNReal.toReal_ofReal (sub_nonneg.2 h1.le)]
  have hterm : ∀ (s : WalkStep ι V),
      ∑' l, (W.pathWeight x (s :: l)).toReal * Φ (s :: l) =
        W.theta * ((W.stepWeight x s).toReal * W.expect s.2 fun l => Φ (s :: l)) := fun s => by
    rw [KilledWalk.expect, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [KilledWalk.pathWeight, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal h0.le]
    ring
  rw [tsum_congr hterm, tsum_mul_left]
  congr 2
  exact tsum_eq_sum fun s hs => by rw [stepWeight_eq_zero hW x s hs, ENNReal.toReal_zero, zero_mul]

/-! ## Occupation numbers -/

/-- `Σ_{i=0}^N g(X_i)` for a function with values in `[0, ∞]`. -/
@[expose] def count (g : V → ℝ≥0∞) (x : V) (l : List (WalkStep ι V)) : ℝ≥0∞ :=
  ((WalkPath.positions x l).map g).sum

@[simp] theorem count_nil (g : V → ℝ≥0∞) (x : V) : count (ι := ι) g x [] = g x := by
  simp [count, WalkPath.positions]

@[simp] theorem count_cons (g : V → ℝ≥0∞) (x : V) (s : WalkStep ι V)
    (l : List (WalkStep ι V)) : count g x (s :: l) = g x + count g s.2 l := by
  simp [count, WalkPath.positions]

theorem lexpect_count (hW : W.IsAdmissible) (g : V → ℝ≥0∞) (x : V) :
    W.lexpect x (count g x) = g x + ENNReal.ofReal W.theta *
      ∑' s : WalkStep ι V, W.stepWeight x s * W.lexpect s.2 (count g s.2) := by
  obtain ⟨h0, h1⟩ := KilledWalk.theta_mem hW
  have hadd : ∀ s : WalkStep ι V, W.lexpect s.2 (fun l => count g x (s :: l)) =
      g x + W.lexpect s.2 (count g s.2) := fun s => by
    simp only [count_cons, KilledWalk.lexpect, mul_add]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, KilledWalk.tsum_pathWeight hW, one_mul]
  rw [KilledWalk.lexpect_eq]
  simp only [hadd, mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, KilledWalk.tsum_stepWeight hW, one_mul,
    mul_add, ← add_assoc, count_nil, ← add_mul,
    ← ENNReal.ofReal_add (sub_nonneg.2 h1.le) h0.le, sub_add_cancel, ENNReal.ofReal_one, one_mul]

theorem lexpect_count_sq_le (hW : W.IsAdmissible) {g : V → ℝ≥0∞} (hg : ∀ x, g x = 0 ∨ g x = 1)
    {C : ℝ≥0∞} (hC : ∀ x, W.lexpect x (count g x) ≤ C) (x : V) :
    W.lexpect x (fun l => count g x l ^ 2) ≤ 2 * C * W.lexpect x (count g x) := by
  obtain ⟨h0, h1⟩ := KilledWalk.theta_mem hW
  have htr : ∀ (n : ℕ) (x : V),
      W.lexpect x (fun l => if l.length < n then count g x l ^ 2 else 0) ≤
        2 * C * W.lexpect x (count g x) := by
    intro n
    induction n with
    | zero => intro x; simp [KilledWalk.lexpect]
    | succ n ih =>
      intro x
      set G : V → ℝ≥0∞ := fun y => W.lexpect y (count g y) with hG
      set T := ENNReal.ofReal W.theta * ∑' s : WalkStep ι V, W.stepWeight x s * G s.2 with hT
      have hGx : G x = g x + T := lexpect_count hW g x
      have hsq : g x ^ 2 = g x := by rcases hg x with h | h <;> simp [h]
      have hstep : ∀ s : WalkStep ι V, W.lexpect s.2 (fun l =>
          if (s :: l).length < n + 1 then count g x (s :: l) ^ 2 else 0) ≤
            g x + 2 * g x * G s.2 + 2 * C * G s.2 := fun s => by
        refine le_trans ?_ (add_le_add le_rfl (ih s.2))
        have hp := KilledWalk.tsum_pathWeight hW s.2
        have e : g x + 2 * g x * G s.2 +
              W.lexpect s.2 (fun l => if l.length < n then count g s.2 l ^ 2 else 0) =
            W.lexpect s.2 fun l => g x + 2 * g x * count g s.2 l +
              if l.length < n then count g s.2 l ^ 2 else 0 := by
          simp only [hG, KilledWalk.lexpect, mul_add]
          rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, hp, one_mul,
            ← ENNReal.tsum_mul_left]
          congr 2
          exact tsum_congr fun l => by ring
        rw [e]
        refine ENNReal.tsum_le_tsum fun l => mul_le_mul_right ?_ _
        simp only [List.length_cons, Nat.add_lt_add_iff_right, count_cons]
        split_ifs
        · rw [add_sq, hsq]
        · exact bot_le
      have hle : W.lexpect x (fun l => if l.length < n + 1 then count g x l ^ 2 else 0) ≤
          ENNReal.ofReal (1 - W.theta) * g x + (ENNReal.ofReal W.theta * g x + 2 * g x * T +
            2 * C * T) := by
        rw [KilledWalk.lexpect_eq]
        refine add_le_add (by simp [hsq]) ?_
        refine (mul_le_mul_right (ENNReal.tsum_le_tsum fun s =>
          mul_le_mul_right (hstep s) _) _).trans_eq ?_
        have e : ∀ s : WalkStep ι V,
            W.stepWeight x s * (g x + 2 * g x * G s.2 + 2 * C * G s.2) =
              W.stepWeight x s * g x + 2 * g x * (W.stepWeight x s * G s.2) +
                2 * C * (W.stepWeight x s * G s.2) := fun s => by ring
        rw [tsum_congr e, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
          KilledWalk.tsum_stepWeight hW, one_mul, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hT]
        ring
      refine hle.trans ?_
      have hone : ENNReal.ofReal (1 - W.theta) * g x + ENNReal.ofReal W.theta * g x = g x := by
        rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.2 h1.le) h0.le, sub_add_cancel,
          ENNReal.ofReal_one, one_mul]
      rw [← add_assoc, ← add_assoc, hone]
      change _ ≤ 2 * C * G x
      rcases hg x with h | h
      · rw [hGx, h]
        simp
      · have hC' : 1 + T ≤ C := by
          have := hC x
          change G x ≤ C at this
          rwa [hGx, h] at this
        have h2 : 1 + 2 * T ≤ 2 * C := by
          refine le_trans ?_ (mul_le_mul_right hC' 2)
          rw [mul_add, mul_one]
          exact add_le_add one_le_two le_rfl
        rw [hGx, h, mul_one, mul_add, mul_one]
        exact add_le_add h2 le_rfl
  refine ENNReal.summable.tsum_le_of_sum_le fun F => ?_
  set n := F.sup List.length + 1 with hn
  refine le_trans ?_ (htr n x)
  refine le_trans (Finset.sum_le_sum fun l hl => ?_) (ENNReal.sum_le_tsum F)
  have h : l.length < n := Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hl)
  simp only [ite_eq_left h]
  exact le_rfl

end WalkMark

end HDHC
