module

public import HDHC.Proofs.Walk.WalkInvariance.Lifetimes
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A geometric number of short lifetimes is one long lifetime

Helpers for `HDHC.WalkTrips.Stmt`, clause 1. The joined weight of `g` lifetimes of mean `t₀`, with
`g` geometric of parameter `t₀ / t`, satisfies the recursion of the weight of one lifetime of mean
`t`.
-/

public section

open scoped ENNReal NNReal

namespace HDHC.WalkW2

variable {ι V : Type*} (W : KilledWalk ι V)

/-! ## The joined weight of `q` lifetimes -/

open Classical in
/-- The probability that `q` successive lifetimes from `x`, joined, have the steps `l`. -/
@[expose] noncomputable def joinedWeight : ℕ → V → List (WalkStep ι V) → ℝ≥0∞
  | 0, _, l => if l = [] then 1 else 0
  | q + 1, x, l => ∑ i ∈ Finset.range (l.length + 1),
      W.pathWeight x (l.take i) *
        joinedWeight q (WalkPath.endpoint x (l.take i)) (l.drop i)

theorem lexpectLifetimes_eq_tsum (q : ℕ) (x : V) (Φ : List (WalkStep ι V) → ℝ≥0∞) :
    W.lexpectLifetimes q x Φ = ∑' l, joinedWeight W q x l * Φ l := by
  induction q generalizing x Φ with
  | zero =>
    rw [lexpectLifetimes_zero, tsum_eq_single []]
    · simp [joinedWeight]
    · intro l hl
      simp [joinedWeight, hl]
  | succ q ih =>
    rw [lexpectLifetimes_succ, KilledWalk.lexpect]
    simp only [ih, ← ENNReal.tsum_mul_left]
    rw [tsum_tsum_append]
    refine tsum_congr fun l => ?_
    rw [joinedWeight, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [List.take_append_drop, mul_assoc]

theorem joinedWeight_succ_nil (q : ℕ) (x : V) :
    joinedWeight W (q + 1) x [] = ENNReal.ofReal (1 - W.theta) * joinedWeight W q x [] := by
  simp [joinedWeight, KilledWalk.pathWeight, WalkPath.endpoint]

theorem joinedWeight_succ_cons (q : ℕ) (x : V) (s : WalkStep ι V) (l : List (WalkStep ι V)) :
    joinedWeight W (q + 1) x (s :: l) =
      ENNReal.ofReal (1 - W.theta) * joinedWeight W q x (s :: l) +
        ENNReal.ofReal W.theta * W.stepWeight x s * joinedWeight W (q + 1) s.2 l := by
  rw [joinedWeight, List.length_cons, Finset.sum_range_succ', add_comm, joinedWeight,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.take_succ_cons, List.drop_succ_cons, KilledWalk.pathWeight, WalkPath.endpoint,
    mul_assoc]

theorem joinedWeight_le_one {W : KilledWalk ι V} (hW : W.IsAdmissible) (q : ℕ) (x : V)
    (l : List (WalkStep ι V)) : joinedWeight W q x l ≤ 1 := by
  refine (ENNReal.le_tsum (f := fun l' => joinedWeight W q x l') l).trans_eq ?_
  have h := lexpectLifetimes_eq_tsum W q x fun _ => 1
  simp only [mul_one] at h
  rw [← h, KilledWalk.lexpectLifetimes]
  simp only [mul_one, KilledWalk.tsum_lifetimesWeight hW]

/-! ## The geometric number -/

/-- `ℙ(g = q + 1) = p (1 - p)^q`. -/
@[expose] noncomputable def geomWeight (p : ℝ) (q : ℕ) : ℝ≥0∞ := ENNReal.ofReal (p * (1 - p) ^ q)

theorem geomWeight_add {p : ℝ} (hp1 : p ≤ 1) (q i : ℕ) :
    geomWeight p (q + i) = ENNReal.ofReal ((1 - p) ^ i) * geomWeight p q := by
  have h : 0 ≤ (1 - p) ^ i := pow_nonneg (sub_nonneg.2 hp1) i
  rw [geomWeight, geomWeight, ← ENNReal.ofReal_mul h]
  congr 1
  rw [pow_add]
  ring

theorem tsum_geomWeight {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) : ∑' q, geomWeight p q = 1 := by
  have h1 : 0 ≤ 1 - p := sub_nonneg.2 hp1
  have h : ∀ q, geomWeight p q = ENNReal.ofReal p * ENNReal.ofReal (1 - p) ^ q := fun q => by
    rw [geomWeight, ENNReal.ofReal_mul hp.le, ENNReal.ofReal_pow h1]
  have h2 : 1 - ENNReal.ofReal (1 - p) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h1, sub_sub_cancel]
  rw [tsum_congr h, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, h2,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top]

/-- `ℙ(g > i) = (1 - p)^i`. -/
theorem tsum_geomWeight_tail {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (i : ℕ) :
    ∑' q, (if i ≤ q then geomWeight p q else 0) = ENNReal.ofReal ((1 - p) ^ i) := by
  have hinj : Function.Injective fun k : ℕ => k + i := add_left_injective i
  have h : ∑' q, (if i ≤ q then geomWeight p q else 0) = ∑' k, geomWeight p (k + i) := by
    refine (hinj.tsum_eq (f := fun q => if i ≤ q then geomWeight p q else 0) ?_).symm.trans
      (tsum_congr fun k => ite_eq_left (Nat.le_add_left i k))
    intro q hq
    by_cases hiq : i ≤ q
    · exact ⟨q - i, Nat.sub_add_cancel hiq⟩
    · exact absurd (ite_eq_right hiq) hq
  rw [h]
  simp only [geomWeight_add hp1]
  rw [ENNReal.tsum_mul_left, tsum_geomWeight hp hp1, mul_one]

/-! ## Clause 1 -/

/-- The geometric mixture of the joined weights of lifetimes of mean `t₀` is the weight of one
lifetime of mean `t`. -/
theorem tsum_geomWeight_mul_joinedWeight {W : KilledWalk ι V} (hW : W.IsAdmissible) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (htt : t₀ ≤ W.time) (l : List (WalkStep ι V)) (x : V) :
    ∑' q, geomWeight (t₀ / W.time) q *
        joinedWeight { W with time := t₀ } (q + 1) x l = W.pathWeight x l := by
  set W₀ : KilledWalk ι V := { W with time := t₀ } with hW₀
  set p := t₀ / W.time with hpdef
  have ht := hW.time_pos
  have hc := hW.clock_pos
  have hp : 0 < p := div_pos ht₀ ht
  have hp1 : p ≤ 1 := (div_le_one ht).2 htt
  have hW₀a : W₀.IsAdmissible :=
    { regular := hW.regular, mass_pos := hW.mass_pos, clock_pos := hc, time_pos := ht₀
      rate_le := hW.rate_le }
  obtain ⟨h0, h1⟩ := KilledWalk.theta_mem hW₀a
  obtain ⟨g0, g1⟩ := KilledWalk.theta_mem hW
  set h : V → List (WalkStep ι V) → ℝ≥0∞ := fun x l =>
    ∑' q, geomWeight p q * joinedWeight W₀ (q + 1) x l with hh
  have hfin : ∀ x l, h x l ≠ ∞ := fun x l => by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    refine (ENNReal.tsum_le_tsum fun q =>
      mul_le_mul_right (joinedWeight_le_one hW₀a _ _ _) _).trans_eq ?_
    simp only [mul_one, tsum_geomWeight hp hp1]
  -- the shift of the number of lifetimes
  have hshift : ∀ (x : V) (l : List (WalkStep ι V)),
      ∑' q, geomWeight p q * joinedWeight W₀ q x l =
        ENNReal.ofReal p * joinedWeight W₀ 0 x l + ENNReal.ofReal (1 - p) * h x l := by
    intro x l
    rw [tsum_eq_zero_add' ENNReal.summable]
    congr 1
    · rw [geomWeight, pow_zero, mul_one]
    · rw [hh, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun q => by rw [geomWeight_add hp1, pow_one, mul_assoc]
  -- solving `a = c a + b` for `a`
  have solve : ∀ (a b : ℝ≥0∞) (c : ℝ), 0 ≤ c → c < 1 → a ≠ ∞ → a = ENNReal.ofReal c * a + b →
      a = b / ENNReal.ofReal (1 - c) := by
    intro a b c hc0 hc1 ha e
    have h2 : ENNReal.ofReal (1 - c) * a = b := by
      have h3 : ENNReal.ofReal c * a ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha
      rw [ENNReal.ofReal_sub _ hc0, ENNReal.ofReal_one, ENNReal.sub_mul fun _ _ => ha, one_mul]
      conv_lhs => enter [1]; rw [e]
      exact ENNReal.add_sub_cancel_left h3
    rw [← h2, mul_comm, ENNReal.mul_div_cancel_right
      (ENNReal.ofReal_pos.2 (sub_pos.2 hc1)).ne' ENNReal.ofReal_ne_top]
  set c := (1 - W₀.theta) * (1 - p) with hcdef
  have hc0 : 0 ≤ c := mul_nonneg (by linarith only [h1]) (by linarith only [hp1])
  have hc1 : c < 1 := by
    have : c ≤ 1 - W₀.theta :=
      mul_le_of_le_one_right (by linarith only [h1]) (by linarith only [hp])
    linarith only [this, h0]
  have h1c : 0 < 1 - c := sub_pos.2 hc1
  have htheta : W₀.theta / (1 - c) = W.theta := by
    have e1 : W₀.theta = W.clock * t₀ / (W.clock * t₀ + 1) := by
      change W.clock / (W.clock + 1 / t₀) = _
      field_simp
    have e2 : W.theta = W.clock * W.time / (W.clock * W.time + 1) := by
      rw [KilledWalk.theta]
      field_simp
    have h2 : W.clock * t₀ + 1 ≠ 0 := by positivity
    have h3 : W.clock * W.time + 1 ≠ 0 := by positivity
    rw [div_eq_iff h1c.ne', hcdef, hpdef, e1, e2]
    field_simp
    ring
  have hone : (1 - W₀.theta) * p / (1 - c) = 1 - W.theta := by
    have e : (1 - W₀.theta) * p = 1 - c - W₀.theta := by rw [hcdef]; ring
    rw [e, sub_div, div_self h1c.ne', htheta]
  change h x l = W.pathWeight x l
  induction l generalizing x with
  | nil =>
    have e : h x [] = ENNReal.ofReal c * h x [] + ENNReal.ofReal ((1 - W₀.theta) * p) := by
      have e1 : h x [] = ENNReal.ofReal (1 - W₀.theta) *
          ∑' q, geomWeight p q * joinedWeight W₀ q x [] := by
        rw [hh, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun q => by rw [joinedWeight_succ_nil]; ring
      have e2 : joinedWeight W₀ 0 x [] = 1 := by simp [joinedWeight]
      conv_lhs => rw [e1, hshift, e2, mul_one]
      rw [hcdef, ENNReal.ofReal_mul (by linarith only [h1]),
        ENNReal.ofReal_mul (by linarith only [h1] : 0 ≤ 1 - W₀.theta)]
      ring
    rw [solve _ _ c hc0 hc1 (hfin _ _) e, ← ENNReal.ofReal_div_of_pos h1c, hone,
      KilledWalk.pathWeight]
  | cons s l ih =>
    have e : h x (s :: l) = ENNReal.ofReal c * h x (s :: l) +
        ENNReal.ofReal W₀.theta * W.stepWeight x s * h s.2 l := by
      have e1 : h x (s :: l) = ENNReal.ofReal (1 - W₀.theta) *
          (∑' q, geomWeight p q * joinedWeight W₀ q x (s :: l)) +
          ENNReal.ofReal W₀.theta * W.stepWeight x s * h s.2 l := by
        have hstep : W₀.stepWeight x s = W.stepWeight x s := rfl
        simp only [hh]
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
        exact tsum_congr fun q => by rw [joinedWeight_succ_cons, hstep]; ring
      have e2 : joinedWeight W₀ 0 x (s :: l) = 0 := by simp [joinedWeight]
      conv_lhs => rw [e1, hshift, e2, mul_zero, zero_add]
      rw [hcdef, ENNReal.ofReal_mul (by linarith only [h1] : 0 ≤ 1 - W₀.theta)]
      ring
    rw [solve _ _ c hc0 hc1 (hfin _ _) e, ih, KilledWalk.pathWeight, ← htheta,
      ENNReal.ofReal_div_of_pos h1c, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    ring

end HDHC.WalkW2
