module

public import HDHC.Statements.Walk.WalkResolvent
public import HDHC.Proofs.Walk.WalkResolvent.FirstStep

/-!
# The resolvent of the killed walk: proof

Target `HDHC.WalkResolvent.Stmt`. The equation is the first-step equation. It does not contain the
clock rate, so uniqueness among bounded functions gives independence of the clock rate. The time
integral is computed by cutting the path at each of its positions (`WalkW2.lexpect_occupation`).
-/

public section

open scoped ENNReal NNReal

namespace HDHC.WalkW2

variable {ι V : Type*} {W : KilledWalk ι V}

/-- A bounded function has finite resolvent of the absolute value, at most the bound. -/
theorem lresolvent_abs_le (hW : W.IsAdmissible) {g : V → ℝ} {b : ℝ} (h : ∀ y, |g y| ≤ b)
    (x : V) : W.lresolvent (fun y => ENNReal.ofReal |g y|) x ≤ ENNReal.ofReal b :=
  lresolvent_le_const hW (fun y => ENNReal.ofReal_le_ofReal (h y)) x

theorem abs_resolvent_le_of_bounded (hW : W.IsAdmissible) {g : V → ℝ} {b : ℝ}
    (h : ∀ y, |g y| ≤ b) (x : V) : |W.resolvent g x| ≤ b := by
  refine (abs_resolvent_le hW g x).trans ?_
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (lresolvent_abs_le hW h x)
  rwa [ENNReal.toReal_ofReal ((abs_nonneg _).trans (h x))] at h1

/-- Uniqueness among bounded solutions of `(𝖠 + μ m) v = μ m g`. -/
theorem eq_resolvent_of_bounded (hW : W.IsAdmissible) {g v : V → ℝ} (hg : ∃ b, ∀ x, |g x| ≤ b)
    (hv : ∃ b, ∀ x, |v x| ≤ b)
    (h : ∀ x, W.net.op v x + 1 / W.time * W.mass x * v x = 1 / W.time * W.mass x * g x) :
    v = W.resolvent g := by
  obtain ⟨bg, hbg⟩ := hg
  obtain ⟨bv, hbv⟩ := hv
  obtain ⟨h0, h1⟩ := KilledWalk.theta_mem hW
  set w : V → ℝ := fun x => v x - W.resolvent g x with hw
  have hbw : ∀ x, |w x| ≤ bv + bg := fun x =>
    (abs_sub _ _).trans (add_le_add (hbv x) (abs_resolvent_le_of_bounded hW hbg x))
  have hop : ∀ x, W.net.op w x + 1 / W.time * W.mass x * w x = 0 := fun x => by
    have hu := op_resolvent hW g x ((lresolvent_abs_le hW hbg x).trans_lt ENNReal.ofReal_lt_top)
    have hsub : W.net.op w x = W.net.op v x - W.net.op (W.resolvent g) x := by
      rw [RateNetwork.op, RateNetwork.op, RateNetwork.op,
        ← (summable_rate_mul hW x _).tsum_sub (summable_rate_mul hW x _)]
      exact tsum_congr fun e => by simp only [hw]; ring
    rw [hsub]
    simp only [hw]
    linear_combination h x - hu
  -- `w` is `θ` times its mean after one step
  have hstep : ∀ x, w x = W.theta * ∑' s : WalkStep ι V, (W.stepWeight x s).toReal * w s.2 := by
    intro x
    have ht := hW.time_pos
    have hc := hW.clock_pos
    have hm := hW.mass_pos x
    have hs' : W.clock * W.time + 1 ≠ 0 := by positivity
    have e := hop x
    rw [(tsum_stepWeight_mul hW w x).2, KilledWalk.theta]
    field_simp at e ⊢
    linear_combination e
  have hbound : ∀ (M : ℝ), (∀ x, |w x| ≤ M) → ∀ x, |w x| ≤ W.theta * M := by
    intro M hM x
    rw [hstep x, abs_mul, abs_of_pos h0]
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    have hsm := tsum_stepWeight_mul hW (fun _ => M) x
    have hsw := tsum_stepWeight_mul hW w x
    have hone : ∑' s : WalkStep ι V, (W.stepWeight x s).toReal * M = M := by
      rw [hsm.2]
      simp [RateNetwork.op]
    refine abs_le.2 ⟨?_, ?_⟩
    · have := hsm.1.neg.tsum_le_tsum (g := fun s => (W.stepWeight x s).toReal * w s.2)
        (fun s => by
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (abs_le.1 (hM _)).1 ENNReal.toReal_nonneg) hsw.1
      rwa [tsum_neg, hone] at this
    · refine (hsw.1.tsum_le_tsum (fun s => ?_) hsm.1).trans_eq hone
      exact mul_le_mul_of_nonneg_left (abs_le.1 (hM _)).2 ENNReal.toReal_nonneg
  funext x
  have hpow : ∀ (n : ℕ) (y : V), |w y| ≤ W.theta ^ n * (bv + bg) := by
    intro n
    induction n with
    | zero => simpa using hbw
    | succ n ih =>
      intro y
      rw [pow_succ', mul_assoc]
      exact hbound _ ih y
  have hlim : Filter.Tendsto (fun n => W.theta ^ n * (bv + bg)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const (bv + bg)
  have h2 : |w x| ≤ 0 := ge_of_tendsto' hlim fun n => hpow n x
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)

/-- For a nonnegative real function the two resolvents agree, if the value is finite. -/
theorem lresolvent_ofReal (hW : W.IsAdmissible) {g : V → ℝ} (hg : ∀ y, 0 ≤ g y) (x : V)
    (h : W.lresolvent (fun y => ENNReal.ofReal (g y)) x < ∞) :
    W.lresolvent (fun y => ENNReal.ofReal (g y)) x = ENNReal.ofReal (W.resolvent g x) := by
  have e : W.resolvent g x = (W.lresolvent (fun y => ENNReal.ofReal (g y)) x).toReal :=
    expect_eq_toReal hW x fun _ => hg _
  rw [e, ENNReal.ofReal_toReal (ne_of_lt h)]

/-- The resolvent does not depend on the clock rate. -/
theorem lresolvent_clock (hW : W.IsAdmissible) (κ' : ℝ)
    (hW' : ({ W with clock := κ' } : KilledWalk ι V).IsAdmissible) (g : V → ℝ≥0∞) :
    ({ W with clock := κ' } : KilledWalk ι V).lresolvent g = W.lresolvent g := by
  set W' : KilledWalk ι V := { W with clock := κ' } with hW'def
  have hbdd : ∀ (n : ℕ) (x : V),
      W'.lresolvent (fun y => min (g y) n) x = W.lresolvent (fun y => min (g y) n) x := by
    intro n x
    set f : V → ℝ := fun y => (min (g y) (n : ℝ≥0∞)).toReal with hf
    have hfin : ∀ y, min (g y) (n : ℝ≥0∞) ≠ ∞ := fun y =>
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
    have hfg : (fun y => min (g y) (n : ℝ≥0∞)) = fun y => ENNReal.ofReal (f y) :=
      funext fun y => (ENNReal.ofReal_toReal (hfin y)).symm
    have hf0 : ∀ y, 0 ≤ f y := fun y => ENNReal.toReal_nonneg
    have hfb : ∀ y, |f y| ≤ n := fun y => by
      rw [abs_of_nonneg (hf0 y)]
      exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg n)
        (by rw [ENNReal.ofReal_natCast]; exact min_le_right _ _)
    have heq : W'.resolvent f = W.resolvent f := by
      refine eq_resolvent_of_bounded hW ⟨n, hfb⟩ ⟨n, abs_resolvent_le_of_bounded hW' hfb⟩
        fun y => ?_
      exact op_resolvent hW' f y
        ((lresolvent_abs_le hW' hfb y).trans_lt ENNReal.ofReal_lt_top)
    have hlt : ∀ (U : KilledWalk ι V), U.IsAdmissible →
        U.lresolvent (fun y => ENNReal.ofReal (f y)) x < ∞ := fun U hU => by
      refine lt_of_le_of_lt (lresolvent_le_const hU (b := n) (fun y => ?_) x)
        (ENNReal.natCast_lt_top n)
      rw [← congrFun hfg y]
      exact min_le_right _ _
    rw [hfg, lresolvent_ofReal hW' hf0 x (hlt W' hW'), lresolvent_ofReal hW hf0 x (hlt W hW),
      heq]
  have hsup : ∀ (U : KilledWalk ι V) (x : V),
      U.lresolvent g x = ⨆ n : ℕ, U.lresolvent (fun y => min (g y) n) x := by
    intro U x
    have hmin : ∀ a : ℝ≥0∞, ⨆ n : ℕ, min a n = a := fun a => by
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    have hmono : Monotone fun (n : ℕ) (l : List (WalkStep ι V)) =>
        U.pathWeight x l * min (g (WalkPath.endpoint x l)) n := fun a b hab l =>
      mul_le_mul_right (min_le_min_left _ (Nat.cast_le.2 hab)) _
    simp only [KilledWalk.lresolvent, KilledWalk.lexpect]
    rw [ENNReal.tsum_eq_iSup_sum]
    conv_rhs => enter [1, n]; rw [ENNReal.tsum_eq_iSup_sum]
    rw [iSup_comm]
    refine iSup_congr fun s => ?_
    rw [← ENNReal.finsetSum_iSup_of_monotone fun l a b hab => hmono hab l]
    exact Finset.sum_congr rfl fun l _ => by rw [← ENNReal.mul_iSup, hmin]
  funext x
  rw [hsup W', hsup W]
  exact iSup_congr fun n => hbdd n x

/-- The expected time integral of `g` is `t R_t g`. -/
theorem expect_timeIntegral (hW : W.IsAdmissible) (g : V → ℝ) (x : V)
    (h : W.lresolvent (fun y => ENNReal.ofReal |g y|) x < ∞) :
    W.Integrable x (W.timeIntegral g x) ∧
      W.expect x (W.timeIntegral g x) = W.time * W.resolvent g x := by
  have ht := hW.time_pos
  have hc := hW.clock_pos
  have hr : 0 < W.clock + 1 / W.time := by positivity
  -- nonnegative functions
  have key : ∀ f : V → ℝ, (∀ y, 0 ≤ f y) → W.lresolvent (fun y => ENNReal.ofReal (f y)) x < ∞ →
      W.lexpect x (fun l => ENNReal.ofReal (W.timeIntegral f x l)) =
        ENNReal.ofReal W.time * W.lresolvent (fun y => ENNReal.ofReal (f y)) x := by
    intro f hf _
    have h1 : ∀ l, ENNReal.ofReal (W.timeIntegral f x l) =
        ENNReal.ofReal (W.clock + 1 / W.time)⁻¹ *
          ((WalkPath.positions x l).map fun y => ENNReal.ofReal (f y)).sum := fun l => by
      rw [KilledWalk.timeIntegral, ENNReal.ofReal_mul (inv_nonneg.2 hr.le), WalkPath.occupation,
        sum_map_positions, sum_map_positions,
        ENNReal.ofReal_sum_of_nonneg fun i _ => hf _]
    have h2 : W.lexpect x (fun l => ENNReal.ofReal (W.timeIntegral f x l)) =
        ENNReal.ofReal (W.clock + 1 / W.time)⁻¹ *
          W.lexpect x (fun l =>
            ((WalkPath.positions x l).map fun y => ENNReal.ofReal (f y)).sum) := by
      simp only [KilledWalk.lexpect, h1, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun l => by ring
    rw [h2, lexpect_occupation hW, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le),
      inv_mul_cancel_left₀ hr.ne']
  have part : ∀ f : V → ℝ, (∀ y, 0 ≤ f y) → (∀ y, f y ≤ |g y|) →
      W.Integrable x (W.timeIntegral f x) ∧
        W.expect x (W.timeIntegral f x) = W.time * W.resolvent f x := by
    intro f hf hfg
    have hfin : W.lresolvent (fun y => ENNReal.ofReal (f y)) x < ∞ :=
      lt_of_le_of_lt (ENNReal.tsum_le_tsum fun l =>
        mul_le_mul_right (ENNReal.ofReal_le_ofReal (hfg _)) _) h
    have h0 : ∀ l, 0 ≤ W.timeIntegral f x l := fun l => by
      refine mul_nonneg (inv_nonneg.2 hr.le) (List.sum_nonneg fun a ha => ?_)
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 ha
      exact hf y
    refine ⟨?_, ?_⟩
    · rw [KilledWalk.Integrable]
      simp only [abs_of_nonneg (h0 _)]
      rw [key f hf hfin]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    · rw [expect_eq_toReal hW x h0, key f hf hfin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal ht.le]
      congr 1
      exact (expect_eq_toReal hW x fun _ => hf _).symm
  set p : V → ℝ := fun y => max (g y) 0 with hp
  set n : V → ℝ := fun y => max (-g y) 0 with hn
  have hp0 : ∀ y, 0 ≤ p y := fun y => le_max_right _ _
  have hn0 : ∀ y, 0 ≤ n y := fun y => le_max_right _ _
  have hpg : ∀ y, p y ≤ |g y| := fun y => max_le (le_abs_self _) (abs_nonneg _)
  have hng : ∀ y, n y ≤ |g y| := fun y => max_le (neg_le_abs _) (abs_nonneg _)
  have hgpn : ∀ y, g y = p y - n y := fun y => (max_zero_sub_max_neg_zero_eq_self (g y)).symm
  obtain ⟨ip, ep⟩ := part p hp0 hpg
  obtain ⟨in', en⟩ := part n hn0 hng
  have hTI : W.timeIntegral g x = fun l => W.timeIntegral p x l - W.timeIntegral n x l := by
    funext l
    simp only [KilledWalk.timeIntegral, WalkPath.occupation, sum_map_positions, ← mul_sub,
      ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => hgpn _)
  have hint : ∀ f : V → ℝ, (∀ y, 0 ≤ f y) → (∀ y, f y ≤ |g y|) →
      W.Integrable x fun l => f (WalkPath.endpoint x l) := fun f hf hfg =>
    lt_of_le_of_lt (ENNReal.tsum_le_tsum fun l => mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (by rw [abs_of_nonneg (hf _)]; exact hfg _)) _) h
  have hR : W.resolvent g x = W.resolvent p x - W.resolvent n x := by
    rw [KilledWalk.resolvent, KilledWalk.resolvent, KilledWalk.resolvent,
      ← expect_sub hW x (hint p hp0 hpg) (hint n hn0 hng)]
    exact congrArg _ (funext fun l => hgpn _)
  refine ⟨?_, ?_⟩
  · rw [KilledWalk.Integrable, hTI]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun l => ?_)
      ((ENNReal.add_lt_top.2 ⟨ip, in'⟩).trans_eq' (ENNReal.tsum_add).symm)
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
  · rw [hTI, expect_sub hW x ip in', ep, en, hR, mul_sub]

end HDHC.WalkW2

namespace HDHC

open WalkW2 in
theorem WalkResolvent.proof : WalkResolvent.Stmt := by
  intro ι V _ _ W hW
  exact ⟨fun g h x => op_resolvent hW g x (h x), fun g v hg hv h =>
    eq_resolvent_of_bounded hW hg hv h, lresolvent_clock hW,
    fun g x => lexpect_occupation hW g x, expect_timeIntegral hW⟩

end HDHC
