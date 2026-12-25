module

public import HDHC.Statements.Walk.HittingBound
public import HDHC.Proofs.Walk.HittingBound.Gamma
public import HDHC.Proofs.Walk.WalkInvariance

/-!
# The probability to hit a set: proof

Target `HDHC.HittingBound.Stmt`. The function `U = h² + t R_t(2 Γ(h) / m)` dominates its mean after
one surviving step, so it bounds the probability to hit `D` within `n` steps, for every `n`. The sum
over the starts uses the invariance of the mass (`WalkW2.tsum_mass_lresolvent`).
-/

public section

open scoped ENNReal NNReal

namespace HDHC.WalkW2

variable {ι V : Type*} {W : KilledWalk ι V}

/-- The mean of `h²` after one step, if `h 𝖠h ≥ 0`. -/
theorem tsum_stepWeight_sq_le (hW : W.IsAdmissible) (h : V → ℝ)
    (hop : ∀ x, 0 ≤ h x * W.net.op h x) (x : V) :
    ∑' s : WalkStep ι V, W.stepWeight x s * ENNReal.ofReal (h s.2 ^ 2) ≤
      ENNReal.ofReal (h x ^ 2 + 2 * W.net.gamma h x / (W.clock * W.mass x)) := by
  have hkm : 0 < W.clock * W.mass x := mul_pos hW.clock_pos (hW.mass_pos x)
  obtain ⟨hs, he⟩ := tsum_stepWeight_mul hW (fun y => h y ^ 2) x
  have hfin : ∀ s, W.stepWeight x s ≠ ∞ := fun s =>
    ne_top_of_le_ne_top (by rw [KilledWalk.tsum_stepWeight hW x]; exact ENNReal.one_ne_top)
      (ENNReal.le_tsum s)
  have e1 : ∑' s : WalkStep ι V, W.stepWeight x s * ENNReal.ofReal (h s.2 ^ 2) =
      ENNReal.ofReal (∑' s : WalkStep ι V, (W.stepWeight x s).toReal * h s.2 ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun s => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) hs]
    exact tsum_congr fun s => by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin s)]
  have hsq : W.net.op (fun y => h y ^ 2) x =
      2 * (h x * W.net.op h x) - 2 * W.net.gamma h x := by
    have h' : W.net.gamma h x =
        1 / 2 * ∑' e : ι × V, (W.net.rate e.1 x e.2 : ℝ) * (h x - h e.2) ^ 2 := rfl
    rw [h', ← mul_assoc 2 (1 / 2 : ℝ), mul_one_div_cancel two_ne_zero, one_mul, RateNetwork.op,
      RateNetwork.op, ← tsum_mul_left, ← tsum_mul_left,
      ← (((summable_rate_mul hW x _).mul_left _).mul_left _).tsum_sub
        (summable_rate_mul hW x _)]
    exact tsum_congr fun e => by ring
  rw [e1, he, hsq]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : 0 ≤ 2 * (h x * W.net.op h x) / (W.clock * W.mass x) :=
    div_nonneg (mul_nonneg zero_le_two (hop x)) hkm.le
  rw [sub_div]
  linarith only [h2]

/-- `U = h² + t R_t(2 Γ(h) / m)` dominates its mean after one surviving step. -/
theorem hitting_supersolution (hW : W.IsAdmissible) (h : V → ℝ)
    (hop : ∀ x, 0 ≤ h x * W.net.op h x) {U : V → ℝ≥0∞}
    (hU : U = fun x => ENNReal.ofReal (h x ^ 2) + ENNReal.ofReal W.time *
      W.lresolvent (fun y => ENNReal.ofReal (2 * W.net.gamma h y / W.mass y)) x) (x : V) :
    ENNReal.ofReal W.theta * ∑' s : WalkStep ι V, W.stepWeight x s * U s.2 ≤ U x := by
  obtain ⟨hθ0, hθ1⟩ := KilledWalk.theta_mem hW
  set G : V → ℝ≥0∞ := fun y => ENNReal.ofReal (2 * W.net.gamma h y / W.mass y) with hG
  have hR := lresolvent_eq_step W G x
  have hsplit : ∑' s : WalkStep ι V, W.stepWeight x s * U s.2 =
      ∑' s : WalkStep ι V, W.stepWeight x s * ENNReal.ofReal (h s.2 ^ 2) +
        ENNReal.ofReal W.time * ∑' s : WalkStep ι V, W.stepWeight x s * W.lresolvent G s.2 := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    exact tsum_congr fun s => by rw [hU]; ring
  have hm := hW.mass_pos x
  have hc := hW.clock_pos
  have ht := hW.time_pos
  have hg := gamma_nonneg W.net h x
  have key : ENNReal.ofReal W.theta *
      ∑' s : WalkStep ι V, W.stepWeight x s * ENNReal.ofReal (h s.2 ^ 2) ≤
      ENNReal.ofReal (h x ^ 2) + ENNReal.ofReal W.time * (ENNReal.ofReal (1 - W.theta) * G x) := by
    have h1θ : 0 ≤ 1 - W.theta := by linarith only [hθ1]
    have hq : 0 ≤ 2 * W.net.gamma h x / W.mass x := div_nonneg (by linarith only [hg]) hm.le
    refine (mul_le_mul_right (tsum_stepWeight_sq_le hW h hop x) _).trans ?_
    rw [hG, ← ENNReal.ofReal_mul hθ0.le, ← ENNReal.ofReal_mul h1θ, ← ENNReal.ofReal_mul ht.le,
      ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg ht.le (mul_nonneg h1θ hq))]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : W.theta * (2 * W.net.gamma h x / (W.clock * W.mass x)) =
        W.time * ((1 - W.theta) * (2 * W.net.gamma h x / W.mass x)) := by
      have hs' : W.clock * W.time + 1 ≠ 0 := by positivity
      unfold KilledWalk.theta
      field_simp
      ring
    have h2 : W.theta * h x ^ 2 ≤ h x ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hθ1.le
    rw [mul_add, e1]
    linarith only [h2]
  calc _ = ENNReal.ofReal W.theta *
        ∑' s : WalkStep ι V, W.stepWeight x s * ENNReal.ofReal (h s.2 ^ 2) +
        ENNReal.ofReal W.time * (ENNReal.ofReal W.theta *
          ∑' s : WalkStep ι V, W.stepWeight x s * W.lresolvent G s.2) := by rw [hsplit]; ring
    _ ≤ (ENNReal.ofReal (h x ^ 2) + ENNReal.ofReal W.time * (ENNReal.ofReal (1 - W.theta) * G x)) +
        ENNReal.ofReal W.time * (ENNReal.ofReal W.theta *
          ∑' s : WalkStep ι V, W.stepWeight x s * W.lresolvent G s.2) := by gcongr
    _ = U x := by simp only [hU]; rw [hR]; ring

/-- The walk from `x` hits `D` with probability at most `h(x)² + t R_t(2 Γ(h) / m)(x)`. -/
theorem prob_hit_le (hW : W.IsAdmissible) (D : Set V) (h : V → ℝ) (h1 : ∀ x ∈ D, h x = 1)
    (hop : ∀ x, 0 ≤ h x * W.net.op h x) (x : V) :
    W.prob x {l | ∃ y ∈ WalkPath.positions x l, y ∈ D} ≤
      ENNReal.ofReal (h x ^ 2) + ENNReal.ofReal W.time *
        W.lresolvent (fun y => ENNReal.ofReal (2 * W.net.gamma h y / W.mass y)) x := by
  classical
  set U : V → ℝ≥0∞ := fun x => ENNReal.ofReal (h x ^ 2) + ENNReal.ofReal W.time *
      W.lresolvent (fun y => ENNReal.ofReal (2 * W.net.gamma h y / W.mass y)) x with hU
  have hD : ∀ x ∈ D, ∀ Φ : List (WalkStep ι V) → ℝ≥0∞, (∀ l, Φ l ≤ 1) → W.lexpect x Φ ≤ U x := by
    intro x hx Φ hΦ
    refine (ENNReal.tsum_le_tsum fun l => mul_le_mul_right (hΦ l) _).trans ?_
    simp only [mul_one, KilledWalk.tsum_pathWeight hW]
    simp [hU, h1 x hx]
  have hite : ∀ (p : Prop) [Decidable p], (if p then (1 : ℝ≥0∞) else 0) ≤ 1 := fun p _ => by
    split_ifs <;> simp
  have hn : ∀ (n : ℕ) (x : V), W.lexpect x (fun l => if l.length ≤ n ∧
      ∃ y ∈ WalkPath.positions x l, y ∈ D then 1 else 0) ≤ U x := by
    intro n
    induction n with
    | zero =>
      intro x
      by_cases hx : x ∈ D
      · exact hD x hx _ fun l => hite _
      · refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun l => ?_) zero_le
        rcases l with _ | ⟨s, l⟩ <;> simp [WalkPath.positions, hx]
    | succ n ih =>
      intro x
      by_cases hx : x ∈ D
      · exact hD x hx _ fun l => hite _
      · rw [KilledWalk.lexpect_eq]
        have e0 : (if ([] : List (WalkStep ι V)).length ≤ n + 1 ∧
            ∃ y ∈ WalkPath.positions x ([] : List (WalkStep ι V)), y ∈ D
            then (1 : ℝ≥0∞) else 0) = 0 := by
          simp [WalkPath.positions, hx]
        rw [e0, mul_zero, zero_add]
        refine le_trans ?_ (hitting_supersolution hW h hop hU x)
        refine mul_le_mul_right (ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _) _
        refine le_trans (le_of_eq ?_) (ih s.2)
        congr 1
        funext l
        simp [WalkPath.positions, hx]
  have hmono : W.prob x {l | ∃ y ∈ WalkPath.positions x l, y ∈ D} ≤ ⨆ n : ℕ,
      W.lexpect x (fun l => if l.length ≤ n ∧ ∃ y ∈ WalkPath.positions x l, y ∈ D
        then 1 else 0) := by
    unfold KilledWalk.prob KilledWalk.lexpect
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    refine le_trans ?_ (le_iSup _ (s.sup List.length))
    refine le_trans (Finset.sum_le_sum fun l hl => ?_) (ENNReal.sum_le_tsum s)
    have := Finset.le_sup (f := List.length) hl
    gcongr
    simp only [Set.mem_ofPred_eq]
    split_ifs with a b
    · exact le_rfl
    · exact absurd ⟨this, a⟩ b
    · exact zero_le
    · exact le_rfl
  exact hmono.trans (iSup_le fun n => hn n x)

end HDHC.WalkW2

namespace HDHC

open WalkW2 in
theorem HittingBound.proof : HittingBound.Stmt := by
  intro ι V _ _ W hW D h h1 hop
  refine ⟨prob_hit_le hW D h h1 hop, ?_⟩
  refine (ENNReal.tsum_le_tsum fun x =>
    mul_le_mul_right (prob_hit_le hW D h h1 hop x) _).trans (le_of_eq ?_)
  simp only [mul_add, ENNReal.tsum_add, massNormSq]
  congr 1
  · exact tsum_congr fun x => (ENNReal.ofReal_mul (hW.mass_pos x).le).symm
  · simp only [mul_left_comm _ (ENNReal.ofReal W.time)]
    have h2 : ∑' x, ENNReal.ofReal (W.mass x) * ENNReal.ofReal (2 * W.net.gamma h x / W.mass x) =
        ENNReal.ofReal 2 * W.net.energySum h := by
      rw [← tsum_ofReal_gamma hW, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun x => ?_
      rw [← ENNReal.ofReal_mul (hW.mass_pos x).le, ← ENNReal.ofReal_mul zero_le_two,
        mul_div_cancel₀ _ (hW.mass_pos x).ne']
    rw [ENNReal.tsum_mul_left, tsum_mass_lresolvent hW, h2, ENNReal.ofReal_mul zero_le_two]
    ring

end HDHC
