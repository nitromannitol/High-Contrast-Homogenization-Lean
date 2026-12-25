module

public import HDHC.Statements.Walk.WalkMark
public import HDHC.Statements.Walk.WalkResolvent
public import HDHC.Statements.Walk.WalkInvariance
public import HDHC.Proofs.Walk.WalkMark.Moments
public import HDHC.Proofs.Walk.AdjointSolution
public import HDHC.Proofs.Walk.AdjointObservation.Glue
public import Mathlib.Tactic.LinearCombination

/-!
# The mark of a path

Target `WalkMark.Stmt`. The proof is the recursion on the first step for `w(x) = 𝔼_x Z` and for the
variance of `Z`. From other packets the statements `WalkResolvent` and `WalkInvariance` are used.
-/

public section

open scoped ENNReal NNReal

namespace HDHC

namespace WalkMark

variable {ι V : Type*} {W : KilledWalk ι V}

/-- The mass is invariant for one step. It follows from the reversal of paths of length one. -/
theorem tsum_mass_step {ι V : Type} [Countable ι] [Countable V] {W : KilledWalk ι V}
    (hI : WalkInvariance.Stmt) (hW : W.IsAdmissible) (F : V → ℝ≥0∞) :
    ∑' x, ENNReal.ofReal (W.mass x) * ∑' s : WalkStep ι V, W.stepWeight x s * F s.2 =
      ∑' x, ENNReal.ofReal (W.mass x) * F x := by
  obtain ⟨h0, h1⟩ := KilledWalk.theta_mem hW
  set c := ENNReal.ofReal W.theta * ENNReal.ofReal (1 - W.theta) with hc
  set Φ : V → List (WalkStep ι V) → ℝ≥0∞ :=
    fun x l => if l.length = 1 then F (WalkPath.endpoint x l) else 0 with hΦ
  have hL : ∀ x, W.lexpect x (Φ x) = c * ∑' s : WalkStep ι V, W.stepWeight x s * F s.2 := by
    intro x
    have hy : ∀ s : WalkStep ι V,
        W.lexpect s.2 (fun l => Φ x (s :: l)) = ENNReal.ofReal (1 - W.theta) * F s.2 := by
      intro s
      rw [KilledWalk.lexpect_eq]
      simp [hΦ, WalkPath.endpoint, KilledWalk.lexpect]
    rw [KilledWalk.lexpect_eq]
    simp only [hy, hc]
    have e : ∀ s : WalkStep ι V,
        W.stepWeight x s * (ENNReal.ofReal (1 - W.theta) * F s.2) =
          ENNReal.ofReal (1 - W.theta) * (W.stepWeight x s * F s.2) := fun s => by ring
    rw [tsum_congr e, ENNReal.tsum_mul_left]
    simp [hΦ, mul_assoc]
  have hR : ∀ x, W.transpose.lexpect x
      (fun l => Φ (WalkPath.endpoint x l) (WalkPath.reverse x l)) = c * F x := by
    intro x
    have e : (fun l => Φ (WalkPath.endpoint x l) (WalkPath.reverse x l)) =
        fun l : List (WalkStep ι V) => F x * if l.length = 1 then 1 else 0 := by
      funext l
      match l with
      | [] => simp [hΦ, WalkPath.reverse]
      | [s] => simp [hΦ, WalkPath.reverse, WalkPath.endpoint]
      | s :: s' :: l => simp [hΦ, WalkPath.reverse]
    have hp := KilledWalk.prob_length (AdjointObservation.isAdmissible_transpose hW) 1 x
    change W.transpose.lexpect x (fun l => if l.length = 1 then 1 else 0) =
      ENNReal.ofReal (1 - W.theta) * ENNReal.ofReal W.theta ^ 1 at hp
    have hmul : W.transpose.lexpect x (fun l => F x * if l.length = 1 then 1 else 0) =
        F x * W.transpose.lexpect x (fun l => if l.length = 1 then 1 else 0) := by
      rw [KilledWalk.lexpect, KilledWalk.lexpect, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun l => by ring
    rw [e, hmul, hp, hc, pow_one]
    ring
  have h := (hI ι V W hW).2.2.1 Φ
  simp only [hL, hR, mul_left_comm _ c] at h
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left] at h
  refine (ENNReal.mul_right_inj ?_ ?_).1 h
  · exact mul_ne_zero (ENNReal.ofReal_pos.2 h0).ne' (ENNReal.ofReal_pos.2 (sub_pos.2 h1)).ne'
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- The average of the squared increments of `w - a_c` over one step is the energy. -/
theorem tsum_mass_increment (hW : W.IsAdmissible) (a : ι → V → ℝ) (w : V → ℝ) :
    ∑' x, ENNReal.ofReal (W.mass x) * ∑' s : WalkStep ι V, W.stepWeight x s *
        ENNReal.ofReal ((s.1.elim 0 (fun c => a c x - a c s.2) + w s.2 - w x) ^ 2) =
      ENNReal.ofReal (2 / W.clock) *
        ∑' c, W.net.cellEnergy c (fun x => w x - a c x) := by
  classical
  have hκ := hW.clock_pos
  have hinner : ∀ x, ENNReal.ofReal (W.mass x) * ∑' s : WalkStep ι V, W.stepWeight x s *
      ENNReal.ofReal ((s.1.elim 0 (fun c => a c x - a c s.2) + w s.2 - w x) ^ 2) =
      ∑' (c : ι) (y : V), ENNReal.ofReal (2 / W.clock) * ENNReal.ofReal
        (1 / 2 * (W.net.rate c x y : ℝ) * ((w x - a c x) - (w y - a c y)) ^ 2) := by
    intro x
    have hm := hW.mass_pos x
    have hnone : ∑' y, W.stepWeight x (none, y) * ENNReal.ofReal ((0 + w y - w x) ^ 2) = 0 := by
      refine ENNReal.tsum_eq_zero.2 fun y => ?_
      by_cases h : y = x
      · simp [h]
      · simp [KilledWalk.stepWeight, h]
    rw [ENNReal.tsum_prod', tsum_option_ennreal]
    simp only [Option.elim]
    rw [hnone, zero_add, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun c => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    have h2 : (0 : ℝ) ≤ 2 / W.clock := div_nonneg zero_le_two hκ.le
    have hstep : W.stepWeight x (some c, y) =
        ENNReal.ofReal ((W.net.rate c x y : ℝ) / (W.clock * W.mass x)) := by
      rw [ENNReal.ofReal_div_of_pos (mul_pos hκ hm), ENNReal.ofReal_coe_nnreal]
      rfl
    have hr : (0 : ℝ) ≤ (W.net.rate c x y : ℝ) / (W.clock * W.mass x) :=
      div_nonneg (NNReal.coe_nonneg _) (mul_pos hκ hm).le
    rw [hstep, ← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_mul hm.le, ← ENNReal.ofReal_mul h2]
    congr 1
    field_simp
    ring
  rw [tsum_congr hinner, ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun c => ?_
  rw [RateNetwork.cellEnergy, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
  exact tsum_congr fun x => ENNReal.tsum_mul_left

/-- **(6.13).** -/
theorem proof_of (hR : WalkResolvent.Stmt) (hI : WalkInvariance.Stmt) : WalkMark.Stmt := by
  intro ι V _ _ W hW a k ha hk
  classical
  obtain ⟨h0, h1⟩ := KilledWalk.theta_mem hW
  have ht := hW.time_pos
  have hκ := hW.clock_pos
  set μ := 1 / W.time with hμ
  have hμ0 : 0 < μ := one_div_pos.2 ht
  set κμ := W.clock + μ with hκμ
  have hκμ0 : 0 < κμ := add_pos hκ hμ0
  have hθ : W.theta = W.clock / κμ := rfl
  have h1θ : 1 - W.theta = μ / κμ := by
    rw [hθ, eq_div_iff hκμ0.ne', sub_mul, one_mul, div_mul_cancel₀ _ hκμ0.ne', hκμ,
      add_sub_cancel_left]
  have hm := hW.mass_pos
  -- the data
  set E := {e : ι × V × V | W.net.rate e.1 e.2.1 e.2.2 ≠ 0 ∧ a e.1 e.2.1 ≠ a e.1 e.2.2} with hE
  set D : Finset V := ha.toFinset.image (fun e => e.2.1) ∪ hk.toFinset with hD
  set b : V → ℝ := fun x => κμ⁻¹ * (k x / W.mass x) with hb
  set ζ : V → WalkStep ι V → ℝ := fun x s => s.1.elim 0 (fun c => a c x - a c s.2) with hζ
  set Z : V → List (WalkStep ι V) → ℝ := W.mark a k with hZ
  have hZnil : ∀ x, Z x [] = b x := fun x => by
    simp [hZ, hb, KilledWalk.mark, KilledWalk.timeIntegral, WalkPath.jumpSum,
      WalkPath.occupation, WalkPath.positions, hκμ, hμ]
  have hZcons : ∀ x s l, Z x (s :: l) = (ζ x s + b x) + Z s.2 l := fun x s l => by
    simp only [hZ, hζ, hb, KilledWalk.mark, KilledWalk.timeIntegral, WalkPath.jumpSum,
      WalkPath.occupation, WalkPath.positions, List.map_cons, List.sum_cons, ← hμ, ← hκμ]
    ring
  set M₁ := ∑ e ∈ ha.toFinset, |a e.1 e.2.1 - a e.1 e.2.2| with hM₁
  set M₂ := ∑ x ∈ D, |b x| with hM₂
  set M := M₁ + M₂ with hMdef
  have hM₁0 : 0 ≤ M₁ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM0 : 0 ≤ M := add_nonneg hM₁0 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  set g : V → ℝ≥0∞ := fun x => if x ∈ D then 1 else 0 with hg
  have hg01 : ∀ x, g x = 0 ∨ g x = 1 := fun x => by
    by_cases h : x ∈ D <;> simp [hg, h]
  have hbD : ∀ x, ENNReal.ofReal |b x| ≤ ENNReal.ofReal M₂ * g x := fun x => by
    by_cases h : x ∈ D
    · simp only [hg, ite_eq_left h, mul_one]
      exact ENNReal.ofReal_le_ofReal
        (Finset.single_le_sum (f := fun x => |b x|) (fun _ _ => abs_nonneg _) h)
    · have hkx : k x = 0 := by
        by_contra hkx
        exact h (Finset.mem_union_right _ (hk.mem_toFinset.2 hkx))
      simp [hb, hkx]
  -- the bound of the mark on paths of positive weight
  have hζD : ∀ x s, W.stepWeight x s ≠ 0 → ENNReal.ofReal |ζ x s| ≤ ENNReal.ofReal M₁ * g x := by
    rintro x ⟨c, y⟩ hs
    cases c with
    | none => simp [hζ]
    | some c =>
      have hr : W.net.rate c x y ≠ 0 := fun h => hs (by simp [KilledWalk.stepWeight, h])
      by_cases hac : a c x = a c y
      · simp [hζ, hac]
      have he : (c, x, y) ∈ ha.toFinset := ha.mem_toFinset.2 ⟨hr, hac⟩
      have hx : x ∈ D := Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, he, rfl⟩)
      simp only [hg, ite_eq_left hx, mul_one]
      exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum
        (f := fun e : ι × V × V => |a e.1 e.2.1 - a e.1 e.2.2|) (fun _ _ => abs_nonneg _) he)
  have hZle : ∀ l x, W.pathWeight x l ≠ 0 →
      ENNReal.ofReal |Z x l| ≤ ENNReal.ofReal M * count g x l := by
    intro l
    induction l with
    | nil =>
      intro x _
      rw [hZnil, count_nil]
      exact (hbD x).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith only [hM₁0,
        hMdef]))
        _)
    | cons s l ih =>
      intro x hp
      rw [KilledWalk.pathWeight] at hp
      have hs : W.stepWeight x s ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
      have hl : W.pathWeight s.2 l ≠ 0 := right_ne_zero_of_mul hp
      rw [hZcons, count_cons, mul_add]
      have htri : |ζ x s + b x + Z s.2 l| ≤ |ζ x s| + |b x| + |Z s.2 l| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      refine (ENNReal.ofReal_le_ofReal htri).trans ?_
      rw [ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      have hMg : ENNReal.ofReal M * g x =
          ENNReal.ofReal M₁ * g x + ENNReal.ofReal M₂ * g x := by
        rw [← add_mul, ← ENNReal.ofReal_add hM₁0 (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      rw [hMg]
      exact add_le_add (add_le_add (hζD x s hs) (hbD x)) (ih _ hl)
  have hmono : ∀ (x : V) (F G : List (WalkStep ι V) → ℝ≥0∞),
      (∀ l, W.pathWeight x l ≠ 0 → F l ≤ G l) → W.lexpect x F ≤ W.lexpect x G := by
    intro x F G h
    refine ENNReal.tsum_le_tsum fun l => ?_
    by_cases hp : W.pathWeight x l = 0
    · simp [hp]
    · exact mul_le_mul_right (h l hp) _
  -- the moments of the number of visits to `D`
  set C := ENNReal.ofReal (κμ * W.time) with hC
  set G : V → ℝ≥0∞ := fun x => W.lexpect x (count g x) with hG
  have hGC : ∀ x, G x ≤ C := fun x => by
    have h := (hR ι V W hW).2.2.2.1 g x
    change G x = C * W.lresolvent g x at h
    rw [h]
    refine (mul_le_mul_right (AdjointSolution.lresolvent_le_of_le hW (M := 1)
      (fun y => ?_) x) _).trans_eq (mul_one _)
    rcases hg01 y with h | h <;> simp [h]
  have hmG : ∑' x, ENNReal.ofReal (W.mass x) * G x < ∞ := by
    have h := (hI ι V W hW).2.1 g
    change ∑' x, ENNReal.ofReal (W.mass x) * G x = C * ∑' x, ENNReal.ofReal (W.mass x) * g x at h
    rw [h]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [tsum_eq_sum (s := D) fun x hx => by simp [hg, hx]]
    refine ENNReal.sum_lt_top.2 fun x _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rcases hg01 x with h | h <;> simp [h]
  have hZ1 : ∀ x, W.lexpect x (fun l => ENNReal.ofReal |Z x l|) ≤ ENNReal.ofReal M * C := by
    intro x
    refine (hmono x _ (fun l => ENNReal.ofReal M * count g x l) fun l hl =>
      hZle l x hl).trans ?_
    have e : W.lexpect x (fun l => ENNReal.ofReal M * count g x l) = ENNReal.ofReal M * G x := by
      simp only [hG, KilledWalk.lexpect]
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun l => by ring
    exact e ▸ mul_le_mul_right (hGC x) _
  set Q : V → ℝ≥0∞ := fun x => W.lexpect x (fun l => ENNReal.ofReal (Z x l ^ 2)) with hQ
  have hQG : ∀ x, Q x ≤ ENNReal.ofReal M ^ 2 * (2 * C) * G x := by
    intro x
    refine (hmono x _ (fun l => ENNReal.ofReal M ^ 2 * count g x l ^ 2) fun l hl => ?_).trans ?_
    · rw [← mul_pow, ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
      exact pow_le_pow_left' (hZle l x hl) 2
    have e : W.lexpect x (fun l => ENNReal.ofReal M ^ 2 * count g x l ^ 2) =
        ENNReal.ofReal M ^ 2 * W.lexpect x (fun l => count g x l ^ 2) := by
      simp only [KilledWalk.lexpect]
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun l => by ring
    rw [e, mul_assoc]
    exact mul_le_mul_right (lexpect_count_sq_le hW hg01 hGC x) _
  have hQfin : ∀ x, Q x < ∞ := fun x => by
    refine (hQG x).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top))
      ((hGC x).trans_lt ENNReal.ofReal_lt_top))
  have hZint : ∀ x, W.Integrable x (Z x) := fun x =>
    (hZ1 x).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hZ2int : ∀ x, W.Integrable x (fun l => Z x l ^ 2) := fun x => by
    have e : (fun l => ENNReal.ofReal |Z x l ^ 2|) = fun l => ENNReal.ofReal (Z x l ^ 2) :=
      funext fun l => by rw [abs_of_nonneg (sq_nonneg (Z x l))]
    unfold KilledWalk.Integrable
    rw [e]
    exact hQfin x
  have hs1 := fun x => summable_of_integrable (hZint x)
  have hs2 := fun x => summable_of_integrable (hZ2int x)
  -- the mean and the second moment
  set w : V → ℝ := fun x => W.expect x (Z x) with hw
  set v : V → ℝ := fun x => W.expect x (fun l => Z x l ^ 2) with hv
  set P : V → WalkStep ι V → ℝ := fun x s => (W.stepWeight x s).toReal with hP
  set S : V → Finset (WalkStep ι V) := stepSet hW with hS
  have hP1 : ∀ x, ∑ s ∈ S x, P x s = 1 := sum_toReal_stepWeight hW
  have havg : ∀ (x : V) (f : WalkStep ι V → ℝ) (c : ℝ),
      ∑ s ∈ S x, P x s * (f s + c) = (∑ s ∈ S x, P x s * f s) + c := fun x f c => by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP1, one_mul]
  have hwstep : ∀ x, w x = b x + W.theta * ∑ s ∈ S x, P x s * (ζ x s + w s.2) := by
    intro x
    have h := expect_eq_step hW (hZint x)
    have hc : ∀ s : WalkStep ι V, W.expect s.2 (fun l => Z x (s :: l)) =
        (ζ x s + b x) + w s.2 := fun s => by
      simp only [hZcons]
      exact expect_add_const hW (hs1 _) _
    simp only [hc, hZnil] at h
    change w x = (1 - W.theta) * b x + W.theta * ∑ s ∈ S x, P x s * ((ζ x s + b x) + w s.2) at h
    have e : ∑ s ∈ S x, P x s * ((ζ x s + b x) + w s.2) =
        (∑ s ∈ S x, P x s * (ζ x s + w s.2)) + b x := by
      rw [← havg]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e] at h
    linear_combination h
  have hvstep : ∀ x, v x = (1 - W.theta) * b x ^ 2 + W.theta * ∑ s ∈ S x,
      P x s * ((ζ x s + b x) ^ 2 + 2 * (ζ x s + b x) * w s.2 + v s.2) := by
    intro x
    have h := expect_eq_step hW (hZ2int x)
    have hc : ∀ s : WalkStep ι V, W.expect s.2 (fun l => Z x (s :: l) ^ 2) =
        (ζ x s + b x) ^ 2 + 2 * (ζ x s + b x) * w s.2 + v s.2 := fun s => by
      simp only [hZcons]
      exact expect_sq_add_const hW (hs1 _) (hs2 _) _
    simp only [hc, hZnil] at h
    exact h
  -- the equation for the mean
  set F := W.markSource a k with hF
  have hop : ∀ x, W.net.op w x + μ * W.mass x * w x = F x := by
    intro x
    have h := hwstep x
    have hsum : ∑ s ∈ S x, P x s * (ζ x s + w s.2) =
        (∑ s ∈ S x, P x s * (ζ x s + w s.2 - w x)) + w x := by
      rw [← havg]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hjump : W.theta * ∑ s ∈ S x, P x s * (ζ x s + w s.2 - w x) =
        (κμ * W.mass x)⁻¹ * ((∑ e ∈ jumps hW x,
          (W.net.rate e.1 x e.2 : ℝ) * (a e.1 x - a e.1 e.2)) -
          ∑ e ∈ jumps hW x, (W.net.rate e.1 x e.2 : ℝ) * (w x - w e.2)) := by
      have hnone : P x (none, x) * (ζ x (none, x) + w x - w x) = 0 := by simp [hζ]
      rw [sum_stepSet hW, hnone, zero_add, ← Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hPe : P x (some e.1, e.2) = (W.net.rate e.1 x e.2 : ℝ) / (W.clock * W.mass x) := by
        simp only [hP, KilledWalk.stepWeight]
        rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (mul_pos hκ (hm x)).le, ENNReal.coe_toReal]
      rw [hPe, hθ]
      simp only [hζ, Option.elim]
      have := (hm x).ne'
      field_simp
      ring
    have hopw : W.net.op w x =
        ∑ e ∈ jumps hW x, (W.net.rate e.1 x e.2 : ℝ) * (w x - w e.2) := tsum_jumps hW x _
    have hsrc : F x = (∑ e ∈ jumps hW x,
        (W.net.rate e.1 x e.2 : ℝ) * (a e.1 x - a e.1 e.2)) + k x := by
      rw [hF, KilledWalk.markSource, tsum_jumps hW x fun e => a e.1 x - a e.1 e.2]
    rw [hsum, mul_add, hjump, ← hopw] at h
    have h' : (1 - W.theta) * w x - b x = (κμ * W.mass x)⁻¹ *
        ((∑ e ∈ jumps hW x, (W.net.rate e.1 x e.2 : ℝ) * (a e.1 x - a e.1 e.2)) -
          W.net.op w x) := by linear_combination h
    rw [h1θ] at h'
    simp only [hb] at h'
    have := (hm x).ne'
    have := hκμ0.ne'
    field_simp at h'
    rw [hsrc]
    linear_combination h'
  have hFsupp : F.support.Finite := by
    refine D.finite_toSet.subset fun x hx => ?_
    by_contra hxD
    have hkx : k x = 0 := by
      by_contra hkx
      exact hxD (Finset.mem_union_right _ (hk.mem_toFinset.2 hkx))
    refine hx ?_
    rw [hF, KilledWalk.markSource, hkx, add_zero]
    refine (tsum_congr fun e => ?_).trans tsum_zero
    by_cases hr : W.net.rate e.1 x e.2 = 0
    · simp [hr]
    by_cases hac : a e.1 x = a e.1 e.2
    · simp [hac]
    exact absurd (Finset.mem_union_left _ (Finset.mem_image.2
      ⟨(e.1, x, e.2), ha.mem_toFinset.2 ⟨hr, hac⟩, rfl⟩)) hxD
  have hwb : ∀ x, |w x| ≤ M * (κμ * W.time) := fun x => by
    have h : |w x| ≤ (W.lexpect x fun l => ENNReal.ofReal |Z x l|).toReal := by
      have hs : Summable fun l => ‖(W.pathWeight x l).toReal * Z x l‖ := (hs1 x).norm
      refine (norm_tsum_le_tsum_norm hs).trans_eq ?_
      rw [KilledWalk.lexpect, ENNReal.tsum_toReal_eq fun l =>
        ENNReal.mul_ne_top (pathWeight_ne_top hW x l) ENNReal.ofReal_ne_top]
      refine tsum_congr fun l => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs, abs_mul,
        abs_of_nonneg ENNReal.toReal_nonneg]
    refine h.trans (ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hM0 (mul_pos hκμ0 ht).le) ?_)
    rw [ENNReal.ofReal_mul hM0]
    exact hZ1 x
  have hmean : w = W.markMean a k := by
    set f : V → ℝ := fun y => F y / W.mass y with hf
    have hfsupp : f.support.Finite := hFsupp.subset fun y hy => by
      simp only [Function.mem_support, hf, ne_eq, div_eq_zero_iff, not_or] at hy ⊢
      exact hy.1
    have hg0 : ∃ c, ∀ x, |W.time * f x| ≤ c := by
      refine ⟨∑ y ∈ hfsupp.toFinset, |W.time * f y|, fun x => ?_⟩
      by_cases hx : f x = 0
      · rw [hx, mul_zero, abs_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
      · exact Finset.single_le_sum (f := fun y => |W.time * f y|) (fun _ _ => abs_nonneg _)
          (hfsupp.mem_toFinset.2 hx)
    have h := (hR ι V W hW).2.1 (fun x => W.time * f x) w hg0 ⟨_, hwb⟩ fun x => by
      rw [← hμ, hop x]
      have := (hm x).ne'
      have := ht.ne'
      simp only [hf, hμ]
      field_simp
    rw [h]
    funext x
    change W.resolvent (fun x => W.time * f x) x = W.time * W.resolvent f x
    rw [KilledWalk.resolvent, KilledWalk.resolvent, KilledWalk.expect, KilledWalk.expect,
      ← tsum_mul_left]
    exact tsum_congr fun l => by ring
  -- the variance
  set Var : V → ℝ := fun x => v x - w x ^ 2 with hVar
  have hVar0 : ∀ x, 0 ≤ Var x := fun x => by
    have h := expect_sq_add_const hW (hs1 x) (hs2 x) (-w x)
    have h0' : 0 ≤ W.expect x (fun l => (-w x + Z x l) ^ 2) :=
      tsum_nonneg fun l => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    change W.expect x (fun l => (-w x + Z x l) ^ 2) = (-w x) ^ 2 + 2 * (-w x) * w x + v x at h
    have e : Var x = (-w x) ^ 2 + 2 * (-w x) * w x + v x := by simp only [hVar]; ring
    rw [e, ← h]
    exact h0'
  set Δ : V → WalkStep ι V → ℝ := fun x s => ζ x s + w s.2 - w x with hΔ
  have hrec : ∀ x, Var x + b x ^ 2 = W.theta * (∑ s ∈ S x, P x s * Var s.2) +
      W.theta * (∑ s ∈ S x, P x s * Δ x s ^ 2) + (1 - W.theta) * w x ^ 2 := by
    intro x
    have e : ∑ s ∈ S x, P x s * ((ζ x s + b x) ^ 2 + 2 * (ζ x s + b x) * w s.2 + v s.2) =
        (∑ s ∈ S x, P x s * Δ x s ^ 2) +
          2 * (w x + b x) * (∑ s ∈ S x, P x s * (ζ x s + w s.2)) +
          (b x ^ 2 - w x ^ 2) * (∑ s ∈ S x, P x s) + ∑ s ∈ S x, P x s * Var s.2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by simp only [hΔ, hVar]; ring
    have hv' := hvstep x
    rw [e, hP1 x, mul_one] at hv'
    have hw' := hwstep x
    have hVx : Var x = v x - w x ^ 2 := rfl
    linear_combination hVx + hv' - 2 * (w x + b x) * hw'
  -- the sums
  have hθ0 : ENNReal.ofReal W.theta ≠ 0 := (ENNReal.ofReal_pos.2 h0).ne'
  have hstepE : ∀ (x : V) (f : WalkStep ι V → ℝ), (∀ s, 0 ≤ f s) →
      ∑' s, W.stepWeight x s * ENNReal.ofReal (f s) =
        ENNReal.ofReal (∑ s ∈ S x, P x s * f s) := by
    intro x f hf
    rw [ENNReal.ofReal_sum_of_nonneg fun s _ => mul_nonneg ENNReal.toReal_nonneg (hf s),
      tsum_eq_sum (s := S x) fun s hs => by rw [stepWeight_eq_zero hW x s hs, zero_mul]]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (stepWeight_ne_top hW x s)]
  have hrecE : ∀ x, ENNReal.ofReal (Var x) + ENNReal.ofReal (b x ^ 2) =
      ENNReal.ofReal W.theta * (∑' s, W.stepWeight x s * ENNReal.ofReal (Var s.2)) +
      ENNReal.ofReal W.theta * (∑' s, W.stepWeight x s * ENNReal.ofReal (Δ x s ^ 2)) +
      ENNReal.ofReal (1 - W.theta) * ENNReal.ofReal (w x ^ 2) := by
    intro x
    have hA : 0 ≤ ∑ s ∈ S x, P x s * Var s.2 :=
      Finset.sum_nonneg fun s _ => mul_nonneg ENNReal.toReal_nonneg (hVar0 _)
    have hB : 0 ≤ ∑ s ∈ S x, P x s * Δ x s ^ 2 :=
      Finset.sum_nonneg fun s _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have h1' : 0 ≤ 1 - W.theta := sub_nonneg.2 h1.le
    rw [hstepE x (fun s => Var s.2) fun s => hVar0 _,
      hstepE x (fun s => Δ x s ^ 2) fun s => sq_nonneg _, ← ENNReal.ofReal_mul h0.le,
      ← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_mul h1',
      ← ENNReal.ofReal_add (mul_nonneg h0.le hA) (mul_nonneg h0.le hB),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg h0.le hA) (mul_nonneg h0.le hB))
        (mul_nonneg h1' (sq_nonneg _)),
      ← ENNReal.ofReal_add (hVar0 x) (sq_nonneg _), hrec x]
  set Sv := ∑' x, ENNReal.ofReal (W.mass x) * Q x with hSv
  set SV := ∑' x, ENNReal.ofReal (W.mass x) * ENNReal.ofReal (Var x) with hSV
  set Sb := ∑' x, ENNReal.ofReal (W.mass x) * ENNReal.ofReal (b x ^ 2) with hSb
  set Sw := massNormSq W.mass w with hSw
  set SK := ∑' x, ENNReal.ofReal (k x ^ 2 / W.mass x) with hSK
  set En := ∑' c, W.net.cellEnergy c (fun x => w x - a c x) with hEn
  have hQv : ∀ x, Q x = ENNReal.ofReal (Var x) + ENNReal.ofReal (w x ^ 2) := fun x => by
    have hvQ : v x = (Q x).toReal := expect_of_nonneg hW x fun l => sq_nonneg _
    rw [← ENNReal.ofReal_add (hVar0 x) (sq_nonneg _)]
    have e : Var x + w x ^ 2 = v x := by simp only [hVar]; ring
    rw [e, hvQ, ENNReal.ofReal_toReal (hQfin x).ne]
  have hwsum : Sw = ∑' x, ENNReal.ofReal (W.mass x) * ENNReal.ofReal (w x ^ 2) :=
    tsum_congr fun x => ENNReal.ofReal_mul (hm x).le
  have hsplit : Sv = SV + Sw := by
    rw [hSv, hSV, hwsum, ← ENNReal.tsum_add]
    exact tsum_congr fun x => by rw [hQv, mul_add]
  have hmain : SV + Sb = ENNReal.ofReal W.theta * SV +
      ENNReal.ofReal W.theta * (ENNReal.ofReal (2 / W.clock) * En) +
      ENNReal.ofReal (1 - W.theta) * Sw := by
    have hstep := tsum_mass_step hI hW fun y => ENNReal.ofReal (Var y)
    have hinc := tsum_mass_increment hW a w
    change ∑' x, ENNReal.ofReal (W.mass x) *
      ∑' s, W.stepWeight x s * ENNReal.ofReal (Δ x s ^ 2) =
        ENNReal.ofReal (2 / W.clock) * En at hinc
    calc SV + Sb = ∑' x, (ENNReal.ofReal (W.mass x) * ENNReal.ofReal (Var x) +
          ENNReal.ofReal (W.mass x) * ENNReal.ofReal (b x ^ 2)) := ENNReal.tsum_add.symm
      _ = ∑' x, (ENNReal.ofReal W.theta * (ENNReal.ofReal (W.mass x) *
              ∑' s, W.stepWeight x s * ENNReal.ofReal (Var s.2)) +
            ENNReal.ofReal W.theta * (ENNReal.ofReal (W.mass x) *
              ∑' s, W.stepWeight x s * ENNReal.ofReal (Δ x s ^ 2)) +
            ENNReal.ofReal (1 - W.theta) *
              (ENNReal.ofReal (W.mass x) * ENNReal.ofReal (w x ^ 2))) :=
          tsum_congr fun x => by rw [← mul_add, hrecE x]; ring
      _ = ENNReal.ofReal W.theta * (∑' x, ENNReal.ofReal (W.mass x) *
              ∑' s, W.stepWeight x s * ENNReal.ofReal (Var s.2)) +
            ENNReal.ofReal W.theta * (∑' x, ENNReal.ofReal (W.mass x) *
              ∑' s, W.stepWeight x s * ENNReal.ofReal (Δ x s ^ 2)) +
            ENNReal.ofReal (1 - W.theta) *
              ∑' x, ENNReal.ofReal (W.mass x) * ENNReal.ofReal (w x ^ 2) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
            ENNReal.tsum_mul_left]
      _ = _ := by rw [hstep, hinc, ← hwsum]
  have hSvfin : Sv < ∞ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun x =>
      ENNReal.ofReal M ^ 2 * (2 * C) * (ENNReal.ofReal (W.mass x) * G x)) fun x => ?_) ?_
    · exact (mul_le_mul_right (hQG x) _).trans_eq (by ring)
    · rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
        (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top)) hmG
  have hSVfin : SV < ∞ := lt_of_le_of_lt (hsplit ▸ le_self_add) hSvfin
  have hSwfin : Sw < ∞ := lt_of_le_of_lt (hsplit ▸ le_add_self) hSvfin
  have hSKfin : SK < ∞ := by
    rw [hSK, tsum_eq_sum (s := hk.toFinset) fun x hx => by
      have : k x = 0 := by simpa using hx
      simp [this]]
    exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top
  have hSbK : Sb = ENNReal.ofReal (κμ⁻¹ ^ 2) * SK := by
    rw [hSb, hSK, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (hm x).le, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    have := (hm x).ne'
    simp only [hb]
    field_simp
  have hSbfin : Sb < ∞ := hSbK ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSKfin
  have hEnfin : En < ∞ := by
    have h : ENNReal.ofReal W.theta * (ENNReal.ofReal (2 / W.clock) * En) < ∞ := by
      refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.2 ⟨hSVfin, hSbfin⟩)
      rw [hmain]
      exact le_add_self.trans le_self_add
    refine lt_top_iff_ne_top.2 fun htop => ?_
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (div_pos two_pos hκ)).ne',
      ENNReal.mul_top hθ0] at h
    exact lt_irrefl _ h
  refine ⟨fun x => ⟨hZint x, congrFun hmean x⟩, ?_, ?_, ?_⟩
  · rw [← hmean]
    change Sv + ENNReal.ofReal (W.time / κμ) * SK =
      ENNReal.ofReal (2 * W.time) * (En + ENNReal.ofReal μ * Sw)
    have hfin1 : ENNReal.ofReal (W.time / κμ) * SK ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSKfin.ne
    have hfin2 : ENNReal.ofReal μ * Sw ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSwfin.ne
    refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨hSvfin.ne, hfin1⟩)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.2 ⟨hEnfin.ne, hfin2⟩))).1 ?_
    have hr1 : Sv.toReal = SV.toReal + Sw.toReal := by
      rw [hsplit, ENNReal.toReal_add hSVfin.ne hSwfin.ne]
    have hr2 : SV.toReal + κμ⁻¹ ^ 2 * SK.toReal = W.theta * SV.toReal +
        W.theta * (2 / W.clock * En.toReal) + (1 - W.theta) * Sw.toReal := by
      have h := congrArg ENNReal.toReal hmain
      have f1 : ENNReal.ofReal W.theta * SV ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSVfin.ne
      have f2 : ENNReal.ofReal W.theta * (ENNReal.ofReal (2 / W.clock) * En) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEnfin.ne)
      have f3 : ENNReal.ofReal (1 - W.theta) * Sw ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSwfin.ne
      rw [ENNReal.toReal_add hSVfin.ne hSbfin.ne, ENNReal.toReal_add
        (ENNReal.add_ne_top.2 ⟨f1, f2⟩) f3, ENNReal.toReal_add f1 f2, hSbK, ENNReal.toReal_mul,
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal h0.le, ENNReal.toReal_ofReal (sub_nonneg.2 h1.le),
        ENNReal.toReal_ofReal (sq_nonneg _),
        ENNReal.toReal_ofReal (div_pos two_pos hκ).le] at h
      exact h
    rw [ENNReal.toReal_add hSvfin.ne hfin1, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add hEnfin.ne hfin2, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_pos ht hκμ0).le, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hμ0.le, hr1]
    have hμt : μ * W.time = 1 := one_div_mul_cancel ht.ne'
    have hθ' : W.theta * κμ = W.clock := by rw [hθ, div_mul_cancel₀ _ hκμ0.ne']
    have h1θ' : (1 - W.theta) * κμ = μ := by rw [h1θ, div_mul_cancel₀ _ hκμ0.ne']
    have hθe : W.theta * (2 / W.clock * En.toReal) = 2 / κμ * En.toReal := by
      rw [hθ]; field_simp
    rw [hθe, h1θ, hθ] at hr2
    have hμv : μ = 1 / W.time := hμ
    have hsum : κμ = W.clock + 1 / W.time := by rw [hκμ, hμv]
    have := ht.ne'
    have := hκ.ne'
    have := hκμ0.ne'
    have h3 : SV.toReal = 2 * W.time * En.toReal + Sw.toReal -
        W.time / κμ * SK.toReal := by
      have h4 : SV.toReal * μ = 2 * En.toReal + μ * Sw.toReal - SK.toReal / κμ := by
        have hc : κμ⁻¹ * κμ = 1 := inv_mul_cancel₀ hκμ0.ne'
        linear_combination κμ * hr2 -
          (κμ⁻¹ * SK.toReal - W.clock * SV.toReal - 2 * En.toReal - μ * Sw.toReal) * hc -
          SV.toReal * hκμ
      have h7 : SV.toReal = (2 * En.toReal + μ * Sw.toReal - SK.toReal / κμ) * W.time := by
        rw [← h4, mul_assoc, hμt, mul_one]
      rw [h7]
      linear_combination Sw.toReal * hμt
    rw [h3]
    linear_combination (-2 * Sw.toReal) * hμt
  · rw [← hmean]
    exact ENNReal.add_lt_top.2 ⟨hEnfin, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSwfin⟩
  · intro x l hjump hvisit
    have key : ∀ (l : List (WalkStep ι V)) (x : V),
        (∀ (l₁ l₂ : List (WalkStep ι V)) (c : ι) (y : V), l = l₁ ++ (some c, y) :: l₂ →
          a c (WalkPath.endpoint x l₁) = a c y) →
        (∀ y ∈ WalkPath.positions x l, k y = 0) → Z x l = 0 := by
      intro l
      induction l with
      | nil =>
        intro x _ hv'
        rw [hZnil]
        simp [hb, hv' x (by simp [WalkPath.positions])]
      | cons s l ih =>
        intro x hj hv'
        have hkx : k x = 0 := hv' x (by simp [WalkPath.positions])
        have hζ0 : ζ x s = 0 := by
          obtain ⟨c, y⟩ := s
          cases c with
          | none => rfl
          | some c =>
            have h : a c x = a c y := hj [] l c y rfl
            simp [hζ, h]
        rw [hZcons, hζ0, ih s.2 (fun l₁ l₂ c y e => hj (s :: l₁) l₂ c y (by rw [e]; rfl))
          (fun y hy => hv' y (List.mem_cons_of_mem _ hy))]
        simp [hb, hkx]
    exact key l x hjump hvisit

end WalkMark

end HDHC
