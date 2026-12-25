module

public import HDHC.Defs.Compact.Fields
public import HDHC.Defs.Network.Facts
public import HDHC.Defs.Cube.Sanity
public import HDHC.Proofs.Walk.AdjointObservation.Glue
public import HDHC.Proofs.Compact.KernelMean
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The smooth field `J` of a current

Helpers for `FieldRegularity.Stmt` and the statements on the two fields: the segment means `∫_0^1
f(x - t w) dt`, the field `J_z` of one cell, its integral and its pairing with a gradient, and `div
J = 0` for a current field.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

namespace FieldFlux

variable {d n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ## Segment means -/

/-- `∫_0^1 f(x - t w) dt`. -/
noncomputable def segMean (f : Vec d → V) (w x : Vec d) : V := ∫ t in (0 : ℝ)..1, f (x - t • w)

theorem continuous_segMean {f : Vec d → V} (hf : Continuous f) (w : Vec d) :
    Continuous (segMean f w) := by
  have h : Continuous (Function.uncurry fun (x : Vec d) (t : ℝ) => f (x - t • w)) := by
    exact hf.comp (continuous_fst.sub (continuous_snd.smul continuous_const))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 1

theorem hasFDerivAt_segMean [CompleteSpace V] {f : Vec d → V} (hf : ContDiff ℝ 1 f) (w x : Vec d) :
    HasFDerivAt (segMean f w) (segMean (fderiv ℝ f) w x) x := by
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hK : IsCompact ((fun q : Vec d × ℝ => q.1 - q.2 • w) ''
      (Metric.closedBall x 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
    ((isCompact_closedBall x 1).prod isCompact_Icc).image
      (continuous_fst.sub (continuous_snd.smul continuous_const))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hfd.continuousOn
  have hc : ∀ y : Vec d, Continuous fun t : ℝ => f (y - t • w) := fun y =>
    hf.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))
  have h := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (𝕜 := ℝ) (F := fun y t => f (y - t • w)) (F' := fun y t => fderiv ℝ f (y - t • w))
    (x₀ := x) (a := 0) (b := 1) (bound := fun _ => B) (s := Metric.ball x 1)
    (Metric.ball_mem_nhds x one_pos)
    (Filter.Eventually.of_forall fun y => (hc y).aestronglyMeasurable)
    ((hc x).intervalIntegrable _ _)
    (hfd.comp (continuous_const.sub
      (continuous_id.smul continuous_const))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht y hy => by
      refine hB _ ⟨(y, t), ⟨Metric.ball_subset_closedBall hy, ?_⟩, rfl⟩
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact Set.Ioc_subset_Icc_self ht)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ y _ => by
      have h1 := (hf.differentiable one_ne_zero (y - t • w)).hasFDerivAt
      exact h1.comp y ((hasFDerivAt_id y).sub_const (t • w)))
  exact h

theorem contDiff_segMean_nat (k : ℕ) (w : Vec d) :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {f : Vec d → V},
      ContDiff ℝ ∞ f → ContDiff ℝ k (segMean f w) := by
  induction k with
  | zero =>
    intro V _ _ _ f hf
    exact contDiff_zero.2 (continuous_segMean hf.continuous w)
  | succ k ih =>
    intro V _ _ _ f hf
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_top)
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_segMean hf1 w x).differentiableAt, by simp, ?_⟩
    have e : fderiv ℝ (segMean f w) = segMean (fderiv ℝ f) w :=
      funext fun x => (hasFDerivAt_segMean hf1 w x).fderiv
    rw [e]
    exact ih (hf.fderiv_right le_rfl)

theorem contDiff_segMean {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : Vec d → V} (hf : ContDiff ℝ ∞ f) (w : Vec d) : ContDiff ℝ ∞ (segMean f w) :=
  contDiff_infty.2 fun k => contDiff_segMean_nat k w hf

/-- All derivatives of a segment mean fall on the function. -/
theorem iteratedFDeriv_segMean (w : Vec d) {k : ℕ} : ∀ {f : Vec d → ℝ}, ContDiff ℝ ∞ f →
    ∀ (m : Fin k → Vec d) x, iteratedFDeriv ℝ k (segMean f w) x m =
      segMean (fun y => iteratedFDeriv ℝ k f y m) w x := by
  induction k with
  | zero => intro f _ m x; simp
  | succ k ih =>
    intro f hf m x
    have step : ∀ (g : Vec d → ℝ), ContDiff ℝ ∞ g → ∀ y,
        iteratedFDeriv ℝ (k + 1) g y m =
          iteratedFDeriv ℝ k (fun y => fderiv ℝ g y (m (Fin.last k))) y (Fin.init m) := by
      intro g hg y
      rw [iteratedFDeriv_succ_apply_right]
      have hfd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right le_rfl
      have e := (ContinuousLinearMap.apply ℝ ℝ (m (Fin.last k))).iteratedFDeriv_comp_left
        (hfd.contDiffAt (x := y)) (i := k) (by exact_mod_cast le_top)
      exact (congrArg (fun T => T (Fin.init m)) e).symm
    have hd : ContDiff ℝ ∞ fun y => fderiv ℝ f y (m (Fin.last k)) :=
      (hf.fderiv_right le_rfl).clm_apply contDiff_const
    have hfun : (fun y => fderiv ℝ (segMean f w) y (m (Fin.last k))) =
        segMean (fun y => fderiv ℝ f y (m (Fin.last k))) w := by
      funext y
      have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_top)
      rw [(hasFDerivAt_segMean hf1 w y).fderiv]
      have hc : Continuous fun t : ℝ => fderiv ℝ f (y - t • w) :=
        (hf1.continuous_fderiv one_ne_zero).comp
          (continuous_const.sub (continuous_id.smul continuous_const))
      exact ((ContinuousLinearMap.apply ℝ ℝ (m (Fin.last k))).intervalIntegral_comp_comm
        (hc.intervalIntegrable 0 1)).symm
    rw [step _ (contDiff_segMean hf w), hfun, ih hd]
    simp only [step f hf]

theorem abs_segMean_le {f : Vec d → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) (w x : Vec d) :
    |segMean f w x| ≤ B := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t => f (x - t • w)) (C := B) fun t _ => by
      rw [Real.norm_eq_abs]; exact hB _
  simpa [segMean, Real.norm_eq_abs] using h

theorem abs_segMean_sub_le {f : Vec d → ℝ} (hf : Continuous f) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) (w w' x : Vec d) :
    |segMean f w x - segMean f w' x| ≤ L * ‖w - w'‖ := by
  have hc : ∀ v : Vec d, Continuous fun t : ℝ => f (x - t • v) := fun v =>
    hf.comp (continuous_const.sub (continuous_id.smul continuous_const))
  rw [segMean, segMean, ← intervalIntegral.integral_sub ((hc w).intervalIntegrable _ _)
    ((hc w').intervalIntegrable _ _)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t => f (x - t • w) - f (x - t • w')) (C := L * ‖w - w'‖) fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs]
      refine (hlip _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
      rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.1.le,
        norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  simpa [Real.norm_eq_abs] using h

/-! ## The bump -/

theorem bump_eq_zero {ρ : Vec d → ℝ} (hρ : IsBump ρ) {x : Vec d} (hx : 1 ≤ vecNormSq x) :
    ρ x = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  obtain ⟨v, hv, e⟩ := hρ.support h
  rw [Matrix.one_mulVec, zero_add] at e
  subst e
  exact absurd hv (not_lt.2 hx)

theorem sq_le_vecNormSq (x : Vec d) (i : Fin d) : x i ^ 2 ≤ vecNormSq x := by
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem abs_point_le_half (a : Terminal d n) (i : Fin d) : |a.point i| ≤ 1 / 2 :=
  Terminal.point_mem a i

/-! ## The field of one cell -/

theorem cellFlux_eq (ρ : Vec d → ℝ) (c : Vec d) (H : Terminal d n → ℝ) (z : Fin d → ℤ)
    (x : Vec d) : cellFlux ρ c H z x =
      ∑ a, ((H a - flatCurrent c a) * segMean ρ a.point (x - intVec z)) • a.point := rfl

theorem contDiff_cellFlux {ρ : Vec d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (c : Vec d)
    (H : Terminal d n → ℝ) (z : Fin d → ℤ) : ContDiff ℝ ∞ (cellFlux ρ c H z) := by
  have e : cellFlux ρ c H z = fun x =>
      ∑ a, ((H a - flatCurrent c a) * segMean ρ a.point (x - intVec z)) • a.point :=
    funext fun x => cellFlux_eq ρ c H z x
  rw [e]
  refine ContDiff.sum fun a _ => ?_
  have h : ContDiff ℝ ∞ fun x : Vec d => segMean ρ a.point (x - intVec z) :=
    (contDiff_segMean hρ a.point).comp (contDiff_id.sub contDiff_const)
  have h' : ContDiff ℝ ∞ fun x : Vec d =>
      (H a - flatCurrent c a) * segMean ρ a.point (x - intVec z) := contDiff_const.mul h
  exact h'.smul contDiff_const

/-- `J_z` vanishes at the points at distance at least one from the cell. -/
theorem cellFlux_eq_zero_of_far {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    (H : Terminal d n → ℝ) (z : Fin d → ℤ) {y : Vec d}
    (hy : ∀ y' ∈ closedCell d, 1 ≤ eucDist y (intVec z + y')) : cellFlux ρ c H z y = 0 := by
  rw [cellFlux_eq]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h0 : segMean ρ a.point (y - intVec z) = 0 := by
    rw [segMean, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)),
      intervalIntegral.integral_zero]
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hmem : t • a.point ∈ closedCell d := by
      intro i
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (abs_point_le_half a i)
    have h1 := hy _ hmem
    refine bump_eq_zero hρ ?_
    rw [sub_sub]
    rwa [eucDist, Real.le_sqrt zero_le_one (vecNormSq_nonneg _), one_pow] at h1
  rw [h0, mul_zero, zero_smul]

/-- A bound for the cells that meet the support of `J_z` near the ball of radius `r`. -/
noncomputable def fluxRadius (r : ℝ) : ℕ := ⌈r⌉₊ + 3

theorem cellFlux_eq_zero_of_notMem {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    (H : Terminal d n → ℝ) {r : ℝ} {z : Fin d → ℤ} (hz : z ∉ latticeBox (fluxRadius r) 0)
    {y : Vec d} (hy : ∀ i, |y i| ≤ r) : cellFlux ρ c H z y = 0 := by
  refine cellFlux_eq_zero_of_far hρ c H z fun y' hy' => ?_
  rw [latticeBox, Finset.mem_Icc, not_and_or, Pi.le_def, Pi.le_def] at hz
  have hr : r ≤ ⌈r⌉₊ := Nat.le_ceil r
  have key : ∃ i, 1 ≤ |y i - (intVec z + y') i| := by
    rcases hz with hz | hz
    · obtain ⟨i, hi⟩ := not_forall.1 hz
      refine ⟨i, ?_⟩
      have h2 : (z i : ℝ) ≤ -(⌈r⌉₊ : ℝ) - 4 := by
        have : z i ≤ -(⌈r⌉₊ : ℤ) - 4 := by
          simp only [Pi.zero_apply, fluxRadius] at hi; push_cast at hi; omega
        exact_mod_cast this
      have h3 := abs_le.1 (hy i)
      have h4 := abs_le.1 (hy' i)
      refine le_trans ?_ (le_abs_self _)
      simp only [intVec, Pi.add_apply]; linarith [h3.1, h4.2]
    · obtain ⟨i, hi⟩ := not_forall.1 hz
      refine ⟨i, ?_⟩
      have h2 : (⌈r⌉₊ : ℝ) + 4 ≤ z i := by
        have : (⌈r⌉₊ : ℤ) + 4 ≤ z i := by
          simp only [Pi.zero_apply, fluxRadius] at hi; push_cast at hi; omega
        exact_mod_cast this
      have h3 := abs_le.1 (hy i)
      have h4 := abs_le.1 (hy' i)
      refine le_trans ?_ (neg_le_abs _)
      simp only [intVec, Pi.add_apply]; linarith [h3.2, h4.1]
  obtain ⟨i, hi⟩ := key
  rw [eucDist, Real.le_sqrt zero_le_one (vecNormSq_nonneg _), one_pow]
  refine le_trans ?_ (sq_le_vecNormSq _ i)
  rw [Pi.sub_apply, ← sq_abs]
  exact one_le_pow₀ hi

theorem hasCompactSupport_segMean {ρ : Vec d → ℝ} (hρ : IsBump ρ) (a : Terminal d n) :
    HasCompactSupport (segMean ρ a.point) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) 2) fun x hx => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_two, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  rw [Real.norm_eq_abs, not_le] at hi
  rw [segMean, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)),
    intervalIntegral.integral_zero]
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  refine bump_eq_zero hρ (le_trans ?_ (sq_le_vecNormSq _ i))
  have h1 : |t * a.point i| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (abs_point_le_half a i)
  have h2 : 1 ≤ |x i - t * a.point i| := by
    have := abs_sub_abs_le_abs_sub (x i) (t * a.point i)
    linarith
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sq_abs]
  exact one_le_pow₀ h2

theorem hasCompactSupport_cellFlux {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    (H : Terminal d n → ℝ) (z : Fin d → ℤ) : HasCompactSupport (cellFlux ρ c H z) := by
  have h : HasCompactSupport fun x : Vec d =>
      ∑ a : Terminal d n, ((H a - flatCurrent c a) * segMean ρ a.point x) • a.point := by
    have hs : ∀ s : Finset (Terminal d n), HasCompactSupport fun x : Vec d =>
        ∑ a ∈ s, ((H a - flatCurrent c a) * segMean ρ a.point x) • a.point := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => exact HasCompactSupport.intro isCompact_empty fun x _ => by simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (((hasCompactSupport_segMean hρ a).mul_left).smul_right).add ih
    exact hs _
  have e : cellFlux ρ c H z = (fun x : Vec d =>
      ∑ a : Terminal d n, ((H a - flatCurrent c a) * segMean ρ a.point x) • a.point) ∘
        Homeomorph.subRight (intVec z) := by
    funext x
    rw [cellFlux_eq]
    rfl
  rw [e]
  exact h.comp_homeomorph _

theorem fluxField_eq_sum {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    (H : (Fin d → ℤ) → Terminal d n → ℝ) {r : ℝ} {y : Vec d} (hy : ∀ i, |y i| ≤ r) :
    fluxField ρ c H y = ∑ z ∈ latticeBox (fluxRadius r) 0, cellFlux ρ c (H z) z y :=
  tsum_eq_sum fun z hz => cellFlux_eq_zero_of_notMem hρ c (H z) hz hy

theorem contDiff_fluxField {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    (H : (Fin d → ℤ) → Terminal d n → ℝ) : ContDiff ℝ ∞ (fluxField ρ c H) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  set r := ‖x‖ + 1 with hr
  have hsum : ContDiff ℝ ∞ fun y => ∑ z ∈ latticeBox (fluxRadius r) 0, cellFlux ρ c (H z) z y :=
    ContDiff.sum fun z _ => contDiff_cellFlux hρ.contDiff c (H z) z
  refine hsum.contDiffAt.congr_of_eventuallyEq ?_
  refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds x one_pos) fun y hy => ?_
  refine fluxField_eq_sum hρ c H fun i => ?_
  have h1 : ‖y - x‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hy
  have h2 : ‖y‖ ≤ r := by
    have := norm_le_norm_add_norm_sub' y x
    linarith
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm y i).trans h2

/-! ## Pairing with a gradient -/

/-- `∫ ρ(u) θ(u + p) du`. -/
noncomputable def testMean (ρ θ : Vec d → ℝ) (p : Vec d) : ℝ := ∫ u, ρ u * θ (u + p)

theorem testMean_eq_kernelMean {ρ : Vec d → ℝ} (hρ : IsBump ρ) (θ : Vec d → ℝ) (p : Vec d) :
    testMean ρ θ p = kernelMean ρ 1 θ p := by
  rw [testMean, kernelMean_eq_integral_comp ρ (by simp) θ p]
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp [hρ.even, sub_eq_add_neg, add_comm]

private theorem integrable_interval_prod {F : ℝ → Vec d → ℝ}
    (hF : Continuous (Function.uncurry F)) {K : Set (Vec d)} (hK : IsCompact K)
    (h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∉ K, F t y = 0) :
    Integrable (Function.uncurry F) ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod volume) := by
  rw [Set.uIoc_of_le zero_le_one]
  have hr : (volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume : Measure (Vec d)) =
      (volume.prod volume).restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hr]
  have hS : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  have h1 : IntegrableOn (Function.uncurry F) (Set.Icc (0 : ℝ) 1 ×ˢ K) (volume.prod volume) :=
    hF.continuousOn.integrableOn_compact hS
  refine IntegrableOn.of_forall_sdiff_eq_zero h1
    (measurableSet_Ioc.prod MeasurableSet.univ) fun q hq => ?_
  obtain ⟨⟨ht, -⟩, hq⟩ := hq
  have ht' := Set.Ioc_subset_Icc_self ht
  exact h0 q.1 ht' q.2 fun h => hq ⟨ht', h⟩

theorem integral_segMean_mul_fderiv {ρ θ : Vec d → ℝ} (hρ : IsBump ρ) (hθ : ContDiff ℝ 1 θ)
    (z : Vec d) (a : Terminal d n) :
    ∫ y, segMean ρ a.point (y - z) * fderiv ℝ θ y a.point =
      testMean ρ θ (z + a.point) - testMean ρ θ z := by
  set v := a.point with hv
  have hθd : Continuous fun y => fderiv ℝ θ y v :=
    (hθ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hρc : Continuous ρ := hρ.contDiff.continuous
  have hsupp := hρ.hasCompactSupport.isCompact
  have h1 : ∀ y, segMean ρ v (y - z) * fderiv ℝ θ y v =
      ∫ t in (0 : ℝ)..1, ρ (y - z - t • v) * fderiv ℝ θ y v := fun y => by
    rw [segMean, intervalIntegral.integral_mul_const]
  simp_rw [h1]
  have hK1 : IsCompact ((fun q : ℝ × Vec d => q.2 + z + q.1 • v) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ tsupport ρ)) :=
    (isCompact_Icc.prod hsupp).image (by fun_prop)
  rw [← intervalIntegral_integral_swap (integrable_interval_prod
    (F := fun t y => ρ (y - z - t • v) * fderiv ℝ θ y v)
    (by
      refine Continuous.mul (hρc.comp ?_) (hθd.comp continuous_snd)
      exact (continuous_snd.sub continuous_const).sub (continuous_fst.smul continuous_const))
    hK1 fun t ht y hy => by
      rw [image_eq_zero_of_notMem_tsupport (f := ρ) (x := y - z - t • v), zero_mul]
      intro h
      refine hy ⟨(t, y - z - t • v), ⟨ht, h⟩, ?_⟩
      simp only
      abel)]
  have h2 : ∀ t : ℝ, ∫ y, ρ (y - z - t • v) * fderiv ℝ θ y v =
      ∫ u, ρ u * fderiv ℝ θ (u + z + t • v) v := by
    intro t
    rw [← integral_add_right_eq_self (fun y => ρ (y - z - t • v) * fderiv ℝ θ y v) (z + t • v)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [← add_assoc]
    rw [show u + z + t • v - z - t • v = u by abel]
  simp_rw [h2]
  rw [intervalIntegral_integral_swap (integrable_interval_prod
    (F := fun t u => ρ u * fderiv ℝ θ (u + z + t • v) v)
    (by
      refine Continuous.mul (hρc.comp continuous_snd) (hθd.comp ?_)
      exact (continuous_snd.add continuous_const).add (continuous_fst.smul continuous_const))
    hsupp fun t _ u hu => by rw [image_eq_zero_of_notMem_tsupport hu, zero_mul])]
  have h3 : ∀ u : Vec d, ∫ t in (0 : ℝ)..1, ρ u * fderiv ℝ θ (u + z + t • v) v =
      ρ u * θ (u + (z + v)) - ρ u * θ (u + z) := by
    intro u
    rw [intervalIntegral.integral_const_mul]
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => θ (u + z + t • v))
        (fderiv ℝ θ (u + z + t • v) v) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => u + z + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add (u + z)
      exact (hθ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h1
    have hc : Continuous fun t : ℝ => fderiv ℝ θ (u + z + t • v) v :=
      hθd.comp (continuous_const.add (continuous_id.smul continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable _ _), one_smul, zero_smul, add_zero, add_assoc, mul_sub]
  simp_rw [h3]
  have hi : ∀ p : Vec d, Integrable fun u => ρ u * θ (u + p) := fun p =>
    (hρc.mul (hθ.continuous.comp (continuous_id.add continuous_const)))
      |>.integrable_of_hasCompactSupport
      hρ.hasCompactSupport.mul_right
  rw [integral_sub (hi _) (hi _), testMean, testMean]

/-- `∫ J_z · ∇θ = Σ_x (H - H⁰)(x) (θ̄(x) - θ̄(z))`. -/
theorem integral_fderiv_cellFlux {ρ θ : Vec d → ℝ} (hρ : IsBump ρ) (hθ : ContDiff ℝ 1 θ)
    (c : Vec d) (H : Terminal d n → ℝ) (z : Fin d → ℤ) :
    ∫ y, fderiv ℝ θ y (cellFlux ρ c H z y) = ∑ a, (H a - flatCurrent c a) *
      (testMean ρ θ (intVec z + a.point) - testMean ρ θ (intVec z)) := by
  have h1 : ∀ y, fderiv ℝ θ y (cellFlux ρ c H z y) = ∑ a, (H a - flatCurrent c a) *
      (segMean ρ a.point (y - intVec z) * fderiv ℝ θ y a.point) := by
    intro y
    rw [cellFlux_eq, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul, mul_assoc]
  simp_rw [h1]
  have hi : ∀ a : Terminal d n, Integrable fun y =>
      segMean ρ a.point (y - intVec z) * fderiv ℝ θ y a.point := by
    intro a
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((continuous_segMean hρ.contDiff.continuous _).comp
        (continuous_id.sub continuous_const)).mul
        ((hθ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    · exact ((hasCompactSupport_segMean hρ a).comp_homeomorph
        (Homeomorph.subRight (intVec z))).mul_right
  rw [integral_finsetSum _ fun a _ => (hi a).const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, integral_segMean_mul_fderiv hρ hθ]

private theorem sum_flux_sub (c : Vec d) {H : Terminal d n → ℝ} (hH : IsZeroTotal H)
    (f : Terminal d n → ℝ) (K : ℝ) :
    ∑ a, (H a - flatCurrent c a) * (f a - K) = ∑ a, (H a - flatCurrent c a) * f a := by
  have h0 : ∑ a, (H a - flatCurrent c a) = 0 := by
    rw [Finset.sum_sub_distrib, hH, isZeroTotal_flatCurrent c, sub_zero]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h0, zero_mul, sub_zero]

/-- With currents of total zero the value at the center drops out. -/
theorem integral_fderiv_cellFlux' {ρ θ : Vec d → ℝ} (hρ : IsBump ρ) (hθ : ContDiff ℝ 1 θ)
    (c : Vec d) {H : Terminal d n → ℝ} (hH : IsZeroTotal H) (z : Fin d → ℤ) :
    ∫ y, fderiv ℝ θ y (cellFlux ρ c H z y) =
      ∑ a, (H a - flatCurrent c a) * testMean ρ θ (intVec z + a.point) := by
  rw [integral_fderiv_cellFlux hρ hθ, sum_flux_sub c hH]

/-- `j_C(H⁰) = c`. -/
theorem cellMoment_flatCurrent (c : Vec d) : cellMoment (flatCurrent c : Terminal d n → ℝ) = c := by
  funext i
  have hfl : ∀ a : Terminal d n, a.point i * flatCurrent c a =
      contactArea d n * (c a.dir * (a.sign * a.point i)) := by
    intro a
    have : vecDot c a.normal = c a.dir * a.sign := by
      rw [vecDot, Finset.sum_eq_single a.dir]
      · simp [Terminal.normal]
      · intro j _ hj
        simp [Terminal.normal, hj]
      · simp
    rw [flatCurrent, this]; ring
  simp only [cellMoment, hfl]
  rw [← (Terminal.equivSigma d n).symm.sum_comp, Fintype.sum_sigma,
    Finset.sum_eq_single i]
  · have h : ∀ y : Bool × ({j : Fin d // j ≠ i} → Fin (3 ^ n)),
        contactArea d n * (c ((Terminal.equivSigma d n).symm ⟨i, y⟩).dir *
          (((Terminal.equivSigma d n).symm ⟨i, y⟩).sign *
            ((Terminal.equivSigma d n).symm ⟨i, y⟩).point i)) = contactArea d n * c i / 2 := by
      intro y
      have hs : ((Terminal.equivSigma d n).symm ⟨i, y⟩).sign *
          ((Terminal.equivSigma d n).symm ⟨i, y⟩).point i = 1 / 2 := by
        change (⟨i, y.1, y.2⟩ : Terminal d n).sign * (⟨i, y.1, y.2⟩ : Terminal d n).point i = 1 / 2
        cases hy : y.1 <;> norm_num [Terminal.point, Terminal.sign]
      rw [hs]
      change contactArea d n * (c i * (1 / 2)) = _
      ring
    rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    push_cast
    rw [contactArea, mesh, inv_pow]
    field_simp
  · intro j _ hj
    have hij : i ≠ j := fun h => hj h.symm
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    have e : ∀ b : Bool, (Terminal.equivSigma d n).symm ⟨j, (b, k)⟩ = ⟨j, b, k⟩ := fun _ => rfl
    simp only [e]
    simp [Terminal.point, Terminal.sign, hij]
    ring
  · simp

/-- `∫ J_z = j_{C_z}(H) - c`. -/
theorem integral_cellFlux {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d) {H : Terminal d n → ℝ}
    (hH : IsZeroTotal H) (z : Fin d → ℤ) :
    ∫ y, cellFlux ρ c H z y = cellMoment H - c := by
  have hint : Integrable (cellFlux ρ c H z) :=
    (contDiff_cellFlux hρ.contDiff c H z).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_cellFlux hρ c H z)
  funext i
  have e := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).integral_comp_comm hint
  simp only [ContinuousLinearMap.proj_apply] at e
  rw [← e]
  have hθ : ContDiff ℝ 1 fun y : Vec d => y i := contDiff_apply ℝ ℝ i
  have hfd : ∀ y : Vec d, fderiv ℝ (fun y : Vec d => y i) y =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i := fun y =>
    (hasFDerivAt_apply (𝕜 := ℝ) i y).fderiv
  have h1 : ∫ y, cellFlux ρ c H z y i =
      ∫ y, fderiv ℝ (fun y : Vec d => y i) y (cellFlux ρ c H z y) := by
    simp_rw [hfd]; rfl
  have htm : ∀ p : Vec d, testMean ρ (fun y => y i) p = p i := by
    intro p
    have hρc : Continuous ρ := hρ.contDiff.continuous
    have hi1 : Integrable fun u => ρ u * u i :=
      (hρc.mul (continuous_apply i)).integrable_of_hasCompactSupport
        hρ.hasCompactSupport.mul_right
    have hi2 : Integrable fun u => ρ u * p i :=
      (hρc.mul continuous_const).integrable_of_hasCompactSupport hρ.hasCompactSupport.mul_right
    have hodd : ∫ u, ρ u * u i = 0 := by
      have h := integral_neg_eq_self (fun u : Vec d => ρ u * u i) volume
      simp only [hρ.even, Pi.neg_apply, mul_neg, integral_neg] at h
      linarith
    rw [testMean]
    simp only [Pi.add_apply, mul_add]
    rw [integral_add hi1 hi2, hodd, integral_mul_const, hρ.integral, one_mul, zero_add]
  rw [h1, integral_fderiv_cellFlux' hρ hθ c hH]
  simp only [htm, Pi.add_apply]
  have hz := sum_flux_sub c hH (fun a => intVec z i + a.point i) (intVec z i)
  simp only [add_sub_cancel_left] at hz
  rw [← hz, Pi.sub_apply]
  conv_rhs => rw [← cellMoment_flatCurrent (n := n) c]
  simp only [cellMoment, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-! ## The divergence -/

/-- A current field is orthogonal to every function on the terminals, on a large enough box. -/
theorem sum_box_dotProduct_eq_zero {F : (Fin d → ℤ) → Terminal d n → ℝ} (hF : IsCurrentField F)
    (v : Contact d n → ℝ) (s : Finset (Fin d → ℤ))
    (hs : ∀ x, v x ≠ 0 → contactCells x ⊆ s) : ∑ z ∈ s, F z ⬝ᵥ cellVolt v z = 0 := by
  classical
  set G : (Fin d → ℤ) → Terminal d n → ℝ := fun z => if z ∈ s then F z else 0 with hG
  have hG0 : ∀ z ∉ s, G z = 0 := fun z hz => ite_eq_right hz
  have h := AdjointObservation.hasSum_glueSum_mul hG0 v
  have h0 : ∀ x, glueSum G x * v x = 0 := by
    intro x
    by_cases hv : v x = 0
    · rw [hv, mul_zero]
    have hsub := hs x hv
    have e : glueSum G x = glueSum F x := by
      unfold glueSum
      refine tsum_congr fun z => Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : glue z a = x
      · have hz : z ∈ s := hsub (AdjointObservation.mem_contactCells_of_glue ha)
        simp only [ha, ↓reduceIte, hG, hz]
      · simp only [ha, ↓reduceIte]
    rw [e, hF.2 x, zero_mul]
  simp only [h0] at h
  have h2 := h.unique hasSum_zero
  refine (Finset.sum_congr rfl fun z hz => ?_).trans h2
  simp only [hG, hz, ↓reduceIte]

theorem isCurrentField_flatCurrent (c : Vec d) :
    IsCurrentField (fun _ : Fin d → ℤ => (flatCurrent c : Terminal d n → ℝ)) := by
  refine ⟨fun _ => isZeroTotal_flatCurrent c, fun x => ?_⟩
  obtain ⟨w, i, j⟩ := x
  set a₁ : Terminal d n := ⟨i, true, j⟩ with ha₁
  set a₂ : Terminal d n := ⟨i, false, j⟩ with ha₂
  have key : ∀ (z : Fin d → ℤ) (a : Terminal d n), glue z a = (w, ⟨i, j⟩) ↔
      (z = w ∧ a = a₁) ∨ (z = w + Pi.single i 1 ∧ a = a₂) := by
    intro z a
    obtain ⟨k, p, s⟩ := a
    cases p
    · simp only [glue, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, ha₁, ha₂,
        Terminal.mk.injEq, Sigma.mk.injEq]
      constructor
      · rintro ⟨h1, rfl, h3⟩
        refine Or.inr ⟨?_, by trivial, by trivial, h3⟩
        rw [← h1, sub_add_cancel]
      · rintro (⟨-, -, h, -⟩ | ⟨rfl, rfl, -, h⟩)
        · exact absurd h (by simp)
        · exact ⟨add_sub_cancel_right _ _, by trivial, h⟩
    · simp only [glue, ↓reduceIte, Prod.mk.injEq, ha₁, ha₂, Terminal.mk.injEq, Sigma.mk.injEq]
      constructor
      · rintro ⟨h1, rfl, h3⟩
        exact Or.inl ⟨h1, by trivial, by trivial, h3⟩
      · rintro (⟨h1, h2, -, h3⟩ | ⟨-, -, h, -⟩)
        · exact ⟨h1, h2, h3⟩
        · exact absurd h (by simp)
  have hne : w ≠ w + Pi.single i 1 := by
    intro h
    have := congrFun h i
    simp at this
  unfold glueSum
  rw [tsum_eq_sum (s := {w, w + Pi.single i 1}) fun z hz => Finset.sum_eq_zero fun a _ => by
    rw [ite_eq_right]
    intro h
    rcases (key z a).1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hz (by simp [h1])
    · exact hz (by simp [h1])]
  rw [Finset.sum_pair hne]
  have h1 : ∀ a : Terminal d n, glue w a = (w, ⟨i, j⟩) ↔ a = a₁ := fun a => by
    rw [key]
    exact ⟨fun h => h.elim And.right fun h => absurd h.1 hne, fun h => Or.inl ⟨rfl, h⟩⟩
  have h2 : ∀ a : Terminal d n, glue (w + Pi.single i 1) a = (w, ⟨i, j⟩) ↔ a = a₂ := fun a => by
    rw [key]
    exact ⟨fun h => h.elim (fun h => absurd h.1 hne.symm) And.right, fun h => Or.inr ⟨rfl, h⟩⟩
  simp only [h1, h2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h3 : a₂ = a₁.opposite := rfl
  rw [h3, flatCurrent_opposite, add_neg_cancel]

/-- `div J = 0` in the sense of distributions. -/
theorem integral_fderiv_fluxField {ρ θ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    {H : (Fin d → ℤ) → Terminal d n → ℝ} (hH : IsCurrentField H) (hθ : ContDiff ℝ 1 θ)
    (hθs : HasCompactSupport θ) : ∫ y, fderiv ℝ θ y (fluxField ρ c H y) = 0 := by
  obtain ⟨r, hr⟩ := hθs.isCompact.isBounded.subset_closedBall (0 : Vec d)
  have hθ0 : ∀ y : Vec d, ¬(∀ i, |y i| ≤ max r 0) → θ y = 0 ∧ fderiv ℝ θ y = 0 := by
    intro y hy
    have h : y ∉ tsupport θ := by
      intro h
      have h1 := hr h
      rw [mem_closedBall_zero_iff] at h1
      refine hy fun i => ?_
      rw [← Real.norm_eq_abs]
      exact ((norm_le_pi_norm y i).trans h1).trans (le_max_left _ _)
    exact ⟨image_eq_zero_of_notMem_tsupport h, fderiv_of_notMem_tsupport ℝ h⟩
  set r' := max r 0 with hr'
  have hr'0 : 0 ≤ r' := le_max_right _ _
  set s := latticeBox (d := d) (fluxRadius (r' + 1)) 0 with hs
  have h1 : ∀ y, fderiv ℝ θ y (fluxField ρ c H y) =
      ∑ z ∈ s, fderiv ℝ θ y (cellFlux ρ c (H z) z y) := by
    intro y
    by_cases hy : ∀ i, |y i| ≤ r'
    · rw [fluxField_eq_sum hρ c H (r := r' + 1) fun i => (hy i).trans (by linarith), ← hs,
        map_sum]
    · rw [(hθ0 y hy).2]
      simp
  simp_rw [h1]
  have hi : ∀ z, Integrable fun y => fderiv ℝ θ y (cellFlux ρ c (H z) z y) := by
    intro z
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hθ.continuous_fderiv one_ne_zero).clm_apply
        (contDiff_cellFlux hρ.contDiff c (H z) z).continuous
    · refine HasCompactSupport.intro (hasCompactSupport_cellFlux hρ c (H z) z).isCompact
        fun y hy => ?_
      rw [image_eq_zero_of_notMem_tsupport hy, map_zero]
  rw [integral_finsetSum _ fun z _ => hi z]
  simp_rw [fun z => integral_fderiv_cellFlux' hρ hθ c (hH.1 z) z]
  set v : Contact d n → ℝ := fun x => testMean ρ θ x.point with hv
  have hvz : ∀ z (a : Terminal d n), testMean ρ θ (intVec z + a.point) = cellVolt v z a := by
    intro z a
    rw [hv, cellVolt, glue_point]
  have hsupp : ∀ x, v x ≠ 0 → contactCells x ⊆ s := by
    intro x hx
    have hp : ∀ i, |x.point i| ≤ r' + 1 := by
      by_contra h
      obtain ⟨i, hi⟩ := not_forall.1 h
      refine hx ?_
      rw [hv]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u => ?_)
      by_cases hu : ρ u = 0
      · simp [hu]
      have hu1 : |u i| ≤ 1 := by
        by_contra hc
        refine hu (bump_eq_zero hρ (le_trans ?_ (sq_le_vecNormSq u i)))
        rw [← sq_abs]
        exact one_le_pow₀ (not_le.1 hc).le
      have h2 := (hθ0 (u + x.point) fun h => ?_).1
      · simp [h2]
      have h3 := h i
      rw [Pi.add_apply] at h3
      have h4 := abs_sub_abs_le_abs_sub (x.point i) (-u i)
      rw [abs_neg, sub_neg_eq_add, add_comm (x.point i)] at h4
      exact hi (by linarith)
    intro z hz
    have hx1 : ∀ i, |((x.1 i : ℤ) : ℝ)| ≤ r' + 2 := by
      intro i
      have h1 := abs_le.1 (hp i)
      have h2 := abs_le.1 (abs_point_le_half
        (⟨x.2.1, true, x.2.2⟩ : Terminal d n) i)
      simp only [Contact.point, Pi.add_apply, intVec] at h1
      exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have hzi : ∀ i, |((z i : ℤ) : ℝ)| ≤ r' + 3 := by
      intro i
      have h1 := abs_le.1 (hx1 i)
      simp only [contactCells, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (hx1 i).trans (by linarith)
      · have h2 : (0 : ℝ) ≤ ((Pi.single x.2.1 (1 : ℤ) : Fin d → ℤ) i : ℝ) ∧
            ((Pi.single x.2.1 (1 : ℤ) : Fin d → ℤ) i : ℝ) ≤ 1 := by
          rcases eq_or_ne i x.2.1 with h | h
          · subst h; simp
          · simp [h]
        rw [Pi.add_apply, Int.cast_add]
        exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    have hc : r' + 1 ≤ ⌈r' + 1⌉₊ := Nat.le_ceil _
    have hb : ∀ i, -(fluxRadius (r' + 1) : ℤ) ≤ z i ∧ z i ≤ fluxRadius (r' + 1) := by
      intro i
      have h1 := abs_le.1 (hzi i)
      have h2 : (z i : ℝ) ≤ (fluxRadius (r' + 1) : ℝ) := by
        rw [fluxRadius]; push_cast; linarith [h1.2]
      have h3 : -(fluxRadius (r' + 1) : ℝ) ≤ (z i : ℝ) := by
        rw [fluxRadius]; push_cast; linarith [h1.1]
      exact ⟨by exact_mod_cast h3, by exact_mod_cast h2⟩
    rw [hs, latticeBox, Finset.mem_Icc]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · simpa using (hb i).1
    · simpa using (hb i).2
  have hsum : ∀ F : (Fin d → ℤ) → Terminal d n → ℝ, IsCurrentField F →
      ∑ z ∈ s, ∑ a, F z a * testMean ρ θ (intVec z + a.point) = 0 := by
    intro F hF
    simp_rw [hvz]
    exact sum_box_dotProduct_eq_zero hF v s hsupp
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hsum H hH, hsum _ (isCurrentField_flatCurrent c), sub_zero]

end FieldFlux

end HDHC
