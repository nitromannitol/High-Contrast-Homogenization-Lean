module

public import HDHC.Proofs.Compact.CoordDeriv
public import HDHC.Proofs.Compact.MeanPotential.Means
public import HDHC.Defs.Compact.Cutoff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Averages of translates

Helpers of `DifferenceCost.Stmt` and `DifferenceCostLong.Stmt`. An average `x ↦ ∫ w(p) f(x - τ(p))
dμ(p)` with bounded translations of a smooth `f` is smooth, and the derivatives fall on `f`. The
means `kernelMean χ L` and the skew potential are such averages.
-/

@[expose] public section

open MeasureTheory Matrix Filter Metric
open scoped ContDiff Topology

namespace HDHC.DiffCost

open HDHC.MeanPotential (meanKernel)

variable {d : ℕ} {β : Type*} [MeasurableSpace β]

/-- The average of the translates `f (· - τ p)` with the weight `w`. -/
noncomputable def tavg (μ : Measure β) (w : β → ℝ) (τ : β → Vec d) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Vec d → E) (x : Vec d) : E :=
  ∫ p, w p • f (x - τ p) ∂μ

/-- The weight is integrable and the translations are bounded where the weight is not zero. -/
structure IsTAvg (μ : Measure β) (w : β → ℝ) (τ : β → Vec d) : Prop where
  integrable : Integrable w μ
  measurable : Measurable τ
  bounded : ∃ R : ℝ, ∀ᵐ p ∂μ, w p ≠ 0 → ‖τ p‖ ≤ R

variable {μ : Measure β} {w : β → ℝ} {τ : β → Vec d}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsTAvg.exists_bound (h : IsTAvg μ w τ) {f : Vec d → E} (hf : Continuous f) (R₀ : ℝ) :
    ∃ C : ℝ, ∀ᵐ p ∂μ, ∀ x : Vec d, ‖x‖ ≤ R₀ → ‖w p • f (x - τ p)‖ ≤ ‖w p‖ * C := by
  obtain ⟨R, hR⟩ := h.bounded
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) (R₀ + R)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨C, ?_⟩
  filter_upwards [hR] with p hp x hx
  rcases eq_or_ne (w p) 0 with h0 | h0
  · simp [h0]
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left (hC _ ?_) (norm_nonneg _)
  rw [mem_closedBall_zero_iff]
  exact (norm_sub_le _ _).trans (add_le_add hx (hp h0))

theorem IsTAvg.aestronglyMeasurable (h : IsTAvg μ w τ) {f : Vec d → E} (hf : Continuous f)
    (x : Vec d) : AEStronglyMeasurable (fun p => w p • f (x - τ p)) μ := by
  refine h.integrable.aestronglyMeasurable.smul ?_
  exact (hf.comp_stronglyMeasurable
    (measurable_const.sub h.measurable).stronglyMeasurable).aestronglyMeasurable

theorem IsTAvg.integrable_smul (h : IsTAvg μ w τ) {f : Vec d → E} (hf : Continuous f)
    (x : Vec d) : Integrable (fun p => w p • f (x - τ p)) μ := by
  obtain ⟨C, hC⟩ := h.exists_bound hf ‖x‖
  refine Integrable.mono' (h.integrable.norm.mul_const C) (h.aestronglyMeasurable hf x) ?_
  filter_upwards [hC] with p hp
  exact hp x le_rfl

theorem IsTAvg.continuous (h : IsTAvg μ w τ) {f : Vec d → E} (hf : Continuous f) :
    Continuous (tavg μ w τ f) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨C, hC⟩ := h.exists_bound hf (‖x‖ + 1)
  refine continuousAt_of_dominated (bound := fun p => ‖w p‖ * C)
    (Eventually.of_forall (h.aestronglyMeasurable hf)) ?_ (h.integrable.norm.mul_const C)
    (Eventually.of_forall fun p => by fun_prop)
  filter_upwards [ball_mem_nhds x one_pos] with y hy
  filter_upwards [hC] with p hp
  refine hp y ?_
  have h1 := norm_le_norm_add_norm_sub' y x
  rw [mem_ball, dist_eq_norm] at hy
  linarith

theorem IsTAvg.hasFDerivAt (h : IsTAvg μ w τ) {f : Vec d → E} (hf : ContDiff ℝ ∞ f)
    (x : Vec d) : HasFDerivAt (tavg μ w τ f) (tavg μ w τ (fderiv ℝ f) x) x := by
  have hf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := h.exists_bound hf' (‖x‖ + 1)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y p => w p • f (y - τ p)) (F' := fun y p => w p • fderiv ℝ f (y - τ p))
    (bound := fun p => ‖w p‖ * C) (ball_mem_nhds x one_pos)
    (Eventually.of_forall (h.aestronglyMeasurable hf.continuous))
    (h.integrable_smul hf.continuous x) (h.aestronglyMeasurable hf' x) ?_
    (h.integrable.norm.mul_const C) (Eventually.of_forall fun p y _ => ?_)
  · filter_upwards [hC] with p hp y hy
    refine hp y ?_
    have h1 := norm_le_norm_add_norm_sub' y x
    rw [mem_ball, dist_eq_norm] at hy
    linarith
  · have h1 : HasFDerivAt f (fderiv ℝ f (y - τ p)) (y - τ p) :=
      (hf.differentiable (by simp) _).hasFDerivAt
    exact (h1.comp y ((hasFDerivAt_id y).sub_const (τ p))).const_smul (w p)

end

theorem IsTAvg.contDiff (h : IsTAvg μ w τ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Vec d → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (tavg μ w τ f) := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing E with
  | zero => exact contDiff_zero.2 (h.continuous hf.continuous)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_fderiv]
    refine ⟨fun x => (h.hasFDerivAt hf x).differentiableAt, by simp, ?_⟩
    have e : fderiv ℝ (tavg μ w τ f) = tavg μ w τ (fderiv ℝ f) :=
      funext fun x => (h.hasFDerivAt hf x).fderiv
    rw [e]
    exact ih (hf.fderiv_right (by simp))

/-- The derivatives of an average are the averages of the derivatives. -/
theorem IsTAvg.coordDeriv (h : IsTAvg μ w τ) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : Vec d → E} (hf : ContDiff ℝ ∞ f) (L : Mat d) :
    ∀ {k : ℕ} (j : Fin k → Fin d) (x : Vec d),
      HDHC.coordDeriv L j (tavg μ w τ f) x = tavg μ w τ (HDHC.coordDeriv L j f) x := by
  intro k
  induction k with
  | zero => intro j x; simp only [coordDeriv_zero]
  | succ k ih =>
    intro j x
    have hg : ContDiff ℝ ∞ (HDHC.coordDeriv L (Fin.tail j) f) := contDiff_coordDeriv L _ hf
    have e : HDHC.coordDeriv L (Fin.tail j) (tavg μ w τ f) =
        tavg μ w τ (HDHC.coordDeriv L (Fin.tail j) f) := funext (ih _)
    rw [coordDeriv_succ L j (h.contDiff hf), e, (h.hasFDerivAt hg x).fderiv, tavg,
      ContinuousLinearMap.integral_apply
        (h.integrable_smul (hg.continuous_fderiv (by simp)) x)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [_root_.smul_apply]
    rw [coordDeriv_succ L j hf]

/-! ## The means -/

theorem kernelMean_eq_tavg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (χ : Vec d → ℝ)
    (L : Mat d) (g : Vec d → E) : kernelMean χ L g = tavg volume (meanKernel χ L) id g := by
  funext x
  rw [MeanPotential.kernelMean_eq_integral]
  rfl

/-- A function that vanishes outside the unit ball. -/
def InBall (ψ : Vec d → ℝ) : Prop := ∀ u, ψ u ≠ 0 → vecNormSq u < 1

theorem InBall.of_isBump {χ : Vec d → ℝ} (h : IsBump χ) : InBall χ := by
  intro u hu
  obtain ⟨v, hv, e⟩ := h.support (subset_tsupport χ hu)
  have : u = v := by simpa using e
  rwa [this]

theorem norm_le_one_of_vecNormSq_lt {u : Vec d} (hu : vecNormSq u < 1) : ‖u‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have h1 : u i * u i ≤ vecNormSq u :=
    Finset.single_le_sum (f := fun i => u i * u i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

theorem exists_norm_le_of_meanKernel {χ : Vec d → ℝ} (hb : InBall χ) {L : Mat d}
    (hL : IsUnit L.det) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y, meanKernel χ L y ≠ 0 → ‖y‖ ≤ R := by
  obtain ⟨C, hC0, hC⟩ := (LinearMap.toContinuousLinearMap (mulVecLin L)).isBoundedLinearMap.bound
  refine ⟨C, hC0.le, fun y hy => ?_⟩
  have hu := hb _ (right_ne_zero_of_mul hy)
  have e : y = L *ᵥ (L⁻¹ *ᵥ y) := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hL, one_mulVec]
  have h1 := hC (L⁻¹ *ᵥ y)
  rw [LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, ← e] at h1
  exact h1.trans (mul_le_of_le_one_right hC0.le (norm_le_one_of_vecNormSq_lt hu))

theorem integrable_meanKernel_mul {χ : Vec d → ℝ} (hχ : Continuous χ) (hb : InBall χ) {L : Mat d}
    (hL : IsUnit L.det) {m : Vec d → ℝ} (hm : Continuous m) :
    Integrable (fun y => meanKernel χ L y * m y) := by
  obtain ⟨R, -, hR⟩ := exists_norm_le_of_meanKernel hb hL
  have hc : Continuous (meanKernel χ L) := continuous_const.mul
    (hχ.comp (LinearMap.toContinuousLinearMap (mulVecLin L⁻¹)).continuous)
  refine (hc.mul hm).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) R) fun y hy => ?_)
  rcases eq_or_ne (meanKernel χ L y) 0 with h | h
  · simp [h]
  exact absurd (mem_closedBall_zero_iff.2 (hR y h)) hy

theorem isTAvg_meanKernel {χ : Vec d → ℝ} (hχ : Continuous χ) (hb : InBall χ) {L : Mat d}
    (hL : IsUnit L.det) : IsTAvg volume (meanKernel χ L) id where
  integrable := by simpa using integrable_meanKernel_mul hχ hb hL (m := fun _ => 1) continuous_const
  measurable := measurable_id
  bounded := by
    obtain ⟨R, -, hR⟩ := exists_norm_le_of_meanKernel hb hL
    exact ⟨R, Eventually.of_forall hR⟩

theorem contDiff_kernelMean {χ : Vec d → ℝ} (hχ : Continuous χ) (hb : InBall χ) {L : Mat d}
    (hL : IsUnit L.det) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Vec d → E} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (kernelMean χ L g) := by
  rw [kernelMean_eq_tavg]
  exact (isTAvg_meanKernel hχ hb hL).contDiff hg

theorem coordDeriv_kernelMean {χ : Vec d → ℝ} (hχ : Continuous χ) (hb : InBall χ) {L : Mat d}
    (hL : IsUnit L.det) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Vec d → E} (hg : ContDiff ℝ ∞ g) (M : Mat d) {k : ℕ} (j : Fin k → Fin d) (x : Vec d) :
    HDHC.coordDeriv M j (kernelMean χ L g) x = kernelMean χ L (HDHC.coordDeriv M j g) x := by
  rw [kernelMean_eq_tavg, kernelMean_eq_tavg]
  exact (isTAvg_meanKernel hχ hb hL).coordDeriv hg M j x

/-! ## The skew potential -/

/-- The measure of the pairs `(y, s)` of the skew potential. -/
noncomputable def pairMeasure (d : ℕ) : Measure (Vec d × ℝ) :=
  volume.prod (volume.restrict (Set.Ioc 0 1))

theorem isTAvg_skew {χ : Vec d → ℝ} (hχ : Continuous χ) (hb : InBall χ) {L : Mat d}
    (hL : IsUnit L.det) (a : Fin d) :
    IsTAvg (pairMeasure d) (fun p => meanKernel χ L p.1 * p.1 a) (fun p => p.2 • p.1) where
  integrable := by
    have h1 := integrable_meanKernel_mul hχ hb hL (m := fun y => y a) (continuous_apply a)
    have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      integrable_const 1
    simpa [pairMeasure] using h1.mul_prod h2
  measurable := measurable_snd.smul measurable_fst
  bounded := by
    obtain ⟨R, hR0, hR⟩ := exists_norm_le_of_meanKernel hb hL
    refine ⟨R, ?_⟩
    have h1 : ∀ᵐ p ∂pairMeasure d, p.2 ∈ Set.Ioc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h1] with p hp h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp.2).trans (hR _ (left_ne_zero_of_mul h))

theorem skewPotential_eq {χ : Vec d → ℝ} (hχ : Continuous χ) (hb : InBall χ) {L : Mat d}
    (hL : IsUnit L.det) {D : Vec d → Vec d} (hD : Continuous D) (x : Vec d) (i j : Fin d) :
    skewPotential χ L D x i j =
      tavg (pairMeasure d) (fun p => meanKernel χ L p.1 * p.1 j) (fun p => p.2 • p.1)
          (fun y => D y i) x -
        tavg (pairMeasure d) (fun p => meanKernel χ L p.1 * p.1 i) (fun p => p.2 • p.1)
          (fun y => D y j) x := by
  have h1 := (isTAvg_skew hχ hb hL j).integrable_smul (f := fun y => D y i)
    ((continuous_apply i).comp hD) x
  have h2 := (isTAvg_skew hχ hb hL i).integrable_smul (f := fun y => D y j)
    ((continuous_apply j).comp hD) x
  rw [tavg, tavg, ← integral_sub h1 h2, pairMeasure, integral_prod]
  · simp only [skewPotential, Matrix.of_apply]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [meanKernel]
    ring
  · exact h1.sub h2

theorem contDiff_skewPotential {χ : Vec d → ℝ} (hχ : Continuous χ) (hb : InBall χ) {L : Mat d}
    (hL : IsUnit L.det) {D : Vec d → Vec d} (hD : ContDiff ℝ ∞ D) (i j : Fin d) :
    ContDiff ℝ ∞ (fun x => skewPotential χ L D x i j) := by
  simp only [skewPotential_eq hχ hb hL hD.continuous]
  exact ((isTAvg_skew hχ hb hL j).contDiff (contDiff_pi.1 hD i)).sub
    ((isTAvg_skew hχ hb hL i).contDiff (contDiff_pi.1 hD j))

/-- The derivatives of the skew potential fall on the field. -/
theorem coordDeriv_skewPotential {χ : Vec d → ℝ} (hχ : Continuous χ) (hb : InBall χ)
    {L : Mat d} (hL : IsUnit L.det) {D : Vec d → Vec d} (hD : ContDiff ℝ ∞ D) (M : Mat d)
    {k : ℕ} (l : Fin k → Fin d) (x : Vec d) (i j : Fin d) :
    HDHC.coordDeriv M l (fun x => skewPotential χ L D x i j) x =
      skewPotential χ L (HDHC.coordDeriv M l D) x i j := by
  have hD' : ContDiff ℝ ∞ (HDHC.coordDeriv M l D) := contDiff_coordDeriv M l hD
  have hc : ∀ a : Fin d, (fun y => HDHC.coordDeriv M l D y a) =
      HDHC.coordDeriv M l (fun y => D y a) := fun a => funext fun y =>
    (coordDeriv_clm M l hD (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a) y).symm
  have hA : ∀ a b : Fin d, ContDiff ℝ ∞ (tavg (pairMeasure d)
      (fun p => meanKernel χ L p.1 * p.1 a) (fun p => p.2 • p.1) (fun y => D y b)) := fun a b =>
    (isTAvg_skew hχ hb hL a).contDiff (contDiff_pi.1 hD b)
  rw [skewPotential_eq hχ hb hL hD'.continuous, hc, hc,
    ← (isTAvg_skew hχ hb hL j).coordDeriv (contDiff_pi.1 hD i),
    ← (isTAvg_skew hχ hb hL i).coordDeriv (contDiff_pi.1 hD j)]
  simp only [skewPotential_eq hχ hb hL hD.continuous]
  rw [coordDeriv_eq_apply M l ((hA j i).sub (hA i j)), coordDeriv_eq_apply M l (hA j i),
    coordDeriv_eq_apply M l (hA i j),
    fun_iteratedFDeriv_sub_apply ((hA j i).contDiffAt.of_le (by exact_mod_cast le_top))
      ((hA i j).contDiffAt.of_le (by exact_mod_cast le_top))]
  rfl

end HDHC.DiffCost
