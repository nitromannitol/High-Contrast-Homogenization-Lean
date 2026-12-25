import HDHCPlane.Proofs.Kernel.GaussKernel.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Functions of moderate growth

Helpers for `HeatPotential.Stmt` and for `f * g_t → f`. A function is moderate if its product with
every Gaussian `e^{-a ‖z‖²}` is integrable. Functions in `L²_loc` whose squares grow polynomially on
the ellipses are moderate.
-/

open MeasureTheory Set

namespace HDHC.Plane.P7

/-- The product of `f` with every Gaussian is integrable. -/
def Moderate (f : Vec 2 → ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧
    ∀ a : ℝ, 0 < a → Integrable fun z => f z * Real.exp (-(a * ‖z‖ ^ 2))

theorem pow_mul_exp_le (n : ℕ) {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ n * Real.exp (-(a * x ^ 2)) ≤ Real.exp ((n : ℝ) ^ 2 / (4 * a)) := by
  have h1 : (1 + x) ^ n ≤ Real.exp (n * x) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp x) n
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * a * x - n)]

/-- A kernel with Gaussian decay times a moderate function is integrable. -/
theorem Moderate.integrable_mul {f k : Vec 2 → ℝ} (hf : Moderate f) (hk : AEStronglyMeasurable k)
    {C a : ℝ} {n : ℕ} (ha : 0 < a)
    (hb : ∀ z, |k z| ≤ C * (1 + ‖z‖) ^ n * Real.exp (-(a * ‖z‖ ^ 2))) :
    Integrable fun z => k z * f z := by
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hb 0)
    simpa using nonneg_of_mul_nonneg_left this (by positivity)
  refine ((hf.2 (a / 2) (by positivity)).norm.const_mul
    (C * Real.exp ((n : ℝ) ^ 2 / (4 * (a / 2))))).mono' (hk.mul hf.1) (ae_of_all _ fun z => ?_)
  have h1 := pow_mul_exp_le n (show 0 < a / 2 by positivity) (norm_nonneg z)
  have e : Real.exp (-(a * ‖z‖ ^ 2)) =
      Real.exp (-(a / 2 * ‖z‖ ^ 2)) * Real.exp (-(a / 2 * ‖z‖ ^ 2)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : |k z| ≤ C * Real.exp ((n : ℝ) ^ 2 / (4 * (a / 2))) *
      Real.exp (-(a / 2 * ‖z‖ ^ 2)) := by
    refine (hb z).trans ?_
    rw [e, show ∀ x y w : ℝ, C * x * (y * w) = C * (x * y) * w from fun _ _ _ => by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans (le_of_eq (by ring))

/-- A bounded function is moderate. -/
theorem moderate_of_bounded {f : Vec 2 → ℝ} (hf : AEStronglyMeasurable f volume) {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) : Moderate f := by
  refine ⟨hf, fun a ha => ?_⟩
  have hg : Integrable fun z : Vec 2 => Real.exp (-(a * ‖z‖ ^ 2)) := by
    have h4 : (0 : ℝ) < 1 / (4 * (a / 2)) := by positivity
    refine (integrable_exp_vecNormSq h4).1.mono'
      (by fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have := vecNormSq_le_two_mul_norm_sq z
    have e : -vecNormSq z / (4 * (1 / (4 * (a / 2)))) = -(a / 2 * vecNormSq z) := by
      field_simp
    rw [e]
    nlinarith
  exact hg.bdd_mul (c := M) hf (ae_of_all _ fun z => by simpa using hM z)

theorem summable_add_one_pow_mul_exp (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ m * Real.exp (-(a * n)) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul m ha)
  refine (h.mul_left (Real.exp a)).congr fun n => ?_
  have e : Real.exp (-(a * n)) = Real.exp a * Real.exp (-a * ((n + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]
    push_cast
    ring_nf
  rw [e]
  push_cast
  ring

/-- Local square integrability and polynomial growth on the ellipses make a function moderate. -/
theorem moderate_of_growth {q : Mat 2} {Λ : ℝ} (h : IsShape q Λ) {f : Vec 2 → ℝ}
    (hf : ∀ K : Set (Vec 2), IsCompact K → MemLp f 2 (volume.restrict K))
    (hg : ∃ (B : ℝ) (k : ℕ), ∀ r : ℝ, 1 ≤ r → ∫ x in ellipse q 0 r, f x ^ 2 ≤ B * r ^ k) :
    Moderate f := by
  obtain ⟨B, k, hB⟩ := hg
  have hsm : AEStronglyMeasurable f volume := by
    have hU : ⋃ n : ℕ, Metric.closedBall (0 : Vec 2) n = univ :=
      Metric.iUnion_closedBall_nat _
    have : AEStronglyMeasurable f (volume.restrict (⋃ n : ℕ, Metric.closedBall (0 : Vec 2) n)) :=
      AEStronglyMeasurable.iUnion fun n =>
        (hf _ (isCompact_closedBall (0 : Vec 2) n)).aestronglyMeasurable
    rwa [hU, Measure.restrict_univ] at this
  refine ⟨hsm, fun a ha => ?_⟩
  set A : ℕ → Set (Vec 2) := fun n => {z | (n : ℝ) ≤ ‖z‖ ∧ ‖z‖ < n + 1} with hA
  have hAm (n : ℕ) : MeasurableSet (A n) :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hAU : ⋃ n, A n = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.2 ⟨⌊‖z‖⌋₊, ?_, ?_⟩
    · exact Nat.floor_le (norm_nonneg z)
    · exact Nat.lt_floor_add_one _
  have hAsub (n : ℕ) : A n ⊆ Metric.closedBall (0 : Vec 2) (n + 1) := fun z hz => by
    rw [mem_closedBall_zero_iff]
    exact hz.2.le
  have hfin (n : ℕ) : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Vec 2) (n + 1))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (isCompact_closedBall _ _).measure_lt_top⟩
  have hfi (n : ℕ) : IntegrableOn f (Metric.closedBall (0 : Vec 2) (n + 1)) := by
    have := hfin n
    exact (hf _ (isCompact_closedBall _ _)).integrable one_le_two
  have hint (n : ℕ) : IntegrableOn (fun z => f z * Real.exp (-(a * ‖z‖ ^ 2))) (A n) := by
    refine Integrable.mono' ((hfi n).mono_set (hAsub n)).norm
      (hsm.restrict.mul (by fun_prop)) (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ a * ‖z‖ ^ 2 := by positivity
    linarith
  -- the integral of `|f|` over the ball of radius `n + 1`
  have hball (n : ℕ) : ∫ z in Metric.closedBall (0 : Vec 2) (n + 1), ‖f z‖ ≤
      (|B| * 2 ^ k + 4) * ((n : ℝ) + 1) ^ (k + 2) := by
    have := hfin n
    set R : ℝ := 2 * ((n : ℝ) + 1) with hR
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hR1 : 1 ≤ R := by rw [hR]; linarith
    have hsub : Metric.closedBall (0 : Vec 2) (n + 1) ⊆ ellipse q 0 R := fun z hz => by
      rw [mem_closedBall_zero_iff] at hz
      have h1 := gaugeSq_le_norm h z
      have h2 : ‖z‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
      change gaugeSq q (z - 0) < R ^ 2
      rw [sub_zero, hR]
      nlinarith
    have hell : ellipse q 0 R ⊆ Metric.closedBall (0 : Vec 2) (|Λ| * R) := fun z hz => by
      rw [mem_closedBall_zero_iff]
      have h1 : gaugeSq q z < R ^ 2 := by simpa [ellipse] using hz
      have h2 : ‖z‖ ^ 2 ≤ (|Λ| * R) ^ 2 := by
        rw [mul_pow, sq_abs]
        exact (norm_sq_le_gaugeSq h z).trans (mul_le_mul_of_nonneg_left h1.le (sq_nonneg _))
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (by positivity))).1 h2
    have hf2 : IntegrableOn (fun z => f z ^ 2) (ellipse q 0 R) :=
      (MemLp.integrable_sq (hf _ (isCompact_closedBall (0 : Vec 2) (|Λ| * R)))).mono_measure
        (Measure.restrict_mono hell le_rfl)
    have hf2b : IntegrableOn (fun z => f z ^ 2) (Metric.closedBall (0 : Vec 2) (n + 1)) :=
      hf2.mono_set hsub
    have h1 : ∫ z in Metric.closedBall (0 : Vec 2) (n + 1), f z ^ 2 ≤ |B| * R ^ k := by
      refine (setIntegral_mono_set hf2 (ae_of_all _ fun z => sq_nonneg _)
        hsub.eventuallyLE).trans ((hB R hR1).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
    have h2 : ∫ z in Metric.closedBall (0 : Vec 2) (n + 1), ‖f z‖ ≤
        ∫ z in Metric.closedBall (0 : Vec 2) (n + 1), (f z ^ 2 + 1) / 2 := by
      refine integral_mono (hfi n).norm ((hf2b.add (integrable_const 1)).div_const 2) fun z => ?_
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|f z| - 1), sq_abs (f z)]
    have hvol : volume.real (Metric.closedBall (0 : Vec 2) (n + 1)) = R ^ 2 := by
      rw [measureReal_def, Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin,
        ENNReal.toReal_ofReal (by positivity)]
    have h3 : ∫ z in Metric.closedBall (0 : Vec 2) (n + 1), (f z ^ 2 + 1) / 2 =
        ((∫ z in Metric.closedBall (0 : Vec 2) (n + 1), f z ^ 2) + R ^ 2) / 2 := by
      rw [integral_div, integral_add hf2b (integrable_const 1), setIntegral_const, hvol,
        smul_eq_mul, mul_one]
    rw [h3] at h2
    refine h2.trans ?_
    have hp1 : ((n : ℝ) + 1) ^ k ≤ ((n : ℝ) + 1) ^ (k + 2) := pow_le_pow_right₀ hn1 (by omega)
    have hp2 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ (k + 2) := pow_le_pow_right₀ hn1 (by omega)
    have h4 : |B| * R ^ k ≤ |B| * 2 ^ k * ((n : ℝ) + 1) ^ (k + 2) := by
      rw [hR, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hp1 (by positivity)
    have h5 : R ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ (k + 2) := by
      rw [hR, mul_pow]
      norm_num
      linarith
    have h6 : 0 ≤ |B| * 2 ^ k * ((n : ℝ) + 1) ^ (k + 2) := by positivity
    have h7 : 0 ≤ ((n : ℝ) + 1) ^ (k + 2) := by positivity
    rw [add_mul]
    linarith
  have hsum : Summable fun n => ∫ z in A n, ‖f z * Real.exp (-(a * ‖z‖ ^ 2))‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_add_one_pow_mul_exp (k + 2) ha).mul_left (|B| * 2 ^ k + 4))
    have h1 : ∫ z in A n, ‖f z * Real.exp (-(a * ‖z‖ ^ 2))‖ ≤
        ∫ z in A n, ‖f z‖ * Real.exp (-(a * n)) := by
      refine setIntegral_mono_on (hint n).norm
        (((hfi n).mono_set (hAsub n)).norm.mul_const _) (hAm n) fun z hz => ?_
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (norm_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ ha.le
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
      exact h2.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) hz.1 2)
    rw [integral_mul_const] at h1
    have h2 : ∫ z in A n, ‖f z‖ ≤ ∫ z in Metric.closedBall (0 : Vec 2) (n + 1), ‖f z‖ :=
      setIntegral_mono_set (hfi n).norm (ae_of_all _ fun _ => norm_nonneg _)
        (hAsub n).eventuallyLE
    refine h1.trans ((mul_le_mul_of_nonneg_right (h2.trans (hball n)) (Real.exp_pos _).le).trans
      (le_of_eq (by ring)))
  have := integrableOn_iUnion_of_summable_integral_norm hint hsum
  rwa [hAU, integrableOn_univ] at this

end HDHC.Plane.P7
