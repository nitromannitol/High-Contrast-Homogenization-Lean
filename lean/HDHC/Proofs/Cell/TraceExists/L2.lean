module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Limits of integrals of squares and products

Used for the target `HDHC.TraceExists.Stmt`: if `f_n → f` in `L²(μ)`, then `∫ f_n h → ∫ f h` and
`∫ f_n² → ∫ f²`.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace HDHC.TraceBasic

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem integral_mul_eq_inner {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ = inner ℝ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  simp [mul_comm]

theorem integral_sq_eq_norm_sq {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∫ x, f x ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← integral_mul_eq_inner]
  simp only [sq]

theorem tendsto_toLp {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2 h

theorem tendsto_integral_mul {f : ℕ → α → ℝ} {g h : α → ℝ} (hf : ∀ n, MemLp (f n) 2 μ)
    (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (ht : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * h x ∂μ) atTop (𝓝 (∫ x, g x * h x ∂μ)) := by
  simp only [fun n => integral_mul_eq_inner (hf n) hh, integral_mul_eq_inner hg hh]
  exact (tendsto_toLp hf hg ht).inner tendsto_const_nhds

theorem tendsto_integral_sq {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, MemLp (f n) 2 μ)
    (hg : MemLp g 2 μ) (ht : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 (∫ x, g x ^ 2 ∂μ)) := by
  simp only [fun n => integral_sq_eq_norm_sq (hf n), integral_sq_eq_norm_sq hg]
  exact (tendsto_toLp hf hg ht).norm.pow 2

/-- `∫ f² → 0` gives `‖f‖_{L²} → 0`. -/
theorem tendsto_eLpNorm_of_tendsto_integral_sq {f : ℕ → α → ℝ} (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ‖(hf n).toLp (f n)‖) atTop (𝓝 0) := by
    have h2 := h.sqrt
    simp only [fun n => integral_sq_eq_norm_sq (hf n), Real.sqrt_zero] at h2
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h2
  have h3 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_zero] at h3
  refine h3.congr fun n => ?_
  rw [Lp.norm_toLp, ENNReal.ofReal_toReal (hf n).eLpNorm_ne_top]

/-- `‖f_n‖_{L²} → 0` gives `∫ f_n² → 0`. -/
theorem tendsto_integral_sq_zero {f : ℕ → α → ℝ} (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 0) := by
  have h' : Tendsto (fun n => eLpNorm (fun x => f n x - (0 : α → ℝ) x) 2 μ) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, sub_zero] using h
  simpa using tendsto_integral_sq hf MemLp.zero h'

end HDHC.TraceBasic
