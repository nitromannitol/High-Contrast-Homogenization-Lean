module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Quadratic forms that are nonnegative on a subspace

Helper of `GeneralLoads.Stmt`: the inequality `q(Σ a_ν U_ν) ≤ (Σ a_ν²) (Σ q(U_ν))`, its form for a
convergent series with weights, and the measurability of `x ↦ q_x(X_x)`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace HDHC.LoadK6

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem map_smul_sub_smul (q : QuadraticForm ℝ E) (a b : ℝ) (u v : E) :
    q (a • u - b • v) = a ^ 2 * q u + b ^ 2 * q v - a * b * QuadraticMap.polar q u v := by
  rw [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add q, QuadraticMap.map_smul,
    QuadraticMap.map_smul, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
  simp only [smul_eq_mul]
  ring

private theorem two_mul_map_sum (q : QuadraticForm ℝ E) {ι : Type*} (s : Finset ι)
    (U : ι → E) : 2 * q (∑ i ∈ s, U i) = ∑ i ∈ s, ∑ j ∈ s, QuadraticMap.polar q (U i) (U j) := by
  have h : ∀ u v, QuadraticMap.polar q u v = q.polarBilin u v := fun _ _ => rfl
  simp only [h]
  have h2 : 2 * q (∑ i ∈ s, U i) = q.polarBilin (∑ i ∈ s, U i) (∑ j ∈ s, U j) := by
    rw [← h, QuadraticMap.polar_self]
    simp
  rw [h2, map_sum q.polarBilin U s, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => map_sum _ U s

/-- Cauchy-Schwarz for a quadratic form that is nonnegative on a subspace. -/
theorem map_sum_smul_le (q : QuadraticForm ℝ E) (W : Submodule ℝ E) (h0 : ∀ u ∈ W, 0 ≤ q u)
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) (U : ι → E) (hU : ∀ i ∈ s, U i ∈ W) :
    q (∑ i ∈ s, a i • U i) ≤ (∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, q (U i) := by
  have h1 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, q (a i • U j - a j • U i) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      h0 _ (W.sub_mem (W.smul_mem _ (hU j hj)) (W.smul_mem _ (hU i hi)))
  have h2 := two_mul_map_sum q s fun i => a i • U i
  have h3 : ∀ i j, QuadraticMap.polar q (a i • U i) (a j • U j) =
      a i * a j * QuadraticMap.polar q (U j) (U i) := by
    intro i j
    rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_comm q (U i), smul_eq_mul, smul_eq_mul, mul_assoc]
  simp only [h3] at h2
  have h4 : ∑ i ∈ s, ∑ j ∈ s, q (a i • U j - a j • U i) =
      2 * ((∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, q (U i)) -
        ∑ i ∈ s, ∑ j ∈ s, a i * a j * QuadraticMap.polar q (U j) (U i) := by
    simp only [map_smul_sub_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [two_mul]
    congr 1
    congr 1
    · rw [Finset.sum_mul_sum]
    · rw [Finset.sum_mul_sum, Finset.sum_comm]
  linarith

/-- The same without coefficients. -/
theorem map_sum_le_card_mul (q : QuadraticForm ℝ E) (W : Submodule ℝ E) (h0 : ∀ u ∈ W, 0 ≤ q u)
    {ι : Type*} (s : Finset ι) (U : ι → E) (hU : ∀ i ∈ s, U i ∈ W) :
    q (∑ i ∈ s, U i) ≤ s.card * ∑ i ∈ s, q (U i) := by
  have h := map_sum_smul_le q W h0 s (fun _ => 1) U hU
  simpa using h

section Finite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem continuous_quadraticForm (q : QuadraticForm ℝ E) : Continuous q := by
  set B : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap.comp
      q.polarBilin) with hB
  have h : (q : E → ℝ) = fun u => (1 / 2) * B u u := by
    funext u
    have : B u u = QuadraticMap.polar q u u := rfl
    rw [this, QuadraticMap.polar_self]
    simp
  rw [h]
  exact continuous_const.mul (B.continuous.clm_apply continuous_id)

/-- The inequality for a convergent series `Σ c_ν X_ν`, with weights `w_ν`. -/
theorem ofReal_map_le_of_hasSum (q : QuadraticForm ℝ E) (W : Submodule ℝ E)
    (h0 : ∀ u ∈ W, 0 ≤ q u) {ι : Type*} {c w : ι → ℝ} {X : ι → E} {Y : E} (hw : ∀ i, 0 < w i)
    (hX : ∀ i, X i ∈ W) (hY : HasSum (fun i => c i • X i) Y)
    (hs : Summable fun i => c i ^ 2 * w i) :
    ENNReal.ofReal (q Y) ≤ ENNReal.ofReal (∑' i, c i ^ 2 * w i) *
      ∑' i, ENNReal.ofReal (w i)⁻¹ * ENNReal.ofReal (q (X i)) := by
  have h : ∀ s : Finset ι, ENNReal.ofReal (q (∑ i ∈ s, c i • X i)) ≤
      ENNReal.ofReal (∑' i, c i ^ 2 * w i) *
        ∑' i, ENNReal.ofReal (w i)⁻¹ * ENNReal.ofReal (q (X i)) := by
    intro s
    have h1 := map_sum_smul_le q W h0 s (fun i => c i * √(w i)) (fun i => (√(w i))⁻¹ • X i)
      fun i _ => W.smul_mem _ (hX i)
    have h2 : ∀ i, (c i * √(w i)) • (√(w i))⁻¹ • X i = c i • X i := by
      intro i
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 (hw i)).ne', mul_one]
    have h3 : ∀ i, (c i * √(w i)) ^ 2 = c i ^ 2 * w i := by
      intro i
      rw [mul_pow, Real.sq_sqrt (hw i).le]
    have h4 : ∀ i, q ((√(w i))⁻¹ • X i) = (w i)⁻¹ * q (X i) := by
      intro i
      rw [QuadraticMap.map_smul, smul_eq_mul, ← sq, inv_pow, Real.sq_sqrt (hw i).le]
    simp only [h2, h3, h4] at h1
    have h5 : ∀ i, 0 ≤ (w i)⁻¹ * q (X i) := fun i =>
      mul_nonneg (inv_nonneg.2 (hw i).le) (h0 _ (hX i))
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ =>
      mul_nonneg (sq_nonneg _) (hw i).le), ENNReal.ofReal_sum_of_nonneg fun i _ => h5 i]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal
      (hs.sum_le_tsum s fun i _ => mul_nonneg (sq_nonneg _) (hw i).le)) ?_
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (ENNReal.sum_le_tsum s)
    rw [ENNReal.ofReal_mul (inv_nonneg.2 (hw i).le)]
  have ht : Tendsto (fun s : Finset ι => ENNReal.ofReal (q (∑ i ∈ s, c i • X i))) atTop
      (𝓝 (ENNReal.ofReal (q Y))) :=
    ENNReal.tendsto_ofReal (((continuous_quadraticForm q).tendsto Y).comp hY)
  exact le_of_tendsto ht (Eventually.of_forall h)

/-- `x ↦ q_x (X_x)` is measurable if every `x ↦ q_x u` is and `X` is. -/
theorem measurable_quadraticForm_apply {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [BorelSpace E] {q : Ω → QuadraticForm ℝ E} (hq : ∀ u, Measurable fun x => q x u)
    {X : Ω → E} (hX : Measurable X) : Measurable fun x => q x (X x) := by
  set B := Module.finBasis ℝ E with hB
  have hpolar : ∀ u v, Measurable fun x => QuadraticMap.polar (q x) u v := fun u v =>
    ((hq (u + v)).sub (hq u)).sub (hq v)
  have h : (fun x => q x (X x)) = fun x => (1 / 2) * ∑ i, ∑ j,
      B.coord i (X x) * B.coord j (X x) * QuadraticMap.polar (q x) (B i) (B j) := by
    funext x
    have h1 := two_mul_map_sum (q x) Finset.univ fun i => B.coord i (X x) • B i
    have h2 : ∑ i, B.coord i (X x) • B i = X x := by
      simp [Module.Basis.coord_apply, B.sum_repr]
    rw [h2] at h1
    have h3 : ∀ i j, QuadraticMap.polar (q x) (B.coord i (X x) • B i) (B.coord j (X x) • B j) =
        B.coord i (X x) * B.coord j (X x) * QuadraticMap.polar (q x) (B i) (B j) := by
      intro i j
      rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul,
        mul_assoc]
    simp only [h3] at h1
    linarith
  rw [h]
  have hc : ∀ i, Measurable fun x => B.coord i (X x) := fun i =>
    (LinearMap.continuous_of_finiteDimensional (B.coord i)).measurable.comp hX
  exact (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((hc i).mul (hc j)).mul (hpolar _ _)).const_mul _

end Finite

end HDHC.LoadK6
