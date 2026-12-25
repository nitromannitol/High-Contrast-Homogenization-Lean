module

public import HDHC.Statements.Exterior.BoundedSumTail
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The tail of a sum of independent bounded variables

Target `BoundedSumTail.Stmt`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace HDHC.X10

/-- `eˣ ≤ 1 + 2 x` on `[0, 1]`. -/
theorem exp_le_aux {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + 2 * x := by
  have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
    (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hc
  nlinarith [Real.exp_one_lt_d9]

end HDHC.X10

namespace HDHC

open X10

/-- Proof of `BoundedSumTail.Stmt`. -/
theorem BoundedSumTail.proof : BoundedSumTail.Stmt := by
  intro Ω ι _ _ P _ X M hM hX hind hb s
  have hint : ∀ i, Integrable (X i) P := fun i =>
    Integrable.of_bound (hX i).aestronglyMeasurable M (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb i ω).1]; exact (hb i ω).2)
  have hexp : ∀ i, Integrable (fun ω => Real.exp (M⁻¹ * X i ω)) P := fun i =>
    Integrable.of_bound (by fun_prop) (Real.exp 1) (.of_forall fun ω => by
      rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, inv_mul_le_iff₀ hM, mul_one]
      exact (hb i ω).2)
  have hm : ∀ i, mgf (X i) P M⁻¹ ≤ Real.exp (2 * (∫ ω, X i ω ∂P) / M) := by
    intro i
    calc mgf (X i) P M⁻¹ ≤ ∫ ω, (1 + 2 * (M⁻¹ * X i ω)) ∂P :=
          integral_mono (hexp i) (by have := hint i; fun_prop) fun ω => exp_le_aux
            (mul_nonneg (by positivity) (hb i ω).1)
            (by rw [inv_mul_le_iff₀ hM, mul_one]; exact (hb i ω).2)
      _ = 1 + 2 * (∫ ω, X i ω ∂P) / M := by
          rw [integral_add (by fun_prop) (by have := hint i; fun_prop)]
          simp only [integral_const_mul]; simp; ring
      _ ≤ _ := by rw [add_comm]; exact Real.add_one_le_exp _
  have hsum : Integrable (fun ω => Real.exp (M⁻¹ * (∑ i, X i) ω)) P :=
    Integrable.of_bound (by simp only [Finset.sum_apply]; fun_prop)
      (Real.exp (Fintype.card ι)) (.of_forall fun ω => by
      rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, inv_mul_le_iff₀ hM, Finset.sum_apply]
      calc _ ≤ ∑ _i : ι, M := Finset.sum_le_sum fun i _ => (hb i ω).2
        _ = _ := by simp [mul_comm])
  have hch := measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ i, X i) s (inv_nonneg.2 hM.le) hsum
  rw [hind.mgf_sum hX] at hch
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hset : {ω | s ≤ ∑ i, X i ω} = {ω | s ≤ (∑ i, X i) ω} := by simp
  rw [hset]
  refine hch.trans ?_
  calc _ ≤ Real.exp (-M⁻¹ * s) * ∏ i, Real.exp (2 * (∫ ω, X i ω ∂P) / M) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ => hm i)
          (Real.exp_pos _).le
    _ = _ := by
        rw [← Real.exp_sum, ← Real.exp_add]
        congr 1
        rw [← Finset.sum_div, ← Finset.mul_sum]; field_simp; ring

end HDHC
