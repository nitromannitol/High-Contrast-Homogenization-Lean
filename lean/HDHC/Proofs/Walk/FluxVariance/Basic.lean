module

public import HDHC.Proofs.Walk.AffineResolvent.Geometry
public import HDHC.Proofs.Walk.WalkProjection.Sum
public import HDHC.Defs.Walk.Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Elementary inequalities and boxes

Helpers for node (6.6): Cauchy-Schwarz for integrals and sums in `[0, ∞]`, and the box of the cells
near a point. -/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.W8

theorem lintegral_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, g x ^ 2 ∂μ := by
  have h := pow_le_pow_left' (ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    Real.HolderConjugate.two_two hf hg) 2
  have h2 : ∀ w : ℝ≥0∞, (w ^ (1 / 2 : ℝ)) ^ 2 = w := fun w => by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  rw [mul_pow, h2, h2] at h
  simpa only [Pi.mul_apply, ENNReal.rpow_two] using h

theorem tsum_mul_sq_le {α : Type*} (p f g : α → ℝ≥0∞) :
    (∑' a, p a * (f a * g a)) ^ 2 ≤ (∑' a, p a * f a ^ 2) * ∑' a, p a * g a ^ 2 := by
  let _ : MeasurableSpace α := ⊤
  have h : ∀ h : α → ℝ≥0∞, ∫⁻ a, h a ∂(Measure.count.withDensity p) = ∑' a, p a * h a :=
    fun h => by
      rw [lintegral_withDensity_eq_lintegral_mul _ measurable_from_top measurable_from_top,
        lintegral_count]
      rfl
  have h1 := lintegral_mul_sq_le (μ := Measure.count.withDensity p) (f := f) (g := g)
    measurable_from_top.aemeasurable measurable_from_top.aemeasurable
  rwa [h, h, h] at h1

theorem tsum_mul_sq_le' {α : Type*} (f g : α → ℝ≥0∞) :
    (∑' a, f a * g a) ^ 2 ≤ (∑' a, f a ^ 2) * ∑' a, g a ^ 2 := by
  simpa using tsum_mul_sq_le (fun _ => 1) f g

theorem add_sq_le_two_mul (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) one_le_two
  norm_num at h
  exact h

/-- The cells that can contain a point within `R` of `x₀`. -/
noncomputable def cellBoxLo {d : ℕ} (x₀ : Vec d) (R : ℝ) : Fin d → ℤ := fun i => ⌈x₀ i - R - 1⌉

/-- The upper corner of the box of `cellBoxLo`. -/
noncomputable def cellBoxHi {d : ℕ} (x₀ : Vec d) (R : ℝ) : Fin d → ℤ := fun i => ⌊x₀ i + R + 1⌋

theorem abs_cell_sub_le {d n : ℕ} {x₀ : Vec d} {y : Contact d n} {R : ℝ}
    (h : ‖y.point - x₀‖ ≤ R) (i : Fin d) : |(y.1 i : ℝ) - x₀ i| ≤ R + 1 / 2 := by
  have h1 : ‖intVec y.1 - x₀‖ ≤ R + 1 / 2 := by
    have h2 := norm_sub_le_norm_sub_add_norm_sub (intVec y.1) y.point x₀
    rw [norm_sub_rev (intVec y.1) y.point] at h2
    have h3 := WalkW7.norm_point_sub_cell_le y
    linarith
  have h4 := (norm_le_pi_norm (intVec y.1 - x₀) i).trans h1
  simpa [intVec, Real.norm_eq_abs] using h4

theorem mem_cellBox {d n : ℕ} {x₀ : Vec d} {y : Contact d n} {R : ℝ} (h : ‖y.point - x₀‖ ≤ R) :
    y.1 ∈ Finset.Icc (cellBoxLo x₀ R) (cellBoxHi x₀ R) := by
  have h1 := fun i => abs_le.1 (abs_cell_sub_le h i)
  refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
  · refine Int.ceil_le.2 ?_
    linarith [(h1 i).1]
  · refine Int.le_floor.2 ?_
    linarith [(h1 i).2]

theorem cellBox_side {d : ℕ} (x₀ : Vec d) (R : ℝ) (i : Fin d) :
    (cellBoxHi x₀ R i : ℝ) - cellBoxLo x₀ R i + 1 ≤ 2 * R + 3 := by
  have h1 := Int.floor_le (x₀ i + R + 1)
  have h2 := Int.le_ceil (x₀ i - R - 1)
  change (⌊x₀ i + R + 1⌋ : ℝ) - ⌈x₀ i - R - 1⌉ + 1 ≤ 2 * R + 3
  linarith

theorem card_cellBox {d : ℕ} (x₀ : Vec d) {R : ℝ} (hR : 0 ≤ R) :
    ((Finset.Icc (cellBoxLo x₀ R) (cellBoxHi x₀ R)).card : ℝ) ≤ (2 * R + 3) ^ d := by
  rw [Pi.card_Icc]
  push_cast
  refine (Finset.prod_le_prod₀ (g := fun _ => 2 * R + 3) (fun _ _ => Nat.cast_nonneg _)
    fun i _ => ?_).trans (by simp)
  rw [Int.card_Icc]
  have h : (((cellBoxHi x₀ R i + 1 - cellBoxLo x₀ R i).toNat : ℕ) : ℝ) =
      max ((cellBoxHi x₀ R i : ℝ) - cellBoxLo x₀ R i + 1) 0 := by
    have h1 : (((cellBoxHi x₀ R i + 1 - cellBoxLo x₀ R i).toNat : ℕ) : ℤ) =
        max (cellBoxHi x₀ R i + 1 - cellBoxLo x₀ R i) 0 := Int.toNat_eq_max _
    have h2 := congrArg (fun m : ℤ => (m : ℝ)) h1
    push_cast at h2
    rw [h2]
    congr 1
    ring
  rw [h]
  exact max_le (cellBox_side x₀ R i) (by linarith)

/-- A set of terminals within a bounded distance of a point is finite. -/
theorem finite_of_norm_le {d n : ℕ} {x₀ : Vec d} {R : ℝ} {D : Set (Contact d n)}
    (h : ∀ y ∈ D, ‖y.point - x₀‖ ≤ R) : D.Finite := by
  refine Set.Finite.subset (s := ↑(Finset.Icc (cellBoxLo x₀ R) (cellBoxHi x₀ R) ×ˢ
    (Finset.univ : Finset (FacePlace d n)))) (Finset.finite_toSet _) fun y hy => ?_
  exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨mem_cellBox (h y hy), Finset.mem_univ _⟩)

/-- The sum over a set of terminals in a box of cells is at most the sum over the cells. -/
theorem tsum_subtype_le_sum_box {d n : ℕ} {N : Set (Contact d n)} {A : Finset (Fin d → ℤ)}
    (hN : ∀ y ∈ N, y.1 ∈ A) (f : Contact d n → ℝ≥0∞) :
    ∑' y : N, f y ≤ ∑ z ∈ A, ∑ s : FacePlace d n, f (z, s) := by
  classical
  rw [← Finset.sum_product', tsum_subtype]
  have h1 : ∀ y ∉ A ×ˢ (Finset.univ : Finset (FacePlace d n)), N.indicator f y = 0 :=
    fun y hy => by
      refine Set.indicator_of_notMem (fun hyN => hy ?_) _
      simp [hN y hyN]
  rw [tsum_eq_sum h1]
  exact Finset.sum_le_sum fun y _ => Set.indicator_le_self _ _ _

end HDHC.W8
