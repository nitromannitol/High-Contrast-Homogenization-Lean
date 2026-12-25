module

public import HDHC.Defs.Walk.Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Paths and lattice distances

Helper for `AdjointFar.Stmt`: Cauchy-Schwarz for the path sums, the steps of a path of positive
weight, and distances of cells.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace HDHC.T4

/-- Cauchy-Schwarz for a weighted sum of a function that lives on the set `V`. -/
theorem sq_tsum_mul_le {α : Type*} [Countable α] (P F : α → ℝ≥0∞) (V : Set α)
    (h : ∀ l, P l ≠ 0 → F l ≠ 0 → l ∈ V) :
    (∑' l, P l * F l) ^ 2 ≤ (∑' l, P l * F l ^ 2) * ∑' l, P l * V.indicator 1 l := by
  let : MeasurableSpace α := ⊤
  have hm : ∀ f : α → ℝ≥0∞, AEMeasurable f Measure.count := fun f =>
    (measurable_from_top (f := f)).aemeasurable
  have hsq : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  set f : α → ℝ≥0∞ := fun l => P l ^ (1 / 2 : ℝ) * F l with hf
  set g : α → ℝ≥0∞ := fun l => P l ^ (1 / 2 : ℝ) * V.indicator 1 l with hg
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count Real.HolderConjugate.two_two
    (hm f) (hm g)
  simp only [lintegral_count, Pi.mul_apply] at h1
  have hfg : ∀ l, f l * g l = P l * F l := by
    intro l
    have h2 : f l * g l = (P l ^ (1 / 2 : ℝ)) ^ 2 * (F l * V.indicator 1 l) := by
      simp only [hf, hg]
      ring
    rw [h2, hsq]
    by_cases hP : P l = 0
    · simp [hP]
    by_cases hF : F l = 0
    · simp [hF]
    simp [h l hP hF]
  have hff : ∀ l, f l ^ (2 : ℝ) = P l * F l ^ 2 := by
    intro l
    rw [ENNReal.rpow_two]
    simp only [hf, mul_pow, hsq]
  have hgg : ∀ l, g l ^ (2 : ℝ) = P l * V.indicator 1 l := by
    intro l
    rw [ENNReal.rpow_two]
    simp only [hg, mul_pow, hsq]
    by_cases hl : l ∈ V <;> simp [hl]
  simp only [hfg, hff, hgg] at h1
  refine (pow_le_pow_left' h1 2).trans_eq ?_
  rw [mul_pow, hsq, hsq]

section Path

variable {ι V : Type*}

/-- Every step of a path of positive weight has positive weight. -/
theorem stepWeight_ne_zero_of_pathWeight (W : KilledWalk ι V) {s : WalkStep ι V}
    {l₂ : List (WalkStep ι V)} : ∀ (l₁ : List (WalkStep ι V)) (x : V),
      W.pathWeight x (l₁ ++ s :: l₂) ≠ 0 → W.stepWeight (WalkPath.endpoint x l₁) s ≠ 0
  | [], x, h => by
      simp only [List.nil_append, KilledWalk.pathWeight] at h
      exact (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 h).1).2
  | s' :: l₁, x, h => by
      simp only [List.cons_append, KilledWalk.pathWeight] at h
      exact stepWeight_ne_zero_of_pathWeight W l₁ s'.2 (mul_ne_zero_iff.1 h).2

theorem rate_ne_zero_of_stepWeight (W : KilledWalk ι V) {x y : V} {c : ι}
    (h : W.stepWeight x (some c, y) ≠ 0) : W.net.rate c x y ≠ 0 := by
  intro h0
  exact h (by simp [KilledWalk.stepWeight, h0])

end Path

section Lattice

variable {d : ℕ}

theorem latticeSize_sub_le (a b c : Fin d → ℤ) :
    latticeSize (a - c) ≤ latticeSize (a - b) + latticeSize (b - c) := by
  refine Finset.sup_le fun i hi => ?_
  have h1 : ((a - b) i).natAbs ≤ latticeSize (a - b) :=
    Finset.le_sup (f := fun i => ((a - b) i).natAbs) hi
  have h2 : ((b - c) i).natAbs ≤ latticeSize (b - c) :=
    Finset.le_sup (f := fun i => ((b - c) i).natAbs) hi
  simp only [Pi.sub_apply] at h1 h2 ⊢
  omega

theorem latticeSize_sub_le_of_mem {k : ℕ} {z z' : Fin d → ℤ} (h : z' ∈ latticeBox k z) :
    latticeSize (z - z') ≤ k := by
  refine Finset.sup_le fun i _ => ?_
  simp only [latticeBox, Finset.mem_Icc, Pi.le_def] at h
  have h1 := h.1 i
  have h2 := h.2 i
  simp only [Pi.sub_apply]
  omega

/-- The distance in the lattice is the maximum distance. -/
theorem latticeSize_le_dist_add {k : ℕ} {x y z : Fin d → ℤ} (h : y ∈ latticeBox k z) :
    (latticeSize (x - z) : ℝ) ≤ dist x y + k := by
  by_cases hd : (Finset.univ : Finset (Fin d)).Nonempty
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hd fun i => ((x - z) i).natAbs
    have h1 : (((y - z) i).natAbs) ≤ k := by
      refine le_trans (Finset.le_sup (f := fun i => ((y - z) i).natAbs) (Finset.mem_univ i)) ?_
      simp only [latticeBox, Finset.mem_Icc, Pi.le_def] at h
      refine Finset.sup_le fun j _ => ?_
      have h1 := h.1 j
      have h2 := h.2 j
      simp only [Pi.sub_apply]
      omega
    have h2 : |((x i : ℝ)) - y i| ≤ dist x y := by
      rw [← Int.dist_eq]
      exact dist_le_pi_dist x y i
    have h3 : |((y i : ℝ)) - z i| ≤ k := by
      have h4 : ((((y - z) i).natAbs : ℕ) : ℝ) = |((y i : ℝ)) - z i| := by
        rw [Nat.cast_natAbs]
        push_cast [Pi.sub_apply]
        rfl
      rw [← h4]
      exact_mod_cast h1
    have h5 : ((((x - z) i).natAbs : ℕ) : ℝ) = |((x i : ℝ)) - z i| := by
      rw [Nat.cast_natAbs]
      push_cast [Pi.sub_apply]
      rfl
    rw [latticeSize, hi, h5]
    have := abs_sub_le ((x i : ℝ)) (y i) (z i)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hd
    rw [latticeSize, hd, Finset.sup_empty]
    simp only [bot_eq_zero, Nat.cast_zero]
    positivity

theorem latticeBox_eq_image (k : ℕ) (z : Fin d → ℤ) :
    latticeBox k z = (latticeBox k (0 : Fin d → ℤ)).image fun o => z + o := by
  ext w
  simp only [latticeBox, Finset.mem_image, Finset.mem_Icc, Pi.le_def, Pi.zero_apply, zero_sub,
    zero_add]
  constructor
  · intro h
    refine ⟨w - z, ⟨fun i => ?_, fun i => ?_⟩, add_sub_cancel z w⟩
    · have := h.1 i
      simp only [Pi.sub_apply]
      omega
    · have := h.2 i
      simp only [Pi.sub_apply]
      omega
  · rintro ⟨o, h, rfl⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := h.1 i
      simp only [Pi.add_apply]
      omega
    · have := h.2 i
      simp only [Pi.add_apply]
      omega

/-- Bounded overlap: a sum over boxes is at most the number of cells of a box times the sum. -/
theorem tsum_sum_latticeBox_le (k : ℕ) (G : (Fin d → ℤ) → ℝ≥0∞) :
    ∑' z, ∑ z' ∈ latticeBox k z, G z' ≤
      (latticeBox k (0 : Fin d → ℤ)).card * ∑' z, G z := by
  have h1 : ∀ z : Fin d → ℤ, ∑ z' ∈ latticeBox k z, G z' =
      ∑ o ∈ latticeBox k (0 : Fin d → ℤ), G (z + o) := by
    intro z
    rw [latticeBox_eq_image k z, Finset.sum_image fun _ _ _ _ h => add_left_cancel h]
  simp only [h1]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun o _ => le_of_eq ?_
  exact (Equiv.addRight o).tsum_eq G

end Lattice

end HDHC.T4
