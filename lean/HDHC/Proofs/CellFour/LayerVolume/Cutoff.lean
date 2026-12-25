module

public import HDHC.Defs.Cell.RefinedFields
public import HDHC.Defs.SanityUnit
public import HDHC.Proofs.Cell.PatchPairing.Geometry
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The layer cutoffs and the sets `O_j`

The cutoffs `χ_j` take values in `[0,1]` and are Lipschitz with constant `c / r_j`; the weight
`θ_j` lives where the distance `δ` to the boundary is between `r_{j+1}` and `2 r_j`. The sets
`O_j = {r : 2 r_{j+1} / 3 ≤ δ ≤ 3 r_j}` overlap boundedly.
-/

@[expose] public section

open MeasureTheory Set
open HDHC.C6 (mesh_pos mesh_le_mesh mesh_succ)

namespace HDHC.CellC.LayerVolume

noncomputable section

variable {d : ℕ}

/-! ## Values -/

theorem cutoff_mem (a j : ℕ) (x : Vec d) : 0 ≤ layerCutoff a j x ∧ layerCutoff a j x ≤ 1 := by
  unfold layerCutoff
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · set P := ∏ i, Real.smoothTransition ((1 / 2 - x i) / mesh (a * j) - 1) *
      Real.smoothTransition ((1 / 2 + x i) / mesh (a * j) - 1) with hP
    have h0 : 0 ≤ P := Finset.prod_nonneg fun i _ =>
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have h1 : P ≤ 1 := Finset.prod_le_one₀
      (fun i _ => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
      fun i _ => (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact ⟨by linarith, by linarith⟩

theorem abs_weight_le (a N j : ℕ) (x : Vec d) : |layerWeight a N j x| ≤ 1 := by
  have h := cutoff_mem a j x
  have h' := cutoff_mem a (j + 1) x
  unfold layerWeight
  split_ifs
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact abs_le.2 ⟨by linarith, h.2⟩

/-! ## The support -/

theorem cutoff_eq_one {a j : ℕ} {x : Vec d} {i : Fin d} (h : 1 / 2 - |x i| ≤ mesh (a * j)) :
    layerCutoff a j x = 1 := by
  unfold layerCutoff
  split_ifs
  · rfl
  have hr := mesh_pos (a * j)
  have hz : ∀ t : ℝ, t ≤ mesh (a * j) → Real.smoothTransition (t / mesh (a * j) - 1) = 0 :=
    fun t ht => Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, div_le_one hr]; exact ht)
  rw [Finset.prod_eq_zero (Finset.mem_univ i), sub_zero]
  rcases le_total 0 (x i) with hx | hx
  · rw [abs_of_nonneg hx] at h
    rw [hz _ h, zero_mul]
  · rw [abs_of_nonpos hx, sub_neg_eq_add] at h
    rw [hz _ h, mul_zero]

theorem cutoff_eq_zero {a j : ℕ} {x : Vec d} (hj : 1 ≤ j)
    (h : ∀ i, 2 * mesh (a * j) ≤ 1 / 2 - |x i|) (ha : 1 ≤ a) : layerCutoff a j x = 0 := by
  have hr := mesh_pos (a * j)
  have ho : ∀ t : ℝ, 2 * mesh (a * j) ≤ t → Real.smoothTransition (t / mesh (a * j) - 1) = 1 :=
    fun t ht => Real.smoothTransition.one_of_one_le (by
      rw [le_sub_iff_add_le, le_div_iff₀ hr]; linarith)
  have hne : a * j ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  unfold layerCutoff
  rw [ite_eq_right (by omega), Finset.prod_eq_one, sub_self]
  intro i _
  have h1 := neg_abs_le (x i)
  have h2 := le_abs_self (x i)
  rw [ho _ (by linarith [h i]), ho _ (by linarith [h i]), one_mul]

theorem weight_support_outer {a N j : ℕ} (ha : 1 ≤ a) {x : Vec d} (h : layerWeight a N j x ≠ 0)
    (hj : 1 ≤ j) : ∃ i, 1 / 2 - |x i| < 2 * mesh (a * j) := by
  by_contra hc
  push Not at hc
  have hle : mesh (a * (j + 1)) ≤ mesh (a * j) := mesh_le_mesh (Nat.mul_le_mul_left a (by omega))
  have h0 := cutoff_eq_zero hj hc ha
  have h1 := cutoff_eq_zero (j := j + 1) (x := x) (by omega) (fun i => by linarith [hc i]) ha
  apply h
  simp [layerWeight, h0, h1]

theorem weight_support_inner {a N j : ℕ} {x : Vec d} (h : layerWeight a N j x ≠ 0)
    (hj : j < N) : ∀ i, mesh (a * (j + 1)) < 1 / 2 - |x i| := by
  intro i
  by_contra hc
  push Not at hc
  have hle : mesh (a * (j + 1)) ≤ mesh (a * j) := mesh_le_mesh (Nat.mul_le_mul_left a (by omega))
  apply h
  rw [layerWeight, ite_eq_left hj, cutoff_eq_one (hc.trans hle), cutoff_eq_one hc, sub_self]

/-! ## The Lipschitz constant -/

theorem exists_lipschitz_smoothTransition : ∃ K : NNReal, LipschitzWith K Real.smoothTransition := by
  obtain ⟨K, hK⟩ := (Real.smoothTransition.contDiff (n := 1)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc (0 : ℝ) 1) isCompact_Icc
  refine ⟨K * 1, ?_⟩
  have h := (hK.to_restrict).comp (LipschitzWith.projIcc (zero_le_one' ℝ))
  have e : (Icc (0 : ℝ) 1).domRestrict Real.smoothTransition ∘ projIcc (0 : ℝ) 1 zero_le_one =
      Real.smoothTransition := funext fun t => Real.smoothTransition.projIcc
  rwa [e] at h

/-- A product of numbers in `[0,1]` changes by at most the sum of the changes of its factors. -/
theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
    have hf' := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg' := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hfk := hf k (Finset.mem_insert_self k s)
    have hP0 : 0 ≤ ∏ i ∈ s, g i := Finset.prod_nonneg fun i hi => (hg' i hi).1
    have hP1 : ∏ i ∈ s, g i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => (hg' i hi).1) fun i hi => (hg' i hi).2
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk]
    have e : f k * ∏ i ∈ s, f i - g k * ∏ i ∈ s, g i =
        f k * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f k - g k) * ∏ i ∈ s, g i := by ring
    rw [e, add_comm |f k - g k|]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hfk.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hfk.2).trans (ih hf' hg')
    · rw [abs_mul, abs_of_nonneg hP0]
      exact mul_le_of_le_one_right (abs_nonneg _) hP1

theorem cutoff_lipschitz (d : ℕ) : ∃ c : ℝ, 1 ≤ c ∧ ∀ (a j : ℕ) (x y : Vec d),
    |layerCutoff a j x - layerCutoff a j y| ≤ c / mesh (a * j) * ‖x - y‖ := by
  obtain ⟨K, hK⟩ := exists_lipschitz_smoothTransition
  refine ⟨max 1 (d * (2 * K)), le_max_left _ _, fun a j x y => ?_⟩
  have hr := mesh_pos (a * j)
  set r := mesh (a * j) with hr_def
  set σ := Real.smoothTransition with hσ
  have h01 : ∀ t u, 0 ≤ σ t * σ u ∧ σ t * σ u ≤ 1 := fun t u =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)⟩
  have hσd : ∀ s t : ℝ, |σ (s / r - 1) - σ (t / r - 1)| ≤ K * (|s - t| / r) := by
    intro s t
    have h := hK.dist_le_mul (s / r - 1) (t / r - 1)
    rwa [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right, ← sub_div, abs_div,
      abs_of_pos hr] at h
  have hfac : ∀ i, |σ ((1 / 2 - x i) / r - 1) * σ ((1 / 2 + x i) / r - 1) -
      σ ((1 / 2 - y i) / r - 1) * σ ((1 / 2 + y i) / r - 1)| ≤ 2 * K * (‖x - y‖ / r) := by
    intro i
    have h := abs_prod_sub_prod_le (Finset.univ : Finset (Fin 2))
      (f := ![σ ((1 / 2 - x i) / r - 1), σ ((1 / 2 + x i) / r - 1)])
      (g := ![σ ((1 / 2 - y i) / r - 1), σ ((1 / 2 + y i) / r - 1)])
      (fun k _ => by fin_cases k <;>
        exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
      (fun k _ => by fin_cases k <;>
        exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    have hxy : |x i - y i| ≤ ‖x - y‖ := by
      have := norm_le_pi_norm (x - y) i
      rwa [Pi.sub_apply, Real.norm_eq_abs] at this
    have hb : ∀ s t : ℝ, |s - t| = |x i - y i| →
        |σ (s / r - 1) - σ (t / r - 1)| ≤ K * (‖x - y‖ / r) := fun s t hst =>
      (hσd s t).trans (by rw [hst]; gcongr)
    have h1 := hb (1 / 2 - x i) (1 / 2 - y i) (by rw [sub_sub_sub_cancel_left, abs_sub_comm])
    have h2 := hb (1 / 2 + x i) (1 / 2 + y i) (by rw [add_sub_add_left_eq_sub])
    linarith
  unfold layerCutoff
  split_ifs
  · rw [sub_self, abs_zero]; positivity
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  refine (abs_prod_sub_prod_le _ (fun i _ => h01 _ _) fun i _ => h01 _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hfac i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e : (d : ℝ) * (2 * K * (‖x - y‖ / r)) = d * (2 * K) / r * ‖x - y‖ := by ring
  rw [e]
  gcongr
  exact le_max_right _ _

theorem weight_lipschitz (d : ℕ) : ∃ c : ℝ, 1 ≤ c ∧ ∀ (a N j : ℕ) (x y : Vec d),
    |layerWeight a N j x - layerWeight a N j y| ≤ c / mesh (a * (j + 1)) * ‖x - y‖ := by
  obtain ⟨c, hc, h⟩ := cutoff_lipschitz d
  refine ⟨2 * c, by linarith, fun a N j x y => ?_⟩
  have hr := mesh_pos (a * (j + 1))
  have hle : mesh (a * (j + 1)) ≤ mesh (a * j) := mesh_le_mesh (Nat.mul_le_mul_left a (by omega))
  have h0 : |layerCutoff a j x - layerCutoff a j y| ≤ c / mesh (a * (j + 1)) * ‖x - y‖ :=
    (h a j x y).trans (by gcongr)
  have h1 := h a (j + 1) x y
  have e : 2 * c / mesh (a * (j + 1)) * ‖x - y‖ =
      c / mesh (a * (j + 1)) * ‖x - y‖ + c / mesh (a * (j + 1)) * ‖x - y‖ := by ring
  rw [e]
  unfold layerWeight
  split_ifs
  · have e' : layerCutoff a j x - layerCutoff a (j + 1) x -
        (layerCutoff a j y - layerCutoff a (j + 1) y) =
        (layerCutoff a j x - layerCutoff a j y) -
          (layerCutoff a (j + 1) x - layerCutoff a (j + 1) y) := by ring
    rw [e']
    exact (abs_sub _ _).trans (add_le_add h0 h1)
  · exact h0.trans (le_add_of_nonneg_right (by positivity))

/-! ## The sets `O_j` -/

/-- `O_j`: the points of the cell with `δ ≤ 3 r_j` and, for `j < N`, `δ ≥ 2 r_{j+1} / 3`. -/
def region (d a N j : ℕ) : Set (Vec d) :=
  boundaryLayer d (mesh (a * j - 1)) ∩
    {x | j < N → ∀ i, 2 * mesh (a * (j + 1)) / 3 ≤ 1 / 2 - |x i|}

theorem region_subset (d a N j : ℕ) : region d a N j ⊆ (unitCell (0 : Fin d → ℤ)).toSet :=
  fun _ h => h.1.1

theorem measurableSet_region (d a N j : ℕ) : MeasurableSet (region d a N j) := by
  have hm : ∀ i : Fin d, Measurable fun x : Vec d => 1 / 2 - |x i| := fun i =>
    measurable_const.sub (measurable_pi_apply i).norm
  refine MeasurableSet.inter ?_ ?_
  · have e : boundaryLayer d (mesh (a * j - 1)) =
        (unitCell (0 : Fin d → ℤ)).toSet ∩ ⋃ i, {x | 1 / 2 - |x i| ≤ mesh (a * j - 1)} := by
      ext x; simp [boundaryLayer]
    rw [e]
    exact (Cube.measurableSet _).inter
      (MeasurableSet.iUnion fun i => measurableSet_le (hm i) measurable_const)
  · have e : {x : Vec d | j < N → ∀ i, 2 * mesh (a * (j + 1)) / 3 ≤ 1 / 2 - |x i|} =
        ⋂ _ : j < N, ⋂ i, {x | 2 * mesh (a * (j + 1)) / 3 ≤ 1 / 2 - |x i|} := by
      ext x; simp
    rw [e]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun i =>
      measurableSet_le measurable_const (hm i)

/-- Two of the sets `O_j` that share a point have indices at distance at most two. -/
theorem le_add_two_of_mem_region {a N j k : ℕ} (ha : 1 ≤ a) {x : Vec d}
    (hj : x ∈ region d a N j) (hk : x ∈ region d a N k) (hkN : k ≤ N) : k ≤ j + 2 := by
  by_contra h
  obtain ⟨-, i, hi⟩ := hk.1
  have h1 := hj.2 (by omega) i
  have h2 : a * (j + 1) + 1 ≤ a * k - 1 := by
    have h3 : a * (j + 3) ≤ a * k := Nat.mul_le_mul_left a (by omega)
    have e : a * (j + 3) = a * (j + 1) + 2 * a := by ring
    omega
  have h4 := mesh_le_mesh h2
  rw [mesh_succ] at h4
  have h5 := mesh_pos (a * (j + 1))
  linarith

/-- The sets `O_j` overlap boundedly. -/
theorem sum_region_le {d a : ℕ} (ha : 1 ≤ a) (N : ℕ) {f : Vec d → ℝ}
    (hf : IntegrableOn f (unitCell (0 : Fin d → ℤ)).toSet) (h0 : ∀ x, 0 ≤ f x) :
    ∑ j ∈ Finset.range (N + 1), ∫ x in region d a N j, f x ≤
      3 * ∫ x in (unitCell (0 : Fin d → ℤ)).toSet, f x := by
  classical
  set Q := (unitCell (0 : Fin d → ℤ)).toSet with hQ
  have hint : ∀ j, IntegrableOn ((region d a N j).indicator f) Q := fun j =>
    hf.indicator (measurableSet_region d a N j)
  have e : ∀ j, ∫ x in region d a N j, f x = ∫ x in Q, (region d a N j).indicator f x := by
    intro j
    rw [setIntegral_indicator (measurableSet_region d a N j),
      inter_eq_self_of_subset_right (region_subset d a N j)]
  simp only [e]
  rw [← integral_finsetSum _ fun j _ => hint j, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun j _ => hint j) (hf.const_mul 3) fun x => ?_
  simp only [indicator_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (h0 x)
  set S := (Finset.range (N + 1)).filter fun j => x ∈ region d a N j with hS
  have hcard : S.card ≤ 3 := by
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    have hm := Finset.mem_filter.1 (S.min'_mem h)
    have hsub : S ⊆ Finset.Icc (S.min' h) (S.min' h + 2) := fun k hk => by
      have hk' := Finset.mem_filter.1 hk
      exact Finset.mem_Icc.2 ⟨S.min'_le k hk, le_add_two_of_mem_region ha hm.2 hk'.2
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk'.1))⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Nat.card_Icc]; omega
  exact_mod_cast hcard

end

end HDHC.CellC.LayerVolume
