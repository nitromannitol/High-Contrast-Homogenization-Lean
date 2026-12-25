module

public import HDHC.Defs.Cell.Boundary
public import HDHC.Defs.Cell.RefinedFields
public import HDHC.Defs.Cell.RefinedTests
public import HDHC.Defs.Network.Facts
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The layers of the interior test

The cutoffs `χ_j` and the linear growth of the components of a test on the cell.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace HDHC

namespace CellD.InteriorTestSmooth

variable {d m : ℕ}

/-! ## The cutoffs -/

theorem contDiff_layerCutoff (a j : ℕ) : ContDiff ℝ ∞ (layerCutoff (d := d) a j) := by
  by_cases h : j = 0
  · have e : layerCutoff (d := d) a j = fun _ => 1 := funext fun x => ite_eq_left h
    rw [e]
    exact contDiff_const
  · have e : layerCutoff (d := d) a j = fun x => 1 - ∏ i,
        Real.smoothTransition ((1 / 2 - x i) / mesh (a * j) - 1) *
          Real.smoothTransition ((1 / 2 + x i) / mesh (a * j) - 1) := funext fun x => ite_eq_right h
    rw [e]
    refine contDiff_const.sub (contDiff_prod fun i _ => ?_)
    exact (Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub (contDiff_apply ℝ ℝ i)).div_const _).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp
        (((contDiff_const.add (contDiff_apply ℝ ℝ i)).div_const _).sub contDiff_const))

theorem layerCutoff_mem (a j : ℕ) (x : Vec d) :
    0 ≤ layerCutoff a j x ∧ layerCutoff a j x ≤ 1 := by
  unfold layerCutoff
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  set P := ∏ i, Real.smoothTransition ((1 / 2 - x i) / mesh (a * j) - 1) *
    Real.smoothTransition ((1 / 2 + x i) / mesh (a * j) - 1)
  have h0 : 0 ≤ P := Finset.prod_nonneg fun i _ =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have h1 : P ≤ 1 := Finset.prod_le_one₀
    (fun i _ => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    fun i _ => (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact ⟨by linarith, by linarith⟩

/-- A cutoff is `1` as soon as a coordinate is at distance at most `0` from a face. -/
theorem layerCutoff_eq_one (a j : ℕ) {x : Vec d} {i : Fin d} (h : 1 / 2 ≤ |x i|) :
    layerCutoff a j x = 1 := by
  unfold layerCutoff
  split_ifs
  · rfl
  have hm := mesh_pos (a * j)
  have key : ∀ t : ℝ, t ≤ 0 → Real.smoothTransition (t / mesh (a * j) - 1) = 0 := fun t ht => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have := div_nonpos_of_nonpos_of_nonneg ht hm.le
    linarith
  rw [Finset.prod_eq_zero (Finset.mem_univ i), sub_zero]
  rcases le_abs.1 h with h1 | h1
  · rw [key (1 / 2 - x i) (by linarith), zero_mul]
  · rw [key (1 / 2 + x i) (by linarith), mul_zero]

theorem exists_lipschitz_layerCutoff (a j : ℕ) :
    ∃ K : NNReal, LipschitzWith K (layerCutoff (d := d) a j) := by
  by_cases h : j = 0
  · have e : layerCutoff (d := d) a j = fun _ => 1 := funext fun x => ite_eq_left h
    exact ⟨0, e ▸ LipschitzWith.const 1⟩
  have hs : HasCompactSupport fun x : Vec d => layerCutoff a j x - 1 := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) (1 / 2)) fun x hx => ?_
    have h1 : ∃ i, 1 / 2 ≤ |x i| := by
      by_contra h2
      push Not at h2
      refine hx (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_))
      exact (h2 i).le
    obtain ⟨i, hi⟩ := h1
    rw [layerCutoff_eq_one a j hi, sub_self]
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs
    ((contDiff_layerCutoff (d := d) a j).sub contDiff_const) (by simp)
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have h1 := hK.dist_le_mul x y
  rwa [Real.dist_eq, sub_sub_sub_cancel_right, ← Real.dist_eq] at h1

/-! ## Linear growth of the components of a test -/

theorem closedCell_subset_closure : closedCell d ⊆
    closure (Set.univ.pi fun _ : Fin d => Set.Ioo (-(1 / 2) : ℝ) (1 / 2)) := by
  intro x hx
  rw [closure_pi_set]
  intro i _
  rw [closure_Ioo (by norm_num)]
  exact abs_le.1 (hx i)

theorem hasLinearGrowth {u : Vec d → Volt m → Volt m} {κ L M : ℝ} (h : IsTestFunction κ L M u)
    (hs : IsSmoothMap u) (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hM : 0 ≤ M) (i : Fin m) :
    HasLinearGrowth (closedCell d) L (κ * √d * (M + 1)) fun x b => u x b i := by
  have hcomp : ∀ a b : Volt m, |a i - b i| ≤ ‖a - b‖ := fun a b => by
    have := PiLp.norm_apply_le (a - b) i
    rwa [PiLp.sub_apply, Real.norm_eq_abs] at this
  refine ⟨fun x hx a => ?_, fun x hx a => ?_⟩
  · have h1 : LipschitzWith L.toNNReal fun b => u x b i := by
      refine LipschitzWith.of_dist_le_mul fun b b' => ?_
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL]
      exact (hcomp _ _).trans (h.lipschitz x hx b b')
    have h2 := norm_fderiv_le_of_lipschitz ℝ (x₀ := a) h1
    rwa [Real.coe_toNNReal L hL] at h2
  set C := κ * √d * (M + ‖a‖) with hC
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg hκ (Real.sqrt_nonneg _))
    (add_nonneg hM (norm_nonneg _))
  have hf : ContDiff ℝ ∞ fun y : Vec d => u y a i :=
    (EuclideanSpace.proj i : Volt m →L[ℝ] ℝ).contDiff.comp
      (hs.comp (contDiff_id.prodMk contDiff_const))
  set U := Set.univ.pi fun _ : Fin d => Set.Ioo (-(1 / 2) : ℝ) (1 / 2) with hU
  have hUo : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hUc : U ⊆ closedCell d := fun y hy i =>
    abs_le.2 ⟨(hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2.le⟩
  have hlip : LipschitzOnWith C.toNNReal (fun y : Vec d => u y a i) U := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC0]
    refine (hcomp _ _).trans ((h.spatial y (hUc hy) z (hUc hz) a).trans ?_)
    have h1 : eucDist y z ≤ √d * ‖y - z‖ := by
      have h2 : vecNormSq (y - z) ≤ d * ‖y - z‖ ^ 2 := by
        have h3 : ∀ k ∈ Finset.univ, (y - z) k * (y - z) k ≤ ‖y - z‖ ^ 2 := by
          intro k _
          have h4 := mul_self_le_mul_self (abs_nonneg _) (norm_le_pi_norm (y - z) k)
          rwa [Real.norm_eq_abs, abs_mul_abs_self, ← sq ‖y - z‖] at h4
        refine (Finset.sum_le_sum h3).trans_eq ?_
        simp
      unfold eucDist
      refine (Real.sqrt_le_sqrt h2).trans_eq ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg _)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hκ)
      (add_nonneg hM (norm_nonneg _))).trans_eq ?_
    rw [hC]
    ring
  have hin : U ⊆ {y | ‖fderiv ℝ (fun y => u y a i) y‖ ≤ C} := fun y hy => by
    have h2 := norm_fderiv_le_of_lipschitzOn ℝ (hUo.mem_nhds hy) hlip
    rwa [Real.coe_toNNReal C hC0] at h2
  have hcl : IsClosed {y | ‖fderiv ℝ (fun y => u y a i) y‖ ≤ C} :=
    isClosed_le (hf.continuous_fderiv (by simp)).norm continuous_const
  have h3 : ‖fderiv ℝ (fun y => u y a i) x‖ ≤ C :=
    closure_minimal hin hcl (closedCell_subset_closure hx)
  refine h3.trans ?_
  rw [hC, mul_assoc (κ * √d) (M + 1)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hκ (Real.sqrt_nonneg _))
  have h4 := mul_nonneg hM (norm_nonneg a)
  nlinarith

end CellD.InteriorTestSmooth

end HDHC
