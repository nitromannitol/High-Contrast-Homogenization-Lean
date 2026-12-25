module

public import HDHC.Defs.Walk.Iteration
public import HDHC.Proofs.Compact.EllipsoidCells
public import HDHC.Proofs.Compact.LocalMinimum.Region

/-!
# Uniform weights on the lattice points of an ellipsoid

Helpers for `EllipsoidDecay.Stmt`: the weights `π` of the iteration are uniform on the cells whose
centres lie in an ellipsoid. Their number is at least a fixed multiple of its volume.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.EllDecay

variable {d : ℕ}

/-- The cells whose centres lie in the ellipsoid of `L`. -/
def latticeCells (L : Mat d) : Set (Fin d → ℤ) := {z | intVec z ∈ ellipsoid 0 L}

/-- The centres of these cells lie in a box. -/
theorem abs_le_of_mem {L : Mat d} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : Vec d, vecNormSq (L *ᵥ w) ≤ R ^ 2 * vecNormSq w) {z : Fin d → ℤ}
    (hz : z ∈ latticeCells L) (i : Fin d) : |(z i : ℝ)| ≤ R := by
  obtain ⟨w, hw, e⟩ := hz
  rw [zero_add] at e
  have h1 : vecNormSq (L *ᵥ w) ≤ R ^ 2 :=
    (h w).trans (mul_le_of_le_one_right (sq_nonneg _) hw.le)
  have h2 := LocalMin.abs_apply_le_sqrt_vecNormSq (L *ᵥ w) i
  rw [← e] at h2 h1
  exact h2.trans ((Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hR))

theorem finite_latticeCells {L : Mat d} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : Vec d, vecNormSq (L *ᵥ w) ≤ R ^ 2 * vecNormSq w) : (latticeCells L).Finite := by
  refine (Finset.Icc (fun _ => -⌈R⌉) fun _ : Fin d => ⌈R⌉).finite_toSet.subset fun z hz => ?_
  rw [Finset.coe_Icc]
  have h1 : ∀ i, -⌈R⌉ ≤ z i ∧ z i ≤ ⌈R⌉ := fun i => by
    have h2 := abs_le.1 (abs_le_of_mem hR h hz i)
    have h3 := Int.le_ceil R
    constructor
    · exact_mod_cast (show -(⌈R⌉ : ℝ) ≤ z i by linarith [h2.1])
    · exact_mod_cast (show (z i : ℝ) ≤ ⌈R⌉ by linarith [h2.2])
  exact ⟨fun i => (h1 i).1, fun i => (h1 i).2⟩

theorem zero_mem_latticeCells (L : Mat d) : (0 : Fin d → ℤ) ∈ latticeCells L := by
  refine ⟨0, by simp [vecNormSq, vecDot], ?_⟩
  funext i
  simp [intVec]

/-- The cube of side one about a lattice point. -/
private def unitBox (z : Fin d → ℤ) : Set (Vec d) :=
  Set.pi Set.univ fun i => Set.Icc ((z i : ℝ) - 1 / 2) ((z i : ℝ) + 1 / 2)

private theorem volume_unitBox (z : Fin d → ℤ) : volume (unitBox z) = 1 := by
  rw [unitBox, volume_pi_pi]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Real.volume_Icc]
  norm_num

/-- The number of lattice points is at least the volume of the ellipsoid of half the size. -/
theorem volume_le_card {L : Mat d} (hL : IsUnit L.det)
    (hinv : ∀ u : Vec d, (∀ i, |u i| ≤ 1 / 2) → vecNormSq (L⁻¹ *ᵥ u) ≤ 1 / 4)
    (hfin : (latticeCells L).Finite) :
    ENNReal.ofReal |((1 / 2 : ℝ) • L).det| * volume (eucBall d) ≤ hfin.toFinset.card := by
  rw [← volume_ellipsoid 0]
  have hsub : ellipsoid 0 ((1 / 2 : ℝ) • L) ⊆ ⋃ z ∈ hfin.toFinset, unitBox z := by
    rintro x ⟨w, hw, e⟩
    rw [zero_add, smul_mulVec] at e
    set z : Fin d → ℤ := fun i => round (x i) with hz
    set u : Vec d := x - intVec z with hu
    have hu2 : ∀ i, |u i| ≤ 1 / 2 := fun i => abs_sub_round (x i)
    have hzmem : z ∈ latticeCells L := by
      refine ⟨(1 / 2 : ℝ) • w + -(L⁻¹ *ᵥ u), ?_, ?_⟩
      · have h1 : √(vecNormSq ((1 / 2 : ℝ) • w)) < 1 / 2 := by
          have h2 : vecNormSq ((1 / 2 : ℝ) • w) = (1 / 2) ^ 2 * vecNormSq w := by
            simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [Real.sqrt_lt' (by norm_num), h2]
          exact mul_lt_of_lt_one_right (by norm_num) hw
        have h3 : √(vecNormSq (-(L⁻¹ *ᵥ u))) ≤ 1 / 2 := by
          have h4 : vecNormSq (-(L⁻¹ *ᵥ u)) = vecNormSq (L⁻¹ *ᵥ u) := by
            simp [vecNormSq, vecDot]
          rw [Real.sqrt_le_left (by norm_num), h4]
          exact (hinv u hu2).trans (by norm_num)
        have h5 := LocalMin.sqrt_vecNormSq_add_le ((1 / 2 : ℝ) • w) (-(L⁻¹ *ᵥ u))
        have h6 : √(vecNormSq ((1 / 2 : ℝ) • w + -(L⁻¹ *ᵥ u))) < 1 := by linarith
        rwa [Real.sqrt_lt' one_pos, one_pow] at h6
      · have h1 : L *ᵥ (L⁻¹ *ᵥ u) = u := by
          rw [mulVec_mulVec, mul_nonsing_inv _ hL, one_mulVec]
        rw [zero_add, mulVec_add, mulVec_neg, h1, mulVec_smul, ← e, hu]
        abel
    refine Set.mem_iUnion₂.2 ⟨z, hfin.mem_toFinset.2 hzmem, ?_⟩
    rw [unitBox, Set.mem_univ_pi]
    intro i
    have h1 := abs_le.1 (hu2 i)
    have h2 : u i = x i - (z i : ℝ) := rfl
    rw [h2] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans_eq ?_)
  simp [volume_unitBox]

open Classical in
/-- The uniform weights on the lattice points of the ellipsoid of `L`. -/
noncomputable def ellWeight (L : Mat d) (z : Fin d → ℤ) : ℝ :=
  if h : (latticeCells L).Finite then
    if z ∈ h.toFinset then (h.toFinset.card : ℝ)⁻¹ else 0
  else 0

variable {L : Mat d}

theorem ellWeight_nonneg (L : Mat d) (z : Fin d → ℤ) : 0 ≤ ellWeight L z := by
  unfold ellWeight
  split_ifs
  exacts [by positivity, le_rfl, le_rfl]

theorem mem_of_ellWeight_ne_zero {z : Fin d → ℤ} (h : ellWeight L z ≠ 0) : z ∈ latticeCells L := by
  unfold ellWeight at h
  split_ifs at h with h1 h2
  · exact h1.mem_toFinset.1 h2
  all_goals exact absurd rfl h

theorem mem_ellipsoid_of_ellWeight_ne_zero {z : Fin d → ℤ} (h : ellWeight L z ≠ 0) :
    intVec z ∈ ellipsoid 0 L :=
  mem_of_ellWeight_ne_zero h

theorem ellWeight_of_mem (hfin : (latticeCells L).Finite) {z : Fin d → ℤ}
    (hz : z ∈ hfin.toFinset) : ellWeight L z = (hfin.toFinset.card : ℝ)⁻¹ := by
  unfold ellWeight
  rw [dite_eq_left hfin, ite_eq_left hz]

theorem card_pos (hfin : (latticeCells L).Finite) : (0 : ℝ) < hfin.toFinset.card := by
  exact_mod_cast Finset.card_pos.2 ⟨0, hfin.mem_toFinset.2 (zero_mem_latticeCells L)⟩

theorem sum_ellWeight (hfin : (latticeCells L).Finite) :
    ∑ z ∈ hfin.toFinset, ellWeight L z = 1 := by
  rw [Finset.sum_congr rfl fun z hz => ellWeight_of_mem hfin hz, Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ (card_pos hfin).ne']

theorem isAverageWeight_ellWeight (hfin : (latticeCells L).Finite) :
    IsAverageWeight (ellWeight L) where
  nonneg := ellWeight_nonneg L
  finite := hfin.subset fun _ hz => mem_of_ellWeight_ne_zero hz
  sum := by
    rw [tsum_eq_sum (s := hfin.toFinset) fun z hz => by
      by_contra h
      exact hz (hfin.mem_toFinset.2 (mem_of_ellWeight_ne_zero h))]
    exact sum_ellWeight hfin

/-- `Σ π_z² ≤ 1 / card`, over every finite set of cells. -/
theorem sum_sq_ellWeight_le (hfin : (latticeCells L).Finite) (s : Finset (Fin d → ℤ)) :
    ∑ z ∈ s, ellWeight L z ^ 2 ≤ (hfin.toFinset.card : ℝ)⁻¹ := by
  classical
  have h1 : ∀ z, ellWeight L z ^ 2 = (hfin.toFinset.card : ℝ)⁻¹ * ellWeight L z := fun z => by
    by_cases hz : z ∈ hfin.toFinset
    · rw [sq, ellWeight_of_mem hfin hz]
    · have h2 : ellWeight L z = 0 := by
        by_contra h
        exact hz (hfin.mem_toFinset.2 (mem_of_ellWeight_ne_zero h))
      rw [h2]
      ring
  rw [Finset.sum_congr rfl fun z _ => h1 z, ← Finset.mul_sum]
  refine mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg _)) ?_
  rw [← sum_ellWeight hfin]
  have h3 : ∑ z ∈ s, ellWeight L z = ∑ z ∈ s ∩ hfin.toFinset, ellWeight L z := by
    refine (Finset.sum_subset Finset.inter_subset_left fun z hz h => ?_).symm
    by_contra h'
    exact h (Finset.mem_inter.2 ⟨hz, hfin.mem_toFinset.2 (mem_of_ellWeight_ne_zero h')⟩)
  rw [h3]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    fun z _ _ => ellWeight_nonneg L z

end HDHC.EllDecay
