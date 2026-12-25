module

public import HDHC.Proofs.Cell.PatchPairing.Geometry
public import HDHC.Proofs.CellFour.DescendantTest.Growth

/-!
# A smooth function on the unit cell as a patch family

Helpers for `HDHC.DescendantFlux.Stmt`. A smooth function with bounded first and second derivatives
on the closed cell, less its value at the center, is one function of a patch family at side one.
-/

@[expose] public section

namespace HDHC.CellB.DescendantFlux

open DescendantTest

variable {d : ℕ} {χ : Vec d → ℝ} {K : ℝ}

theorem convex_closedCell : Convex ℝ (closedCell d) := by
  rw [← closedSet_unitCell, Box.closedSet_eq_Icc]
  exact convex_Icc _ _

theorem zero_mem_closedCell : (0 : Vec d) ∈ closedCell d := fun i => by simp

/-- The mean value theorem in the closed cell. -/
theorem abs_sub_le (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (h : ∀ x ∈ closedCell d, ‖fderiv ℝ χ x‖ ≤ K) {x y : Vec d} (hx : x ∈ closedCell d)
    (hy : y ∈ closedCell d) : |χ x - χ y| ≤ K * ‖x - y‖ :=
  convex_closedCell.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hχ.differentiable (by simp) z) h hy hx

theorem norm_le_of_mem {x : Vec d} (hx : x ∈ closedCell d) : ‖x‖ ≤ 1 / 2 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).2 hx

theorem abs_sub_zero_le (hK : 0 ≤ K) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (h : ∀ x ∈ closedCell d, ‖fderiv ℝ χ x‖ ≤ K) {x : Vec d} (hx : x ∈ closedCell d) :
    |χ x - χ 0| ≤ K := by
  refine (abs_sub_le hχ h hx zero_mem_closedCell).trans ?_
  have h1 := norm_le_of_mem hx
  rw [sub_zero]
  nlinarith

/-- `(χ - χ(0)) / K` is a patch family with one function. -/
theorem isPatchFamily (hd : 2 ≤ d) (hK : 0 < K) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (h1 : ∀ x ∈ closedCell d, ‖iteratedFDeriv ℝ 1 χ x‖ ≤ K)
    (h2 : ∀ x ∈ closedCell d, ‖iteratedFDeriv ℝ 2 χ x‖ ≤ K) :
    IsPatchFamily (unitCell (0 : Fin d → ℤ)) (2 * d) 1 (mesh 0)
      (fun (_ : Unit) x => K⁻¹ * (χ x - χ 0)) fun _ _ => -(1 / 2) := by
  have : NeZero d := ⟨by omega⟩
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : mesh 0 = 1 := by simp [mesh]
  have h1' : ∀ x ∈ closedCell d, ‖fderiv ℝ χ x‖ ≤ K := fun x hx => by
    rw [← norm_iteratedFDeriv_one]; exact h1 x hx
  have hsm : ContDiff ℝ (⊤ : ℕ∞) fun x => K⁻¹ * (χ x - χ 0) :=
    contDiff_const.mul (hχ.sub contDiff_const)
  have hsm2 : ContDiff ℝ 2 fun x => K⁻¹ * (χ x - χ 0) :=
    hsm.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hder : ∀ k : ℕ, k ≠ 0 → ∀ x, ‖iteratedFDeriv ℝ k (fun x => K⁻¹ * (χ x - χ 0)) x‖ =
      K⁻¹ * ‖iteratedFDeriv ℝ k χ x‖ := by
    intro k hk x
    have e : (fun x => K⁻¹ * (χ x - χ 0)) = K⁻¹ • (χ - fun _ => χ 0) := rfl
    have hc : ContDiffAt ℝ k χ x := (hχ.of_le (by exact_mod_cast le_top)).contDiffAt
    have hc' : ContDiffAt ℝ k (χ - fun _ => χ 0) x := hc.sub contDiffAt_const
    rw [e, iteratedFDeriv_const_smul_apply hc',
      iteratedFDeriv_sub_apply hc contDiffAt_const, iteratedFDeriv_const_of_ne hk, Pi.zero_apply,
      sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hK.le)]
  refine ⟨fun _ => ⟨hsm.continuous.continuousOn, fun R hR hs => ⟨_, hsm2, fun x hx =>
    ⟨rfl, fun k hk => ?_⟩⟩⟩, fun _ => ?_, fun _ x hx hr => ?_, fun x => ?_⟩
  · have hU : IsCellUnion (unitCell (0 : Fin d → ℤ)) (mesh 0) 1 R.toBox :=
      ⟨{R}, by simp, by simp [hR, hs], by simp⟩
    have hx' : x ∈ closedCell d := closedSet_unitCell (d := d) ▸ C6.closedSet_subset_cell hU hx
    rw [hm, one_pow, div_one]
    have hb : ∀ s : ℝ, s ≤ K → K⁻¹ * s ≤ 2 * d := fun s hs => by
      have := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hK.le)
      rw [inv_mul_cancel₀ hK.ne'] at this
      linarith
    interval_cases k
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hK)]
      exact hb _ (abs_sub_zero_le hK.le hχ h1' hx')
    · rw [hder 1 one_ne_zero]; exact hb _ (h1 x hx')
    · rw [hder 2 two_ne_zero]; exact hb _ (h2 x hx')
  · refine ⟨fun i => ?_, fun h => (h ⟨0, by omega⟩).1.ne ?_⟩
    · rw [unitCell_lo, unitCell_hi]; constructor <;> norm_num
    · rw [unitCell_lo]
  · exfalso
    rw [closedSet_unitCell] at hx
    have hc : (fun _ => -(1 / 2) : Vec d) ∈ closedCell d := fun i => by
      rw [abs_neg]; exact (abs_of_pos (by norm_num)).le
    have h3 : ‖x - fun _ => -(1 / 2)‖ ≤ 1 := by
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_le_of_mem hx, norm_le_of_mem hc]
    have h4 := eucDist_le x fun _ => -(1 / 2)
    have h5 : √(d : ℝ) ≤ d :=
      Real.sqrt_le_self_iff.2 (Or.inr (by linarith))
    have h6 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (d : ℝ))
    rw [hm] at hr
    linarith
  · exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)

end HDHC.CellB.DescendantFlux
