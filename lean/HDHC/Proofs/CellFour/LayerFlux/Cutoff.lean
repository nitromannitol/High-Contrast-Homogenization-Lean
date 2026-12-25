module

public import HDHC.Defs.Cell.RefinedFields
import HDHC.Proofs.Exterior.RampExistence

/-!
# The derivatives of the cutoffs of the layers

For `LayerFlux.Stmt`: `|∇χ_j| ≤ c / r_j` and `|∇²χ_j| ≤ c / r_j²`.
-/

@[expose] public section

open scoped ContDiff

namespace HDHC.CellC.LayerFlux

theorem cutoff_bounds (d : ℕ) : ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ a j : ℕ, 1 ≤ j →
    ContDiff ℝ ∞ (layerCutoff (d := d) a j) ∧
    (∀ x : Vec d, ‖iteratedFDeriv ℝ 1 (layerCutoff a j) x‖ ≤ c₁ / mesh (a * j)) ∧
    ∀ x : Vec d, ‖iteratedFDeriv ℝ 2 (layerCutoff a j) x‖ ≤ c₂ / mesh (a * j) ^ 2 := by
  choose B hB using X5.exists_bound_iteratedDeriv_smoothTransition
  set M : ℕ → ℝ := fun k => ∑ p ∈ (Finset.univ : Finset (Fin d × Bool)).sym k,
    ((p : Multiset (Fin d × Bool)).countPerms : ℝ) *
      ∏ s, B (Multiset.count s (p : Multiset (Fin d × Bool))) with hM
  set ℓ : Fin d × Bool → Vec d →L[ℝ] ℝ := fun s =>
    if s.2 then -ContinuousLinearMap.proj s.1 else ContinuousLinearMap.proj s.1 with hℓdef
  have hℓ : ∀ s, ‖ℓ s‖ ≤ 1 := by
    have h : ∀ i : Fin d, ‖(ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)‖ ≤ 1 := fun i =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [one_mul]; exact norm_le_pi_norm v i
    rintro ⟨i, _ | _⟩
    · exact h i
    · simpa [hℓdef] using h i
  -- one constant for each order
  have key : ∀ (a j k : ℕ), 1 ≤ j → k ≠ 0 →
      ContDiff ℝ ∞ (layerCutoff (d := d) a j) ∧
      ∀ x : Vec d, ‖iteratedFDeriv ℝ k (layerCutoff a j) x‖ ≤ M k * (mesh (a * j))⁻¹ ^ k := by
    intro a j k hj hk
    have hr : 0 < mesh (a * j) := by unfold mesh; positivity
    set r := mesh (a * j) with hrdef
    set ρ : Vec d → ℝ := fun u => ∏ s, Real.smoothTransition ((1 / (2 * r) - 1) + ℓ s u) with hρ
    have hρs : ContDiff ℝ ∞ ρ := contDiff_prod fun s _ =>
      Real.smoothTransition.contDiff.comp (contDiff_const.add (ℓ s).contDiff)
    set g : Vec d →L[ℝ] Vec d := r⁻¹ • ContinuousLinearMap.id ℝ (Vec d) with hg
    have e : layerCutoff (d := d) a j = (fun _ => (1 : ℝ)) + -(ρ ∘ g) := by
      funext x
      rw [layerCutoff, ite_eq_right (by omega), Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg]
      congr 1
      change _ = ∏ s, Real.smoothTransition ((1 / (2 * r) - 1) + ℓ s (g x))
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.prod_bool]
      congr 2
      · simp [hℓdef, hg, ← hrdef]; field_simp; ring
      · simp [hℓdef, hg, ← hrdef]; field_simp; ring
    have hcomp : ContDiff ℝ ∞ (ρ ∘ g) := hρs.comp g.contDiff
    refine ⟨e ▸ contDiff_const.add hcomp.neg, fun x => ?_⟩
    have hsum := iteratedFDeriv_add_apply (𝕜 := ℝ) (f := fun _ : Vec d => (1 : ℝ))
      (g := -(ρ ∘ g)) (i := k) (x := x) contDiffAt_const
      (hcomp.neg.contDiffAt.of_le (by exact_mod_cast le_top))
    rw [e, hsum, iteratedFDeriv_const_of_ne hk, Pi.zero_apply, zero_add, iteratedFDeriv_neg_apply,
      norm_neg, g.iteratedFDeriv_comp_right hρs x (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have h1 : ‖iteratedFDeriv ℝ k ρ (g x)‖ ≤ M k :=
      X5.norm_iteratedFDeriv_prod_smoothTransition_le ℓ hℓ (fun _ => 1 / (2 * r) - 1) hB k (g x)
    have h2 : ‖g‖ ≤ r⁻¹ := by
      rw [hg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      exact mul_le_of_le_one_right (inv_nonneg.2 hr.le) ContinuousLinearMap.norm_id_le
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) h2 k) (pow_nonneg (norm_nonneg _) k)
      ((norm_nonneg _).trans h1)
  refine ⟨max (M 1) 0, max (M 2) 0, le_max_right _ _, le_max_right _ _, fun a j hj => ?_⟩
  have hr : 0 < mesh (a * j) := by unfold mesh; positivity
  refine ⟨(key a j 1 hj one_ne_zero).1, fun x => ?_, fun x => ?_⟩
  · refine ((key a j 1 hj one_ne_zero).2 x).trans ?_
    rw [pow_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (le_max_left _ _) hr.le
  · refine ((key a j 2 hj two_ne_zero).2 x).trans ?_
    rw [inv_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)

end HDHC.CellC.LayerFlux
