module

public import HDHC.Proofs.CellFour.LayerVolume.Solution
public import HDHC.Proofs.Cell.ForwardMeanMeasurable
public import HDHC.Statements.CellFour.DescendantTest
public import HDHC.Statements.CellFour.LayerSums

/-!
# One level of cubes in a layer

(3.11) on every cube of one side in a layer, summed with (3.16).
-/

@[expose] public section

open MeasureTheory

namespace HDHC

namespace CellC.LayerVolume

variable {d m : ℕ}

theorem closedSet_descendant_subset {D : Cube d} (h : IsTriadicDescendant (unitCell 0) D) :
    D.toBox.closedSet ⊆ closedCell d := by
  have hside : 0 < D.side := h.side_pos one_pos
  have h1 : D.toBox.closedSet ⊆ closure D.toBox.toSet := by
    intro x hx
    have e : D.toBox.toSet = Set.univ.pi fun i => Set.Ioo (D.toBox.lo i) (D.toBox.hi i) := by
      ext y
      simp [Box.toSet]
    rw [e, closure_pi_set]
    intro i _
    change x i ∈ closure (Set.Ioo (D.toBox.lo i) (D.toBox.hi i))
    have hlt : D.toBox.lo i < D.toBox.hi i := by
      simp only [Cube.toBox]
      linarith
    rw [closure_Ioo hlt.ne]
    exact hx i
  have hcl : IsClosed (closedCell d) := by
    have e : closedCell d = ⋂ i : Fin d, {x : Vec d | |x i| ≤ 1 / 2} := by
      ext x
      simp [closedCell]
    rw [e]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply i).abs continuous_const
  have h2 : D.toBox.toSet ⊆ closedCell d :=
    (C3.toSet_subset_of_isTriadicDescendant h one_pos).trans cell_subset_closedCell
  exact h1.trans (closure_minimal h2 hcl)

theorem level_le (hT : DescendantTest.Stmt) (hS : LayerSums.Stmt) (d : ℕ) (hd : 2 ≤ d) (γ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : ∃ c : ℝ, 1 ≤ c ∧ ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H →
      ∀ a : CoeffSpace d, HasDescendantBound γ ρ H (unitCell 0) a →
      ∀ n : ℕ, 1 ≤ n → ∀ Λ : CellMap d n, IsCellRobinMap a.field 0 Λ →
        ∀ (m : ℕ) (v : Terminal d n → Volt m) (M : ℝ), areaMean v = 0 → √(energy (ρ • Λ) v) ≤ M →
          ∀ (Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet)
            (g : Fin m → Vec d → ℝ), (∀ i, IsForwardExtension (unitCell 0).toBox
              ((unitCell 0).contacts n (mesh n)⁻¹) a.field (fun x => v x i) (Z i) (g i)) →
            ∀ (W : Vec d → Volt m → Volt m) (β L : ℝ), 0 ≤ β → 0 ≤ L → IsSmoothMap W →
              IsTestFunction β L M W → ∀ (j k : ℕ) (𝒟 : Finset (Cube d)),
              (∀ D ∈ 𝒟, IsTriadicDescendant (unitCell 0) D ∧ D.side = mesh k ∧
                D.toSet ⊆ boundaryLayer d (mesh j)) →
              ∑ D ∈ 𝒟, |∫ x in D.toSet, testDensity a.field W Z x| ≤
                L * (∑ D ∈ 𝒟, ∫ x in D.toSet, max (density a.field Z x) 0) +
                  c * H ^ c * β * (mesh k ^ (-(γ / 2)) * √(mesh j) * M * √(energy (ρ • Λ) v) +
                    mesh k ^ (1 - γ) * energy (ρ • Λ) v) := by
  obtain ⟨c1, hc1, hT'⟩ := hT d hd γ hγ0 hγ1
  obtain ⟨c2, hc2, hS'⟩ := hS d hd γ hγ0 hγ1
  set c := max (c1 * c2) (c1 + 1) with hc
  have hc1c : c1 + 1 ≤ c := le_max_right _ _
  refine ⟨c, by linarith, ?_⟩
  intro ρ H hρ hH a hb n hn Λ hΛ m v M hv hM Z g hfe W β L hβ hL hW ht j k 𝒟 h𝒟
  set E := energy (ρ • Λ) v with hE
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  have hE0 : 0 ≤ E := by
    have h1 := gradEnergy_le hd a hΛ v Z g hfe
    have h2 : 0 ≤ gradEnergy (unitCell (0 : Fin d → ℤ)).toSet a.field Z :=
      integral_nonneg_of_ae (density_nonneg a Z)
    rw [hE, energy_smul]
    exact mul_nonneg (zero_le_one.trans hρ) (h2.trans h1)
  set X := mesh k ^ (-(γ / 2)) * √(mesh j) * M * √E with hX
  set Y := mesh k ^ (1 - γ) * E with hY
  have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (mesh_pos k).le _) (Real.sqrt_nonneg _)) hM0) (Real.sqrt_nonneg _)
  have hY0 : 0 ≤ Y := mul_nonneg (Real.rpow_nonneg (mesh_pos k).le _) hE0
  have hH0 : 0 < H := one_pos.trans_le hH
  set K := c1 * H ^ c1 * β with hK
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg (zero_le_one.trans hc1)
    (Real.rpow_nonneg hH0.le _)) hβ
  have hcube : ∀ D ∈ 𝒟, |∫ x in D.toSet, testDensity a.field W Z x| ≤
      L * (∫ x in D.toSet, max (density a.field Z x) 0) +
        K * (D.side ^ (d - 1) * cubeSize γ ρ D a.field Z * (M + ‖voltAverage D.toSet Z‖) +
          D.side ^ (d - 1) * cubeSize γ ρ D a.field Z ^ 2) := by
    intro D hD
    have hdesc := (h𝒟 D hD).1
    have hsub : D.toBox.toSet ⊆ (unitCell (0 : Fin d → ℤ)).toBox.toSet :=
      C3.toSet_subset_of_isTriadicDescendant hdesc one_pos
    have hcl := closedSet_descendant_subset hdesc
    have hweak : ∀ i, IsWeakSolution a.field (C6.restrictH1 hsub (Z i)) :=
      fun i => isWeakSolution_restrict (isWeakSolution_forward cell_nondegenerate (hfe i))
        D.toBox.isOpen_toSet (unitCell (0 : Fin d → ℤ)).toBox.isOpen_toSet hsub
    have hgrad : IsVoltageGradientOn D.toBox.closedSet W := by
      obtain ⟨Φ, hΦ⟩ := ht.isGradient
      exact ⟨Φ, fun x hx => hΦ x (hcl hx)⟩
    have h := hT' ρ H hρ hH a hb D hdesc m (fun i => C6.restrictH1 hsub (Z i))
      hweak W L (β * (M + ‖voltAverage D.toSet Z‖)) β hL
      (mul_nonneg hβ (add_nonneg hM0 (norm_nonneg _))) hβ hW hgrad
      (fun x hx b b' => ht.lipschitz x (hcl hx) b b') (fun x hx y hy b => by
        refine (ht.spatial x (hcl hx) y (hcl hy) b).trans ?_
        change β * eucDist x y * (M + ‖b‖) ≤ eucDist x y *
          (β * (M + ‖voltAverage D.toSet Z‖) + β * ‖b - voltAverage D.toSet Z‖)
        have h1 := norm_le_norm_add_norm_sub' b (voltAverage D.toSet Z)
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hβ (eucDist_nonneg x y))
        linear_combination h2)
    change |∫ x in D.toSet, testDensity a.field W Z x| ≤
      L * gradEnergy D.toSet a.field Z + c1 * H ^ c1 * D.side ^ (d - 1) *
        cubeSize γ ρ D a.field Z * (β * (M + ‖voltAverage D.toSet Z‖) +
          β * cubeSize γ ρ D a.field Z) at h
    have hgE : gradEnergy D.toSet a.field Z = ∫ x in D.toSet, max (density a.field Z x) 0 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show D.toSet ⊆ (unitCell (0 : Fin d → ℤ)).toBox.toSet from hsub)
        (density_nonneg a Z)] with x hx
      exact (max_eq_left hx).symm
    rw [← hgE]
    refine h.trans_eq ?_
    rw [hK]
    ring
  have hsum := Finset.sum_le_sum hcube
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  refine hsum.trans (add_le_add le_rfl ?_)
  obtain ⟨hA, hB⟩ := hS' ρ H hρ hH a hb n hn Λ hΛ m v M hv hM Z g hfe j k 𝒟 h𝒟
  have hc2H : 1 ≤ c2 * H := one_le_mul_of_one_le_of_one_le hc2 hH
  have hA' : ∑ D ∈ 𝒟, D.side ^ (d - 1) * cubeSize γ ρ D a.field Z *
      (M + ‖voltAverage D.toSet Z‖) ≤ c2 * H * X := by
    refine hA.trans_eq ?_
    rw [hX]
    ring
  have h1 : Y ≤ c2 * H * Y := le_mul_of_one_le_left hY0 hc2H
  refine (mul_le_mul_of_nonneg_left (show _ ≤ c2 * H * (X + Y) by
    rw [mul_add]; exact add_le_add hA' (hB.trans h1)) hK0).trans ?_
  have h2 : H ^ c1 * H ≤ H ^ c := by
    rw [← Real.rpow_add_one hH0.ne']
    exact Real.rpow_le_rpow_of_exponent_le hH hc1c
  have h3 : c1 * c2 * (H ^ c1 * H) ≤ c * H ^ c :=
    mul_le_mul (le_max_left _ _) h2 (mul_nonneg (Real.rpow_nonneg hH0.le _) hH0.le)
      (by linarith)
  have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hβ (add_nonneg hX0 hY0))
  rw [hK]
  linear_combination h4

end CellC.LayerVolume

end HDHC
