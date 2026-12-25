module

public import HDHC.Proofs.CellFour.DescendantTest
public import HDHC.Proofs.CellFour.LayerSums
public import HDHC.Statements.CellFour.LayerVolume
public import HDHC.Proofs.CellFour.LayerVolume.Averages
public import HDHC.Proofs.CellFour.LayerVolume.Level
public import HDHC.Proofs.CellFour.LayerVolume.Series
public import HDHC.Proofs.CellFour.NodeScalesExist

/-!
# The volume terms of (3.10)

On each layer the weight is replaced by its averages over cubes, (3.11) and (3.16) bound every side
of cube, and the sides and the layers are summed.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

theorem LayerVolume.proof_of (hT : DescendantTest.Stmt) (hS : LayerSums.Stmt) :
    LayerVolume.Stmt := by
  intro d hd γ hγ0 hγ1 a₀ b hns
  obtain ⟨cl, hcl, hlevel⟩ := CellC.LayerVolume.level_le hT hS d hd γ hγ0 hγ1
  obtain ⟨cw, hcw, hweight⟩ :=
    CellC.LayerVolume.abs_integral_weight_le d a₀ (by omega) hns.one_le
  set K0 : ℝ := 2 * 3 ^ (a₀ + 1) + 1 + 21 * cw with hK0
  have hK00 : 0 ≤ K0 := by positivity
  have hcw0 : 0 ≤ cw := zero_le_one.trans hcw
  have hcl0 : 0 ≤ cl := zero_le_one.trans hcl
  set c : ℝ := 3 * (1 + 3 * cw) + 3 * K0 * cl + cl with hc
  have hclc : cl ≤ c := by
    have : 0 ≤ 3 * (1 + 3 * cw) + 3 * K0 * cl := by positivity
    linarith
  refine ⟨c, hcl.trans hclc, ?_⟩
  intro ρ H hρ hH a hb n N hn _ Λ hΛ m v M L β hv hM hL hβ Z g hfe u hu ht
  set E := energy (ρ • Λ) v with hE
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hH0 : 0 < H := one_pos.trans_le hH
  have hEρ : E = ρ * energy Λ v := by rw [hE, energy_smul]
  have hgE := CellC.LayerVolume.gradEnergy_le hd a hΛ v Z g hfe
  set Q := (unitCell (0 : Fin d → ℤ)).toSet with hQ
  set f : Vec d → ℝ := fun x => max (CellC.LayerVolume.density a.field Z x) 0 with hf
  have hfint : IntegrableOn f Q := (CellC.LayerVolume.integrable_density a Z).pos_part
  have hf0 : ∀ x, 0 ≤ f x := fun _ => le_max_right _ _
  have hfQ : ∫ x in Q, f x = gradEnergy Q a.field Z := by
    refine integral_congr_ae ?_
    filter_upwards [CellC.LayerVolume.density_nonneg a Z] with x hx
    exact max_eq_left hx
  have hgE0 : 0 ≤ gradEnergy Q a.field Z :=
    integral_nonneg_of_ae (CellC.LayerVolume.density_nonneg a Z)
  have hE0 : 0 ≤ E := hEρ ▸ mul_nonneg hρ0.le (hgE0.trans hgE)
  set e : ℕ → ℝ := fun j => ∫ x in CellC.LayerVolume.region d a₀ N j, f x with he
  have he0 : ∀ j, 0 ≤ e j := fun j => integral_nonneg hf0
  set A : ℕ → ℝ := fun j => cl * H ^ cl * (β * 2 ^ j) with hA
  have hA0 : ∀ j, 0 ≤ A j := fun j => mul_nonneg
    (mul_nonneg hcl0 (Real.rpow_nonneg hH0.le _)) (mul_nonneg hβ (by positivity))
  set R : ℕ → ℝ := fun j => mesh (a₀ * j) ^ ((1 - γ) / 2) with hR
  have hlayer : ∀ j ∈ Finset.range (N + 1),
      |∫ x in Q, layerWeight a₀ N j x * testDensity a.field (u j) Z x| ≤
        (1 + 3 * cw) * L * e j + K0 * A j * (R j * (M * √E)) := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have htest := ht.isTest j hjN
    have hβj : 0 ≤ β * 2 ^ j := mul_nonneg hβ (by positivity)
    have hint : IntegrableOn (testDensity a.field (u j) Z) Q :=
      CellC.LayerVolume.integrable_testDensity a hβj hL hM0 (hu j hjN) htest Z
    refine hweight N j _ hint _ fun K => ?_
    set S : ℕ → ℝ := fun k => ∑ D ∈ CellC.LayerVolume.layerCubes d a₀ N j k,
      |∫ x in D.toSet, testDensity a.field (u j) Z x| with hSdef
    have hbound : ∀ k, S k ≤ L * e j + A j * (mesh k ^ (-(γ / 2)) * √(mesh (a₀ * j - 1)) *
        M * √E + mesh k ^ (1 - γ) * E) := by
      intro k
      have h := hlevel ρ H hρ hH a hb n hn Λ hΛ m v M hv hM Z g hfe (u j) (β * 2 ^ j) L hβj hL
        (hu j hjN) htest (a₀ * j - 1) k (CellC.LayerVolume.layerCubes d a₀ N j k) fun D hD =>
        ⟨(CellC.LayerVolume.mem_layerCubes hD).1, (CellC.LayerVolume.mem_layerCubes hD).2.1,
          (CellC.LayerVolume.mem_layerCubes hD).2.2.1⟩
      exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
        (CellC.LayerVolume.sum_layerCubes_le d a₀ N j k hfint hf0) hL) le_rfl)
    have htj : √(mesh (a₀ * j - 1)) ≤ 2 * √(mesh (a₀ * j)) := by
      have h3 : mesh (a₀ * j - 1) ≤ 4 * mesh (a₀ * j) := by
        have hp := mesh_pos (a₀ * j)
        rcases Nat.eq_zero_or_pos (a₀ * j) with h | h
        · rw [h] at hp ⊢
          rw [Nat.zero_sub]
          linarith
        · have h1 := C6.mesh_succ (a₀ * j - 1)
          rw [Nat.sub_add_cancel h] at h1
          linarith
      refine (Real.sqrt_le_sqrt h3).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hs := CellC.LayerVolume.series_le (Le := L * e j) (A := A j) (M := M) (E := E) hγ1
      hcw0 (mul_nonneg hL (he0 j)) (hA0 j) hM0 hE0 hM (a₀ * j) (a₀ + 1) htj S hbound K
    have ek : a₀ * (j + 1) + 1 = a₀ * j + (a₀ + 1) := by ring
    rw [ek]
    refine hs.trans_eq ?_
    rw [hK0, mul_assoc (1 + 3 * cw) L]
  have hsum_e : ∑ j ∈ Finset.range (N + 1), e j ≤ 3 * energy Λ v := by
    refine (CellC.LayerVolume.sum_region_le hns.one_le N hfint hf0).trans ?_
    rw [← hQ, hfQ]
    exact mul_le_mul_of_nonneg_left hgE (by norm_num)
  have hsum_R : ∑ j ∈ Finset.range (N + 1), (2 : ℝ) ^ j * R j ≤ 3 := by
    have h := NodeScalesExist.proof.2.1 d γ a₀ b hγ0 hγ1 hns N
    have h' : ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ j * R j ≤ 2 := by
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) h
      refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) (by positivity)
      exact mul_nonneg (inv_nonneg.2 (mesh_pos _).le) (Real.rpow_nonneg (mesh_pos _).le _)
    have e0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hR0' : R 0 = 1 := by simp [hR, mesh]
    rw [e0, Finset.sum_insert (by simp), hR0', pow_zero, mul_one]
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hlayer).trans ?_)
  set P := cl * H ^ cl * β * (M * √E) with hP
  have hP0 : 0 ≤ P := mul_nonneg (mul_nonneg (mul_nonneg hcl0 (Real.rpow_nonneg hH0.le _)) hβ)
    (mul_nonneg hM0 (Real.sqrt_nonneg _))
  have esum : ∑ j ∈ Finset.range (N + 1),
      ((1 + 3 * cw) * L * e j + K0 * A j * (R j * (M * √E))) =
      (1 + 3 * cw) * L * ∑ j ∈ Finset.range (N + 1), e j +
        K0 * P * ∑ j ∈ Finset.range (N + 1), (2 : ℝ) ^ j * R j := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hA, hP]
    ring
  rw [esum]
  have h1 : (1 + 3 * cw) * L * ∑ j ∈ Finset.range (N + 1), e j ≤ c * L * E / ρ := by
    have eE : c * L * E / ρ = c * L * energy Λ v := by
      rw [hEρ]
      field_simp
    rw [eE]
    have hen : 0 ≤ energy Λ v := hgE0.trans hgE
    refine (mul_le_mul_of_nonneg_left hsum_e (mul_nonneg (by linarith) hL)).trans ?_
    have h2 : 3 * (1 + 3 * cw) ≤ c := by
      have : 0 ≤ 3 * K0 * cl := by positivity
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hL hen)
    linear_combination h3
  have h2 : K0 * P * ∑ j ∈ Finset.range (N + 1), (2 : ℝ) ^ j * R j ≤
      c * H ^ c * β * M * √E := by
    refine (mul_le_mul_of_nonneg_left hsum_R (mul_nonneg hK00 hP0)).trans ?_
    have h3 : 3 * K0 * cl ≤ c := by
      have : 0 ≤ 3 * (1 + 3 * cw) := by positivity
      linarith
    have h4 : H ^ cl ≤ H ^ c := Real.rpow_le_rpow_of_exponent_le hH hclc
    have h5 := mul_le_mul h3 h4 (Real.rpow_nonneg hH0.le _) (by linarith)
    have h6 := mul_le_mul_of_nonneg_right h5
      (mul_nonneg hβ (mul_nonneg hM0 (Real.sqrt_nonneg E)))
    rw [hP]
    linear_combination h6
  exact add_le_add h1 h2

theorem LayerVolume.proof : LayerVolume.Stmt := LayerVolume.proof_of DescendantTest.proof LayerSums.proof

end HDHC
