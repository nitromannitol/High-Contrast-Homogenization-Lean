module

public import HDHC.Defs.Cube.Basic
public import HDHC.Defs.ThreeStart.Basic

/-!
# Isotropic averages: the cube of the weights

Target `IsotropicSamples.Stmt`: a bounded weight of radius `r` lives on a cube of side at most `(C₀
+ 1) r`, with `Σ |θ| ≤ C` and `Σ θ² ≤ C r^(-3)`.
-/

public section

namespace HDHC.IsotropicT1

theorem weight_cube {C₀ r : ℝ} {θ : (Fin 3 → ℤ) → ℝ} (hC₀ : 1 ≤ C₀) (hr : 1 ≤ r)
    (hθ : IsBoundedWeight C₀ r θ) :
    ∃ (lo : Fin 3 → ℤ) (L : ℕ), 1 ≤ L ∧ (L : ℝ) ≤ (C₀ + 1) * r ∧
      (∀ z ∉ cubeCells lo L, θ z = 0) ∧
      ∑ z ∈ cubeCells lo L, |θ z| ≤ C₀ * (C₀ + 1) ^ 3 ∧
      ∑ z ∈ cubeCells lo L, θ z ^ 2 ≤ C₀ ^ 2 * (C₀ + 1) ^ 3 * (r ^ 3)⁻¹ := by
  have hC00 : (0 : ℝ) ≤ C₀ := zero_le_one.trans hC₀
  have hr0 : (0 : ℝ) < r := zero_lt_one.trans_le hr
  obtain ⟨lo, hlo⟩ := hθ.support
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌊C₀ * r⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = cubeCells lo L := ⟨_, rfl⟩
  have hCr : 0 ≤ C₀ * r := mul_nonneg hC00 hr0.le
  have hLr : (L : ℝ) ≤ (C₀ + 1) * r := by
    have := Nat.floor_le hCr
    rw [hL]
    push_cast
    linarith
  have hθF : ∀ z ∉ F, θ z = 0 := by
    intro z hz
    by_contra h0
    rw [hF] at hz
    refine hz (Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ⟨(hlo z h0 i).1, ?_⟩)
    have h1 := (hlo z h0 i).2
    have h2 : ((z i - lo i : ℤ) : ℝ) ≤ C₀ * r := by push_cast; linarith
    have h3 : z i - lo i ≤ (⌊C₀ * r⌋₊ : ℤ) := by
      rw [Int.natCast_floor_eq_floor hCr]
      exact Int.le_floor.2 h2
    rw [hL]
    push_cast
    omega
  have hcard : (F.card : ℝ) ≤ ((C₀ + 1) * r) ^ 3 := by
    have h1 : F.card = L ^ 3 := by
      have h2 : ∀ i, (Finset.Ico (lo i) (lo i + L)).card = L := by
        intro i
        rw [Int.card_Ico]
        omega
      rw [hF, cubeCells, Fintype.card_piFinset, Finset.prod_congr rfl fun i _ => h2 i,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hLr 3
  have hsize : ∀ z, |θ z| ≤ C₀ * (r ^ 3)⁻¹ := by
    intro z
    have := hθ.size z
    rwa [show (-((3 : ℕ) : ℝ)) = -((3 : ℕ) : ℝ) from rfl, Real.rpow_neg hr0.le,
      Real.rpow_natCast] at this
  have hθ1 : ∑ z ∈ F, |θ z| ≤ C₀ * (C₀ + 1) ^ 3 := by
    refine (Finset.sum_le_sum fun z _ => hsize z).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (mul_nonneg hC00 (by positivity))).trans_eq ?_
    field_simp
  have hθ2 : ∑ z ∈ F, θ z ^ 2 ≤ C₀ ^ 2 * (C₀ + 1) ^ 3 * (r ^ 3)⁻¹ := by
    have h1 : ∀ z, θ z ^ 2 ≤ (C₀ * (r ^ 3)⁻¹) ^ 2 := fun z => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hsize z) 2
    refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans_eq ?_
    field_simp
  refine ⟨lo, L, by omega, hLr, ?_⟩
  rw [← hF]
  exact ⟨hθF, hθ1, hθ2⟩

end HDHC.IsotropicT1
