import HDHC.Defs.Foundation
import HDHC.Defs.SanityUnit
import HDHC.Bridge.Response
import HDHCPlane.Proofs.Cube.DualCube.Multiscale
import HDHCPlane.Proofs.Boundary.Splitting.Basic

/-!
# The unit cells of `Q_L`

For odd `L = 2 M + 1` the cells `n + Q_1`, `|n|_∞ ≤ M`, tile `Q_L`; the squares of the pair norms of
a solution on the cells add up to `2 L² Y²`.
-/

open MeasureTheory Set

namespace HDHC.Plane.P12

/-- The indices of the cells of `Q_{2M+1}`. -/
def idx (M : ℕ) : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) M

theorem mem_idx {M : ℕ} {n : Fin 2 → ℤ} : n ∈ idx M ↔ ∀ i, -(M : ℤ) ≤ n i ∧ n i ≤ M := by
  simp [idx]

theorem card_idx (M : ℕ) : (idx M).card = (2 * M + 1) ^ 2 := by
  have h : ((M : ℤ) + 1 + M).toNat = 2 * M + 1 := by omega
  simp [idx, Int.card_Icc, h]

theorem idx_mono {M N : ℕ} (h : M ≤ N) : idx M ⊆ idx N := by
  intro n hn
  rw [mem_idx] at hn ⊢
  intro i
  have := hn i
  omega

theorem abs_sub_lt_of_mem_cell {n : Fin 2 → ℤ} {x : Vec 2} (hx : x ∈ (unitCell n).toSet)
    (i : Fin 2) : |x i - n i| < 1 / 2 := by
  have h := hx i
  change (n i : ℝ) - 1 / 2 < x i ∧ x i < n i + 1 / 2 at h
  rw [abs_lt]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem norm_lt_of_mem_cell {M : ℕ} {n : Fin 2 → ℤ} (hn : n ∈ idx M) {x : Vec 2}
    (hx : x ∈ (unitCell n).toSet) : ‖x‖ < M + 1 / 2 := by
  refine (pi_norm_lt_iff (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  have h1 := abs_sub_lt_of_mem_cell hx i
  have h2 : |(n i : ℝ)| ≤ M := by
    have := mem_idx.1 hn i
    rw [abs_le]
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have h3 := abs_sub_abs_le_abs_sub (x i) (n i : ℝ)
  linarith

theorem cell_subset {L M : ℕ} (hL : L = 2 * M + 1) {n : Fin 2 → ℤ} (hn : n ∈ idx M) :
    (unitCell n).toSet ⊆ (centeredCube 2 (L : ℝ)).toSet := by
  intro x hx i
  have h1 : ‖x i‖ < M + 1 / 2 := (norm_le_pi_norm x i).trans_lt (norm_lt_of_mem_cell hn hx)
  have h2 := abs_lt.1 (by rwa [Real.norm_eq_abs] at h1)
  have h3 : (L : ℝ) / 2 = M + 1 / 2 := by
    rw [hL]
    push_cast
    ring
  change (0 : ℝ) - L / 2 < x i ∧ x i < 0 + L / 2
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

theorem disjoint_cell {n k : Fin 2 → ℤ} (h : n ≠ k) :
    Disjoint (unitCell n).toSet (unitCell k).toSet := by
  rw [Set.disjoint_left]
  intro x hx hy
  refine h (funext fun i => ?_)
  have h1 := abs_lt.1 (abs_sub_lt_of_mem_cell hx i)
  have h2 := abs_lt.1 (abs_sub_lt_of_mem_cell hy i)
  have h3 : ((n i - k i : ℤ) : ℝ) < 1 := by
    push_cast
    linarith [h1.1, h2.2]
  have h4 : (-1 : ℝ) < ((n i - k i : ℤ) : ℝ) := by
    push_cast
    linarith [h1.2, h2.1]
  have h5 : n i - k i < 1 := by exact_mod_cast h3
  have h6 : -1 < n i - k i := by exact_mod_cast h4
  omega

theorem volume_cell (n : Fin 2 → ℤ) : volume (unitCell n).toSet = 1 := by
  rw [Cube.volume_toSet]
  simp [unitCell]

theorem volumeAverage_cell (n : Fin 2 → ℤ) (f : Vec 2 → ℝ) :
    volumeAverage (unitCell n).toSet f = ∫ x in (unitCell n).toSet, f x := by
  rw [volumeAverage, volume_cell]
  simp

theorem ae_eq_iUnion_cell {L M : ℕ} (hL : L = 2 * M + 1) :
    (⋃ n ∈ idx M, (unitCell n).toSet : Set (Vec 2)) =ᵐ[volume]
      (centeredCube 2 (L : ℝ)).toSet := by
  refine ae_eq_of_subset_of_measure_ge (iUnion₂_subset fun n hn => cell_subset hL hn) ?_
    (Finset.measurableSet_biUnion _ fun n _ => (unitCell n).measurableSet).nullMeasurableSet
    (Cube.volume_ne_top _)
  rw [measure_biUnion_finset (fun n _ k _ h => disjoint_cell h)
    fun n _ => (unitCell n).measurableSet, Cube.volume_toSet]
  simp only [volume_cell, Finset.sum_const, card_idx, nsmul_eq_mul, mul_one]
  change ENNReal.ofReal (L : ℝ) ^ 2 ≤ _
  rw [ENNReal.ofReal_natCast, hL]
  push_cast
  exact le_rfl

theorem setIntegral_eq_sum_cell {L M : ℕ} (hL : L = 2 * M + 1) {f : Vec 2 → ℝ}
    (hf : IntegrableOn f (centeredCube 2 (L : ℝ)).toSet) :
    ∫ x in (centeredCube 2 (L : ℝ)).toSet, f x =
      ∑ n ∈ idx M, ∫ x in (unitCell n).toSet, f x := by
  rw [← setIntegral_congr_set (ae_eq_iUnion_cell hL),
    integral_biUnion_finset _ (fun n _ => (unitCell n).measurableSet)
      (fun n _ k _ h => disjoint_cell h)
      fun n hn => hf.mono_set (cell_subset hL hn)]

/-! ## The energy of a solution on the cells -/

theorem energy_on_cube (a : CoeffSpace 2) (Q : Cube 2) (hQ : 0 < Q.side) (g : Vec 2 → Vec 2) :
    ∀ᵐ x ∂volume.restrict Q.toSet, pairEnergy (a.field x) (solPair a.field g x) =
      2 * vecDot (g x) (matVecMul (symmPart (a.field x)) (g x)) := by
  obtain ⟨A, hA⟩ := a.exists_coeffOn Q hQ
  have hell : ∀ᵐ x ∂volume.restrict Q.toSet, IsEllipticMatrix A.lam A.Lam (a.field x) := by
    rw [← hA]
    exact A.aeElliptic
  filter_upwards [hell] with x hx
  exact P2.pairEnergy_self_flux hx _

/-- `∑_n ⟨Z_v⟩²_{C_n} = 2 L² Y²`. -/
theorem sum_sq_pairNorm {L M : ℕ} (hL : L = 2 * M + 1) (a : CoeffSpace 2) {g : Vec 2 → Vec 2}
    (hg : MemLp g 2 (volume.restrict (centeredCube 2 (L : ℝ)).toSet)) :
    ∑ n ∈ idx M, pairNorm a.field (unitCell n).toSet (solPair a.field g) ^ 2 =
      2 * L ^ 2 * energyNorm a.field (centeredCube 2 (L : ℝ)).toSet g ^ 2 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  set Q := centeredCube 2 (L : ℝ) with hQ
  have hQs : 0 < Q.side := hL0
  obtain ⟨-, hint, hpos⟩ := P3.energy_of_subset_cube a Q hQs Q.measurableSet subset_rfl hg
  have hE := energy_on_cube a Q hQs g
  have c : ∀ n ∈ idx M, pairNorm a.field (unitCell n).toSet (solPair a.field g) ^ 2 =
      ∫ x in (unitCell n).toSet, pairEnergy (a.field x) (solPair a.field g x) := by
    intro n hn
    rw [P3.pairNorm_sq (ae_restrict_of_ae_restrict_of_subset (cell_subset hL hn) hpos),
      volumeAverage_cell]
  rw [Finset.sum_congr rfl c, ← setIntegral_eq_sum_cell hL hint, integral_congr_ae hE,
    integral_const_mul]
  have h0 : 0 ≤ ∫ x in Q.toSet, vecDot (g x) (matVecMul (symmPart (a.field x)) (g x)) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hE, hpos] with x h1 h2
    change (0 : ℝ) ≤ _
    linarith
  have hvol : (volume Q.toSet).toReal = (L : ℝ) ^ 2 := by
    rw [Cube.volume_toSet, ENNReal.toReal_pow]
    change (ENNReal.ofReal (L : ℝ)).toReal ^ 2 = _
    rw [ENNReal.toReal_ofReal hL0.le]
  have h1 : energyNorm a.field Q.toSet g ^ 2 =
      (L ^ 2 : ℝ)⁻¹ * ∫ x in Q.toSet, vecDot (g x) (matVecMul (symmPart (a.field x)) (g x)) := by
    rw [energyNorm, volumeAverage, hvol, Real.sq_sqrt (mul_nonneg (by positivity) h0)]
  rw [h1]
  field_simp

/-- A bound of the integrals over the cells by `K c_n ⟨Z_v⟩_{C_n}` gives a bound of the average
over `Q_L` by `Y` times a number that does not depend on `v`. -/
theorem abs_volumeAverage_le_of_cells {L M : ℕ} (hL : L = 2 * M + 1) (a : CoeffSpace 2)
    {g : Vec 2 → Vec 2} (hg : MemLp g 2 (volume.restrict (centeredCube 2 (L : ℝ)).toSet))
    {F : Vec 2 → ℝ} (hF : IntegrableOn F (centeredCube 2 (L : ℝ)).toSet)
    {S : Finset (Fin 2 → ℤ)} (hS : S ⊆ idx M) {K : ℝ} (hK : 0 ≤ K) {c : (Fin 2 → ℤ) → ℝ}
    (hc : ∀ n ∈ S, |∫ x in (unitCell n).toSet, F x| ≤
      K * c n * pairNorm a.field (unitCell n).toSet (solPair a.field g))
    (h0 : ∀ n ∈ idx M, n ∉ S → ∫ x in (unitCell n).toSet, F x = 0) :
    |volumeAverage (centeredCube 2 (L : ℝ)).toSet F| ≤
      energyNorm a.field (centeredCube 2 (L : ℝ)).toSet g *
        (K * √2 * √(∑ n ∈ S, c n ^ 2) / L) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  set Y := energyNorm a.field (centeredCube 2 (L : ℝ)).toSet g with hY
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  set z : (Fin 2 → ℤ) → ℝ := fun n =>
    pairNorm a.field (unitCell n).toSet (solPair a.field g) with hz
  have hsum : ∑ n ∈ S, z n ^ 2 ≤ 2 * L ^ 2 * Y ^ 2 := by
    rw [← sum_sq_pairNorm hL a hg]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg _
  have h1 : |∫ x in (centeredCube 2 (L : ℝ)).toSet, F x| ≤ ∑ n ∈ S, K * c n * z n := by
    rw [setIntegral_eq_sum_cell hL hF, ← Finset.sum_subset hS fun n hn h => h0 n hn h]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hc)
  have h2 : ∑ n ∈ S, K * c n * z n ≤ K * (√(∑ n ∈ S, c n ^ 2) * (√2 * L * Y)) := by
    simp only [mul_assoc K]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hK
    refine (Real.sum_mul_le_sqrt_mul_sqrt S c z).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    refine (Real.sqrt_le_sqrt hsum).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hL0.le,
      Real.sqrt_sq hY0]
  have hvol : (volume (centeredCube 2 (L : ℝ)).toSet).toReal = (L : ℝ) ^ 2 := by
    rw [Cube.volume_toSet, ENNReal.toReal_pow]
    change (ENNReal.ofReal (L : ℝ)).toReal ^ 2 = _
    rw [ENNReal.toReal_ofReal hL0.le]
  rw [volumeAverage, hvol, abs_mul, abs_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  refine (h1.trans h2).trans (le_of_eq ?_)
  field_simp

end HDHC.Plane.P12
