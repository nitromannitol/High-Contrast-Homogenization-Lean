module

public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Proofs.Network.PriceValues
public import HDHC.Defs.Network.CellFacts
public import HDHC.Defs.Walk.Pairs
public import HDHC.Defs.Cube.Sanity

/-!
# Isotropic averages: the two samples of one cell

Target `IsotropicSamples.Stmt`. The slope `g_C(v)` and the moment `j_C(v)` of the current do not see
constants, their squares are bounded by the energy of the cell (4.2), and their averages against
weights are flux observations (6.1).
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC.IsotropicT1

variable {d n : ℕ}

theorem mulVec_const {A : CellMap d n} (hA : IsNetwork A) (κ : ℝ) :
    A *ᵥ (fun _ => κ) = 0 :=
  PriceN2.mulVec_const_of_row_sum hA.row_sum κ

theorem mulVec_add_const {A : CellMap d n} (hA : IsNetwork A) (v : Terminal d n → ℝ) (κ : ℝ) :
    A *ᵥ (fun a => v a + κ) = A *ᵥ v := by
  rw [show (fun a => v a + κ) = v + fun _ => κ from rfl, mulVec_add, mulVec_const hA, add_zero]

theorem energy_add_const {A : CellMap d n} (hA : IsNetwork A) (v : Terminal d n → ℝ) (κ : ℝ) :
    energy A (fun a => v a + κ) = energy A v := by
  have h0 : (fun _ => κ) ⬝ᵥ (A *ᵥ v) = 0 := by
    simp only [dotProduct, mulVec]
    rw [← Finset.mul_sum, Finset.sum_comm]
    rw [Finset.sum_eq_zero fun y _ => by rw [← Finset.sum_mul, hA.col_sum y, zero_mul], mul_zero]
  rw [energy, energy, pairing_eq_dotProduct, pairing_eq_dotProduct, mulVec_add_const hA,
    show (fun a => v a + κ) = v + fun _ => κ from rfl, add_dotProduct, h0, add_zero]

theorem cellSlope_eq_dot (v : Terminal d n → ℝ) (i : Fin d) :
    cellSlope v i = flatCurrent (Pi.single i 1) ⬝ᵥ v := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : vecDot (Pi.single i 1) a.normal = a.normal i := by
    simp [vecDot, Pi.single_apply]
  rw [flatCurrent, h]

theorem cellSlope_add_const (v : Terminal d n → ℝ) (κ : ℝ) :
    cellSlope (fun a => v a + κ) = cellSlope v := by
  funext i
  have h : flatCurrent (Pi.single i 1) ⬝ᵥ (fun _ : Terminal d n => κ) = 0 := by
    have h1 := isZeroTotal_flatCurrent (n := n) (Pi.single i 1 : Vec d)
    simp only [IsZeroTotal] at h1
    simp only [dotProduct]
    rw [← Finset.sum_mul, h1, zero_mul]
  rw [cellSlope_eq_dot, cellSlope_eq_dot,
    show (fun a => v a + κ) = v + fun _ => κ from rfl, dotProduct_add, h, add_zero]

theorem cellMoment_smul_eq (A : CellMap d n) (U : ℝ) (v : Terminal d n → ℝ) (i : Fin d) :
    cellMoment (√U • A *ᵥ v) i = √U * (cellFlatVolt (Pi.single i 1) ⬝ᵥ (A *ᵥ v)) := by
  simp only [cellMoment, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : cellFlatVolt (Pi.single i 1) a = a.point i := by
    simp [cellFlatVolt, vecDot, Pi.single_apply]
  rw [h, Pi.smul_apply, smul_eq_mul]
  ring

/-- `|g_C(v)_i|²` and `|j_C(v)_i|²` are at most `C H^C U E_C(v)`. -/
theorem sq_samples_le (hd : 1 ≤ d) (c₁ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ A : CellMap d n, IsRegularCellMap U c₁ H A →
      ∀ (v : Terminal d n → ℝ) (i : Fin d),
        cellSlope v i ^ 2 ≤ C * H ^ C * U * energy A v ∧
          cellMoment (√U • A *ᵥ v) i ^ 2 ≤ C * H ^ C * U * energy A v := by
  have hc0 := abs_nonneg c₁
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨2 * d * (|c₁| + 1), by nlinarith, ?_⟩
  intro n U H hU hH A hA v i
  have hn := hA.isNetwork
  have hU0 : (0 : ℝ) ≤ U := zero_le_one.trans hU
  have hH0 : (0 : ℝ) ≤ H := zero_le_one.trans hH
  have hE : 0 ≤ energy A v := hn.energy_nonneg v
  set M : ℝ := (|c₁| + 1) * H ^ |c₁| with hMdef
  have hHc : 1 ≤ H ^ |c₁| := Real.one_le_rpow hH hc0
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by linarith) hHc
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hbd : HasCellBounds U |c₁| M A := by
    refine hA.bounds.mono hn hU0 (le_abs_self _) ?_
    refine (mul_le_mul_of_nonneg_right (le_abs_self c₁) (Real.rpow_nonneg hH0 _)).trans ?_
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hH (le_abs_self c₁))
      (Real.rpow_nonneg hH0 _) (by positivity)
  have hfin : 2 * d * M * U * energy A v ≤
      2 * d * (|c₁| + 1) * H ^ (2 * d * (|c₁| + 1)) * U * energy A v := by
    have h1 : |c₁| ≤ 2 * d * (|c₁| + 1) := by nlinarith
    have h2 := Real.rpow_le_rpow_of_exponent_le hH h1
    have h3 : 2 * d * M ≤ 2 * d * (|c₁| + 1) * H ^ (2 * d * (|c₁| + 1)) := by
      rw [hMdef, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    gcongr
  have hMUE : 0 ≤ M * U * energy A v := mul_nonneg (mul_nonneg hM0 hU0) hE
  constructor
  · refine le_trans ?_ hfin
    have h1 : cellSlope v i = flatCurrent (Pi.single i 1) ⬝ᵥ (fun x => v x - areaMean v) := by
      rw [← cellSlope_eq_dot]
      exact (congrFun (cellSlope_add_const v (-areaMean v)) i).symm
    have h2 : currentNormSq (flatCurrent (Pi.single i 1) : Terminal d n → ℝ) ≤ 2 * d := by
      have hω := contactArea_pos d n
      have h3 : ∀ x : Terminal d n, ‖flatCurrent (Pi.single i 1) x‖ ^ 2 / contactArea d n ≤
          contactArea d n := by
        intro x
        have h4 : vecDot (Pi.single i 1) x.normal = x.normal i := by
          simp [vecDot, Pi.single_apply]
        have h5 : x.normal i ^ 2 ≤ 1 := by
          simp only [Terminal.normal, Pi.single_apply, Terminal.sign]
          split_ifs <;> norm_num
        rw [Real.norm_eq_abs, sq_abs, flatCurrent, h4, div_le_iff₀ hω, mul_pow,
          ← sq (contactArea d n)]
        exact mul_le_of_le_one_right (sq_nonneg _) h5
      exact (Finset.sum_le_sum fun x _ => h3 x).trans_eq (sum_contactArea d n)
    have h6 : (flatCurrent (Pi.single i 1) ⬝ᵥ (fun x => v x - areaMean v)) ^ 2 ≤
        currentNormSq (flatCurrent (Pi.single i 1) : Terminal d n → ℝ) *
          areaNormSq (fun x => v x - areaMean v) := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun x _ => div_nonneg (sq_nonneg _) (contactArea_pos d n).le)
        (fun x _ => mul_nonneg (contactArea_pos d n).le (sq_nonneg _)) fun x _ => ?_
      have hω := (contactArea_pos d n).ne'
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      exact le_of_eq (by field_simp)
    rw [h1]
    refine h6.trans ((mul_le_mul h2 (hbd.mean v) (areaNormSq_nonneg _)
      (by positivity)).trans_eq (by ring))
  · refine le_trans ?_ hfin
    have h0 : IsZeroTotal (0 : Terminal d n → ℝ) := by simp [IsZeroTotal]
    have hzt : IsZeroTotal (A *ᵥ v) := by
      simp only [IsZeroTotal, mulVec, dotProduct]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun y _ => by rw [← Finset.sum_mul, hn.col_sum y, zero_mul]
    have hlip : HasLipBound (cellFlatVolt (Pi.single i 1) : Terminal d n → ℝ) 1 := by
      intro x y
      have h1 : ∀ z : Terminal d n, cellFlatVolt (Pi.single i 1) z = z.point i := fun z => by
        simp [cellFlatVolt, vecDot, Pi.single_apply]
      rw [h1, h1, one_mul]
      refine Real.abs_le_sqrt ?_
      rw [sq]
      exact Finset.single_le_sum (f := fun j => (x.point - y.point) j * (x.point - y.point) j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    have h1 := (PriceDuality.proof (Terminal d n) A hn hA.isIrreducible
      (cellFlatVolt (Pi.single i 1)) 0 h0).2.2.2 v (A *ᵥ v) hzt
    have h2 : price A v (A *ᵥ v) = 2 * energy A v :=
      ((PriceValues.proof _ A hn hA.isIrreducible).1 v).1
    have h3 : pairPairing (cellFlatVolt (Pi.single i 1)) 0 v (A *ᵥ v) =
        cellFlatVolt (Pi.single i 1) ⬝ᵥ (A *ᵥ v) := by simp [pairPairing]
    rw [h2, h3] at h1
    have h4 := hbd.voltage (cellFlatVolt (Pi.single i 1)) 1 zero_le_one hlip
    rw [one_pow, mul_one] at h4
    rw [cellMoment_smul_eq, mul_pow, Real.sq_sqrt hU0]
    have h5 := h1.trans (mul_le_mul_of_nonneg_right h4 (mul_nonneg zero_le_two hE))
    refine (mul_le_mul_of_nonneg_left h5 hU0).trans ?_
    have h6 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 2 * d by linarith) hMUE
    linarith

/-! ## Averages of the samples as flux observations -/

theorem sum_cellSlope_eq {U : ℝ} (hU : 0 < U) (A : (Fin d → ℤ) → CellMap d n)
    (θ : (Fin d → ℤ) → ℝ) (F : Finset (Fin d → ℤ)) (hθ : ∀ z ∉ F, θ z = 0) (i : Fin d)
    (v : Contact d n → ℝ) :
    ∑ z ∈ F, θ z * cellSlope (cellVolt v z) i =
      √U * Observation.fluxValue U A 0 (fun z => θ z • Pi.single i 1) v := by
  have h1 : ∀ z, (A z *ᵥ cellVolt v z) ⬝ᵥ cellFlatVolt ((0 : (Fin d → ℤ) → Vec d) z) +
      (√U)⁻¹ * (flatCurrent (θ z • Pi.single i 1) ⬝ᵥ cellVolt v z) =
      (√U)⁻¹ * (θ z * cellSlope (cellVolt v z) i) := by
    intro z
    have h2 : (cellFlatVolt ((0 : (Fin d → ℤ) → Vec d) z) : Terminal d n → ℝ) = 0 := by
      funext a; simp [cellFlatVolt, vecDot]
    have h3 : (flatCurrent (θ z • Pi.single i 1) : Terminal d n → ℝ) =
        θ z • flatCurrent (Pi.single i 1) := by
      funext a
      simp only [flatCurrent, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, dotProduct_zero, zero_add, h3, smul_dotProduct, smul_eq_mul, cellSlope_eq_dot]
  rw [Observation.fluxValue, tsum_congr h1, tsum_eq_sum (s := F) fun z hz => by
    rw [hθ z hz, zero_mul, mul_zero], ← Finset.mul_sum, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.2 hU).ne', one_mul]

theorem sum_cellMoment_eq {U : ℝ} (A : (Fin d → ℤ) → CellMap d n)
    (θ : (Fin d → ℤ) → ℝ) (F : Finset (Fin d → ℤ)) (hθ : ∀ z ∉ F, θ z = 0) (i : Fin d)
    (v : Contact d n → ℝ) :
    ∑ z ∈ F, θ z * cellMoment (√U • A z *ᵥ cellVolt v z) i =
      √U * Observation.fluxValue U A (fun z => θ z • Pi.single i 1) 0 v := by
  have h1 : ∀ z, (A z *ᵥ cellVolt v z) ⬝ᵥ cellFlatVolt (θ z • Pi.single i 1) +
      (√U)⁻¹ * (flatCurrent ((0 : (Fin d → ℤ) → Vec d) z) ⬝ᵥ cellVolt v z) =
      θ z * (cellFlatVolt (Pi.single i 1) ⬝ᵥ (A z *ᵥ cellVolt v z)) := by
    intro z
    have h2 : (flatCurrent ((0 : (Fin d → ℤ) → Vec d) z) : Terminal d n → ℝ) = 0 := by
      funext a; simp [flatCurrent, vecDot]
    have h3 : (cellFlatVolt (θ z • Pi.single i 1) : Terminal d n → ℝ) =
        θ z • cellFlatVolt (Pi.single i 1) := by
      funext a
      simp only [cellFlatVolt, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, zero_dotProduct, mul_zero, add_zero, h3, dotProduct_comm, smul_dotProduct,
      smul_eq_mul]
  rw [Observation.fluxValue, tsum_congr h1, tsum_eq_sum (s := F) fun z hz => by
    rw [hθ z hz, zero_mul], Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [cellMoment_smul_eq]
  ring

end HDHC.IsotropicT1
