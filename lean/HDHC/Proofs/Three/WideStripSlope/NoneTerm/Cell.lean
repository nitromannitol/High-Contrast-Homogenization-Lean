module

public import HDHC.Proofs.Three.WideStripSlope.Pairs

/-!
# The price of the first term on one cell

Helper of `WideStripSlope.Stmt`. The pair `(φ(z) ∇ξ(z) · x, face(σ ∇ξ))` on the cell `z` vanishes
far from the faces, and near them it is bounded by `|∇ξ|² ≤ C / w²` times the potential at the
center and the squared columns of `σ` on the faces.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff
open HDHC.X6 (nearCells)
open HDHC.X7 (centeredPrice_zero)
open HDHC.X7.Slope (abs_sub_le_half_of_square vecNormSq_mulVec_le vecNormSq_nonneg'
  columnSq faceSq continuous_mulVec_grad)

namespace HDHC.H8

variable {d n : ℕ}

/-- Outside the cells near the faces the pair of the first term vanishes. -/
theorem pair_far {z₀ z : Fin d → ℤ} {L : ℕ} {w : ℝ} {M : ℕ → ℝ} {ξ : Vec d → ℝ}
    (hξ : IsWideStrip z₀ L w M ξ) (hw : 0 ≤ w) (hz : z ∈ cubeCells z₀ L)
    (hz' : z ∉ nearCells z₀ L (6 * w + 1)) (φ : ℝ) (σ : Vec d → Mat d) :
    (fun a : Terminal d n => φ * cellFlatVolt (vecGrad ξ (intVec z)) a) = 0 ∧
      (fun a : Terminal d n => faceFlux (fun y => σ y *ᵥ vecGrad ξ y) z a) = 0 := by
  have h0 : vecGrad ξ (intVec z) = 0 :=
    vecGrad_eq_zero_far hξ hw hz hz' (fun i => by simp [intVec])
  constructor
  · funext a
    rw [h0]
    simp [cellFlatVolt, vecDot]
  · funext a
    have h3 : ∫ t in closedCell d,
        vecDot (σ (intVec z + squarePoint a t) *ᵥ vecGrad ξ (intVec z + squarePoint a t))
          a.normal = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      rw [vecGrad_eq_zero_far hξ hw hz hz' (abs_sub_le_half_of_square z a ht), mulVec_zero]
      simp [vecDot]
    rw [faceFlux, h3, mul_zero]
    rfl

/-- The squared norms of the pair of the first term on a cell. -/
theorem pair_near (hd : 1 ≤ d) {z₀ : Fin d → ℤ} {L : ℕ} {w : ℝ} {M : ℕ → ℝ} {ξ : Vec d → ℝ}
    (hξ : IsWideStrip z₀ L w M ξ) (hw : 0 < w) {U κ : ℝ} (hU : 0 < U) (hUw : U ≤ w ^ 2)
    (hκ : κ = ((d : ℝ) * (|M 1| * d)) ^ 2) (z : Fin d → ℤ) (φ : ℝ) {σ : Vec d → Mat d}
    (hσ : ∀ i j, ContDiff ℝ ∞ fun y => σ y i j) :
    ENNReal.ofReal ((|φ| * √(vecNormSq (vecGrad ξ (intVec z)))) ^ 2 +
        currentNormSq (fun a : Terminal d n => faceFlux (fun y => σ y *ᵥ vecGrad ξ y) z a)) ≤
      ENNReal.ofReal κ *
        (ENNReal.ofReal U⁻¹ * ENNReal.ofReal (φ ^ 2) + faceSq n U σ z) := by
  have hκ0 : 0 ≤ κ := hκ ▸ sq_nonneg _
  have hgrad : ∀ y, vecNormSq (vecGrad ξ y) ≤ κ / w ^ 2 := by
    intro y
    refine (vecNormSq_vecGrad_le hd hw hξ y).trans_eq ?_
    rw [hκ, ← div_pow]
    ring
  have hUw' : κ * U / w ^ 2 ≤ κ := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hUw hκ0
  have hbsq : ENNReal.ofReal ((|φ| * √(vecNormSq (vecGrad ξ (intVec z)))) ^ 2) ≤
      ENNReal.ofReal (κ * U / w ^ 2) * (ENNReal.ofReal U⁻¹ * ENNReal.ofReal (φ ^ 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow, sq_abs, Real.sq_sqrt (vecNormSq_nonneg' _)]
    refine (mul_le_mul_of_nonneg_left (hgrad (intVec z)) (sq_nonneg _)).trans_eq ?_
    field_simp
  have hcn : ENNReal.ofReal (currentNormSq
      (fun a : Terminal d n => faceFlux (fun y => σ y *ᵥ vecGrad ξ y) z a)) ≤
        ENNReal.ofReal (κ * U / w ^ 2) * faceSq n U σ z := by
    refine (TrialLoad.currentNormSq_faceFlux_le
      (continuous_mulVec_grad hξ.contDiff hσ) z).trans ?_
    rw [faceSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    rw [columnSq, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set y := intVec z + squarePoint a t
    refine (vecNormSq_mulVec_le _ _).trans ?_
    have h3 : 0 ≤ ∑ j, vecNormSq (σ y *ᵥ Pi.single j 1) :=
      Finset.sum_nonneg fun j _ => vecNormSq_nonneg' _
    refine (mul_le_mul_of_nonneg_right (hgrad y) h3).trans_eq ?_
    field_simp
  refine ENNReal.ofReal_add_le.trans ?_
  rw [mul_add]
  exact add_le_add (hbsq.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hUw') _))
    (hcn.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hUw') _))

/-- The price of the pair of the first term on one cell of the cube. -/
theorem price_first (hd : 1 ≤ d) {z₀ z : Fin d → ℤ} {L : ℕ} {w : ℝ} {M : ℕ → ℝ} {ξ : Vec d → ℝ}
    (hξ : IsWideStrip z₀ L w M ξ) (hw : 0 < w) {U κ H k : ℝ} (hU : 1 ≤ U) (hUw : U ≤ w ^ 2)
    (hκ : κ = ((d : ℝ) * (|M 1| * d)) ^ 2) (hH : 1 ≤ H) (hk : 0 ≤ k)
    (hz : z ∈ cubeCells z₀ L) (A : CellMap d n)
    (hprice : ∀ (ℓ r : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
      centeredPrice U A ℓ r ≤ k * H ^ k * (b ^ 2 + currentNormSq r))
    (φ : ℝ) {σ : Vec d → Mat d} (hσ : ∀ i j, ContDiff ℝ ∞ fun y => σ y i j) :
    ENNReal.ofReal (centeredPrice U A (fun a => φ * cellFlatVolt (vecGrad ξ (intVec z)) a)
        (fun a => faceFlux (fun y => σ y *ᵥ vecGrad ξ y) z a)) ≤
      if z ∈ nearCells z₀ L (6 * w + 1) then ENNReal.ofReal (k * κ) *
        (ENNReal.ofReal (H ^ k) *
          (ENNReal.ofReal U⁻¹ * ENNReal.ofReal (φ ^ 2) + faceSq n U σ z)) else 0 := by
  have : NeZero d := ⟨by omega⟩
  split_ifs with hnear
  swap
  · obtain ⟨h1, h2⟩ := pair_far (n := n) hξ hw.le hz hnear φ σ
    rw [h1, h2, centeredPrice_zero, ENNReal.ofReal_zero]
  · have h1 := hprice (fun a => φ * cellFlatVolt (vecGrad ξ (intVec z)) a)
      (fun a => faceFlux (fun y => σ y *ᵥ vecGrad ξ y) z a)
      (|φ| * √(vecNormSq (vecGrad ξ (intVec z)))) (by positivity)
      (X7.Slope.hasLipBound_cellFlatVolt _ _)
    have h2 := pair_near (n := n) hd hξ hw (by linarith) hUw hκ z φ hσ
    have hk0 : 0 ≤ k * H ^ k := mul_nonneg hk (Real.rpow_nonneg (by linarith) _)
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul hk0]
    refine (mul_le_mul_right h2 _).trans_eq ?_
    rw [ENNReal.ofReal_mul hk, ENNReal.ofReal_mul hk]
    ring

end HDHC.H8
