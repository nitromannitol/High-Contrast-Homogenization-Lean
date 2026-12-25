module

public import HDHC.Proofs.Compact.EllipsoidCells
public import HDHC.Proofs.Three.LongRecord.Inputs
public import HDHC.Proofs.Three.UnitTestSize.Moments

/-!
# Moments of the three sums over the starts

Helpers for `UnitTestSize.Stmt`: the moment `q` of the mass of the near cells, of the exit
probabilities of the middle starts and of the weighted mass of the far cells.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H7

open W8 CompactK10

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- The exit probabilities of the starts in the cells of `Q`, with the mass. -/
noncomputable def exitSum (E : WalkEnv d n S) (t : ℝ) (M : Mat d) (Q : Finset (Fin d → ℤ))
    (x : Sample d S) : ℝ≥0∞ :=
  ∑ w ∈ Q, ∑ u : FacePlace d n, ENNReal.ofReal (E.mass x (w, u)) *
    (E.transpose.walk t x).prob (w, u) (exitSet M (w, u))

/-- The mass of the cells with the weights of the far starts. -/
noncomputable def farSum (E : WalkEnv d n S) (z₀ : Fin d → ℤ) (x : Sample d S) : ℝ≥0∞ :=
  ∑' w, farCellWeight z₀ w * ENNReal.ofReal (faceSum w (E.mass x))

theorem measurable_exitSum {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}
    (hE : E.IsEnvironment s K U) (hG : E.transpose.IsEnvironment s K U) (t : ℝ) (M : Mat d)
    (Q : Finset (Fin d → ℤ)) : Measurable (exitSum E t M Q) :=
  Finset.measurable_sum _ fun w _ => Finset.measurable_sum _ fun u _ =>
    (hE.measurable_mass (w, u)).ennreal_ofReal.mul (measurable_prob hG t _ _)

theorem measurable_farSum {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}
    (hE : E.IsEnvironment s K U) (z₀ : Fin d → ℤ) : Measurable (farSum E z₀) :=
  Measurable.tsum fun w => (measurable_ofReal_faceSum_mass hE w).const_mul _

/-- The number of cells of the near starts. -/
theorem card_cellsIn_le (hd : 1 ≤ d) {A : Mat d} {r rt τ : ℝ} (h : Frame A r rt)
    (hrad : HasRadiusGE (r • A) 1) (hτ : 1 ≤ τ) (x₀ : Vec d) :
    ((cellsIn x₀ ((4 * τ * rt) • A)).card : ℝ) ≤
      (4 * ((d : ℝ) + 1)) ^ d * τ ^ d * (rt ^ d * A.det) * ballVol d := by
  set N := cellsIn x₀ ((4 * τ * rt) • A) with hN
  have hr0 := h.r_pos
  have hrt0 := h.rt_pos
  have hdetA : 0 < A.det := h.posDef.det_pos
  have hdet : (r • A).det = r ^ d * A.det := by rw [det_smul, Fintype.card_fin]
  have hbv := ballVol_nonneg d
  have ha0 : 0 < 4 * τ * rt / r := by
    have : 0 < τ := by linarith
    positivity
  have h1 := tsum_cells_le (x₀ := x₀) (L := r • A) (h.posDef.smul hr0) hrad ha0
    (N : Set (Fin d → ℤ)) fun z hz => by
      have h2 : (4 * τ * rt / r) • r • A = (4 * τ * rt) • A := by
        rw [smul_smul, div_mul_cancel₀ _ hr0.ne']
      rw [h2]
      exact mem_cellsIn.1 hz
  have h3 : ∑' _z : (N : Set (Fin d → ℤ)), (1 : ℝ≥0∞) = (N.card : ℝ≥0∞) := by
    rw [Finset.tsum_subtype' N fun _ => (1 : ℝ≥0∞)]
    simp
  have hball : volume (eucBall d) = ENNReal.ofReal (ballVol d) :=
    (ENNReal.ofReal_toReal volume_ball_ne_top).symm
  have h4 : volume (ellipsoid x₀ (r • A)) =
      ENNReal.ofReal ((r ^ d * A.det) * ballVol d) := by
    rw [volume_ellipsoid, hdet, abs_of_nonneg (by positivity), hball,
      ← ENNReal.ofReal_mul (by positivity)]
  rw [h3, h4, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast] at h1
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have h6 : 4 * τ * rt / r + d ≤ 4 * ((d : ℝ) + 1) * τ * rt / r := by
    have h7 : 1 ≤ τ * rt / r := by
      rw [le_div_iff₀ hr0, one_mul]
      exact h.le_rt.trans (le_mul_of_one_le_left hrt0.le hτ)
    have h8 : (d : ℝ) ≤ 4 * d * (τ * rt / r) := by
      have h9 : (d : ℝ) ≤ 4 * d := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      exact h9.trans (le_mul_of_one_le_right (by positivity) h7)
    have e1 : 4 * ((d : ℝ) + 1) * τ * rt / r = 4 * τ * rt / r + 4 * d * (τ * rt / r) := by
      ring
    linarith
  refine h5.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h6 d)
    (by positivity)).trans_eq ?_)
  rw [div_pow, mul_pow, mul_pow]
  field_simp

theorem lqNorm_sum_faceSum_le {E : WalkEnv d n S} {s : WalkConst} {K U q F : ℝ}
    (hE : E.IsEnvironment s K U) (hq : 1 ≤ q) (A : Finset (Fin d → ℤ))
    (hF : ∀ w, lqNorm q (fun x => ENNReal.ofReal (faceSum w (E.mass x))) E.law ≤
      ENNReal.ofReal F) :
    lqNorm q (fun x => ∑ w ∈ A, ENNReal.ofReal (faceSum w (E.mass x))) E.law ≤
      ENNReal.ofReal (A.card * F) := by
  refine (lqNorm_finset_sum_le hq A fun w _ =>
    (measurable_ofReal_faceSum_mass hE w).aemeasurable).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun w _ => hF w).trans_eq ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

theorem lqNorm_farSum_le {E : WalkEnv d n S} {s : WalkConst} {K U q F : ℝ}
    (hE : E.IsEnvironment s K U) (hq : 1 ≤ q) (z₀ : Fin d → ℤ)
    (hF : ∀ w, lqNorm q (fun x => ENNReal.ofReal (faceSum w (E.mass x))) E.law ≤
      ENNReal.ofReal F) :
    lqNorm q (farSum E z₀) E.law ≤ ENNReal.ofReal ((latticeSum d).toReal * F) := by
  have hq0 : 0 < q := by linarith
  have hfm := measurable_ofReal_faceSum_mass hE
  refine (lqNorm_tsum_le hq fun w => ((hfm w).const_mul _).aemeasurable).trans ?_
  have h1 : ∀ w, lqNorm q (fun x => farCellWeight z₀ w *
      ENNReal.ofReal (faceSum w (E.mass x))) E.law ≤ farCellWeight z₀ w * ENNReal.ofReal F :=
    fun w => by
      rw [lqNorm_const_mul hq0 (ne_top_of_le_ne_top (latticeSum_ne_top d)
        ((ENNReal.le_tsum w).trans (tsum_farCellWeight_le z₀)))]
      exact mul_le_mul' le_rfl (hF w)
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_right, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (latticeSum_ne_top d)]
  exact mul_le_mul' (tsum_farCellWeight_le z₀) le_rfl

/-- The interpolation of the two moments of a number of cells. -/
theorem rpow_moment_le {K T N q c c' w₀ : ℝ} (hK : 1 ≤ K) (hT : 0 < T) (hN : 0 ≤ N)
    (hq : 1 ≤ q) (hc' : 0 ≤ c') :
    (N * ((2 * K) ^ c * T ^ (-w₀))) ^ (1 / (2 * q)) *
        (N * (2 * K) ^ c') ^ ((2 * q - 1) / (2 * q)) ≤
      N * ((2 * K) ^ (c / (2 * q) + c') * T ^ (-w₀ / (2 * q))) := by
  have hq0 : 0 < q := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K : (0 : ℝ) < 2 * K := by linarith
  have hs1 : 0 ≤ 1 / (2 * q) := by positivity
  have hs2 : 0 ≤ (2 * q - 1) / (2 * q) := div_nonneg (by linarith) (by positivity)
  have hs : 1 / (2 * q) + (2 * q - 1) / (2 * q) = 1 := by
    field_simp
    ring
  have e1 : (N * ((2 * K) ^ c * T ^ (-w₀))) ^ (1 / (2 * q)) =
      N ^ (1 / (2 * q)) * ((2 * K) ^ (c / (2 * q)) * T ^ (-w₀ / (2 * q))) := by
    rw [Real.mul_rpow hN (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul h2K.le, ← Real.rpow_mul hT.le]
    congr 2
    · rw [mul_one_div]
    · rw [mul_one_div]
  have e2 : (N * (2 * K) ^ c') ^ ((2 * q - 1) / (2 * q)) ≤
      N ^ ((2 * q - 1) / (2 * q)) * (2 * K) ^ c' := by
    rw [Real.mul_rpow hN (by positivity), ← Real.rpow_mul h2K.le]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2K1 ?_)
      (Real.rpow_nonneg hN _)
    refine mul_le_of_le_one_right hc' ?_
    rw [div_le_one (by positivity)]
    linarith
  have e3 : N ^ (1 / (2 * q)) * N ^ ((2 * q - 1) / (2 * q)) = N := by
    rw [← Real.rpow_add_of_nonneg hN hs1 hs2, hs, Real.rpow_one]
  rw [e1]
  refine (mul_le_mul_of_nonneg_left e2 (by positivity)).trans (le_of_eq ?_)
  rw [Real.rpow_add h2K]
  linear_combination ((2 * K) ^ (c / (2 * q)) * T ^ (-w₀ / (2 * q)) * (2 * K) ^ c') * e3

/-- The moment of the exit probabilities, from their first moment in the cell `0` and the high
moment of the mass. -/
theorem lqNorm_exitSum_le (hd : 1 ≤ d) {E : WalkEnv d n S} {s : WalkConst}
    {K U q t T c c' w₀ : ℝ} (hE : E.IsEnvironment s K U)
    (hG : E.transpose.IsEnvironment s K U) (ht : 0 < t) (hq : 1 ≤ q) (hK : 1 ≤ K) (hT : 0 < T)
    (hc' : 0 ≤ c') (M : Mat d) (Q : Finset (Fin d → ℤ))
    (h0 : ∑ u : FacePlace d n, ∫⁻ x, ENNReal.ofReal (E.mass x (0, u)) *
        (E.transpose.walk t x).prob (0, u) (exitSet M (0, u)) ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ c * T ^ (-w₀)))
    (hF : ∀ w, lqNorm (2 * q - 1) (fun x => ENNReal.ofReal (faceSum w (E.mass x))) E.law ≤
      ENNReal.ofReal ((2 * K) ^ c')) :
    lqNorm q (exitSum E t M Q) E.law ≤
      ENNReal.ofReal (Q.card * ((2 * K) ^ (c / (2 * q) + c') * T ^ (-w₀ / (2 * q)))) := by
  classical
  have hq0 : 0 < q := by linarith
  have h2K : (0 : ℝ) < 2 * K := by linarith
  have hadm : ∀ᵐ x ∂E.law, (E.transpose.walk t x).IsAdmissible :=
    LongRecord.ae_isAdmissible hd hG ht
  have hle : ∀ᵐ x ∂E.law,
      exitSum E t M Q x ≤ ∑ w ∈ Q, ENNReal.ofReal (faceSum w (E.mass x)) := by
    filter_upwards [hadm, ae_goodSample hE] with x hx hg
    refine Finset.sum_le_sum fun w _ => ?_
    rw [faceSum, ENNReal.ofReal_sum_of_nonneg fun _ _ => hg.mass_nonneg _]
    refine Finset.sum_le_sum fun u _ => mul_le_of_le_one_right zero_le ?_
    rw [← KilledWalk.tsum_pathWeight hx (w, u)]
    refine ENNReal.tsum_le_tsum fun l => mul_le_of_le_one_right zero_le ?_
    change (if l ∈ exitSet M (w, u) then (1 : ℝ≥0∞) else 0) ≤ 1
    split_ifs
    exacts [le_rfl, zero_le]
  have hα : ∫⁻ x, exitSum E t M Q x ∂E.law ≤
      ENNReal.ofReal (Q.card * ((2 * K) ^ c * T ^ (-w₀))) := by
    have h1 : ∫⁻ x, exitSum E t M Q x ∂E.law = ∑ w ∈ Q, ∫⁻ x, ∑ u : FacePlace d n,
        ENNReal.ofReal (E.mass x (w, u)) *
          (E.transpose.walk t x).prob (w, u) (exitSet M (w, u)) ∂E.law :=
      lintegral_finsetSum _ fun w _ => Finset.measurable_sum _ fun u _ =>
        (hE.measurable_mass (w, u)).ennreal_ofReal.mul (measurable_prob hG t _ _)
    rw [h1]
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal ((2 * K) ^ c * T ^ (-w₀)))
      fun w _ => (lintegral_exit_cell hG t M w).trans_le h0).trans_eq ?_
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine (lqNorm_le_of_lintegral hq (measurable_exitSum hE hG t M Q).aemeasurable hle hα
    (lqNorm_sum_faceSum_le hE (by linarith) Q hF)).trans ?_
  have hN : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (div_nonneg (by linarith) (by positivity)),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
  exact ENNReal.ofReal_le_ofReal (rpow_moment_le hK hT hN hq hc')

end HDHC.H7
