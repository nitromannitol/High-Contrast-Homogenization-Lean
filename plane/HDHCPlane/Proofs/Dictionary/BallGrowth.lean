import HDHCPlane.Proofs.Dictionary.EnergyNormEq
import HCPoly.Analytic.ClassHonesty

/-!
# Growth on balls and on ellipses

Target `HDHC.Plane.BallGrowth.Stmt`: the ellipse `E_r` lies in the ball `B_{Lr}`, and the ratio of
the two areas is bounded.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace HDHC.Plane

noncomputable section

theorem BallGrowth.proof : BallGrowth.Stmt := by
  intro s hs f hf hlim
  have hsymm : symmPart s = s := P1.symmPart_eq_of_posDef hs
  have hs' : (symmPart s).PosDef := by rwa [hsymm]
  set c := opNorm s⁻¹ * Homogenization.HighContrast.specBound s with hc
  have hc0 : 0 ≤ c := mul_nonneg (norm_nonneg _) (Homogenization.HighContrast.specBound_nonneg _)
  set L := √(c + 1) with hL
  have hL0 : 0 < L := Real.sqrt_pos.2 (by linarith)
  have hL2 : L ^ 2 = c + 1 := Real.sq_sqrt (by linarith)
  set B : ℝ → Set (Vec 2) := Homogenization.HighContrast.euclideanBall 2 with hB
  set n : ℝ → ℝ := fun R => √(volumeAverage (B R) fun x => f x ^ 2) with hn
  -- The hypothesis, in real numbers.
  have hBbdd : ∀ R : ℝ, 0 < R → Bornology.IsBounded (B R) := fun R hR =>
    Homogenization.HighContrast.isBounded_euclideanBall 2 hR
  have hBint : ∀ R : ℝ, 0 < R → Integrable (fun x => f x ^ 2) (volume.restrict (B R)) := by
    intro R hR
    have h := (hf _ (hBbdd R hR).isCompact_closure).mono_measure
      (Measure.restrict_mono_set volume (subset_closure (s := B R)))
    exact h.integrable_sq
  have hBvol : ∀ R : ℝ, 0 < R → volume (B R) ≠ 0 ∧ volume (B R) ≠ ⊤ := by
    intro R hR
    refine ⟨(lt_of_lt_of_le ?_ (P1.sq_le_volume_euclideanBall hR)).ne',
      (hBbdd R hR).measure_lt_top.ne⟩
    exact ENNReal.ofReal_pos.2 (pow_pos hR 2)
  have hnorm : ∀ R : ℝ, 0 < R →
      Homogenization.HighContrast.normalizedL2Norm (B R) f = ENNReal.ofReal (n R) := fun R hR =>
    P1.eVolumeAverage_rpow_eq (hBvol R hR).1 (hBvol R hR).2 (hBint R hR)
      (Eventually.of_forall fun x => sq_nonneg (f x))
  have hreal : Tendsto (fun R : ℝ => R ^ (-(5 / 4) : ℝ) * n R) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    rw [ENNReal.toReal_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have e : (-(1 + 1 / 4) : ℝ) = -(5 / 4) := by norm_num
    rw [Function.comp_apply, hnorm R hR, ENNReal.toReal_mul, e,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _),
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hcomp := (hreal.comp (tendsto_id.const_mul_atTop hL0)).const_mul
    (2 * L * L ^ (5 / 4 : ℝ))
  rw [mul_zero] at hcomp
  refine squeeze_zero' ?_ ?_ hcomp
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact mul_nonneg (Real.rpow_nonneg hr.le _) (Real.sqrt_nonneg _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hR : 0 < L * r := mul_pos hL0 hr
  have hsub : ellipse (shape s) 0 r ⊆ B (L * r) := by
    intro x hx
    have hx' : x ∈ Homogenization.HighContrast.ellipsoid s r := by
      have h := (EllipsoidClosed.proof s r hs' hr).1
      rw [hsymm] at h
      exact h hx
    have h := Homogenization.HighContrast.vecNormSq_le_of_mem_ellipsoid (abar := s)
      (show (Homogenization.symmPart s).PosDef from hs') hx'
    have e : Homogenization.HighContrast.specBound (Homogenization.symmPart s)⁻¹ * r ^ 2 *
        Homogenization.HighContrast.specBound (Homogenization.symmPart s) = c * r ^ 2 := by
      change Homogenization.HighContrast.specBound (symmPart s)⁻¹ * r ^ 2 *
        Homogenization.HighContrast.specBound (symmPart s) = c * r ^ 2
      rw [hsymm, specBound_eq_opNorm hs.inv.posSemidef, hc]
      ring
    rw [e] at h
    change Homogenization.vecNormSq (x - 0) < (L * r) ^ 2
    rw [sub_zero, mul_pow, hL2]
    exact h.trans_lt (mul_lt_mul_of_pos_right (lt_add_one c) (pow_pos hr 2))
  have hEvol : r ^ 2 ≤ (volume (ellipse (shape s) 0 r)).toReal := by
    have h := P1.sq_le_volume_ellipse hs' hr
    rwa [hsymm] at h
  have hBle : (volume (B (L * r))).toReal ≤ 4 * (L * r) ^ 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (P1.volume_euclideanBall_le hR)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hVpos : 0 < (volume (B (L * r))).toReal :=
    ENNReal.toReal_pos (hBvol _ hR).1 (hBvol _ hR).2
  have hint : ∫ x in ellipse (shape s) 0 r, f x ^ 2 ≤ ∫ x in B (L * r), f x ^ 2 :=
    setIntegral_mono_set (hBint _ hR) (Eventually.of_forall fun x => sq_nonneg (f x))
      hsub.eventuallyLE
  have hint0 : 0 ≤ ∫ x in B (L * r), f x ^ 2 := integral_nonneg fun x => sq_nonneg (f x)
  have hkey : l2Norm (ellipse (shape s) 0 r) f ≤ 2 * L * n (L * r) := by
    have h2 : 2 * L * n (L * r) =
        √((2 * L) ^ 2 * volumeAverage (B (L * r)) fun x => f x ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [h2]
    refine Real.sqrt_le_sqrt ?_
    unfold volumeAverage
    calc (volume (ellipse (shape s) 0 r)).toReal⁻¹ * ∫ x in ellipse (shape s) 0 r, f x ^ 2
        ≤ (r ^ 2)⁻¹ * ∫ x in B (L * r), f x ^ 2 :=
          mul_le_mul (inv_anti₀ (pow_pos hr 2) hEvol) hint
            (integral_nonneg fun x => sq_nonneg (f x)) (by positivity)
      _ ≤ (2 * L) ^ 2 * ((volume (B (L * r))).toReal⁻¹ * ∫ x in B (L * r), f x ^ 2) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hint0
          rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos hr 2) hVpos, one_mul]
          exact hBle.trans (le_of_eq (by ring))
  have hpow : r ^ (-(5 / 4) : ℝ) = L ^ (5 / 4 : ℝ) * (L * r) ^ (-(5 / 4) : ℝ) := by
    rw [Real.mul_rpow hL0.le hr.le, ← mul_assoc, ← Real.rpow_add hL0]
    norm_num
  calc r ^ (-(5 / 4) : ℝ) * l2Norm (ellipse (shape s) 0 r) f
      ≤ r ^ (-(5 / 4) : ℝ) * (2 * L * n (L * r)) :=
        mul_le_mul_of_nonneg_left hkey (Real.rpow_nonneg hr.le _)
    _ = 2 * L * L ^ (5 / 4 : ℝ) * ((L * r) ^ (-(5 / 4) : ℝ) * n (L * r)) := by
        rw [hpow]; ring

end

end HDHC.Plane
