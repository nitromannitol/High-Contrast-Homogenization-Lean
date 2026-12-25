module

public import HDHC.Proofs.Walk.MassVariance.Setting

/-!
# Higher moments of the mass average

Helpers for node (6.4): the mass has all moments, and so has the mass average; only the second and
the fourth are needed for the integrability of the pairing. -/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.W8

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

theorem integrable_mass_sq (hK : 1 ≤ K) (hE : E.IsEnvironment s K U) (y : Contact d n) :
    Integrable (fun x => E.mass x y ^ 2) E.law := by
  have hM := isMeasurableEnv hE
  set c1 : ℝ := max s.c 1 with hc1
  have hc11 : 1 ≤ c1 := le_max_right _ _
  obtain ⟨cm, hcm⟩ := lintegral_wsum_rpow d s.k s (q := c1 * 2) (by linarith)
  refine ⟨((hM.mass y).pow_const 2).aestronglyMeasurable, ?_⟩
  change ∫⁻ x, ‖E.mass x y ^ 2‖ₑ ∂E.law < ∞
  have h1 : ∀ᵐ x ∂E.law, ‖E.mass x y ^ 2‖ₑ ≤
      ENNReal.ofReal (c1 ^ 2) * ENNReal.ofReal (wsum E s.k x y.1) ^ (c1 * 2) := by
    filter_upwards [hE.isNetworkField, hE.isSpeedMass] with x a1 a2
    have hSM := isSpeedMass_mono a2 (le_max_left s.c 1) (by positivity) a1.one_le_H
    have h0 : ∀ w, 0 ≤ E.mass x w := fun w =>
      (contactArea_pos d n).le.trans (hSM.area_le w)
    have hh : 1 ≤ wsum E s.k x y.1 := one_le_wsum a1.one_le_H _ _
    have h2 : E.mass x y ≤ c1 * wsum E s.k x y.1 ^ c1 := by
      refine le_trans ?_ (hSM.mass_le y.1 _ (weightBound_wsum a1.one_le_H _ _))
      exact Finset.single_le_sum (f := fun f => E.mass x (y.1, f)) (fun _ _ => h0 _)
        (Finset.mem_univ y.2)
    rw [Real.enorm_eq_ofReal (sq_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (by linarith) (by linarith),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (h0 y) h2 2).trans (le_of_eq ?_))
    rw [mul_pow, Real.rpow_mul (by linarith), Real.rpow_two]
  refine lt_of_le_of_lt (lintegral_mono_ae h1) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_of_le_of_lt (hcm n S E K U hK hE y.1) ENNReal.ofReal_lt_top)

theorem memLp_four_of_lintegral {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {h : Ω → ℝ}
    (hm : Measurable h) (hfin : ∫⁻ x, ‖h x‖ₑ ^ (4 : ℝ) ∂Q < ∞) : MemLp h 4 Q :=
  memLp_iff.2 ((eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num)
    (by norm_num) hm.aestronglyMeasurable).2 (by simpa using hfin))

theorem memLp_four_faceSum_mass (hK : 1 ≤ K) (hE : E.IsEnvironment s K U) (z : Fin d → ℤ) :
    MemLp (fun x => faceSum z fun y => E.mass x y) 4 E.law := by
  have hM := isMeasurableEnv hE
  set c1 : ℝ := max s.c 1 with hc1
  have hc11 : 1 ≤ c1 := le_max_right _ _
  obtain ⟨cm, hcm⟩ := lintegral_wsum_rpow d s.k s (q := c1 * 4) (by linarith)
  refine memLp_four_of_lintegral (Finset.measurable_sum _ fun _ _ => hM.mass _) ?_
  have h1 : ∀ᵐ x ∂E.law, ‖faceSum z fun y => E.mass x y‖ₑ ^ (4 : ℝ) ≤
      ENNReal.ofReal c1 ^ (4 : ℝ) * ENNReal.ofReal (wsum E s.k x z) ^ (c1 * 4) := by
    filter_upwards [hE.isNetworkField, hE.isSpeedMass] with x a1 a2
    have hSM := isSpeedMass_mono a2 (le_max_left s.c 1) (by positivity) a1.one_le_H
    have hh : 1 ≤ wsum E s.k x z := one_le_wsum a1.one_le_H _ _
    have h2 : (faceSum z fun y => E.mass x y) ≤ c1 * wsum E s.k x z ^ c1 :=
      hSM.mass_le z _ (weightBound_wsum a1.one_le_H _ _)
    have h3 : 0 ≤ faceSum z fun y => E.mass x y := Finset.sum_nonneg fun _ _ =>
      (contactArea_pos d n).le.trans (hSM.area_le _)
    rw [Real.enorm_eq_ofReal h3, ENNReal.rpow_mul,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) (by linarith),
      ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal h2
  refine lt_of_le_of_lt (lintegral_mono_ae h1) ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    ENNReal.ofReal_ne_top)]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    ENNReal.ofReal_ne_top) (lt_of_le_of_lt (hcm n S E K U hK hE z) ENNReal.ofReal_lt_top)

/-- The mass average on one cell has a fourth moment if the weighted squares of the corrector on
the cell `0` have one. -/
theorem memLp_four_faceSum_corr (hK : 1 ≤ K) (hE : E.IsEnvironment s K U) {p : Vec d} {t : ℝ}
    (hφm : ∀ y, Measurable fun x => E.corr p t x y)
    (hφs : IsStationaryFun E.law (E.corr p t))
    (hmom : lqNorm 4 (fun x => ENNReal.ofReal
      (faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2)) E.law < ∞) (z : Fin d → ℤ) :
    MemLp (fun x => faceSum z fun y => E.mass x y * E.corr p t x y) 4 E.law := by
  have hM := isMeasurableEnv hE
  have hm0 : ∀ᵐ x ∂E.law, ∀ y, 0 ≤ E.mass x y := by
    filter_upwards [hE.isSpeedMass] with x hx y
    exact (contactArea_pos d n).le.trans (hx.area_le y)
  have haL := memLp_four_faceSum_mass hK hE z
  have hbL : MemLp (fun x => faceSum z fun y => E.mass x y * E.corr p t x y ^ 2) 4 E.law := by
    set b0 : Sample d S → ℝ := fun x => faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2
      with hb0
    have hb0m : Measurable b0 := Finset.measurable_sum _ fun _ _ =>
      (hM.mass _).mul ((hφm _).pow_const 2)
    have h0L : MemLp b0 4 E.law := by
      refine memLp_four_of_lintegral hb0m ?_
      have h3 : ∫⁻ x, ENNReal.ofReal (b0 x) ^ (4 : ℝ) ∂E.law < ∞ := by
        by_contra h
        rw [not_lt, top_le_iff] at h
        have h2 : lqNorm 4 (fun x => ENNReal.ofReal (b0 x)) E.law < ∞ := hmom
        rw [lqNorm, h, ENNReal.top_rpow_of_pos (by norm_num)] at h2
        exact lt_irrefl _ h2
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) h3
      filter_upwards [hm0] with x h0
      rw [Real.enorm_eq_ofReal (show 0 ≤ b0 x from Finset.sum_nonneg fun _ _ =>
        mul_nonneg (h0 _) (sq_nonneg _))]
    exact (h0L.comp_measurePreserving (WalkW7.measurePreserving_shift hE z)).ae_eq
      (faceSum_shift hE hφs z 2)
  refine MemLp.mono (haL.add hbL) (Finset.measurable_sum _ fun _ _ =>
    (hM.mass _).mul (hφm _)).aestronglyMeasurable ?_
  filter_upwards [hm0] with x h0
  have h1 : 0 ≤ faceSum z fun y => E.mass x y := Finset.sum_nonneg fun _ _ => h0 _
  have h2 : 0 ≤ faceSum z fun y => E.mass x y * E.corr p t x y ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (h0 _) (sq_nonneg _)
  rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (add_nonneg h1 h2)]
  change |∑ s : FacePlace d n, E.mass x (z, s) * E.corr p t x (z, s)| ≤
    (∑ s : FacePlace d n, E.mass x (z, s)) +
      ∑ s : FacePlace d n, E.mass x (z, s) * E.corr p t x (z, s) ^ 2
  rw [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [abs_mul, abs_of_nonneg (h0 _)]
  have h3 : |E.corr p t x (z, s)| ≤ 1 + E.corr p t x (z, s) ^ 2 := by
    nlinarith [sq_abs (E.corr p t x (z, s)), sq_nonneg (|E.corr p t x (z, s)| - 1),
      abs_nonneg (E.corr p t x (z, s))]
  refine (mul_le_mul_of_nonneg_left h3 (h0 _)).trans (le_of_eq (by ring))

theorem integrable_pow_four_of_memLp {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {F : Ω → ℝ} (hF : MemLp F 4 Q) : Integrable (fun x => F x ^ 4) Q := by
  refine (hF.integrable_norm_pow (p := 4) (by norm_num)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  change ‖F x‖ ^ 4 = F x ^ 4
  rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]

end HDHC.W8
