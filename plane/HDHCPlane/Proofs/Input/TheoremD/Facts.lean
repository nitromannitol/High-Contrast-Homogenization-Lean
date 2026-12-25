import HDHCPlane.Proofs.Dictionary.BallGrowth
import HCPoly.Analytic.ClassPairing

/-!
# Small facts used by the proof of `p:input`

Used by `HDHC.Plane.TheoremD.proof`: the Liouville class of `HCPoly`
lies in `H¹_loc`, a sample maps `L²(E_r)` to `L²(E_r)`, the growth of `e·x + φ_e` gives that of
`φ_e`, and `E_r` lies in a compact set.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace HDHC.Plane

noncomputable section

theorem P1.theoremD_ellipseCompact (s : Mat 2) (r : ℝ) (hs : s.PosDef) :
    ∃ K : Set (Vec 2), IsCompact K ∧ ellipse (shape s) 0 r ⊆ K :=
  ⟨_, (P1.isBounded_ellipse hs r).isCompact_closure, subset_closure⟩

theorem P1.theoremD_boundedMul (a : CoeffSpace 2) (abar : Mat 2) (r : ℝ) (g : Vec 2 → Vec 2)
    (hs : (symmPart abar).PosDef)
    (hg : MemLp g 2 (volume.restrict (ellipse (shape (symmPart abar)) 0 r))) :
    MemLp (fun x => matVecMul (a.field x) (g x)) 2
      (volume.restrict (ellipse (shape (symmPart abar)) 0 r)) :=
  P1.memLp_coeff_mul a (P1.measurableSet_ellipse _ _ _) (P1.isBounded_ellipse hs r) hg

/-- The growth condition makes the function square integrable on compact sets. -/
theorem P1.theoremD_liouvilleL2 (a : CoeffSpace 2) (v : Vec 2 → ℝ) (Dv : Vec 2 → Vec 2)
    (h : Homogenization.HighContrast.MemLiouvilleClass a.field (1 / 4) v Dv) :
    IsH1Loc Set.univ v Dv := by
  obtain ⟨hloc, -, hgrowth⟩ := h
  have hvm : AEStronglyMeasurable v volume := hloc.1.1
  refine ⟨fun K hK _ => ?_, fun K hK _ => ?_, fun i φ hφ hφc _ => ?_⟩
  · obtain ⟨R, hR, hKR⟩ :=
      Homogenization.HighContrast.exists_euclideanBall_superset_of_isCompact hK
    have h1 := hgrowth.eventually_lt_const (u := 1) zero_lt_one
    obtain ⟨r, hr1, hrR⟩ := (h1.and (eventually_ge_atTop R)).exists
    have hr : 0 < r := hR.trans_le hrR
    set B := Homogenization.HighContrast.euclideanBall 2 r with hB
    have hKB : K ⊆ B := by
      refine hKR.trans fun x hx => ?_
      exact lt_of_lt_of_le (show Homogenization.vecNormSq (x - 0) < R ^ 2 from hx)
        (pow_le_pow_left₀ hR.le hrR 2)
    have hfin : ∫⁻ x in B, ENNReal.ofReal (v x ^ 2) ≠ ⊤ := by
      intro htop
      have h2 : Homogenization.HighContrast.normalizedL2Norm B v = ⊤ := by
        unfold Homogenization.HighContrast.normalizedL2Norm
          Homogenization.HighContrast.eVolumeAverage
        rw [htop, ENNReal.top_div_of_ne_top
          (Homogenization.HighContrast.isBounded_euclideanBall 2 hr).measure_lt_top.ne,
          ENNReal.top_rpow_of_pos (by norm_num)]
      have h3 : ENNReal.ofReal (r ^ (-(1 + 1 / 4) : ℝ)) ≠ 0 := by
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]
        exact Real.rpow_pos_of_pos hr _
      rw [h2, ENNReal.mul_top h3] at hr1
      exact not_top_lt hr1
    have h4 : MemLp v 2 (volume.restrict B) := by
      refine (memLp_two_iff_integrable_sq hvm.restrict).2 ?_
      refine (lintegral_ofReal_ne_top_iff_integrable (hvm.restrict.pow 2)
        (Eventually.of_forall fun x => sq_nonneg _)).1 hfin
    exact h4.mono_measure (Measure.restrict_mono_set _ hKB)
  · have h1 := Homogenization.HighContrast.integrableOn_vecNormSq_isCompact_of_memH1sLoc
      (toHC a).2 hloc.1.2 hloc hK
    refine memLp_pi_iff.2 fun i => ?_
    refine (memLp_two_iff_integrable_sq (hloc.1.2 i).restrict).2 ?_
    refine h1.mono' ((hloc.1.2 i).restrict.pow 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Homogenization.sq_apply_le_vecNormSq (Dv x) i
  · obtain ⟨R, hR, hKR⟩ :=
      Homogenization.HighContrast.exists_euclideanBall_superset_of_isCompact hφc.isCompact
    have h1 := (hloc.2 R hR).1 i φ hφ hφc hKR
    have hb : Homogenization.basisVec i = (Pi.single i 1 : Vec 2) := by
      funext j
      simp [Pi.single_apply]
    rw [hb] at h1
    have h2 : ∀ x, x ∉ Homogenization.HighContrast.euclideanBall 2 R →
        v x * (fderiv ℝ φ x) (Pi.single i 1) = 0 := by
      intro x hx
      have h : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ fun h => hx (hKR h)
      simp [h]
    have h3 : ∀ x, x ∉ Homogenization.HighContrast.euclideanBall 2 R → Dv x i * φ x = 0 := by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hKR h), mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h2,
      setIntegral_eq_integral_of_forall_compl_eq_zero h3] at h1
    rw [Measure.restrict_univ]
    exact h1

/-! ## The growth of the correctors -/

private theorem exists_radius_ellipse {s : Mat 2} (hs : s.PosDef) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r : ℝ, 0 < r → ∀ x ∈ ellipse (shape s) 0 r, ∀ i, ‖x i‖ ≤ L * r := by
  have hsymm : symmPart s = s := P1.symmPart_eq_of_posDef hs
  have hs' : (symmPart s).PosDef := by rwa [hsymm]
  set c := opNorm s⁻¹ * Homogenization.HighContrast.specBound s with hc
  have hc0 : 0 ≤ c := mul_nonneg (norm_nonneg _) (Homogenization.HighContrast.specBound_nonneg _)
  refine ⟨√c, Real.sqrt_nonneg _, fun r hr x hx i => ?_⟩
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
  have h1 : x i ^ 2 ≤ (√c * r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc0]
    exact (Homogenization.sq_apply_le_vecNormSq x i).trans h
  rw [Real.norm_eq_abs]
  exact abs_le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg c) hr.le)

private theorem l2Norm_eq_eLpNorm {U : Set (Vec 2)} {f : Vec 2 → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) :
    l2Norm U f = √((volume U).toReal⁻¹) * (eLpNorm f 2 (volume.restrict U)).toReal := by
  have h : (eLpNorm f 2 (volume.restrict U)).toReal = √(∫ x in U, f x ^ 2) := by
    rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow, one_div]
  rw [h, l2Norm, volumeAverage, Real.sqrt_mul (inv_nonneg.2 ENNReal.toReal_nonneg)]

theorem P1.theoremD_affineGrowth (s : Mat 2) (hs : s.PosDef) (f : Fin 2 → Vec 2 → ℝ) (e : Vec 2)
    (hf : ∀ i, ∀ K : Set (Vec 2), IsCompact K → MemLp (f i) 2 (volume.restrict K))
    (hg : ∀ i, Tendsto (fun r : ℝ => r ^ (-(5 / 4) : ℝ) * l2Norm (ellipse (shape s) 0 r)
      (fun x => vecDot (Pi.single i 1) x + f i x + 0)) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ => r ^ (-(5 / 4) : ℝ) * l2Norm (ellipse (shape s) 0 r)
      (fun x => ∑ i, e i * f i x)) atTop (𝓝 0) := by
  obtain ⟨L, hL0, hL⟩ := exists_radius_ellipse hs
  set g : Fin 2 → Vec 2 → ℝ := fun i x => vecDot (Pi.single i 1) x + f i x + 0 with hgd
  have hxi : ∀ (i : Fin 2) (x : Vec 2), vecDot (Pi.single i 1) x = x i := by
    intro i x
    simp [vecDot, Pi.single_apply]
  have hbound : Tendsto (fun r : ℝ => ∑ i, ‖e i‖ *
      (r ^ (-(5 / 4) : ℝ) * l2Norm (ellipse (shape s) 0 r) (g i) + L * r ^ (-(1 / 4) : ℝ)))
      atTop (𝓝 (∑ i : Fin 2, ‖e i‖ * (0 + L * 0))) :=
    tendsto_finsetSum _ fun i _ =>
      ((hg i).add ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul L)).const_mul
        ‖e i‖
  simp only [mul_zero, add_zero, Finset.sum_const_zero] at hbound
  refine squeeze_zero' ?_ ?_ hbound
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact mul_nonneg (Real.rpow_nonneg hr.le _) (Real.sqrt_nonneg _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  set E := ellipse (shape s) 0 r with hE
  have hEfin : volume E ≠ ⊤ := (P1.isBounded_ellipse hs r).measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hEfin.lt_top⟩
  have hE0 : volume E ≠ 0 :=
    ((P1.isOpen_ellipse _ _ _).measure_pos volume ⟨0, P1.zero_mem_ellipse _ hr⟩).ne'
  have hv : 0 < (volume E).toReal := ENNReal.toReal_pos hE0 hEfin
  obtain ⟨K, hK, hEK⟩ := P1.theoremD_ellipseCompact s r hs
  have hfE : ∀ i, MemLp (f i) 2 (volume.restrict E) := fun i =>
    (hf i K hK).mono_measure (Measure.restrict_mono_set _ hEK)
  have hxm : ∀ i : Fin 2, AEStronglyMeasurable (fun x : Vec 2 => x i) (volume.restrict E) :=
    fun i => (continuous_apply i).aestronglyMeasurable
  have hxb : ∀ i : Fin 2, ∀ᵐ x ∂volume.restrict E, ‖x i‖ ≤ L * r := fun i =>
    (ae_restrict_iff' (P1.measurableSet_ellipse _ _ _)).2
      (Eventually.of_forall fun x hx => hL r hr x hx i)
  have hx2 : ∀ i : Fin 2, MemLp (fun x : Vec 2 => x i) 2 (volume.restrict E) := fun i =>
    MemLp.of_bound (hxm i) (L * r) (hxb i)
  have hg2 : ∀ i, MemLp (g i) 2 (volume.restrict E) := by
    intro i
    have h := (hx2 i).add (hfE i)
    refine h.ae_eq (Eventually.of_forall fun x => ?_)
    simp [hgd, hxi]
  -- The coordinate functions.
  have hxn : ∀ i : Fin 2, l2Norm E (fun x => x i) ≤ L * r := by
    intro i
    have h1 : ∫ x in E, x i ^ 2 ≤ ∫ _x in E, (L * r) ^ 2 := by
      refine integral_mono_ae (hx2 i).integrable_sq (integrable_const _) ?_
      filter_upwards [hxb i] with x hx
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [setIntegral_const, smul_eq_mul, measureReal_def] at h1
    have h2 : volumeAverage E (fun x => x i ^ 2) ≤ (L * r) ^ 2 := by
      rw [volumeAverage, inv_mul_le_iff₀ hv]
      exact h1
    exact (Real.sqrt_le_sqrt h2).trans (Real.sqrt_sq (mul_nonneg hL0 hr.le)).le
  have hsum2 : MemLp (fun x => ∑ i, e i * f i x) 2 (volume.restrict E) :=
    memLp_finsetSum _ fun i _ => (hfE i).const_mul (e i)
  have htri : l2Norm E (fun x => ∑ i, e i * f i x) ≤
      ∑ i, ‖e i‖ * (l2Norm E (g i) + L * r) := by
    have h1 : (eLpNorm (fun x => ∑ i, e i * f i x) 2 (volume.restrict E)).toReal ≤
        ∑ i, ‖e i‖ * ((eLpNorm (g i) 2 (volume.restrict E)).toReal +
          (eLpNorm (fun x : Vec 2 => x i) 2 (volume.restrict E)).toReal) := by
      have h2 : ∀ i, eLpNorm (fun x => e i * f i x) 2 (volume.restrict E) ≤
          ‖e i‖ₑ * (eLpNorm (g i) 2 (volume.restrict E) +
            eLpNorm (fun x : Vec 2 => x i) 2 (volume.restrict E)) := by
        intro i
        have h3 : (fun x => e i * f i x) = e i • (g i - fun x : Vec 2 => x i) := by
          funext x
          simp [hgd, hxi]
        rw [h3, eLpNorm_const_smul]
        exact mul_le_mul_right (eLpNorm_sub_le one_le_two) _
      have h4 : eLpNorm (fun x => ∑ i, e i * f i x) 2 (volume.restrict E) ≤
          ∑ i, ‖e i‖ₑ * (eLpNorm (g i) 2 (volume.restrict E) +
            eLpNorm (fun x : Vec 2 => x i) 2 (volume.restrict E)) := by
        have h5 : (fun x => ∑ i, e i * f i x) = ∑ i, fun x => e i * f i x := by
          funext x
          simp
        rw [h5]
        exact (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun i _ => h2 i)
      have hfin : ∀ i, ‖e i‖ₑ * (eLpNorm (g i) 2 (volume.restrict E) +
          eLpNorm (fun x : Vec 2 => x i) 2 (volume.restrict E)) ≠ ⊤ := fun i =>
        ENNReal.mul_ne_top enorm_ne_top
          (ENNReal.add_ne_top.2 ⟨(hg2 i).eLpNorm_ne_top, (hx2 i).eLpNorm_ne_top⟩)
      refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => hfin i) h4).trans
        (le_of_eq ?_)
      rw [ENNReal.toReal_sum fun i _ => hfin i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.toReal_mul, toReal_enorm,
        ENNReal.toReal_add (hg2 i).eLpNorm_ne_top (hx2 i).eLpNorm_ne_top]
    set w := √((volume E).toReal⁻¹) with hw
    have hw0 : 0 ≤ w := Real.sqrt_nonneg _
    have h6 := mul_le_mul_of_nonneg_left h1 hw0
    rw [l2Norm_eq_eLpNorm hsum2, ← hw]
    refine h6.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm, mul_add]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (norm_nonneg _)
    · rw [l2Norm_eq_eLpNorm (hg2 i)]
    · rw [← l2Norm_eq_eLpNorm (hx2 i)]
      exact hxn i
  have hpow : r ^ (-(5 / 4) : ℝ) * r = r ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_add_one hr.ne']
    norm_num
  refine (mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg hr.le _)).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hpow]
  ring

end

end HDHC.Plane
