import HDHCPlane.Proofs.Dictionary.EnergyNormEq
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The pairing with the norm `H̲^{-1}(E_r)`

Target `HDHC.Plane.WeakNormPairing.Stmt`. The bound is first proved for a test function `φ η` with
`φ ∈ C_c^∞(E_r)`, by scaling it into the unit ball of `HCPoly`, and then passed to `H¹₀(E_r)` by
approximation.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace HDHC.Plane

noncomputable section

/-! ## Limits in `L²` -/

section Limits

variable {μ : Measure (Vec 2)} {f : ℕ → Vec 2 → ℝ} {g h : Vec 2 → ℝ}

private theorem inner_toLp_eq (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    inner ℝ (hg.toLp g) (hh.toLp h) = ∫ x, g x * h x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

theorem P1.tendsto_integral_mul_of_tendsto_eLpNorm (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hh : MemLp h 2 μ) (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * h x ∂μ) atTop (𝓝 (∫ x, g x * h x ∂μ)) := by
  have h1 : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hf _ hg).2 hlim
  have h2 := h1.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hh.toLp h))
  simpa only [inner_toLp_eq] using h2

theorem P1.tendsto_integral_sq_of_tendsto_eLpNorm (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 (∫ x, g x ^ 2 ∂μ)) := by
  have h1 : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hf _ hg).2 hlim
  have h2 := h1.inner (𝕜 := ℝ) h1
  simpa only [inner_toLp_eq, ← pow_two] using h2

end Limits

theorem P1.memLp_grad_of_contDiff {φ : Vec 2 → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (μ : Measure (Vec 2)) [IsFiniteMeasureOnCompacts μ] (i : Fin 2) :
    MemLp (fun x => grad φ x i) 2 μ := by
  have h : Continuous fun x => (fderiv ℝ φ x) (Pi.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact h.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _)

/-! ## Smooth test functions -/

variable {abar : Mat 2} {r N : ℝ} {F : Vec 2 → Vec 2}

private theorem smooth_pairing (hs : (symmPart abar).PosDef) (hr : 0 < r) (hN : 0 ≤ N)
    (hF : MemLp F 2 (volume.restrict (ellipse (shape (symmPart abar)) 0 r)))
    (hneg : Homogenization.HighContrast.negOneNorm
      (Homogenization.HighContrast.ellipsoid abar r) F ≤ ENNReal.ofReal N)
    {φ : Vec 2 → ℝ} (hφ : IsLocalTest (ellipse (shape (symmPart abar)) 0 r) φ) (η : Vec 2) :
    |∫ x in ellipse (shape (symmPart abar)) 0 r, φ x * vecDot η (F x)| ≤
      √(volume (ellipse (shape (symmPart abar)) 0 r)).toReal * vecLen η *
        (r⁻¹ * intNorm (ellipse (shape (symmPart abar)) 0 r) φ +
          intNormVec (ellipse (shape (symmPart abar)) 0 r) (grad φ)) * N := by
  set E := ellipse (shape (symmPart abar)) 0 r with hE
  set V := Homogenization.HighContrast.ellipsoid abar r with hVd
  have hrestr : volume.restrict V = volume.restrict E := P1.volume_restrict_ellipsoid hs hr
  have hvol : volume V = volume E := P1.volume_ellipsoid_eq hs hr
  set v := (volume E).toReal with hv
  have hrv : r ^ 2 ≤ v := P1.sq_le_volume_ellipse hs hr
  have hv0 : 0 < v := lt_of_lt_of_le (pow_pos hr 2) hrv
  have hEfin : volume E ≠ ⊤ := (P1.isBounded_ellipse hs r).measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hEfin.lt_top⟩
  have hφ2 : MemLp φ 2 (volume.restrict E) :=
    hφ.contDiff.continuous.memLp_of_hasCompactSupport hφ.hasCompactSupport
  have hD := P1.memLp_grad_of_contDiff hφ.contDiff hφ.hasCompactSupport (volume.restrict E)
  have hφi : Integrable (fun x => φ x ^ 2) (volume.restrict E) := hφ2.integrable_sq
  have hDi : Integrable (fun x => vecNormSq (grad φ x)) (volume.restrict E) := by
    exact P1.integrable_vecDot (f := grad φ) (g := grad φ) (memLp_pi_iff.2 hD) (memLp_pi_iff.2 hD)
  set I := ∫ x in E, φ x ^ 2 with hI
  set J := ∫ x in E, vecNormSq (grad φ x) with hJ
  have hI0 : 0 ≤ I := integral_nonneg fun x => sq_nonneg _
  have hJ0 : 0 ≤ J := integral_nonneg fun x => Homogenization.vecNormSq_nonneg _
  have hA : intNorm E φ = √I := rfl
  have hG : intNormVec E (grad φ) = √J := rfl
  have hη0 : 0 ≤ vecNormSq η := Homogenization.vecNormSq_nonneg _
  have hlen : vecLen η ^ 2 = vecNormSq η := Real.sq_sqrt hη0
  set T := vecLen η * (r⁻¹ * √I + √J) with hT
  have hT0 : 0 ≤ T := mul_nonneg (Real.sqrt_nonneg _)
    (add_nonneg (mul_nonneg (inv_nonneg.2 hr.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  set X := ∫ x in E, φ x * vecDot η (F x) with hX
  -- The bound for the test function `c φ η`.
  have key : ∀ c : ℝ, c ^ 2 * vecNormSq η * (v⁻¹ * I + J) ≤ v → c * X ≤ v * N := by
    intro c hc
    set ψ : Vec 2 → Vec 2 := fun x j => c * η j * φ x with hψ
    have hψs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) fun y => ψ y j := fun j =>
      contDiff_const.mul hφ.contDiff
    have htest : Homogenization.HighContrast.IsLocalVecTest V ψ := by
      have hsupp : tsupport ψ ⊆ tsupport φ := by
        refine closure_mono fun x hx h => hx ?_
        funext j
        simp [hψ, h]
      refine ⟨contDiff_pi.2 hψs, ?_, ?_⟩
      · exact hφ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hsupp
      · exact hsupp.trans (hφ.tsupport_subset.trans (EllipsoidClosed.proof abar r hs hr).1)
    have hsq : ∀ x, Homogenization.vecNormSq (ψ x) = c ^ 2 * vecNormSq η * φ x ^ 2 := by
      intro x
      simp only [Homogenization.vecNormSq, Homogenization.vecDot, vecNormSq, vecDot, hψ,
        Fin.sum_univ_two]
      ring
    have hgr : ∀ x, ∑ j, Homogenization.vecNormSq
          (Homogenization.HighContrast.smoothGrad (fun y => ψ y j) x) =
        c ^ 2 * vecNormSq η * vecNormSq (grad φ x) := by
      intro x
      have h1 : ∀ j i, Homogenization.HighContrast.smoothGrad (fun y => ψ y j) x i =
          c * η j * grad φ x i := by
        intro j i
        have h2 : DifferentiableAt ℝ φ x := hφ.contDiff.differentiable (by simp) x
        change (fderiv ℝ (fun y => c * η j * φ y) x) (Pi.single i 1) = _
        rw [fderiv_const_mul h2]
        rfl
      simp only [Homogenization.vecNormSq, Homogenization.vecDot, vecNormSq, vecDot, h1,
        Fin.sum_univ_two]
      ring
    have hnorm : Homogenization.HighContrast.h1NormSq V ψ ≤ 1 := by
      have e1 : (Homogenization.HighContrast.eVolumeAverage V fun x =>
            ENNReal.ofReal (Homogenization.vecNormSq (ψ x))) =
          ENNReal.ofReal (c ^ 2 * vecNormSq η * I / v) := by
        unfold Homogenization.HighContrast.eVolumeAverage
        rw [hrestr, hvol]
        simp only [hsq]
        rw [ENNReal.ofReal_div_of_pos hv0, hI, ← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (hφi.const_mul _)
            (Eventually.of_forall fun x => mul_nonneg (mul_nonneg (sq_nonneg _) hη0)
              (sq_nonneg _)), hv, ENNReal.ofReal_toReal hEfin]
      have e2 : (Homogenization.HighContrast.eVolumeAverage V fun x =>
            ENNReal.ofReal (∑ j, Homogenization.vecNormSq
              (Homogenization.HighContrast.smoothGrad (fun y => ψ y j) x))) =
          ENNReal.ofReal (c ^ 2 * vecNormSq η * J / v) := by
        unfold Homogenization.HighContrast.eVolumeAverage
        rw [hrestr, hvol]
        simp only [hgr]
        rw [ENNReal.ofReal_div_of_pos hv0, hJ, ← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (hDi.const_mul _)
            (Eventually.of_forall fun x => mul_nonneg (mul_nonneg (sq_nonneg _) hη0)
              (Homogenization.vecNormSq_nonneg _)), hv, ENNReal.ofReal_toReal hEfin]
      have e3 : volume V ^ (-(2 : ℝ) / ((2 : ℕ) : ℝ)) = ENNReal.ofReal v⁻¹ := by
        have h2 : (-(2 : ℝ) / ((2 : ℕ) : ℝ)) = -1 := by norm_num
        rw [h2, ENNReal.rpow_neg_one, hvol, ENNReal.ofReal_inv_of_pos hv0, hv,
          ENNReal.ofReal_toReal hEfin]
      have hc2 : 0 ≤ c ^ 2 * vecNormSq η := mul_nonneg (sq_nonneg _) hη0
      unfold Homogenization.HighContrast.h1NormSq
      rw [e1, e2, e3, ← ENNReal.ofReal_mul (inv_nonneg.2 hv0.le),
        ← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.2 hv0.le)
          (div_nonneg (mul_nonneg hc2 hI0) hv0.le)) (div_nonneg (mul_nonneg hc2 hJ0) hv0.le),
        ENNReal.ofReal_le_one]
      have e4 : v⁻¹ * (c ^ 2 * vecNormSq η * I / v) + c ^ 2 * vecNormSq η * J / v =
          c ^ 2 * vecNormSq η * (v⁻¹ * I + J) / v := by ring
      rw [e4, div_le_one hv0]
      exact hc
    have hint : IntegrableOn (fun x => Homogenization.vecDot (F x) (ψ x)) V volume := by
      unfold IntegrableOn
      rw [hrestr]
      refine P1.integrable_vecDot (f := F) (g := ψ) hF (memLp_pi_iff.2 fun j => ?_)
      exact hφ2.const_mul (c * η j)
    have hle : Homogenization.HighContrast.dualPairing V F ψ ≤ ENNReal.ofReal N :=
      le_trans (le_iSup (fun ψ : {ψ : Vec 2 → Vec 2 //
        Homogenization.HighContrast.IsLocalVecTest V ψ ∧
          Homogenization.HighContrast.h1NormSq V ψ ≤ 1} =>
        Homogenization.HighContrast.dualPairing V F ψ.1) ⟨ψ, htest, hnorm⟩) hneg
    have havg : Homogenization.volumeAverage V (fun x => Homogenization.vecDot (F x) (ψ x)) =
        v⁻¹ * (c * X) := by
      have h1 : ∀ x, Homogenization.vecDot (F x) (ψ x) = c * (φ x * vecDot η (F x)) := by
        intro x
        simp only [Homogenization.vecDot, vecDot, hψ, Fin.sum_univ_two]
        ring
      change (volume V).toReal⁻¹ * ∫ x in V, Homogenization.vecDot (F x) (ψ x) = _
      rw [hrestr, hvol, ← hv]
      simp only [h1]
      rw [integral_const_mul]
    unfold Homogenization.HighContrast.dualPairing at hle
    rw [ite_eq_left hint, havg, ENNReal.ofReal_le_ofReal_iff hN, inv_mul_le_iff₀ hv0] at hle
    exact hle
  -- Scale `c` so that the test function is in the unit ball.
  have hsum : vecNormSq η * (v⁻¹ * I + J) ≤ T ^ 2 := by
    have h1 : v⁻¹ * I + J ≤ (r⁻¹ * √I + √J) ^ 2 := by
      have h2 : v⁻¹ * I ≤ (r⁻¹ * √I) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hI0, inv_pow]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hr 2) hrv) hI0
      have h3 : 0 ≤ r⁻¹ * √I * √J :=
        mul_nonneg (mul_nonneg (inv_nonneg.2 hr.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      nlinarith [Real.sq_sqrt hJ0]
    rw [hT, mul_pow, hlen]
    exact mul_le_mul_of_nonneg_left h1 hη0
  have hbound : ∀ δ : ℝ, 0 < δ → |X| ≤ √v * (T + δ) * N := by
    intro δ hδ
    have hTδ : 0 < T + δ := by linarith
    have hsv : 0 < √v := Real.sqrt_pos.2 hv0
    set c := √v / (T + δ) with hcd
    have hc0 : 0 < c := div_pos hsv hTδ
    have hcond : c ^ 2 * vecNormSq η * (v⁻¹ * I + J) ≤ v := by
      have h1 : c ^ 2 * (T + δ) ^ 2 = v := by
        rw [hcd, div_pow, Real.sq_sqrt hv0.le, div_mul_cancel₀ _ (pow_ne_zero 2 hTδ.ne')]
      rw [mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)) h1.le
      exact hsum.trans (pow_le_pow_left₀ hT0 (by linarith) 2)
    have h1 := key c hcond
    have h2 := key (-c) (by rwa [neg_sq])
    have h3 : c * |X| ≤ v * N := by
      rcases le_total 0 X with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_nonpos h]
        linarith
    have h4 : c * (√v * (T + δ) * N) = v * N := by
      have h5 : c * (T + δ) = √v := div_mul_cancel₀ _ hTδ.ne'
      calc c * (√v * (T + δ) * N) = √v * (c * (T + δ)) * N := by ring
        _ = v * N := by rw [h5, Real.mul_self_sqrt hv0.le]
    exact le_of_mul_le_mul_left (h3.trans h4.ge) hc0
  have hlim : Tendsto (fun δ : ℝ => √v * (T + δ) * N) (𝓝[>] 0) (𝓝 (√v * (T + 0) * N)) :=
    ((tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_id)).mul
      tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have h := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hbound)
  rw [add_zero, hT, ← mul_assoc (√v)] at h
  rw [hA, hG]
  exact h

/-! ## The statement -/

theorem WeakNormPairing.proof : WeakNormPairing.Stmt := by
  intro abar r N hs hr hN F hF hneg
  set E := ellipse (shape (symmPart abar)) 0 r with hE
  intro ψ η
  have hEfin : volume E ≠ ⊤ := (P1.isBounded_ellipse hs r).measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hEfin.lt_top⟩
  have htest : ∀ n, IsLocalTest E (ψ.approx n) := fun n =>
    ⟨ψ.approx_smooth n, ψ.approx_hasCompactSupport n, ψ.approx_support_subset n⟩
  have h2 : ∀ n, MemLp (ψ.approx n) 2 (volume.restrict E) := fun n =>
    (ψ.approx_smooth n).continuous.memLp_of_hasCompactSupport (ψ.approx_hasCompactSupport n)
  have hD : ∀ n i, MemLp (fun x => grad (ψ.approx n) x i) 2 (volume.restrict E) := fun n =>
    P1.memLp_grad_of_contDiff (ψ.approx_smooth n) (ψ.approx_hasCompactSupport n) _
  have hηF : MemLp (fun x => vecDot η (F x)) 2 (volume.restrict E) := by
    unfold vecDot
    exact memLp_finsetSum _ fun i _ => (hF.eval i).const_mul (η i)
  have hL : Tendsto (fun n => |∫ x in E, ψ.approx n x * vecDot η (F x)|) atTop
      (𝓝 |∫ x in E, ψ.toFun x * vecDot η (F x)|) :=
    (P1.tendsto_integral_mul_of_tendsto_eLpNorm h2 ψ.memL2 hηF ψ.tendsto_approx).abs
  have hA : Tendsto (fun n => intNorm E (ψ.approx n)) atTop (𝓝 (intNorm E ψ.toFun)) :=
    (P1.tendsto_integral_sq_of_tendsto_eLpNorm h2 ψ.memL2 ψ.tendsto_approx).sqrt
  have hsum : ∀ g : Vec 2 → Vec 2, (∀ i, MemLp (fun x => g x i) 2 (volume.restrict E)) →
      ∫ x in E, vecNormSq (g x) = ∑ i, ∫ x in E, g x i ^ 2 := by
    intro g hg
    rw [← integral_finsetSum _ fun i _ => (hg i).integrable_sq]
    simp only [vecNormSq, vecDot, pow_two]
  have hG : Tendsto (fun n => intNormVec E (grad (ψ.approx n))) atTop
      (𝓝 (intNormVec E ψ.grad)) := by
    unfold intNormVec
    refine Tendsto.sqrt ?_
    rw [hsum _ ψ.gradMemL2]
    simp only [hsum _ (hD _)]
    exact tendsto_finsetSum _ fun i _ => P1.tendsto_integral_sq_of_tendsto_eLpNorm
      (fun n => hD n i) (ψ.gradMemL2 i) (ψ.tendsto_approx_grad i)
  have hR := ((tendsto_const_nhds (x := √(volume E).toReal * vecLen η)).mul
    (((tendsto_const_nhds (x := r⁻¹)).mul hA).add hG)).mul (tendsto_const_nhds (x := N))
  exact le_of_tendsto_of_tendsto' hL hR fun n =>
    smooth_pairing hs hr hN hF hneg (htest n) η

end

end HDHC.Plane
