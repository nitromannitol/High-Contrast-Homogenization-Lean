import HDHCPlane.Proofs.Dictionary.EllipsoidClosed
import HCPoly.Analytic.LocalEllipticity
import HCPoly.Analytic.WeakPairing

/-!
# Energy norms, and the coefficient field on bounded sets

Target `HDHC.Plane.EnergyNormEq.Stmt`, with the bounds of a sample on a bounded set that the other
statements use.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

noncomputable section

variable {S : Set (Vec 2)}

/-! ## A sample on a bounded set -/

theorem P1.aestronglyMeasurable_coeff_entry (a : CoeffSpace 2) (μ : Measure (Vec 2))
    (h : μ ≤ volume) (i j : Fin 2) : AEStronglyMeasurable (fun x => a.field x i j) μ := by
  have h1 : AEStronglyMeasurable a.field volume := a.1.aestronglyMeasurable
  exact ((continuous_apply_apply i j).comp_aestronglyMeasurable h1).mono_measure h

theorem P1.exists_elliptic_of_isBounded (a : CoeffSpace 2) (hSm : MeasurableSet S)
    (hS : Bornology.IsBounded S) :
    ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧
      ∀ᵐ x ∂volume.restrict S, Homogenization.IsEllipticMatrix lam Lam (a.field x) :=
  Homogenization.HighContrast.IsAELocallyUniformlyElliptic.exists_ae_isEllipticMatrix_restrict
    (toHC a).2 hSm hS

theorem P1.exists_entry_bound (a : CoeffSpace 2) (hSm : MeasurableSet S)
    (hS : Bornology.IsBounded S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume.restrict S, ∀ i j, |a.field x i j| ≤ M := by
  obtain ⟨lam, Lam, hlam, hle, hell⟩ := P1.exists_elliptic_of_isBounded a hSm hS
  exact Homogenization.HighContrast.ae_abs_entry_le_isCompact_of_ae_isEllipticMatrix_restrict
    hlam hle hell

theorem P1.memLp_coeff_mul (a : CoeffSpace 2) (hSm : MeasurableSet S)
    (hS : Bornology.IsBounded S) {g : Vec 2 → Vec 2} (hg : MemLp g 2 (volume.restrict S)) :
    MemLp (fun x => matVecMul (a.field x) (g x)) 2 (volume.restrict S) := by
  obtain ⟨M, hM0, hM⟩ := P1.exists_entry_bound a hSm hS
  refine memLp_pi_iff.2 fun i => ?_
  have hm : AEStronglyMeasurable (fun x => matVecMul (a.field x) (g x) i)
      (volume.restrict S) := by
    simp only [matVecMul, Fin.sum_univ_two]
    have hc := P1.aestronglyMeasurable_coeff_entry a (volume.restrict S) Measure.restrict_le_self
    exact ((hc i 0).mul (hg.eval 0).aestronglyMeasurable).add
      ((hc i 1).mul (hg.eval 1).aestronglyMeasurable)
  refine MemLp.of_le_mul (c := 2 * M) hg hm ?_
  filter_upwards [hM] with x hx
  have h : ∀ j, ‖a.field x i j * g x j‖ ≤ M * ‖g x‖ := fun j => by
    rw [norm_mul]
    exact mul_le_mul (hx i j) (norm_le_pi_norm (g x) j) (norm_nonneg _) hM0
  calc ‖matVecMul (a.field x) (g x) i‖ ≤ ∑ j, ‖a.field x i j * g x j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 2, M * ‖g x‖ := Finset.sum_le_sum fun j _ => h j
    _ = 2 * M * ‖g x‖ := by rw [Fin.sum_univ_two]; ring

theorem P1.integrable_vecDot {μ : Measure (Vec 2)} {f g : Vec 2 → Vec 2} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun x => vecDot (f x) (g x)) μ := by
  unfold vecDot
  exact integrable_finsetSum _ fun i _ => (hf.eval i).integrable_mul (hg.eval i)

theorem P1.vecDot_symmPart_self (A : Mat 2) (ξ : Vec 2) :
    vecDot ξ (matVecMul (symmPart A) ξ) = vecDot ξ (matVecMul A ξ) := by
  simp only [vecDot, matVecMul, symmPart, Fin.sum_univ_two]
  ring

theorem P1.integrable_energy (a : CoeffSpace 2) (hSm : MeasurableSet S)
    (hS : Bornology.IsBounded S) {g : Vec 2 → Vec 2} (hg : MemLp g 2 (volume.restrict S)) :
    Integrable (fun x => vecDot (g x) (matVecMul (symmPart (a.field x)) (g x)))
      (volume.restrict S) := by
  simp only [P1.vecDot_symmPart_self]
  exact P1.integrable_vecDot hg (P1.memLp_coeff_mul a hSm hS hg)

theorem P1.ae_energy_nonneg (a : CoeffSpace 2) (hSm : MeasurableSet S)
    (hS : Bornology.IsBounded S) (g : Vec 2 → Vec 2) :
    ∀ᵐ x ∂volume.restrict S,
      0 ≤ vecDot (g x) (matVecMul (symmPart (a.field x)) (g x)) := by
  obtain ⟨lam, Lam, hlam, -, hell⟩ := P1.exists_elliptic_of_isBounded a hSm hS
  filter_upwards [hell] with x hx
  rw [P1.vecDot_symmPart_self]
  exact le_trans (mul_nonneg hlam.le (Homogenization.vecNormSq_nonneg _)) (hx.2.2.1 (g x))

/-! ## Normalized norms -/

/-- A normalized norm with values in `[0, ∞]` of a convergent average is the real square root. -/
theorem P1.eVolumeAverage_rpow_eq {h : Vec 2 → ℝ} (h0 : volume S ≠ 0) (htop : volume S ≠ ⊤)
    (hi : Integrable h (volume.restrict S)) (hpos : ∀ᵐ x ∂volume.restrict S, 0 ≤ h x) :
    (Homogenization.HighContrast.eVolumeAverage S fun x => ENNReal.ofReal (h x)) ^
        (1 / 2 : ℝ) =
      ENNReal.ofReal (√(volumeAverage S h)) := by
  have hv : 0 < (volume S).toReal := ENNReal.toReal_pos h0 htop
  have hI : 0 ≤ ∫ x in S, h x := integral_nonneg_of_ae hpos
  have e : Homogenization.HighContrast.eVolumeAverage S (fun x => ENNReal.ofReal (h x)) =
      ENNReal.ofReal (volumeAverage S h) := by
    rw [Homogenization.HighContrast.eVolumeAverage, volumeAverage, inv_mul_eq_div,
      ENNReal.ofReal_div_of_pos hv, ofReal_integral_eq_lintegral_ofReal hi hpos,
      ENNReal.ofReal_toReal htop]
  have ha : 0 ≤ volumeAverage S h := mul_nonneg (inv_nonneg.2 hv.le) hI
  rw [e, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg ha (by norm_num)]

/-! ## The statement -/

theorem EnergyNormEq.proof : EnergyNormEq.Stmt := by
  intro a abar r hs hr g hg
  set E := ellipse (shape (symmPart abar)) 0 r with hE
  have hEm : MeasurableSet E := P1.measurableSet_ellipse _ _ _
  have hEb : Bornology.IsBounded E := P1.isBounded_ellipse hs r
  have h0 : volume E ≠ 0 :=
    ((P1.isOpen_ellipse _ _ _).measure_pos volume ⟨0, P1.zero_mem_ellipse _ hr⟩).ne'
  have e : Homogenization.HighContrast.weightedGradNorm a.field
        (Homogenization.HighContrast.ellipsoid abar r) g =
      (Homogenization.HighContrast.eVolumeAverage E fun x =>
        ENNReal.ofReal (vecDot (g x) (matVecMul (symmPart (a.field x)) (g x)))) ^
          (1 / 2 : ℝ) := by
    unfold Homogenization.HighContrast.weightedGradNorm
      Homogenization.HighContrast.eVolumeAverage
    rw [P1.volume_restrict_ellipsoid hs hr, P1.volume_ellipsoid_eq hs hr]
    rfl
  rw [e, P1.eVolumeAverage_rpow_eq h0 hEb.measure_lt_top.ne (P1.integrable_energy a hEm hEb hg)
    (P1.ae_energy_nonneg a hEm hEb g)]
  rfl

end

end HDHC.Plane
