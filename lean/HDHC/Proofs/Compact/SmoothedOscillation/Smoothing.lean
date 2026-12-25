module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Proofs.Compact.MeanPotential.Segment

/-!
# The error of a smoothing, against the gradient on shifted sets

Helper for `SmoothedOscillation.Stmt`: for smooth `u`, `‖u - P_L u‖ ≤ λ sup ‖a∇u‖` over the shifts
of the region by the segments of `L B(0,1)`, where `λ` bounds `a⁻¹ L`. Both the integral and the
counting norm on the centers are treated.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.CompactK10

open MeanPotential

variable {d : ℕ}

/-- Jensen for the square and a probability measure. -/
theorem sq_lintegral_le {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {f : α → ℝ≥0∞} (hf : AEMeasurable f ν) : (∫⁻ a, f a ∂ν) ^ 2 ≤ ∫⁻ a, f a ^ 2 ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  have h1 := pow_le_pow_left' h 2
  refine h1.trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem abs_vecDot_le_of_symm {a : Mat d} (ha : aᵀ = a) (hdet : a.det ≠ 0) (h g : Vec d) :
    |vecDot h g| ≤ √(vecNormSq (a⁻¹ *ᵥ h)) * √(vecNormSq (a *ᵥ g)) := by
  have h1 : vecDot h g = vecDot (a⁻¹ *ᵥ h) (a *ᵥ g) := by
    change h ⬝ᵥ g = (a⁻¹ *ᵥ h) ⬝ᵥ (a *ᵥ g)
    have h2 : (a⁻¹ *ᵥ h) ᵥ* a = h := by
      conv_lhs => arg 2; rw [← ha]
      rw [vecMul_transpose, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
        one_mulVec]
    rw [dotProduct_mulVec, h2]
  rw [h1]
  exact abs_vecDot_le _ _

/-- The bound for `u - P_L u` in both norms. -/
theorem smoothing_le {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef) {u : Vec d → ℝ}
    (hu : ContDiff ℝ ∞ u) {a : Mat d} (ha : aᵀ = a) (hdet : a.det ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam)
    (haL : ∀ w : Vec d, vecNormSq w < 1 → √(vecNormSq (a⁻¹ *ᵥ (L *ᵥ w))) ≤ lam)
    (𝒰 : Set (Vec d)) {B : ℝ≥0∞}
    (hB : ∀ h ∈ ellipsoid 0 L, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ y in 𝒰, ENNReal.ofReal (vecNormSq (a *ᵥ vecGrad u (y - s • h))) ≤ B ∧
        ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰},
          ENNReal.ofReal (vecNormSq (a *ᵥ vecGrad u (intVec z - s • h))) ≤ B) :
    ∫⁻ y in 𝒰, ENNReal.ofReal ((u y - kernelMean χ L u y) ^ 2) ≤ ENNReal.ofReal (lam ^ 2) * B ∧
      ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰},
        ENNReal.ofReal ((u (intVec z) - kernelMean χ L u (intVec z)) ^ 2) ≤
          ENNReal.ofReal (lam ^ 2) * B := by
  set G : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal (√(vecNormSq (a *ᵥ vecGrad u x))) with hG
  have hnn : ∀ w : Vec d, 0 ≤ vecNormSq w := fun w => by
    unfold vecNormSq vecDot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have hGsq : ∀ x, G x ^ 2 = ENNReal.ofReal (vecNormSq (a *ᵥ vecGrad u x)) := fun x => by
    rw [hG, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hnn _)]
  have hgrad : Continuous (vecGrad u) :=
    continuous_pi fun i => (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hGc : Continuous G := by
    refine ENNReal.continuous_ofReal.comp (Continuous.sqrt ?_)
    have h1 : Continuous fun x => a *ᵥ vecGrad u x :=
      (Matrix.mulVecLin a).continuous_of_finiteDimensional.comp hgrad
    change Continuous fun x => ∑ i, (a *ᵥ vecGrad u x) i * (a *ᵥ vecGrad u x) i
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp h1).mul ((continuous_apply i).comp h1)
  set κ : Vec d → ℝ≥0∞ := fun h => ENNReal.ofReal (meanKernel χ L h) with hκ
  have hκm : Measurable κ :=
    (contDiff_meanKernel hχ.contDiff L).continuous.measurable.ennreal_ofReal
  have hκ1 : ∫⁻ h, κ h = 1 := by
    have hi : Integrable (meanKernel χ L) :=
      (contDiff_meanKernel hχ.contDiff L).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_meanKernel (hasCompactSupport_bump hχ) hL)
    rw [hκ, ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (meanKernel_nonneg hχ hL)), integral_meanKernel hχ hL,
      ENNReal.ofReal_one]
  set μs : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1) with hμs
  set μh : Measure (Vec d) := volume.withDensity κ with hμh
  have : IsProbabilityMeasure μs := ⟨by simp [hμs]⟩
  have : IsProbabilityMeasure μh := ⟨by rw [hμh, withDensity_apply _ MeasurableSet.univ]; simpa⟩
  set ν : Measure (ℝ × Vec d) := μs.prod μh with hν
  have hsub : Measurable fun q : Vec d × (ℝ × Vec d) => q.1 - q.2.1 • q.2.2 :=
    measurable_fst.sub ((measurable_fst.comp measurable_snd).smul
      (measurable_snd.comp measurable_snd))
  have hGm : Measurable fun q : Vec d × (ℝ × Vec d) => G (q.1 - q.2.1 • q.2.2) ^ 2 :=
    (hGc.measurable.comp hsub).pow_const 2
  have hGx : ∀ x : Vec d, Measurable fun p : ℝ × Vec d => G (x - p.1 • p.2) := fun x =>
    hGc.measurable.comp (measurable_const.sub (measurable_fst.smul measurable_snd))
  -- the support of `ν`
  have hae : ∀ᵐ p ∂ν, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ ellipsoid 0 L := by
    have h1 : ∀ᵐ s ∂μs, s ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    have h2 : ∀ᵐ h ∂μh, h ∈ ellipsoid 0 L := by
      rw [hμh, ae_withDensity_iff hκm]
      refine Filter.Eventually.of_forall fun h hh => ?_
      have h3 : L⁻¹ *ᵥ h ∈ tsupport χ := by
        refine subset_tsupport χ fun h0 => hh ?_
        simp [hκ, meanKernel, h0]
      obtain ⟨w, hw, h4⟩ := hχ.support h3
      rw [one_mulVec, zero_add] at h4
      refine ⟨w, hw, ?_⟩
      rw [zero_add, ← h4, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hL.det_pos.ne'),
        one_mulVec]
    have h5 : ∀ᵐ p ∂ν, p.1 ∈ Set.Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae h1
    have h6 : ∀ᵐ p ∂ν, p.2 ∈ ellipsoid 0 L := Measure.quasiMeasurePreserving_snd.ae h2
    exact h5.and h6
  -- the pointwise bound
  have hpt : ∀ x, ENNReal.ofReal ((u x - kernelMean χ L u x) ^ 2) ≤
      ENNReal.ofReal (lam ^ 2) * ∫⁻ p, G (x - p.1 • p.2) ^ 2 ∂ν := by
    intro x
    have h1 : ‖u x - kernelMean χ L u x‖ₑ ≤
        ENNReal.ofReal lam * ∫⁻ p, G (x - p.1 • p.2) ∂ν := by
      have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast le_top)
      refine (enorm_sub_kernelMean_le hχ hL hu1.locallyLipschitz x).trans ?_
      have h2 : ∫⁻ p, G (x - p.1 • p.2) ∂ν =
          ∫⁻ h, κ h * ∫⁻ s in Set.Icc (0 : ℝ) 1, G (x - s • h) := by
        rw [hν, lintegral_prod_symm' _ (hGx x), hμh,
          lintegral_withDensity_eq_lintegral_mul _ hκm
            ((hGx x).lintegral_prod_left' (μ := μs))]
        rfl
      have h3 : Measurable fun h => κ h * ∫⁻ s in Set.Icc (0 : ℝ) 1, G (x - s • h) :=
        hκm.mul ((hGx x).lintegral_prod_left' (μ := μs))
      rw [h2, ← lintegral_const_mul _ h3]
      refine lintegral_mono fun h => ?_
      change κ h * _ ≤ ENNReal.ofReal lam * (κ h * _)
      rw [mul_left_comm]
      by_cases hh : κ h = 0
      · rw [hh, zero_mul, zero_mul]
      refine mul_le_mul_right ?_ _
      have h4 : √(vecNormSq (a⁻¹ *ᵥ h)) ≤ lam := by
        have h5 : L⁻¹ *ᵥ h ∈ tsupport χ := by
          refine subset_tsupport χ fun h0 => hh ?_
          simp [hκ, meanKernel, h0]
        obtain ⟨w, hw, h6⟩ := hχ.support h5
        rw [one_mulVec, zero_add] at h6
        have h7 : L *ᵥ w = h := by
          rw [← h6, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hL.det_pos.ne'),
            one_mulVec]
        rw [← h7]
        exact haL w hw
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun s => ?_
      rw [hG, ← ENNReal.ofReal_mul hlam, Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ((abs_vecDot_le_of_symm ha hdet _ _).trans ?_)
      exact mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
    have h8 := pow_le_pow_left' h1 2
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, mul_pow,
      ← ENNReal.ofReal_pow hlam] at h8
    exact h8.trans (mul_le_mul_right (sq_lintegral_le ν (hGx x).aemeasurable) _)
  constructor
  · have hm : Measurable fun x => ∫⁻ p, G (x - p.1 • p.2) ^ 2 ∂ν := hGm.lintegral_prod_right'
    refine (lintegral_mono fun x => hpt x).trans ?_
    rw [lintegral_const_mul _ hm]
    refine mul_le_mul_right ?_ _
    rw [lintegral_lintegral_swap hGm.aemeasurable]
    refine (lintegral_mono_ae (g := fun _ => B) ?_).trans_eq (by simp)
    filter_upwards [hae] with p hp
    simp only [hGsq]
    exact (hB p.2 hp.2 p.1 hp.1).1
  · refine (ENNReal.tsum_le_tsum fun z : {z : Fin d → ℤ | intVec z ∈ 𝒰} => hpt _).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_tsum fun z : {z : Fin d → ℤ | intVec z ∈ 𝒰} =>
      ((hGx (intVec z)).pow_const 2).aemeasurable]
    refine (lintegral_mono_ae (g := fun _ => B) ?_).trans_eq (by simp)
    filter_upwards [hae] with p hp
    simp only [hGsq]
    exact (hB p.2 hp.2 p.1 hp.1).2

end HDHC.CompactK10
