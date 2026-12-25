module

public import HDHC.Statements.ThreeStart.StartFlat
public import HDHC.Proofs.ThreeStart.FieldMeans
public import HDHC.Proofs.ThreeStart.Levels
public import HDHC.Proofs.Compact.Closing
public import HDHC.Proofs.Compact.FieldRegularity
public import HDHC.Proofs.Compact.KernelDerivative

/-!
# FLAT(3) in three dimensions

Target `StartFlat.Stmt`, node T3.3, corollary.

A derivative of a mean at the length `U³` is the mean with a derivative of the kernel (D9), which is
a multiple of a kernel of order two. So `FieldMeans` applies at `l = U³`, where
`U min(1, U² / l) = 1`; the loss `(U l)^{δ/4}` is `U^δ`. A level is an environment by
`LevelEnvironment`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

namespace T5

private theorem kernelMean_smul_kernel (χ : Vec 3 → ℝ) {C : ℝ} (hC : C ≠ 0) (L : Mat 3)
    (g : Vec 3 → Vec 3) (x : Vec 3) :
    kernelMean χ L g x = C • kernelMean (fun w => C⁻¹ * χ w) L g x := by
  unfold kernelMean
  rw [← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change (L.det⁻¹ * χ (L⁻¹ *ᵥ (x - y))) • g y =
    C • (L.det⁻¹ * (C⁻¹ * χ (L⁻¹ *ᵥ (x - y)))) • g y
  rw [smul_smul]
  congr 1
  field_simp

private theorem vecNormSq_const_smul (C : ℝ) (v : Vec 3) :
    vecNormSq (C • v) = C ^ 2 * vecNormSq v := by
  simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end T5

open T5 in
/-- **FLAT(3)** for `d = 3`. -/
theorem StartFlat.proof : StartFlat.Stmt := by
  intro 𝔟 c hc χ₀ ρ hχ₀ hρ δ hδ
  obtain ⟨s, hs⟩ := LevelEnvironment.proof 3 𝔟 c (by norm_num) hc
  obtain ⟨C, h⟩ := FieldMeans.proof s ρ 0 hρ le_rfl (δ / 4) (by positivity)
  obtain ⟨hcomm, hker⟩ := KernelDerivative.proof 3 χ₀ (by norm_num) hχ₀.contDiff
    (HasCompactSupport.of_support_subset_isCompact (K := Metric.closedBall (0 : Vec 3) 1)
      (isCompact_closedBall _ _) (by
        intro x hx
        obtain ⟨w, hw, hxw⟩ := hχ₀.support (subset_tsupport χ₀ hx)
        rw [zero_add, one_mulVec] at hxw
        rw [hxw, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        rw [Real.norm_eq_abs]
        refine abs_le_one_iff_mul_self_le_one.2 (le_trans ?_ hw.le)
        exact Finset.single_le_sum (f := fun k => w k * w k) (fun _ _ => mul_self_nonneg _)
          (Finset.mem_univ i))) hχ₀.support
  obtain ⟨B, hB, hk⟩ := hker 5 2
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (B ^ 2) (one_lt_two (α := ℝ))
  refine ⟨max C 0 + N, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F hF b u₁ u₂ hb hu k hkd j x
  obtain ⟨m, κ₀, hE, hm⟩ := hs n S V K hn hK hV F hF.one_le hF.measurable_net hF.inClass
    hF.rate_bounded
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hl : 1 ≤ F.U ^ (3 : ℝ) := Real.one_le_rpow hU (by norm_num)
  have hL : (F.U ^ (3 : ℝ) • (1 : Mat 3)).PosDef := PosDef.one.smul (by positivity)
  have key := h n S (F.walkEnv V m κ₀) K F.U hK.le hU hE hm F.T F.Km
    (Level.isMeanMatrix_walkEnv hF.isMeanMatrix m κ₀) b u₁ u₂ (hu.isMinPair m κ₀) (F.U ^ (3 : ℝ))
    _ hl (hk k hkd j) x 0
  have hb' : meanForm F.T F.Km b.1 b.2 / √F.U = 1 := hb
  have hmin : F.U * min 1 (F.U ^ 2 / F.U ^ (3 : ℝ)) = 1 := by
    rw [show F.U ^ (3 : ℝ) = F.U ^ 3 by norm_cast, min_eq_right]
    · field_simp
    · rw [div_le_one (by positivity)]
      exact pow_le_pow_right₀ hU (by norm_num)
  rw [hb', hmin, mul_one, ENNReal.ofReal_one, mul_one] at key
  simp only [WalkEnv.fieldMean, Level.fieldSq_walkEnv, Real.rpow_zero, one_mul] at key
  have hB0 : B ≠ 0 := by positivity
  have hrw : ∀ g : Vec 3 → Vec 3, LocallyIntegrable g →
      vecNormSq (coordDeriv (F.U ^ (3 : ℝ) • (1 : Mat 3)) j
        (kernelMean χ₀ (F.U ^ (3 : ℝ) • 1) g) x) =
      B ^ 2 * vecNormSq (kernelMean (fun w => B⁻¹ * coordDeriv 1 j χ₀ w)
        (F.U ^ (3 : ℝ) • 1) g x) := fun g hg => by
    rw [hcomm _ g hL hg, kernelMean_smul_kernel _ hB0, vecNormSq_const_smul]
  have hreg := FieldRegularity.proof 3 n ρ (by norm_num) hρ
  have i1 : ∀ (a : Vec 3) (v : Contact 3 n → ℝ), LocallyIntegrable (gradField a v) :=
    fun a v => (hreg.1 a v).2
  have i2 : ∀ (a : Vec 3) (H : (Fin 3 → ℤ) → Terminal 3 n → ℝ),
      LocallyIntegrable (fluxField ρ a H) := fun a H => (hreg.2 a H).1.continuous.locallyIntegrable
  dsimp only
  unfold meanNormSq
  simp only [minGrad, minFlux, hrw _ (i1 _ _), hrw _ (i2 _ _)]
  refine (le_lintegral_add _ _).trans ?_
  simp only [ENNReal.ofReal_mul (sq_nonneg B), ← mul_add,
    ← ENNReal.ofReal_add (vecNormSq_nonneg _) (vecNormSq_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right key _).trans ?_
  unfold lossFactor
  rw [← ENNReal.ofReal_mul (sq_nonneg B)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : (F.U * F.U ^ (3 : ℝ)) ^ (δ / 4) = F.U ^ δ := by
    rw [show F.U * F.U ^ (3 : ℝ) = F.U ^ (4 : ℝ) by
      rw [show (4 : ℝ) = 1 + 3 by norm_num, Real.rpow_add hU0, Real.rpow_one],
      ← Real.rpow_mul hU0.le]
    congr 1
    ring
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have e2 : B ^ 2 ≤ (2 * K) ^ (N : ℝ) := by
    rw [Real.rpow_natCast]
    exact hN.le.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  have e3 := Real.rpow_le_rpow_of_exponent_le h2K (le_max_left C 0)
  rw [e1, ← mul_assoc, Real.rpow_add (by linarith), mul_comm ((2 * K) ^ max C 0)]
  gcongr

end HDHC
