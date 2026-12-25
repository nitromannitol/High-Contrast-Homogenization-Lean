module

public import HDHC.Proofs.Compact.FlatPriceMoments.LevelBounds
public import HDHC.Proofs.Compact.FlatPriceMoments.Moments
public import HDHC.Proofs.Compact.LocalMinimizer
public import HDHC.Proofs.Compact.RadiusCovering.Geometry
public import HDHC.Statements.Compact.FlatPriceMoments

/-!
# All moments of the minimum at flat price

Target `FlatPriceMoments.Stmt`:

The competitor is zero: the cost is the price of the flat data on the cells whose centre lies in
`x₀ + r A B`, and these are at most `C` times the volume of the ellipsoid. It is proved with the
hypotheses `LevelEnvironment` and `StartSolutions`, which give `|b|² ≤ (2K)^C U 𝒢_U(b)`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

open LocalMin in
theorem FlatPriceMoments.proof_of (hlev : LevelEnvironment.Stmt) (hsol : StartSolutions.Stmt) :
    FlatPriceMoments.Stmt := by
  intro d 𝔟 c q hd hc hq
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  obtain ⟨cm, hform⟩ := exists_level_form_bounds hlev hsol hd 𝔟 hc
  obtain ⟨C₁, a, hC₁, ha, hflat⟩ := exists_flatPrice_bound hd1 hc
  set R : ℝ := (1 + √d / 2) ^ d with hR
  set M : ℝ := max (𝔟.moment (a * q)) 0 with hM
  have hR0 : 0 ≤ R := by positivity
  have hM0 : 0 ≤ M := le_max_right _ _
  have hRC : 0 ≤ R * C₁ := mul_nonneg hR0 hC₁
  refine ⟨R * C₁ + M + max cm 0, add_nonneg (add_nonneg hRC hM0) (le_max_right _ _), ?_⟩
  intro n S _ _ V K hn hK hV F hF r Γ x₀ θ b hr hrad hθ
  have hK1 : 1 ≤ K := hK.le
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hq0 : 0 < q := by linarith
  have hdet := det_ne_zero_of_radius hrad
  set L : Mat d := r • F.A with hL
  set E : Set (Vec d) := ellipsoid x₀ L with hE
  -- the cells whose centre lies in the ellipsoid
  have hfin : {z : Fin d → ℤ | intVec z ∈ E}.Finite :=
    (finite_cellsMeeting x₀ L).subset fun z hz => ⟨0, fun i => by simp, by rwa [add_zero]⟩
  set T := hfin.toFinset with hT
  have hcard : (T.card : ℝ≥0∞) ≤ ENNReal.ofReal R * volume E := by
    have h := card_mul_det_le T (1 : Mat d) (0 : Vec d)
      (E := ellipsoid x₀ ((1 + √d / 2) • L)) fun k hk u hu => by
        rw [hT, Set.Finite.mem_toFinset] at hk
        obtain ⟨w, hw, hkw⟩ := hk
        have hu' : u = L *ᵥ (L⁻¹ *ᵥ u) := by
          rw [mulVec_mulVec, mul_nonsing_inv _ hdet.isUnit, one_mulVec]
        have he : (0 : Vec d) + (1 : Mat d) *ᵥ (intVec k + u) = x₀ + L *ᵥ (w + L⁻¹ *ᵥ u) := by
          rw [zero_add, one_mulVec, mulVec_add, ← hu', hkw, add_assoc]
        rw [he]
        refine add_mulVec_mem_ellipsoid x₀ L ((sqrt_vecNormSq_add_le _ _).trans_lt ?_)
        have h1 : √(vecNormSq w) < 1 := by
          rw [Real.sqrt_lt' one_pos, one_pow]
          exact hw
        have h2 := (sqrt_vecNormSq_inv_mulVec_le hrad u).trans
          (sqrt_vecNormSq_le_of_mem_halfCell hu)
        linarith
    rwa [det_one, abs_one, ENNReal.ofReal_one, mul_one,
      volume_ellipsoid_radius x₀ x₀ L (by positivity)] at h
  have hθ0 : ∀ z ∉ T, θ (intVec z) = 0 := by
    intro z hz
    refine image_eq_zero_of_notMem_tsupport fun h => hz ?_
    rw [hT, Set.Finite.mem_toFinset]
    exact hθ.support h
  have hθ1 : ∀ y, |θ y| ≤ 1 := by
    intro y
    have h := hθ.deriv_le 0 le_rfl Fin.elim0 y
    simpa [coordDeriv] using h
  set N : ℝ := vecNormSq b.1 + vecNormSq b.2 with hN
  have hN0 : 0 ≤ N := add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
  have hC₁N : 0 ≤ C₁ * N := mul_nonneg hC₁ hN0
  -- the competitor zero
  have hbound : ∀ᵐ x ∂V.law, localMin F x r x₀ θ b Γ ≤
      (volume E)⁻¹ * ∑ z ∈ T, ENNReal.ofReal (C₁ * N) * ENNReal.ofReal (V.weight (x z) ^ a) := by
    filter_upwards [hflat n S V F hF, hV.one_le_weight] with x hx hw
    rw [localMin, ← hL, ← hE]
    refine mul_le_mul_right ?_ _
    refine iInf_le_of_le 0 (iInf_le_of_le 0 (iInf_le_of_le (IsCorrection.zero _) ?_))
    have hload : ∀ z ∉ T, (fun w => θ w • b) (intVec z) = 0 := fun z hz => by
      simp only [hθ0 z hz, zero_smul]
    rw [loadCost_eq_sum F x _ hload (IsCorrection.zero _)]
    have harea : ∀ z : Fin d → ℤ, areaNormSq (cellVolt (0 : Contact d n → ℝ) z) = 0 := by
      intro z
      simp [areaNormSq, cellVolt]
    simp only [harea, ENNReal.ofReal_zero, Finset.sum_const_zero, mul_zero, add_zero]
    refine Finset.sum_le_sum fun z _ => ?_
    have hwz : 0 ≤ V.weight (x z) ^ a := Real.rpow_nonneg (zero_le_one.trans (hw z)) _
    rw [← ENNReal.ofReal_mul hC₁N, loadPrice]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : cellVolt (0 : Contact d n → ℝ) z = 0 := rfl
    rw [h0, add_zero, Pi.zero_apply, add_zero]
    refine (hx z (hw z) _ _).trans ?_
    have hsm : ∀ p : Vec d, vecNormSq (θ (intVec z) • p) ≤ vecNormSq p := by
      intro p
      have h1 : vecNormSq (θ (intVec z) • p) = θ (intVec z) ^ 2 * vecNormSq p := by
        simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      refine mul_le_of_le_one_left (vecNormSq_nonneg _) ?_
      exact (sq_le_one_iff_abs_le_one _).2 (hθ1 _)
    have h2 := add_le_add (hsm b.1) (hsm b.2)
    refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC₁ hwz)).trans (le_of_eq ?_)
    rw [← hN]
    ring
  have hmeas : ∀ z ∈ T, Measurable fun x : Sample d S =>
      ENNReal.ofReal (C₁ * N) * ENNReal.ofReal (V.weight (x z) ^ a) :=
    fun z _ => (measurable_weight_at hV z a).const_mul _
  have hv0 : volume E ≠ 0 := volume_ellipsoid_ne_zero x₀ hdet
  have hvt : volume E ≠ ∞ := volume_ellipsoid_ne_top x₀ L
  refine (lqNorm_mono_ae hq0.le hbound).trans ?_
  rw [lqNorm_const_mul hq0 (ENNReal.inv_ne_top.2 hv0)]
  have hsum : lqNorm q (fun x => ∑ z ∈ T, ENNReal.ofReal (C₁ * N) *
      ENNReal.ofReal (V.weight (x z) ^ a)) V.law ≤
      T.card * (ENNReal.ofReal (C₁ * N) * ENNReal.ofReal ((2 * K) ^ M)) := by
    refine (lqNorm_sum_le hq T hmeas).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [lqNorm_const_mul hq0 ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (lqNorm_weight_le hV hK1 ha hq z) _
  refine (mul_le_mul_right (hsum.trans (mul_le_mul_left hcard _)) _).trans ?_
  have hMK : 0 ≤ (2 * K) ^ M := Real.rpow_nonneg h2K0.le _
  have hcancel : (volume E)⁻¹ * (ENNReal.ofReal R * volume E *
      (ENNReal.ofReal (C₁ * N) * ENNReal.ofReal ((2 * K) ^ M))) =
      ENNReal.ofReal (R * C₁ * (2 * K) ^ M * N) := by
    rw [show R * C₁ * (2 * K) ^ M * N = R * (C₁ * N * (2 * K) ^ M) by ring,
      ENNReal.ofReal_mul hR0, ENNReal.ofReal_mul hC₁N]
    rw [mul_comm (ENNReal.ofReal R) (volume E), mul_assoc, ← mul_assoc,
      ENNReal.inv_mul_cancel hv0 hvt, one_mul]
  rw [hcancel]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨h0, h1⟩ := (hform n S V K hn hK hV F hF).1 b
  have hUF : 0 ≤ F.U * F.form b := mul_nonneg (zero_le_one.trans hF.one_le) h0
  have h2 : N ≤ (2 * K) ^ max cm 0 * (F.U * F.form b) :=
    h1.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)) hUF)
  rw [Real.rpow_add h2K0, Real.rpow_add h2K0]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (CompactK2.le_two_mul_rpow hK1 hRC) hMK) h2 hN0
    (mul_nonneg (Real.rpow_nonneg h2K0.le _) hMK)).trans (le_of_eq ?_)
  ring

end HDHC
