module

public import HDHC.Proofs.Compact.CoordDeriv
public import HDHC.Proofs.Compact.FieldRegularity.Flux
public import HDHC.Proofs.Compact.MeanPotential.Segment
public import HDHC.Proofs.Exterior.Costs
public import HDHC.Proofs.Exterior.StripFlat.Cells
public import HDHC.Proofs.Walk.StationaryCancellation.Flat
public import HDHC.Statements.Exterior.StripFlat
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The strip of the flat pair

Target `StripFlat.Stmt`, the case `U = 0`.

The smoothed multiplier `ξ̄ = ρ * ξ` is bounded and Lipschitz uniformly in `w ≥ 1`, and it vanishes
at the cells at distance at least `4w + 1` from the faces. So every cell of the strip costs
`≤ C H^C |b|²` by the second bound of C11a, there are at most `C w L^{d-1}` such cells, and
`|b|² ≤ (2K)^C U 𝒢_U(b)` by (6.22).
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X6

variable {d n : ℕ}

theorem norm_le_sqrt_vecNormSq (v : Vec d) : ‖v‖ ≤ √(vecNormSq v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  rw [vecNormSq, vecDot, sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem sqrt_vecNormSq_point_le (hd : 1 ≤ d) (a : Terminal d n) : √(vecNormSq a.point) ≤ d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  rw [vecNormSq, vecDot]
  have h : ∀ i ∈ Finset.univ, a.point i * a.point i ≤ 1 := fun i _ => by
    have := abs_le.1 (FieldFlux.abs_point_le_half a i)
    nlinarith [this.1, this.2]
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  nlinarith

/-! ## The multiplier of a strip -/

/-- The value and the gradient of a multiplier of a strip of width `w ≥ 1`. -/
theorem strip_bounds {z₀ : Fin d → ℤ} {L : ℕ} {w : ℝ} {M : ℕ → ℝ} {ξ : Vec d → ℝ}
    (hξ : IsStrip z₀ L w M ξ) (hw : 1 ≤ w) :
    (∀ y, |ξ y| ≤ |M 0|) ∧ ∀ y y', |ξ y - ξ y'| ≤ d * |M 1| * ‖y - y'‖ := by
  refine ⟨fun y => ?_, fun y y' => ?_⟩
  · have h := hξ.deriv_le 0 Fin.elim0 y
    rw [coordDeriv_zero] at h
    exact h.trans (le_abs_self _)
  have hpart : ∀ (x : Vec d) (i : Fin d), |fderiv ℝ ξ x (Pi.single i 1)| ≤ |M 1| := by
    intro x i
    have h := hξ.deriv_le 1 (fun _ => i) x
    rw [coordDeriv_eq_apply _ _ hξ.contDiff, iteratedFDeriv_one_apply] at h
    have e : (w • (1 : Mat d)) *ᵥ Pi.single i 1 = w • (Pi.single i 1 : Vec d) := by
      rw [smul_mulVec, one_mulVec]
    rw [e, map_smul, smul_eq_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < w)] at h
    exact (le_mul_of_one_le_left (abs_nonneg _) hw).trans (h.trans (le_abs_self _))
  have hd : Differentiable ℝ ξ := hξ.contDiff.differentiable (by simp)
  have hop : ∀ x, ‖fderiv ℝ ξ x‖ ≤ d * |M 1| := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    have h : ∀ i ∈ Finset.univ, ‖fderiv ℝ ξ x (v i • Pi.single i (1 : ℝ))‖ ≤ ‖v‖ * |M 1| := by
      intro i _
      rw [map_smul, norm_smul]
      exact mul_le_mul (norm_le_pi_norm v i) (hpart x i) (norm_nonneg _) (norm_nonneg _)
    refine (Finset.sum_le_sum h).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ξ) (x := y') (y := y)
    (fun x _ => hd x) (fun x _ => hop x) (Set.mem_univ _) (Set.mem_univ _)
  rwa [Real.norm_eq_abs] at h

/-- The mean `ρ * ξ` keeps the bound and the Lipschitz constant, and it vanishes where `ξ`
vanishes on the unit cube around the point. -/
theorem smooth_bounds {ρ : Vec d → ℝ} (hρ : IsBump ρ) {ξ : Vec d → ℝ} (hξ : Continuous ξ)
    {B0 B1 : ℝ} (h0 : ∀ y, |ξ y| ≤ B0) (h1 : ∀ y y', |ξ y - ξ y'| ≤ B1 * ‖y - y'‖) :
    (∀ y, |kernelMean ρ 1 ξ y| ≤ B0) ∧
    (∀ y y', |kernelMean ρ 1 ξ y - kernelMean ρ 1 ξ y'| ≤ B1 * ‖y - y'‖) ∧
    ∀ y, (∀ y', (∀ i, |y' i - y i| ≤ 1) → ξ y' = 0) → kernelMean ρ 1 ξ y = 0 := by
  have hpd : (1 : Mat d).PosDef := PosDef.one
  have hk0 := MeanPotential.meanKernel_nonneg hρ hpd
  have hk1 := MeanPotential.integral_meanKernel hρ hpd
  have hint : ∀ y, Integrable fun t => MeanPotential.meanKernel ρ 1 t • ξ (y - t) := fun y =>
    MeanPotential.integrable_meanKernel_smul hρ hpd hξ.locallyIntegrable y
  have hki : Integrable (MeanPotential.meanKernel ρ (1 : Mat d)) :=
    (MeanPotential.contDiff_meanKernel hρ.contDiff 1).continuous.integrable_of_hasCompactSupport
      (MeanPotential.hasCompactSupport_meanKernel (MeanPotential.hasCompactSupport_bump hρ) hpd)
  have hbound : ∀ (g : Vec d → ℝ) (B : ℝ), (∀ t, |g t| ≤ B) →
      |∫ t, MeanPotential.meanKernel ρ 1 t * g t| ≤ B := by
    intro g B hg
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hki.mul_const B) (Filter.Eventually.of_forall
      fun t => ?_)).trans_eq (by rw [integral_mul_const, hk1, one_mul])
    rw [norm_mul, Real.norm_of_nonneg (hk0 t), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hg t) (hk0 t)
  simp only [MeanPotential.kernelMean_eq_integral]
  refine ⟨fun y => ?_, fun y y' => ?_, fun y hy => ?_⟩
  · exact hbound (fun t => ξ (y - t)) B0 fun t => h0 _
  · rw [← integral_sub (hint y) (hint y')]
    simp only [← smul_sub]
    refine hbound (fun t => ξ (y - t) - ξ (y' - t)) _ fun t => ?_
    refine (h1 _ _).trans_eq ?_
    rw [sub_sub_sub_cancel_right]
  · refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => ?_)
    change MeanPotential.meanKernel ρ 1 t • ξ (y - t) = 0
    by_cases ht : MeanPotential.meanKernel ρ (1 : Mat d) t = 0
    · rw [ht, zero_smul]
    have htρ : ρ t ≠ 0 := by
      simpa [MeanPotential.meanKernel, det_one, inv_one, one_mulVec] using ht
    obtain ⟨u, hu, htu⟩ := hρ.support (subset_tsupport _ htρ)
    rw [zero_add, one_mulVec] at htu
    subst htu
    have h2 : ∀ i, |t i| ≤ 1 := fun i => by
      have h3 := (norm_le_pi_norm t i).trans (norm_le_sqrt_vecNormSq t)
      rw [Real.norm_eq_abs] at h3
      exact h3.trans (Real.sqrt_le_one.2 hu.le)
    rw [hy (y - t) fun i => by simpa [abs_neg] using h2 i, smul_zero]

/-- The strip of the flat pair on one cell: the Lipschitz constant of the voltage and the norm of
the current. -/
theorem flat_cell (hd : 1 ≤ d) {ξb : Vec d → ℝ} {B0 B1 : ℝ} (hB1 : 0 ≤ B1)
    (h0 : ∀ y, |ξb y| ≤ B0) (h1 : ∀ y y', |ξb y - ξb y'| ≤ B1 * ‖y - y'‖) (b : BlockVec d)
    (c : Vec d) :
    HasLipBound (n := n) (fun a => ξb (c + a.point) * cellFlatVolt b.1 a)
        ((B0 + B1 * d) * √(vecNormSq b.1)) ∧
      currentNormSq (fun a : Terminal d n => ξb (c + a.point) * flatCurrent b.2 a) ≤
        B0 ^ 2 * (2 * vecNormSq b.2) := by
  have hB0 : 0 ≤ B0 := (abs_nonneg _).trans (h0 0)
  refine ⟨fun x y => ?_, ?_⟩
  · set β := √(vecNormSq b.1) with hβ
    have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
    have he0 : 0 ≤ eucDist x.point y.point := Real.sqrt_nonneg _
    have hv := hasLipBound_cellFlatVolt (n := n) b.1 x y
    have hvy : |cellFlatVolt b.1 y| ≤ β * d :=
      (MeanPotential.abs_vecDot_le b.1 y.point).trans
        (mul_le_mul_of_nonneg_left (sqrt_vecNormSq_point_le hd y) hβ0)
    have hdist : ‖(c + x.point) - (c + y.point)‖ ≤ eucDist x.point y.point := by
      rw [add_sub_add_left_eq_sub]
      exact norm_le_sqrt_vecNormSq _
    have hx := (h1 (c + x.point) (c + y.point)).trans (mul_le_mul_of_nonneg_left hdist hB1)
    have e : ξb (c + x.point) * cellFlatVolt b.1 x - ξb (c + y.point) * cellFlatVolt b.1 y =
        ξb (c + x.point) * (cellFlatVolt b.1 x - cellFlatVolt b.1 y) +
          (ξb (c + x.point) - ξb (c + y.point)) * cellFlatVolt b.1 y := by ring
    change |ξb (c + x.point) * cellFlatVolt b.1 x - ξb (c + y.point) * cellFlatVolt b.1 y| ≤ _
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul (h0 _) hv (abs_nonneg _) hB0)
      (mul_le_mul hx hvy (abs_nonneg _) (mul_nonneg hB1 he0))).trans_eq ?_
    ring
  · rw [← WalkW10.currentNormSq_flatCurrent (n := n) b.2]
    unfold currentNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hω : 0 < contactArea d n := pow_pos (mesh_pos n) _
    rw [norm_mul, mul_pow, mul_div_assoc, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h0 _) 2)
      (div_nonneg (sq_nonneg _) hω.le)

end HDHC.X6

namespace HDHC

open X6 in
theorem StripFlat.proof : StripFlat.Stmt := by
  intro d 𝔟 c hd hc ρ M hρ
  have hd1 : 1 ≤ d := by omega
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  obtain ⟨c₁, e, -, he, hdata⟩ := exists_cellData 𝔟 hd hc
  obtain ⟨k, hk, hprice⟩ := exists_cellPrice (d := d) hd1 c₁
  set B0 : ℝ := |M 0| with hB0
  set B1 : ℝ := d * |M 1| with hB1
  have hB10 : 0 ≤ B1 := by positivity
  set Λ : ℝ := (B0 + B1 * d) ^ 2 + B0 ^ 2 * 2 with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set A : ℝ := 12 * d * k * Λ with hA
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg (by positivity) (by linarith)) hΛ0
  set m : ℝ := max 0 (𝔟.moment k) with hm
  have hm0 : 0 ≤ m := le_max_left _ _
  refine ⟨A + m + e, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F hF b z₀ L w ξ hL hw hξ
  obtain ⟨hreg, hform⟩ := hdata n S V K hn hK hV F hF
  have hK1 : 1 ≤ K := hK.le
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hU := hF.one_le
  obtain ⟨h0, h1⟩ := strip_bounds hξ hw
  obtain ⟨hb0, hb1, hbz⟩ := smooth_bounds hρ hξ.contDiff.continuous h0 h1
  set ξb := kernelMean ρ 1 ξ with hξb
  set N : ℝ := vecNormSq b.1 + vecNormSq b.2 with hN
  have hsq : ∀ v : Vec d, 0 ≤ vecNormSq v := fun v => by
    simp only [vecNormSq, vecDot]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hN0 : 0 ≤ N := add_nonneg (hsq _) (hsq _)
  set T := nearCells z₀ L (4 * w + 1) with hT
  set g : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun z x =>
    ENNReal.ofReal (k * (Λ * N)) * ENNReal.ofReal (V.weight (x z) ^ k) with hg
  have hgm : ∀ z, Measurable (g z) := fun z =>
    ((hV.measurable_weight.comp (measurable_pi_apply z)).pow_const _).ennreal_ofReal.const_mul _
  have hgB : ∀ z ∈ T, ∫⁻ x, g z x ∂V.law ≤
      ENNReal.ofReal (k * (Λ * N)) * ENNReal.ofReal ((2 * K) ^ m) := by
    intro z _
    rw [hg, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right ((lintegral_weight_le hV z hk).trans
      (ENNReal.ofReal_le_ofReal ?_)) _
    exact Real.rpow_le_rpow_of_exponent_le h2K (le_max_right _ _)
  have hcost := hasCost_of_majorant (V := V) (F := F) (z₀ := z₀) (L := L)
    (f := fun _ z a => ξb (intVec z + a.point) * cellFlatVolt b.1 a)
    (h := fun _ z a => ξb (intVec z + a.point) * flatCurrent b.2 a) (T := T) hgm hgB ?_
  · refine hcost.mono ?_
    rw [← ENNReal.ofReal_natCast T.card, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (T.card : ℝ) ≤ 12 * d * w * (L : ℝ) ^ (d - 1) := by
      refine (card_nearCells_le z₀ L (by linarith)).trans ?_
      have : 2 * (d : ℝ) * (4 * w + 1 + 1) ≤ 12 * d * w := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hform' := hform b
    have hf : 0 ≤ F.form b := by
      have h3 : 0 < (2 * K) ^ e * F.U := mul_pos (Real.rpow_pos_of_pos h2K0 _) (by linarith)
      exact nonneg_of_mul_nonneg_right (hN0.trans hform') h3
    have hk0 : 0 ≤ k := by linarith
    have h2m : 0 ≤ (2 * K) ^ m := Real.rpow_nonneg h2K0.le _
    have hwL : 0 ≤ w * (L : ℝ) ^ (d - 1) := mul_nonneg (by linarith) (by positivity)
    calc (T.card : ℝ) * (k * (Λ * N) * (2 * K) ^ m)
        ≤ (12 * d * w * (L : ℝ) ^ (d - 1)) *
            (k * (Λ * ((2 * K) ^ e * F.U * F.form b)) * (2 * K) ^ m) := by
          refine mul_le_mul hcard ?_ (mul_nonneg (mul_nonneg hk0 (mul_nonneg hΛ0 hN0)) h2m)
            (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity))
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hform' hΛ0) hk0) h2m
      _ = A * (2 * K) ^ m * (2 * K) ^ e * (w * F.U * F.form b * (L : ℝ) ^ (d - 1)) := by
          rw [hA]; ring
      _ ≤ (2 * K) ^ A * (2 * K) ^ m * (2 * K) ^ e *
            (w * F.U * F.form b * (L : ℝ) ^ (d - 1)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_two_mul_rpow hK1 hA0) h2m)
            (Real.rpow_nonneg h2K0.le _)) ?_
          exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hf)
            (by positivity)
      _ = _ := by rw [← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
  · filter_upwards [hreg] with x hx z hz
    obtain ⟨hH, hr⟩ := hx z
    obtain ⟨hlip, hcur⟩ := flat_cell (n := n) hd1 hB10 hb0 hb1 b (intVec z)
    split_ifs with hzT
    · have hb' : 0 ≤ (B0 + B1 * d) * √(vecNormSq b.1) :=
        mul_nonneg (by positivity) (Real.sqrt_nonneg _)
      have h2 := hprice n F.U _ hU hH _ hr _
        (fun a => ξb (intVec z + a.point) * flatCurrent b.2 a) _ hb' hlip
      have hHk : 0 ≤ V.weight (x z) ^ k := Real.rpow_nonneg (by linarith) _
      rw [hg]
      dsimp only
      rw [← ENNReal.ofReal_mul (mul_nonneg (by linarith) (mul_nonneg hΛ0 hN0))]
      refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
      have h3 : ((B0 + B1 * d) * √(vecNormSq b.1)) ^ 2 +
          currentNormSq (fun a : Terminal d n => ξb (intVec z + a.point) * flatCurrent b.2 a) ≤
            Λ * N := by
        rw [mul_pow, Real.sq_sqrt (hsq _)]
        have h4 := mul_nonneg (sq_nonneg (B0 + B1 * d)) (hsq b.2)
        have h5 := mul_nonneg (mul_nonneg (sq_nonneg B0) zero_le_two) (hsq b.1)
        rw [hΛ, hN]
        nlinarith [hcur]
      refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg (by linarith) hHk)).trans_eq ?_
      ring
    · have hzero : ∀ a : Terminal d n, ξb (intVec z + a.point) = 0 := by
        intro a
        refine hbz _ fun y' hy' => hξ.eq_zero y' ?_
        refine mem_innerBox_of_far hz hzT (ρ := 3 / 2) (fun i => ?_) (by linarith)
        have h2 := abs_le.1 (hy' i)
        have h3 := abs_le.1 (FieldFlux.abs_point_le_half a i)
        simp only [Pi.add_apply, intVec] at h2
        rw [abs_le]
        constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
      have e1 : (fun a : Terminal d n => ξb (intVec z + a.point) * cellFlatVolt b.1 a) = 0 :=
        funext fun a => by rw [hzero, zero_mul]; rfl
      have e2 : (fun a : Terminal d n => ξb (intVec z + a.point) * flatCurrent b.2 a) = 0 :=
        funext fun a => by rw [hzero, zero_mul]; rfl
      have h2 := hprice n F.U _ hU hH _ hr 0 0 0 le_rfl (fun _ _ => by simp)
      have h3 : currentNormSq (0 : Terminal d n → ℝ) = 0 := by simp [currentNormSq]
      rw [h3] at h2
      rw [e1, e2, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
      simpa using h2

end HDHC
