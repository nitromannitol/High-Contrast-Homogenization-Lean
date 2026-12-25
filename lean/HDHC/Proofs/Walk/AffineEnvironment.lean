module

public import HDHC.Statements.Walk.AffineEnvironment
public import HDHC.Proofs.Walk.AffineResolvent
public import HDHC.Proofs.Walk.AffineEnvironment.Moments
public import HDHC.Proofs.Walk.AffineEnvironment.Shift
public import HDHC.Proofs.Walk.AffineEnvironment.Slope
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The massive voltage in an environment: proof

Target `HDHC.AffineEnvironment.Stmt`. Stationarity comes from the shift of the walk; the moments
from the samplewise bounds (5.11)-s and the moments of the weights; the mean of `φ_t` from
stationary integration by parts with `ψ = 1`; the bound of `|p|²` from the means of `u_t` on
opposite faces of `C_0`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

namespace WalkW7

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst}
  {K U t : ℝ}

/-- `u_t` in the shifted sample. -/
theorem volt_shiftSample (hrange : WalkRange.Stmt) (hgn : GlobalNetwork.Stmt) (hd : 1 ≤ d)
    (hm : ∀ a x y, E.mass (shiftSample a x) y = E.mass x (shiftContact a y)) {c : ℝ} {k : ℕ}
    {x : Sample d S} (hA : IsNetworkField U c E.rateBound (E.field x) (E.weights x))
    (hsm : IsSpeedMass c k (E.field x) (E.weights x) (E.mass x)) (ht : 1 ≤ t) (p : Vec d)
    (a : Fin d → ℤ) (y : Contact d n) :
    E.volt p t (shiftSample a x) y = E.volt p t x (shiftContact a y) - vecDot p (intVec a) := by
  have hW : (E.walk t x).IsAdmissible :=
    fieldWalk_isAdmissible hgn hd hA hsm (by linarith)
  have hfin : (E.walk t x).lresolvent (fun y => ENNReal.ofReal |vecDot p y.point|)
      (shiftContact a y) < ∞ :=
    lresolvent_abs_vecDot_lt_top hrange hd hA hsm ht p _
  have hadd : ∀ u v : Vec d, vecDot p (u + v) = vecDot p u + vecDot p v := fun u v => by
    simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  set Φ : List (WalkStep (Fin d → ℤ) (Contact d n)) → ℝ := fun l =>
    vecDot p (WalkPath.endpoint (shiftContact a y) l).point - vecDot p (intVec a) with hΦ
  have h1 : (fun l => vecDot p (WalkPath.endpoint y l).point) =
      fun l => Φ (shiftPathEquiv a l) := by
    funext l
    simp only [hΦ, endpoint_shiftPath, point_shiftContact, hadd]
    ring
  change (E.walk t (shiftSample a x)).expect y (fun l => vecDot p (WalkPath.endpoint y l).point) =
    _
  rw [h1, expect_shiftSample hm]
  exact expect_sub_const hW
    (Φ := fun l => vecDot p (WalkPath.endpoint (shiftContact a y) l).point) hfin.ne _

theorem corr_shiftSample (hrange : WalkRange.Stmt) (hgn : GlobalNetwork.Stmt) (hd : 1 ≤ d)
    (hE : E.IsEnvironment s K U) (ht : 1 ≤ t) (p : Vec d) :
    IsStationaryFun E.law (E.corr p t) := by
  intro a
  filter_upwards [ae_good hE] with x hx y
  have hadd : vecDot p (y.point + intVec a) = vecDot p y.point + vecDot p (intVec a) := by
    simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [WalkEnv.corr, WalkEnv.corr,
    volt_shiftSample hrange hgn hd hE.mass_shift hx.1 hx.2 ht, point_shiftContact, hadd]
  ring

theorem volt_stationaryDiff (hrange : WalkRange.Stmt) (hgn : GlobalNetwork.Stmt) (hd : 1 ≤ d)
    (hE : E.IsEnvironment s K U) (ht : 1 ≤ t) (p : Vec d) :
    HasStationaryDiff E.law (E.volt p t) := by
  intro a
  filter_upwards [ae_good hE] with x hx y y'
  rw [volt_shiftSample hrange hgn hd hE.mass_shift hx.1 hx.2 ht,
    volt_shiftSample hrange hgn hd hE.mass_shift hx.1 hx.2 ht]
  ring

/-- The bound `|p|² ≤ (2K)^c U 𝒟(u_t)` from the means on opposite faces. -/
theorem vecNormSq_le_integral (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (hU : 1 ≤ U)
    (p : Vec d) (v φ : Sample d S → Contact d n → ℝ)
    (hv : ∀ x y, v x y = φ x y + vecDot p y.point) (hφm : ∀ y, Measurable fun x => φ x y)
    (hφs : IsStationaryFun E.law φ) {b : ℝ} (hφb : ∀ᵐ x ∂E.law, ∀ y, |φ x y| ≤ b)
    (hint : Integrable (fun x => cellE (E.field x) 0 (v x)) E.law) :
    vecNormSq p ≤ (d * (2 * max s.c 1 * (2 * K) ^ max (s.cH (max s.c 1)) 0)) * U *
      ∫ x, cellE (E.field x) 0 (v x) ∂E.law := by
  have := hE.isProbabilityMeasure
  set c₁ := max s.c 1 with hc₁
  have h1c : 1 ≤ c₁ := le_max_right _ _
  have hc0 : 0 ≤ c₁ := zero_le_one.trans h1c
  set e : Sample d S → ℝ := fun x => cellE (E.field x) 0 (v x) with he
  set h : Sample d S → ℝ := fun x => E.weights x 0 ^ c₁ with hh
  set M : ℝ := (2 * K) ^ max (s.cH c₁) 0 with hM
  have hM0 : 0 ≤ M := Real.rpow_nonneg (by linarith) _
  have hhm : Measurable h := (measurable_weights hE 0).pow_const _
  have hh0 : ∀ᵐ x ∂E.law, 0 ≤ h x := by
    filter_upwards [ae_good hE] with x hx
    exact Real.rpow_nonneg (zero_le_one.trans (hx.1.one_le_H 0)) _
  have hhl : ∫⁻ x, ENNReal.ofReal (h x) ∂E.law ≤ ENNReal.ofReal M := by
    have h2 : ∀ᵐ x ∂E.law, ENNReal.ofReal (h x) = ENNReal.ofReal (E.weights x 0) ^ c₁ := by
      filter_upwards [ae_good hE] with x hx
      rw [ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans (hx.1.one_le_H 0)) hc0]
    rw [lintegral_congr_ae h2]
    refine (lintegral_weights_rpow_le hE 0 h1c).trans (ENNReal.ofReal_le_ofReal ?_)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
  have hhi : Integrable h E.law :=
    (lintegral_ofReal_ne_top_iff_integrable hhm.aestronglyMeasurable hh0).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhl)
  have hhint : ∫ x, h x ∂E.law ≤ M := by
    rw [integral_eq_lintegral_of_nonneg_ae hh0 hhm.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hhl).trans (ENNReal.toReal_ofReal hM0).le
  have he0 : 0 ≤ ∫ x, e x ∂E.law := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_good hE] with x hx
    exact cellE_nonneg (hx.1.regular 0).isNetwork _
  have hcomp : ∀ i, p i ^ 2 ≤ 2 * c₁ * U * M * ∫ x, e x ∂E.law := by
    intro i
    set Δ : Sample d S → ℝ := fun x => faceDiff i (cellVolt (v x) 0) with hΔ
    set δ : Sample d S → ℝ := fun x => faceDiff i (cellVolt (φ x) 0) with hδ
    have hsplit : ∀ x, Δ x = p i + δ x := by
      intro x
      have h2 : cellVolt (v x) (0 : Fin d → ℤ) =
          fun a => cellVolt (φ x) (0 : Fin d → ℤ) a + vecDot p a.point := by
        funext a
        have h3 : (glue (0 : Fin d → ℤ) a).point = a.point := by
          rw [glue_point]
          have : intVec (0 : Fin d → ℤ) = 0 := by funext j; simp [intVec]
          rw [this, zero_add]
        simp only [cellVolt, hv, h3]
      simp only [hΔ, hδ, h2]
      rw [faceDiff_add, faceDiff_vecDot_point, add_comm]
    -- the corrector has mean difference zero
    have hφi : ∀ y, Integrable (fun x => φ x y) E.law := fun y =>
      Integrable.of_bound (hφm y).aestronglyMeasurable b (hφb.mono fun x hx => hx y)
    have hδi : Integrable δ E.law := by
      simp only [hδ, faceDiff, cellVolt]
      exact integrable_finsetSum _ fun idx _ => ((hφi _).sub (hφi _)).const_mul _
    have hδ0 : ∫ x, δ x ∂E.law = 0 := by
      simp only [hδ, faceDiff, cellVolt]
      have hdi : ∀ y y', Integrable (fun x => φ x y - φ x y') E.law := fun y y' =>
        (hφi y).sub (hφi y')
      rw [integral_finsetSum _ fun idx _ => (hdi _ _).const_mul _]
      refine Finset.sum_eq_zero fun idx _ => ?_
      rw [integral_const_mul, integral_sub (hφi _) (hφi _), glue_positive (0 : Fin d → ℤ) ⟨i, idx⟩,
        glue_negative (0 : Fin d → ℤ) ⟨i, idx⟩]
      have h2 : ∫ x, φ x (0 - Pi.single i 1, ⟨i, idx⟩) ∂E.law = ∫ x, φ x (0, ⟨i, idx⟩) ∂E.law := by
        refine Eq.trans ?_ (integral_comp_shift hE (0 - Pi.single i 1)
          (hφm (0, ⟨i, idx⟩)).aestronglyMeasurable)
        refine integral_congr_ae ((hφs (0 - Pi.single i 1)).mono fun x hx => ?_)
        dsimp only
        rw [hx]
        exact congrArg _ (Prod.ext (by simp [shiftContact]) rfl)
      rw [h2, sub_self, mul_zero]
    have hΔi : Integrable Δ E.law := by
      rw [show Δ = fun x => p i + δ x from funext hsplit]
      exact (integrable_const _).add hδi
    have hΔ0 : ∫ x, Δ x ∂E.law = p i := by
      simp only [hsplit]
      rw [integral_add (integrable_const _) hδi, hδ0]
      simp
    have hpt : ∀ᵐ x ∂E.law, Δ x ^ 2 ≤ 2 * c₁ * U * h x * e x := by
      filter_upwards [ae_good hE] with x hx
      have h2 := (hx.1.regular 0).bounds.mean (cellVolt (v x) 0)
      have h3 := faceDiff_sq_le i
        (fun a => cellVolt (v x) (0 : Fin d → ℤ) a - areaMean (cellVolt (v x) 0))
      rw [faceDiff_sub_const] at h3
      refine h3.trans ((mul_le_mul_of_nonneg_left h2 zero_le_two).trans_eq ?_)
      simp only [hh, he, cellE]
      ring
    have hquad : ∀ r : ℝ, 0 ≤ (2 * c₁ * U * ∫ x, h x ∂E.law) * (r * r) + (-2 * p i) * r +
        ∫ x, e x ∂E.law := by
      intro r
      have h2 : ∀ᵐ x ∂E.law, 2 * r * Δ x ≤ r ^ 2 * (2 * c₁ * U) * h x + e x := by
        filter_upwards [hpt, hh0, ae_good hE] with x hx hx0 hg
        have he' : 0 ≤ e x := cellE_nonneg (hg.1.regular 0).isNetwork _
        have hG : 0 ≤ 2 * c₁ * U * h x := by
          have : 0 ≤ U := zero_le_one.trans hU
          positivity
        have hsum : 0 ≤ r ^ 2 * (2 * c₁ * U * h x) + e x :=
          add_nonneg (mul_nonneg (sq_nonneg _) hG) he'
        have h4 : (2 * r * Δ x) ^ 2 ≤ (r ^ 2 * (2 * c₁ * U * h x) + e x) ^ 2 := by
          have h5 := mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
            (sq_nonneg r))
          nlinarith [sq_nonneg (r ^ 2 * (2 * c₁ * U * h x) - e x)]
        have h6 := (abs_le_of_sq_le_sq' h4 hsum).2
        linear_combination h6
      have h7 := integral_mono_ae (hΔi.const_mul (2 * r))
        ((hhi.const_mul (r ^ 2 * (2 * c₁ * U))).add hint) h2
      simp only [Pi.add_apply] at h7
      rw [integral_const_mul, integral_add (hhi.const_mul _) hint, integral_const_mul, hΔ0] at h7
      linear_combination h7
    have h8 := discrim_le_zero hquad
    rw [discrim] at h8
    have h9 : 2 * c₁ * U * (∫ x, h x ∂E.law) * ∫ x, e x ∂E.law ≤
        2 * c₁ * U * M * ∫ x, e x ∂E.law := by
      have : 0 ≤ 2 * c₁ * U := by
        have : 0 ≤ U := zero_le_one.trans hU
        positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhint this) he0
    nlinarith
  have hsum : vecNormSq p = ∑ i, p i ^ 2 := by
    simp only [vecNormSq, vecDot, sq]
  rw [hsum]
  refine (Finset.sum_le_sum fun i _ => hcomp i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end WalkW7

open WalkW7 in
theorem AffineEnvironment.proof_of (hrange : WalkRange.Stmt) (hres : WalkResolvent.Stmt)
    (hce : CellEnergyBound.Stmt) (hgn : GlobalNetwork.Stmt) (hpv : PlateVoltage.Stmt)
    (hmeas : WalkMeasurable.Stmt) : AffineEnvironment.Stmt := by
  intro d s hd
  set c₁ := max s.c 1 with hc₁
  have h1c : 1 ≤ c₁ := le_max_right _ _
  have hc0 : 0 ≤ c₁ := zero_le_one.trans h1c
  obtain ⟨cφ, hcφ, hφ⟩ := abs_affineCorr_le hrange hgn hd
  obtain ⟨ce, k', h1ce, hcell⟩ := cellE_affineVolt_le hrange hres hce hgn hpv hd c₁ s.k h1c
  have hce0 : 0 ≤ ce := zero_le_one.trans h1ce
  set A : ℝ := ce * ((2 * k' + 1) ^ d : ℕ) with hA
  set B : ℝ := cφ ^ 2 * c₁ * ((2 * s.k + 1) ^ d : ℕ) with hB
  have hA0 : 0 ≤ A := mul_nonneg hce0 (Nat.cast_nonneg _)
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (sq_nonneg _) hc0) (Nat.cast_nonneg _)
  set C : ℝ := d * (2 * c₁) with hC
  have hC0 : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  set eC : ℝ := max (s.cH c₁) 0 with heC
  set e₁ : ℝ → ℝ := fun q => max (s.cH (ce * q)) 0 with he₁
  set e₂ : ℝ → ℝ := fun q => max (s.cH (c₁ * q)) 0 with he₂
  refine ⟨2 * C + eC, fun q => 2 * (A + B) + e₁ q + e₂ q, ?_⟩
  intro n S _ _ E K U hK hU hE p t ht
  have := hE.isProbabilityMeasure
  have ht0 : 0 ≤ t := by linarith
  have h2K : 2 ≤ 2 * K := by linarith
  set P : ℝ := √(vecNormSq p) with hP
  have hP2 : P ^ 2 = vecNormSq p := by
    refine Real.sq_sqrt ?_
    unfold vecNormSq vecDot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hvm := measurable_volt hmeas hE p t
  have hφm : ∀ y, Measurable fun x => E.corr p t x y := fun y => (hvm y).sub measurable_const
  have hstat := corr_shiftSample hrange hgn hd hE ht p
  have hdiff := volt_stationaryDiff hrange hgn hd hE ht p
  set b : ℝ := cφ * t * P with hb
  have hφb : ∀ᵐ x ∂E.law, ∀ y, |E.corr p t x y| ≤ b := by
    filter_upwards [ae_good hE] with x hx y
    exact hφ n s.k U E.rateBound c₁ c₁ (E.field x) (E.weights x) (E.mass x) hx.1 hx.2 t ht p y
  -- the mass of `P₀`
  have hmi := integrable_faceSum_mass hE hK
  have hfm : Measurable fun x => faceSum 0 fun y => E.mass x y * E.corr p t x y := by
    simp only [faceSum]
    exact Finset.measurable_sum _ fun y _ => (hE.measurable_mass _).mul (hφm _)
  have hfi : Integrable (fun x => faceSum 0 fun y => E.mass x y * E.corr p t x y) E.law := by
    refine (hmi.const_mul b).mono' hfm.aestronglyMeasurable ?_
    filter_upwards [hφb, ae_good hE] with x hx hg
    rw [Real.norm_eq_abs, faceSum, faceSum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    have hm0 := mass_nonneg_of_speedMass hg.2 (0, y)
    rw [abs_mul, abs_of_nonneg hm0, mul_comm b]
    exact mul_le_mul_of_nonneg_left (hx _) hm0
  -- the moments
  have hbound : ∀ q : ℝ, 1 ≤ q →
      lqNorm q (fun x => ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t x))) E.law +
          lqNorm q (fun x => ENNReal.ofReal
            (faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2)) E.law ≤
        ENNReal.ofReal ((2 * K) ^ (2 * (A + B) + e₁ q + e₂ q) * t ^ 2 * vecNormSq p) := by
    intro q hq
    have h1 : ∀ᵐ x ∂E.law, ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t x)) ≤
        ENNReal.ofReal (ce * t ^ 2 * P ^ 2) * weightMax E k' ce x := by
      filter_upwards [ae_good hE] with x hx
      obtain ⟨h, hwb, ⟨z, hz⟩, hle⟩ := exists_weightBound E k' hce0 x
        fun z => zero_le_one.trans (hx.1.one_le_H z)
      have h2 := hcell n U E.rateBound (E.field x) (E.weights x) (E.mass x) hx.1 hx.2 t p 0 h ht
        hwb
      refine (ENNReal.ofReal_le_ofReal h2).trans ?_
      have h3 : 0 ≤ h ^ ce :=
        Real.rpow_nonneg (hz ▸ zero_le_one.trans (hx.1.one_le_H z)) _
      have h4 : ce * h ^ ce * t ^ 2 * vecNormSq p = ce * t ^ 2 * P ^ 2 * h ^ ce := by
        rw [hP2]; ring
      rw [h4, ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_right hle _
    have h5 : ∀ᵐ x ∂E.law, ENNReal.ofReal
          (faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2) ≤
        ENNReal.ofReal (b ^ 2 * c₁) * weightMax E s.k c₁ x := by
      filter_upwards [ae_good hE, hφb] with x hx hb'
      obtain ⟨h, hwb, -, hle⟩ := exists_weightBound E s.k hc0 x
        fun z => zero_le_one.trans (hx.1.one_le_H z)
      have h6 : (faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2) ≤
          b ^ 2 * (c₁ * h ^ c₁) := by
        refine le_trans ?_
          (mul_le_mul_of_nonneg_left (hx.2.mass_le 0 h hwb) (sq_nonneg b))
        rw [faceSum, faceSum, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        have hm0 := mass_nonneg_of_speedMass hx.2 (0, y)
        rw [mul_comm (b ^ 2), ← sq_abs (E.corr p t x _)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hb' _) 2) hm0
      refine (ENNReal.ofReal_le_ofReal h6).trans ?_
      rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hc0)]
      exact mul_le_mul_right hle _
    have h7 := (lqNorm_le_of_ae_le hq (measurable_weightMax hE _ _) h1).trans
      (mul_le_mul_right (lqNorm_weightMax_le hE hK k' h1ce hq) _)
    have h8 := (lqNorm_le_of_ae_le hq (measurable_weightMax hE _ _) h5).trans
      (mul_le_mul_right (lqNorm_weightMax_le hE hK s.k h1c hq) _)
    refine (add_le_add h7 h8).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul
      (mul_nonneg (sq_nonneg _) hc0), ← ENNReal.ofReal_add]
    rotate_left
    · have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * K) (max (s.cH (ce * q)) 0)
      positivity
    · have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * K) (max (s.cH (c₁ * q)) 0)
      positivity
    refine ENNReal.ofReal_le_ofReal ?_
    have h9 := add_mul_rpow_le h2K hA0 hB0 (le_max_right (s.cH (ce * q)) 0)
      (le_max_right (s.cH (c₁ * q)) 0)
    have h10 := mul_le_mul_of_nonneg_right h9 (mul_nonneg (sq_nonneg t) (sq_nonneg P))
    rw [← hP2]
    simp only [he₁, he₂]
    refine le_trans (le_of_eq ?_) (h10.trans_eq (by ring))
    rw [hA, hB, hb]
    ring
  have h1 := hbound 1 le_rfl
  rw [lqNorm_one, lqNorm_one] at h1
  have h1' := h1.trans_lt ENNReal.ofReal_lt_top
  rw [ENNReal.add_lt_top] at h1'
  have hDfin : E.meanEnergy (E.volt p t) < ∞ := h1'.1
  have hslope : E.slopeEnergy p t < ∞ :=
    ENNReal.add_lt_top.2 ⟨hDfin, ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1'.2⟩
  -- measurability and integrability of the energy of `C₀`
  have hem : Measurable fun x => cellE (E.field x) 0 (E.volt p t x) := by
    simp only [cellE, energy, pairing_eq_dotProduct, dotProduct, mulVec, cellVolt]
    refine Finset.measurable_sum _ fun a _ => (hvm _).mul
      (Finset.measurable_sum _ fun c _ => ?_)
    exact (measurable_map_entry hE 0 a c).mul (hvm _)
  have he0 : ∀ᵐ x ∂E.law, 0 ≤ cellE (E.field x) 0 (E.volt p t x) := by
    filter_upwards [ae_good hE] with x hx
    exact cellE_nonneg (hx.1.regular 0).isNetwork _
  have hei : Integrable (fun x => cellE (E.field x) 0 (E.volt p t x)) E.law :=
    (lintegral_ofReal_ne_top_iff_integrable hem.aestronglyMeasurable he0).1 hDfin.ne
  refine ⟨hφm, hstat, hdiff, ⟨b, hφb⟩, hfi, ?_, hslope, ?_, hbound⟩
  · -- the mean of the corrector
    have hv2 : ∀ a a', MemLp (fun x => cellVolt (E.volt p t x) 0 a -
        cellVolt (E.volt p t x) 0 a') 2 E.law := by
      intro a a'
      refine MemLp.of_bound ((hvm _).sub (hvm _)).aestronglyMeasurable
        (b + b + |vecDot p (glue 0 a : Contact d n).point -
          vecDot p (glue 0 a' : Contact d n).point|) ?_
      filter_upwards [hφb] with x hx
      have h2 : cellVolt (E.volt p t x) 0 a - cellVolt (E.volt p t x) 0 a' =
          E.corr p t x (glue 0 a) - E.corr p t x (glue 0 a') +
            (vecDot p (glue 0 a : Contact d n).point -
              vecDot p (glue 0 a' : Contact d n).point) := by
        simp only [cellVolt, WalkEnv.corr]; ring
      rw [Real.norm_eq_abs, h2]
      exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add (hx _) (hx _))) le_rfl)
    have hparts := ((StationaryParts.proof_of hgn) d s hd n S E K U hK hU hE (fun _ _ => 1)
      (fun _ => memLp_const 1) (fun _ => ae_of_all _ fun _ _ => rfl)).2 (E.volt p t) hdiff hv2
    have hzero : ∫ x, (E.map (x 0) *ᵥ cellVolt (E.volt p t x) 0) ⬝ᵥ
        cellVolt (fun _ : Contact d n => (1 : ℝ)) 0 ∂E.law = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_isNetwork hE] with x hx
      have h2 : ∀ w : Terminal d n → ℝ, (E.map (x 0) *ᵥ w) ⬝ᵥ (fun _ => (1 : ℝ)) = 0 := by
        intro w
        simp only [dotProduct, mulVec, mul_one]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun c _ => by rw [← Finset.sum_mul, (hx 0).col_sum, zero_mul]
      exact h2 _
    have hop : (fun x => faceSum 0 fun y =>
          (1 : ℝ) * (globalNet (E.field x)).op (E.volt p t x) y) =ᵐ[E.law]
        fun x => -t⁻¹ * faceSum 0 fun y => E.mass x y * E.corr p t x y := by
      filter_upwards [ae_good hE] with x hx
      rw [faceSum, faceSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h2 := op_affineVolt hrange hres hgn hd hx.1 hx.2 ht p (0, y)
      change (globalNet (E.field x)).op (E.volt p t x) (0, y) =
        -(t⁻¹ * E.mass x (0, y) * E.corr p t x (0, y)) at h2
      rw [h2]
      ring
    have h3 := hparts.2
    rw [hzero, integral_congr_ae hop, integral_const_mul] at h3
    have ht' : -t⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero (by linarith))
    exact (mul_eq_zero.1 h3).resolve_left ht'
  · -- the bound of the slope
    have h2 := vecNormSq_le_integral hE hK hU p (E.volt p t) (E.corr p t)
      (fun x y => by simp only [WalkEnv.corr, sub_add_cancel]) hφm hstat hφb hei
    have h3 : (d * (2 * max s.c 1 * (2 * K) ^ max (s.cH (max s.c 1)) 0) : ℝ) ≤
        (2 * K) ^ (2 * C + eC) := by
      have h4 := add_mul_rpow_le (y := 0) h2K hC0 le_rfl (le_max_right (s.cH c₁) 0) le_rfl
      rw [zero_mul, add_zero, add_zero, add_zero, ← heC] at h4
      refine le_trans (le_of_eq ?_) h4
      rw [hC]; ring
    have hD : E.meanEnergy (E.volt p t) =
        ENNReal.ofReal (∫ x, cellE (E.field x) 0 (E.volt p t x) ∂E.law) :=
      (ofReal_integral_eq_lintegral_ofReal hei he0).symm
    have h5 : vecNormSq p ≤ ((2 * K) ^ (2 * C + eC) * U) *
        ∫ x, cellE (E.field x) 0 (E.volt p t x) ∂E.law :=
      h2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h3 (zero_le_one.trans hU)) (integral_nonneg_of_ae he0))
    refine (ENNReal.ofReal_le_ofReal h5).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (zero_le_one.trans hU)), ← hD]
    exact mul_le_mul_right le_self_add _

end HDHC
