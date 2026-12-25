import HDHCPlane.Proofs.Iteration.Mean.Samples
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# `𝔼 ∫_{C_0} v · w = 0`

The first half of the proof of Lemma `l:orth`. With `v = V_r e = ∇Φ` and `w = W_r e = R ∇Ψ`,
integration by parts against a cutoff `χ_ρ` gives `∫ χ_ρ v · w = -∫ (Φ - Φ(0)) ∇χ_ρ · w`; the right
side has expectation `O(ρ^{2-α})` by the oscillation bound, and the left side is `ρ² (∫ χ) ∫_{C_0} 𝔼
v · w + O(ρ)` by periodicity.
-/

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace HDHC.Plane.P11

/-! ## Integration by parts for a Jacobian -/

theorem grad_apply (f : Vec 2 → ℝ) (x : Vec 2) (i : Fin 2) :
    grad f x i = fderiv ℝ f x (Pi.single i 1) := rfl

theorem integral_fderiv_apply_eq_zero {f : Vec 2 → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : Vec 2) : ∫ x, fderiv ℝ f x v = 0 := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hi : Integrable (fun x => fderiv ℝ f x v) :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Vec 2 => (1 : ℝ)) (g := f) (v := v)
    (by simp) (by simpa using hi) (by simpa using hfi)
    (fun _ _ => differentiableAt_const _) (fun x _ => hd x)
  simpa using h

/-- `∫ χ (∂₁Φ ∂₀Ψ - ∂₀Φ ∂₁Ψ) = -∫ (Φ - k) (∂₁χ ∂₀Ψ - ∂₀χ ∂₁Ψ)`. -/
theorem integral_jacobian {χ Φ Ψ : Vec 2 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ) (k : ℝ) :
    ∫ y, χ y * (grad Φ y 0 * -grad Ψ y 1 + grad Φ y 1 * grad Ψ y 0) =
      -∫ y, (Φ y - k) * (grad χ y 0 * -grad Ψ y 1 + grad χ y 1 * grad Ψ y 0) := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hd (f : Vec 2 → ℝ) (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
    (hf.of_le h1).differentiable one_ne_zero
  have hdΨ (i : Fin 2) : ContDiff ℝ 1 fun y => grad Ψ y i := by
    simp only [grad_apply]
    exact ((hΨ.of_le h2).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  set G : Fin 2 → Vec 2 → ℝ := fun i y => χ y * (Φ y - k) * grad Ψ y i with hG
  have hG1 (i : Fin 2) : ContDiff ℝ 1 (G i) :=
    ((hχ.of_le h1).mul ((hΦ.of_le h1).sub contDiff_const)).mul (hdΨ i)
  have hGc (i : Fin 2) : HasCompactSupport (G i) := (hc.mul_right).mul_right
  have hder (i j : Fin 2) (y : Vec 2) : fderiv ℝ (G i) y (Pi.single j 1) =
      χ y * (Φ y - k) * fderiv ℝ (fun z => grad Ψ z i) y (Pi.single j 1) +
        grad Ψ y i * (χ y * grad Φ y j + (Φ y - k) * grad χ y j) := by
    have a : HasFDerivAt χ (fderiv ℝ χ y) y := (hd χ hχ y).hasFDerivAt
    have b : HasFDerivAt (fun z => Φ z - k) (fderiv ℝ Φ y) y :=
      (hd Φ hΦ y).hasFDerivAt.sub_const k
    have c : HasFDerivAt (fun z => grad Ψ z i) (fderiv ℝ (fun z => grad Ψ z i) y) y :=
      ((hdΨ i).differentiable one_ne_zero y).hasFDerivAt
    have h : HasFDerivAt (G i) _ y := (a.mul b).mul c
    rw [h.fderiv]
    simp [grad_apply]
    ring
  have hsymm (y : Vec 2) : fderiv ℝ (fun z => grad Ψ z 0) y (Pi.single 1 1) =
      fderiv ℝ (fun z => grad Ψ z 1) y (Pi.single 0 1) := by
    have hD : DifferentiableAt ℝ (fderiv ℝ Ψ) y :=
      (((hΨ.of_le h2).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) y
    have e (i : Fin 2) (v : Vec 2) : fderiv ℝ (fun z => grad Ψ z i) y v =
        fderiv ℝ (fderiv ℝ Ψ) y v (Pi.single i 1) := by
      simp only [grad_apply]
      rw [fderiv_clm_apply hD (differentiableAt_const _)]
      simp
    rw [e, e]
    have hC2 : ContDiffAt ℝ 2 Ψ y := (hΨ.of_le h2).contDiffAt
    exact (hC2.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])).eq _ _
  have hpt (y : Vec 2) : fderiv ℝ (G 0) y (Pi.single 1 1) - fderiv ℝ (G 1) y (Pi.single 0 1) =
      χ y * (grad Φ y 0 * -grad Ψ y 1 + grad Φ y 1 * grad Ψ y 0) +
        (Φ y - k) * (grad χ y 0 * -grad Ψ y 1 + grad χ y 1 * grad Ψ y 0) := by
    rw [hder, hder, hsymm]
    ring
  have hi (i j : Fin 2) : Integrable fun y => fderiv ℝ (G i) y (Pi.single j 1) :=
    (((hG1 i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hGc i).fderiv_apply ℝ _)
  have hz : ∫ y, (fderiv ℝ (G 0) y (Pi.single 1 1) - fderiv ℝ (G 1) y (Pi.single 0 1)) = 0 := by
    rw [integral_sub (hi 0 1) (hi 1 0), integral_fderiv_apply_eq_zero (hG1 0) (hGc 0),
      integral_fderiv_apply_eq_zero (hG1 1) (hGc 1), sub_zero]
  have hcg (f : Vec 2 → ℝ) (hf : ContDiff ℝ ∞ f) (i : Fin 2) : Continuous fun y => grad f y i := by
    simp only [grad_apply]
    exact ((hf.of_le h1).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcgc (i : Fin 2) : HasCompactSupport fun y => grad χ y i := by
    simp only [grad_apply]
    exact hc.fderiv_apply ℝ _
  have hi1 : Integrable fun y =>
      χ y * (grad Φ y 0 * -grad Ψ y 1 + grad Φ y 1 * grad Ψ y 0) :=
    (hχ.continuous.mul (((hcg Φ hΦ 0).mul (hcg Ψ hΨ 1).neg).add
      ((hcg Φ hΦ 1).mul (hcg Ψ hΨ 0)))).integrable_of_hasCompactSupport hc.mul_right
  have hi2 : Integrable fun y =>
      (Φ y - k) * (grad χ y 0 * -grad Ψ y 1 + grad χ y 1 * grad Ψ y 0) := by
    refine ((hΦ.continuous.sub continuous_const).mul (((hcg χ hχ 0).mul (hcg Ψ hΨ 1).neg).add
      ((hcg χ hχ 1).mul (hcg Ψ hΨ 0)))).integrable_of_hasCompactSupport ?_
    exact (((hcgc 0).mul_right).add ((hcgc 1).mul_right)).mul_left
  simp only [hpt] at hz
  rw [integral_add hi1 hi2] at hz
  linarith

/-! ## The limit over large cutoffs -/

/-- The cutoff: one on the ball of radius one, supported in the ball of radius two. -/
noncomputable def cut : ContDiffBump (0 : Vec 2) := ⟨1, 2, one_pos, one_lt_two⟩

/-- `χ_ρ(y) = χ(y / ρ)`. -/
noncomputable def cutAt (ρ : ℝ) (y : Vec 2) : ℝ := cut (ρ⁻¹ • y)

theorem contDiff_cutAt (ρ : ℝ) : ContDiff ℝ ∞ (cutAt ρ) :=
  cut.contDiff.comp (contDiff_id.const_smul _)

theorem cutAt_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {y : Vec 2} (hy : 2 * ρ < ‖y‖) : cutAt ρ y = 0 := by
  have h : ρ⁻¹ • y ∉ Function.support cut := by
    rw [cut.support_eq, mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le,
      not_lt, le_inv_mul_iff₀ hρ, mul_comm]
    exact hy.le
  exact Function.notMem_support.1 h

theorem hasCompactSupport_cutAt {ρ : ℝ} (hρ : 0 < ρ) : HasCompactSupport (cutAt ρ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec 2) (2 * ρ)) fun y hy => ?_
  exact cutAt_eq_zero hρ (by simpa [not_le] using hy)

theorem integrable_cutAt {ρ : ℝ} (hρ : 0 < ρ) : Integrable (cutAt ρ) :=
  (contDiff_cutAt ρ).continuous.integrable_of_hasCompactSupport (hasCompactSupport_cutAt hρ)

theorem integral_cutAt {ρ : ℝ} (hρ : 0 < ρ) : ∫ y, cutAt ρ y = ρ ^ 2 * ∫ y, cut y := by
  unfold cutAt
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun y => cut y) hρ.le,
    Module.finrank_fin_fun, smul_eq_mul]

theorem exists_lipschitz_cutAt :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ ρ : ℝ, 0 < ρ →
      (∀ x z : Vec 2, |cutAt ρ (x - z) - cutAt ρ x| ≤ L / ρ * ‖z‖) ∧
      ∀ (x : Vec 2) (j : Fin 2), |grad (cutAt ρ) x j| ≤ L / ρ := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport cut.hasCompactSupport
    (cut.contDiff (n := 1)) one_ne_zero
  refine ⟨C, C.coe_nonneg, fun ρ hρ => ?_⟩
  have hL : LipschitzWith (Real.toNNReal (C / ρ)) (cutAt ρ) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (div_nonneg C.coe_nonneg hρ.le)]
    refine (hC.dist_le_mul _ _).trans (le_of_eq ?_)
    rw [dist_smul₀, norm_inv, Real.norm_of_nonneg hρ.le]
    ring
  have hco : ((Real.toNNReal (C / ρ) : NNReal) : ℝ) = C / ρ :=
    Real.coe_toNNReal _ (div_nonneg C.coe_nonneg hρ.le)
  constructor
  · intro x z
    have h := hL.dist_le_mul (x - z) x
    rwa [Real.dist_eq, hco, dist_eq_norm, sub_sub_cancel_left, norm_neg] at h
  · intro x j
    have h := norm_fderiv_le_of_lipschitz ℝ hL (x₀ := x)
    rw [hco] at h
    rw [grad_apply, ← Real.norm_eq_abs]
    refine ((fderiv ℝ (cutAt ρ) x).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one]
    exact h

theorem volume_real_closedBall {R : ℝ} (hR : 0 ≤ R) :
    volume.real (Metric.closedBall (0 : Vec 2) R) = (2 * R) ^ 2 := by
  rw [measureReal_def, Real.volume_pi_closedBall _ hR, Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)]

/-- A bounded periodic function whose integrals against `χ_ρ` are `O(ρ^{2-α})` has mean zero. -/
theorem setIntegral_cell_eq_zero_of_cutoff {f : Vec 2 → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hper : IsPeriodic f) {α A R₀ : ℝ} (hα : 0 < α)
    (h : ∀ ρ, R₀ ≤ ρ → |∫ y, cutAt ρ y * f y| ≤ A * ρ ^ (2 - α)) : ∫ y in cell, f y = 0 := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_cutAt
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set F₀ := ∫ y in cell, f y with hF₀
  set I₀ := ∫ y, cut y with hI₀
  have hI : 0 < I₀ := cut.integral_pos
  have hbound : ∀ᶠ ρ : ℝ in atTop, I₀ * |F₀| ≤ 36 * B * L * ρ⁻¹ + A * ρ ^ (-α) := by
    filter_upwards [eventually_ge_atTop (max 1 R₀)] with ρ hρ
    have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ
    have hρ0 : 0 < ρ := one_pos.trans_le hρ1
    have hχ : Integrable (cutAt ρ) := integrable_cutAt hρ0
    have hχf : Integrable (fun x => cutAt ρ x * f x) :=
      hχ.mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hB)
    have hχz (z : Vec 2) : Integrable (fun x => cutAt ρ (x - z) * f x) :=
      (hχ.comp_sub_right z).mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hB)
    have hprod : Integrable (fun p : Vec 2 × Vec 2 => cutAt ρ p.1 * f (p.1 + p.2))
        (volume.prod (volume.restrict cell)) := by
      have h1 := hχ.mul_prod (integrable_const (μ := volume.restrict cell) (1 : ℝ))
      simp only [mul_one] at h1
      exact h1.mul_bdd (hf.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
        (Eventually.of_forall fun p => hB _)
    have hshift (z : Vec 2) : ∫ x, cutAt ρ x * f (x + z) = ∫ x, cutAt ρ (x - z) * f x := by
      rw [← integral_add_right_eq_self (μ := volume) (fun x => cutAt ρ (x - z) * f x) z]
      simp only [add_sub_cancel_right]
    have h1 : ρ ^ 2 * I₀ * F₀ = ∫ z in cell, ∫ x, cutAt ρ (x - z) * f x := by
      rw [hI₀, ← integral_cutAt hρ0, ← integral_mul_const]
      have e (x : Vec 2) : cutAt ρ x * F₀ = ∫ z in cell, cutAt ρ x * f (x + z) := by
        rw [integral_const_mul, setIntegral_cell_translate hf hB hper x]
      simp only [e]
      rw [integral_integral_swap (f := fun x z => cutAt ρ x * f (x + z)) hprod]
      simp only [hshift]
    have h2 : ∫ x, cutAt ρ x * f x = ∫ _ in cell, ∫ x, cutAt ρ x * f x := by
      rw [integral_const, probReal_univ, one_smul]
    have hzi : Integrable (fun z => ∫ x, cutAt ρ (x - z) * f x) (volume.restrict cell) := by
      have := hprod.integral_prod_right
      simpa only [hshift] using this
    have hdiff : |ρ ^ 2 * I₀ * F₀ - ∫ x, cutAt ρ x * f x| ≤ 36 * B * L * ρ := by
      have hsub : ρ ^ 2 * I₀ * F₀ - ∫ x, cutAt ρ x * f x =
          ∫ z in cell, ((∫ x, cutAt ρ (x - z) * f x) - ∫ x, cutAt ρ x * f x) := by
        rw [integral_sub hzi (integrable_const _), ← h1, ← h2]
      rw [hsub, ← Real.norm_eq_abs]
      have hae : ∀ᵐ z ∂volume.restrict cell,
          ‖(∫ x, cutAt ρ (x - z) * f x) - ∫ x, cutAt ρ x * f x‖ ≤ 36 * B * L * ρ := by
        filter_upwards [ae_restrict_mem measurableSet_cell] with z hz
        have hzn : ‖z‖ ≤ 1 := by
          rw [cell_eq_pi] at hz
          refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
          have := hz i (mem_univ i)
          rw [Real.norm_eq_abs]
          exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
        rw [← integral_sub (hχz z) hχf]
        have hout (x : Vec 2) (hx : x ∉ Metric.closedBall (0 : Vec 2) (3 * ρ)) :
            cutAt ρ (x - z) * f x - cutAt ρ x * f x = 0 := by
          rw [mem_closedBall_zero_iff, not_le] at hx
          have a1 : 2 * ρ < ‖x‖ := by linarith
          have a2 : 2 * ρ < ‖x - z‖ := by
            have := norm_sub_norm_le x z
            linarith
          rw [cutAt_eq_zero hρ0 a1, cutAt_eq_zero hρ0 a2]
          ring
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
        refine (norm_setIntegral_le_of_norm_le_const (μ := volume)
          (C := L / ρ * B) measure_closedBall_lt_top fun x _ => ?_).trans (le_of_eq ?_)
        · rw [← sub_mul, norm_mul, Real.norm_eq_abs]
          refine mul_le_mul (((hL ρ hρ0).1 x z).trans ?_) (hB x) (norm_nonneg _)
            (div_nonneg hL0 hρ0.le)
          exact mul_le_of_le_one_right (div_nonneg hL0 hρ0.le) hzn
        · rw [volume_real_closedBall (by positivity)]
          field_simp
          ring
      have := norm_integral_le_of_norm_le_const hae
      rwa [probReal_univ, mul_one] at this
    have h3 := h ρ ((le_max_right _ _).trans hρ)
    have h4 : ρ ^ 2 * (I₀ * |F₀|) ≤ 36 * B * L * ρ + A * ρ ^ (2 - α) := by
      have e : ρ ^ 2 * (I₀ * |F₀|) = |ρ ^ 2 * I₀ * F₀| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg ρ) hI.le), mul_assoc]
      rw [e]
      have := abs_sub_abs_le_abs_sub (ρ ^ 2 * I₀ * F₀) (∫ x, cutAt ρ x * f x)
      linarith
    have e : ρ ^ (2 - α) = ρ ^ 2 * ρ ^ (-α) := by
      rw [sub_eq_add_neg, Real.rpow_add hρ0, Real.rpow_two]
    refine le_of_mul_le_mul_left (h4.trans (le_of_eq ?_)) (pow_pos hρ0 2)
    rw [e]
    field_simp
  have hlim : Tendsto (fun ρ : ℝ => 36 * B * L * ρ⁻¹ + A * ρ ^ (-α)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.const_mul (36 * B * L)).add
      ((tendsto_rpow_neg_atTop hα).const_mul A)
    simpa only [mul_zero, add_zero] using this
  have h0 : I₀ * |F₀| ≤ 0 := ge_of_tendsto hlim hbound
  have : |F₀| ≤ 0 := by
    by_contra hc
    exact absurd h0 (not_le.2 (mul_pos hI (not_le.1 hc)))
  exact abs_nonpos_iff.1 this

/-! ## The identity of the lemma -/

theorem integral_abs_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ a, |f a * g a| ∂μ ≤ √(∫ a, f a ^ 2 ∂μ) * √(∫ a, g a ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f) (g := g) Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg)
  have e (u : Ω → ℝ) : (∫ a, ‖u a‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = √(∫ a, u a ^ 2 ∂μ) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun a => by simp)
  rw [e, e] at h
  simpa only [abs_mul, Real.norm_eq_abs] using h

variable {P : Measure (CoeffSpace 2)} {D : HomData} {Λ α M' r : ℝ}

/-- `v · w`, with `v = V_r(y) e_i` and `w = W_r(y) e_i`. -/
noncomputable def cross (D : HomData) (r : ℝ) (i : Fin 2) (y : Vec 2) (a : CoeffSpace 2) : ℝ :=
  Vm D r y 0 i a * Wm D r y 0 i a + Vm D r y 1 i a * Wm D r y 1 i a

/-- `Φ(x) - Φ(0)`, with `Φ = φ_{e_i} * g_{r²}`, zero off `Ω₀`. -/
noncomputable def oscAt (D : HomData) (r : ℝ) (i : Fin 2) (x : Vec 2) : CoeffSpace 2 → ℝ :=
  D.Ω.indicator fun a => heat D.q (r ^ 2) ((D.phi a).valAt (Pi.single i 1)) x -
    heat D.q (r ^ 2) ((D.phi a).valAt (Pi.single i 1)) 0

/-- The integration by parts for one sample. -/
theorem integral_cutAt_mul_cross (F : Facts P D Λ) (hr : 0 < r) (i : Fin 2) {ρ : ℝ} (hρ : 0 < ρ)
    {a : CoeffSpace 2} (ha : a ∈ D.Ω) :
    ∫ y, cutAt ρ y * cross D r i y a =
      -∫ y, oscAt D r i y a * (grad (cutAt ρ) y 0 * Wm D r y 0 i a +
        grad (cutAt ρ) y 1 * Wm D r y 1 i a) := by
  have hq : IsShape D.q Λ := F.matrix.isShape
  have hHf := HeatPotential.proof Λ D.q (D.phi a) hq (F.growth a ha).1 i
  have hHs := HeatPotential.proof Λ D.q (D.sig a) hq (F.growth a ha).2 i
  have hsm (u : Vec 2 → ℝ) (hu : ContDiffOn ℝ ∞ (fun p : ℝ × Vec 2 => heat D.q p.1 u p.2)
      (Ioi 0 ×ˢ univ)) : ContDiff ℝ ∞ (heat D.q (r ^ 2) u) := by
    have h := hu.comp_contDiff (f := fun x : Vec 2 => ((r ^ 2 : ℝ), x))
      (contDiff_const.prodMk contDiff_id) fun x => ⟨pow_pos hr 2, mem_univ _⟩
    exact h
  have hΦ := hsm _ hHf.2.1
  have hΨ := hsm _ hHs.2.1
  have hV (y : Vec 2) (j : Fin 2) :
      Vm D r y j i a = grad (heat D.q (r ^ 2) ((D.phi a).val i)) y j := by
    rw [Vm, indicator_of_mem ha, hHf.2.2.2.1 r hr y j]
    rfl
  have hW (y : Vec 2) : Wm D r y 0 i a = -grad (heat D.q (r ^ 2) ((D.sig a).val i)) y 1 ∧
      Wm D r y 1 i a = grad (heat D.q (r ^ 2) ((D.sig a).val i)) y 0 := by
    have e (j : Fin 2) : Wm D r y j i a =
        rot j 0 * grad (heat D.q (r ^ 2) ((D.sig a).val i)) y 0 +
          rot j 1 * grad (heat D.q (r ^ 2) ((D.sig a).val i)) y 1 := by
      rw [Wm, indicator_of_mem ha, hHs.2.2.2.1 r hr y 0, hHs.2.2.2.1 r hr y 1]
      simp [HomData.W, Matrix.mul_apply, Fin.sum_univ_two]
    constructor
    · rw [e]; simp [rot]
    · rw [e]; simp [rot]
  have hO (y : Vec 2) : oscAt D r i y a = heat D.q (r ^ 2) ((D.phi a).val i) y -
      heat D.q (r ^ 2) ((D.phi a).val i) 0 := by
    have : (D.phi a).valAt (Pi.single i 1) = (D.phi a).val i := funext (valAt_single _ i)
    rw [oscAt, indicator_of_mem ha, this]
  simp only [cross, hV, fun y => (hW y).1, fun y => (hW y).2, hO]
  exact integral_jacobian (contDiff_cutAt ρ) (hasCompactSupport_cutAt hρ) hΦ hΨ _

/-- `∫_{C_0} 𝔼 v · w = 0`. -/
theorem setIntegral_cross_eq_zero (F : Facts P D Λ) (hα : 0 < α) (hM' : 0 ≤ M')
    (hR : HasRate D P 2 α M') (hr : 1 ≤ r) (i : Fin 2)
    (hm : Measurable fun z : Vec 2 × CoeffSpace 2 => oscAt D r i z.1 z.2) {K : ℝ}
    (hK : ∀ (ϱ : ℝ) (x : Vec 2), r ≤ ϱ → vecLen x ≤ ϱ →
      eLpNorm (fun a => heat D.q (r ^ 2) ((D.phi a).valAt (Pi.single i 1)) x -
        heat D.q (r ^ 2) ((D.phi a).valAt (Pi.single i 1)) 0) 2 P ≤
          ENNReal.ofReal (K * ϱ ^ (1 - α))) :
    ∫ y in cell, ∫ a, cross D r i y a ∂P = 0 := by
  have := F.prob
  have hr0 : 0 < r := one_pos.trans_le hr
  set B := M' * r ^ (-α) with hBdef
  have hB : 0 ≤ B := mul_nonneg hM' (Real.rpow_nonneg hr0.le _)
  have hVW (y : Vec 2) (j : Fin 2) := memLp_VW F hM' hR hr y j i
  have hmc : Measurable fun p : Vec 2 × CoeffSpace 2 => cross D r i p.1 p.2 :=
    ((measurable_Vm F hr0 0 i).mul (measurable_Wm F hr0 0 i)).add
      ((measurable_Vm F hr0 1 i).mul (measurable_Wm F hr0 1 i))
  set S : Vec 2 → CoeffSpace 2 → ℝ := fun y a =>
    Vm D r y 0 i a ^ 2 + Wm D r y 0 i a ^ 2 + (Vm D r y 1 i a ^ 2 + Wm D r y 1 i a ^ 2) with hS
  have hSi (y : Vec 2) : Integrable (S y) P ∧ ∫ a, S y a ∂P ≤ 4 * B ^ 2 := by
    have i1 : Integrable (fun a => Vm D r y 0 i a ^ 2) P := (hVW y 0).1.1.integrable_sq
    have i2 : Integrable (fun a => Wm D r y 0 i a ^ 2) P := (hVW y 0).2.1.integrable_sq
    have i3 : Integrable (fun a => Vm D r y 1 i a ^ 2) P := (hVW y 1).1.1.integrable_sq
    have i4 : Integrable (fun a => Wm D r y 1 i a ^ 2) P := (hVW y 1).2.1.integrable_sq
    have i12 : Integrable (fun a => Vm D r y 0 i a ^ 2 + Wm D r y 0 i a ^ 2) P := i1.add i2
    have i34 : Integrable (fun a => Vm D r y 1 i a ^ 2 + Wm D r y 1 i a ^ 2) P := i3.add i4
    refine ⟨i12.add i34, ?_⟩
    simp only [hS]
    rw [integral_add i12 i34, integral_add i1 i2, integral_add i3 i4]
    linarith [(hVW y 0).1.2, (hVW y 0).2.2, (hVW y 1).1.2, (hVW y 1).2.2]
  have hcS (y : Vec 2) (a : CoeffSpace 2) : ‖cross D r i y a‖ ≤ S y a := by
    have h (u v : ℝ) : |u * v| ≤ u ^ 2 + v ^ 2 := abs_le.2
      ⟨by nlinarith [sq_nonneg (u + v), sq_nonneg u, sq_nonneg v],
        by nlinarith [sq_nonneg (u - v), sq_nonneg u, sq_nonneg v]⟩
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add (h _ _) (h _ _))
  have hci (y : Vec 2) : Integrable (cross D r i y) P :=
    (hSi y).1.mono' (hmc.comp measurable_prodMk_left).aestronglyMeasurable
      (Eventually.of_forall (hcS y))
  have hcn (y : Vec 2) : ∫ a, ‖cross D r i y a‖ ∂P ≤ 4 * B ^ 2 :=
    (integral_mono (hci y).norm (hSi y).1 (hcS y)).trans (hSi y).2
  set f : Vec 2 → ℝ := fun y => ∫ a, cross D r i y a ∂P with hf
  have hfm : Measurable f := (hmc.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hfB (y : Vec 2) : ‖f y‖ ≤ 4 * B ^ 2 := (norm_integral_le_integral_norm _).trans (hcn y)
  have hfp : IsPeriodic f := by
    intro n y
    have hsec : Measurable (cross D r i y) := hmc.comp measurable_prodMk_left
    rw [hf]
    dsimp only
    rw [← integral_translate F n hsec]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [cross, Vm_translate F hr0, Wm_translate F hr0]
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_cutAt
  set K' := max K 0 with hK'
  refine setIntegral_cell_eq_zero_of_cutoff hfm hfB hfp hα
    (A := 32 * (L * (K' * 3 ^ (1 - α) * B))) (R₀ := r) fun ρ hρ => ?_
  have hρ0 : 0 < ρ := hr0.trans_le hρ
  have hχ := integrable_cutAt hρ0
  have hgc (j : Fin 2) : Measurable fun y => grad (cutAt ρ) y j := by
    simp only [grad_apply]
    exact ((((contDiff_cutAt ρ).of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).continuous_fderiv
      one_ne_zero).clm_apply continuous_const).measurable
  set Z : Vec 2 → CoeffSpace 2 → ℝ := fun y a => oscAt D r i y a *
    (grad (cutAt ρ) y 0 * Wm D r y 0 i a + grad (cutAt ρ) y 1 * Wm D r y 1 i a) with hZ
  have hZm : Measurable fun p : Vec 2 × CoeffSpace 2 => Z p.1 p.2 :=
    hm.mul ((((hgc 0).comp measurable_fst).mul (measurable_Wm F hr0 0 i)).add
      (((hgc 1).comp measurable_fst).mul (measurable_Wm F hr0 1 i)))
  set Q := 2 * (L / ρ) * (K' * (3 * ρ) ^ (1 - α) * B) with hQ
  have h3ρ : 0 ≤ K' * (3 * ρ) ^ (1 - α) :=
    mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
  have hQ0 : 0 ≤ Q := by
    have := div_nonneg hL0 hρ0.le
    positivity
  -- the bound for one point of the support of `∇χ_ρ`
  have hZb (y : Vec 2) (hy : y ∈ Metric.closedBall (0 : Vec 2) (2 * ρ)) :
      Integrable (Z y) P ∧ ∫ a, ‖Z y a‖ ∂P ≤ Q := by
    have hlen : vecLen y ≤ 3 * ρ := by
      rw [mem_closedBall_zero_iff] at hy
      have h0 := pow_le_pow_left₀ (norm_nonneg _) hy 2
      have h1 := P7.vecNormSq_le_two_mul_norm_sq y
      unfold vecLen
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg ρ]
    have h1 := hK (3 * ρ) y (by linarith) hlen
    have hae : oscAt D r i y =ᵐ[P] fun a =>
        heat D.q (r ^ 2) ((D.phi a).valAt (Pi.single i 1)) y -
          heat D.q (r ^ 2) ((D.phi a).valAt (Pi.single i 1)) 0 := by
      filter_upwards [F.ae_mem] with a ha
      simp [oscAt, ha]
    have h2 : eLpNorm (oscAt D r i y) 2 P ≤ ENNReal.ofReal (K' * (3 * ρ) ^ (1 - α)) := by
      rw [eLpNorm_congr_ae hae]
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
    have hOm : MemLp (oscAt D r i y) 2 P := h2.trans_lt ENNReal.ofReal_lt_top
    have h3 : √(∫ a, oscAt D r i y a ^ 2 ∂P) ≤ K' * (3 * ρ) ^ (1 - α) :=
      (Real.sqrt_le_left h3ρ).2 (integral_sq_le_of_eLpNorm_le hOm h3ρ h2)
    have h4 (j : Fin 2) : √(∫ a, Wm D r y j i a ^ 2 ∂P) ≤ B :=
      (Real.sqrt_le_left hB).2 (hVW y j).2.2
    have hpi (j : Fin 2) : Integrable (fun a => oscAt D r i y a * Wm D r y j i a) P :=
      hOm.integrable_mul (hVW y j).2.1
    have h5 (j : Fin 2) : ∫ a, |oscAt D r i y a * Wm D r y j i a| ∂P ≤
        K' * (3 * ρ) ^ (1 - α) * B :=
      (integral_abs_mul_le hOm (hVW y j).2.1).trans
        (mul_le_mul h3 (h4 j) (Real.sqrt_nonneg _) h3ρ)
    have hsum : Integrable (fun a => L / ρ * |oscAt D r i y a * Wm D r y 0 i a| +
        L / ρ * |oscAt D r i y a * Wm D r y 1 i a|) P :=
      ((hpi 0).abs.const_mul _).add ((hpi 1).abs.const_mul _)
    have hle (a : CoeffSpace 2) : ‖Z y a‖ ≤ L / ρ * |oscAt D r i y a * Wm D r y 0 i a| +
        L / ρ * |oscAt D r i y a * Wm D r y 1 i a| := by
      have e : Z y a = grad (cutAt ρ) y 0 * (oscAt D r i y a * Wm D r y 0 i a) +
          grad (cutAt ρ) y 1 * (oscAt D r i y a * Wm D r y 1 i a) := by
        simp only [hZ]; ring
      rw [e, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ((hL ρ hρ0).2 y 0) (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ((hL ρ hρ0).2 y 1) (abs_nonneg _)
    have hZi : Integrable (Z y) P :=
      hsum.mono' (hZm.comp measurable_prodMk_left).aestronglyMeasurable
        (Eventually.of_forall hle)
    refine ⟨hZi, (integral_mono hZi.norm hsum hle).trans ?_⟩
    have j0 : Integrable (fun a => L / ρ * |oscAt D r i y a * Wm D r y 0 i a|) P :=
      (hpi 0).abs.const_mul _
    have j1 : Integrable (fun a => L / ρ * |oscAt D r i y a * Wm D r y 1 i a|) P :=
      (hpi 1).abs.const_mul _
    rw [integral_add j0 j1, integral_const_mul, integral_const_mul]
    have := mul_le_mul_of_nonneg_left (h5 0) (div_nonneg hL0 hρ0.le)
    have := mul_le_mul_of_nonneg_left (h5 1) (div_nonneg hL0 hρ0.le)
    rw [hQ]
    linarith
  have hZ0 (y : Vec 2) (hy : y ∉ Metric.closedBall (0 : Vec 2) (2 * ρ)) (a : CoeffSpace 2) :
      Z y a = 0 := by
    have hy' : 2 * ρ < ‖y‖ := by simpa [not_le] using hy
    have hev : cutAt ρ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy'] with x hx
      exact cutAt_eq_zero hρ0 hx
    have hg (j : Fin 2) : grad (cutAt ρ) y j = 0 := by
      rw [grad_apply, hev.fderiv_eq]
      simp
    simp [hZ, hg]
  -- Fubini on both sides
  have hZp : Integrable (fun p : Vec 2 × CoeffSpace 2 => Z p.1 p.2) (volume.prod P) := by
    refine (integrable_prod_iff hZm.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · by_cases hy : y ∈ Metric.closedBall (0 : Vec 2) (2 * ρ)
      · exact (hZb y hy).1
      · exact (integrable_zero _ _ P).congr (Eventually.of_forall fun a => (hZ0 y hy a).symm)
    · have hind : Integrable ((Metric.closedBall (0 : Vec 2) (2 * ρ)).indicator fun _ => Q) :=
        (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
          measurableSet_closedBall
      refine hind.mono' (hZm.stronglyMeasurable.norm.integral_prod_right'
        (ν := P)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      by_cases hy : y ∈ Metric.closedBall (0 : Vec 2) (2 * ρ)
      · rw [indicator_of_mem hy]
        exact (hZb y hy).2
      · rw [indicator_of_notMem hy]
        simp [hZ0 y hy]
  have hcp : Integrable (fun p : Vec 2 × CoeffSpace 2 => cutAt ρ p.1 * cross D r i p.1 p.2)
      (volume.prod P) := by
    have hm' : Measurable fun p : Vec 2 × CoeffSpace 2 => cutAt ρ p.1 * cross D r i p.1 p.2 :=
      ((contDiff_cutAt ρ).continuous.measurable.comp measurable_fst).mul hmc
    refine (integrable_prod_iff hm'.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun y => (hci y).const_mul (cutAt ρ y), ?_⟩
    refine (hχ.norm.mul_const (4 * B ^ 2)).mono' (hm'.stronglyMeasurable.norm.integral_prod_right'
      (ν := P)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [norm_mul]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hcn y) (norm_nonneg _)
  have hmain : ∫ y, cutAt ρ y * f y = -∫ y, ∫ a, Z y a ∂P := by
    calc ∫ y, cutAt ρ y * f y = ∫ y, ∫ a, cutAt ρ y * cross D r i y a ∂P := by
          exact integral_congr_ae (Eventually.of_forall fun y => (integral_const_mul _ _).symm)
      _ = ∫ a, (∫ y, cutAt ρ y * cross D r i y a) ∂P :=
          integral_integral_swap (f := fun y a => cutAt ρ y * cross D r i y a) hcp
      _ = ∫ a, -(∫ y, Z y a) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [F.ae_mem] with a ha
          exact integral_cutAt_mul_cross F hr0 i hρ0 ha
      _ = -∫ y, ∫ a, Z y a ∂P := by
          rw [integral_neg, integral_integral_swap (f := Z) hZp]
  rw [hmain, abs_neg, ← Real.norm_eq_abs]
  have hout (y : Vec 2) (hy : y ∉ Metric.closedBall (0 : Vec 2) (2 * ρ)) : ∫ a, Z y a ∂P = 0 := by
    simp [hZ0 y hy]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  refine (norm_setIntegral_le_of_norm_le_const (μ := volume) (C := Q) measure_closedBall_lt_top
    fun y hy => (norm_integral_le_integral_norm _).trans (hZb y hy).2).trans (le_of_eq ?_)
  rw [volume_real_closedBall (by positivity), hQ,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hρ0.le]
  have e : ρ ^ (2 - α) = ρ * ρ ^ (1 - α) := by
    rw [show 2 - α = 1 + (1 - α) by ring, Real.rpow_add hρ0, Real.rpow_one]
  rw [e]
  field_simp
  ring

end HDHC.Plane.P11
