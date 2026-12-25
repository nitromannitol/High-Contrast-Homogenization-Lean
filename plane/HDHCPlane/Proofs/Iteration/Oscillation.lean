import HDHC.Proofs.Foundation.ContrastMinimizers.Quotient
import HDHCPlane.Statements.Iteration.Oscillation
import HDHCPlane.Statements.Kernel.AverageMeasurable
import HDHCPlane.Proofs.Kernel.GaussKernel
import HDHCPlane.Proofs.Cube.Caccioppoli.Translate
import HDHCPlane.Proofs.Iteration.Base
import HDHCPlane.Proofs.Iteration.Oscillation.Cells
import HDHCPlane.Proofs.Iteration.Oscillation.Lp

/-!
# Lemma `l:osc`: proof of `Oscillation.Stmt`

The measurability of the averages and of the oscillation is `AverageMeasurable.Stmt` (S20), taken as
a hypothesis.

The increments of `φ_e * g_{s²}` in the scale `s ≥ √2` and in the point are integrals of the
averages `V_r`, `r ≥ 1`, so `𝖧_p(α, M')` bounds their `L^p(Ω)` norms. Below scale `√2`,
`φ_e - φ_e * g_2` is bounded cell by cell with the random variables `𝒳(n)`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace HDHC.Plane

namespace P8

/-- `opNorm V_r(w)`, set to zero off `Ω₀`. -/
private noncomputable def opV (D : HomData) (r : ℝ) (z : Vec 2 × CoeffSpace 2) : ℝ≥0∞ :=
  ENNReal.ofReal (opNorm (Matrix.of fun j i => D.Ω.indicator (fun a => D.V r z.1 a j i) z.2))

/-- `opV` at the radius `s/√2`, made continuous in `s ∈ ℝ`. -/
private noncomputable def opW (D : HomData) (s : ℝ) (z : Vec 2 × CoeffSpace 2) : ℝ≥0∞ :=
  opV D (max s √2 / √2) z

private theorem opV_eq {D : HomData} {a : CoeffSpace 2} (ha : a ∈ D.Ω) (r : ℝ) (w : Vec 2) :
    opV D r (w, a) = ENNReal.ofReal (opNorm (D.V r w a)) := by
  unfold opV
  congr 2
  funext j i
  exact indicator_of_mem ha (fun a => D.V r w a j i)

private theorem measurable_opNorm_of {Y : Type*} [MeasurableSpace Y]
    (F : Fin 2 → Fin 2 → Y → ℝ) (h : ∀ j i, Measurable (F j i)) :
    Measurable fun y => ENNReal.ofReal (opNorm (Matrix.of fun j i => F j i y)) := by
  have h1 : Measurable (fun y => (fun j i => F j i y : Fin 2 → Fin 2 → ℝ)) :=
    measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun i => h j i
  have h2 : Continuous (fun A : Fin 2 → Fin 2 → ℝ => opNorm (d := 2) A) := F4.continuous_opNorm
  exact (h2.measurable.comp h1).ennreal_ofReal

private theorem measurable_opV {D : HomData}
    (hV : ∀ r : ℝ, 0 < r → ∀ j i : Fin 2,
      Measurable fun z : Vec 2 × CoeffSpace 2 => D.Ω.indicator (fun a => D.V r z.1 a j i) z.2)
    {r : ℝ} (hr : 0 < r) : Measurable (opV D r) :=
  measurable_opNorm_of _ (hV r hr)

private theorem measurable_opW {c : Consts} (hc : c.IsValid) {M : ℝ≥0∞ → ℝ} {Λ : ℝ}
    {P : Measure (CoeffSpace 2)} {D : HomData} (h : IsHomLaw c M Λ P D)
    (hq : IsShape D.q Λ)
    (hV : ∀ r : ℝ, 0 < r → ∀ j i : Fin 2,
      Measurable fun z : Vec 2 × CoeffSpace 2 => D.Ω.indicator (fun a => D.V r z.1 a j i) z.2) :
    Measurable fun x : ℝ × (Vec 2 × CoeffSpace 2) => opW D x.1 x.2 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hr : ∀ s : ℝ, 0 < max s √2 / √2 := fun s => div_pos (lt_max_of_lt_right h2) h2
  refine measurable_opNorm_of (fun j i (x : ℝ × (Vec 2 × CoeffSpace 2)) =>
    D.Ω.indicator (fun a => D.V (max x.1 √2 / √2) x.2.1 a j i) x.2.2) fun j i => ?_
  refine (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun (s : ℝ) (z : Vec 2 × CoeffSpace 2) =>
      D.Ω.indicator (fun a => D.V (max s √2 / √2) z.1 a j i) z.2) (fun z => ?_)
    fun s => (hV _ (hr s) j i).stronglyMeasurable).measurable
  by_cases ha : z.2 ∈ D.Ω
  · have hg : HasGrowth D.q (D.phi z.2) := (hasGrowth_of_isHomSample hc (h.isHomSample _ ha)).1
    have e : (fun s => D.Ω.indicator (fun a => D.V (max s √2 / √2) z.1 a j i) z.2) =
        fun s => heatGrad D.q (max s √2 / √2) (D.phi z.2) z.1 j i := by
      funext s
      rw [indicator_of_mem ha]
      rfl
    rw [e]
    exact (continuousOn_heatGrad_radius hq hg z.1 j i).comp_continuous (by fun_prop)
      fun s => hr s
  · simp only [indicator_of_notMem ha]
    exact continuous_const

private theorem measurable_kern {q : Mat 2} {Λ : ℝ} (hq : IsShape q Λ) :
    Measurable fun p : ℝ × Vec 2 => kern q p.1 p.2 := by
  have e : (fun p : ℝ × Vec 2 => kern q p.1 p.2) = fun p =>
      vecLen (matVecMul (q * q) fun j =>
        -(gauss q (p.1 ^ 2 / 2) p.2 * P7.invSq q p.2 j / (2 * (p.1 ^ 2 / 2)))) := by
    funext p
    unfold kern
    congr 2
    funext j
    exact P7.grad_gauss hq _ _ j
  rw [e]
  unfold vecLen vecNormSq vecDot matVecMul gauss P7.invSq gaugeSq vecNormSq vecDot matVecMul
  fun_prop

/-- The `L^p` norm of the averages of radius `r ≥ 1`, from `𝖧_p(α, M')`. -/
private theorem lpn_opV_le {P : Measure (CoeffSpace 2)} {D : HomData}
    (hae : ∀ᵐ a ∂P, a ∈ D.Ω)
    (hV : ∀ r : ℝ, 0 < r → ∀ j i : Fin 2,
      Measurable fun z : Vec 2 × CoeffSpace 2 => D.Ω.indicator (fun a => D.V r z.1 a j i) z.2)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {α M' : ℝ} (hrate : HasRate D P p α M') {r : ℝ}
    (hr : 1 ≤ r) (w : Vec 2) :
    lpn P p.toReal (fun a => opV D r (w, a)) ≤ ENNReal.ofReal (M' * r ^ (-α)) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hm : AEStronglyMeasurable (fun a => opNorm (D.V r w a)) P :=
    aestronglyMeasurable_opNorm_of_indicator hae _ fun j i =>
      (hV r hr0 j i).comp (measurable_const.prodMk measurable_id)
  have h1 : lpn P p.toReal (fun a => opV D r (w, a)) =
      (∫⁻ a, ‖opNorm (D.V r w a)‖ₑ ^ p.toReal ∂P) ^ (1 / p.toReal) := by
    unfold lpn
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with a ha
    rw [opV_eq ha, Real.enorm_of_nonneg (opNorm_nonneg' _)]
  rw [h1]
  refine (lintegral_enorm_rpow_le_eLpNorm (fun a => opNorm (D.V r w a)) hp hp').trans ?_
  exact le_self_add.trans (hrate w r hr)

attribute [local irreducible] opV opW kern

/-- The bound for the increment of `φ_e * g_{s²}(x)` between the scales `t` and `u`. -/
private noncomputable def scaleBd (D : HomData) (e : Vec 2) (t u : ℝ)
    (z : CoeffSpace 2 × Vec 2) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (2 * v.1 * vecLen e) *
    (ENNReal.ofReal (kern D.q v.1 (z.2 - v.2)) * opW D v.1 (v.2, z.1))
    ∂((volume.restrict (Ioc t u)).prod volume)

/-- The bound for the increment of `φ_e * g_{r²}` between the points `x` and `y`. -/
private noncomputable def pointBd (D : HomData) (e : Vec 2) (r : ℝ) (y : Vec 2)
    (z : CoeffSpace 2 × Vec 2) : ℝ≥0∞ :=
  ∫⁻ θ in Ioc (0 : ℝ) 1, ENNReal.ofReal (vecLen (z.2 - y) * vecLen e) *
    opV D r (y + θ • (z.2 - y), z.1)

private theorem measurable_scaleIntegrand {D : HomData} {Λ : ℝ} (hq : IsShape D.q Λ)
    (hW : Measurable fun x : ℝ × (Vec 2 × CoeffSpace 2) => opW D x.1 x.2) (e : Vec 2) :
    Measurable fun x : (CoeffSpace 2 × Vec 2) × (ℝ × Vec 2) =>
      ENNReal.ofReal (2 * x.2.1 * vecLen e) *
        (ENNReal.ofReal (kern D.q x.2.1 (x.1.2 - x.2.2)) * opW D x.2.1 (x.2.2, x.1.1)) := by
  have h1 : Measurable fun x : (CoeffSpace 2 × Vec 2) × (ℝ × Vec 2) =>
      ENNReal.ofReal (2 * x.2.1 * vecLen e) := by fun_prop
  have h2 : Measurable fun x : (CoeffSpace 2 × Vec 2) × (ℝ × Vec 2) =>
      ENNReal.ofReal (kern D.q x.2.1 (x.1.2 - x.2.2)) := by
    have h := (measurable_kern hq).comp
      (show Measurable fun x : (CoeffSpace 2 × Vec 2) × (ℝ × Vec 2) => (x.2.1, x.1.2 - x.2.2) by
        fun_prop)
    exact h.ennreal_ofReal
  have h3 : Measurable fun x : (CoeffSpace 2 × Vec 2) × (ℝ × Vec 2) =>
      opW D x.2.1 (x.2.2, x.1.1) :=
    hW.comp (show Measurable fun x : (CoeffSpace 2 × Vec 2) × (ℝ × Vec 2) =>
      (x.2.1, (x.2.2, x.1.1)) by fun_prop)
  exact h1.mul (h2.mul h3)

private theorem measurable_scaleBd {D : HomData} {Λ : ℝ} (hq : IsShape D.q Λ)
    (hW : Measurable fun x : ℝ × (Vec 2 × CoeffSpace 2) => opW D x.1 x.2) (e : Vec 2)
    (t u : ℝ) : Measurable (scaleBd D e t u) :=
  (measurable_scaleIntegrand hq hW e).lintegral_prod_right'

private theorem measurable_pointBd {D : HomData} {r : ℝ} (hU : Measurable (opV D r))
    (e : Vec 2) (y : Vec 2) : Measurable (pointBd D e r y) := by
  have h : Measurable fun x : (CoeffSpace 2 × Vec 2) × ℝ =>
      ENNReal.ofReal (vecLen (x.1.2 - y) * vecLen e) *
        opV D r (y + x.2 • (x.1.2 - y), x.1.1) := by
    have h1 : Measurable fun x : (CoeffSpace 2 × Vec 2) × ℝ =>
        ENNReal.ofReal (vecLen (x.1.2 - y) * vecLen e) := by
      unfold vecLen vecNormSq vecDot
      fun_prop
    exact h1.mul (hU.comp (show Measurable fun x : (CoeffSpace 2 × Vec 2) × ℝ =>
      (y + x.2 • (x.1.2 - y), x.1.1) by fun_prop))
  exact h.lintegral_prod_right'

private theorem enorm_scale_le {D : HomData} {Λ : ℝ} (hq : IsShape D.q Λ)
    (hW : Measurable fun x : ℝ × (Vec 2 × CoeffSpace 2) => opW D x.1 x.2) {a : CoeffSpace 2}
    (ha : a ∈ D.Ω) (hg : HasGrowth D.q (D.phi a)) (e x : Vec 2) {t u : ℝ} (ht : √2 ≤ t)
    (htu : t ≤ u) :
    ‖heat D.q (u ^ 2) ((D.phi a).valAt e) x - heat D.q (t ^ 2) ((D.phi a).valAt e) x‖ₑ ≤
      scaleBd D e t u (a, x) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  refine (enorm_heat_scale_sub_le hq hg (h2.trans_le ht) htu e x).trans ?_
  have hm : Measurable fun v : ℝ × Vec 2 => ENNReal.ofReal (2 * v.1 * vecLen e) *
      (ENNReal.ofReal (kern D.q v.1 (x - v.2)) * opW D v.1 (v.2, a)) :=
    (measurable_scaleIntegrand hq hW e).comp
      (measurable_const.prodMk measurable_id : Measurable fun v => ((a, x), v))
  rw [scaleBd, lintegral_prod _ hm.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
  refine lintegral_mono fun w => ?_
  have e1 : max s √2 = s := max_eq_left (ht.trans hs.1.le)
  have e2 : opW D s (w, a) =
      ENNReal.ofReal (opNorm (heatGrad D.q (s / √2) (D.phi a) w)) := by
    rw [opW, e1, opV_eq ha]
    rfl
  dsimp only
  rw [e2]

private theorem enorm_point_le {D : HomData} {Λ : ℝ} (hq : IsShape D.q Λ) {a : CoeffSpace 2}
    (ha : a ∈ D.Ω) (hg : HasGrowth D.q (D.phi a)) (e x y : Vec 2) {r : ℝ} (hr : 0 < r) :
    ‖heat D.q (r ^ 2) ((D.phi a).valAt e) x - heat D.q (r ^ 2) ((D.phi a).valAt e) y‖ₑ ≤
      pointBd D e r y (a, x) := by
  refine (enorm_heat_point_sub_le hq hg hr e x y).trans (le_of_eq ?_)
  refine lintegral_congr fun θ => ?_
  change _ = ENNReal.ofReal (vecLen (x - y) * vecLen e) * opV D r (y + θ • (x - y), a)
  rw [opV_eq ha]
  rfl

private theorem rpow_neg_div_sqrt_two {α s : ℝ} (hα1 : α ≤ 1) (hs : 0 ≤ s) :
    (s / √2) ^ (-α) ≤ √2 * s ^ (-α) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
  rw [Real.div_rpow hs h2.le, Real.rpow_neg h2.le, div_inv_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs _)
  exact (Real.rpow_le_rpow_of_exponent_le h1 hα1).trans_eq (Real.rpow_one _)

/-- `∫_t^u s^{-α} ds ≤ 3 u^{1-α}` for `α ≤ 61/100`. -/
private theorem lintegral_rpow_neg_le {α t u : ℝ} (hα1 : α ≤ 61 / 100) (ht : 0 ≤ t)
    (hu : 0 ≤ u) :
    ∫⁻ s in Ioc t u, ENNReal.ofReal (s ^ (-α)) ≤ ENNReal.ofReal (3 * u ^ (1 - α)) := by
  have hα' : -1 < -α := by linarith
  have hi : IntervalIntegrable (fun s : ℝ => s ^ (-α)) volume 0 u :=
    intervalIntegral.intervalIntegrable_rpow' hα'
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu] at hi
  refine (lintegral_mono_set (Ioc_subset_Ioc_left ht)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  swap
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact Real.rpow_nonneg hs.1.le _
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : -α + 1 ≠ 0 := by linarith
  rw [← intervalIntegral.integral_of_le hu, integral_rpow (Or.inl hα'),
    Real.zero_rpow h0, sub_zero, neg_add_eq_sub]
  rw [div_le_iff₀ (by linarith)]
  have h1 : 0 ≤ u ^ (1 - α) := Real.rpow_nonneg hu _
  nlinarith

/-- The `L^p` norm of the increment in the scale. -/
private theorem lpn_scaleBd_le {P : Measure (CoeffSpace 2)} [SFinite P] {D : HomData} {Λ CK : ℝ}
    (hΛ : 0 ≤ Λ) (hCK : 0 ≤ CK) (hq : IsShape D.q Λ)
    (hW : Measurable fun x : ℝ × (Vec 2 × CoeffSpace 2) => opW D x.1 x.2)
    (hker : ∀ τ : ℝ, 0 < τ →
      Integrable (fun x => vecLen (matVecMul (D.q * D.q) (grad (gauss D.q τ) x))) ∧
      ∫ x, vecLen (matVecMul (D.q * D.q) (grad (gauss D.q τ) x)) ≤ CK * Λ * τ ^ (-(1 / 2) : ℝ))
    {r : ℝ} (hr : 1 ≤ r) {M' α : ℝ} (hM' : 0 ≤ M') (hα1 : α ≤ 61 / 100)
    (hV : ∀ ρ : ℝ, 1 ≤ ρ → ∀ w : Vec 2,
      lpn P r (fun a => opV D ρ (w, a)) ≤ ENNReal.ofReal (M' * ρ ^ (-α)))
    (e x : Vec 2) {t u : ℝ} (ht : √2 ≤ t) (hu : 0 ≤ u) :
    lpn P r (fun a => scaleBd D e t u (a, x)) ≤
      ENNReal.ofReal (12 * CK * Λ * M' * vecLen e * u ^ (1 - α)) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have ht0 : 0 < t := h2.trans_le ht
  have hlen : 0 ≤ vecLen e := Real.sqrt_nonneg _
  have hm : Measurable (Function.uncurry fun (a : CoeffSpace 2) (v : ℝ × Vec 2) =>
      ENNReal.ofReal (2 * v.1 * vecLen e) *
        (ENNReal.ofReal (kern D.q v.1 (x - v.2)) * opW D v.1 (v.2, a))) :=
    (measurable_scaleIntegrand hq hW e).comp
      (show Measurable fun z : CoeffSpace 2 × (ℝ × Vec 2) => ((z.1, x), z.2) by fun_prop)
  set B : ℝ × Vec 2 → ℝ≥0∞ := fun v => ENNReal.ofReal (2 * v.1 * vecLen e) *
    (ENNReal.ofReal (kern D.q v.1 (x - v.2)) *
      ENNReal.ofReal (M' * (v.1 / √2) ^ (-α))) with hB
  have hker' : Measurable fun v : ℝ × Vec 2 => ENNReal.ofReal (kern D.q v.1 (x - v.2)) :=
    ((measurable_kern hq).comp
      (show Measurable fun v : ℝ × Vec 2 => (v.1, x - v.2) by fun_prop)).ennreal_ofReal
  have hBm : Measurable B := by
    have h1 : Measurable fun v : ℝ × Vec 2 => ENNReal.ofReal (2 * v.1 * vecLen e) := by
      fun_prop
    have h3 : Measurable fun v : ℝ × Vec 2 => ENNReal.ofReal (M' * (v.1 / √2) ^ (-α)) := by
      fun_prop
    exact h1.mul (hker'.mul h3)
  have hs : ∀ᵐ v ∂((volume.restrict (Ioc t u)).prod (volume : Measure (Vec 2))),
      v.1 ∈ Ioc t u :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  refine (lpn_lintegral_le (B := B) hr hm ?_).trans ?_
  · filter_upwards [hs] with v hv
    have e1 : max v.1 √2 = v.1 := max_eq_left (ht.trans hv.1.le)
    have hρ : 1 ≤ v.1 / √2 := by
      rw [le_div_iff₀ h2, one_mul]
      exact ht.trans hv.1.le
    have hmW : Measurable fun a => opW D v.1 (v.2, a) :=
      hW.comp (show Measurable fun a : CoeffSpace 2 => (v.1, (v.2, a)) by fun_prop)
    simp only [hB, ← mul_assoc]
    rw [lpn_const_mul (one_pos.trans_le hr) _ hmW]
    refine mul_le_mul_right ?_ _
    have e2 : (fun a => opW D v.1 (v.2, a)) = fun a => opV D (v.1 / √2) (v.2, a) := by
      funext a
      rw [opW, e1]
    rw [e2]
    exact hV _ hρ _
  · rw [lintegral_prod _ hBm.aemeasurable]
    have hinner : ∀ s ∈ Ioc t u, ∫⁻ w, B (s, w) ≤
        ENNReal.ofReal (4 * CK * Λ * M' * vecLen e) * ENNReal.ofReal (s ^ (-α)) := by
      intro s hs
      have hs0 : 0 < s := ht0.trans hs.1
      have hτ : (0 : ℝ) < s ^ 2 / 2 := by positivity
      have hk := hker _ hτ
      have hkint : ∫⁻ w, ENNReal.ofReal (kern D.q s (x - w)) ≤
          ENNReal.ofReal (CK * Λ * (√2 / s)) := by
        rw [lintegral_sub_left_eq_self (fun w => ENNReal.ofReal (kern D.q s w)) x]
        unfold kern
        rw [← ofReal_integral_eq_lintegral_ofReal hk.1
          (ae_of_all _ fun _ => Real.sqrt_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (hk.2.trans (le_of_eq ?_))
        have e3 : (s ^ 2 / 2) ^ (-(1 / 2) : ℝ) = √2 / s := by
          rw [Real.rpow_neg hτ.le, ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg s),
            Real.sqrt_sq hs0.le, inv_div]
        rw [e3]
      have hmk : Measurable fun w : Vec 2 => ENNReal.ofReal (kern D.q s (x - w)) :=
        hker'.comp (measurable_prodMk_left (x := s))
      have e4 : ∫⁻ w, B (s, w) = ENNReal.ofReal (2 * s * vecLen e) *
          (ENNReal.ofReal (M' * (s / √2) ^ (-α)) *
            ∫⁻ w, ENNReal.ofReal (kern D.q s (x - w))) := by
        rw [hB]
        dsimp only
        rw [lintegral_const_mul _ (hmk.mul_const _), lintegral_mul_const _ hmk, mul_comm
          (∫⁻ w, ENNReal.ofReal (kern D.q s (x - w)))]
      rw [e4]
      have hρ0 : 0 ≤ (s / √2) ^ (-α) := Real.rpow_nonneg (by positivity) _
      refine (mul_le_mul_right (mul_le_mul_right hkint _) _).trans ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg hM' hρ0),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hlen),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 := rpow_neg_div_sqrt_two (α := α) (by linarith) hs0.le
      have h5 : 0 ≤ 2 * s * vecLen e * M' * (CK * Λ * (√2 / s)) := by positivity
      have h6 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
      calc 2 * s * vecLen e * (M' * (s / √2) ^ (-α) * (CK * Λ * (√2 / s)))
          = 2 * s * vecLen e * M' * (CK * Λ * (√2 / s)) * (s / √2) ^ (-α) := by ring
        _ ≤ 2 * s * vecLen e * M' * (CK * Λ * (√2 / s)) * (√2 * s ^ (-α)) :=
            mul_le_mul_of_nonneg_left h4 h5
        _ = 2 * (√2 * √2) * CK * Λ * M' * vecLen e * s ^ (-α) := by
            field_simp
        _ = 4 * CK * Λ * M' * vecLen e * s ^ (-α) := by
            rw [h6]
            ring
    refine (setLIntegral_mono' measurableSet_Ioc hinner).trans ?_
    rw [lintegral_const_mul _ (by fun_prop)]
    refine (mul_le_mul_right (lintegral_rpow_neg_le hα1 ht0.le hu) _).trans ?_
    have h0 : 0 ≤ 4 * CK * Λ * M' * vecLen e := by positivity
    rw [← ENNReal.ofReal_mul h0]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- The `L^p` norm of the increment in the point. -/
private theorem lpn_pointBd_le {P : Measure (CoeffSpace 2)} [SFinite P] {D : HomData} {r : ℝ}
    (hr : 1 ≤ r) {M' α ρ : ℝ} (hU : Measurable (opV D ρ))
    (hV : ∀ w : Vec 2, lpn P r (fun a => opV D ρ (w, a)) ≤ ENNReal.ofReal (M' * ρ ^ (-α)))
    (e x y : Vec 2) :
    lpn P r (fun a => pointBd D e ρ y (a, x)) ≤
      ENNReal.ofReal (vecLen (x - y) * vecLen e * (M' * ρ ^ (-α))) := by
  have hv : 0 ≤ vecLen (x - y) * vecLen e :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hm : Measurable (Function.uncurry fun (a : CoeffSpace 2) (θ : ℝ) =>
      ENNReal.ofReal (vecLen (x - y) * vecLen e) * opV D ρ (y + θ • (x - y), a)) := by
    refine Measurable.const_mul (hU.comp ?_) _
    fun_prop
  refine (lpn_lintegral_le (ν := volume.restrict (Ioc (0 : ℝ) 1))
    (B := fun _ => ENNReal.ofReal (vecLen (x - y) * vecLen e * (M' * ρ ^ (-α)))) hr hm
    (ae_of_all _ fun θ => ?_)).trans (le_of_eq ?_)
  · have hmU : Measurable fun a => opV D ρ (y + θ • (x - y), a) :=
      hU.comp (measurable_const.prodMk measurable_id)
    rw [lpn_const_mul (one_pos.trans_le hr) _ hmU, ENNReal.ofReal_mul hv]
    exact mul_le_mul_right (hV _) _
  · rw [setLIntegral_const, Real.volume_Ioc]
    simp

/-- The two bounds of `l:osc`, with the constants named. -/
private theorem oscillation_bounds (hM : AverageMeasurable.Stmt) {c : Consts} (hc : c.IsValid)
    {mC : ℕ} {K CK : ℝ} (hK : 0 ≤ K) (hCK : 0 ≤ CK)
    (hcell : ∀ (Λ : ℝ) (sbar : Mat 2) (a : CoeffSpace 2) (φ σ : Potential)
      (X H : (Fin 2 → ℤ) → ℝ), IsHomSample c Λ sbar a φ σ X H →
      ∀ (y : Vec 2) (ρ : ℝ), 2 ≤ ρ → ∀ e : Vec 2,
        l2Norm (ellipse (shape sbar) y ρ)
            (fun x => φ.valAt e x - heat (shape sbar) 2 (φ.valAt e) x) ≤
          K * Λ ^ mC * vecLen e *
            √(((cellsMeeting (shape sbar) y ρ).card : ℝ)⁻¹ *
              ∑ n ∈ cellsMeeting (shape sbar) y ρ, X n ^ 4))
    (hker : ∀ (Λ : ℝ) (q : Mat 2), IsShape q Λ → ∀ t : ℝ, 0 < t →
      Integrable (fun x => vecLen (matVecMul (q * q) (grad (gauss q t) x))) ∧
      ∫ x, vecLen (matVecMul (q * q) (grad (gauss q t) x)) ≤ CK * Λ * t ^ (-(1 / 2) : ℝ))
    {M : ℝ≥0∞ → ℝ} {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ∞) {Λ : ℝ}
    {P : Measure (CoeffSpace 2)} {D : HomData} (h : IsHomLaw c M Λ P D) {α M' : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 61 / 100) (hM' : 1 ≤ M') (hrate : HasRate D P p α M') (e : Vec 2) :
    (∀ (y : Vec 2) (ϱ : ℝ), 2 ≤ ϱ →
      eLpNorm (fun a => ϱ⁻¹ * oscNorm (ellipse D.q y ϱ) ((D.phi a).valAt e)) p P ≤
        ENNReal.ofReal ((K * |M (2 * p)| ^ 2 + 24 * CK + 1) * Λ ^ (mC + 2 * c.m + 1) * M' *
          ϱ ^ (-α) * vecLen e)) ∧
    ∀ (t ϱ : ℝ) (x : Vec 2), √2 ≤ t → t ≤ ϱ → vecLen x ≤ ϱ →
      eLpNorm (fun a => heat D.q (t ^ 2) ((D.phi a).valAt e) x -
        heat D.q (t ^ 2) ((D.phi a).valAt e) 0) p P ≤
          ENNReal.ofReal ((K * |M (2 * p)| ^ 2 + 24 * CK + 1) * Λ ^ (mC + 2 * c.m + 1) * M' *
            ϱ ^ (1 - α) * vecLen e) := by
  have := h.isProbabilityMeasure
  obtain ⟨a₀, ha₀⟩ := h.ae_mem.exists
  have hq : IsShape D.q Λ := (h.isHomSample a₀ ha₀).isHomMatrix.isShape
  have hΛ1 : 1 ≤ Λ := (h.isHomSample a₀ ha₀).isHomMatrix.one_le
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hM'0 : 0 ≤ M' := zero_le_one.trans hM'
  have hlen : 0 ≤ vecLen e := Real.sqrt_nonneg _
  have hmeas := hM c M Λ P D hc h
  have hVm : ∀ r : ℝ, 0 < r → ∀ j i : Fin 2, Measurable fun z : Vec 2 × CoeffSpace 2 =>
      D.Ω.indicator (fun a => D.V r z.1 a j i) z.2 := fun r hr j i => (hmeas.1 r hr j i).1
  have hW := measurable_opW hc h hq hVm
  have hgr : ∀ a ∈ D.Ω, HasGrowth D.q (D.phi a) := fun a ha =>
    (hasGrowth_of_isHomSample hc (h.isHomSample a ha)).1
  have hr2 : (2 : ℝ) ≤ p.toReal := by
    have := ENNReal.toReal_mono hp' hp
    simpa using this
  have hr1 : (1 : ℝ) ≤ p.toReal := one_le_two.trans hr2
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hp0 : p ≠ 0 := (one_pos.trans_le hp1).ne'
  have hrV : ∀ ρ : ℝ, 1 ≤ ρ → ∀ w : Vec 2,
      lpn P p.toReal (fun a => opV D ρ (w, a)) ≤ ENNReal.ofReal (M' * ρ ^ (-α)) :=
    fun ρ hρ w => lpn_opV_le h.ae_mem hVm hp1 hp' hrate hρ w
  have hscale : ∀ (x : Vec 2) (t u : ℝ), √2 ≤ t → 0 ≤ u →
      lpn P p.toReal (fun a => scaleBd D e t u (a, x)) ≤
        ENNReal.ofReal (12 * CK * Λ * M' * vecLen e * u ^ (1 - α)) := fun x t u ht hu =>
    lpn_scaleBd_le hΛ0 hCK hq hW (hker Λ D.q hq) hr1 hM'0 hα1 hrV e x ht hu
  set m : ℕ := mC + 2 * c.m + 1 with hm
  have hΛm : Λ ≤ Λ ^ m := le_self_pow₀ hΛ1 (by omega)
  have hΛm' : Λ ^ (mC + 2 * c.m) ≤ Λ ^ m := pow_le_pow_right₀ hΛ1 (by omega)
  set M2 : ℝ := |M (2 * p)| with hM2
  set C : ℝ := K * M2 ^ 2 + 24 * CK + 1 with hC
  have hKM : 0 ≤ K * M2 ^ 2 := mul_nonneg hK (sq_nonneg _)
  constructor
  · intro y ϱ hϱ
    have hϱ0 : 0 < ϱ := by linarith
    have hϱ1 : 1 ≤ ϱ := by linarith
    have h2ϱ : √2 ≤ ϱ := le_trans (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) hϱ
    set E := ellipse D.q y ϱ with hE
    set G : CoeffSpace 2 → ℝ := fun a => ϱ⁻¹ * oscNorm E ((D.phi a).valAt e) with hG
    have hGm : AEStronglyMeasurable G P := by
      have h1 := ((hmeas.2 D.phi (Or.inl rfl) e).2 E (Or.inl ⟨y, ϱ, hϱ0, rfl⟩)).1
      refine ((h1.const_mul ϱ⁻¹).aestronglyMeasurable).congr ?_
      filter_upwards [h.ae_mem] with a ha
      rw [hG, indicator_of_mem ha]
    have hEm : MeasurableSet E := P1.measurableSet_ellipse _ _ _
    have hEb : Bornology.IsBounded E :=
      P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hq) _ _
    have hEfin : volume E ≠ ⊤ := hEb.measure_lt_top.ne
    have hE0 : volume E ≠ 0 := by
      refine (IsOpen.measure_pos volume ?_ ⟨y, ?_⟩).ne'
      · exact isOpen_lt ((P7.continuous_gaugeSq D.q).comp (continuous_id.sub continuous_const))
          continuous_const
      · change gaugeSq D.q (y - y) < ϱ ^ 2
        rw [sub_self]
        simpa [gaugeSq, vecNormSq, vecDot, matVecMul] using pow_pos hϱ0 2
    -- the part above scale `√2`
    set F : CoeffSpace 2 → Vec 2 → ℝ≥0∞ := fun a x =>
      scaleBd D e √2 ϱ (a, x) + pointBd D e ϱ y (a, x) with hF
    have hFm : Measurable (Function.uncurry F) :=
      (measurable_scaleBd hq hW e _ _).add
        (measurable_pointBd (measurable_opV hVm hϱ0) e y)
    set ν : Measure (Vec 2) := (volume E)⁻¹ • volume.restrict E with hν
    have hνu : ν univ ≤ 1 := by
      rw [hν, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.inv_mul_le_one _
    have : IsFiniteMeasure ν := ⟨hνu.trans_lt ENNReal.one_lt_top⟩
    set Hv : CoeffSpace 2 → ℝ≥0∞ := fun a => (∫⁻ x, F a x ^ 2 ∂ν) ^ (1 / 2 : ℝ) with hHv
    have hHvm : Measurable Hv := (hFm.pow_const 2).lintegral_prod_right'.pow_const _
    have hHv2 : ∀ a, Hv a ^ 2 = ∫⁻ x, F a x ^ 2 ∂ν := by
      intro a
      rw [hHv]
      dsimp only
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    set Bv : ℝ := (12 * CK + 1) * Λ * M' * vecLen e * ϱ ^ (1 - α) with hBv
    have hBv0 : 0 ≤ ϱ ^ (1 - α) := Real.rpow_nonneg hϱ0.le _
    have hϱα : ϱ * ϱ ^ (-α) = ϱ ^ (1 - α) := by
      rw [sub_eq_add_neg, Real.rpow_add hϱ0, Real.rpow_one]
    have hvB : lpn P p.toReal Hv ≤ ENNReal.ofReal Bv := by
      refine lpn_le_of_sq_le (ν := ν) (F := F) hr2 hνu hFm
        (ae_of_all _ fun a => (hHv2 a).le) ?_
      have hmem : ∀ᵐ x ∂ν, x ∈ E :=
        Measure.ae_smul_measure (ae_restrict_mem hEm) _
      filter_upwards [hmem] with x hx
      refine (lpn_add_le hr1 ?_ ?_).trans ?_
      · exact ((measurable_scaleBd hq hW e _ _).comp
          (measurable_id.prodMk measurable_const)).aemeasurable
      · exact ((measurable_pointBd (measurable_opV hVm hϱ0) e y).comp
          (measurable_id.prodMk measurable_const)).aemeasurable
      have hxy : vecLen (x - y) ≤ Λ * ϱ := by
        have h1 := P7.vecNormSq_le_gaugeSq hq (x - y)
        have h2 : Λ ^ 2 * gaugeSq D.q (x - y) ≤ (Λ * ϱ) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (le_of_lt hx) (sq_nonneg _)
        exact Real.sqrt_le_iff.2 ⟨mul_nonneg hΛ0 hϱ0.le, h1.trans h2⟩
      have h1 := hscale x √2 ϱ le_rfl hϱ0.le
      have h2 := lpn_pointBd_le (P := P) (D := D) (M' := M') (α := α) hr1
        (measurable_opV hVm hϱ0) (hrV ϱ hϱ1) e x y
      refine (add_le_add h1 h2).trans ?_
      have hy0 : 0 ≤ ϱ ^ (-α) := Real.rpow_nonneg hϱ0.le _
      rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hBv0)
        (mul_nonneg (mul_nonneg (show 0 ≤ vecLen (x - y) from Real.sqrt_nonneg _) hlen)
          (mul_nonneg hM'0 hy0))]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : vecLen (x - y) * vecLen e * (M' * ϱ ^ (-α)) ≤
          Λ * ϱ * vecLen e * (M' * ϱ ^ (-α)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxy hlen)
          (mul_nonneg hM'0 hy0)
      refine (add_le_add le_rfl h3).trans (le_of_eq ?_)
      rw [hBv, ← hϱα]
      ring
    -- the part below scale `√2`
    set N := cellsMeeting D.q y ϱ with hN
    have hNne : N.Nonempty := cellsMeeting_nonempty hq y hϱ0
    set τ : Measure (Fin 2 → ℤ) := (N.card : ℝ≥0∞)⁻¹ • Measure.count.restrict ↑N with hτ
    have hτu : τ univ ≤ 1 := by
      rw [hτ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        Measure.count_apply_finset]
      exact ENNReal.inv_mul_le_one _
    have : IsFiniteMeasure τ := ⟨hτu.trans_lt ENNReal.one_lt_top⟩
    set Y : CoeffSpace 2 → (Fin 2 → ℤ) → ℝ≥0∞ := fun a n =>
      ENNReal.ofReal (D.X (translateCoeff n a) ^ 2) with hY
    have hYm : Measurable (Function.uncurry Y) := by
      refine measurable_from_prod_countable_left fun n => ?_
      exact ((h.measurable_X.comp (measurable_translateCoeff n)).pow_const 2).ennreal_ofReal
    set Hw : CoeffSpace 2 → ℝ≥0∞ := fun a => (∫⁻ n, Y a n ^ 2 ∂τ) ^ (1 / 2 : ℝ) with hHw
    have hHwm : Measurable Hw := (hYm.pow_const 2).lintegral_prod_right'.pow_const _
    have hHw2 : ∀ a, Hw a ^ 2 = ∫⁻ n, Y a n ^ 2 ∂τ := by
      intro a
      rw [hHw]
      dsimp only
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    set Bw : ℝ := (M2 * Λ ^ c.m) ^ 2 with hBw
    have hwB : lpn P p.toReal Hw ≤ ENNReal.ofReal Bw := by
      refine lpn_le_of_sq_le (ν := τ) (F := Y) hr2 hτu hYm
        (ae_of_all _ fun a => (hHw2 a).le) (ae_of_all _ fun n => ?_)
      have hXm : AEStronglyMeasurable (fun a => D.X (translateCoeff n a) ^ 2) P :=
        ((h.measurable_X.comp (measurable_translateCoeff n)).pow_const 2).aestronglyMeasurable
      have h1 : lpn P p.toReal (fun a => Y a n) =
          (∫⁻ a, ‖D.X (translateCoeff n a) ^ 2‖ₑ ^ p.toReal ∂P) ^ (1 / p.toReal) := by
        unfold lpn
        congr 1
        refine lintegral_congr fun a => ?_
        rw [hY, Real.enorm_of_nonneg (sq_nonneg _)]
      rw [h1]
      refine (lintegral_enorm_rpow_le_eLpNorm (fun a => D.X (translateCoeff n a) ^ 2)
        hp1 hp').trans ((eLpNorm_sq_translate_le h n hp hp').trans ?_)
      rw [hBw, ENNReal.ofReal_pow (by positivity)]
      refine pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal ?_) 2
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hΛ0 _)
    -- the two parts together
    set k : ℝ := K * Λ ^ mC * vecLen e with hk
    have hk0 : 0 ≤ k := mul_nonneg (mul_nonneg hK (pow_nonneg hΛ0 _)) hlen
    have hpt : ∀ᵐ a ∂P, ‖G a‖ₑ ≤
        ENNReal.ofReal ϱ⁻¹ * (ENNReal.ofReal k * Hw a + Hv a) := by
      filter_upwards [h.ae_mem] with a ha
      set u : Vec 2 → ℝ := (D.phi a).valAt e with hu
      have hmod : P7.Moderate u := P7.moderate_valAt hq (hgr a ha) e
      have hloc := P7.memLp_valAt (hgr a ha) e
      set z : ℝ := heat D.q (ϱ ^ 2) u y with hz
      set w : Vec 2 → ℝ := fun x => u x - heat D.q 2 u x with hw
      set v : Vec 2 → ℝ := fun x => heat D.q 2 u x - z with hv
      have hmu : MemLp u 2 (volume.restrict E) := memLp_restrict_of_isBounded hEb hloc
      have : IsFiniteMeasure (volume.restrict E) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hEfin.lt_top⟩
      have hmh : MemLp (heat D.q 2 u) 2 (volume.restrict E) :=
        P7.memLp_heat_restrict hq hmod two_pos hEb
      have hmw : MemLp w 2 (volume.restrict E) := hmu.sub hmh
      have hmv : MemLp v 2 (volume.restrict E) := hmh.sub (memLp_const z)
      have h1 : oscNorm E u ≤ l2Norm E w + l2Norm E v := by
        have h2 : oscNorm E u ≤ l2Norm E fun x => u x - z :=
          Real.sqrt_le_sqrt (P2.integralAverage_sq_sub_le hEfin hmu z)
        have e1 : (fun x => u x - z) = fun x => w x + v x := by
          funext x
          rw [hw, hv]
          ring
        rw [e1] at h2
        exact h2.trans (l2Norm_add_le' hmw hmv)
      have h3 : ENNReal.ofReal (l2Norm E w) ≤ ENNReal.ofReal k * Hw a := by
        have h4 := hcell Λ D.sbar a (D.phi a) (D.sig a) _ _ (h.isHomSample a ha) y ϱ hϱ e
        change l2Norm E w ≤ k * √((N.card : ℝ)⁻¹ * ∑ n ∈ N, D.X (translateCoeff n a) ^ 4)
          at h4
        refine (ENNReal.ofReal_le_ofReal h4).trans ?_
        rw [ENNReal.ofReal_mul hk0]
        refine mul_le_mul_right ?_ _
        have hcard : (0 : ℝ) < N.card := by exact_mod_cast hNne.card_pos
        have hS : 0 ≤ (N.card : ℝ)⁻¹ * ∑ n ∈ N, D.X (translateCoeff n a) ^ 4 :=
          mul_nonneg (inv_nonneg.2 hcard.le) (Finset.sum_nonneg fun n _ => by positivity)
        have h5 : ENNReal.ofReal (√((N.card : ℝ)⁻¹ *
            ∑ n ∈ N, D.X (translateCoeff n a) ^ 4)) ^ 2 = Hw a ^ 2 := by
          rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hS, hHw2, hτ,
            lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul (inv_nonneg.2 hcard.le),
            ENNReal.ofReal_inv_of_pos hcard, ENNReal.ofReal_natCast,
            ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity]
          congr 1
          change _ = ∫⁻ n in (N : Set (Fin 2 → ℤ)), Y a n ^ 2 ∂Measure.count
          rw [lintegral_finset]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Measure.count_singleton, mul_one, hY]
          dsimp only
          rw [← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]
        exact ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 h5.le)
      have h6 : ENNReal.ofReal (l2Norm E v) ≤ Hv a := by
        have h7 : ENNReal.ofReal (l2Norm E v) ^ 2 ≤ Hv a ^ 2 := by
          rw [hHv2]
          refine ofReal_l2Norm_sq_le hEm hmv hE0 hEfin fun x _ => ?_
          have e2 : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
          have s1 := enorm_scale_le hq hW ha (hgr a ha) e x le_rfl h2ϱ
          have s2 := enorm_point_le hq ha (hgr a ha) e x y hϱ0
          rw [← hu, e2] at s1
          rw [← hu] at s2
          have e3 : v x = -(heat D.q (ϱ ^ 2) u x - heat D.q 2 u x) +
              (heat D.q (ϱ ^ 2) u x - heat D.q (ϱ ^ 2) u y) := by
            rw [hv, hz]
            ring
          rw [e3]
          refine (enorm_add_le _ _).trans ?_
          rw [enorm_neg]
          exact add_le_add s1 s2
        exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h7
      have h8 : ‖G a‖ₑ = ENNReal.ofReal ϱ⁻¹ * ENNReal.ofReal (oscNorm E u) := by
        have h9 : 0 ≤ oscNorm E u := Real.sqrt_nonneg _
        rw [hG, ← ENNReal.ofReal_mul (inv_nonneg.2 hϱ0.le),
          Real.enorm_of_nonneg (mul_nonneg (inv_nonneg.2 hϱ0.le) h9)]
      rw [h8]
      refine mul_le_mul_right ?_ _
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      rw [ENNReal.ofReal_add (show 0 ≤ l2Norm E w from Real.sqrt_nonneg _)
        (show 0 ≤ l2Norm E v from Real.sqrt_nonneg _)]
      exact add_le_add h3 h6
    refine (eLpNorm_le_lpn hGm hp0 hp' hpt).trans ?_
    have hsum : Measurable fun a => ENNReal.ofReal k * Hw a + Hv a :=
      (hHwm.const_mul _).add hHvm
    rw [lpn_const_mul (one_pos.trans_le hr1) _ hsum]
    have h1 : lpn P p.toReal (fun a => ENNReal.ofReal k * Hw a + Hv a) ≤
        ENNReal.ofReal (k * Bw + Bv) := by
      refine (lpn_add_le hr1 (hHwm.const_mul _).aemeasurable hHvm.aemeasurable).trans ?_
      rw [lpn_const_mul (one_pos.trans_le hr1) _ hHwm,
        ENNReal.ofReal_add (mul_nonneg hk0 (sq_nonneg _))
          (mul_nonneg (by positivity) hBv0), ENNReal.ofReal_mul hk0]
      exact add_le_add (mul_le_mul_right hwB _) hvB
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hϱ0.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hy0 : 0 ≤ ϱ ^ (-α) := Real.rpow_nonneg hϱ0.le _
    have hinv : ϱ⁻¹ ≤ ϱ ^ (-α) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hϱ1 (by linarith)
    have t1 : ϱ⁻¹ * (k * Bw) ≤ K * M2 ^ 2 * Λ ^ m * M' * ϱ ^ (-α) * vecLen e := by
      have e1 : k * Bw = K * M2 ^ 2 * Λ ^ (mC + 2 * c.m) * vecLen e := by
        rw [hk, hBw, pow_add, mul_comm 2 c.m, pow_mul]
        ring
      have h2 : K * M2 ^ 2 * Λ ^ (mC + 2 * c.m) * vecLen e ≤
          K * M2 ^ 2 * (Λ ^ m * M') * vecLen e := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hKM) hlen
        exact hΛm'.trans (le_mul_of_one_le_right (pow_nonneg hΛ0 _) hM')
      rw [e1]
      refine (mul_le_mul hinv h2 ?_ hy0).trans (le_of_eq (by ring))
      exact mul_nonneg (mul_nonneg hKM (pow_nonneg hΛ0 _)) hlen
    have t2 : ϱ⁻¹ * Bv ≤ (12 * CK + 1) * Λ ^ m * M' * ϱ ^ (-α) * vecLen e := by
      have e1 : ϱ⁻¹ * Bv = (12 * CK + 1) * Λ * M' * ϱ ^ (-α) * vecLen e := by
        rw [hBv, ← hϱα]
        field_simp
      rw [e1]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛm (by positivity)) hM'0) hy0)
        hlen
    rw [mul_add]
    refine (add_le_add t1 t2).trans ?_
    have h3 : 0 ≤ Λ ^ m * M' * ϱ ^ (-α) * vecLen e :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hΛ0 _) hM'0) hy0) hlen
    have h4 := mul_le_mul_of_nonneg_right
      (show K * M2 ^ 2 + (12 * CK + 1) ≤ C by rw [hC]; linarith) h3
    linear_combination h4
  · intro t ϱ x ht htϱ hx
    have h2 : (0 : ℝ) < √2 := by positivity
    have ht0 : 0 < t := h2.trans_le ht
    have hϱ0 : 0 < ϱ := ht0.trans_le htϱ
    have hϱ1 : 1 ≤ ϱ := (Real.one_le_sqrt.2 one_le_two).trans (ht.trans htϱ)
    set G : CoeffSpace 2 → ℝ := fun a => heat D.q (t ^ 2) ((D.phi a).valAt e) x -
      heat D.q (t ^ 2) ((D.phi a).valAt e) 0 with hG
    have hGm : AEStronglyMeasurable G P := by
      have h1 := (hmeas.2 D.phi (Or.inl rfl) e).1 (t ^ 2) (pow_pos ht0 2)
      have h3 := h1.comp (measurable_const.prodMk measurable_id :
        Measurable fun a : CoeffSpace 2 => (x, a))
      refine h3.aestronglyMeasurable.congr ?_
      filter_upwards [h.ae_mem] with a ha
      simp only [Function.comp_apply, indicator_of_mem ha, hG]
    set S : Vec 2 → CoeffSpace 2 → ℝ≥0∞ := fun z a => scaleBd D e t ϱ (a, z) with hS
    set T : CoeffSpace 2 → ℝ≥0∞ := fun a => pointBd D e ϱ 0 (a, x) with hT
    have hSm : ∀ z, Measurable (S z) := fun z =>
      (measurable_scaleBd hq hW e _ _).comp (measurable_id.prodMk measurable_const)
    have hTm : Measurable T :=
      (measurable_pointBd (measurable_opV hVm hϱ0) e 0).comp
        (measurable_id.prodMk measurable_const)
    have hpt : ∀ᵐ a ∂P, ‖G a‖ₑ ≤ S x a + T a + S 0 a := by
      filter_upwards [h.ae_mem] with a ha
      set u : Vec 2 → ℝ := (D.phi a).valAt e with hu
      have s1 := enorm_scale_le hq hW ha (hgr a ha) e x ht htϱ
      have s2 := enorm_point_le hq ha (hgr a ha) e x 0 hϱ0
      have s3 := enorm_scale_le hq hW ha (hgr a ha) e 0 ht htϱ
      rw [← hu] at s1 s2 s3
      have e1 : G a = -(heat D.q (ϱ ^ 2) u x - heat D.q (t ^ 2) u x) +
          (heat D.q (ϱ ^ 2) u x - heat D.q (ϱ ^ 2) u 0) +
          (heat D.q (ϱ ^ 2) u 0 - heat D.q (t ^ 2) u 0) := by
        rw [hG]
        dsimp only
        rw [← hu]
        ring
      rw [e1]
      refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans ?_) s3)
      rw [enorm_neg]
      exact add_le_add s1 s2
    refine (eLpNorm_le_lpn hGm hp0 hp' hpt).trans ?_
    have hy0 : 0 ≤ ϱ ^ (-α) := Real.rpow_nonneg hϱ0.le _
    have hz0 : 0 ≤ ϱ ^ (1 - α) := Real.rpow_nonneg hϱ0.le _
    have hϱα : ϱ * ϱ ^ (-α) = ϱ ^ (1 - α) := by
      rw [sub_eq_add_neg, Real.rpow_add hϱ0, Real.rpow_one]
    set A : ℝ := 12 * CK * Λ * M' * vecLen e * ϱ ^ (1 - α) with hA
    have hA0 : 0 ≤ A := mul_nonneg (by positivity) hz0
    have hTB : lpn P p.toReal T ≤ ENNReal.ofReal (M' * vecLen e * ϱ ^ (1 - α)) := by
      refine (lpn_pointBd_le (M' := M') (α := α) hr1 (measurable_opV hVm hϱ0)
        (hrV ϱ hϱ1) e x 0).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [sub_zero]
      have h3 : vecLen x * vecLen e * (M' * ϱ ^ (-α)) ≤ ϱ * vecLen e * (M' * ϱ ^ (-α)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hlen) (mul_nonneg hM'0 hy0)
      refine h3.trans (le_of_eq ?_)
      rw [← hϱα]
      ring
    have h1 : lpn P p.toReal (fun a => S x a + T a + S 0 a) ≤
        ENNReal.ofReal (A + M' * vecLen e * ϱ ^ (1 - α) + A) := by
      have hST : Measurable fun a => S x a + T a := (hSm x).add hTm
      refine (lpn_add_le hr1 hST.aemeasurable (hSm 0).aemeasurable).trans ?_
      have hB0 : 0 ≤ M' * vecLen e * ϱ ^ (1 - α) := mul_nonneg (mul_nonneg hM'0 hlen) hz0
      rw [ENNReal.ofReal_add (add_nonneg hA0 hB0) hA0, ENNReal.ofReal_add hA0 hB0]
      refine add_le_add ((lpn_add_le hr1 (hSm x).aemeasurable hTm.aemeasurable).trans
        (add_le_add ?_ hTB)) ?_
      · exact hscale x t ϱ ht hϱ0.le
      · exact hscale 0 t ϱ ht hϱ0.le
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : 0 ≤ M' * vecLen e * ϱ ^ (1 - α) := mul_nonneg (mul_nonneg hM'0 hlen) hz0
    have hΛm1 : (1 : ℝ) ≤ Λ ^ m := one_le_pow₀ hΛ1
    have h4 : (24 * CK * Λ + 1) ≤ C * Λ ^ m := by
      have h5 : 24 * CK * Λ ≤ 24 * CK * Λ ^ m := mul_le_mul_of_nonneg_left hΛm (by positivity)
      have h6 : (24 * CK + 1) * Λ ^ m ≤ C * Λ ^ m :=
        mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (pow_nonneg hΛ0 _)
      linarith
    have h7 := mul_le_mul_of_nonneg_right h4 h3
    rw [hA]
    linear_combination h7

end P8

/-- **Lemma `l:osc`** (S22), from the measurability of the averages. -/
theorem Oscillation.proof_of (hM : AverageMeasurable.Stmt) : Oscillation.Stmt := by
  intro c hc
  obtain ⟨mC, K, hK, hcell⟩ := P8.exists_l2Norm_sub_heat_two_le c hc
  obtain ⟨CK, hker⟩ := GaussKernel.proof.2.2
  refine ⟨mC + 2 * c.m + 1, fun M p hp hp' =>
    ⟨K * |M (2 * p)| ^ 2 + 24 * max CK 0 + 1, ?_, ?_⟩⟩
  · have h1 := mul_nonneg hK (sq_nonneg |M (2 * p)|)
    have h2 := le_max_right CK 0
    linarith
  intro Λ P D h α M' hα hα1 hM' hrate e
  refine P8.oscillation_bounds hM hc hK (le_max_right CK 0) hcell (fun Λ q hq t ht => ?_) hp hp' h
    hα hα1 hM' hrate e
  refine ⟨(hker Λ q hq t ht).1, (hker Λ q hq t ht).2.trans ?_⟩
  have hΛ : 0 ≤ Λ := zero_le_one.trans (P7.one_le_lambda hq)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hΛ)
    (Real.rpow_nonneg ht.le _)

end HDHC.Plane
