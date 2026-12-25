module

public import HDHC.Defs.Coefficient
public import Homogenization.Sobolev.W1p.GlobalMollifierLp
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Mollification followed by an affine map close to the identity

Helpers for the density lemma: if `V ∈ L²(ℝ^d)`, `T_n` are diagonal affine
maps that tend to the identity and `δ_n → 0`, then `(K_{δ_n} ⋆ V) ∘ T_n → V` in `L²(O)` for every
bounded set `O`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Convolution Topology ENNReal

namespace HDHC.CellC2

noncomputable section

variable {d : ℕ}

/-! ## The mollifier -/

/-- The mollification kernel of radius `δ`. -/
def kern (δ : ℝ) : Vec d → ℝ :=
  Homogenization.scaledConvexApproxKernel (Homogenization.unitConvexApproxKernel (d := d)) δ

/-- The mollification of `V` at radius `δ`. -/
def moll (δ : ℝ) (V : Vec d → ℝ) : Vec d → ℝ :=
  kern δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V

theorem contDiff_kern (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (kern (d := d) δ) :=
  Homogenization.contDiff_scaledConvexApproxKernel
    Homogenization.isConvexApproxKernel_unitConvexApproxKernel δ

theorem hasCompactSupport_kern {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (kern (d := d) δ) :=
  Homogenization.hasCompactSupport_scaledConvexApproxKernel
    Homogenization.isConvexApproxKernel_unitConvexApproxKernel.compactSupport hδ

theorem kern_eq_zero {δ : ℝ} (hδ : 0 < δ) {t : Vec d} (ht : δ < ‖t‖) : kern δ t = 0 := by
  have h : Homogenization.unitConvexApproxKernel (d := d) (δ⁻¹ • t) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have h1 := Homogenization.isConvexApproxKernel_unitConvexApproxKernel.support_subset_closedBall
      hmem
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ.le),
      inv_mul_le_one₀ hδ] at h1
    exact ht.not_ge h1
  simp [kern, Homogenization.scaledConvexApproxKernel, h]

theorem moll_apply (δ : ℝ) (V : Vec d → ℝ) (w : Vec d) :
    moll δ V w = ∫ y, kern δ (w - y) * V y := by
  rw [moll, convolution_eq_swap]
  rfl

theorem contDiff_moll {δ : ℝ} (hδ : 0 < δ) {V : Vec d → ℝ} (hV : LocallyIntegrable V volume) :
    ContDiff ℝ (⊤ : ℕ∞) (moll δ V) :=
  (hasCompactSupport_kern hδ).contDiff_convolution_left _ (contDiff_kern δ) hV

theorem fderiv_moll {δ : ℝ} (hδ : 0 < δ) {V : Vec d → ℝ} (hV : LocallyIntegrable V volume)
    (w v : Vec d) :
    (fderiv ℝ (moll δ V) w) v = ∫ y, (fderiv ℝ (kern δ) (w - y)) v * V y := by
  have hK : ContDiff ℝ 1 (kern (d := d) δ) := (contDiff_kern δ).of_le (by exact_mod_cast le_top)
  have h := (hasCompactSupport_kern (d := d) hδ).hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) hK hV w
  unfold moll
  rw [h.fderiv]
  have hex : ConvolutionExistsAt (fderiv ℝ (kern (d := d) δ)) V w
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Vec d)) volume :=
    ((hasCompactSupport_kern (d := d) hδ).fderiv ℝ).convolutionExists_left _
      (hK.continuous_fderiv one_ne_zero) hV w
  rw [convolution_def, ContinuousLinearMap.integral_apply hex.integrable,
    ← integral_sub_left_eq_self (fun y => (fderiv ℝ (kern δ) (w - y)) v * V y) volume w]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [ContinuousLinearMap.precompL_apply]

theorem tendsto_moll {V : Vec d → ℝ} (hV : MemLp V 2 volume) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (h0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => moll (δ n) V x - V x) 2 volume) atTop (𝓝 0) := by
  have h := Homogenization.tendsto_eLpNorm_sub_zero_convolution_scaledConvexApproxKernel
    (ρ := Homogenization.unitConvexApproxKernel (d := d)) (g := V) (p := 2)
    Homogenization.isConvexApproxKernel_unitConvexApproxKernel one_le_two ENNReal.ofNat_ne_top hV
    (r := 1) one_pos h0 (Eventually.of_forall hδ)
  simpa [moll, kern] using h

/-! ## Diagonal affine maps -/

/-- The map `x ↦ (p_i x_i + q_i)_i`. -/
def diagAff (p q : Fin d → ℝ) (x : Vec d) : Vec d := fun i => p i * x i + q i

theorem contDiff_diagAff (p q : Fin d → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (diagAff p q) :=
  contDiff_pi.2 fun i => (contDiff_const.mul (contDiff_apply ℝ ℝ i)).add contDiff_const

theorem fderiv_comp_diagAff (p q : Fin d → ℝ) {f : Vec d → ℝ} (hf : Differentiable ℝ f)
    (x : Vec d) (i : Fin d) :
    (fderiv ℝ (fun y => f (diagAff p q y)) x) (Pi.single i 1) =
      p i * (fderiv ℝ f (diagAff p q x)) (Pi.single i 1) := by
  let L : Vec d →L[ℝ] Vec d :=
    ContinuousLinearMap.pi fun j => p j • ContinuousLinearMap.proj (φ := fun _ : Fin d => ℝ) j
  have h : HasFDerivAt (diagAff p q) L x :=
    hasFDerivAt_pi.2 fun j => ((hasFDerivAt_apply j x).const_mul (p j)).add_const (q j)
  have e : L (Pi.single i 1 : Vec d) = p i • (Pi.single i 1 : Vec d) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [L]
    · simp [L, hj]
  have h2 := ((hf _).hasFDerivAt.comp x h).fderiv
  rw [Function.comp_def] at h2
  rw [h2, ContinuousLinearMap.comp_apply, e, map_smul, smul_eq_mul]

theorem measurable_diagAff (p q : Fin d → ℝ) : Measurable (diagAff p q) :=
  (contDiff_diagAff p q).continuous.measurable

theorem map_diagAff_volume {p : Fin d → ℝ} (hp : ∀ i, 0 < p i) (q : Fin d → ℝ) :
    Measure.map (diagAff p q) volume = ENNReal.ofReal (∏ i, p i)⁻¹ • volume := by
  have hdet : (Matrix.diagonal p).det = ∏ i, p i := Matrix.det_diagonal
  have hpos : 0 < ∏ i, p i := Finset.prod_pos fun i _ => hp i
  have h1 := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := Matrix.diagonal p)
    (by rw [hdet]; exact hpos.ne')
  have e : diagAff p q = (fun y => y + q) ∘ Matrix.toLin' (Matrix.diagonal p) := by
    funext x i
    simp [diagAff, Matrix.mulVec_diagonal]
  have hm : Measurable (Matrix.toLin' (Matrix.diagonal p)) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  rw [e, ← Measure.map_map (measurable_add_const q) hm, h1,
    Measure.map_smul _ (measurable_add_const q).aemeasurable,
    map_add_right_eq_self, hdet, abs_of_pos (inv_pos.2 hpos)]

theorem eLpNorm_comp_diagAff_le {p : Fin d → ℝ} (hp : ∀ i, 1 / 2 ≤ p i) (q : Fin d → ℝ)
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => f (diagAff p q x)) 2 volume ≤
      (2 ^ d : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm f 2 volume := by
  have hp0 : ∀ i, 0 < p i := fun i => lt_of_lt_of_le (by norm_num) (hp i)
  have hmap := map_diagAff_volume hp0 q
  have hc : ENNReal.ofReal (∏ i, p i)⁻¹ ≤ 2 ^ d := by
    have h1 : (1 / 2 : ℝ) ^ d ≤ ∏ i, p i := by
      have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin d => (1 / 2 : ℝ)) (g := p)
        (fun _ _ => by norm_num) fun i _ => hp i
      simpa using this
    have h2 : (∏ i, p i)⁻¹ ≤ 2 ^ d := by
      have := inv_anti₀ (by positivity) h1
      simpa [one_div, inv_pow] using this
    refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
    rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  have hf' : AEStronglyMeasurable f (Measure.map (diagAff p q) volume) := by
    rw [hmap]
    exact hf.smul_measure _
  have h3 : eLpNorm (fun x => f (diagAff p q x)) 2 volume =
      eLpNorm f 2 (Measure.map (diagAff p q) volume) :=
    (eLpNorm_map_measure hf' (measurable_diagAff p q).aemeasurable).symm
  have hle : Measure.map (diagAff p q) volume ≤ (2 ^ d : ℝ≥0∞) • volume := by
    rw [hmap]
    refine Measure.le_iff.2 fun s _ => ?_
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_left hc _
  rw [h3]
  refine (eLpNorm_mono_measure f hle).trans_eq ?_
  rw [eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top _ _ hf, smul_eq_mul]
  norm_num

/-! ## Convergence in `L²` of a bounded set -/

theorem tendsto_eLpNorm_comp_diagAff_sub {V : Vec d → ℝ} (hV : MemLp V 2 volume)
    {O : Set (Vec d)} (hOm : MeasurableSet O) (hOv : volume O ≠ ⊤) {R : ℝ}
    (hOb : ∀ x ∈ O, ‖x‖ ≤ R) {p q : ℕ → Fin d → ℝ} (hp : ∀ n i, 1 / 2 ≤ p n i)
    (hp1 : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 1))
    (hq0 : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => V (diagAff (p n) (q n) x) - V x) 2 (volume.restrict O))
      atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  set C : ℝ≥0∞ := (2 ^ d : ℝ≥0∞) ^ (1 / 2 : ℝ) with hC
  have hCtop : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  -- the continuous approximation
  have h3 : ε / 3 ≠ 0 := (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top).ne'
  have h3C : ε / 3 / (C + 1) ≠ 0 :=
    (ENNReal.div_pos h3 (ENNReal.add_ne_top.2 ⟨hCtop, ENNReal.one_ne_top⟩)).ne'
  obtain ⟨g, hgs, hgV, hgc, hgm⟩ := hV.exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top h3C
  have huc : UniformContinuous g := hgs.uniformContinuous_of_continuous hgc
  have hfin : IsFiniteMeasure ((volume : Measure (Vec d)).restrict O) :=
    ⟨by simpa using hOv.lt_top⟩
  have hsmall : ∀ e : ℝ≥0∞, e ≠ 0 → ∀ᶠ n in atTop,
      eLpNorm (fun x => g (diagAff (p n) (q n) x) - g x) 2 (volume.restrict O) ≤ e := by
    intro e he
    have hM : (volume.restrict O) Set.univ ^ ((2 : ℝ≥0∞).toReal⁻¹) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
    have ht : Tendsto (fun η : ℝ => (volume.restrict O) Set.univ ^ ((2 : ℝ≥0∞).toReal⁻¹) *
        ENNReal.ofReal η) (𝓝 0) (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ))))
        (Or.inr hM)
      simpa using this
    obtain ⟨η, hη, hηpos⟩ : ∃ η : ℝ, (volume.restrict O) Set.univ ^ ((2 : ℝ≥0∞).toReal⁻¹) *
        ENNReal.ofReal η ≤ e ∧ 0 < η := by
      have h1 := ht.eventually_le_const (u := e) (pos_iff_ne_zero.2 he)
      exact ((h1.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.1 huc η hηpos
    have hTx : ∀ᶠ n in atTop, ∀ i, |p n i - 1| * (|R| + 1) + |q n i| < δ := by
      refine eventually_all.2 fun i => ?_
      have : Tendsto (fun n => |p n i - 1| * (|R| + 1) + |q n i|) atTop (𝓝 0) := by
        have := (((hp1 i).sub_const 1).abs.mul_const (|R| + 1)).add (hq0 i).abs
        simpa using this
      exact this.eventually_lt_const hδ
    filter_upwards [hTx] with n hn
    refine le_trans ?_ hη
    have hgT : Continuous fun x => g (diagAff (p n) (q n) x) :=
      hgc.comp (contDiff_diagAff (p n) (q n)).continuous
    refine eLpNorm_le_of_ae_bound (hgT.sub hgc).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hOm] with x hx
    rw [← dist_eq_norm]
    refine (hδg ?_).le
    rw [dist_eq_norm, pi_norm_lt_iff hδ]
    intro i
    have hxi : |x i| ≤ |R| + 1 := by
      have := (norm_le_pi_norm x i).trans (hOb x hx)
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self R]
    have e1 : (diagAff (p n) (q n) x - x) i = (p n i - 1) * x i + q n i := by
      simp only [diagAff, Pi.sub_apply]; ring
    rw [e1, Real.norm_eq_abs]
    refine lt_of_le_of_lt ((abs_add_le _ _).trans ?_) (hn i)
    rw [abs_mul]
    gcongr
  filter_upwards [hsmall _ h3] with n hn
  have hTm := measurable_diagAff (p n) (q n)
  have hVm := hV.aestronglyMeasurable
  have hgm' : AEStronglyMeasurable g volume := hgm.aestronglyMeasurable
  have hqmp : Measure.QuasiMeasurePreserving (diagAff (p n) (q n)) volume volume := by
    refine ⟨hTm, ?_⟩
    rw [map_diagAff_volume (fun i => lt_of_lt_of_le (by norm_num) (hp n i))]
    exact Measure.smul_absolutelyContinuous
  have hVT := hVm.comp_quasiMeasurePreserving hqmp
  have hgT := hgm'.comp_quasiMeasurePreserving hqmp
  have split : (fun x => V (diagAff (p n) (q n) x) - V x) =
      (fun x => (V (diagAff (p n) (q n) x) - g (diagAff (p n) (q n) x)) +
        ((g (diagAff (p n) (q n) x) - g x) + (g x - V x))) := by
    funext x; ring
  rw [split]
  have m1 := (hVT.sub hgT).restrict (s := O)
  have m2 := (hgT.sub hgm').restrict (s := O)
  have m3 := (hgm'.sub hVm).restrict (s := O)
  have b1 : eLpNorm (fun x => V (diagAff (p n) (q n) x) - g (diagAff (p n) (q n) x)) 2
      (volume.restrict O) ≤ ε / 3 := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    refine (eLpNorm_comp_diagAff_le (hp n) (q n) (f := fun y => V y - g y)
      (hVm.sub hgm')).trans ?_
    calc C * eLpNorm (V - g) 2 volume
        ≤ (C + 1) * (ε / 3 / (C + 1)) := by gcongr; exact le_self_add
      _ ≤ ε / 3 := ENNReal.mul_div_le
  have b3 : eLpNorm (fun x => g x - V x) 2 (volume.restrict O) ≤ ε / 3 := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    have : (fun x => g x - V x) = -(V - g) := by funext x; simp
    rw [this, eLpNorm_neg]
    exact hgV.trans (ENNReal.div_le_of_le_mul
      (le_mul_of_one_le_right' (le_add_self)))
  refine (eLpNorm_add_le one_le_two).trans ?_
  refine (add_le_add b1 ((eLpNorm_add_le one_le_two).trans (add_le_add hn b3))).trans_eq ?_
  rw [← add_assoc, ENNReal.add_thirds]

/-- Mollification followed by an affine map close to the identity tends to the identity in
`L²` of a bounded set. -/
theorem tendsto_moll_comp {V : Vec d → ℝ} (hV : MemLp V 2 volume) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    {O : Set (Vec d)} (hOm : MeasurableSet O) (hOv : volume O ≠ ⊤) {R : ℝ}
    (hOb : ∀ x ∈ O, ‖x‖ ≤ R) {p q : ℕ → Fin d → ℝ} (hp : ∀ n i, 1 / 2 ≤ p n i)
    (hp1 : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 1))
    (hq0 : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => moll (δ n) V (diagAff (p n) (q n) x) - V x) 2
      (volume.restrict O)) atTop (𝓝 0) := by
  set C : ℝ≥0∞ := (2 ^ d : ℝ≥0∞) ^ (1 / 2 : ℝ) with hC
  have hCtop : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  have h1 := ENNReal.Tendsto.const_mul (tendsto_moll hV hδ hδ0) (Or.inr hCtop)
  have h2 := h1.add (tendsto_eLpNorm_comp_diagAff_sub hV hOm hOv hOb hp hp1 hq0)
  rw [mul_zero, add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun n => ?_
  have hloc : LocallyIntegrable V volume := hV.locallyIntegrable one_le_two
  have hMm : AEStronglyMeasurable (fun y => moll (δ n) V y - V y) volume :=
    (contDiff_moll (hδ n) hloc).continuous.aestronglyMeasurable.sub hV.aestronglyMeasurable
  have hqmp : Measure.QuasiMeasurePreserving (diagAff (p n) (q n)) volume volume := by
    refine ⟨measurable_diagAff _ _, ?_⟩
    rw [map_diagAff_volume (fun i => lt_of_lt_of_le (by norm_num) (hp n i))]
    exact Measure.smul_absolutelyContinuous
  have a := (hMm.comp_quasiMeasurePreserving hqmp).restrict (s := O)
  have b := ((hV.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).sub
    hV.aestronglyMeasurable).restrict (s := O)
  have split : (fun x => moll (δ n) V (diagAff (p n) (q n) x) - V x) =
      (fun x => (moll (δ n) V (diagAff (p n) (q n) x) - V (diagAff (p n) (q n) x)) +
        (V (diagAff (p n) (q n) x) - V x)) := by
    funext x; ring
  rw [split]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  exact eLpNorm_comp_diagAff_le (hp n) (q n) hMm

end

end HDHC.CellC2
