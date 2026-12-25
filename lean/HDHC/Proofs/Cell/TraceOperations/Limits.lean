module

public import HDHC.Proofs.Cell.NormalTraceGreen.Traces

/-!
# Limit tools for `HDHC.TraceOperations.Stmt`

Convergence in `L²` of products with bounded factors that converge almost everywhere, and the
construction of an element of `H¹(O)` with its trace from Green's identity for all smooth fields.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace HDHC.CellC2

variable {d : ℕ}

/-- If `f ∈ L²` and the factors `a_n` converge almost everywhere with a bounded difference, then
`a_n f → a f` in `L²`. -/
theorem tendsto_eLpNorm_bdd_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f a : α → ℝ} {an : ℕ → α → ℝ} (hf : MemLp f 2 μ)
    (han : ∀ n, AEStronglyMeasurable (an n) μ) (ha : AEStronglyMeasurable a μ) (M : ℝ)
    (hb : ∀ n x, |an n x - a x| ≤ M)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => an n x) atTop (𝓝 (a x))) :
    Tendsto (fun n => eLpNorm (fun x => (an n x - a x) * f x) 2 μ) atTop (𝓝 0) := by
  have hm : ∀ n, AEStronglyMeasurable (fun x => (an n x - a x) * f x) μ := fun n =>
    ((han n).sub ha).mul hf.aestronglyMeasurable
  have hle : ∀ n x, ‖(an n x - a x) * f x‖ ≤ ‖M * f x‖ := by
    intro n x
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hb n x).trans (le_abs_self M)) (norm_nonneg _)
  have hmem : ∀ n, MemLp (fun x => (an n x - a x) * f x) 2 μ := fun n =>
    (hf.const_mul M).mono (hm n) (Eventually.of_forall (hle n))
  have h0 : Tendsto (fun n => ∫ x, ((an n x - a x) * f x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n x => ((an n x - a x) * f x) ^ 2) (f := fun _ => 0)
      (fun x => (M * f x) ^ 2) (fun n => (hm n).pow 2) (hf.const_mul M).integrable_sq
      (fun n => Eventually.of_forall fun x => by
        have := pow_le_pow_left₀ (norm_nonneg _) (hle n x) 2
        simpa only [norm_pow, Real.norm_eq_abs, sq_abs] using this)
      (by
        filter_upwards [hlim] with x hx
        have := ((hx.sub_const (a x)).mul_const (f x)).pow 2
        simpa using this)
    simpa using h
  have e : ∀ n, eLpNorm (fun x => (an n x - a x) * f x) 2 μ =
      ENNReal.ofReal √(∫ x, ((an n x - a x) * f x) ^ 2 ∂μ) := by
    intro n
    rw [integral_sq_eq_eLpNorm_sq (hmem n), Real.sqrt_sq ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hmem n).eLpNorm_ne_top]
  simp only [e]
  simpa using ENNReal.tendsto_ofReal h0.sqrt

/-- If `a_n → a` in `L²`, `b` is continuous and the differences `b(a_n) - b(a)` are bounded,
then `b(a_n) f → b(a) f` in `L²` for `f ∈ L²`. -/
theorem tendsto_eLpNorm_comp_bdd_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f a : α → ℝ} {an : ℕ → α → ℝ} (hf : MemLp f 2 μ)
    (han : ∀ n, AEStronglyMeasurable (an n) μ) (ha : AEStronglyMeasurable a μ)
    (h : Tendsto (fun n => eLpNorm (fun x => an n x - a x) 2 μ) atTop (𝓝 0))
    {b : ℝ → ℝ} (hbc : Continuous b) (M : ℝ) (hb : ∀ n x, |b (an n x) - b (a x)| ≤ M) :
    Tendsto (fun n => eLpNorm (fun x => (b (an n x) - b (a x)) * f x) 2 μ) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hm : TendstoInMeasure μ (fun n => an (ns n)) atTop a :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero (h.comp hns)
  obtain ⟨ms, hms, hae⟩ := hm.exists_seq_tendsto_ae
  refine ⟨ms, tendsto_eLpNorm_bdd_mul (a := fun x => b (a x))
    (an := fun n x => b (an (ns (ms n)) x)) hf
    (fun n => hbc.comp_aestronglyMeasurable (han _)) (hbc.comp_aestronglyMeasurable ha) M
    (fun n x => hb _ x) ?_⟩
  filter_upwards [hae] with x hx
  exact (hbc.tendsto _).comp hx

/-- A sequence that is dominated by one that tends to zero in `L²` tends to zero in `L²`. -/
theorem tendsto_eLpNorm_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f h : ℕ → α → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hle : ∀ n, ∀ᵐ x ∂μ, |f n x| ≤ |h n x|)
    (hh : Tendsto (fun n => eLpNorm (h n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le)
    fun n => eLpNorm_mono_ae (hf n) (by simpa only [Real.norm_eq_abs] using hle n)

theorem tendsto_eLpNorm_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : ℕ → α → ℝ} (hf : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0))
    (hg : Tendsto (fun n => eLpNorm (g n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => f n x + g n x) 2 μ) atTop (𝓝 0) := by
  have h := hf.add hg
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => eLpNorm_add_le one_le_two

/-- A sequence with `|f_n| ≤ c_n |g|`, where `c_n → 0` and `g ∈ L²`, tends to zero in `L²`. -/
theorem tendsto_eLpNorm_of_le_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g : α → ℝ} {c : ℕ → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg : MemLp g 2 μ) (hc : Tendsto c atTop (𝓝 0))
    (hle : ∀ n, ∀ᵐ x ∂μ, |f n x| ≤ c n * |g x|) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ENNReal.ofReal (c n) * eLpNorm g 2 μ) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hc) (b := eLpNorm g 2 μ)
      (Or.inr hg.eLpNorm_ne_top)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hf n) ?_ 2
  simpa only [Real.norm_eq_abs] using hle n

/-- From Green's identity for all smooth fields: `w ∈ H¹(O)` with gradient `Dw` and trace `g`. -/
theorem exists_h1_of_green {O : Box d} (hO : O.IsNondegenerate) {w g : Vec d → ℝ}
    {Dw : Vec d → Vec d} (hw : MemLp w 2 (volume.restrict O.toSet))
    (hDw : ∀ i, MemLp (fun x => Dw x i) 2 (volume.restrict O.toSet)) (hg : MemLp g 2 O.surface)
    (hid : ∀ Φ : Vec d → Vec d, ContDiff ℝ (⊤ : ℕ∞) Φ →
      ∫ x in O.toSet, (w x * divergence Φ x + vecDot (Dw x) (Φ x)) =
        ∫ x, g x * vecDot (Φ x) (O.outerNormal x) ∂O.surface) :
    ∃ W : H1Function O.toSet, W.toFun = w ∧ W.grad = Dw ∧ IsTrace O W g := by
  have hweak : ∀ i, HasWeakPartialDerivOn O.toSet i w fun x => Dw x i := by
    intro i φ hφ hφc hφs
    have h := hid (fun y => φ y • Pi.single i 1) (hφ.smul contDiff_const)
    have hdiv : ∀ y, divergence (fun y => φ y • (Pi.single i 1 : Vec d)) y =
        (fderiv ℝ φ y) (Pi.single i 1) := by
      intro y
      unfold divergence
      have hd := ((hφ.differentiable (by simp)) y).hasFDerivAt.smul_const (Pi.single i 1 : Vec d)
      rw [hd.fderiv]
      simp [Pi.single_apply]
    have hdot : ∀ y, vecDot (Dw y) (φ y • (Pi.single i 1 : Vec d)) = Dw y i * φ y := by
      intro y
      simp [vecDot, Pi.single_apply]
    have h0 : ∫ x, g x * vecDot (φ x • (Pi.single i 1 : Vec d)) (O.outerNormal x) ∂O.surface =
        0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [O.ae_surface_mem_boundary hO] with x hx
      have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem => hx.2 (hφs hmem)
      simp [this, vecDot]
    simp only [hdiv, hdot, h0] at h
    have i1 : IntegrableOn (fun x => w x * (fderiv ℝ φ x) (Pi.single i 1)) O.toSet :=
      hw.integrable_mul (memLp_box_of_continuous O
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const))
    have i2 : IntegrableOn (fun x => Dw x i * φ x) O.toSet :=
      (hDw i).integrable_mul (memLp_box_of_continuous O hφ.continuous)
    rw [integral_add i1 i2] at h
    linarith
  exact ⟨⟨w, Dw, hw, hDw, hweak⟩, rfl, rfl, hg, hid⟩

end HDHC.CellC2
