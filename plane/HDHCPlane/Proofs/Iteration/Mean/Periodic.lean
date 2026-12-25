import HDHCPlane.Proofs.Kernel.PeriodicKernel
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Periodic functions on the plane, and a weighted Cauchy-Schwarz inequality

Shared helpers of S23, S24 and S28: folding an integral over the plane onto the unit cell `C_0`, the
invariance of the integral over `C_0` under translations of a periodic function, and `‖∫ c H(z)
ν(dz)‖² ≤ ν(c) ∫ c ‖H(z)‖² ν(dz)` in `L²` of the law.
-/

open MeasureTheory Set

namespace HDHC.Plane.P11

/-- The open unit cell `C_0`. -/
def cell : Set (Vec 2) := (unitCell (0 : Fin 2 → ℤ)).toSet

theorem cell_eq_pi : cell = univ.pi fun _ : Fin 2 => Ioo (-(1 / 2) : ℝ) (1 / 2) := by
  ext x
  simp [cell, unitCell, Cube.toSet, intVec]

theorem measurableSet_cell : MeasurableSet cell := by
  rw [cell_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem cell_ae_eq_unitBox : cell =ᵐ[volume] P7.unitBox 0 := by
  have h : P7.unitBox 0 =
      univ.pi fun _ : Fin 2 => Ico (-(1 / 2) : ℝ) (1 / 2) := by
    unfold P7.unitBox
    congr 1
    funext i
    norm_num
  rw [cell_eq_pi, h, volume_pi]
  exact Measure.univ_pi_Ioo_ae_eq_Icc.trans Measure.univ_pi_Ico_ae_eq_Icc.symm

theorem volume_cell : volume cell = 1 := by
  rw [measure_congr cell_ae_eq_unitBox, P7.volume_unitBox]

instance isProbabilityMeasure_cell : IsProbabilityMeasure (volume.restrict cell) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_cell]⟩

/-- `ℤ²`-periodicity. -/
def IsPeriodic (F : Vec 2 → ℝ) : Prop := ∀ (n : Fin 2 → ℤ) z, F (z + intVec n) = F z

theorem intVec_neg' (n : Fin 2 → ℤ) : intVec (-n) = -intVec n := by
  funext i
  simp [intVec]

/-- The terms of the folded integral. -/
theorem hasSum_fold_terms {g F : Vec 2 → ℝ} (hg : Integrable g) (hF : Measurable F) {B : ℝ}
    (hB : ∀ x, ‖F x‖ ≤ B) (hper : IsPeriodic F) (y : Vec 2) :
    HasSum (fun n : Fin 2 → ℤ => ∫ z in P7.unitBox 0, g (y - z + intVec n) * F z)
      (∫ z, g (y - z) * F z) := by
  have hi : Integrable fun z => g (y - z) * F z :=
    (hg.comp_sub_left y).mul_bdd hF.aestronglyMeasurable (Filter.Eventually.of_forall hB)
  have h := (Equiv.neg (Fin 2 → ℤ)).hasSum_iff.2 (P7.hasSum_integral_unitBox hi)
  refine h.congr_fun fun n => ?_
  have hpre : (fun z : Vec 2 => z + intVec (-n)) ⁻¹' P7.unitBox (-n) = P7.unitBox 0 := by
    ext z
    simp only [mem_preimage, P7.unitBox, mem_univ_pi, mem_Ico, Pi.add_apply, intVec,
      Pi.zero_apply, Int.cast_zero]
    refine forall_congr' fun i => ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hc := (measurePreserving_add_right (volume : Measure (Vec 2))
    (intVec (-n))).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (intVec (-n))).measurableEmbedding
    (fun z => g (y - z) * F z) (P7.unitBox (-n))
  rw [hpre] at hc
  change _ = ∫ z in P7.unitBox (-n), g (y - z) * F z
  rw [← hc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [hper, intVec_neg']
  congr 2
  abel

/-- Folding onto the unit cell: `∫ g(y - z) F(z) dz = ∫_{C_0} ∑_n g(y - z + n) F(z) dz` for a
bounded periodic `F`. -/
theorem integral_fold {g F : Vec 2 → ℝ} (hg : Integrable g) (hg0 : ∀ x, 0 ≤ g x)
    (hF : Measurable F) {B : ℝ}
    (hB : ∀ x, ‖F x‖ ≤ B) (hper : IsPeriodic F) (y : Vec 2) :
    ∫ z, g (y - z) * F z = ∫ z in cell, (∑' n : Fin 2 → ℤ, g (y - z + intVec n)) * F z := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hgi (n : Fin 2 → ℤ) : Integrable fun z => g (y - z + intVec n) := by
    refine (hg.comp_sub_left (y + intVec n)).congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    congr 1
    abel
  have hi (n : Fin 2 → ℤ) : IntegrableOn (fun z => g (y - z + intVec n) * F z) (P7.unitBox 0) :=
    ((hgi n).mul_bdd hF.aestronglyMeasurable (Filter.Eventually.of_forall hB)).integrableOn
  have h1 : HasSum (fun n : Fin 2 → ℤ => ∫ z in P7.unitBox 0, g (y - z + intVec n))
      (∫ z, g (y - z)) := by
    have := hasSum_fold_terms (g := g) (F := fun _ => 1) hg measurable_const (B := 1)
      (fun _ => by simp) (fun _ _ => rfl) y
    simpa only [mul_one] using this
  have h2 : Summable fun n : Fin 2 → ℤ =>
      ∫ z in P7.unitBox 0, ‖g (y - z + intVec n) * F z‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (h1.summable.mul_right B)
    rw [← integral_mul_const]
    refine integral_mono (hi n).norm ((hgi n).mul_const B).integrableOn fun z => ?_
    rw [norm_mul, Real.norm_of_nonneg (hg0 _)]
    exact mul_le_mul_of_nonneg_left (hB z) (hg0 _)
  have h3 := hasSum_integral_of_summable_integral_norm hi h2
  have h4 := (hasSum_fold_terms hg hF hB hper y).unique h3
  rw [h4, setIntegral_congr_set cell_ae_eq_unitBox]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact tsum_mul_right

/-- The integral of a bounded periodic function over a translate of the unit cell. -/
theorem setIntegral_cell_translate {F : Vec 2 → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ x, ‖F x‖ ≤ B) (hper : IsPeriodic F) (x : Vec 2) :
    ∫ z in cell, F (x + z) = ∫ z in cell, F z := by
  set g : Vec 2 → ℝ := fun u => (P7.unitBox 0).indicator (fun _ => (1 : ℝ)) (-u) with hg
  have hgint : Integrable g := by
    have : Integrable ((P7.unitBox 0).indicator fun _ : Vec 2 => (1 : ℝ)) :=
      (integrableOn_const (by rw [P7.volume_unitBox]; simp)).integrable_indicator
        (P7.measurableSet_unitBox 0)
    exact this.comp_neg
  have hterm (w : Vec 2) (n : Fin 2 → ℤ) :
      g (w + intVec n) = (P7.unitBox n).indicator (fun _ => (1 : ℝ)) (-w) := by
    have : -(w + intVec n) ∈ P7.unitBox 0 ↔ -w ∈ P7.unitBox n := by
      simp only [P7.unitBox, mem_univ_pi, mem_Ico, Pi.add_apply, Pi.neg_apply, intVec,
        Pi.zero_apply, Int.cast_zero]
      refine forall_congr' fun i => ?_
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    change (P7.unitBox 0).indicator _ (-(w + intVec n)) = _
    by_cases h : -w ∈ P7.unitBox n
    · rw [indicator_of_mem h, indicator_of_mem (this.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt this.1 h)]
  have hsum1 (w : Vec 2) : HasSum (fun n : Fin 2 → ℤ => g (w + intVec n)) 1 := by
    set n₀ : Fin 2 → ℤ := fun i => ⌊(-w) i + 1 / 2⌋ with hn₀
    have h0 : -w ∈ P7.unitBox n₀ := (P7.mem_unitBox_iff _ _).2 rfl
    have := hasSum_single (f := fun n : Fin 2 → ℤ => g (w + intVec n)) n₀ fun n hn => by
      rw [hterm, indicator_of_notMem]
      exact fun h => hn (((P7.mem_unitBox_iff _ _).1 h).symm.trans
        ((P7.mem_unitBox_iff _ _).1 h0))
    rwa [hterm, indicator_of_mem h0] at this
  have h := integral_fold hgint (fun u => indicator_nonneg (fun _ _ => zero_le_one) _)
    hF hB hper x
  simp only [fun z => (hsum1 (x - z)).tsum_eq, one_mul] at h
  rw [← h, setIntegral_congr_set cell_ae_eq_unitBox, ← integral_indicator
    (P7.measurableSet_unitBox 0),
    ← integral_add_left_eq_self (μ := volume) (fun z => g (x - z) * F z) x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have e : -(x - (x + z)) = z := by abel
  simp only [hg, e]
  by_cases hz : z ∈ P7.unitBox 0
  · simp [hz]
  · simp [hz]

/-! ## The weighted Cauchy-Schwarz inequality -/

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

theorem sq_integral_mul_le {ν : Measure α} {c f : α → ℝ} (hc0 : ∀ z, 0 ≤ c z)
    (hc : Integrable c ν) (hf : AEStronglyMeasurable f ν)
    (h2 : Integrable (fun z => c z * f z ^ 2) ν) :
    (∫ z, c z * f z ∂ν) ^ 2 ≤ (∫ z, c z ∂ν) * ∫ z, c z * f z ^ 2 ∂ν := by
  have h1 : Integrable (fun z => c z * f z) ν := by
    refine (hc.add h2).mono' (hc.aestronglyMeasurable.mul hf)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 z), Pi.add_apply]
    have : |f z| ≤ 1 + f z ^ 2 := abs_le.2 ⟨by nlinarith [sq_nonneg (f z + 1)],
      by nlinarith [sq_nonneg (f z - 1)]⟩
    nlinarith [mul_le_mul_of_nonneg_left this (hc0 z)]
  have hq (t : ℝ) : 0 ≤ (∫ z, c z ∂ν) * (t * t) + (-2 * ∫ z, c z * f z ∂ν) * t +
      ∫ z, c z * f z ^ 2 ∂ν := by
    have h0 : 0 ≤ ∫ z, c z * (f z - t) ^ 2 ∂ν :=
      integral_nonneg fun z => mul_nonneg (hc0 z) (sq_nonneg _)
    have e : ∫ z, c z * (f z - t) ^ 2 ∂ν =
        ∫ z, ((t * t) * c z + (-2 * t) * (c z * f z) + c z * f z ^ 2) ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall fun z => by dsimp only; ring)
    have i1 : Integrable (fun z => (t * t) * c z) ν := hc.const_mul _
    have i2 : Integrable (fun z => (-2 * t) * (c z * f z)) ν := h1.const_mul _
    have i3 : Integrable (fun z => (t * t) * c z + (-2 * t) * (c z * f z)) ν := i1.add i2
    rw [e, integral_add i3 h2, integral_add i1 i2, integral_const_mul,
      integral_const_mul] at h0
    linarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith [hd]

/-- `‖∫ c(z) H(z) ν(dz)‖_2² ≤ ν(c) ∫ c(z) ‖H(z)‖_2² ν(dz)`. -/
theorem integral_sq_weight_le {ν : Measure α} [SFinite ν] {P : Measure Ω} [IsFiniteMeasure P]
    {c : α → ℝ} {H : α → Ω → ℝ} (hc0 : ∀ z, 0 ≤ c z) (hcm : Measurable c) (hc : Integrable c ν)
    (hH : Measurable (Function.uncurry H)) {S : ℝ} (hL : ∀ z, MemLp (H z) 2 P)
    (hS : ∀ z, ∫ a, H z a ^ 2 ∂P ≤ S) :
    MemLp (fun a => ∫ z, c z * H z a ∂ν) 2 P ∧
      ∫ a, (∫ z, c z * H z a ∂ν) ^ 2 ∂P ≤
        (∫ z, c z ∂ν) * ∫ z, c z * ∫ a, H z a ^ 2 ∂P ∂ν := by
  have hF : Measurable fun p : α × Ω => c p.1 * H p.1 p.2 ^ 2 :=
    (hcm.comp measurable_fst).mul (hH.pow_const 2)
  have hI0 : Measurable fun z => ∫ a, H z a ^ 2 ∂P :=
    ((hH.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hI : Integrable (fun z => c z * ∫ a, H z a ^ 2 ∂P) ν := by
    refine (hc.mul_const S).mono' (hcm.mul hI0).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hc0 z) (integral_nonneg fun _ => sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hS z) (hc0 z)
  have hprod : Integrable (fun p : α × Ω => c p.1 * H p.1 p.2 ^ 2) (ν.prod P) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun z => (hL z).integrable_sq.const_mul (c z)
    · refine hI.congr (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      exact (Real.norm_of_nonneg (mul_nonneg (hc0 z) (sq_nonneg _))).symm
  have hsw : ∫ a, ∫ z, c z * H z a ^ 2 ∂ν ∂P = ∫ z, c z * ∫ a, H z a ^ 2 ∂P ∂ν := by
    rw [← integral_integral_swap (f := fun z a => c z * H z a ^ 2) hprod]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => integral_const_mul _ _)
  have hpt : ∀ᵐ a ∂P, (∫ z, c z * H z a ∂ν) ^ 2 ≤
      (∫ z, c z ∂ν) * ∫ z, c z * H z a ^ 2 ∂ν := by
    filter_upwards [hprod.prod_left_ae] with a ha
    exact sq_integral_mul_le hc0 hc
      (hH.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ha
  have hR : Integrable (fun a => (∫ z, c z ∂ν) * ∫ z, c z * H z a ^ 2 ∂ν) P :=
    hprod.integral_prod_right.const_mul _
  have hXm : AEStronglyMeasurable (fun a => ∫ z, c z * H z a ∂ν) P :=
    (((hcm.comp measurable_fst).mul hH).stronglyMeasurable.integral_prod_left'
      (μ := ν)).aestronglyMeasurable
  have hsq : Integrable (fun a => (∫ z, c z * H z a ∂ν) ^ 2) P := by
    refine hR.mono' (hXm.pow 2) ?_
    filter_upwards [hpt] with a ha
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq hXm).2 hsq, ?_⟩
  refine (integral_mono_ae hsq hR hpt).trans (le_of_eq ?_)
  rw [integral_const_mul, hsw]

end HDHC.Plane.P11
