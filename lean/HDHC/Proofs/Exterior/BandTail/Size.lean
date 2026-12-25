module

public import HDHC.Proofs.Compact.CubeSup
public import HDHC.Proofs.Compact.FieldMeasurable
public import HDHC.Proofs.Compact.MeanPotential.Means
public import HDHC.Proofs.Compact.TailFour.Kernel

/-!
# Suprema over unit cells and averages along segments

Helper of `BandTail.Stmt`. The potential and the tensor of a band are averages of the two mean
fields along segments of length at most the diameter of the ellipsoid. So their size on a cell is
controlled by `∫ κ(w) ∫_0^1 sup_{C(a - s w)} |D| ds dw`, whose mean square is at most that of the
suprema over the cells.
-/

@[expose] public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC.X6

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- `sup_{C(a)} |D|`, over the closed unit cube with center `a`. -/
noncomputable def cellSupNorm (D : Vec d → Vec d) (a : Vec d) : ℝ≥0∞ := ⨆ y ∈ cellAt a, ‖D y‖ₑ

/-- `∫ κ_L(w) ∫_0^1 g(a - s w) ds dw`. -/
noncomputable def segAvg (χ : Vec d → ℝ) (L : Mat d) (g : Vec d → ℝ≥0∞) (a : Vec d) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (MeanPotential.meanKernel χ L w) *
    ∫⁻ s in Icc (0 : ℝ) 1, g (a - s • w)

theorem enorm_le_cellSupNorm (D : Vec d → Vec d) {a y : Vec d} (hy : y ∈ cellAt a) :
    ‖D y‖ₑ ≤ cellSupNorm D a :=
  le_iSup₂ (f := fun y _ => ‖D y‖ₑ) y hy

/-- The suprema of a continuous field over the cells near a point are bounded. -/
theorem exists_cellSupNorm_le {D : Vec d → Vec d} (hD : Continuous D) (a : Vec d) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b, ‖b - a‖ ≤ R → cellSupNorm D b ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall a (R + 1)).exists_bound_of_continuousOn hD.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun b hb => iSup₂_le fun y hy => ?_⟩
  have h1 : ‖y - b‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have h2 := mem_cellAt.1 hy i
    exact h2.trans (by norm_num)
  have h3 : y ∈ Metric.closedBall a (R + 1) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h4 := norm_sub_le_norm_sub_add_norm_sub y b a
    linarith
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((hC y h3).trans (le_max_left _ _))

theorem cellSupNorm_ne_top {D : Vec d → Vec d} (hD : Continuous D) (a : Vec d) :
    cellSupNorm D a ≠ ⊤ := by
  obtain ⟨C, -, hC⟩ := exists_cellSupNorm_le hD a 0
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC a (by simp))

theorem measurable_cellSupNorm {D : Ω → Vec d → Vec d} (hD : ∀ o, Continuous (D o))
    (hm : ∀ y, Measurable fun o => D o y) :
    Measurable fun p : Ω × Vec d => cellSupNorm (D p.1) p.2 := by
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense (closedCell d)
  have hmem : ∀ (a : Vec d) (q : closedCell d), a + (q : Vec d) ∈ cellAt a := fun a q => by
    rw [mem_cellAt, add_sub_cancel_left]
    exact q.2
  have e : (fun p : Ω × Vec d => cellSupNorm (D p.1) p.2) =
      fun p => ⨆ q ∈ Q, ‖D p.1 (p.2 + (q : Vec d))‖ₑ := by
    funext p
    refine le_antisymm (iSup₂_le fun y hy => ?_) (iSup₂_le fun q _ =>
      enorm_le_cellSupNorm _ (hmem p.2 q))
    have hcl : IsClosed {q : closedCell d |
        ‖D p.1 (p.2 + (q : Vec d))‖ₑ ≤ ⨆ q ∈ Q, ‖D p.1 (p.2 + (q : Vec d))‖ₑ} :=
      isClosed_le (((hD p.1).comp (continuous_const.add continuous_subtype_val)).enorm)
        continuous_const
    have hsub : Q ⊆ {q : closedCell d |
        ‖D p.1 (p.2 + (q : Vec d))‖ₑ ≤ ⨆ q ∈ Q, ‖D p.1 (p.2 + (q : Vec d))‖ₑ} :=
      fun q hq => le_iSup₂ (f := fun (q : closedCell d) _ => ‖D p.1 (p.2 + (q : Vec d))‖ₑ) q hq
    have h := closure_minimal hsub hcl (hQd ⟨y - p.2, mem_cellAt.1 hy⟩)
    simpa using h
  rw [e]
  refine Measurable.biSup Q hQc fun q _ => ?_
  exact ((TrialLoad.measurable_uncurry_of_continuous hD hm).comp
    (measurable_fst.prodMk (measurable_snd.add_const _))).enorm

theorem measurable_segAvg {χ : Vec d → ℝ} (hχ : Continuous χ) (L : Mat d)
    {g : Ω → Vec d → ℝ≥0∞} (hg : Measurable fun p : Ω × Vec d => g p.1 p.2) :
    Measurable fun p : Ω × Vec d => segAvg χ L (g p.1) p.2 := by
  have hk : Measurable fun w : Vec d => ENNReal.ofReal (MeanPotential.meanKernel χ L w) := by
    refine (Continuous.measurable ?_).ennreal_ofReal
    exact continuous_const.mul (hχ.comp (Continuous.matrix_mulVec continuous_const continuous_id))
  have h1 : Measurable fun q : ((Ω × Vec d) × Vec d) × ℝ => g q.1.1.1 (q.1.1.2 - q.2 • q.1.2) :=
    hg.comp (measurable_fst.fst.fst.prodMk
      (measurable_fst.fst.snd.sub (measurable_snd.smul measurable_fst.snd)))
  have h2 := h1.lintegral_prod_right' (ν := volume.restrict (Icc (0 : ℝ) 1))
  exact ((hk.comp measurable_snd).mul h2).lintegral_prod_right'

/-- An average of a bound is that bound. -/
theorem segAvg_le {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {g : Vec d → ℝ≥0∞} {a : Vec d} {B : ℝ≥0∞}
    (hg : ∀ w, MeanPotential.meanKernel χ L w ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1, g (a - s • w) ≤ B) :
    segAvg χ L g a ≤ B := by
  have hk : ∫⁻ w, ENNReal.ofReal (MeanPotential.meanKernel χ L w) = 1 := by
    have hi : Integrable (MeanPotential.meanKernel χ L) :=
      (MeanPotential.contDiff_meanKernel hχ.contDiff L).continuous.integrable_of_hasCompactSupport
        (MeanPotential.hasCompactSupport_meanKernel (MeanPotential.hasCompactSupport_bump hχ) hL)
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (MeanPotential.meanKernel_nonneg hχ hL)),
      MeanPotential.integral_meanKernel hχ hL, ENNReal.ofReal_one]
  have hm : Measurable fun w : Vec d => ENNReal.ofReal (MeanPotential.meanKernel χ L w) :=
    (MeanPotential.contDiff_meanKernel hχ.contDiff L).continuous.measurable.ennreal_ofReal
  have h : segAvg χ L g a ≤ ∫⁻ w, ENNReal.ofReal (MeanPotential.meanKernel χ L w) * B := by
    refine lintegral_mono fun w => ?_
    by_cases hw : MeanPotential.meanKernel χ L w = 0
    · simp [hw]
    refine mul_le_mul_right ?_ _
    refine (setLIntegral_mono' (g := fun _ => B) measurableSet_Icc
      fun s hs => hg w hw s hs).trans ?_
    simp
  rwa [lintegral_mul_const _ hm, hk, one_mul] at h

/-- The points of the support of the kernel of `P_L` are at distance at most `‖L‖`. -/
theorem vecNormSq_le_of_meanKernel_ne_zero {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d}
    (hL : L.PosDef) {w : Vec d} (hw : MeanPotential.meanKernel χ L w ≠ 0) :
    vecNormSq w ≤ opNorm L ^ 2 := by
  have h : χ (L⁻¹ *ᵥ w) ≠ 0 := fun h => hw (by simp [MeanPotential.meanKernel, h])
  obtain ⟨u, hu, hu'⟩ := hχ.support (subset_tsupport _ h)
  rw [zero_add, one_mulVec] at hu'
  have e : w = L *ᵥ u := by
    rw [← hu', mulVec_mulVec, mul_nonsing_inv L (isUnit_iff_ne_zero.2 hL.det_pos.ne'),
      one_mulVec]
  rw [e]
  refine (K7.vecNormSq_mulVec_le L u).trans ?_
  exact mul_le_of_le_one_right (sq_nonneg _) hu.le

theorem norm_le_of_vecNormSq_le {w : Vec d} {r : ℝ} (hr : 0 ≤ r) (h : vecNormSq w ≤ r ^ 2) :
    ‖w‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq ?_ hr
  refine le_trans ?_ h
  rw [vecNormSq, vecDot, sq]
  exact Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem segAvg_cellSupNorm_ne_top {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {D : Vec d → Vec d} (hD : Continuous D) (a : Vec d) :
    segAvg χ L (cellSupNorm D) a ≠ ⊤ := by
  have hr : 0 ≤ opNorm L := norm_nonneg _
  obtain ⟨C, -, hC⟩ := exists_cellSupNorm_le hD a (opNorm L)
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (segAvg_le hχ hL fun w hw s hs => hC _ ?_)
  have h1 := norm_le_of_vecNormSq_le hr (vecNormSq_le_of_meanKernel_ne_zero hχ hL hw)
  rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans h1

/-! ## Mean squares -/

theorem sq_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {h : α → ℝ≥0∞} (hh : AEMeasurable h μ) : (∫⁻ x, h x ∂μ) ^ 2 ≤ ∫⁻ x, h x ^ 2 ∂μ := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hh
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h1
  have h2 := ENNReal.rpow_le_rpow h1 (z := (2 : ℝ)) (by norm_num)
  rw [← ENNReal.rpow_mul] at h2
  norm_num at h2
  exact h2

/-- The mean square of an average along segments. -/
theorem lintegral_sq_segAvg_le {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {Q : Measure Ω} [SFinite Q] {W : Ω → ℝ≥0∞} (hW : Measurable W) {g : Ω → Vec d → ℝ≥0∞}
    (hg : Measurable fun p : Ω × Vec d => g p.1 p.2) {a : Vec d} {B : ℝ≥0∞}
    (hB : ∀ b, ∫⁻ o, W o * g o b ^ 2 ∂Q ≤ B) :
    ∫⁻ o, W o * segAvg χ L (g o) a ^ 2 ∂Q ≤ B := by
  set k : Vec d → ℝ≥0∞ := fun w => ENNReal.ofReal (MeanPotential.meanKernel χ L w) with hk
  have hkm : Measurable k :=
    (MeanPotential.contDiff_meanKernel hχ.contDiff L).continuous.measurable.ennreal_ofReal
  have hk1 : ∫⁻ w, k w = 1 := by
    have hi : Integrable (MeanPotential.meanKernel χ L) :=
      (MeanPotential.contDiff_meanKernel hχ.contDiff L).continuous.integrable_of_hasCompactSupport
        (MeanPotential.hasCompactSupport_meanKernel (MeanPotential.hasCompactSupport_bump hχ) hL)
    rw [hk, ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (MeanPotential.meanKernel_nonneg hχ hL)),
      MeanPotential.integral_meanKernel hχ hL, ENNReal.ofReal_one]
  have hμ : IsProbabilityMeasure (volume.withDensity k) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hk1]⟩
  have hν : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  set μ := (volume.withDensity k).prod (volume.restrict (Icc (0 : ℝ) 1)) with hμdef
  have h1 : Measurable fun q : Ω × (Vec d × ℝ) => g q.1 (a - q.2.2 • q.2.1) :=
    hg.comp (measurable_fst.prodMk
      (measurable_const.sub (measurable_snd.snd.smul measurable_snd.fst)))
  have e : ∀ o, segAvg χ L (g o) a = ∫⁻ p, g o (a - p.2 • p.1) ∂μ := by
    intro o
    have h2 : Measurable fun p : Vec d × ℝ => g o (a - p.2 • p.1) :=
      h1.comp measurable_prodMk_left
    rw [hμdef, lintegral_prod _ h2.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hkm h2.lintegral_prod_right']
    rfl
  have h3 : ∀ o, W o * segAvg χ L (g o) a ^ 2 ≤ ∫⁻ p, W o * g o (a - p.2 • p.1) ^ 2 ∂μ := by
    intro o
    have h2 : Measurable fun p : Vec d × ℝ => g o (a - p.2 • p.1) :=
      h1.comp measurable_prodMk_left
    rw [e o, lintegral_const_mul _ (h2.pow_const 2)]
    exact mul_le_mul_right (sq_lintegral_le h2.aemeasurable) _
  refine (lintegral_mono h3).trans ?_
  have h4 : Measurable fun q : Ω × (Vec d × ℝ) => W q.1 * g q.1 (a - q.2.2 • q.2.1) ^ 2 :=
    (hW.comp measurable_fst).mul (h1.pow_const 2)
  rw [lintegral_lintegral_swap h4.aemeasurable]
  refine (lintegral_mono fun p => hB _).trans ?_
  simp

/-! ## The size of a band on a cell -/

/-- The supremum of the mean field `P_M H` over a cell and its average for the ellipsoid of `M'`. -/
noncomputable def fieldSize (χ : Vec d → ℝ) (M M' : Mat d) (H : Vec d → Vec d) (a : Vec d) :
    ℝ≥0∞ :=
  cellSupNorm (kernelMean χ M H) a + segAvg χ M' (cellSupNorm (kernelMean χ M H)) a

/-- The size of the band of the two ellipsoids `L`, `L'` for the fields `G`, `J`. -/
noncomputable def bandSize (χ : Vec d → ℝ) (L L' : Mat d) (G J : Vec d → Vec d) (a : Vec d) :
    ℝ≥0∞ :=
  (fieldSize χ L L' G a + fieldSize χ L' L G a) + (fieldSize χ L L' J a + fieldSize χ L' L J a)

theorem fieldSize_ne_top {χ : Vec d → ℝ} (hχ : IsBump χ) {M M' : Mat d} (hM : M.PosDef)
    (hM' : M'.PosDef) {H : Vec d → Vec d} (hH : LocallyIntegrable H) (a : Vec d) :
    fieldSize χ M M' H a ≠ ⊤ := by
  have h := (MeanPotential.contDiff_kernelMean hχ hM hH).continuous
  exact ENNReal.add_ne_top.2 ⟨cellSupNorm_ne_top h a, segAvg_cellSupNorm_ne_top hχ hM' h a⟩

theorem bandSize_ne_top {χ : Vec d → ℝ} (hχ : IsBump χ) {L L' : Mat d} (hL : L.PosDef)
    (hL' : L'.PosDef) {G J : Vec d → Vec d} (hG : LocallyIntegrable G) (hJ : LocallyIntegrable J)
    (a : Vec d) : bandSize χ L L' G J a ≠ ⊤ :=
  ENNReal.add_ne_top.2
    ⟨ENNReal.add_ne_top.2 ⟨fieldSize_ne_top hχ hL hL' hG a, fieldSize_ne_top hχ hL' hL hG a⟩,
      ENNReal.add_ne_top.2 ⟨fieldSize_ne_top hχ hL hL' hJ a, fieldSize_ne_top hχ hL' hL hJ a⟩⟩

theorem add_sq_le_two (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow x y (p := 2) (by norm_num)
  norm_num at h
  exact h

theorem lintegral_sq_add_le {Q : Measure Ω} {W f g : Ω → ℝ≥0∞} (hW : Measurable W)
    (hf : Measurable f) (_hg : Measurable g) {B : ℝ≥0∞} (h1 : ∫⁻ o, W o * f o ^ 2 ∂Q ≤ B)
    (h2 : ∫⁻ o, W o * g o ^ 2 ∂Q ≤ B) : ∫⁻ o, W o * (f o + g o) ^ 2 ∂Q ≤ 4 * B := by
  have h : ∀ o, W o * (f o + g o) ^ 2 ≤ 2 * (W o * f o ^ 2 + W o * g o ^ 2) := fun o => by
    refine (mul_le_mul_right (add_sq_le_two _ _) _).trans_eq ?_
    ring
  have hm : Measurable fun o => W o * f o ^ 2 := hW.mul (hf.pow_const 2)
  refine (lintegral_mono h).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left hm]
  refine (mul_le_mul_right (add_le_add h1 h2) _).trans_eq ?_
  ring

section Random

variable {χ : Vec d → ℝ} {M M' : Mat d} {H : Ω → Vec d → Vec d}

theorem measurable_cellSupNorm_kernelMean (hχ : IsBump χ) (hM : M.PosDef)
    (hH : Measurable fun p : Ω × Vec d => H p.1 p.2) (hHi : ∀ o, LocallyIntegrable (H o)) :
    Measurable fun p : Ω × Vec d => cellSupNorm (kernelMean χ M (H p.1)) p.2 := by
  have h : Measurable fun p : Ω × Vec d => kernelMean χ M (H p.1) p.2 :=
    TrialLoad.measurable_kernelMean hχ.contDiff.continuous.measurable M (g := H) hH
  refine measurable_cellSupNorm (D := fun o => kernelMean χ M (H o))
    (fun o => (MeanPotential.contDiff_kernelMean hχ hM (hHi o)).continuous) fun y => ?_
  exact (h.comp (measurable_prodMk_right (y := y)) :)

theorem measurable_segAvg_cellSupNorm (hχ : IsBump χ) (hM : M.PosDef)
    (hH : Measurable fun p : Ω × Vec d => H p.1 p.2) (hHi : ∀ o, LocallyIntegrable (H o))
    (a : Vec d) :
    Measurable fun o => segAvg χ M' (cellSupNorm (kernelMean χ M (H o))) a := by
  have h := measurable_cellSupNorm_kernelMean hχ hM hH hHi
  have h2 : Measurable fun p : Ω × Vec d =>
      segAvg χ M' (cellSupNorm (kernelMean χ M (H p.1))) p.2 :=
    measurable_segAvg hχ.contDiff.continuous M'
      (g := fun o => cellSupNorm (kernelMean χ M (H o))) h
  exact (h2.comp (measurable_prodMk_right (y := a)) :)

theorem measurable_fieldSize (hχ : IsBump χ) (hM : M.PosDef)
    (hH : Measurable fun p : Ω × Vec d => H p.1 p.2) (hHi : ∀ o, LocallyIntegrable (H o))
    (a : Vec d) : Measurable fun o => fieldSize χ M M' (H o) a := by
  have h := measurable_cellSupNorm_kernelMean hχ hM hH hHi
  have h1 : Measurable fun o => cellSupNorm (kernelMean χ M (H o)) a :=
    (h.comp (measurable_prodMk_right (y := a)) :)
  exact (h1.add (measurable_segAvg_cellSupNorm (M' := M') hχ hM hH hHi a) :)

theorem lintegral_sq_fieldSize_le (hχ : IsBump χ) (hM : M.PosDef) (hM' : M'.PosDef)
    (hH : Measurable fun p : Ω × Vec d => H p.1 p.2) (hHi : ∀ o, LocallyIntegrable (H o))
    {Q : Measure Ω} [SFinite Q] {W : Ω → ℝ≥0∞} (hW : Measurable W) {B : ℝ≥0∞}
    (hB : ∀ b, ∫⁻ o, W o * cellSupNorm (kernelMean χ M (H o)) b ^ 2 ∂Q ≤ B) (a : Vec d) :
    ∫⁻ o, W o * fieldSize χ M M' (H o) a ^ 2 ∂Q ≤ 4 * B := by
  have h := measurable_cellSupNorm_kernelMean hχ hM hH hHi
  have h1 : Measurable fun o => cellSupNorm (kernelMean χ M (H o)) a :=
    (h.comp (measurable_prodMk_right (y := a)) :)
  refine lintegral_sq_add_le hW h1 (measurable_segAvg_cellSupNorm (M' := M') hχ hM hH hHi a)
    (hB a) ?_
  exact lintegral_sq_segAvg_le hχ hM' hW (g := fun o => cellSupNorm (kernelMean χ M (H o))) h hB

end Random

/-- The mean square of the size of a band. -/
theorem lintegral_sq_bandSize_le {χ : Vec d → ℝ} (hχ : IsBump χ) {L L' : Mat d} (hL : L.PosDef)
    (hL' : L'.PosDef) {G J : Ω → Vec d → Vec d}
    (hG : Measurable fun p : Ω × Vec d => G p.1 p.2) (hGi : ∀ o, LocallyIntegrable (G o))
    (hJ : Measurable fun p : Ω × Vec d => J p.1 p.2) (hJi : ∀ o, LocallyIntegrable (J o))
    {Q : Measure Ω} [SFinite Q] {W : Ω → ℝ≥0∞} (hW : Measurable W) {B : ℝ≥0∞}
    (hB : ∀ M : Mat d, M = L ∨ M = L' → ∀ b,
      ∫⁻ o, W o * cellSupNorm (kernelMean χ M (G o)) b ^ 2 ∂Q ≤ B ∧
      ∫⁻ o, W o * cellSupNorm (kernelMean χ M (J o)) b ^ 2 ∂Q ≤ B) (a : Vec d) :
    ∫⁻ o, W o * bandSize χ L L' (G o) (J o) a ^ 2 ∂Q ≤ 64 * B := by
  have g1 := measurable_fieldSize (M' := L') hχ hL hG hGi a
  have g2 := measurable_fieldSize (M' := L) hχ hL' hG hGi a
  have j1 := measurable_fieldSize (M' := L') hχ hL hJ hJi a
  have j2 := measurable_fieldSize (M' := L) hχ hL' hJ hJi a
  have h1 := lintegral_sq_fieldSize_le hχ hL hL' hG hGi hW
    (fun b => (hB L (Or.inl rfl) b).1) a
  have h2 := lintegral_sq_fieldSize_le hχ hL' hL hG hGi hW
    (fun b => (hB L' (Or.inr rfl) b).1) a
  have h3 := lintegral_sq_fieldSize_le hχ hL hL' hJ hJi hW
    (fun b => (hB L (Or.inl rfl) b).2) a
  have h4 := lintegral_sq_fieldSize_le hχ hL' hL hJ hJi hW
    (fun b => (hB L' (Or.inr rfl) b).2) a
  have hG2 := lintegral_sq_add_le hW g1 g2 h1 h2
  have hJ2 := lintegral_sq_add_le hW j1 j2 h3 h4
  refine (lintegral_sq_add_le hW (g1.add g2) (j1.add j2) hG2 hJ2).trans_eq ?_
  ring

end HDHC.X6
