module

public import HDHC.Proofs.Exterior.BandPrice.Calculus
public import HDHC.Proofs.Exterior.BandPrice.Levels
public import HDHC.Proofs.Exterior.BandPrice.Moments
public import HDHC.Proofs.Exterior.BandTail.Size

/-!
# The size of the band on a cell

Helper of `BandPrice.Stmt`. For a field `Z` and the two means of a band, the size on a cell collects
the suprema of the derivatives of the means of `Z` in the coordinates of `L` and their averages
along segments. It bounds the values and the segment integrals that the potential and the tensor of
the band need.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC.X8

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The size of the band at the point `a`. -/
@[expose] noncomputable def cellSize (χ : Vec d → ℝ) (L : Mat d) (M : Fin 2 → Mat d) (N : ℕ)
    (Z : Vec d → E) (a : Vec d) : ℝ≥0∞ :=
  ∑ i : Fin 2, ∑ k ∈ Finset.range (N + 1), ∑ j : Fin k → Fin d,
    (cellSupE (coordDeriv L j (kernelMean χ (M i) Z)) a +
      X6.segAvg χ (M i.rev) (cellSupE (coordDeriv L j (kernelMean χ (M i) Z))) a)

/-- The bounds that a finite size gives. -/
structure CellBound (χ : Vec d → ℝ) (L : Mat d) (M : Fin 2 → Mat d) (N : ℕ) (Z : Vec d → E)
    (a : Vec d) (Y : ℝ) : Prop where
  nonneg : 0 ≤ Y
  sup : ∀ i, ∀ k ≤ N, ∀ y ∈ cellAt a,
    ∑ j : Fin k → Fin d, ‖coordDeriv L j (kernelMean χ (M i) Z) y‖ ≤ Y
  avg : ∀ i, ∀ k ≤ N, ∑ j : Fin k → Fin d,
    X6.segAvg χ (M i.rev) (cellSupE (coordDeriv L j (kernelMean χ (M i) Z))) a ≤ ENNReal.ofReal Y

theorem continuous_coordDeriv {g : Vec d → E} (hg : ContDiff ℝ ∞ g) (L : Mat d) {k : ℕ}
    (j : Fin k → Fin d) : Continuous (coordDeriv L j g) := by
  have e : coordDeriv L j g = fun x => iteratedFDeriv ℝ k g x fun i => L *ᵥ Pi.single (j i) 1 :=
    funext (coordDeriv_eq_apply L j hg)
  rw [e]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Vec d) E
    fun i => L *ᵥ Pi.single (j i) 1).continuous.comp (hg.continuous_iteratedFDeriv (le_top_nat k))

omit [NormedSpace ℝ E] in
theorem exists_cellSupE_le {g : Vec d → E} (hg : Continuous g) (a : Vec d) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b, ‖b - a‖ ≤ R → cellSupE g b ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall a (R + 1)).exists_bound_of_continuousOn hg.continuousOn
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

omit [NormedSpace ℝ E] in
theorem segAvg_cellSupE_ne_top {χ : Vec d → ℝ} (hχ : IsBump χ) {M : Mat d} (hM : M.PosDef)
    {g : Vec d → E} (hg : Continuous g) (a : Vec d) :
    X6.segAvg χ M (cellSupE g) a ≠ ⊤ := by
  have hR : ∀ w : Vec d, MeanPotential.meanKernel χ M w ≠ 0 → ‖w‖ ≤ opNorm M := fun w hw =>
    X6.norm_le_of_vecNormSq_le (show 0 ≤ opNorm M from norm_nonneg _)
      (X6.vecNormSq_le_of_meanKernel_ne_zero hχ hM hw)
  obtain ⟨C, -, hC⟩ := exists_cellSupE_le hg a (opNorm M)
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal C) ENNReal.ofReal_ne_top
    (X6.segAvg_le hχ hM fun w hw s hs => hC _ ?_)
  have e : a - s • w - a = -(s • w) := by abel
  rw [e, norm_neg, norm_smul, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hR w hw)

theorem cellSize_ne_top {χ : Vec d → ℝ} (hχ : IsBump χ) (L : Mat d) {M : Fin 2 → Mat d}
    (hM : ∀ i, (M i).PosDef) (N : ℕ) {Z : Vec d → E} (hZ : LocallyIntegrable Z) (a : Vec d) :
    cellSize χ L M N Z a ≠ ⊤ := by
  unfold cellSize
  refine ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun k _ =>
    ENNReal.sum_ne_top.2 fun j _ => ?_
  have hc := continuous_coordDeriv (MeanPotential.contDiff_kernelMean hχ (hM i) hZ) L j
  refine ENNReal.add_ne_top.2 ⟨?_, segAvg_cellSupE_ne_top hχ (hM _) hc a⟩
  obtain ⟨C, -, hC⟩ := exists_cellSupE_le hc a 0
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC a (by simp))

theorem cellBound_toReal {χ : Vec d → ℝ} (hχ : IsBump χ) (L : Mat d) {M : Fin 2 → Mat d}
    (hM : ∀ i, (M i).PosDef) (N : ℕ) {Z : Vec d → E} (hZ : LocallyIntegrable Z) (a : Vec d) :
    CellBound χ L M N Z a (cellSize χ L M N Z a).toReal := by
  have hfin := cellSize_ne_top hχ L hM N hZ a
  have hle : ∀ i, ∀ k ≤ N, ∑ j : Fin k → Fin d,
      (cellSupE (coordDeriv L j (kernelMean χ (M i) Z)) a +
        X6.segAvg χ (M i.rev) (cellSupE (coordDeriv L j (kernelMean χ (M i) Z))) a) ≤
          cellSize χ L M N Z a := by
    intro i k hk
    refine le_trans ?_ (Finset.single_le_sum (s := Finset.univ) (fun _ _ => zero_le)
      (Finset.mem_univ i))
    exact Finset.single_le_sum (s := Finset.range (N + 1))
      (f := fun k => ∑ j : Fin k → Fin d, (cellSupE (coordDeriv L j (kernelMean χ (M i) Z)) a +
        X6.segAvg χ (M i.rev) (cellSupE (coordDeriv L j (kernelMean χ (M i) Z))) a))
      (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
  refine ⟨ENNReal.toReal_nonneg, fun i k hk y hy => ?_, fun i k hk => ?_⟩
  · have h1 : ∑ j : Fin k → Fin d, ‖coordDeriv L j (kernelMean χ (M i) Z) y‖ₑ ≤
        cellSize χ L M N Z a :=
      (Finset.sum_le_sum fun j _ => (enorm_le_cellSupE _ hy).trans le_self_add).trans
        (hle i k hk)
    simp only [← ofReal_norm] at h1
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _] at h1
    have h2 := ENNReal.toReal_mono hfin h1
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h2
  · rw [ENNReal.ofReal_toReal hfin]
    exact (Finset.sum_le_sum fun j _ => le_add_self).trans (hle i k hk)

/-! ## The segment integrals -/

omit [NormedSpace ℝ E] in
/-- An integral along the segments from a point of the cell of `a` is at most the average of the
suprema over the cells. -/
theorem lintegral_segment_le {χ : Vec d → ℝ} {M : Mat d} {a y : Vec d} (hy : y ∈ cellAt a)
    (h : Vec d → E) (g : Vec d → ℝ → ℝ≥0∞) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hg : ∀ w, MeanPotential.meanKernel χ M w ≠ 0 → ∀ s, g w s ≤ C * ‖h (y - s • w)‖ₑ) :
    ∫⁻ w, ENNReal.ofReal (MeanPotential.meanKernel χ M w) * ∫⁻ s in Icc (0 : ℝ) 1, g w s ≤
      C * X6.segAvg χ M (cellSupE h) a := by
  rw [X6.segAvg, ← lintegral_const_mul' _ _ hC]
  refine lintegral_mono fun w => ?_
  by_cases hw : MeanPotential.meanKernel χ M w = 0
  · simp [hw]
  rw [mul_left_comm, ← lintegral_const_mul' _ (fun s => cellSupE h (a - s • w)) hC]
  refine mul_le_mul_right (lintegral_mono fun s => ?_) _
  refine (hg w hw s).trans (mul_le_mul_right ?_ _)
  exact enorm_le_cellSupE h (X6.sub_mem_cellAt hy _)

/-- The inverse of `A` on the support of the kernel of `t B`. -/
theorem sqrt_inv_le_of_meanKernel_ne_zero {χ : Vec d → ℝ} (hχ : IsBump χ) {A B : Mat d}
    (hB : B.PosDef) {t κ : ℝ} (ht : 0 < t) (hκ : opNorm (A⁻¹ * B) ≤ κ) {w : Vec d}
    (hw : MeanPotential.meanKernel χ (t • B) w ≠ 0) : √(vecNormSq (A⁻¹ *ᵥ w)) ≤ t * κ := by
  have hM : (t • B).PosDef := hB.smul ht
  have h : χ ((t • B)⁻¹ *ᵥ w) ≠ 0 := fun h => hw (by simp [MeanPotential.meanKernel, h])
  obtain ⟨u, hu, hu'⟩ := hχ.support (subset_tsupport _ h)
  rw [zero_add, one_mulVec] at hu'
  have e : w = (t • B) *ᵥ u := by
    rw [← hu', mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM.det_pos.ne'),
      one_mulVec]
  have e2 : A⁻¹ *ᵥ w = t • ((A⁻¹ * B) *ᵥ u) := by
    rw [e, smul_mulVec, mulVec_smul, mulVec_mulVec]
  have hu1 : √(vecNormSq u) ≤ 1 := Real.sqrt_le_iff.2 ⟨zero_le_one, by rw [one_pow]; exact hu.le⟩
  have hκ0 : 0 ≤ κ := le_trans (norm_nonneg _) hκ
  rw [e2, CompactK1.vecNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.le]
  refine mul_le_mul_of_nonneg_left ?_ ht.le
  refine (sqrt_vecNormSq_le_opNorm _ _).trans ?_
  exact (mul_le_mul hκ hu1 (Real.sqrt_nonneg _) hκ0).trans_eq (mul_one _)

end HDHC.X8
