module

public import HDHC.Proofs.Compact.MeanPotential
public import HDHC.Proofs.Exterior.BandTail.Size

/-!
# The band on one cell

Helper of `BandTail.Stmt`. For one sample: the potential `f = (P_L - P_{L'}) Φ` and the tensor `s =
σ₊ - σ₋` of (7.11) with skew matrix zero are bounded on a cell by `‖L'‖` times the size of the band,
`div s = (P_L - P_{L'}) J` and `∇f = (P_L - P_{L'}) ∇Φ`.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC.X6

variable {d : ℕ}

theorem abs_apply_le_opNorm (M : Mat d) (i j : Fin d) : |M i j| ≤ opNorm M := by
  have h := K7.vecNormSq_mulVec_le M (Pi.single j 1)
  have h1 : vecNormSq (Pi.single j (1 : ℝ) : Vec d) = 1 := by
    simp [vecNormSq, vecDot, Pi.single_apply]
  have h2 : (M *ᵥ Pi.single j 1) i = M i j := by
    rw [mulVec_single_one]
    rfl
  rw [h1, mul_one] at h
  refine abs_le_of_sq_le_sq (le_trans ?_ h) (norm_nonneg _)
  rw [← h2, vecNormSq, vecDot, sq]
  exact Finset.single_le_sum (f := fun k => (M *ᵥ Pi.single j 1) k * (M *ᵥ Pi.single j 1) k)
    (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem sqrt_vecNormSq_le_norm (v : Vec d) : √(vecNormSq v) ≤ √d * ‖v‖ := by
  have h : vecNormSq v ≤ d * ‖v‖ ^ 2 := by
    rw [vecNormSq, vecDot]
    have h1 : ∀ i ∈ Finset.univ, v i * v i ≤ ‖v‖ ^ 2 := fun i _ => by
      have h2 := norm_le_pi_norm v i
      rw [Real.norm_eq_abs] at h2
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    refine (Finset.sum_le_sum h1).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem sub_mem_cellAt {a y : Vec d} (hy : y ∈ cellAt a) (v : Vec d) : y - v ∈ cellAt (a - v) := by
  rw [mem_cellAt] at hy ⊢
  rwa [sub_sub_sub_cancel_right]

/-- An integral along the segments from `y` is at most the average over the cells. -/
theorem lintegral_segment_le {χ : Vec d → ℝ} (hχ : IsBump χ) {M : Mat d} (hM : M.PosDef)
    {a y : Vec d} (hy : y ∈ cellAt a) (D : Vec d → Vec d) (f : Vec d → ℝ → ℝ≥0∞)
    (hf : ∀ w, vecNormSq w ≤ opNorm M ^ 2 → ∀ s,
      f w s ≤ ENNReal.ofReal (√d * opNorm M) * ‖D (y - s • w)‖ₑ) :
    ∫⁻ w, ENNReal.ofReal (MeanPotential.meanKernel χ M w) * ∫⁻ s in Icc (0 : ℝ) 1, f w s ≤
      ENNReal.ofReal (√d * opNorm M) * segAvg χ M (cellSupNorm D) a := by
  rw [segAvg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  by_cases hw : MeanPotential.meanKernel χ M w = 0
  · simp [hw]
  rw [mul_left_comm, ← lintegral_const_mul' _ (fun s => cellSupNorm D (a - s • w))
    ENNReal.ofReal_ne_top]
  refine mul_le_mul_right (lintegral_mono fun s => ?_) _
  refine (hf w (vecNormSq_le_of_meanKernel_ne_zero hχ hM hw) s).trans (mul_le_mul_right ?_ _)
  exact enorm_le_cellSupNorm D (sub_mem_cellAt hy _)

/-- The difference of two means of a locally Lipschitz potential. -/
theorem enorm_bandPot_le {χ : Vec d → ℝ} (hχ : IsBump χ) {L L' : Mat d} (hL : L.PosDef)
    (hL' : L'.PosDef) {Φ : Vec d → ℝ} (hΦ : LocallyLipschitz Φ) {a y : Vec d} (hy : y ∈ cellAt a) :
    ‖kernelMean χ L Φ y - kernelMean χ L' Φ y‖ₑ ≤
      ENNReal.ofReal (√d * opNorm L') *
          segAvg χ L' (cellSupNorm (kernelMean χ L (vecGrad Φ))) a +
        ENNReal.ofReal (√d * opNorm L) *
          segAvg χ L (cellSupNorm (kernelMean χ L' (vecGrad Φ))) a := by
  have hi : LocallyIntegrable Φ := hΦ.continuous.locallyIntegrable
  have key : ∀ M M' : Mat d, M.PosDef → M'.PosDef →
      ‖kernelMean χ M Φ y - kernelMean χ M' (kernelMean χ M Φ) y‖ₑ ≤
        ENNReal.ofReal (√d * opNorm M') *
          segAvg χ M' (cellSupNorm (kernelMean χ M (vecGrad Φ))) a := by
    intro M M' hM hM'
    have hs : ContDiff ℝ ∞ (kernelMean χ M Φ) := MeanPotential.contDiff_kernelMean hχ hM hi
    refine (MeanPotential.enorm_sub_kernelMean_le hχ hM'
      (contDiff_infty.1 hs 1).locallyLipschitz y).trans ?_
    rw [MeanPotential.vecGrad_kernelMean hχ hM hΦ]
    refine lintegral_segment_le hχ hM' hy (kernelMean χ M (vecGrad Φ)) _ fun w hw s => ?_
    rw [← ofReal_norm (kernelMean χ M (vecGrad Φ) (y - s • w)), Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_mul (show 0 ≤ √d * opNorm M' from
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ((MeanPotential.abs_vecDot_le _ _).trans ?_)
    have h1 : √(vecNormSq w) ≤ opNorm M' :=
      Real.sqrt_le_iff.2 ⟨norm_nonneg _, hw⟩
    refine (mul_le_mul h1 (sqrt_vecNormSq_le_norm _) (Real.sqrt_nonneg _)
      (norm_nonneg _)).trans_eq ?_
    ring
  have e : kernelMean χ L Φ y - kernelMean χ L' Φ y =
      (kernelMean χ L Φ y - kernelMean χ L' (kernelMean χ L Φ) y) -
        (kernelMean χ L' Φ y - kernelMean χ L (kernelMean χ L' Φ) y) := by
    rw [MeanPotential.kernelMean_comm hχ hL hL' hi]
    ring
  rw [e]
  exact enorm_sub_le.trans (add_le_add (key L L' hL hL') (key L' L hL' hL))

/-- The entries of the tensor (7.11). -/
theorem enorm_skewPotential_le {χ : Vec d → ℝ} (hχ : IsBump χ) {M : Mat d} (hM : M.PosDef)
    {D : Vec d → Vec d} (hD : Continuous D) {a y : Vec d} (hy : y ∈ cellAt a) (i j : Fin d) :
    ‖skewPotential χ M D y i j‖ₑ ≤
      2 * (ENNReal.ofReal (√d * opNorm M) * segAvg χ M (cellSupNorm D) a) := by
  have h := MeanPotential.opNorm_conj_skewPotential_le hχ hM hD (B := 1) transpose_one y
  rw [Matrix.one_mul, Matrix.mul_one] at h
  refine le_trans ?_ (h.trans (mul_le_mul_right ?_ _))
  · rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_apply_le_opNorm _ i j)
  refine lintegral_segment_le hχ hM hy D _ fun w hw s => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (show 0 ≤ √d * opNorm M from
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    one_mulVec, one_mulVec]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : √(vecNormSq w) ≤ opNorm M := Real.sqrt_le_iff.2 ⟨norm_nonneg _, hw⟩
  refine (mul_le_mul h1 (sqrt_vecNormSq_le_norm _) (Real.sqrt_nonneg _)
    (norm_nonneg _)).trans_eq ?_
  ring

/-- The tensor of a band with skew matrix zero. -/
@[expose] noncomputable def bandSkew (χ : Vec d → ℝ) (L L' : Mat d) (J : Vec d → Vec d)
    (y : Vec d) : Mat d :=
  skewPotential χ L' (kernelMean χ L J) y - skewPotential χ L (kernelMean χ L' J) y

theorem contDiff_bandSkew {χ : Vec d → ℝ} (hχ : IsBump χ) {L L' : Mat d} (hL : L.PosDef)
    (hL' : L'.PosDef) {J : Vec d → Vec d} (hJ : LocallyIntegrable J) (i j : Fin d) :
    ContDiff ℝ ∞ fun y => bandSkew χ L L' J y i j := by
  simp only [bandSkew, Matrix.sub_apply]
  exact (MeanPotential.contDiff_skewPotential hχ hL'
    (MeanPotential.contDiff_kernelMean hχ hL hJ) i j).sub
    (MeanPotential.contDiff_skewPotential hχ hL (MeanPotential.contDiff_kernelMean hχ hL' hJ) i j)

/-- `div s = (P_L - P_{L'}) J`, row by row. -/
theorem rowDiv_bandSkew {χ : Vec d → ℝ} (hχ : IsBump χ) {L L' : Mat d} (hL : L.PosDef)
    (hL' : L'.PosDef) {J : Vec d → Vec d} (hJ : ContDiff ℝ ∞ J) (hdiv : ∀ y, divergence J y = 0)
    (y : Vec d) (i : Fin d) :
    divergence (fun y' => bandSkew χ L L' J y' i) y =
      kernelMean χ L J y i - kernelMean χ L' J y i := by
  have hJi : LocallyIntegrable J := hJ.continuous.locallyIntegrable
  have h1 := MeanPotential.contDiff_kernelMean hχ hL hJi
  have h2 := MeanPotential.contDiff_kernelMean hχ hL' hJi
  have hrow : ∀ (M : Mat d), M.PosDef → ∀ D : Vec d → Vec d, ContDiff ℝ ∞ D →
      Differentiable ℝ fun y' => skewPotential χ M D y' i := fun M hM D hD =>
    differentiable_pi.2 fun j =>
      (MeanPotential.contDiff_skewPotential hχ hM hD i j).differentiable (by simp)
  have e : (fun y' => bandSkew χ L L' J y' i) =
      (fun y' => skewPotential χ L' (kernelMean χ L J) y' i) -
        fun y' => skewPotential χ L (kernelMean χ L' J) y' i := rfl
  have hsub : divergence (fun y' => bandSkew χ L L' J y' i) y =
      divergence (fun y' => skewPotential χ L' (kernelMean χ L J) y' i) y -
        divergence (fun y' => skewPotential χ L (kernelMean χ L' J) y' i) y := by
    unfold divergence
    rw [e, fderiv_sub (hrow L' hL' _ h1 y) (hrow L hL _ h2 y), ← Finset.sum_sub_distrib]
    rfl
  rw [hsub,
    MeanPotential.divergence_skewPotential hχ hL' h1
      (MeanPotential.divergence_kernelMean_eq_zero hχ hL hJ hdiv),
    MeanPotential.divergence_skewPotential hχ hL h2
      (MeanPotential.divergence_kernelMean_eq_zero hχ hL' hJ hdiv),
    MeanPotential.kernelMean_comm hχ hL hL' hJi]
  ring

/-- **The band on a cell.** All its quantities are bounded by the size of the band. -/
theorem band_cell_bounds {χ : Vec d → ℝ} (hχ : IsBump χ) {L L' : Mat d} (hL : L.PosDef)
    (hL' : L'.PosDef) (hLL : opNorm L ≤ opNorm L') {Φ : Vec d → ℝ} (hΦ : LocallyLipschitz Φ)
    (hG : LocallyIntegrable (vecGrad Φ)) {J : Vec d → Vec d} (hJ : LocallyIntegrable J)
    (a : Vec d) : ∃ Y : ℝ, 0 ≤ Y ∧ bandSize χ L L' (vecGrad Φ) J a = ENNReal.ofReal Y ∧
      ∀ y ∈ cellAt a,
        (‖kernelMean χ L (vecGrad Φ) y‖ ≤ Y ∧ ‖kernelMean χ L' (vecGrad Φ) y‖ ≤ Y ∧
          ‖kernelMean χ L (vecGrad Φ) y‖ + ‖kernelMean χ L' (vecGrad Φ) y‖ ≤ Y) ∧
        (‖kernelMean χ L J y‖ ≤ Y ∧
          ‖kernelMean χ L J y‖ + ‖kernelMean χ L' J y‖ ≤ Y) ∧
        |kernelMean χ L Φ y - kernelMean χ L' Φ y| ≤ √d * opNorm L' * Y ∧
        ∀ i j, |bandSkew χ L L' J y i j| ≤ 2 * (√d * opNorm L' * Y) := by
  have hfin := bandSize_ne_top hχ hL hL' hG hJ a
  set B := bandSize χ L L' (vecGrad Φ) J a with hB
  refine ⟨B.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hfin).symm, fun y hy => ?_⟩
  have hmem : y ∈ cellAt a := hy
  have real : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x ≤ B → x ≤ B.toReal := fun x hx h => by
    have := ENNReal.toReal_mono hfin h
    rwa [ENNReal.toReal_ofReal hx] at this
  have hc : 0 ≤ √d * opNorm L' := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hcle : ENNReal.ofReal (√d * opNorm L) ≤ ENNReal.ofReal (√d * opNorm L') :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hLL (Real.sqrt_nonneg _))
  -- the two suprema and the two averages for one field
  have two : ∀ H : Vec d → Vec d, fieldSize χ L L' H a + fieldSize χ L' L H a ≤ B →
      ‖kernelMean χ L H y‖ + ‖kernelMean χ L' H y‖ ≤ B.toReal ∧
      segAvg χ L' (cellSupNorm (kernelMean χ L H)) a +
        segAvg χ L (cellSupNorm (kernelMean χ L' H)) a ≤ B := by
    intro H hH
    constructor
    · refine real _ (by positivity) (le_trans ?_ hH)
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
      exact add_le_add ((enorm_le_cellSupNorm _ hmem).trans le_self_add)
        ((enorm_le_cellSupNorm _ hmem).trans le_self_add)
    · exact le_trans (add_le_add le_add_self le_add_self) hH
  obtain ⟨g1, g2⟩ := two (vecGrad Φ) (by rw [hB]; exact le_self_add)
  obtain ⟨j1, j2⟩ := two J (by rw [hB]; exact le_add_self)
  have hn : ∀ v : Vec d, 0 ≤ ‖v‖ := fun v => norm_nonneg v
  refine ⟨⟨(le_add_of_nonneg_right (hn _)).trans g1, (le_add_of_nonneg_left (hn _)).trans g1,
    g1⟩, ⟨(le_add_of_nonneg_right (hn _)).trans j1, j1⟩, ?_, fun i j => ?_⟩
  · have h : ‖kernelMean χ L Φ y - kernelMean χ L' Φ y‖ₑ ≤
        ENNReal.ofReal (√d * opNorm L') * B := by
      refine (enorm_bandPot_le hχ hL hL' hΦ hmem).trans ?_
      refine (add_le_add_right (mul_le_mul_left hcle _) _).trans ?_
      rw [← mul_add]
      exact mul_le_mul_right g2 _
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, toReal_enorm, Real.norm_eq_abs] at h1
  · have h : ‖bandSkew χ L L' J y i j‖ₑ ≤
        ENNReal.ofReal (2 * (√d * opNorm L')) * B := by
      have h1 := enorm_skewPotential_le hχ hL'
        (MeanPotential.contDiff_kernelMean hχ hL hJ).continuous hmem i j
      have h2 := enorm_skewPotential_le hχ hL
        (MeanPotential.contDiff_kernelMean hχ hL' hJ).continuous hmem i j
      rw [bandSkew, Matrix.sub_apply]
      refine enorm_sub_le.trans ((add_le_add h1 h2).trans ?_)
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc, ← mul_add]
      refine mul_le_mul_right ((add_le_add_right (mul_le_mul_left hcle _) _).trans ?_) _
      rw [← mul_add]
      exact mul_le_mul_right j2 _
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg zero_le_two hc), toReal_enorm,
      Real.norm_eq_abs] at h1
    linarith

end HDHC.X6
