module

public import HDHC.Proofs.Three.SmoothedVoltage.Cutoff
public import HDHC.Proofs.Compact.KernelMean
public import HDHC.Proofs.Compact.RadiusCovering.Geometry
public import HDHC.Proofs.Walk.InterpolationBounds.Facts

/-!
# The mass of the smoothing

`SmoothedVoltage.Stmt` (node AC17; Theorem `th:ac17`, the mass in step 7): `P_L c_v - p · x = P_L
c_φ + P_L (c_f - f)` with `φ = v - p · x`. The second part is at most `√d |p| / 2`. The suprema over
the cells of the first part are summed by translation: for a fixed displacement the cells `z` see
different cells.
-/

@[expose] public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC.H10

open CompactK2 CompactK10

variable {d n : ℕ} {χ₀ : Vec d → ℝ} {L : Mat d}

/-- The ball of radius two. -/
def twoBall (d : ℕ) : Set (Vec d) := {q | eLen q < 2}

theorem continuous_eLen : Continuous (eLen : Vec d → ℝ) :=
  continuous_norm.comp (PiLp.continuous_toLp 2 _)

theorem measurableSet_twoBall : MeasurableSet (twoBall d) :=
  (isOpen_lt continuous_eLen continuous_const).measurableSet

theorem volume_twoBall_ne_top : volume (twoBall d) ≠ ⊤ := by
  have h : twoBall d ⊆ Metric.closedBall 0 2 := by
    intro q hq
    exact mem_closedBall_zero_iff.2 ((norm_le_eLen q).trans (le_of_lt hq))
  exact ((measure_mono h).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne

theorem exists_bump_le (hχ : IsBump χ₀) : ∃ M : ℝ, 0 ≤ M ∧ ∀ w, χ₀ w ≤ M := by
  obtain ⟨M, hM⟩ := (MeanPotential.hasCompactSupport_bump hχ).exists_bound_of_continuous
    hχ.contDiff.continuous
  refine ⟨M, (norm_nonneg _).trans (hM 0), fun w => (le_abs_self _).trans ?_⟩
  simpa using hM w

theorem cellIndex_intVec_sub (z : Fin d → ℤ) (a : Vec d) :
    cellIndex (intVec z - a) = z + cellIndex (-a) := by
  funext i
  change ⌊(z i : ℝ) - a i + 1 / 2⌋ = z i + ⌊-a i + 1 / 2⌋
  rw [← Int.floor_intCast_add]
  congr 1
  ring

theorem sub_cellIndex_mem (y : Vec d) : y - intVec (cellIndex y) ∈ closedCell d := by
  intro i
  change |y i - (⌊y i + 1 / 2⌋ : ℝ)| ≤ 1 / 2
  have h1 := Int.floor_le (y i + 1 / 2)
  have h2 := Int.lt_floor_add_one (y i + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

theorem sq_setIntegral_le {s : Set (Vec d)} (hs : volume s ≠ ⊤) {g : Vec d → ℝ}
    (h1 : IntegrableOn g s) (h2 : IntegrableOn (fun x => g x ^ 2) s) :
    (∫ x in s, g x) ^ 2 ≤ (volume s).toReal * ∫ x in s, g x ^ 2 := by
  have : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hs.lt_top⟩
  set V := (volume s).toReal with hV
  set I := ∫ x in s, g x with hI
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  rcases hV0.eq_or_lt with h0 | h0
  · have h3 : volume.restrict s = 0 := by
      rw [Measure.restrict_eq_zero]
      exact (ENNReal.toReal_eq_zero_iff _).1 h0.symm |>.resolve_right hs
    have h4 : I = 0 := by rw [hI, h3, integral_zero_measure]
    rw [h4, ← h0, zero_mul, sq, mul_zero]
  have h5 : 0 ≤ ∫ x in s, (V * g x - I) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h6 : ∫ x in s, (V * g x - I) ^ 2 = V * (V * (∫ x in s, g x ^ 2) - I ^ 2) := by
    have e : (fun x => (V * g x - I) ^ 2) =
        fun x => (V ^ 2 * g x ^ 2 - 2 * V * I * g x) + I ^ 2 := by
      funext x; ring
    have h7 : IntegrableOn (fun x => V ^ 2 * g x ^ 2) s := h2.const_mul _
    have h8 : IntegrableOn (fun x => 2 * V * I * g x) s := h1.const_mul _
    have h9 : IntegrableOn (fun x => V ^ 2 * g x ^ 2 - 2 * V * I * g x) s := h7.sub h8
    rw [e, integral_add h9 (integrable_const _), integral_sub h7 h8, integral_const_mul,
      integral_const_mul, ← hI, setIntegral_const, smul_eq_mul, measureReal_def, ← hV]
    ring
  rw [h6] at h5
  have h10 := nonneg_of_mul_nonneg_right h5 h0
  linarith

/-- The suprema over the cells of a mean of a cell function, summed. -/
theorem exists_cell_sup (hd : 1 ≤ d) (hχ : IsBump χ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (L : Mat d), L.PosDef → HasRadiusGE L (10 * d) → ∀ (φ : Contact d n → ℝ)
      (N N' : Finset (Fin d → ℤ)),
      (∀ z ∈ N, ∀ q ∈ twoBall d, cellIndex (intVec z - L *ᵥ q) ∈ N') →
      ∃ Φ : (Fin d → ℤ) → ℝ, (∀ z, 0 ≤ Φ z) ∧
        (∀ z ∈ N, ∀ ξ ∈ closedCell d,
          |kernelMean χ₀ L (cellStep φ) (intVec z + ξ)| ≤ Φ z) ∧
        ∑ z ∈ N, Φ z ^ 2 ≤ C * ∑ w ∈ N', areaMean (cellVolt φ w) ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := exists_bump_le hχ
  set V := (volume (twoBall d)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨M ^ 2 * V ^ 2, by positivity, fun n L hL hr φ N N' hN => ?_⟩
  set c : (Fin d → ℤ) → ℝ := fun w => areaMean (cellVolt φ w) with hc
  set g : (Fin d → ℤ) → Vec d → ℝ := fun z q => cellStep φ (intVec z - L *ᵥ q) with hg
  have hgm : ∀ z, Measurable (g z) := fun z =>
    (CompactK10.measurable_cellStep φ).comp
      (continuous_const.sub (Matrix.mulVecLin L).continuous_of_finiteDimensional).measurable
  have : IsFiniteMeasure (volume.restrict (twoBall d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_twoBall_ne_top.lt_top⟩
  have hbound : ∀ z ∈ N, ∀ q ∈ twoBall d, |g z q| ≤ ∑ w ∈ N', |c w| := by
    intro z hz q hq
    exact Finset.single_le_sum (f := fun w => |c w|) (fun _ _ => abs_nonneg _) (hN z hz q hq)
  have hint : ∀ z ∈ N, IntegrableOn (fun q => |g z q|) (twoBall d) ∧
      IntegrableOn (fun q => g z q ^ 2) (twoBall d) := by
    intro z hz
    constructor
    · refine IntegrableOn.of_bound volume_twoBall_ne_top.lt_top
        (continuous_abs.measurable.comp (hgm z)).aestronglyMeasurable (∑ w ∈ N', |c w|) ?_
      refine (ae_restrict_iff' measurableSet_twoBall).2 (Filter.Eventually.of_forall fun q hq => ?_)
      rw [Real.norm_eq_abs, abs_abs]
      exact hbound z hz q hq
    · refine IntegrableOn.of_bound volume_twoBall_ne_top.lt_top
        ((hgm z).pow_const 2).aestronglyMeasurable ((∑ w ∈ N', |c w|) ^ 2) ?_
      refine (ae_restrict_iff' measurableSet_twoBall).2 (Filter.Eventually.of_forall fun q hq => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound z hz q hq) 2
  set I : (Fin d → ℤ) → ℝ := fun z => ∫ q in twoBall d, g z q ^ 2 with hI
  have hI0 : ∀ z, 0 ≤ I z := fun z => integral_nonneg fun _ => sq_nonneg _
  refine ⟨fun z => √(M ^ 2 * V * I z), fun z => Real.sqrt_nonneg _, fun z hz ξ hξ => ?_, ?_⟩
  · have hdet : L.det ≠ 0 := hL.det_pos.ne'
    set η := L⁻¹ *ᵥ ξ with hη
    have hηle : eLen η ≤ 1 := by
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hρ : (0 : ℝ) < 10 * d := by positivity
      refine (eLen_inv_mulVec_le_div hρ hr hdet ξ).trans ?_
      rw [div_le_one hρ]
      refine (eLen_le_of_mem_closedCell hξ).trans ?_
      have h3 : √(d : ℝ) ≤ d := by
        refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg d, ?_⟩
        nlinarith
      linarith
    have e1 : kernelMean χ₀ L (cellStep φ) (intVec z + ξ) = ∫ q, χ₀ (q + η) * g z q := by
      rw [kernelMean_eq_integral_comp χ₀ hL.det_pos, ← integral_add_right_eq_self _ η]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      change χ₀ (q + η) * cellStep φ (intVec z + ξ - L *ᵥ (q + η)) =
        χ₀ (q + η) * cellStep φ (intVec z - L *ᵥ q)
      rw [mulVec_add, hη, mulVec_inv_mulVec hdet, add_sub_add_right_eq_sub]
    have h1 : |∫ q, χ₀ (q + η) * g z q| ≤ M * ∫ q in twoBall d, |g z q| := by
      rw [← integral_const_mul, ← Real.norm_eq_abs,
        ← integral_indicator measurableSet_twoBall]
      have hi : Integrable ((twoBall d).indicator fun q => M * |g z q|) :=
        (integrable_indicator_iff measurableSet_twoBall).2 ((hint z hz).1.const_mul M)
      refine norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ.nonneg _)]
      by_cases h0 : χ₀ (q + η) = 0
      · rw [h0, zero_mul]
        exact Set.indicator_nonneg (fun _ _ => mul_nonneg hM0 (abs_nonneg _)) q
      have hq : q ∈ twoBall d := by
        have h2 := vecNormSq_lt_one_of_bump hχ h0
        have h3 := eLen_add_le (q + η) (-η)
        rw [add_neg_cancel_right, CompactK10.eLen_neg] at h3
        change eLen q < 2
        linarith
      rw [Set.indicator_of_mem hq]
      exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
    have h4 := sq_setIntegral_le volume_twoBall_ne_top (hint z hz).1
      (g := fun q => |g z q|) (by simpa only [sq_abs] using (hint z hz).2)
    simp only [sq_abs, ← hV] at h4
    rw [e1]
    refine h1.trans (Real.le_sqrt_of_sq_le ?_)
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
  · have h1 : ∀ z, √(M ^ 2 * V * I z) ^ 2 = M ^ 2 * V * I z := fun z =>
      Real.sq_sqrt (mul_nonneg (mul_nonneg (sq_nonneg _) hV0) (hI0 z))
    simp only [h1]
    rw [← Finset.mul_sum]
    have h2 : ∑ z ∈ N, I z ≤ V * ∑ w ∈ N', c w ^ 2 := by
      simp only [hI]
      rw [← integral_finsetSum _ fun z hz => (hint z hz).2]
      have h3 : ∫ q in twoBall d, ∑ z ∈ N, g z q ^ 2 ≤
          ∫ _q in twoBall d, ∑ w ∈ N', c w ^ 2 := by
        refine setIntegral_mono_on (integrable_finsetSum _ fun z hz => (hint z hz).2)
          (integrable_const _) measurableSet_twoBall fun q hq => ?_
        have e : ∀ z, g z q = c (z + cellIndex (-(L *ᵥ q))) := fun z => by
          change c (cellIndex (intVec z - L *ᵥ q)) = _
          rw [cellIndex_intVec_sub]
        simp only [e]
        rw [← Finset.sum_image (f := fun w => c w ^ 2) (g := fun z => z + cellIndex (-(L *ᵥ q)))
          (add_left_injective _).injOn]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun _ _ _ => sq_nonneg _
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
        rw [← cellIndex_intVec_sub]
        exact hN z hz q hq
      refine h3.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, measureReal_def, ← hV]
    refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg _) hV0)).trans_eq ?_
    ring

/-! ## The affine part -/

theorem integral_bump_vecDot (hχ : IsBump χ₀) (q : Vec d) (L : Mat d) :
    ∫ w, χ₀ w * vecDot q (L *ᵥ w) = 0 := by
  have h := integral_neg_eq_self (fun w => χ₀ w * vecDot q (L *ᵥ w)) volume
  have e : (fun w => χ₀ (-w) * vecDot q (L *ᵥ -w)) = fun w => -(χ₀ w * vecDot q (L *ᵥ w)) := by
    funext w
    rw [hχ.even, mulVec_neg]
    simp [vecDot]
  rw [e, integral_neg] at h
  linarith

/-- `P_L c_v - p · x = P_L c_φ` up to `√d |p| / 2`. -/
theorem abs_kernelMean_sub_le (hd : 1 ≤ d) (hχ : IsBump χ₀) (hL : L.PosDef)
    (v : Contact d n → ℝ) (p x : Vec d) :
    |kernelMean χ₀ L (cellStep v) x - vecDot p x| ≤
      |kernelMean χ₀ L (cellStep fun y => v y - vecDot p y.point) x| + √d / 2 * eLen p := by
  set φ : Contact d n → ℝ := fun y => v y - vecDot p y.point with hφ
  set f : Contact d n → ℝ := fun y => vecDot p y.point with hf
  have hdet : L.det ≠ 0 := hL.det_pos.ne'
  have hsum : ∀ y, cellStep v y = cellStep φ y + cellStep f y := by
    intro y
    have h : cellVolt v (cellIndex y) =
        fun a => cellVolt φ (cellIndex y) a + cellVolt f (cellIndex y) a := by
      funext a
      simp [cellVolt, hφ, hf]
    rw [cellStep, h, areaMean_add]
    rfl
  have hstep : ∀ y, cellStep f y = vecDot p (intVec (cellIndex y)) := by
    intro y
    have h := Interp.areaMean_affine (n := n) hd p 0 (cellIndex y)
    simp only [add_zero] at h
    exact h
  have hi : ∀ u : Contact d n → ℝ, Integrable fun w => χ₀ w • cellStep u (x - L *ᵥ w) := fun u =>
    integrable_smul_comp_sub_mulVec hχ.contDiff.continuous
      (MeanPotential.hasCompactSupport_bump hχ) hdet (CompactK10.locallyIntegrable_cellStep u) x
  have hlin : Integrable fun w => χ₀ w * vecDot p (x - L *ᵥ w) := by
    have hc : Continuous fun w : Vec d => vecDot p (x - L *ᵥ w) := by
      have h1 : Continuous fun w : Vec d => x - L *ᵥ w :=
        continuous_const.sub (Matrix.mulVecLin L).continuous_of_finiteDimensional
      exact continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp h1)
    exact (hχ.contDiff.continuous.mul hc).integrable_of_hasCompactSupport
      (MeanPotential.hasCompactSupport_bump hχ).mul_right
  have haff : ∫ w, χ₀ w * vecDot p (x - L *ᵥ w) = vecDot p x := by
    have e : (fun w => χ₀ w * vecDot p (x - L *ᵥ w)) =
        fun w => χ₀ w * vecDot p x - χ₀ w * vecDot p (L *ᵥ w) := by
      funext w
      have h : vecDot p (x - L *ᵥ w) = vecDot p x - vecDot p (L *ᵥ w) := by
        simp [vecDot, mul_sub]
      rw [h, mul_sub]
    have h1 : Integrable fun w => χ₀ w * vecDot p x := (integrable_bump hχ).mul_const _
    have h2 : Integrable fun w => χ₀ w * vecDot p (L *ᵥ w) := by
      have h3 := h1.sub hlin
      rw [e] at h3
      refine h3.congr (Filter.Eventually.of_forall fun w => ?_)
      simp
    rw [e, integral_sub h1 h2, integral_bump_vecDot hχ, sub_zero, integral_mul_const,
      hχ.integral, one_mul]
  set δ : Vec d → ℝ := fun w => cellStep f (x - L *ᵥ w) - vecDot p (x - L *ᵥ w) with hδ
  have hδle : ∀ w, |δ w| ≤ √d / 2 * eLen p := by
    intro w
    set y := x - L *ᵥ w with hy
    have e : δ w = -vecDot p (y - intVec (cellIndex y)) := by
      rw [hδ]
      change cellStep f y - vecDot p y = _
      rw [hstep]
      simp [vecDot, mul_sub, Finset.sum_sub_distrib]
    rw [e, abs_neg]
    have h1 : |vecDot p (y - intVec (cellIndex y))| ≤
        eLen p * eLen (y - intVec (cellIndex y)) := by
      refine abs_le_of_sq_le_sq ?_ (mul_nonneg (eLen_nonneg _) (eLen_nonneg _))
      rw [mul_pow, ← vecNormSq_eq_eLen_sq, ← vecNormSq_eq_eLen_sq]
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p (y - intVec (cellIndex y))
      simpa [vecNormSq, vecDot, sq] using h
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (eLen_le_of_mem_closedCell (sub_cellIndex_mem y))
      (eLen_nonneg _)
  have hδi : Integrable fun w => χ₀ w * δ w := by
    have h := (hi f).sub hlin
    refine h.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [Pi.sub_apply, smul_eq_mul, hδ, mul_sub]
  have e : kernelMean χ₀ L (cellStep v) x - vecDot p x =
      kernelMean χ₀ L (cellStep φ) x + ∫ w, χ₀ w * δ w := by
    have h1 : kernelMean χ₀ L (cellStep v) x =
        (∫ w, χ₀ w • cellStep φ (x - L *ᵥ w)) + ∫ w, χ₀ w • cellStep f (x - L *ᵥ w) := by
      rw [kernelMean_eq_integral_comp χ₀ hL.det_pos, ← integral_add (hi φ) (hi f)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      change χ₀ w • cellStep v (x - L *ᵥ w) = χ₀ w • cellStep φ (x - L *ᵥ w) +
        χ₀ w • cellStep f (x - L *ᵥ w)
      rw [hsum, smul_add]
    have h2 : (∫ w, χ₀ w * δ w) = (∫ w, χ₀ w • cellStep f (x - L *ᵥ w)) - vecDot p x := by
      rw [← haff, ← integral_sub (hi f) hlin]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only [hδ, smul_eq_mul, mul_sub]
    rw [h1, h2, kernelMean_eq_integral_comp χ₀ hL.det_pos]
    ring
  have hbd : |∫ w, χ₀ w * δ w| ≤ √d / 2 * eLen p := by
    have h1 : Integrable fun w => χ₀ w * (√d / 2 * eLen p) := (integrable_bump hχ).mul_const _
    have h2 := norm_integral_le_of_norm_le h1 (f := fun w => χ₀ w * δ w)
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ.nonneg _)]
        exact mul_le_mul_of_nonneg_left (hδle w) (hχ.nonneg _))
    rwa [integral_mul_const, hχ.integral, one_mul, Real.norm_eq_abs] at h2
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hbd)

end HDHC.H10
