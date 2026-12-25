module

public import HDHC.Proofs.Compact.StartFirstMoment.Means
public import HDHC.Proofs.Compact.StartFirstMoment.Fields
public import HDHC.Proofs.Compact.ResidualVoltage
public import HDHC.Proofs.Compact.FaceValues
public import HDHC.Statements.Compact.MeanPotential

/-!
# The terms of the trial on one cell, in one sample

Helpers for node C12: the terms at flat price of the trial of C10 with one mean at the length `l`,
bounded by averages of a majorant of `|F|² + |J|²`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.K9

variable {d n : ℕ}

/-- The hypotheses of the estimates on one cell. -/
structure CellData (X : CutData d n 0) (l r U Θ M : ℝ) (G : Vec d → ℝ≥0∞) : Prop where
  adm : X.IsAdmissible
  length : X.L 0 = l • 1
  one_le_U : 1 ≤ U
  U_le : U ≤ l ^ 2
  one_le_l : 1 ≤ l
  le_r : U * l ^ 2 ≤ r ^ 2
  r_pos : 0 < r
  one_le_Θ : 1 ≤ Θ
  smooth : IsSmoothAt r Θ X.θ
  χ_le : ∀ t, |X.χ t| ≤ M
  dχ_le : ∀ t, ‖fderiv ℝ X.χ t‖ ≤ M
  meas : Measurable G
  bound : ∀ᵐ y ∂(volume : Measure (Vec d)),
    ENNReal.ofReal (vecNormSq (X.F y)) + ENNReal.ofReal (vecNormSq (X.J y)) ≤ G y
  smoothJ : ContDiff ℝ ∞ X.J
  divJ : ∀ g : Vec d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    ∫ y, fderiv ℝ g y (X.J y) = 0

/-- The average of `G` over the segments, integrated over the faces of the cell `z`. -/
noncomputable def faceInt (n : ℕ) (χ : Vec d → ℝ) (l : ℝ) (G : Vec d → ℝ≥0∞)
    (z : Fin d → ℤ) : ℝ≥0∞ :=
  ∑ a : Terminal d n, ENNReal.ofReal (contactArea d n) *
    ∫⁻ t in closedCell d, segAvg χ l G (intVec z + squarePoint a t)

theorem sq_component_le (v : Vec d) (i : Fin d) : v i ^ 2 ≤ vecNormSq v := by
  rw [sq]
  exact Finset.single_le_sum (f := fun i => v i * v i) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem enorm_sq_eq (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

theorem vecNormSq_le_of_sq_le {v : Vec d} {c : ℝ} (h : ∀ i, v i ^ 2 ≤ c) :
    vecNormSq v ≤ d * c := by
  simp only [vecNormSq, vecDot, ← sq]
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem vecNormSq_mulVec_le_opNorm (X : Mat d) (a : Vec d) :
    vecNormSq (X *ᵥ a) ≤ opNorm X ^ 2 * vecNormSq a := by
  have h : ∀ v : Vec d, ‖WithLp.toLp 2 v‖ ^ 2 = vecNormSq v := fun v => by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [vecNormSq, vecDot, sq]
  rw [← h, ← h, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) X).le_opNorm (WithLp.toLp 2 a)

theorem continuous_vecNormSq : Continuous (vecNormSq (d := d)) := by
  unfold vecNormSq vecDot
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)

theorem lipschitz_Φ (X : CutData d n 0) : LocallyLipschitz X.Φ := locallyLipschitz_potential _ _

theorem measurable_partial_Φ (X : CutData d n 0) (i : Fin d) : Measurable fun y => X.F y i :=
  measurable_fderiv_apply_const ℝ X.Φ _

theorem integrable_partial_Φ (X : CutData d n 0) (i : Fin d) :
    LocallyIntegrable fun y => X.F y i :=
  locallyIntegrable_partial (lipschitz_Φ X) i

theorem measurable_normF (X : CutData d n 0) :
    Measurable fun y => ENNReal.ofReal (√(vecNormSq (X.F y))) :=
  ENNReal.measurable_ofReal.comp (continuous_vecNormSq.measurable.comp
    (Measurable.of_eval (measurable_partial_Φ X))).sqrt

theorem drift_eq (X : CutData d n 0) : driftField X.χ none 0 X.F X.J = X.J := by
  funext x
  simp [driftField, optMean]

theorem abs_vecDot_le_sqrt_mul (y v : Vec d) :
    |vecDot y v| ≤ √(vecNormSq y) * √(vecNormSq v) := by
  have h : vecDot y v ^ 2 ≤ vecNormSq y * vecNormSq v := by
    simp only [vecNormSq, vecDot, ← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [← Real.sqrt_mul (vecNormSq_nonneg _)]
  exact Real.abs_le_sqrt h

namespace CellData

variable {X : CutData d n 0} {l r U Θ M : ℝ} {G : Vec d → ℝ≥0∞} (h : CellData X l r U Θ M G)
include h

theorem l_pos : 0 < l := zero_lt_one.trans_le h.one_le_l

theorem U_pos : 0 < U := zero_lt_one.trans_le h.one_le_U

theorem Θ_nonneg : 0 ≤ Θ := zero_le_one.trans h.one_le_Θ

theorem M_nonneg : 0 ≤ M := (abs_nonneg _).trans (h.χ_le 0)

theorem l_le_r : l ≤ r := by
  have h1 : l ^ 2 ≤ r ^ 2 := le_trans (le_mul_of_one_le_left (sq_nonneg _) h.one_le_U) h.le_r
  exact le_of_sq_le_sq h1 h.r_pos.le

theorem one_le_r : 1 ≤ r := h.one_le_l.trans h.l_le_r

theorem continuous_J (i : Fin d) : Continuous fun y => X.J y i :=
  (continuous_apply i).comp h.smoothJ.continuous

theorem F_bound (i : Fin d) : ∀ᵐ y ∂(volume : Measure (Vec d)), ‖X.F y i‖ₑ ^ 2 ≤ G y :=
  h.bound.mono fun y hy => by
    rw [enorm_sq_eq]
    exact (ENNReal.ofReal_le_ofReal (sq_component_le _ i)).trans (le_add_right le_rfl |>.trans hy)

theorem J_bound (i : Fin d) : ∀ᵐ y ∂(volume : Measure (Vec d)), ‖X.J y i‖ₑ ^ 2 ≤ G y :=
  h.bound.mono fun y hy => by
    rw [enorm_sq_eq]
    exact (ENNReal.ofReal_le_ofReal (sq_component_le _ i)).trans (le_add_left le_rfl |>.trans hy)

/-! ### The means on a cell -/

theorem sq_mean_le {g : Vec d → ℝ} (hg : Measurable g)
    (hgG : ∀ᵐ y ∂(volume : Measure (Vec d)), ‖g y‖ₑ ^ 2 ≤ G y) {z : Vec d} {t : ℝ} (ht : 0 ≤ t)
    (hT : boxAvg l G z ≤ ENNReal.ofReal t) {y : Vec d} (hy : y ∈ closedCell d) :
    kernelMean X.χ (l • 1) g (z + y) ^ 2 ≤ (4 ^ d * M) ^ 2 * t := by
  have h1 := enorm_sq_mean_le h.adm.bump_χ h.M_nonneg h.χ_le h.one_le_l hg hgG z
    (norm_le_half_of_mem hy)
  rw [enorm_sq_eq] at h1
  have h2 := h1.trans (mul_le_mul_right hT _)
  rw [← ENNReal.ofReal_mul (sq_nonneg _)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) ht)).1 h2

theorem sq_fderiv_mean_le {g : Vec d → ℝ} (hg : Measurable g) (hgi : LocallyIntegrable g)
    (hgG : ∀ᵐ y ∂(volume : Measure (Vec d)), ‖g y‖ₑ ^ 2 ≤ G y) {z : Vec d} {t : ℝ} (ht : 0 ≤ t)
    (hT : boxAvg l G z ≤ ENNReal.ofReal t) {y : Vec d} (hy : y ∈ closedCell d) (i : Fin d) :
    fderiv ℝ (kernelMean X.χ (l • 1) g) (z + y) (Pi.single i 1) ^ 2 ≤
      (4 ^ d * M) ^ 2 * t / l ^ 2 := by
  have h1 := enorm_sq_fderiv_mean_le h.adm.bump_χ h.M_nonneg h.dχ_le h.one_le_l hg hgi hgG z
    (norm_le_half_of_mem hy) i
  rw [enorm_sq_eq] at h1
  have h2 := h1.trans (mul_le_mul_right hT _)
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

theorem meanFlux_apply (x : Vec d) (i : Fin d) :
    X.meanFlux x i = kernelMean X.χ (l • 1) (fun y => X.J y i) x := by
  have e : X.meanFlux x = kernelMean X.χ (l • 1) X.J x := by rw [← h.length]; rfl
  rw [e]
  exact kernelMean_apply h.adm.bump_χ h.l_pos (fun j => (h.continuous_J j).locallyIntegrable) x i

theorem meanPot_eq : X.meanPot = kernelMean X.χ (l • 1) X.Φ := by rw [← h.length]; rfl

theorem gradMean_apply (hMP : MeanPotential.Stmt) (hd : 2 ≤ d) (x : Vec d) (i : Fin d) :
    vecGrad X.meanPot x i = kernelMean X.χ (l • 1) (fun y => X.F y i) x := by
  rw [h.meanPot_eq, ((hMP d X.χ hd h.adm.bump_χ).2.1 _ (posDef_smul_one h.l_pos) X.Φ
    (lipschitz_Φ X)).2 x]
  exact kernelMean_apply h.adm.bump_χ h.l_pos (g := vecGrad X.Φ) (integrable_partial_Φ X) x i

theorem contDiff_meanFlux : ContDiff ℝ ∞ X.meanFlux := by
  have e : X.meanFlux = kernelMean X.χ (l • 1) X.J := by rw [← h.length]; rfl
  rw [e]
  exact contDiff_mean h.adm.bump_χ (posDef_smul_one h.l_pos).det_pos.ne'
    h.smoothJ.continuous.locallyIntegrable

/-! ### The potential and the skew potential -/

theorem measurable_normJ : Measurable fun y => ENNReal.ofReal (√(vecNormSq (X.J y))) :=
  ENNReal.measurable_ofReal.comp
    (continuous_vecNormSq.comp h.smoothJ.continuous).sqrt.measurable

theorem sq_segAvg_le {f : Vec d → ℝ≥0∞} (hf : Measurable f)
    (hfG : ∀ᵐ y ∂(volume : Measure (Vec d)), f y ^ 2 ≤ G y) (x : Vec d) :
    segAvg X.χ l f x ^ 2 ≤ segAvg X.χ l G x := by
  have := isProbabilityMeasure_segMeasure h.adm.bump_χ h.l_pos
  refine (sq_lintegral_le (hf.comp (measurable_segPoint x)).aemeasurable).trans ?_
  rw [measure_univ, one_mul]
  exact lintegral_mono_ae (ae_segMeasure X.χ l x hfG)

/-- The integral of the bound of `MeanPotential` when the direction has length at most `l`. -/
theorem lintegral_drift_le {f : Vec d → ℝ≥0∞} (hf : Measurable f) (x : Vec d)
    (g : Vec d → ℝ → ℝ≥0∞)
    (hg : ∀ y s, vecNormSq y ≤ l ^ 2 → g y s ≤ ENNReal.ofReal l * f (x - s • y)) :
    ∫⁻ y, density X.χ l y * ∫⁻ s in Set.Icc (0 : ℝ) 1, g y s ≤
      ENNReal.ofReal l * segAvg X.χ l f x := by
  rw [← lintegral_density_segment h.adm.bump_χ l hf x,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  by_cases h0 : density X.χ l y = 0
  · simp [h0]
  have hy := norm_le_of_density_ne h.adm.bump_χ h.l_pos h0
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun s => hg y s hy

theorem potential_bounds (hMP : MeanPotential.Stmt) (hd : 2 ≤ d) (x : Vec d) :
    ENNReal.ofReal |X.termPot none x| ≤
        ENNReal.ofReal l * segAvg X.χ l (fun y => ENNReal.ofReal (√(vecNormSq (X.F y)))) x ∧
      ENNReal.ofReal (opNorm (skewPotential X.χ (l • 1) X.J x)) ≤
        ENNReal.ofReal (2 * l) *
          segAvg X.χ l (fun y => ENNReal.ofReal (√(vecNormSq (X.J y)))) x := by
  obtain ⟨-, -, -, -, -, -, hb⟩ := (hMP d X.χ hd h.adm.bump_χ).2.2 none (l • 1) 0 X.θ X.Φ X.J
    (by simp) (posDef_smul_one h.l_pos) (by simp [IsSkewMat]) (fun _ => rfl) h.adm.contDiff
    h.adm.hasCompactSupport (lipschitz_Φ X) h.smoothJ h.divJ
  obtain ⟨h1, h2⟩ := hb 1 x PosDef.one
  have e : driftField X.χ none 0 (vecGrad X.Φ) X.J = X.J := drift_eq X
  have et : X.termPot none = meanDiff X.χ none (l • 1) X.Φ := by rw [← h.length]; rfl
  simp only [inv_one, one_mulVec, e, Matrix.one_mul, Matrix.mul_one] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [et]
    refine h1.trans (h.lintegral_drift_le (measurable_normF X) x _ fun y s hy => ?_)
    rw [← ENNReal.ofReal_mul h.l_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := abs_vecDot_le_sqrt_mul y (vecGrad X.Φ (x - s • y))
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact (Real.sqrt_le_sqrt hy).trans_eq (Real.sqrt_sq h.l_pos.le)
  · refine h2.trans ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]
    refine mul_le_mul_right (h.lintegral_drift_le h.measurable_normJ x _ fun y s hy => ?_) _
    rw [← ENNReal.ofReal_mul h.l_pos.le]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact (Real.sqrt_le_sqrt hy).trans_eq (Real.sqrt_sq h.l_pos.le)

theorem sq_potential_le (hMP : MeanPotential.Stmt) (hd : 2 ≤ d) (x : Vec d) :
    ENNReal.ofReal (X.termPot none x ^ 2) ≤ ENNReal.ofReal (l ^ 2) * segAvg X.χ l G x := by
  have h1 := pow_le_pow_left' (h.potential_bounds hMP hd x).1 2
  rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, mul_pow,
    ← ENNReal.ofReal_pow h.l_pos.le] at h1
  refine h1.trans (mul_le_mul_right (h.sq_segAvg_le (measurable_normF X) ?_ x) _)
  refine h.bound.mono fun y hy => le_trans ?_ (le_add_right le_rfl |>.trans hy)
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (vecNormSq_nonneg _)]

theorem sq_opNorm_le (hMP : MeanPotential.Stmt) (hd : 2 ≤ d) (x : Vec d) :
    ENNReal.ofReal (opNorm (skewPotential X.χ (l • 1) X.J x) ^ 2) ≤
      ENNReal.ofReal (4 * l ^ 2) * segAvg X.χ l G x := by
  have h1 := pow_le_pow_left' (h.potential_bounds hMP hd x).2 2
  have h0 : 0 ≤ opNorm (skewPotential X.χ (l • 1) X.J x) := norm_nonneg _
  have e : (2 * l) ^ 2 = 4 * l ^ 2 := by ring
  rw [← ENNReal.ofReal_pow h0, mul_pow,
    ← ENNReal.ofReal_pow (mul_nonneg zero_le_two h.l_pos.le), e] at h1
  refine h1.trans (mul_le_mul_right (h.sq_segAvg_le h.measurable_normJ ?_ x) _)
  refine h.bound.mono fun y hy => le_trans ?_ (le_add_left le_rfl |>.trans hy)
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (vecNormSq_nonneg _)]

/-! ### The terms of `cellError` -/

theorem vecNormSq_gradθ_le (x : Vec d) : vecNormSq (vecGrad X.θ x) ≤ d * (Θ / r) ^ 2 := by
  refine vecNormSq_le_of_sq_le fun i => ?_
  have h1 := abs_partial_le h.smooth h.r_pos x i
  rw [vecGrad, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

theorem ratio_le : l ^ 2 * (d * (Θ / r) ^ 2) ≤ d * Θ ^ 2 / U := by
  have hr := h.r_pos
  have hU := h.U_pos
  have h1 : l ^ 2 / r ^ 2 ≤ 1 / U := by
    rw [div_le_div_iff₀ (pow_pos hr 2) hU, one_mul, mul_comm]
    exact h.le_r
  calc l ^ 2 * (d * (Θ / r) ^ 2) = d * Θ ^ 2 * (l ^ 2 / r ^ 2) := by ring
    _ ≤ d * Θ ^ 2 * (1 / U) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

theorem potTerm_le (hMP : MeanPotential.Stmt) (hd : 2 ≤ d) (x : Vec d) :
    ENNReal.ofReal (X.termPot none x ^ 2 * vecNormSq (vecGrad X.θ x)) ≤
      ENNReal.ofReal (d * Θ ^ 2 / U) * segAvg X.χ l G x := by
  have h1 : (0 : ℝ) ≤ d * (Θ / r) ^ 2 := by positivity
  calc ENNReal.ofReal (X.termPot none x ^ 2 * vecNormSq (vecGrad X.θ x))
      ≤ ENNReal.ofReal (X.termPot none x ^ 2) * ENNReal.ofReal (d * (Θ / r) ^ 2) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (h.vecNormSq_gradθ_le x) (sq_nonneg _))
    _ ≤ ENNReal.ofReal (l ^ 2) * segAvg X.χ l G x * ENNReal.ofReal (d * (Θ / r) ^ 2) :=
        mul_le_mul_left (h.sq_potential_le hMP hd x) _
    _ = ENNReal.ofReal (l ^ 2 * (d * (Θ / r) ^ 2)) * segAvg X.χ l G x := by
        rw [ENNReal.ofReal_mul (sq_nonneg l), mul_right_comm]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal h.ratio_le) _

theorem termField_eq (x : Vec d) :
    X.termField none x = skewPotential X.χ (l • 1) X.J x *ᵥ vecGrad X.θ x := by
  have e : X.termField none = cutField X.χ none (l • 1) 0 X.θ X.Φ X.F X.J := by
    rw [← h.length]; rfl
  rw [e, cutField, drift_eq X, zero_mulVec, smul_zero, zero_add]

theorem continuous_termField (hMP : MeanPotential.Stmt) (hd : 2 ≤ d) :
    Continuous (X.termField none) := by
  obtain ⟨-, hB, -⟩ := (hMP d X.χ hd h.adm.bump_χ).2.2 none (l • 1) 0 X.θ X.Φ X.J
    (by simp) (posDef_smul_one h.l_pos) (by simp [IsSkewMat]) (fun _ => rfl) h.adm.contDiff
    h.adm.hasCompactSupport (lipschitz_Φ X) h.smoothJ h.divJ
  have e : X.termField none = cutField X.χ none (l • 1) 0 X.θ X.Φ (vecGrad X.Φ) X.J := by
    rw [← h.length]; rfl
  rw [e]
  exact hB.continuous

theorem faceTerm_le (hMP : MeanPotential.Stmt) (hd : 2 ≤ d) (z : Fin d → ℤ) :
    ENNReal.ofReal (currentNormSq fun a : Terminal d n => faceFlux (X.termField none) z a) ≤
      ENNReal.ofReal (4 * d * Θ ^ 2 / U) * faceInt n X.χ l G z := by
  have hV := h.continuous_termField hMP hd
  have h1 := currentNormSq_faceFlux_le (n := n) hV z
  have hpt : ∀ p, ENNReal.ofReal (vecNormSq (X.termField none p)) ≤
      ENNReal.ofReal (4 * d * Θ ^ 2 / U) * segAvg X.χ l G p := fun p => by
    have h2 : vecNormSq (X.termField none p) ≤
        opNorm (skewPotential X.χ (l • 1) X.J p) ^ 2 * (d * (Θ / r) ^ 2) := by
      rw [h.termField_eq]
      exact (vecNormSq_mulVec_le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (h.vecNormSq_gradθ_le p) (sq_nonneg _))
    have h3 : (0 : ℝ) ≤ d * (Θ / r) ^ 2 := by positivity
    have h4 : 4 * l ^ 2 * (d * (Θ / r) ^ 2) ≤ 4 * d * Θ ^ 2 / U := by
      have := mul_le_mul_of_nonneg_left h.ratio_le (zero_le_four (α := ℝ))
      calc 4 * l ^ 2 * (d * (Θ / r) ^ 2) = 4 * (l ^ 2 * (d * (Θ / r) ^ 2)) := by ring
        _ ≤ 4 * (d * Θ ^ 2 / U) := this
        _ = _ := by ring
    calc ENNReal.ofReal (vecNormSq (X.termField none p))
        ≤ ENNReal.ofReal (opNorm (skewPotential X.χ (l • 1) X.J p) ^ 2) *
            ENNReal.ofReal (d * (Θ / r) ^ 2) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal h2
      _ ≤ ENNReal.ofReal (4 * l ^ 2) * segAvg X.χ l G p * ENNReal.ofReal (d * (Θ / r) ^ 2) :=
          mul_le_mul_left (h.sq_opNorm_le hMP hd p) _
      _ = ENNReal.ofReal (4 * l ^ 2 * (d * (Θ / r) ^ 2)) * segAvg X.χ l G p := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * l ^ 2), mul_right_comm]
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal h4) _
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  have hω : 0 ≤ contactArea d n := (contactArea_pos d n).le
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg hω
    (integral_nonneg fun _ => vecNormSq_nonneg _), faceInt, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [ENNReal.ofReal_mul hω, mul_left_comm]
  refine mul_le_mul_right ?_ _
  have hc : Continuous fun t => vecNormSq (X.termField none (intVec z + squarePoint a t)) :=
    continuous_vecNormSq.comp (continuous_faceTrace hV z a)
  rw [ofReal_integral_eq_lintegral_ofReal
      (hc.continuousOn.integrableOn_compact (isCompact_closedCell))
      (ae_of_all _ fun _ => vecNormSq_nonneg _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun t => hpt _

theorem fderiv_smoothedFlux (p : Vec d) (i j : Fin d) :
    fderiv ℝ (fun y => X.θ y • X.meanFlux y) p (Pi.single i 1) j =
      X.θ p * fderiv ℝ (kernelMean X.χ (l • 1) fun y => X.J y j) p (Pi.single i 1) +
        fderiv ℝ X.θ p (Pi.single i 1) * X.meanFlux p j := by
  have hθ : DifferentiableAt ℝ X.θ p := h.adm.contDiff.differentiable (by simp) p
  have hF : DifferentiableAt ℝ X.meanFlux p := h.contDiff_meanFlux.differentiable (by simp) p
  have e : (fun x => X.meanFlux x j) = kernelMean X.χ (l • 1) fun y => X.J y j :=
    funext fun x => h.meanFlux_apply x j
  have hc : fderiv ℝ (fun x => X.meanFlux x j) p =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
        (fderiv ℝ X.meanFlux p) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).hasFDerivAt.comp p
      hF.hasFDerivAt).fderiv
  rw [fderiv_fun_smul hθ hF, ← e, hc]
  simp [ContinuousLinearMap.smulRight_apply]

theorem smoothedTerm_le {cF : ℝ} (hcF : 0 ≤ cF)
    (hFace : ∀ (V : Vec d → Vec d) (z : Fin d → ℤ), ContDiff ℝ ∞ V →
      currentNormSq (fun a : Terminal d n => faceFlux V z a - flatCurrent (V (intVec z)) a) ≤
        cF * ∑ a : Terminal d n, contactArea d n * ∫ t in closedCell d, ∫ s in (0 : ℝ)..1,
          ∑ i, vecNormSq (fderiv ℝ V (intVec z + s • squarePoint a t) (Pi.single i 1)))
    (z : Fin d → ℤ) {t : ℝ} (ht : 0 ≤ t) (hT : boxAvg l G (intVec z) ≤ ENNReal.ofReal t) :
    currentNormSq (fun a : Terminal d n => faceFlux (fun y => X.θ y • X.meanFlux y) z a -
        flatCurrent (X.θ (intVec z) • X.meanFlux (intVec z)) a) ≤
      cF * (2 * d * (d * (d * (4 * Θ ^ 2 * ((4 ^ d * M) ^ 2 * t) / U)))) := by
  set C := d * (d * (4 * Θ ^ 2 * ((4 ^ d * M) ^ 2 * t) / U)) with hC
  have hU := h.U_pos
  have hKt' : 0 ≤ (4 ^ d * M) ^ 2 * t := mul_nonneg (sq_nonneg _) ht
  have hC0 : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (mul_nonneg (by positivity) hKt') hU.le))
  refine (hFace (fun y => X.θ y • X.meanFlux y) z
    (h.adm.contDiff.smul h.contDiff_meanFlux)).trans (mul_le_mul_of_nonneg_left ?_ hcF)
  have hpt : ∀ y ∈ closedCell d, ∑ i, vecNormSq (fderiv ℝ (fun y => X.θ y • X.meanFlux y)
      (intVec z + y) (Pi.single i 1)) ≤ C := by
    intro y hy
    have hi : ∀ i : Fin d, vecNormSq (fderiv ℝ (fun y => X.θ y • X.meanFlux y)
        (intVec z + y) (Pi.single i 1)) ≤ d * (4 * Θ ^ 2 * ((4 ^ d * M) ^ 2 * t) / U) := by
      intro i
      refine vecNormSq_le_of_sq_le fun j => ?_
      rw [h.fderiv_smoothedFlux, h.meanFlux_apply]
      set Kt := (4 ^ d * M) ^ 2 * t with hKt
      have hKt0 : 0 ≤ Kt := mul_nonneg (sq_nonneg _) ht
      set p := intVec z + y
      have a1 : X.θ p ^ 2 ≤ Θ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_of_isSmoothAt h.smooth _) 2
      have a2 : fderiv ℝ X.θ p (Pi.single i 1) ^ 2 ≤ (Θ / r) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_partial_le h.smooth h.r_pos _ _) 2
      have a3 := h.sq_fderiv_mean_le (h.continuous_J j).measurable
        (h.continuous_J j).locallyIntegrable (h.J_bound j) ht hT hy i
      have a4 := h.sq_mean_le (h.continuous_J j).measurable (h.J_bound j) ht hT hy
      have hl := h.l_pos
      have hlr : (Θ / r) ^ 2 ≤ Θ ^ 2 / l ^ 2 := by
        rw [div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hl 2)
          (pow_le_pow_left₀ hl.le h.l_le_r 2)
      have b1 := mul_le_mul a1 a3 (sq_nonneg _) (sq_nonneg Θ)
      have b2 := mul_le_mul (a2.trans hlr) a4 (sq_nonneg _) (by positivity)
      have b3 : Θ ^ 2 * Kt / l ^ 2 ≤ Θ ^ 2 * Kt / U :=
        div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hKt0) hU h.U_le
      have c1 : (X.θ p * fderiv ℝ (kernelMean X.χ (l • 1) fun y => X.J y j) p
          (Pi.single i 1)) ^ 2 ≤ Θ ^ 2 * Kt / U := by
        rw [mul_pow]
        exact b1.trans (by rw [← mul_div_assoc]; exact b3)
      have c2 : (fderiv ℝ X.θ p (Pi.single i 1) *
          kernelMean X.χ (l • 1) (fun y => X.J y j) p) ^ 2 ≤ Θ ^ 2 * Kt / U := by
        rw [mul_pow]
        exact b2.trans (by rw [div_mul_eq_mul_div]; exact b3)
      have e3 : 4 * Θ ^ 2 * Kt / U = 4 * (Θ ^ 2 * Kt / U) := by ring
      refine add_sq_le.trans ?_
      rw [e3]
      linarith
    refine (Finset.sum_le_sum fun i _ => hi i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hω : 0 ≤ contactArea d n := (contactArea_pos d n).le
  have ha : ∀ a : Terminal d n, ∫ t in closedCell d, ∫ s in (0 : ℝ)..1,
      ∑ i, vecNormSq (fderiv ℝ (fun y => X.θ y • X.meanFlux y)
        (intVec z + s • squarePoint a t) (Pi.single i 1)) ≤ C := fun a => by
    have hm : MeasurableSet (closedCell d) := (isCompact_closedCell).measurableSet
    have : IsFiniteMeasure (volume.restrict (closedCell d)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_closedCell]; exact ENNReal.one_lt_top⟩
    refine (integral_mono_of_nonneg (g := fun _ => C) ?_ (integrable_const _) ?_).trans_eq ?_
    · refine ae_of_all _ fun s => intervalIntegral.integral_nonneg zero_le_one fun _ _ => ?_
      exact Finset.sum_nonneg fun _ _ => vecNormSq_nonneg _
    · filter_upwards [ae_restrict_mem hm] with w hw
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine (integral_mono_of_nonneg (g := fun _ => C) ?_ (integrable_const _) ?_).trans_eq ?_
      · exact ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => vecNormSq_nonneg _
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        refine hpt _ fun k => ?_
        have h1 := squarePoint_mem a hw k
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs.1]
        exact (mul_le_mul hs.2 h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · simp
    · rw [integral_const, measureReal_def, Measure.restrict_apply_univ, volume_closedCell]
      simp
  refine (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ha a) hω).trans_eq ?_
  rw [← Finset.sum_mul, sum_contactArea]

end CellData

end HDHC.K9
