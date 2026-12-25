module

public import HDHC.Proofs.LowerBound.Integrals
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The voltage direction

Target: `HDHC.LowerBound.Stmt`. `x_2` solves the equation, so `B_L e_2 = m e_2` with `m = (1
+ h) / 2`. The form used here: `A(Q_L)[(p, q)] ≥ m p_k²` for all loads. The current `b(x_i) e_k` is
orthogonal to the gradients of `H¹₀(Q)`.
-/

@[expose] public section

open MeasureTheory Filter

namespace HDHC.LowerBound

variable {d : ℕ}

/-! ## The energy of a competitor -/

theorem integrable_energy {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (i k : Fin d) (Q : Cube d)
    {G F : Vec d → Vec d} (hG : ∀ j, MemLp (fun x => G x j) 2 (volume.restrict Q.toSet))
    (hF : ∀ j, MemLp (fun x => F x j) 2 (volume.restrict Q.toSet)) :
    Integrable (fun x => pairEnergy (layerField h i k x) (G x, F x))
      (volume.restrict Q.toSet) := by
  simp only [pairEnergy_layerField h0 h1]
  have hw : ∀ (x : Vec d) j, 0 < layerWeight h i k x j := fun x j =>
    h0.trans_le (le_layerWeight h1 i k x j)
  refine (integrable_finsetSum _ fun j _ => ?_).add (integrable_finsetSum _ fun j _ => ?_)
  · refine integrable_weight_mul_sq (measurable_layerWeight h i k j) (C := 1) (fun x => ?_) (hG j)
    rw [Real.norm_of_nonneg (hw x j).le]
    exact layerWeight_le_one h1 i k x j
  · refine integrable_weight_mul_sq (measurable_layerWeight h i k j).inv (C := h⁻¹)
      (fun x => ?_) (hF j)
    rw [Real.norm_of_nonneg (inv_nonneg.2 (hw x j).le)]
    exact inv_anti₀ h0 (le_layerWeight h1 i k x j)

theorem integrable_competitor_energy {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (i k : Fin d)
    (Q : Cube d) (b : BlockVec d) (u : H10Function Q.toSet) {F : Vec d → Vec d}
    (hF : IsSolenoidalZeroNormalTrace Q.toSet F) :
    Integrable (fun x => pairEnergy (layerField h i k x) (b.1 + u.grad x, b.2 + F x))
      (volume.restrict Q.toSet) := by
  have : IsFiniteMeasure (volume.restrict Q.toSet) := ⟨by simpa using Q.volume_ne_top.lt_top⟩
  have hb : ∀ q : Vec d, MemLp (fun _ : Vec d => q) 2 (volume.restrict Q.toSet) :=
    fun q => memLp_const q
  exact integrable_energy h0 h1 i k Q
    (memLp_pi_iff.1 ((hb b.1).add u.toH1Function.memLp_grad))
    (memLp_pi_iff.1 ((hb b.2).add hF.memL2))

/-- `A(Q)[b]` is the energy, for the concrete field, of a pair `(p + ∇u, q + F)`. -/
theorem exists_layerMinimizer {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (i k : Fin d) (Q : Cube d)
    (hQ : 0 < Q.side) (b : BlockVec d) :
    ∃ (u : H10Function Q.toSet) (F : Vec d → Vec d), IsSolenoidalZeroNormalTrace Q.toSet F ∧
      responseForm Q.toSet (layerCoeff h0 h1 i k).field b =
        (volume Q.toSet).toReal⁻¹ *
          ∫ x in Q.toSet, pairEnergy (layerField h i k x) (b.1 + u.grad x, b.2 + F x) := by
  obtain ⟨u, F, hF, hval, -⟩ := exists_responseMinimizer (layerCoeff h0 h1 i k) Q hQ b
  refine ⟨u, F, hF, hval.symm.trans (volumeAverage_congr_ae ?_)⟩
  filter_upwards [ae_restrict_of_ae (layerCoeff_ae h0 h1 i k)] with x hx
  rw [hx]

/-! ## The current `b(x_i) e_k` -/

theorem integral_layerEntry_mul_fderiv {h : ℝ} (h1 : h ≤ 1) (h0 : 0 < h) {i k : Fin d}
    (hik : i ≠ k) {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ∫ x, layerEntry h (x i) * (fderiv ℝ φ x) (Pi.single k 1) = 0 := by
  have hb : ∀ x : Vec d, ‖layerEntry h (x i)‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (h0.le.trans (le_layerEntry h1 _))]
    exact layerEntry_le_one h1 _
  have hm : AEStronglyMeasurable (fun x : Vec d => layerEntry h (x i)) volume :=
    ((measurable_layerEntry h).comp (measurable_pi_apply i)).aestronglyMeasurable
  have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  have hφ'i : Integrable fun x => (fderiv ℝ φ x) (Pi.single k 1) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (Vec d))) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun x => layerEntry h (x i)) (f' := fun _ => 0) (g := φ)
    (g' := fun x => (fderiv ℝ φ x) (Pi.single k 1)) (v := Pi.single k 1)
    (by simp) (hφ'i.bdd_mul hm (Eventually.of_forall hb))
    (hφi.bdd_mul hm (Eventually.of_forall hb))
    (fun x _ => by
      have e : (fun t : ℝ => layerEntry h ((x + t • (Pi.single k 1 : Vec d)) i)) =
          fun _ => layerEntry h (x i) := by
        funext t
        simp [hik]
      unfold HasLineDerivAt
      rw [e]
      exact hasDerivAt_const _ _)
    (fun x _ => ((hφ.differentiable (by simp) x).hasFDerivAt).hasLineDerivAt _)
  simpa using key

/-- `b(x_i) e_k` has zero divergence: it is orthogonal to the gradients of `H¹₀(Q)`. -/
theorem integral_layerEntry_mul_grad {h : ℝ} (h1 : h ≤ 1) (h0 : 0 < h) {i k : Fin d}
    (hik : i ≠ k) (Q : Cube d) (u : H10Function Q.toSet) :
    ∫ x in Q.toSet, layerEntry h (x i) * u.grad x k = 0 := by
  have : IsFiniteMeasure (volume.restrict Q.toSet) := ⟨by simpa using Q.volume_ne_top.lt_top⟩
  have hb : ∀ x : Vec d, ‖layerEntry h (x i)‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (h0.le.trans (le_layerEntry h1 _))]
    exact layerEntry_le_one h1 _
  have hm : AEStronglyMeasurable (fun x : Vec d => layerEntry h (x i))
      (volume.restrict Q.toSet) :=
    ((measurable_layerEntry h).comp (measurable_pi_apply i)).aestronglyMeasurable
  have hc : ∀ n, MemLp (fun x => (fderiv ℝ (u.approx n) x) (Pi.single k 1)) 2
      (volume.restrict Q.toSet) := fun n => (Continuous.memLp_of_hasCompactSupport
    (((u.approx_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const)
    ((u.approx_hasCompactSupport n).fderiv_apply ℝ _)).restrict _
  have hzero : ∀ n, ∫ x in Q.toSet,
      layerEntry h (x i) * (fderiv ℝ (u.approx n) x) (Pi.single k 1) = 0 := fun n => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
    · exact integral_layerEntry_mul_fderiv h1 h0 hik (u.approx_smooth n)
        (u.approx_hasCompactSupport n)
    · have h2 : fderiv ℝ (u.approx n) x = 0 := image_eq_zero_of_notMem_tsupport fun h3 =>
        hx (u.approx_support_subset n (tsupport_fderiv_subset ℝ h3))
      rw [h2, zero_apply, mul_zero]
  have hdiff : Tendsto (fun n => ∫ x in Q.toSet,
      layerEntry h (x i) * ((fderiv ℝ (u.approx n) x) (Pi.single k 1) - u.grad x k)) atTop
      (nhds 0) := by
    have hL1 : ∀ n, Integrable (fun x => (fderiv ℝ (u.approx n) x) (Pi.single k 1) - u.grad x k)
        (volume.restrict Q.toSet) := fun n =>
      ((hc n).sub (u.gradMemL2 k)).integrable (by norm_num)
    have hbd : ∀ n, eLpNorm
        (fun x => (fderiv ℝ (u.approx n) x) (Pi.single k 1) - u.grad x k) 1
          (volume.restrict Q.toSet) ≤
        eLpNorm (fun x => (fderiv ℝ (u.approx n) x) (Pi.single k 1) - u.grad x k) 2
          (volume.restrict Q.toSet) * (volume.restrict Q.toSet) Set.univ ^
            (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal) := fun n =>
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (hL1 n).aestronglyMeasurable
    have h12 := ENNReal.Tendsto.mul_const (u.tendsto_approx_grad k)
      (b := (volume.restrict Q.toSet) Set.univ ^
        (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal))
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)))
    rw [zero_mul] at h12
    have h1' := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h12
      (fun _ => zero_le) hbd
    have habs : Tendsto (fun n => ∫ x in Q.toSet,
        ‖(fderiv ℝ (u.approx n) x) (Pi.single k 1) - u.grad x k‖) atTop (nhds 0) := by
      refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1').congr fun n => ?_
      rw [Function.comp_apply, integral_norm_eq_lintegral_enorm (hL1 n).aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_enorm (hL1 n).aestronglyMeasurable]
    refine squeeze_zero_norm (fun n => ?_) habs
    refine norm_integral_le_of_norm_le (hL1 n).norm (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
  have hgi : Integrable (fun x => layerEntry h (x i) * u.grad x k) (volume.restrict Q.toSet) :=
    ((u.gradMemL2 k).integrable (by norm_num)).bdd_mul hm (Eventually.of_forall hb)
  have heq : ∀ n, ∫ x in Q.toSet,
      layerEntry h (x i) * ((fderiv ℝ (u.approx n) x) (Pi.single k 1) - u.grad x k) =
        -∫ x in Q.toSet, layerEntry h (x i) * u.grad x k := fun n => by
    have hai : Integrable (fun x => layerEntry h (x i) *
        (fderiv ℝ (u.approx n) x) (Pi.single k 1)) (volume.restrict Q.toSet) :=
      ((hc n).integrable (by norm_num)).bdd_mul hm (Eventually.of_forall hb)
    simp only [mul_sub]
    rw [integral_sub hai hgi, hzero n, zero_sub]
  simp only [heq] at hdiff
  exact neg_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds hdiff)

theorem integral_layerEntry_cube (h : ℝ) {i k : Fin d} (hik : i ≠ k) {L : ℕ} (hL : 0 < L) :
    ∫ x in (centeredCube d L).toSet, layerEntry h (x i) = (L : ℝ) ^ d * ((1 + h) / 2) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have h2 := integral_cube_mul (d := d) hik hLr (layerEntry h) (fun _ => 1)
  simp only [mul_one] at h2
  rw [h2, integral_layerEntry, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioo_of_le (by linarith)]
  field_simp
  ring

/-! ## The lower bound -/

/-- `A(Q_L)[(p, q)] ≥ m p_k²` with `m = (1 + h) / 2`. -/
theorem le_responseForm_voltage {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) {i k : Fin d} (hik : i ≠ k)
    {L : ℕ} (hL : 0 < L) (p q : Vec d) :
    (1 + h) / 2 * p k ^ 2 ≤
      responseForm (centeredCube d L).toSet (layerCoeff h0 h1 i k).field (p, q) := by
  set Q : Cube d := centeredCube d L with hQdef
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hQ : 0 < Q.side := hLr
  have : IsFiniteMeasure (volume.restrict Q.toSet) := ⟨by simpa using Q.volume_ne_top.lt_top⟩
  have hV := Q.volume_toReal_pos hQ
  have hvol : (volume Q.toSet).toReal = (L : ℝ) ^ d := by
    rw [Q.volume_toSet, ENNReal.toReal_pow, ENNReal.toReal_ofReal hQ.le]
    rfl
  obtain ⟨u, F, hF, hval⟩ := exists_layerMinimizer h0 h1 i k Q hQ (p, q)
  rw [hval, le_inv_mul_iff₀ hV, hvol]
  have hm : AEStronglyMeasurable (fun x : Vec d => layerEntry h (x i))
      (volume.restrict Q.toSet) :=
    ((measurable_layerEntry h).comp (measurable_pi_apply i)).aestronglyMeasurable
  have hb : ∀ x : Vec d, ‖layerEntry h (x i)‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (h0.le.trans (le_layerEntry h1 _))]
    exact layerEntry_le_one h1 _
  have hbi : Integrable (fun x : Vec d => layerEntry h (x i)) (volume.restrict Q.toSet) :=
    Integrable.of_bound hm 1 (Eventually.of_forall hb)
  have hgi : Integrable (fun x => layerEntry h (x i) * u.grad x k) (volume.restrict Q.toSet) :=
    ((u.gradMemL2 k).integrable (by norm_num)).bdd_mul hm (Eventually.of_forall hb)
  have hint : ∫ x in Q.toSet, layerEntry h (x i) = (L : ℝ) ^ d * ((1 + h) / 2) :=
    integral_layerEntry_cube h hik hL
  have hE : Integrable (fun x => pairEnergy (layerField h i k x) (p + u.grad x, q + F x))
      (volume.restrict Q.toSet) := integrable_competitor_energy h0 h1 i k Q (p, q) u hF
  have hlow : ∫ x in Q.toSet, (p k ^ 2 * layerEntry h (x i) +
      2 * p k * (layerEntry h (x i) * u.grad x k)) =
        (L : ℝ) ^ d * ((1 + h) / 2 * p k ^ 2) := by
    rw [integral_add (hbi.const_mul _) (hgi.const_mul _), integral_const_mul, integral_const_mul,
      hint, integral_layerEntry_mul_grad h1 h0 hik Q u]
    ring
  rw [← hlow]
  refine integral_mono ((hbi.const_mul _).add (hgi.const_mul _)) hE fun x => ?_
  have hw : ∀ j, 0 < layerWeight h i k x j := fun j => h0.trans_le (le_layerWeight h1 i k x j)
  have hk : layerWeight h i k x k = layerEntry h (x i) := ite_eq_left rfl
  have h3 : layerEntry h (x i) * (p k + u.grad x k) ^ 2 ≤
      ∑ j, layerWeight h i k x j * (p + u.grad x) j ^ 2 := by
    rw [← hk]
    exact Finset.single_le_sum (f := fun j => layerWeight h i k x j * (p + u.grad x) j ^ 2)
      (fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) (Finset.mem_univ k)
  have h4 : 0 ≤ ∑ j, (layerWeight h i k x j)⁻¹ * (q + F x) j ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (inv_nonneg.2 (hw j).le) (sq_nonneg _)
  have h5 : 0 ≤ layerEntry h (x i) * u.grad x k ^ 2 :=
    mul_nonneg (h0.le.trans (le_layerEntry h1 _)) (sq_nonneg _)
  dsimp only
  rw [pairEnergy_layerField h0 h1]
  dsimp only
  nlinarith

end HDHC.LowerBound
