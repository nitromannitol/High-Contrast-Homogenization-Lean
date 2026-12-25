module

public import HDHC.Defs.SanityField
public import HDHC.Defs.SanityGeometry
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Checks of (1.1), and the constant field `𝐚 = I`

Smooth competitors with compact support are competitors. For the constant field `𝐚 = I` the matrix
`A(Q)` is the identity, the point mass satisfies (P1)-(P3) with `E₀ = I`, and `Π = Θ_L = 1`.
-/

@[expose] public section

open MeasureTheory Matrix Filter

namespace HDHC

variable {d : ℕ}

/-! ## Cubes -/

theorem Cube.toSet_eq_pi (Q : Cube d) : Q.toSet =
    Set.univ.pi fun i => Set.Ioo (Q.center i - Q.side / 2) (Q.center i + Q.side / 2) := by
  ext x; simp [Cube.toSet]

theorem Cube.measurableSet (Q : Cube d) : MeasurableSet Q.toSet := by
  rw [Q.toSet_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem Cube.volume_toSet (Q : Cube d) : volume Q.toSet = ENNReal.ofReal Q.side ^ d := by
  rw [Q.toSet_eq_pi, Real.volume_pi_Ioo]
  simp

theorem Cube.volume_ne_top (Q : Cube d) : volume Q.toSet ≠ ⊤ := by
  rw [Q.volume_toSet]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

theorem Cube.volume_toReal_pos (Q : Cube d) (hQ : 0 < Q.side) : 0 < (volume Q.toSet).toReal := by
  rw [Q.volume_toSet, ENNReal.toReal_pow, ENNReal.toReal_ofReal hQ.le]
  positivity

theorem Cube.isBounded (Q : Cube d) : Bornology.IsBounded Q.toSet := by
  rw [Q.toSet_eq_pi]
  exact Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo _ _

/-! ## Smooth functions of compact support -/

/-- Integration by parts against a test function, on a set that contains its support. -/
theorem setIntegral_mul_fderiv {U : Set (Vec d)} {f φ : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hU : tsupport φ ⊆ U) (i : Fin d) :
    ∫ x in U, f x * (fderiv ℝ φ x) (Pi.single i 1) =
      -∫ x in U, (fderiv ℝ f x) (Pi.single i 1) * φ x := by
  have hφ' : ∀ x, x ∉ U → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hU h)
  have hφ'' : ∀ x, x ∉ U → (fderiv ℝ φ x) (Pi.single i 1) = 0 := fun x hx => by
    have h : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hx (hU (tsupport_fderiv_subset ℝ h))
    rw [h]; rfl
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hφ'' x hx, mul_zero],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hφ' x hx, mul_zero]]
  have hfc : Continuous fun x => (fderiv ℝ f x) (Pi.single i 1) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφc : Continuous fun x => (fderiv ℝ φ x) (Pi.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcd : HasCompactSupport fun x => (fderiv ℝ φ x) (Pi.single i 1) :=
    hc.fderiv_apply ℝ _
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hfc.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hf.continuous.mul hφc).integrable_of_hasCompactSupport hcd.mul_left)
    ((hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)

/-- A smooth function of compact support in `U` as an element of `H¹₀(U)`. -/
noncomputable def H10Function.ofSmooth {U : Set (Vec d)} {φ : Vec d → ℝ} (h : IsLocalTest U φ) :
    H10Function U where
  toFun := φ
  grad := fun x i => (fderiv ℝ φ x) (Pi.single i 1)
  memL2 := (h.contDiff.continuous.memLp_of_hasCompactSupport h.hasCompactSupport).restrict U
  gradMemL2 := fun i => (Continuous.memLp_of_hasCompactSupport
    ((h.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
    (h.hasCompactSupport.fderiv_apply ℝ _)).restrict U
  hasWeakGradient := fun i ψ h1 h2 h3 => setIntegral_mul_fderiv h.contDiff h1 h2 h3 i
  approx := fun _ => φ
  approx_smooth := fun _ => h.contDiff
  approx_hasCompactSupport := fun _ => h.hasCompactSupport
  approx_support_subset := fun _ => h.tsupport_subset
  tendsto_approx := by simp
  tendsto_approx_grad := fun i => by simp

/-- A smooth field of compact support in `U` with zero divergence has zero normal trace. -/
theorem isSolenoidalZeroNormalTrace_ofSmooth {U : Set (Vec d)} {F : Vec d → Vec d}
    (hF : ∀ i, IsLocalTest U fun x => F x i)
    (hdiv : ∀ x, ∑ i, (fderiv ℝ (fun y => F y i) x) (Pi.single i 1) = 0) :
    IsSolenoidalZeroNormalTrace U F where
  memL2 := memLp_pi_iff.2 fun i =>
    ((hF i).contDiff.continuous.memLp_of_hasCompactSupport (hF i).hasCompactSupport).restrict U
  orthogonal := fun φ => by
    have h0 : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict U) := fun i =>
      ((hF i).contDiff.continuous.memLp_of_hasCompactSupport (hF i).hasCompactSupport).restrict U
    have h0' : ∀ i, MemLp (fun x => (fderiv ℝ (fun y => F y i) x) (Pi.single i 1)) 2
        (volume.restrict U) := fun i => (Continuous.memLp_of_hasCompactSupport
      (((hF i).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hF i).hasCompactSupport.fderiv_apply ℝ _)).restrict U
    have h1 : ∀ i, Integrable (fun x => F x i * φ.grad x i) (volume.restrict U) := fun i =>
      (h0 i).integrable_mul (φ.gradMemL2 i)
    have h2 : ∀ i, Integrable (fun x => φ.toFun x * (fderiv ℝ (fun y => F y i) x) (Pi.single i 1))
        (volume.restrict U) := fun i =>
      φ.memL2.integrable_mul (h0' i)
    have h3 : ∀ i, ∫ x in U, F x i * φ.grad x i =
        -∫ x in U, φ.toFun x * (fderiv ℝ (fun y => F y i) x) (Pi.single i 1) := fun i => by
      rw [φ.hasWeakGradient i _ (hF i).contDiff (hF i).hasCompactSupport (hF i).tsupport_subset,
        neg_neg]
      simp only [mul_comm]
    simp only [vecDot]
    rw [integral_finsetSum _ fun i _ => h1 i]
    simp only [h3]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => h2 i]
    simp only [← Finset.mul_sum, hdiv, mul_zero, integral_zero, neg_zero]

/-- The smooth competitors named are competitors in the definition of `A(U)[b]`. -/
theorem smooth_mem_competitorEnergies {U : Set (Vec d)} (a : CoeffField d) (b : BlockVec d)
    {φ : Vec d → ℝ} (hφ : IsLocalTest U φ) {F : Vec d → Vec d}
    (hF : ∀ i, IsLocalTest U fun x => F x i)
    (hdiv : ∀ x, ∑ i, (fderiv ℝ (fun y => F y i) x) (Pi.single i 1) = 0) :
    volumeAverage U (fun x => pairEnergy (a x)
      (b.1 + (fun i => (fderiv ℝ φ x) (Pi.single i 1)), b.2 + F x)) ∈ competitorEnergies U a b :=
  ⟨H10Function.ofSmooth hφ, F, isSolenoidalZeroNormalTrace_ofSmooth hF hdiv, rfl⟩

/-! ## Mean values of competitors -/

theorem isLocalTest_zero (U : Set (Vec d)) : IsLocalTest U fun _ => 0 where
  contDiff := contDiff_const
  hasCompactSupport := HasCompactSupport.zero
  tsupport_subset := by simp [tsupport, Function.support]

/-- The gradient of a function in `H¹₀` has mean zero. -/
theorem H10Function.integral_grad {U : Set (Vec d)} (hU : volume U ≠ ⊤) (u : H10Function U)
    (i : Fin d) : ∫ x in U, u.grad x i = 0 := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU.lt_top⟩
  have hc : ∀ n, MemLp (fun x => (fderiv ℝ (u.approx n) x) (Pi.single i 1)) 2
      (volume.restrict U) := fun n => (Continuous.memLp_of_hasCompactSupport
    (((u.approx_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const)
    ((u.approx_hasCompactSupport n).fderiv_apply ℝ _)).restrict U
  have h0 : ∀ n, ∫ x in U, (fderiv ℝ (u.approx n) x) (Pi.single i 1) = 0 := fun n => by
    have h := setIntegral_mul_fderiv (f := fun _ => 1) contDiff_const (u.approx_smooth n)
      (u.approx_hasCompactSupport n) (u.approx_support_subset n) i
    simpa using h
  have hlim : Tendsto (fun n => ∫ x in U, (fderiv ℝ (u.approx n) x) (Pi.single i 1)) atTop
      (nhds (∫ x in U, u.grad x i)) := by
    refine tendsto_integral_of_L1' _
      (Eventually.of_forall fun n => (hc n).integrable (by norm_num)) ?_
    have hbd : ∀ n, eLpNorm ((fun x => (fderiv ℝ (u.approx n) x) (Pi.single i 1)) -
        fun x => u.grad x i) 1 (volume.restrict U) ≤
        eLpNorm (fun x => (fderiv ℝ (u.approx n) x) (Pi.single i 1) - u.grad x i) 2
          (volume.restrict U) *
          (volume.restrict U) Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal) :=
      fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
        ((hc n).sub (u.gradMemL2 i)).aestronglyMeasurable
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => zero_le) hbd
    have h1 := ENNReal.Tendsto.mul_const (u.tendsto_approx_grad i)
      (b := (volume.restrict U) Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal))
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)))
    simpa using h1
  exact tendsto_nhds_unique hlim (by simp [h0])

/-- The linear function `x ↦ q · x` on a cube, as an element of `H¹`. -/
noncomputable def H1Function.linear (Q : Cube d) (q : Vec d) : H1Function Q.toSet where
  toFun := fun x => vecDot q x
  grad := fun _ => q
  memL2 := by
    have : IsFiniteMeasure (volume.restrict Q.toSet) := ⟨by simpa using Q.volume_ne_top.lt_top⟩
    have hcont : Continuous fun x : Vec d => vecDot q x := by unfold vecDot; fun_prop
    obtain ⟨C, hC⟩ := (Q.isBounded.isCompact_closure.exists_bound_of_continuousOn
      hcont.continuousOn)
    refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
    exact (ae_restrict_iff' Q.measurableSet).2
      (Eventually.of_forall fun x hx => hC x (subset_closure hx))
  gradMemL2 := fun i => by
    have : IsFiniteMeasure (volume.restrict Q.toSet) := ⟨by simpa using Q.volume_ne_top.lt_top⟩
    exact memLp_const _
  hasWeakGradient := fun i φ h1 h2 h3 => by
    let ℓ : Vec d →L[ℝ] ℝ := ∑ j, q j • ContinuousLinearMap.proj j
    have hℓ : (fun x => vecDot q x) = ⇑ℓ := by ext x; simp [ℓ, vecDot]
    rw [hℓ, setIntegral_mul_fderiv ℓ.contDiff h1 h2 h3 i]
    simp [ℓ, Pi.single_apply]

/-- A solenoidal field with zero normal trace on a cube is orthogonal to constants. -/
theorem IsSolenoidalZeroNormalTrace.integral_dot {Q : Cube d} {F : Vec d → Vec d}
    (hF : IsSolenoidalZeroNormalTrace Q.toSet F) (q : Vec d) :
    ∫ x in Q.toSet, vecDot (F x) q = 0 := hF.orthogonal (H1Function.linear Q q)

/-! ## The constant field `𝐚 = I` -/

theorem symmPart_one : symmPart (1 : Mat d) = 1 := by
  ext i j; simp [symmPart, Matrix.one_apply, eq_comm]

theorem skewPart_one : skewPart (1 : Mat d) = 0 := by
  ext i j; simp [skewPart, Matrix.one_apply, eq_comm]

theorem pairEnergy_one (X : BlockVec d) :
    pairEnergy (1 : Mat d) X = vecNormSq X.1 + vecNormSq X.2 := by
  simp [pairEnergy, symmPart_one, skewPart_one, matVecMul_eq_mulVec, vecNormSq]

/-- The constant coefficient field `𝐚 = I`. -/
noncomputable def unitField (d : ℕ) : CoeffSpace d :=
  ⟨AEEqFun.const _ 1, fun R _ => ⟨1, 1, one_pos, le_rfl, by
    filter_upwards [AEEqFun.coeFn_const (μ := (volume : Measure (Vec d))) (Vec d) (1 : Mat d)]
      with x hx _
    rw [hx]
    refine ⟨one_pos, le_rfl, fun ξ => ?_, fun ξ => ?_⟩ <;>
      simp [matVecMul_eq_mulVec, vecNormSq]⟩⟩

theorem unitField_ae : (unitField d).field =ᵐ[volume] fun _ => 1 :=
  AEEqFun.coeFn_const _ _

theorem translateCoeff_unitField (z : Fin d → ℤ) :
    translateCoeff z (unitField d) = unitField d := by
  refine Subtype.ext (AEEqFun.ext ?_)
  have h := (measurePreserving_add_right (volume : Measure (Vec d))
    (intVec z)).quasiMeasurePreserving.tendsto_ae (unitField_ae (d := d))
  filter_upwards [translateField_ae z (unitField d).1, unitField_ae (d := d), h] with x h1 h2 h3
  exact h1.trans (h3.trans h2.symm)

/-- For `𝐚 = I` the affine pair is a minimizer: `A(Q)[(p, q)] = |p|² + |q|²`. -/
theorem responseForm_unitField (Q : Cube d) (hQ : 0 < Q.side) (b : BlockVec d) :
    responseForm Q.toSet (unitField d).field b = vecNormSq b.1 + vecNormSq b.2 := by
  have : IsFiniteMeasure (volume.restrict Q.toSet) := ⟨by simpa using Q.volume_ne_top.lt_top⟩
  have hV := Q.volume_toReal_pos hQ
  have hcongr : ∀ X : Vec d → BlockVec d,
      volumeAverage Q.toSet (fun x => pairEnergy ((unitField d).field x) (X x)) =
        volumeAverage Q.toSet (fun x => vecNormSq (X x).1 + vecNormSq (X x).2) := by
    intro X
    unfold volumeAverage
    congr 1
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [unitField_ae (d := d)] with x hx
    rw [hx, pairEnergy_one]
  refine IsLeast.csInf_eq ⟨⟨H10Function.ofSmooth (isLocalTest_zero _), 0,
    isSolenoidalZeroNormalTrace_ofSmooth (fun _ => isLocalTest_zero _) (by simp), ?_⟩, ?_⟩
  · rw [hcongr]
    have h0 : (H10Function.ofSmooth (isLocalTest_zero Q.toSet)).grad = 0 := by
      ext x i; simp [H10Function.ofSmooth]
    simp only [h0, volumeAverage, Pi.zero_apply, add_zero, integral_const, smul_eq_mul]
    rw [measureReal_restrict_apply_univ, measureReal_def, inv_mul_cancel_left₀ hV.ne']
  · rintro _ ⟨u, F, hF, rfl⟩
    rw [hcongr, volumeAverage, ← div_eq_inv_mul, le_div_iff₀ hV]
    have hg : ∀ i, MemLp (fun x => u.grad x i) 2 (volume.restrict Q.toSet) := u.gradMemL2
    have hf : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict Q.toSet) := memLp_pi_iff.1 hF.memL2
    have hsq : ∀ (c : Vec d) (G : Vec d → Vec d),
        (∀ i, MemLp (fun x => G x i) 2 (volume.restrict Q.toSet)) →
        Integrable (fun x => vecNormSq (c + G x)) (volume.restrict Q.toSet) := by
      intro c G hG
      unfold vecNormSq vecDot
      refine integrable_finsetSum _ fun i _ => ?_
      have h : MemLp (fun x => (c + G x) i) 2 (volume.restrict Q.toSet) :=
        (memLp_const (c i)).add (hG i)
      exact h.integrable_mul h
    have hlin : ∀ (c : Vec d) (G : Vec d → Vec d),
        (∀ i, MemLp (fun x => G x i) 2 (volume.restrict Q.toSet)) →
        Integrable (fun x => vecDot (G x) c) (volume.restrict Q.toSet) := by
      intro c G hG
      unfold vecDot
      exact integrable_finsetSum _ fun i _ => ((hG i).integrable (by norm_num)).mul_const _
    have hmean : ∫ x in Q.toSet, vecDot (u.grad x) b.1 = 0 := by
      unfold vecDot
      rw [integral_finsetSum _ fun i _ => ((hg i).integrable (by norm_num)).mul_const _]
      simp [integral_mul_const, u.integral_grad Q.volume_ne_top]
    have hpt : ∀ c y : Vec d, vecNormSq c + 2 * vecDot y c ≤ vecNormSq (c + y) := by
      intro c y
      have h1 := vecNormSq_nonneg y
      simp only [vecNormSq, vecDot_eq_dotProduct, dotProduct_add, add_dotProduct] at h1 ⊢
      rw [dotProduct_comm c y]
      linarith
    calc (vecNormSq b.1 + vecNormSq b.2) * (volume Q.toSet).toReal
        = ∫ x in Q.toSet, ((vecNormSq b.1 + vecNormSq b.2) +
            (2 * vecDot (u.grad x) b.1 + 2 * vecDot (F x) b.2)) := by
          have h1 : Integrable (fun x => 2 * vecDot (u.grad x) b.1 + 2 * vecDot (F x) b.2)
              (volume.restrict Q.toSet) :=
            ((hlin b.1 _ hg).const_mul 2).add ((hlin b.2 _ hf).const_mul 2)
          rw [integral_add (integrable_const _) h1,
            integral_add ((hlin b.1 _ hg).const_mul 2) ((hlin b.2 _ hf).const_mul 2),
            integral_const_mul, integral_const_mul, hmean, hF.integral_dot, integral_const,
            measureReal_restrict_apply_univ, measureReal_def, smul_eq_mul]
          ring
      _ ≤ _ := by
          refine integral_mono ?_ ((hsq b.1 _ hg).add (hsq b.2 _ hf)) fun x => ?_
          · exact (integrable_const _).add
              (((hlin b.1 _ hg).const_mul 2).add ((hlin b.2 _ hf).const_mul 2))
          · have h1 := hpt b.1 (u.grad x)
            have h2 := hpt b.2 (F x)
            dsimp only
            linarith

/-- For `𝐚 = I` the matrix `A(Q)` is the identity. This also tests the polarization. -/
theorem responseMatrix_unitField (Q : Cube d) (hQ : 0 < Q.side) :
    responseMatrix Q.toSet (unitField d).field = blockOne d := by
  have h : ∀ b, responseForm Q.toSet (unitField d).field b = vecNormSq b.1 + vecNormSq b.2 :=
    responseForm_unitField Q hQ
  ext i j <;> rcases eq_or_ne i j with rfl | hij <;>
    simp [responseMatrix, blockMatOf, blockOne, blockBasis, vecNormSq, vecDot_eq_dotProduct,
      *]

theorem meanResponse_dirac (a : CoeffSpace d) (U : Set (Vec d)) :
    meanResponse (Measure.dirac a) U = responseMatrix U a.field := by
  simp only [meanResponse, integral_dirac]
  rfl

/-- For the constant field, `𝔼 A(Q_L)` is finite and positive definite. -/
theorem hasFiniteResponse_unitField (L : ℕ) (hL : Odd L) :
    HasFiniteResponse (Measure.dirac (unitField d)) (centeredCube d L).toSet := by
  have h : meanResponse (Measure.dirac (unitField d)) (centeredCube d L).toSet = blockOne d := by
    rw [meanResponse_dirac, responseMatrix_unitField]
    exact Nat.cast_pos.2 hL.pos
  refine ⟨fun α β => integrable_dirac (by simp), ?_, ?_⟩
  · rw [h]; exact isSymmetric_blockOne
  · rw [h]; exact blockPosDef_blockOne

/-- For the constant field, `Θ_L = 1`. -/
theorem sampleContrast_unitField [NeZero d] (L : ℕ) (hL : 0 < L) :
    sampleContrast (Measure.dirac (unitField d)) L = 1 := by
  rw [sampleContrast, meanResponse_dirac, responseMatrix_unitField, blockContrast_blockOne]
  exact Nat.cast_pos.2 hL

/-- For the constant field, `L_σ = 1`. -/
theorem sampleLength_unitField [NeZero d] {σ : ℝ} (hσ : 0 < σ) :
    sampleLength (Measure.dirac (unitField d)) σ = 1 := by
  apply le_antisymm
  · refine sInf_le (show (1 : ENNReal) ∈ _ from ⟨0, by simp, fun j _ => ?_⟩)
    rw [sampleContrast_unitField _ (by positivity)]
    linarith
  · refine le_sInf ?_
    rintro _ ⟨m, rfl, _⟩
    exact one_le_pow₀ (by norm_num)

/-- The function `Ψ(t) = exp(t / (K - 1))` is admissible in (P3). -/
theorem isGauge_exp {K : ℝ} (hK : 1 < K) : IsGauge (fun t => Real.exp (t / (K - 1))) K where
  monotone := fun s _ t _ hst => by
    have : 0 < K - 1 := by linarith
    exact Real.exp_le_exp.2 (by gcongr)
  one_le := fun t ht => Real.one_le_exp (div_nonneg ht (by linarith))
  growth := fun t _ => by
    have h0 : K - 1 ≠ 0 := by linarith
    have h1 : K * t / (K - 1) = t + t / (K - 1) := by field_simp; ring
    rw [h1, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) (Real.exp_pos _).le

/-- The assumptions (P1)-(P3) are satisfiable for every `d`, `γ` and `K`: the point mass at the
constant field, with `E₀ = I`, `𝓢 = 0` and `Ψ(t) = exp(t / (K - 1))`. -/
theorem satisfiesP123_unitField {γ K : ℝ} (hγ : 0 ≤ γ) (hγ' : γ < 1) (hK : 1 < K) :
    SatisfiesP123 (Measure.dirac (unitField d)) (blockOne d) γ K
      (fun t => Real.exp (t / (K - 1))) (fun _ => 0) where
  isProbabilityMeasure := inferInstance
  stationary := isStationaryLaw_dirac translateCoeff_unitField
  unitRange := isUnitRangeLaw_dirac _
  coarse :=
    { E₀_isSymm := isSymmetric_blockOne
      E₀_posDef := blockPosDef_blockOne
      γ_nonneg := hγ
      γ_lt_one := hγ'
      one_lt_K := hK
      isGauge := isGauge_exp hK
      measurable_S := measurable_const
      S_nonneg := fun _ => le_rfl
      tail := fun t ht => by
        have h : {a : CoeffSpace d | t < 0} = ∅ := by
          ext; simp [ht.le]
        rw [h]
        simp only [measureReal_empty]
        positivity
      bound := by
        rw [ae_dirac_eq]
        intro m _ Q hQ
        obtain ⟨n, w, _, rfl⟩ := (isTriadicDescendant_centeredCube_iff m Q).1 hQ
        have h3 : (3 : ℝ) ^ m / (3 : ℝ) ^ (m - (n : ℤ)) = 3 ^ n := by
          rw [← zpow_sub₀ (by norm_num), sub_sub_cancel, zpow_natCast]
        rw [responseMatrix_unitField _ (by dsimp only; positivity)]
        intro b
        dsimp only
        rw [h3]
        have h1 : (1 : ℝ) ≤ ((3 : ℝ) ^ n) ^ γ :=
          Real.one_le_rpow (one_le_pow₀ (by norm_num)) hγ
        have h2 : blockForm (blockScale (((3 : ℝ) ^ n) ^ γ) (blockOne d)) b =
            ((3 : ℝ) ^ n) ^ γ * blockForm (blockOne d) b := by
          simp [blockForm, blockScale, blockVecDot, blockMatVecMul, vecDot_eq_dotProduct,
            matVecMul_eq_mulVec, Matrix.smul_mulVec, blockOne, mul_add]
        rw [h2]
        refine le_mul_of_one_le_left ?_ h1
        rw [blockForm_blockOne]
        exact add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _) }

end HDHC
