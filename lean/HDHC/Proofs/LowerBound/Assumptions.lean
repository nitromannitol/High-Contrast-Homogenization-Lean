module

public import HDHC.Proofs.LowerBound.Coefficient

/-!
# (P1)-(P3) for the field with an insulating layer

Target: `HDHC.LowerBound.Stmt`. the point mass at the field satisfies (P1)-(P3) with `E₀ =
diag(I, h⁻¹ I)`, `𝓢 = 0` and `Psi(t) = exp(t / (K - 1))`, by the constant trials, and the reference
contrast is `h⁻¹`.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.LowerBound

variable {d : ℕ}

/-- The matrix `E₀ = diag(I, Π I)`. -/
def layerE (d : ℕ) (Pi₀ : ℝ) : BlockMat d := ⟨1, 0, 0, Pi₀ • 1⟩

theorem blockForm_layerE (Pi₀ : ℝ) (b : BlockVec d) :
    blockForm (layerE d Pi₀) b = vecNormSq b.1 + Pi₀ * vecNormSq b.2 := by
  simp [blockForm, layerE, blockVecDot, blockMatVecMul, matVecMul_eq_mulVec,
    vecDot_eq_dotProduct, vecNormSq, Matrix.smul_mulVec]

theorem isSymmetric_layerE (Pi₀ : ℝ) : IsSymmetricBlockMat (layerE d Pi₀) := by
  rintro (i | i) (j | j) <;> simp [blockMatEntry, layerE, Matrix.one_apply, eq_comm]

theorem blockPosDef_layerE {Pi₀ : ℝ} (hPi : 0 < Pi₀) : BlockPosDef (layerE d Pi₀) := by
  intro b hb
  rw [blockForm_layerE]
  have h1 := vecNormSq_nonneg b.1
  have h2 := vecNormSq_nonneg b.2
  have h3 := mul_nonneg hPi.le h2
  refine lt_of_le_of_ne (add_nonneg h1 h3) fun h => hb ?_
  have h4 : Pi₀ * vecNormSq b.2 = 0 := by linarith
  exact Prod.ext (vecNormSq_eq_zero.1 (by linarith))
    (vecNormSq_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hPi.ne'))

/-- The reference contrast of `diag(I, Π I)` is `Π`. -/
theorem referenceContrast_layerE [NeZero d] {Pi₀ : ℝ} (hPi : 0 < Pi₀) :
    referenceContrast (layerE d Pi₀) = Pi₀ := by
  have hS : ∀ H : Mat d, skewShift (layerE d Pi₀) H = 1 + Pi₀ • (Hᵀ * H) := by
    intro H
    simp [skewShift, schurB, schurM, layerE]
  have hΛ : referenceLambda (layerE d Pi₀) = 1 := by
    rw [referenceLambda_eq_loewner (isSymmetric_layerE _) (blockPosDef_layerE hPi)]
    refine IsLeast.csInf_eq ⟨⟨zero_le_one, 0, by simp [IsSkewMat], fun x => ?_⟩, ?_⟩
    · simp [hS, matVecMul_eq_mulVec, vecNormSq]
    · rintro t ⟨_, H, _, h⟩
      have h1 := h (Pi.single (0 : Fin d) 1)
      have h3 : vecNormSq (Pi.single (0 : Fin d) (1 : ℝ)) = 1 := by
        simp [vecNormSq, vecDot_eq_dotProduct]
      rw [h3, mul_one, hS, matVecMul_eq_mulVec, vecDot_eq_dotProduct, Matrix.add_mulVec,
        dotProduct_add, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_smul,
        ← Matrix.mulVec_mulVec, ← vecDot_mulVec_left, smul_eq_mul] at h1
      have h2 := mul_nonneg hPi.le
        (vecNormSq_nonneg (H *ᵥ (Pi.single (0 : Fin d) (1 : ℝ))))
      rw [vecNormSq, vecDot_eq_dotProduct] at h2 h3
      rw [h3] at h1
      linarith
  have hN : opNorm (layerE d Pi₀).lowerRight = Pi₀ := by
    change opNorm (Pi₀ • (1 : Mat d)) = Pi₀
    rw [opNorm, map_smul, map_one, norm_smul, norm_one, mul_one, Real.norm_of_nonneg hPi.le]
  rw [referenceContrast, hΛ, hN, one_mul]

/-- The bound `A(Q) ≤ diag(I, Π I)` on every cube, by the constant competitors. -/
theorem responseForm_le_layerE {Pi₀ : ℝ} (h0 : 0 < Pi₀⁻¹) (h1 : Pi₀⁻¹ ≤ 1) (i k : Fin d)
    (Q : Cube d) (hQ : 0 < Q.side) (b : BlockVec d) :
    responseForm Q.toSet (layerCoeff h0 h1 i k).field b ≤
      vecNormSq b.1 + Pi₀ * vecNormSq b.2 := by
  have : IsFiniteMeasure (volume.restrict Q.toSet) := ⟨by simpa using Q.volume_ne_top.lt_top⟩
  have hV := Q.volume_toReal_pos hQ
  have hw : ∀ (x : Vec d) j, 0 < layerWeight Pi₀⁻¹ i k x j := fun x j =>
    h0.trans_le (le_layerWeight h1 i k x j)
  have hnonneg : ∀ (x : Vec d) (X : BlockVec d),
      0 ≤ pairEnergy (layerField Pi₀⁻¹ i k x) X := fun x X => by
    rw [pairEnergy_layerField h0 h1]
    exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hw x j).le (sq_nonneg _))
      (Finset.sum_nonneg fun j _ => mul_nonneg (inv_nonneg.2 (hw x j).le) (sq_nonneg _))
  have hle : ∀ x : Vec d, pairEnergy (layerField Pi₀⁻¹ i k x) b ≤
      vecNormSq b.1 + Pi₀ * vecNormSq b.2 := fun x => by
    rw [pairEnergy_layerField h0 h1, vecNormSq, vecNormSq, vecDot, vecDot, Finset.mul_sum]
    simp only [← sq]
    refine add_le_add (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_sum fun j _ => ?_)
    · exact mul_le_of_le_one_left (sq_nonneg _) (layerWeight_le_one h1 i k x j)
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact (inv_anti₀ h0 (le_layerWeight h1 i k x j)).trans_eq (inv_inv _)
  rw [responseForm_layerCoeff]
  have hmem : volumeAverage Q.toSet (fun x => pairEnergy (layerField Pi₀⁻¹ i k x) b) ∈
      competitorEnergies Q.toSet (layerField Pi₀⁻¹ i k) b := by
    refine ⟨H10Function.ofSmooth (isLocalTest_zero _), 0,
      isSolenoidalZeroNormalTrace_ofSmooth (fun _ => isLocalTest_zero _) (by simp), ?_⟩
    have h0' : (H10Function.ofSmooth (isLocalTest_zero Q.toSet)).grad = 0 := by
      ext x j; simp [H10Function.ofSmooth]
    simp [h0']
  have hbdd : BddBelow (competitorEnergies Q.toSet (layerField Pi₀⁻¹ i k) b) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, F, _, rfl⟩
    exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg fun x => hnonneg x _)
  refine (csInf_le hbdd hmem).trans ?_
  rw [volumeAverage, inv_mul_le_iff₀ hV]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => hnonneg x _)
    (integrable_const (vecNormSq b.1 + Pi₀ * vecNormSq b.2))
    (Filter.Eventually.of_forall hle)).trans_eq ?_
  rw [integral_const, measureReal_restrict_apply_univ, measureReal_def, smul_eq_mul]

/-- The point mass at the field satisfies (P1)-(P3). -/
theorem satisfiesP123_layer {γ K Pi₀ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ < 1) (hK : 1 < K)
    (h0 : 0 < Pi₀⁻¹) (h1 : Pi₀⁻¹ ≤ 1) (i k : Fin d) :
    SatisfiesP123 (Measure.dirac (layerCoeff h0 h1 i k)) (layerE d Pi₀) γ K
      (fun t => Real.exp (t / (K - 1))) (fun _ => 0) where
  isProbabilityMeasure := inferInstance
  stationary := isStationaryLaw_dirac (translateCoeff_layerCoeff h0 h1 i k)
  unitRange := isUnitRangeLaw_dirac _
  coarse :=
    { E₀_isSymm := isSymmetric_layerE _
      E₀_posDef := blockPosDef_layerE (inv_pos.1 h0)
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
        intro b
        dsimp only
        have hside : (0 : ℝ) < 3 ^ (m - (n : ℤ)) := by positivity
        rw [h3, blockForm_responseMatrix _ _ hside]
        have h4 : (1 : ℝ) ≤ ((3 : ℝ) ^ n) ^ γ :=
          Real.one_le_rpow (one_le_pow₀ (by norm_num)) hγ
        have h5 : blockForm (blockScale (((3 : ℝ) ^ n) ^ γ) (layerE d Pi₀)) b =
            ((3 : ℝ) ^ n) ^ γ * blockForm (layerE d Pi₀) b := by
          simp [blockForm, blockScale, blockVecDot, blockMatVecMul, vecDot_eq_dotProduct,
            matVecMul_eq_mulVec, Matrix.smul_mulVec, mul_add]
        rw [h5, blockForm_layerE]
        refine (responseForm_le_layerE h0 h1 i k _ hside b).trans (le_mul_of_one_le_left ?_ h4)
        exact add_nonneg (vecNormSq_nonneg _)
          (mul_nonneg (inv_pos.1 h0).le (vecNormSq_nonneg _)) }

end HDHC.LowerBound
