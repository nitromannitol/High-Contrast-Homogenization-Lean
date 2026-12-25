import HDHC.Proofs.Foundation.ContrastMinimizers
import HDHC.Proofs.Foundation.RescaledLaw
import HDHC.Proofs.Foundation.ResponseCells
import HDHCPlane.Proofs.Input.UnitsGood
import HDHCPlane.Statements.Input.MeanBound

/-!
# The bound of `𝔼 A(Q_L)`

Target `HDHC.Plane.MeanBound.Stmt`, node S8 (iv). `A(Q_L)` is at most the average of `A` over the
unit cells (`HDHC.ResponseCells.proof`), each of which is at most `2 √Π` times the weight, and the
weight has the moments of `HDHC.ScaleMoments`. The contrast of a form that is at most `c` is at most
`c²`.
-/

open MeasureTheory Matrix
open scoped MatrixOrder

namespace HDHC.Plane

/-- `Θ(F) ≤ c²` if `F ≤ c I`. -/
theorem P4.blockContrast_le_sq {d : ℕ} [NeZero d] {F : BlockMat d} (hs : IsSymmetricBlockMat F)
    (hp : BlockPosDef F) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ b : BlockVec d, blockForm F b ≤ c * (vecNormSq b.1 + vecNormSq b.2)) :
    blockContrast F ≤ c ^ 2 := by
  have hD := posDef_lowerRight hs hp
  have h0 : IsSkewMat (0 : Mat d) := F4.isSkewMat_zero
  set R := psdSqrt F.lowerRight with hR
  have hRp : R.PosSemidef := psdSqrt_posSemidef _
  have hRR : R * R = F.lowerRight := psdSqrt_mul_self hD.posSemidef
  have hRT : Rᵀ = R := by
    have := hRp.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hshift : skewShift F 0 = F.upperLeft := by
    simp only [skewShift, schurB, sub_zero, sub_add_cancel]
  have hU : (skewShift F 0).PosSemidef := posSemidef_skewShift hs hp 0
  have hUle : ∀ y : Vec d, vecDot y (matVecMul F.upperLeft y) ≤ c * vecNormSq y := by
    intro y
    have h1 := h (y, 0)
    have e : blockForm F (y, 0) = vecDot y (matVecMul F.upperLeft y) := by
      simp [blockForm, blockVecDot, blockMatVecMul, vecDot_eq_dotProduct, matVecMul_eq_mulVec]
    have e0 : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
    rw [e] at h1
    simpa only [e0, add_zero] using h1
  have hDle : ∀ y : Vec d, vecDot y (matVecMul F.lowerRight y) ≤ c * vecNormSq y := by
    intro y
    have h1 := h (0, y)
    have e0 : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
    rw [F4.blockForm_zero_left] at h1
    simpa only [e0, zero_add] using h1
  have hM : (R * skewShift F 0 * R).PosSemidef := by
    have h1 := hU.conjTranspose_mul_mul_same R
    rwa [conjTranspose_eq_transpose_of_trivial, hRT] at h1
  have hle : opNorm (R * skewShift F 0 * R) ≤ c ^ 2 := by
    refine (opNorm_le_iff hM (sq_nonneg c)).2 fun x => ?_
    have hmove : ∀ y : Vec d, x ⬝ᵥ (R *ᵥ y) = (R *ᵥ x) ⬝ᵥ y := fun y => by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hRT]
    have e1 : vecDot x (matVecMul (R * skewShift F 0 * R) x) =
        vecDot (matVecMul R x) (matVecMul F.upperLeft (matVecMul R x)) := by
      simp only [hshift, vecDot_eq_dotProduct, matVecMul_eq_mulVec, ← Matrix.mulVec_mulVec,
        hmove]
    have e2 : vecNormSq (matVecMul R x) = vecDot x (matVecMul F.lowerRight x) := by
      simp only [vecNormSq, vecDot_eq_dotProduct, matVecMul_eq_mulVec, ← hRR,
        ← Matrix.mulVec_mulVec, hmove]
    rw [e1]
    refine (hUle _).trans ?_
    rw [e2, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hDle x) hc
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨0, h0, rfl⟩) hle
  rintro t ⟨H, -, rfl⟩
  exact norm_nonneg _

/-- The bound of `𝔼 A(Q_L; 𝐚ⁿ)`, with the moment `B` of `3 max(1, 𝓢)`. -/
private theorem mean_le {P : Measure (CoeffSpace 2)} {E₀ : BlockMat 2} {γ K B : ℝ}
    {Ψ : ℝ → ℝ} {S : CoeffSpace 2 → ℝ} (h : SatisfiesP123 P E₀ γ K Ψ S)
    (hB : ∀ z : Fin 2 → ℤ, Integrable (fun a => 3 * max 1 (S (translateCoeff z a))) P ∧
      ∫ a, 3 * max 1 (S (translateCoeff z a)) ∂P ≤ B)
    (l : ℕ) (H₀ : Mat 2) (hH₀ : IsReferenceMinimizer E₀ H₀) (ht : 0 < balanceFactor E₀)
    (b : BlockVec 2) :
    blockForm (meanResponse (P.map (rescaleCoeff (balanceFactor E₀) ht H₀ hH₀.1))
      (centeredCube 2 ((2 * l + 1 : ℕ) : ℝ)).toSet) b ≤
        2 * B * √(referenceContrast E₀) * (vecNormSq b.1 + vecNormSq b.2) := by
  have hprob := h.isProbabilityMeasure
  set L : ℕ := 2 * l + 1 with hL
  set Q := centeredCube 2 (L : ℝ) with hQdef
  have hQ : 0 < Q.side := Nat.cast_pos.2 (by omega : 0 < L)
  set f := rescaleCoeff (balanceFactor E₀) ht H₀ hH₀.1 with hf
  have hRL := RescaledLaw.proof 2 (balanceFactor E₀) ht H₀ hH₀.1
  have hfm : Measurable f := hRL.1 Set.univ
  have hfin : HasFiniteResponse (P.map f) Q.toSet :=
    (hRL.2.2 P hprob).2.2.1 Q hQ
      (FiniteResponse.proof 2 P E₀ γ K Ψ S h L ⟨l, rfl⟩)
  have hint : Integrable (fun a => responseForm Q.toSet a.field b) (P.map f) := by
    refine (MeanSubadditive.integral_blockForm hfin.integrable b).1.congr
      (Filter.Eventually.of_forall fun a => ?_)
    exact blockForm_responseMatrix a Q hQ b
  rw [MeanSubadditive.blockForm_meanResponse Q hQ hfin.integrable b,
    integral_map hfm.aemeasurable hint.aestronglyMeasurable]
  have hint' : Integrable (fun a => responseForm Q.toSet (f a).field b) P :=
    hint.comp_measurable hfm
  set I : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(l : ℤ)) l
    with hI
  set N : ℝ := vecNormSq b.1 + vecNormSq b.2 with hN
  have hN0 : 0 ≤ N := add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
  set c : ℝ := 2 * √(referenceContrast E₀) * N with hc
  have hc0 : 0 ≤ c := by positivity
  have hae : ∀ᵐ a ∂P, responseForm Q.toSet (f a).field b ≤
      ((L : ℝ) ^ 2)⁻¹ * ∑ z ∈ I, c * (3 * max 1 (S (translateCoeff z a))) := by
    filter_upwards [NormalizedBoundAE.proof 2 P E₀ γ K Ψ S H₀ h hH₀ ht, P4.ae_cellWeight_le h]
      with a h1 h2
    refine (ResponseCells.proof 2 (f a) l b).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
    have hz : 0 < (unitCell z : Cube 2).side := one_pos
    have h3 := (h1 z).2.2.1 (unitCell z) .refl b
    rw [blockForm_responseMatrix _ _ hz, P4.sqrt_four_mul] at h3
    have h4 : (unitCell z : Cube 2).side ^ (-γ) = 1 := Real.one_rpow _
    rw [h4, mul_one] at h3
    refine h3.trans ?_
    rw [hc, mul_right_comm _ N]
    refine mul_le_mul_of_nonneg_right ?_ hN0
    exact mul_le_mul_of_nonneg_left (h2 z) (by positivity)
  have hsum : Integrable
      (fun a => ((L : ℝ) ^ 2)⁻¹ * ∑ z ∈ I, c * (3 * max 1 (S (translateCoeff z a)))) P :=
    (integrable_finsetSum _ fun z _ => (hB z).1.const_mul c).const_mul _
  refine (integral_mono_ae hint' hsum hae).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun z _ => (hB z).1.const_mul c]
  have hcard : (I.card : ℝ) = (L : ℝ) ^ 2 := by
    have h1 : (Finset.Icc (-(l : ℤ)) l).card = L := by
      rw [Int.card_Icc]
      omega
    rw [hI, Fintype.card_piFinset, Finset.prod_const, h1, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow]
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos hQ 2
  have hle : ∑ z ∈ I, ∫ a, c * (3 * max 1 (S (translateCoeff z a))) ∂P ≤
      (L : ℝ) ^ 2 * (c * B) := by
    rw [← hcard, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun z _ => ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hB z).2 hc0
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
  rw [inv_mul_cancel_left₀ hL2.ne', hc]
  ring

theorem MeanBound.proof : MeanBound.Stmt := by
  intro K hK
  obtain ⟨C₀, hC₀⟩ := ScaleMoments 1 one_pos
  set C₁ : ℝ := 2 * (2 * K) ^ C₀ with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨max 1 (max C₁ (C₁ ^ 2)), le_max_left _ _, fun γ P E₀ Ψ S h L hL => ?_⟩
  obtain ⟨l, rfl⟩ := hL
  have hprob := h.isProbabilityMeasure
  have hB : ∀ z : Fin 2 → ℤ, Integrable (fun a => 3 * max 1 (S (translateCoeff z a))) P ∧
      ∫ a, 3 * max 1 (S (translateCoeff z a)) ∂P ≤ (2 * K) ^ C₀ := by
    intro z
    have h1 := (hC₀ K hK 2 P E₀ γ Ψ S hprob h.coarse).2 h.stationary z
    simpa only [Real.rpow_one] using h1
  have hPi : 1 ≤ referenceContrast E₀ :=
    ReferenceContrastGeOne.proof 2 P E₀ γ K Ψ S hprob h.coarse
  have hmean := mean_le h hB l
  refine ⟨fun H₀ hH₀ ht b => ?_, ?_⟩
  · refine (hmean H₀ hH₀ ht b).trans ?_
    have h1 : 0 ≤ vecNormSq b.1 + vecNormSq b.2 :=
      add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  · obtain ⟨H₀, hH₀⟩ : ∃ H₀ : Mat 2, IsReferenceMinimizer E₀ H₀ :=
      F4.exists_referenceMinimizer h.coarse.E₀_isSymm h.coarse.E₀_posDef
    have ht : 0 < balanceFactor E₀ := by
      have h1 : 0 < referenceLambda E₀ * opNorm E₀.lowerRight := one_pos.trans_le hPi
      have h2 : 0 ≤ opNorm E₀.lowerRight := norm_nonneg _
      have h3 := pos_of_mul_pos_left h1 h2
      have h4 := pos_of_mul_pos_right h1 (referenceLambda_nonneg E₀)
      exact Real.sqrt_pos.2 (div_pos h4 h3)
    have hQ : 0 < (centeredCube 2 ((2 * l + 1 : ℕ) : ℝ)).side :=
      Nat.cast_pos.2 (by omega : 0 < 2 * l + 1)
    have hRL := RescaledLaw.proof 2 (balanceFactor E₀) ht H₀ hH₀.1
    have hfin := FiniteResponse.proof 2 P E₀ γ K Ψ S h (2 * l + 1) ⟨l, rfl⟩
    have hfin' := (hRL.2.2 P hprob).2.2.1 _ hQ hfin
    rw [← (hRL.2.2 P hprob).2.2.2 (2 * l + 1) (by omega) hfin, sampleContrast]
    refine (P4.blockContrast_le_sq hfin'.isSymm hfin'.posDef
      (c := C₁ * √(referenceContrast E₀)) (by positivity) fun b => ?_).trans ?_
    · exact hmean H₀ hH₀ ht b
    · rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hPi)]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (zero_le_one.trans hPi)

end HDHC.Plane
