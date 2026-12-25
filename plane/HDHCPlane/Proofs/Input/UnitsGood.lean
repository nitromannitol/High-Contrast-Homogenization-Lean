import HDHC.Proofs.Foundation.Closing
import HDHC.Proofs.Foundation.CellWeightOrigin
import HDHC.Proofs.Foundation.CellWeightLocal
import HDHC.Proofs.Foundation.ContrastOrder
import HDHCPlane.Statements.Input.UnitsGood

/-!
# The first good cubes

Target `HDHC.Plane.UnitsGood.Stmt`, node S8 (ii). The unit cells: the bound (2.1),
`HDHC.NormalizedBoundAE.proof`, and the bound of the weight by `3 max(1, 𝓢)`,
`HDHC.CellWeightOrigin.proof`. The large cubes: (P3) for the field `τ_n 𝐚`, and the value of `E₀` at
the loads of the new units (the squared triangle inequality, copied from
`HDHC/Proofs/Foundation/NormalizedBound.lean:56`, where it is private).
-/

open MeasureTheory Matrix

namespace HDHC.Plane

/-- `t E₀[(p, t⁻¹ q + H₀ p)] ≤ √(4 Π) (|p|² + |q|²)` in the units of Section 2. -/
theorem P4.blockForm_units_le {d : ℕ} [NeZero d] {E₀ : BlockMat d} (hs : IsSymmetricBlockMat E₀)
    (hp : BlockPosDef E₀) {H₀ : Mat d} (hH : IsReferenceMinimizer E₀ H₀)
    (ht : 0 < balanceFactor E₀) (p q : Vec d) :
    balanceFactor E₀ *
        blockForm E₀ (p, (balanceFactor E₀)⁻¹ • q + matVecMul H₀ p) ≤
      √(4 * referenceContrast E₀) * (vecNormSq p + vecNormSq q) := by
  set t := balanceFactor E₀ with htd
  have hN := posDef_lowerRight hs hp
  have hdet : IsUnit E₀.lowerRight.det := hN.det_pos.ne'.isUnit
  have key : blockForm E₀ (p, t⁻¹ • q + matVecMul H₀ p) ≤
      2 * vecDot p (matVecMul (skewShift E₀ H₀) p) +
        2 * (t⁻¹ ^ 2 * vecDot q (matVecMul E₀.lowerRight q)) := by
    have hB := (posDef_schurB hs hp).posSemidef.dotProduct_mulVec_nonneg p
    have hP := hN.posSemidef.dotProduct_mulVec_nonneg
      (t⁻¹ • q - (H₀ *ᵥ p - schurM E₀ *ᵥ p))
    have hsh : vecDot p (matVecMul (skewShift E₀ H₀) p) = vecDot p (matVecMul (schurB E₀) p) +
        vecDot (H₀ *ᵥ p - schurM E₀ *ᵥ p)
          (matVecMul E₀.lowerRight (H₀ *ᵥ p - schurM E₀ *ᵥ p)) := by
      have e : (H₀ *ᵥ p - schurM E₀ *ᵥ p) = -((schurM E₀ - H₀) *ᵥ p) := by
        rw [Matrix.sub_mulVec]; abel
      rw [e]
      simp only [skewShift, vecDot_eq_dotProduct, matVecMul_eq_mulVec, Matrix.add_mulVec,
        dotProduct_add, Matrix.mulVec_neg, neg_dotProduct_neg, ← Matrix.mulVec_mulVec]
      rw [vecDot_mulVec_left]
    rw [blockForm_eq_schur hs hdet, hsh]
    have e2 : t⁻¹ • q + matVecMul H₀ p - matVecMul (schurM E₀) p =
        t⁻¹ • q + (H₀ *ᵥ p - schurM E₀ *ᵥ p) := by
      simp only [matVecMul_eq_mulVec]; abel
    rw [e2]
    set w := H₀ *ᵥ p - schurM E₀ *ᵥ p
    simp only [star_trivial, vecDot_eq_dotProduct, matVecMul_eq_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add, dotProduct_sub, add_dotProduct,
      sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hB hP ⊢
    nlinarith
  have hL := (opNorm_le_iff (posSemidef_skewShift hs hp H₀) (opNorm_nonneg _)).1 le_rfl p
  have hn := (opNorm_le_iff hN.posSemidef (opNorm_nonneg _)).1 le_rfl q
  rw [hH.2] at hL
  have hLp : 0 ≤ referenceLambda E₀ := referenceLambda_nonneg E₀
  set Λ := referenceLambda E₀ with hΛ
  set n := opNorm E₀.lowerRight with hnn
  have ht2 : t = √(n / Λ) := rfl
  have hq : 0 < n / Λ := Real.sqrt_pos.1 ht
  have hΛ0 : 0 < Λ := lt_of_le_of_ne hLp fun h0 => by rw [← h0] at hq; simp at hq
  have hsq : t ^ 2 = n / Λ := by rw [ht2]; exact Real.sq_sqrt hq.le
  have hD : √(4 * referenceContrast E₀) = 2 * (t * Λ) := by
    rw [show 4 * referenceContrast E₀ = (2 * (t * Λ)) ^ 2 by
      rw [mul_pow, mul_pow, hsq, referenceContrast, ← hΛ, ← hnn]; field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have hD2 : t * t⁻¹ ^ 2 * n = t * Λ := by
    have : n = t ^ 2 * Λ := by rw [hsq]; field_simp
    rw [this]; field_simp
  rw [hD]
  calc _ ≤ t * (2 * (Λ * vecNormSq p) + 2 * (t⁻¹ ^ 2 * (n * vecNormSq q))) := by
        refine mul_le_mul_of_nonneg_left (key.trans ?_) ht.le
        gcongr
    _ = 2 * (t * Λ) * vecNormSq p + 2 * (t * t⁻¹ ^ 2 * n) * vecNormSq q := by ring
    _ = _ := by rw [hD2]; ring

/-- `√(4 Π) = 2 √Π`. -/
theorem P4.sqrt_four_mul (x : ℝ) : √(4 * x) = 2 * √x := by
  rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The cube `n + Q_{3^i}` is good if (P3) for the field `τ_n 𝐚` starts below `3^i`. -/
private theorem isGood_latticeCube {E₀ : BlockMat 2} {γ Pi : ℝ} (hs : IsSymmetricBlockMat E₀)
    (hp : BlockPosDef E₀) {H₀ : Mat 2} (hH : IsReferenceMinimizer E₀ H₀)
    (ht : 0 < balanceFactor E₀) (hPi : referenceContrast E₀ = Pi) (h1 : 1 ≤ Pi)
    (n : Fin 2 → ℤ) (i : ℤ) (a : CoeffSpace 2)
    (ha : ∀ Q : Cube 2, IsTriadicDescendant (centeredCube 2 ((3 : ℝ) ^ i)) Q →
      BlockMatLoewnerLE (responseMatrix Q.toSet (translateCoeff n a).field)
        (blockScale (((3 : ℝ) ^ i / Q.side) ^ γ) E₀)) :
    IsGood γ (2 * √Pi) (latticeCube n i) (rescaleCoeff (balanceFactor E₀) ht H₀ hH.1 a) := by
  have h2 : 1 ≤ √Pi := Real.one_le_sqrt.2 h1
  refine ⟨⟨i, rfl⟩, by linarith, fun Q' hQ' b => ?_⟩
  have h3 : (0 : ℝ) < (3 : ℝ) ^ i := by positivity
  have hsideQ' : 0 < Q'.side := hQ'.side_pos h3
  -- the descendant of `Q_{3^i}` of which `Q'` is the translate
  set Q : Cube 2 := Q'.affineImage (-intVec n) 1 with hQdef
  have hQ : IsTriadicDescendant (centeredCube 2 ((3 : ℝ) ^ i)) Q := by
    have h := hQ'.affineImage (-intVec n) 1
    have e : (latticeCube n i).affineImage (-intVec n) 1 = centeredCube 2 ((3 : ℝ) ^ i) := by
      simp [latticeCube, Cube.affineImage, centeredCube]
    rwa [e] at h
  have hside : Q.side = Q'.side := one_mul _
  have hQpos : 0 < Q.side := hside ▸ hsideQ'
  have hback : Q.affineImage (intVec n) 1 = Q' := by
    simp [hQdef, Cube.affineImage]
  have hA : responseMatrix Q.toSet (translateCoeff n a).field =
      responseMatrix Q'.toSet a.field := by
    rw [responseMatrix_translateCoeff, hback]
  obtain ⟨p, q⟩ := b
  have h4 := ha Q hQ (p, (balanceFactor E₀)⁻¹ • q + matVecMul H₀ p)
  rw [hA, F4.blockForm_blockScale, hside] at h4
  rw [blockForm_responseMatrix _ Q' hsideQ', ResponseRescaling.proof,
    ← blockForm_responseMatrix a Q' hsideQ']
  have h5 := P4.blockForm_units_le hs hp hH ht p q
  rw [hPi, P4.sqrt_four_mul] at h5
  refine (mul_le_mul_of_nonneg_left h4 ht.le).trans ?_
  have h6 : 0 ≤ ((3 : ℝ) ^ i / Q'.side) ^ γ := Real.rpow_nonneg (div_nonneg h3.le hsideQ'.le) _
  refine (le_of_eq (mul_left_comm _ _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_left h5 h6).trans_eq ?_
  change _ = 2 * √Pi * ((3 : ℝ) ^ i / Q'.side) ^ γ * _
  ring

/-- Almost surely the weight of every unit cell `n + Q_1` is at most `3 max(1, 𝓢(τ_n 𝐚))`. -/
theorem P4.ae_cellWeight_le {P : Measure (CoeffSpace 2)} {E₀ : BlockMat 2} {γ K : ℝ}
    {Ψ : ℝ → ℝ} {S : CoeffSpace 2 → ℝ} (h : SatisfiesP123 P E₀ γ K Ψ S) :
    ∀ᵐ a ∂P, ∀ n : Fin 2 → ℤ,
      (cellWeight E₀ γ (unitCell n) a).toReal ≤ 3 * max 1 (S (translateCoeff n a)) := by
  refine ae_all_iff.2 fun n => ?_
  have hmp : MeasurePreserving (translateCoeff n) P P :=
    ⟨measurable_translateCoeff n, h.stationary n⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae
    (CellWeightOrigin.proof 2 P E₀ γ K Ψ S h.coarse)] with a ha
  have h1 : 1 ≤ 3 * max 1 (S (translateCoeff n a)) := by
    linarith [le_max_left (1 : ℝ) (S (translateCoeff n a))]
  have h2 : (3 * max 1 (S (translateCoeff n a))) ^ γ ≤ 3 * max 1 (S (translateCoeff n a)) := by
    conv_rhs => rw [← Real.rpow_one (3 * max 1 (S (translateCoeff n a)))]
    exact Real.rpow_le_rpow_of_exponent_le h1 h.coarse.γ_lt_one.le
  rw [F2.cellWeight_unitCell E₀ γ n]
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) (ha.trans (ENNReal.ofReal_le_ofReal h2))

theorem UnitsGood.proof : UnitsGood.Stmt := by
  intro P E₀ γ K Ψ S h H₀ hH₀ ht
  have hprob := h.isProbabilityMeasure
  have hPi : 1 ≤ referenceContrast E₀ :=
    ReferenceContrastGeOne.proof 2 P E₀ γ K Ψ S hprob h.coarse
  have hbound : ∀ᵐ a ∂P, ∀ n : Fin 2 → ℤ, ∀ m : ℤ, S (translateCoeff n a) ≤ (3 : ℝ) ^ m →
      ∀ Q : Cube 2, IsTriadicDescendant (centeredCube 2 ((3 : ℝ) ^ m)) Q →
        BlockMatLoewnerLE (responseMatrix Q.toSet (translateCoeff n a).field)
          (blockScale (((3 : ℝ) ^ m / Q.side) ^ γ) E₀) := by
    refine ae_all_iff.2 fun n => ?_
    have hmp : MeasurePreserving (translateCoeff n) P P :=
      ⟨measurable_translateCoeff n, h.stationary n⟩
    exact hmp.quasiMeasurePreserving.ae h.coarse.bound
  filter_upwards [NormalizedBoundAE.proof 2 P E₀ γ K Ψ S H₀ h hH₀ ht, P4.ae_cellWeight_le h,
    hbound] with a h1 h2 h3 n
  refine ⟨fun i hi => isGood_latticeCube h.coarse.E₀_isSymm h.coarse.E₀_posDef hH₀ ht rfl hPi
    n i a (h3 n i hi), ?_⟩
  have h4 : 1 ≤ √(referenceContrast E₀) := Real.one_le_sqrt.2 hPi
  have h5 : 1 ≤ max 1 (S (translateCoeff n a)) := le_max_left _ _
  refine ⟨⟨0, (zpow_zero _).symm⟩, ?_, fun Q' hQ' b => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  · have hs : 0 < Q'.side := hQ'.side_pos (by simp [unitCell])
    refine ((h1 n).2.2.1 Q' hQ' b).trans ?_
    have h6 : (unitCell n).side / Q'.side = Q'.side⁻¹ := one_div _
    rw [h6, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, P4.sqrt_four_mul]
    have h7 : 0 ≤ vecNormSq b.1 + vecNormSq b.2 :=
      add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
    gcongr
    exact h2 n

end HDHC.Plane
