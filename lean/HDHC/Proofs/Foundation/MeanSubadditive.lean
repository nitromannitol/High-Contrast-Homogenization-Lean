module

public import HDHC.Statements.Foundation.MeanSubadditive
public import HDHC.Statements.Foundation.ResponseMeasurable
public import HDHC.Proofs.Foundation.ResponseCells

/-!
# Proof of `MeanSubadditive.Stmt` from `ResponseMeasurable.Stmt`

`A(Q_L)` is at most the average of `A(C_z)` over the unit cells, and by stationarity each `A(C_z)`
has the law of `A(Q_1)`.
-/

public section

open MeasureTheory

namespace HDHC

variable {d : ℕ}

/-- `b · E b` as a double sum over the coordinates of `ℝ^{2d}`. -/
theorem MeanSubadditive.blockForm_eq_sum (E : BlockMat d) (b : BlockVec d) : blockForm E b =
    ∑ i, ∑ j, Sum.elim b.1 b.2 i * blockMatEntry E i j * Sum.elim b.1 b.2 j := by
  simp only [blockForm, blockVecDot, blockMatVecMul, vecDot, matVecMul, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, blockMatEntry, Pi.add_apply, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib, mul_assoc]
  exact add_add_add_comm _ _ _ _

/-- The expectation passes through the quadratic form of a matrix with integrable entries. -/
theorem MeanSubadditive.integral_blockForm {α : Type*} [MeasurableSpace α] {P : Measure α}
    {A : α → BlockMat d} (h : ∀ i j, Integrable (fun a => blockMatEntry (A a) i j) P)
    (b : BlockVec d) :
    Integrable (fun a => blockForm (A a) b) P ∧
      ∫ a, blockForm (A a) b ∂P =
        blockForm (blockMatOf fun i j => ∫ a, blockMatEntry (A a) i j ∂P) b := by
  have hsum := fun E : BlockMat d => MeanSubadditive.blockForm_eq_sum E b
  have hij : ∀ i j, Integrable (fun a =>
      Sum.elim b.1 b.2 i * blockMatEntry (A a) i j * Sum.elim b.1 b.2 j) P :=
    fun i j => ((h i j).const_mul _).mul_const _
  refine ⟨?_, ?_⟩
  · simp only [hsum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j
  · simp only [hsum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hij i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, integral_const_mul]
    cases i <;> cases j <;> rfl

/-- If `A(Q)[b]` is integrable for every load `b`, then so is every entry of `A(Q)`. -/
theorem MeanSubadditive.integrable_entry {P : Measure (CoeffSpace d)} {U : Set (Vec d)}
    (h : ∀ b, Integrable (fun a : CoeffSpace d => responseForm U a.field b) P)
    (i j : BlockCoord d) :
    Integrable (fun a : CoeffSpace d => blockMatEntry (responseMatrix U a.field) i j) P := by
  have he : ∀ a : CoeffField d, blockMatEntry (responseMatrix U a) i j =
      if i = j then responseForm U a (blockBasis i)
      else (responseForm U a (blockBasis i + blockBasis j) - responseForm U a (blockBasis i) -
        responseForm U a (blockBasis j)) / 2 := by
    intro a
    cases i <;> cases j <;> rfl
  simp only [he]
  split_ifs
  · exact h _
  · exact (((h _).sub (h _)).sub (h _)).div_const 2

theorem MeanSubadditive.responseForm_nonneg (a : CoeffSpace d) (Q : Cube d) (hQ : 0 < Q.side)
    (b : BlockVec d) : 0 ≤ responseForm Q.toSet a.field b := by
  rw [← blockForm_responseMatrix a Q hQ]
  by_cases hb : b = 0
  · simp [hb, blockForm, blockVecDot, vecDot]
  · exact (blockPosDef_responseMatrix a Q hQ b hb).le

/-- The form of `𝔼 A(Q)` is the expectation of `A(Q)[b]`. -/
theorem MeanSubadditive.blockForm_meanResponse {P : Measure (CoeffSpace d)} (Q : Cube d)
    (hQ : 0 < Q.side)
    (h : ∀ i j, Integrable (fun a : CoeffSpace d =>
      blockMatEntry (responseMatrix Q.toSet a.field) i j) P) (b : BlockVec d) :
    blockForm (meanResponse P Q.toSet) b = ∫ a, responseForm Q.toSet a.field b ∂P := by
  simp only [← blockForm_responseMatrix _ Q hQ]
  exact (MeanSubadditive.integral_blockForm h b).2.symm

/-- `𝔼 A(Q)` is finite, symmetric and positive definite once every `A(Q)[b]` is integrable. -/
theorem MeanSubadditive.hasFiniteResponse {P : Measure (CoeffSpace d)} [IsProbabilityMeasure P]
    (Q : Cube d) (hQ : 0 < Q.side)
    (h : ∀ b, Integrable (fun a : CoeffSpace d => responseForm Q.toSet a.field b) P) :
    HasFiniteResponse P Q.toSet := by
  have hentry := MeanSubadditive.integrable_entry h
  refine ⟨hentry, fun i j => ?_, fun b hb => ?_⟩
  · have he : ∀ i j, blockMatEntry (meanResponse P Q.toSet) i j =
        ∫ a, blockMatEntry (responseMatrix Q.toSet a.field) i j ∂P := by
      intro i j
      cases i <;> cases j <;> rfl
    rw [he, he]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a =>
      isSymmetricBlockMat_responseMatrix a Q hQ i j)
  · have hpos : ∀ a : CoeffSpace d, 0 < responseForm Q.toSet a.field b := fun a => by
      rw [← blockForm_responseMatrix a Q hQ]
      exact blockPosDef_responseMatrix a Q hQ b hb
    rw [MeanSubadditive.blockForm_meanResponse Q hQ hentry,
      integral_pos_iff_support_of_nonneg (fun a => (hpos a).le) (h b),
      Function.support_eq_univ fun a => (hpos a).ne', measure_univ]
    exact one_pos

theorem MeanSubadditive.proof_of (h : ResponseMeasurable.Stmt) : MeanSubadditive.Stmt := by
  intro d _ P _ hstat h1 L hL
  obtain ⟨l, rfl⟩ := hL
  set Q₁ : Cube d := centeredCube d 1 with hQ₁
  set QL : Cube d := centeredCube d ((2 * l + 1 : ℕ) : ℝ) with hQL
  have hs₁ : 0 < Q₁.side := one_pos
  have hsL : 0 < QL.side := by change (0 : ℝ) < ((2 * l + 1 : ℕ) : ℝ); positivity
  set S : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(l : ℤ)) l with hS
  set c : ℝ := (((2 * l + 1 : ℕ) : ℝ) ^ d)⁻¹ with hc
  have hcard : c * S.card = 1 := by
    have h2 : ((l : ℤ) + 1 - -(l : ℤ)).toNat = 2 * l + 1 := by omega
    have h3 : S.card = (2 * l + 1) ^ d := by
      rw [hS, Fintype.card_piFinset]
      simp only [Int.card_Icc, h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hc, h3, Nat.cast_pow]
    exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)))
  have hform : ∀ (Q : Cube d), 0 < Q.side → ∀ (a : CoeffSpace d) (b : BlockVec d),
      responseForm Q.toSet a.field b = blockForm (responseMatrix Q.toSet a.field) b :=
    fun Q hQ a b => (blockForm_responseMatrix a Q hQ b).symm
  have hint₁ : ∀ b, Integrable (fun a : CoeffSpace d => responseForm Q₁.toSet a.field b) P := by
    intro b
    simp only [hform Q₁ hs₁]
    exact (MeanSubadditive.integral_blockForm h1.integrable b).1
  -- the cells have the law of the first one
  have hcell : ∀ (b : BlockVec d) (z : Fin d → ℤ),
      Integrable (fun a : CoeffSpace d => responseForm (unitCell z).toSet a.field b) P ∧
        ∫ a, responseForm (unitCell z).toSet a.field b ∂P =
          ∫ a, responseForm Q₁.toSet a.field b ∂P := by
    intro b z
    have hQz : Q₁.affineImage (intVec z) 1 = unitCell z := by
      ext <;> simp [hQ₁, Cube.affineImage, unitCell, centeredCube]
    have he : (fun a : CoeffSpace d => responseForm (unitCell z).toSet a.field b) =
        fun a => responseForm Q₁.toSet (translateCoeff z a).field b := by
      funext a
      rw [responseForm_translateCoeff, hQz]
    have hg : Integrable (fun a : CoeffSpace d => responseForm Q₁.toSet a.field b)
        (Measure.map (translateCoeff z) P) := by
      rw [hstat z]
      exact hint₁ b
    rw [he]
    refine ⟨hg.comp_measurable (measurable_translateCoeff z), ?_⟩
    rw [← integral_map (measurable_translateCoeff z).aemeasurable hg.aestronglyMeasurable,
      hstat z]
  have hdom : ∀ (b : BlockVec d), Integrable (fun a : CoeffSpace d =>
      c * ∑ z ∈ S, responseForm (unitCell z).toSet a.field b) P :=
    fun b => (integrable_finsetSum S fun z _ => (hcell b z).1).const_mul c
  have hle : ∀ (a : CoeffSpace d) (b : BlockVec d), responseForm QL.toSet a.field b ≤
      c * ∑ z ∈ S, responseForm (unitCell z).toSet a.field b :=
    fun a b => ResponseCells.proof d a l b
  have hintL : ∀ b, Integrable (fun a : CoeffSpace d => responseForm QL.toSet a.field b) P := by
    intro b
    have hm : Measurable fun a : CoeffSpace d => responseForm QL.toSet a.field b := by
      have he : ∀ i j, Measurable fun a : CoeffSpace d =>
          blockMatEntry (responseMatrix QL.toSet a.field) i j :=
        fun i j => (h d QL hsL i j).mono (coeffSigma_le _) le_rfl
      simp only [hform QL hsL, MeanSubadditive.blockForm_eq_sum]
      exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
        ((he i j).const_mul _).mul_const _
    refine (hdom b).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (MeanSubadditive.responseForm_nonneg a QL hsL b)]
    exact hle a b
  have hfin := MeanSubadditive.hasFiniteResponse QL hsL hintL
  refine ⟨hfin, fun b => ?_⟩
  rw [MeanSubadditive.blockForm_meanResponse QL hsL hfin.integrable,
    MeanSubadditive.blockForm_meanResponse Q₁ hs₁ h1.integrable]
  refine (integral_mono (hintL b) (hdom b) fun a => hle a b).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum S fun z _ => (hcell b z).1,
    Finset.sum_congr rfl fun z _ => (hcell b z).2, Finset.sum_const, nsmul_eq_mul,
    ← mul_assoc, hcard, one_mul]

end HDHC
