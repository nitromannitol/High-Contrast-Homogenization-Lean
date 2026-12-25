module

public import HDHC.Bridge.Basic
public import HDHC.Defs.Foundation
public import Homogenization.Book.Ch02.Theorems.BlockCoarseMatrix
public import Homogenization.Book.Ch02.Theorems.DoubledMu
public import Homogenization.Internal.Ch02.Representatives

/-!
# The minimizing pair and the matrix `A(Q)`, from the library

Chapter 2 of the library (`Homogenization.Book.Ch02`) treats bounded open convex domains `U` and
coefficients that are elliptic almost everywhere in `U`, with any constants. A cube of any center
and positive side is such a domain, and a field of `CoeffSpace d` restricts to such a coefficient.
So the existence and uniqueness of the minimizing pair, its weak equations, `b · A(Q) b = A(Q)[b]`
and the positivity of `A(Q)` are theorems here.
-/

@[expose] public section

open MeasureTheory Homogenization.Book.Ch02

namespace HDHC

noncomputable section

variable {d : ℕ}

/-! ## Cubes as domains, fields as coefficients -/

theorem Cube.isOpen (Q : Cube d) : IsOpen Q.toSet := by
  rw [Cube.toSet_eq_pi]
  exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

theorem Cube.convex (Q : Cube d) : Convex ℝ Q.toSet := by
  rw [Cube.toSet_eq_pi]
  exact convex_pi fun _ _ => convex_Ioo _ _

theorem Cube.center_mem (Q : Cube d) (hQ : 0 < Q.side) : Q.center ∈ Q.toSet := fun i =>
  ⟨by linarith, by linarith⟩

/-- A cube of positive side as a domain of the library. -/
def Cube.domain (Q : Cube d) (hQ : 0 < Q.side) : Domain d where
  carrier := Q.toSet
  isDomain := ⟨Q.isOpen, Homogenization.Bornology.IsBounded.isBoundedDomain Q.isBounded, Q.convex⟩
  nonempty := ⟨Q.center, Q.center_mem hQ⟩

/-- The ellipticity constants of a field on a cube; they depend on the field and on the cube. -/
theorem CoeffSpace.exists_elliptic (a : CoeffSpace d) (Q : Cube d) :
    ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧
      ∀ᵐ x ∂volume.restrict Q.toSet, IsEllipticMatrix lam Lam (a.field x) := by
  obtain ⟨R, hR⟩ := Q.isBounded.subset_ball (0 : Vec d)
  obtain ⟨lam, Lam, h1, h2, h3⟩ := a.2 (max R 1) (lt_max_of_lt_right one_pos)
  refine ⟨lam, Lam, h1, h2, ?_⟩
  filter_upwards [ae_restrict_of_ae h3, ae_restrict_mem Q.measurableSet] with x hx hxQ
  exact hx (Metric.ball_subset_ball (le_max_left _ _) (hR hxQ))

/-- The restriction of a field to a domain on which it is elliptic, as a coefficient of the
library. -/
def CoeffSpace.coeffOn (a : CoeffSpace d) (U : Domain d) {lam Lam : ℝ} (hlam : 0 < lam)
    (hle : lam ≤ Lam)
    (h : ∀ᵐ x ∂volume.restrict U.carrier, IsEllipticMatrix lam Lam (a.field x)) : CoeffOn U where
  toCoeffField := a.field
  lam := lam
  Lam := Lam
  lam_pos := hlam
  lam_le_Lam := hle
  aeStronglyMeasurable := by
    intro i j
    have h1 : AEStronglyMeasurable (fun x => a.field x i j) (volume.restrict U.carrier) :=
      ((continuous_id.matrix_elem i j).comp_aestronglyMeasurable
        a.1.aestronglyMeasurable).restrict
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem U.measurableSet] with x hx
    rw [Homogenization.restrictCoeffField_apply_of_mem hx]
  aeElliptic := h

/-- The coefficient of the library given by a field on a cube. -/
theorem CoeffSpace.exists_coeffOn (a : CoeffSpace d) (Q : Cube d) (hQ : 0 < Q.side) :
    ∃ A : CoeffOn (Q.domain hQ), A.toCoeffField = a.field := by
  obtain ⟨lam, Lam, h1, h2, h3⟩ := a.exists_elliptic Q
  exact ⟨a.coeffOn (Q.domain hQ) h1 h2 h3, rfl⟩

/-! ## `A(Q)` as a matrix -/

theorem responseForm_eq_doubledMu {U : Domain d} (A : CoeffOn U) (b : BlockVec d) :
    responseForm U.carrier A.toCoeffField b = 2 * doubledMu U A b := by
  rw [responseForm_eq_two_mul_Mu, Homogenization.Internal.Ch02.BookCh02.book_doubledMu_eq_Mu]

/-- `A(U)` is the coarse block matrix of Chapter 2 of the library. -/
theorem responseMatrix_eq_book {U : Domain d} (A : CoeffOn U) :
    responseMatrix U.carrier A.toCoeffField = BlockMat.ofLib (coarseBlockMatrix U A) := by
  rw [responseMatrix_eq_lib, ← Homogenization.eq_coarseBlockMatrix_of_isCoarseBlockMatrix]
  refine ⟨isSymmetricBlockMat_coarseBlockMatrix U A, fun P => ?_⟩
  rw [← Homogenization.Internal.Ch02.BookCh02.book_doubledMu_eq_Mu]
  exact (doubledMuTheory U A).mu_quadratic P

/-- `b · A(Q) b = A(Q)[b]` for every load `b`. -/
theorem blockForm_responseMatrix (a : CoeffSpace d) (Q : Cube d) (hQ : 0 < Q.side)
    (b : BlockVec d) :
    blockForm (responseMatrix Q.toSet a.field) b = responseForm Q.toSet a.field b := by
  obtain ⟨A, hA⟩ := a.exists_coeffOn Q hQ
  rw [← hA]
  change blockForm (responseMatrix (Q.domain hQ).carrier A.toCoeffField) b =
    responseForm (Q.domain hQ).carrier A.toCoeffField b
  rw [responseMatrix_eq_book, responseForm_eq_doubledMu, (doubledMuTheory _ A).mu_quadratic,
    blockForm_ofLib]
  ring

theorem isSymmetricBlockMat_responseMatrix (a : CoeffSpace d) (Q : Cube d) (hQ : 0 < Q.side) :
    IsSymmetricBlockMat (responseMatrix Q.toSet a.field) := by
  obtain ⟨A, hA⟩ := a.exists_coeffOn Q hQ
  rw [← hA]
  change IsSymmetricBlockMat (responseMatrix (Q.domain hQ).carrier A.toCoeffField)
  rw [responseMatrix_eq_book, isSymmetricBlockMat_ofLib]
  exact isSymmetricBlockMat_coarseBlockMatrix _ A

theorem blockPosDef_responseMatrix (a : CoeffSpace d) (Q : Cube d) (hQ : 0 < Q.side) :
    BlockPosDef (responseMatrix Q.toSet a.field) := by
  obtain ⟨A, hA⟩ := a.exists_coeffOn Q hQ
  rw [← hA]
  change BlockPosDef (responseMatrix (Q.domain hQ).carrier A.toCoeffField)
  rw [responseMatrix_eq_book]
  exact (blockCoarseMatrixTheory _ A).block_matrix_posDef

theorem volumeAverage_congr_ae {U : Set (Vec d)} {f g : Vec d → ℝ}
    (h : f =ᵐ[volume.restrict U] g) : volumeAverage U f = volumeAverage U g := by
  rw [volumeAverage, volumeAverage, integral_congr_ae h]

/-- `A(U)[b]` depends only on the class of the field almost everywhere in `U`. -/
theorem responseForm_congr_ae {U : Set (Vec d)} {a a' : CoeffField d}
    (h : a =ᵐ[volume.restrict U] a') (b : BlockVec d) :
    responseForm U a b = responseForm U a' b := by
  have h' : ∀ X : Vec d → BlockVec d, volumeAverage U (fun x => pairEnergy (a x) (X x)) =
      volumeAverage U (fun x => pairEnergy (a' x) (X x)) := by
    intro X
    refine volumeAverage_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx]
  simp only [responseForm, competitorEnergies, h']

theorem responseMatrix_congr_ae {U : Set (Vec d)} {a a' : CoeffField d}
    (h : a =ᵐ[volume.restrict U] a') : responseMatrix U a = responseMatrix U a' := by
  simp only [responseMatrix, responseForm_congr_ae h]

/-! ## Integer translations -/

theorem Cube.translate_toSet (Q : Cube d) (z : Vec d) :
    (Q.affineImage z 1).toSet = Homogenization.translateSet z Q.toSet := by
  ext x
  rw [Homogenization.mem_translateSet_iff_sub_mem]
  simp only [Cube.toSet, Cube.affineImage, Set.mem_ofPred_eq, Pi.add_apply, Pi.sub_apply,
    one_smul, one_mul]
  exact forall_congr' fun i => and_congr ⟨fun h => by linarith, fun h => by linarith⟩
    ⟨fun h => by linarith, fun h => by linarith⟩

/-- `A(Q)` for the translated field `x ↦ 𝐚(x + z)` is `A(z + Q)` for `𝐚`. -/
theorem responseForm_translateCoeff (a : CoeffSpace d) (Q : Cube d) (z : Fin d → ℤ)
    (b : BlockVec d) : responseForm Q.toSet (translateCoeff z a).field b =
      responseForm (Q.affineImage (intVec z) 1).toSet a.field b := by
  rw [Cube.translate_toSet, responseForm_translateSet]
  exact responseForm_congr_ae (ae_restrict_of_ae (translateField_ae z a.1)) b

theorem responseMatrix_translateCoeff (a : CoeffSpace d) (Q : Cube d) (z : Fin d → ℤ) :
    responseMatrix Q.toSet (translateCoeff z a).field =
      responseMatrix (Q.affineImage (intVec z) 1).toSet a.field := by
  simp only [responseMatrix, responseForm_translateCoeff]

/-! ## The minimizing pair -/

/-- The bilinear form of the energy is that of the library's block matrix `𝓜`. -/
theorem pairBilin_eq (A : Mat d) (X Y : BlockVec d) :
    pairBilin A X Y = Homogenization.blockVecDot X
      (Homogenization.blockMatVecMul (Homogenization.blockMatrixOfCoeff A) Y) := by
  have hk : (Homogenization.skewPart A).transpose = -Homogenization.skewPart A := by
    ext i j
    simp only [Homogenization.skewPart, Matrix.transpose_apply, Matrix.neg_apply]
    ring
  simp only [pairBilin, vecDot_eq_dotProduct, matVecMul_eq_mulVec, symmPart_eq_lib,
    skewPart_eq_lib, Homogenization.blockVecDot, Homogenization.blockMatVecMul,
    Homogenization.blockMatrixOfCoeff, Homogenization.matTranspose, hk]
  simp only [← vecDot_eq_lib, ← matVecMul_eq_lib, vecDot_eq_dotProduct, matVecMul_eq_mulVec]
  have hK : ∀ v w : Vec d, (Homogenization.skewPart A).mulVec v ⬝ᵥ w =
      -(v ⬝ᵥ (Homogenization.skewPart A).mulVec w) := by
    intro v w
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hk,
      Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  simp only [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.neg_mul, neg_neg,
    ← Matrix.mulVec_mulVec, dotProduct_add, dotProduct_neg, sub_dotProduct, Matrix.mulVec_sub,
    dotProduct_sub, hK]
  ring

theorem memLp_const_add {U : Set (Vec d)} (hU : volume U ≠ ⊤) {F : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict U)) (p : Vec d) :
    MemLp (fun x => p + F x) 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by
    rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  exact (memLp_const p).add hF

theorem memLp_prodMk {U : Set (Vec d)} {F G : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U)) :
    MemLp (fun x => (F x, G x)) 2 (volume.restrict U) :=
  MemLp.of_fst_snd ⟨hF, hG⟩

/-- The bilinear form of the energy of two square integrable pairs is integrable. -/
theorem integrableOn_pairBilin (a : CoeffSpace d) (Q : Cube d) (hQ : 0 < Q.side)
    {X Y : Vec d → BlockVec d} (hX : MemLp X 2 (volume.restrict Q.toSet))
    (hY : MemLp Y 2 (volume.restrict Q.toSet)) :
    IntegrableOn (fun x => pairBilin (a.field x) (X x) (Y x)) Q.toSet := by
  obtain ⟨A, hA⟩ := a.exists_coeffOn Q hQ
  have h := Homogenization.blockPairingIntegrand_integrableOn_of_memBlockL2_of_isEllipticFieldOn
    (U := (Q.domain hQ).carrier) (X := ⟨fun x => (X x).1, fun x => (X x).2⟩)
    (Y := ⟨fun x => (Y x).1, fun x => (Y x).2⟩) hX hY
    (Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField_isEllipticFieldOn (Q.domain hQ) A)
  refine h.congr ?_
  filter_upwards [Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField_ae_eq (Q.domain hQ) A]
    with x hx
  rw [pairBilin_eq, ← hA, ← hx]
  rfl

/-- The infimum in (1.1) is attained by a pair `(p + ∇u, q + F)`. The pair is orthogonal, in the
bilinear form of the energy, to `(∇v, G)` for every `v ∈ H¹₀(Q)` and every solenoidal `G` with zero
normal trace. Every competitor with the same energy has the same gradient and the same current
almost everywhere in `Q`. -/
theorem exists_responseMinimizer (a : CoeffSpace d) (Q : Cube d) (hQ : 0 < Q.side)
    (b : BlockVec d) :
    ∃ (u : H10Function Q.toSet) (F : Vec d → Vec d), IsSolenoidalZeroNormalTrace Q.toSet F ∧
      volumeAverage Q.toSet (fun x => pairEnergy (a.field x) (b.1 + u.grad x, b.2 + F x)) =
        responseForm Q.toSet a.field b ∧
      (∀ (v : H10Function Q.toSet) (G : Vec d → Vec d), IsSolenoidalZeroNormalTrace Q.toSet G →
        IntegrableOn (fun x =>
          pairBilin (a.field x) (v.grad x, G x) (b.1 + u.grad x, b.2 + F x)) Q.toSet ∧
        ∫ x in Q.toSet,
          pairBilin (a.field x) (v.grad x, G x) (b.1 + u.grad x, b.2 + F x) = 0) ∧
      ∀ (v : H10Function Q.toSet) (G : Vec d → Vec d), IsSolenoidalZeroNormalTrace Q.toSet G →
        volumeAverage Q.toSet (fun x => pairEnergy (a.field x) (b.1 + v.grad x, b.2 + G x)) =
          responseForm Q.toSet a.field b →
        v.grad =ᵐ[volume.restrict Q.toSet] u.grad ∧ G =ᵐ[volume.restrict Q.toSet] F := by
  obtain ⟨A, hA⟩ := a.exists_coeffOn Q hQ
  have T := doubledMuTheory (Q.domain hQ) A
  -- the field of a competitor, its admissibility and its energy
  let S : H10Function Q.toSet → (Vec d → Vec d) → DoubledField d := fun u F =>
    ⟨fun x => b.1 + u.grad x, fun x => b.2 + F x⟩
  have hSadm : ∀ u F, IsSolenoidalZeroNormalTrace Q.toSet F →
      IsDoubledMuAdmissible (Q.domain hQ) b (S u F) := by
    intro u F hF
    obtain ⟨h1, h2⟩ := isSolenoidalZeroNormalTrace_iff.1 hF
    refine ⟨?_, ?_⟩
    · simp only [S, add_sub_cancel_left]
      exact ⟨u.toH1Function.memLp_grad, u.toLib, Filter.EventuallyEq.rfl⟩
    · simp only [S, add_sub_cancel_left]
      exact ⟨h1, h2⟩
  have hval : ∀ X : DoubledField d, volumeAverage Q.toSet
      (fun x => pairEnergy (a.field x) (X.potential x, X.flux x)) =
        2 * doubledMuValue (Q.domain hQ) A X := by
    intro X
    rw [← hA]
    refine Eq.trans ?_ (volumeAverage_two_mul Q.toSet
      (Homogenization.blockEnergyDensity A.toCoeffField ⟨X.potential, X.flux⟩))
    exact congrArg _ (funext fun x => pairEnergy_eq_two_mul _ ⟨X.potential, X.flux⟩ x)
  have hform : responseForm Q.toSet a.field b = 2 * doubledMu (Q.domain hQ) A b := by
    rw [← hA]
    exact responseForm_eq_doubledMu A b
  have hmin : ∀ X, IsDoubledMuMinimizer (Q.domain hQ) A b X ↔
      IsDoubledMuAdmissible (Q.domain hQ) b X ∧
        doubledMuValue (Q.domain hQ) A X = doubledMu (Q.domain hQ) A b := by
    intro X
    constructor
    · intro hX
      refine ⟨hX.1, le_antisymm (le_csInf ⟨_, X, hX.1, rfl⟩ ?_) ?_⟩
      · rintro _ ⟨Y, hY, rfl⟩
        exact hX.2 Y hY
      · refine csInf_le ⟨doubledMuValue (Q.domain hQ) A X, ?_⟩ ⟨X, hX.1, rfl⟩
        rintro _ ⟨Y, hY, rfl⟩
        exact hX.2 Y hY
    · rintro ⟨hX, hXe⟩
      obtain ⟨X₀, hX₀⟩ := T.minimizer_exists b
      refine ⟨hX, fun Y hY => ?_⟩
      rw [hXe]
      refine csInf_le ⟨doubledMuValue (Q.domain hQ) A X₀, ?_⟩ ⟨Y, hY, rfl⟩
      rintro _ ⟨Z, hZ, rfl⟩
      exact hX₀.2 Z hZ
  obtain ⟨X, hX⟩ := T.minimizer_exists b
  obtain ⟨⟨-, u', hu'⟩, hflux⟩ := hX.1
  let u : H10Function Q.toSet := H10Function.ofLib u'
  let F : Vec d → Vec d := fun x => X.flux x - b.2
  have hF : IsSolenoidalZeroNormalTrace Q.toSet F := isSolenoidalZeroNormalTrace_iff.2 hflux
  have hXu : X.potential =ᵐ[volume.restrict Q.toSet] (S u F).potential := by
    filter_upwards [hu'] with x hx
    change X.potential x = b.1 + u'.toH1Function.grad x
    rw [← hx, add_sub_cancel]
  have hXF : X.flux = (S u F).flux := by
    funext x
    exact (add_sub_cancel b.2 (X.flux x)).symm
  have hSmin : IsDoubledMuMinimizer (Q.domain hQ) A b (S u F) := by
    refine (hmin _).2 ⟨hSadm u F hF, ?_⟩
    rw [← ((hmin X).1 hX).2]
    have h2 : (2 : ℝ) * doubledMuValue (Q.domain hQ) A (S u F) =
        2 * doubledMuValue (Q.domain hQ) A X := by
      rw [← hval, ← hval]
      refine volumeAverage_congr_ae ?_
      filter_upwards [hXu] with x hx
      rw [hx, hXF]
    linarith
  refine ⟨u, F, hF, ?_, ?_, ?_⟩
  · rw [hform, ← ((hmin _).1 hSmin).2]
    exact hval (S u F)
  · intro v G hG
    refine ⟨integrableOn_pairBilin a Q hQ
      (memLp_prodMk v.toH1Function.memLp_grad hG.memL2)
      (memLp_prodMk (memLp_const_add Q.volume_ne_top u.toH1Function.memLp_grad b.1)
        (memLp_const_add Q.volume_ne_top hF.memL2 b.2)), ?_⟩
    have h := T.minimizer_first_variation b (S u F) hSmin ⟨v.grad, G⟩
      ⟨⟨v.toH1Function.memLp_grad, v.toLib, Filter.EventuallyEq.rfl⟩,
        isSolenoidalZeroNormalTrace_iff.1 hG⟩
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) h
    change pairBilin (a.field x) _ _ = _
    rw [pairBilin_eq, ← hA]
    rfl
  · intro v G hG hv
    have hvmin : IsDoubledMuMinimizer (Q.domain hQ) A b (S v G) := by
      refine (hmin _).2 ⟨hSadm v G hG, ?_⟩
      have h1 := hval (S v G)
      have h2 : volumeAverage Q.toSet
          (fun x => pairEnergy (a.field x) ((S v G).potential x, (S v G).flux x)) =
            responseForm Q.toSet a.field b := hv
      rw [h2, hform] at h1
      linarith
    obtain ⟨h1, h2⟩ := T.minimizer_unique_ae b _ _ hvmin hSmin
    constructor
    · filter_upwards [h1] with x hx
      exact add_left_cancel hx
    · filter_upwards [h2] with x hx
      exact add_left_cancel hx

end

end HDHC
