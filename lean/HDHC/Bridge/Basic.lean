module

public import HDHC.Defs.SanityUnit
public import Homogenization.CoarseGraining.AdjointSymmetry.BasicAdjoint
public import Homogenization.CoarseGraining.Definitions
public import Homogenization.CoarseGraining.Translation

/-!
# Our definitions agree with those of the library `Homogenization`

`Defs/` states the paper's objects over Mathlib alone. This file identifies them with the objects
of the package `CoarseGraining`. The vector, matrix and ellipticity notions are equal by
definition. The structures (`BlockMat`, `H1Function`, `H10Function`) are copies, converted field
by field. The variational number of the library is one half of ours:
`responseForm U a b = 2 * Mu U b a`, and `responseMatrix U a` is `coarseBlockMatrix U a`.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

noncomputable section

variable {d : ℕ}

/-! ## Vectors, matrices, ellipticity -/

theorem vecDot_eq_lib : @vecDot d = @Homogenization.vecDot d := rfl

theorem vecNormSq_eq_lib : @vecNormSq d = @Homogenization.vecNormSq d := rfl

theorem matVecMul_eq_lib : @matVecMul d = @Homogenization.matVecMul d := rfl

theorem symmPart_eq_lib : @symmPart d = @Homogenization.symmPart d := rfl

theorem skewPart_eq_lib : @skewPart d = @Homogenization.skewPart d := rfl

theorem blockVecDot_eq_lib : @blockVecDot d = @Homogenization.blockVecDot d := rfl

theorem isEllipticMatrix_eq_lib :
    @IsEllipticMatrix d = @Homogenization.IsEllipticMatrix d := rfl

theorem volumeAverage_eq_lib : @volumeAverage d = @Homogenization.volumeAverage d := rfl

theorem blockBasis_eq_lib : @blockBasis d = @Homogenization.blockBasis d := by
  funext α
  cases α <;> rfl

/-! ## Block matrices -/

/-- The library's block matrix with the same blocks. -/
def BlockMat.toLib (A : BlockMat d) : Homogenization.BlockMat d :=
  ⟨A.upperLeft, A.upperRight, A.lowerLeft, A.lowerRight⟩

/-- Our block matrix with the same blocks. -/
def BlockMat.ofLib (A : Homogenization.BlockMat d) : BlockMat d :=
  ⟨A.upperLeft, A.upperRight, A.lowerLeft, A.lowerRight⟩

theorem BlockMat.toLib_ofLib (A : Homogenization.BlockMat d) : (BlockMat.ofLib A).toLib = A := rfl

theorem BlockMat.ofLib_toLib (A : BlockMat d) : BlockMat.ofLib A.toLib = A := rfl

theorem blockMatEntry_ofLib (A : Homogenization.BlockMat d) (α β : BlockCoord d) :
    blockMatEntry (BlockMat.ofLib A) α β = Homogenization.blockMatEntry A α β := by
  cases α <;> cases β <;> rfl

theorem blockForm_ofLib (A : Homogenization.BlockMat d) (b : BlockVec d) :
    blockForm (BlockMat.ofLib A) b =
      Homogenization.blockVecDot b (Homogenization.blockMatVecMul A b) := rfl

theorem isSymmetricBlockMat_ofLib {A : Homogenization.BlockMat d} :
    IsSymmetricBlockMat (BlockMat.ofLib A) ↔ Homogenization.IsSymmetricBlockMat A := by
  simp only [IsSymmetricBlockMat, Homogenization.IsSymmetricBlockMat, blockMatEntry_ofLib]

/-! ## Sobolev functions and solenoidal fields -/

/-- The library's `H¹` function with the same data. -/
def H1Function.toLib {U : Set (Vec d)} (u : H1Function U) : Homogenization.H1Function U where
  toFun := u.toFun
  grad := u.grad
  memL2 := u.memL2
  gradMemL2 := u.gradMemL2
  hasWeakGradient := u.hasWeakGradient

/-- Our `H¹` function with the same data. -/
def H1Function.ofLib {U : Set (Vec d)} (u : Homogenization.H1Function U) : H1Function U where
  toFun := u.toFun
  grad := u.grad
  memL2 := u.memL2
  gradMemL2 := u.gradMemL2
  hasWeakGradient := u.hasWeakGradient

/-- The library's `H¹₀` function with the same data. -/
def H10Function.toLib {U : Set (Vec d)} (u : H10Function U) : Homogenization.H10Function U where
  toH1Function := u.toH1Function.toLib
  approx := u.approx
  approx_smooth := u.approx_smooth
  approx_hasCompactSupport := u.approx_hasCompactSupport
  approx_support_subset := u.approx_support_subset
  tendsto_approx := u.tendsto_approx
  tendsto_approx_grad := u.tendsto_approx_grad

/-- Our `H¹₀` function with the same data. -/
def H10Function.ofLib {U : Set (Vec d)} (u : Homogenization.H10Function U) : H10Function U where
  toH1Function := H1Function.ofLib u.toH1Function
  approx := u.approx
  approx_smooth := u.approx_smooth
  approx_hasCompactSupport := u.approx_hasCompactSupport
  approx_support_subset := u.approx_support_subset
  tendsto_approx := u.tendsto_approx
  tendsto_approx_grad := u.tendsto_approx_grad

/-- The library separates the zero normal trace from square integrability. -/
theorem isSolenoidalZeroNormalTrace_iff {U : Set (Vec d)} {F : Vec d → Vec d} :
    IsSolenoidalZeroNormalTrace U F ↔
      Homogenization.MemVectorL2 U F ∧ Homogenization.IsSolenoidalZeroNormalTraceOn U F :=
  ⟨fun h => ⟨h.memL2, fun φ => h.orthogonal (H1Function.ofLib φ)⟩,
    fun h => ⟨h.1, fun φ => h.2 φ.toLib⟩⟩

theorem H1Function.memLp_grad {U : Set (Vec d)} (u : H1Function U) :
    MemLp u.grad 2 (volume.restrict U) := MemLp.of_eval u.gradMemL2

/-! ## The variational form and matrix -/

theorem pairEnergy_eq (A : Mat d) (X : BlockVec d) :
    pairEnergy A X = Homogenization.blockVecDot X
      (Homogenization.blockMatVecMul (Homogenization.blockMatrixOfCoeff A) X) :=
  (Homogenization.blockMatrixOfCoeff_quadratic_eq A X.1 X.2).symm

/-- The library's energy density has a factor `1/2`. -/
theorem pairEnergy_eq_two_mul (a : CoeffField d) (X : Homogenization.BlockState d) (x : Vec d) :
    pairEnergy (a x) (X.potential x, X.flux x) = 2 * Homogenization.blockEnergyDensity a X x := by
  rw [pairEnergy_eq, Homogenization.blockEnergyDensity]
  change _ = 2 * (1 / 2 * Homogenization.blockVecDot (X.potential x, X.flux x)
    (Homogenization.blockMatVecMul (Homogenization.blockMatrixOfCoeff (a x))
      (X.potential x, X.flux x)))
  ring

theorem volumeAverage_two_mul (U : Set (Vec d)) (f : Vec d → ℝ) :
    volumeAverage U (fun x => 2 * f x) = 2 * Homogenization.volumeAverage U f := by
  rw [volumeAverage, Homogenization.volumeAverage, integral_const_mul]
  ring

/-- The competitors of (1.1) are the admissible states of the library. -/
theorem isBlockMuAdmissible_iff {U : Set (Vec d)} {b : BlockVec d}
    {X : Homogenization.BlockState d} :
    Homogenization.IsBlockMuAdmissible U b X ↔ ∃ (u : H10Function U) (F : Vec d → Vec d),
      IsSolenoidalZeroNormalTrace U F ∧ X.potential = (fun x => b.1 + u.grad x) ∧
        X.flux = fun x => b.2 + F x := by
  constructor
  · rintro ⟨-, ⟨u, hu⟩, h3, h4⟩
    refine ⟨H10Function.ofLib u, fun x => X.flux x - b.2,
      isSolenoidalZeroNormalTrace_iff.2 ⟨h3, h4⟩, ?_, ?_⟩
    · funext x
      have h := congrFun hu x
      change u.toH1Function.grad x = X.potential x - b.1 at h
      change X.potential x = b.1 + u.toH1Function.grad x
      rw [h, add_sub_cancel]
    · funext x
      rw [add_sub_cancel]
  · rintro ⟨u, F, hF, h1, h2⟩
    have e1 : (fun x => X.potential x - b.1) = u.grad := by
      funext x
      rw [h1, add_sub_cancel_left]
    have e2 : (fun x => X.flux x - b.2) = F := by
      funext x
      rw [h2, add_sub_cancel_left]
    obtain ⟨h3, h4⟩ := isSolenoidalZeroNormalTrace_iff.1 hF
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1]
      exact u.toH1Function.memLp_grad
    · rw [e1]
      exact ⟨u.toLib, rfl⟩
    · rw [e2]
      exact h3
    · rw [e2]
      exact h4

theorem mem_competitorEnergies_iff {U : Set (Vec d)} {a : CoeffField d} {b : BlockVec d} {m : ℝ} :
    m ∈ competitorEnergies U a b ↔ ∃ t ∈ Homogenization.muValueSet U b a, m = 2 * t := by
  constructor
  · rintro ⟨u, F, hF, rfl⟩
    let X : Homogenization.BlockState d := ⟨fun x => b.1 + u.grad x, fun x => b.2 + F x⟩
    refine ⟨_, ⟨X, isBlockMuAdmissible_iff.2 ⟨u, F, hF, rfl, rfl⟩, rfl⟩, ?_⟩
    rw [← volumeAverage_two_mul]
    exact congrArg _ (funext fun x => pairEnergy_eq_two_mul a X x)
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    obtain ⟨u, F, hF, h1, h2⟩ := isBlockMuAdmissible_iff.1 hX
    refine ⟨u, F, hF, ?_⟩
    rw [← volumeAverage_two_mul]
    refine congrArg _ (funext fun x => ?_)
    rw [← pairEnergy_eq_two_mul, h1, h2]

/-- `A(U)[b]` is twice the library's `Mu U b a`. No hypothesis is needed. -/
theorem responseForm_eq_two_mul_Mu (U : Set (Vec d)) (a : CoeffField d) (b : BlockVec d) :
    responseForm U a b = 2 * Homogenization.Mu U b a := by
  have h : competitorEnergies U a b = (fun t => 2 * t) '' Homogenization.muValueSet U b a := by
    ext m
    rw [mem_competitorEnergies_iff]
    exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, h.symm⟩⟩
  rw [responseForm, h, Homogenization.Mu, sInf_image', sInf_eq_iInf', Real.mul_iInf_of_nonneg
    zero_le_two]

/-- `A(U)` is the library's coarse block matrix. No hypothesis is needed. -/
theorem responseMatrix_eq_lib (U : Set (Vec d)) (a : CoeffField d) :
    responseMatrix U a = BlockMat.ofLib (Homogenization.coarseBlockMatrix U a) := by
  have h : ∀ α β : BlockCoord d, (if α = β then responseForm U a (blockBasis α)
      else (responseForm U a (blockBasis α + blockBasis β) - responseForm U a (blockBasis α) -
        responseForm U a (blockBasis β)) / 2) = Homogenization.coarseBlockEntry U a α β := by
    intro α β
    rw [Homogenization.coarseBlockEntry]
    by_cases hαβ : α = β
    · rw [ite_eq_left hαβ, dite_eq_left hαβ, responseForm_eq_two_mul_Mu, blockBasis_eq_lib]
    · rw [ite_eq_right hαβ, dite_eq_right hαβ]
      simp only [responseForm_eq_two_mul_Mu, blockBasis_eq_lib]
      ring
  refine BlockMat.ext ?_ ?_ ?_ ?_ <;> ext i j
  · exact h (Sum.inl i) (Sum.inl j)
  · exact h (Sum.inl i) (Sum.inr j)
  · exact h (Sum.inr i) (Sum.inl j)
  · exact h (Sum.inr i) (Sum.inr j)

/-! ## Translation -/

/-- `A(z + U)` for `𝐚` is `A(U)` for `x ↦ 𝐚(x + z)`, for every set `U` and every real shift `z`. -/
theorem responseForm_translateSet (U : Set (Vec d)) (z : Vec d) (a : CoeffField d)
    (b : BlockVec d) : responseForm (Homogenization.translateSet z U) a b =
      responseForm U (fun x => a (x + z)) b := by
  rw [responseForm_eq_two_mul_Mu, responseForm_eq_two_mul_Mu,
    Homogenization.Mu_translateSet_eq_translateCoeffField]
  rfl

theorem responseMatrix_translateSet (U : Set (Vec d)) (z : Vec d) (a : CoeffField d) :
    responseMatrix (Homogenization.translateSet z U) a =
      responseMatrix U (fun x => a (x + z)) := by
  rw [responseMatrix_eq_lib, responseMatrix_eq_lib,
    Homogenization.coarseBlockMatrix_translateSet_eq_translateCoeffField]
  rfl

/-! ## The transposed coefficient -/

/-- `A(U)[(p, q)]` for `𝐚ᵀ` is `A(U)[(p, -q)]` for `𝐚`. -/
theorem responseForm_transpose (U : Set (Vec d)) (a : CoeffField d) (p q : Vec d) :
    responseForm U (fun x => (a x).transpose) (p, q) = responseForm U a (p, -q) := by
  rw [responseForm_eq_two_mul_Mu, responseForm_eq_two_mul_Mu,
    ← Homogenization.Mu_adjointCoeffField_flipFlux U (p, -q) a]
  change _ = 2 * Homogenization.Mu U (p, - -q) _
  rw [neg_neg]
  rfl

end

end HDHC
