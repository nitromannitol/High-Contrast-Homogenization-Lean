module

public import HDHC.Statements.Foundation.ResponseRescaling
public import HDHC.Bridge.Response
public import HDHC.Proofs.Foundation.ResponseRescaling.Skew

/-!
# Proof of `HDHC.ResponseRescaling.Stmt`: `A(Q)` in the units of Section 2

The homogeneity in `t` is a rescaling of the current `F`; the skew part is a port of
`HighContrastHomogenization`, `HCPoly/Entry/Response/Core/OptimizerMeanIdentity.lean:597`
(`Mu_sub_skew`): the current of a competitor is shifted by `H ∇u`.
-/

public section

open MeasureTheory Matrix
open scoped Pointwise

namespace HDHC

namespace F1

variable {d : ℕ} {U : Set (Vec d)}

theorem solenoidal_add {F G : Vec d → Vec d} (hF : IsSolenoidalZeroNormalTrace U F)
    (hG : IsSolenoidalZeroNormalTrace U G) :
    IsSolenoidalZeroNormalTrace U fun x => F x + G x where
  memL2 := hF.memL2.add hG.memL2
  orthogonal φ := by
    have hint : ∀ K : Vec d → Vec d, MemLp K 2 (volume.restrict U) →
        Integrable (fun x => vecDot (K x) (φ.grad x)) (volume.restrict U) := fun K hK =>
      integrable_finsetSum _ fun i _ => (hK.eval i).integrable_mul (φ.gradMemL2 i)
    have e : (fun x => vecDot (F x + G x) (φ.grad x)) =
        fun x => vecDot (F x) (φ.grad x) + vecDot (G x) (φ.grad x) := by
      funext x
      simp only [vecDot_eq_dotProduct, add_dotProduct]
    rw [e, integral_add (hint F hF.memL2) (hint G hG.memL2), hF.orthogonal, hG.orthogonal,
      add_zero]

theorem solenoidal_smul {F : Vec d → Vec d} (hF : IsSolenoidalZeroNormalTrace U F) (c : ℝ) :
    IsSolenoidalZeroNormalTrace U fun x => c • F x where
  memL2 := hF.memL2.const_smul c
  orthogonal φ := by
    have e : (fun x => vecDot (c • F x) (φ.grad x)) = fun x => c * vecDot (F x) (φ.grad x) := by
      funext x
      simp only [vecDot_eq_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [e, integral_const_mul, hF.orthogonal, mul_zero]

theorem inv_smul_mat (t : ℝ) (ht : t ≠ 0) (S : Mat d) : (t • S)⁻¹ = t⁻¹ • S⁻¹ := by
  by_cases h : IsUnit S.det
  · have := invertibleOfNonzero ht
    rw [Matrix.inv_smul S t h, invOf_eq_inv]
  · have h' : ¬IsUnit (t • S).det := by
      rw [Matrix.det_smul, IsUnit.mul_iff]
      exact fun hh => h hh.2
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h',
      smul_zero]

/-- The energy density of `t (A - H)` at `(g, j)` is `t` times that of `A` at
`(g, t⁻¹ j + H g)`. -/
theorem pairEnergy_rescale {t : ℝ} (ht : t ≠ 0) {H : Mat d} (hH : IsSkewMat H) (A : Mat d)
    (g j : Vec d) :
    pairEnergy (t • (A - H)) (g, j) = t * pairEnergy A (g, t⁻¹ • j + matVecMul H g) := by
  have hskew : ∀ i k : Fin d, H k i = -H i k := fun i k => by
    have h := congrFun (congrFun hH i) k
    simpa using h
  have hs : symmPart (t • (A - H)) = t • symmPart A := by
    ext i k
    simp only [symmPart, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hskew i k]
    ring
  have hk : skewPart (t • (A - H)) = t • (skewPart A - H) := by
    ext i k
    simp only [skewPart, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hskew i k]
    ring
  have hw : j - matVecMul (skewPart (t • (A - H))) g =
      t • (t⁻¹ • j + matVecMul H g - matVecMul (skewPart A) g) := by
    rw [hk]
    simp only [matVecMul_eq_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, smul_sub, smul_add,
      smul_inv_smul₀ ht]
    abel
  simp only [pairEnergy]
  rw [hw, hs, inv_smul_mat t ht]
  simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  field_simp

/-- The change of units on the variational number, for any set and any field. -/
theorem responseForm_rescale (a : CoeffField d) {t : ℝ} (ht : 0 < t) {H : Mat d}
    (hH : IsSkewMat H) (p q : Vec d) :
    responseForm U (fun x => t • (a x - H)) (p, q) =
      t * responseForm U a (p, t⁻¹ • q + matVecMul H p) := by
  have key : ∀ (u : H10Function U) (F G : Vec d → Vec d),
      (∀ x, G x = t⁻¹ • F x + matVecMul H (u.grad x)) →
      volumeAverage U (fun x => pairEnergy (t • (a x - H)) (p + u.grad x, q + F x)) =
        t * volumeAverage U (fun x =>
          pairEnergy (a x) (p + u.grad x, t⁻¹ • q + matVecMul H p + G x)) := by
    intro u F G hG
    have e : (fun x => pairEnergy (t • (a x - H)) (p + u.grad x, q + F x)) =
        fun x => t * pairEnergy (a x) (p + u.grad x, t⁻¹ • q + matVecMul H p + G x) := by
      funext x
      have h2 : t⁻¹ • (q + F x) + matVecMul H (p + u.grad x) =
          t⁻¹ • q + matVecMul H p + G x := by
        simp only [hG, matVecMul_eq_mulVec, Matrix.mulVec_add, smul_add]
        abel
      rw [pairEnergy_rescale ht.ne' hH, h2]
    simp only [volumeAverage, e, integral_const_mul]
    ring
  have hset : competitorEnergies U (fun x => t • (a x - H)) (p, q) =
      t • competitorEnergies U a (p, t⁻¹ • q + matVecMul H p) := by
    ext m
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨u, F, hF, rfl⟩
      let G : Vec d → Vec d := fun x => t⁻¹ • F x + matVecMul H (u.grad x)
      refine ⟨_, ⟨u, G, solenoidal_add (solenoidal_smul hF _)
        (isSolenoidalZeroNormalTrace_skew_grad hH u), rfl⟩, ?_⟩
      exact (key u F G fun _ => rfl).symm
    · rintro ⟨_, ⟨u, G, hG, rfl⟩, rfl⟩
      let F : Vec d → Vec d := fun x => t • (G x + (-1 : ℝ) • matVecMul H (u.grad x))
      refine ⟨u, F, solenoidal_smul (solenoidal_add hG
        (solenoidal_smul (isSolenoidalZeroNormalTrace_skew_grad hH u) _)) _, ?_⟩
      refine (key u F G fun x => ?_).symm
      simp only [F, inv_smul_smul₀ ht.ne', neg_one_smul, neg_add_cancel_right]
  rw [responseForm, responseForm, hset, Real.sInf_smul_of_nonneg ht.le, smul_eq_mul]

end F1

theorem ResponseRescaling.proof : ResponseRescaling.Stmt := by
  intro d a Q t ht H hH p q
  rw [responseForm_congr_ae (ae_restrict_of_ae (rescaleCoeff_field t ht H hH a))]
  exact F1.responseForm_rescale a.field ht hH p q

end HDHC
