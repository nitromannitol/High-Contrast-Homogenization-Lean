module

public import HDHC.Proofs.Cube.NormalizedLaw
public import HDHC.Proofs.Foundation.CellWeightLocal
public import HDHC.Proofs.Foundation.CellWeightMoments
public import HDHC.Proofs.Foundation.Closing
public import HDHC.Proofs.Foundation.RescaledLaw

/-!
# The bound (2.1) for the law in the units of Section 2

Equation (2.1) and the moments of the weights.

`SurfaceEstimate` is stated for `normalizedLaw`, the law of `λ₀(𝐚 - H₀)`. Here the weights of the
cells are written as functions of the field in these units: `normalizedWeight` is measurable for the
open cell at the origin, the weight of `C_z` is its value at the translated field, and almost surely
under `normalizedLaw` it bounds the field and its transpose as in (2.1), with the moments of
(2.1)-mom.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

noncomputable section

variable {d : ℕ}

namespace CubeQ1

theorem isSkewMat_neg_smul {H : Mat d} (hH : IsSkewMat H) (t : ℝ) : IsSkewMat (-(t • H)) := by
  rw [IsSkewMat, transpose_neg, transpose_smul, hH, smul_neg]

end CubeQ1

/-- The weight `H_{C_0}` as a function of the field `λ₀(𝐚 - H₀)` in the units of Section 2: the
weight of the original field `λ₀⁻¹ 𝐚 + H₀`. -/
def normalizedWeight (E₀ : BlockMat d) (γ : ℝ) (H₀ : Mat d) (hH₀ : IsReferenceMinimizer E₀ H₀)
    (ht : 0 < balanceFactor E₀) (a : CoeffSpace d) : ENNReal :=
  cellWeight E₀ γ (unitCell 0) (rescaleCoeff (balanceFactor E₀)⁻¹ (inv_pos.2 ht)
    (-(balanceFactor E₀ • H₀)) (CubeQ1.isSkewMat_neg_smul hH₀.1 _) a)

variable {E₀ : BlockMat d} {γ : ℝ} {H₀ : Mat d} {hH₀ : IsReferenceMinimizer E₀ H₀}
  {ht : 0 < balanceFactor E₀}

/-- `H_{C_0}` depends only on the field in the open cell at the origin. -/
theorem measurable_normalizedWeight [NeZero d] :
    Measurable[coeffSigma d (unitCell 0).toSet] (normalizedWeight E₀ γ H₀ hH₀ ht) :=
  ((CellWeightLocal.proof d E₀ γ).1 (unitCell 0) one_pos).comp
    ((RescaledLaw.proof d _ (inv_pos.2 ht) _ (CubeQ1.isSkewMat_neg_smul hH₀.1 _)).1 _)

/-- The value at the translated rescaled field is the weight of `C_z` of the original field. -/
theorem normalizedWeight_translate_rescale [NeZero d] (z : Fin d → ℤ) (a : CoeffSpace d) :
    normalizedWeight E₀ γ H₀ hH₀ ht
        (translateCoeff z (rescaleCoeff (balanceFactor E₀) ht H₀ hH₀.1 a)) =
      cellWeight E₀ γ (unitCell z) a := by
  rw [← (RescaledLaw.proof d _ ht H₀ hH₀.1).2.1 z a, normalizedWeight,
    rescaleCoeff_rescaleCoeff ht hH₀.1, (CellWeightLocal.proof d E₀ γ).2 z a]

namespace CubeQ1

/-- The change of units is a measurable isomorphism of the coefficient space. -/
def rescaleEquiv [NeZero d] {t : ℝ} (ht : 0 < t) {H : Mat d} (hH : IsSkewMat H) :
    CoeffSpace d ≃ᵐ CoeffSpace d where
  toFun := rescaleCoeff t ht H hH
  invFun := rescaleCoeff t⁻¹ (inv_pos.2 ht) (-(t • H)) (isSkewMat_neg_smul hH t)
  left_inv := rescaleCoeff_rescaleCoeff ht hH _
  right_inv := rescaleCoeff_rescaleCoeff' ht hH _
  measurable_toFun := (RescaledLaw.proof d t ht H hH).1 Set.univ
  measurable_invFun :=
    (RescaledLaw.proof d _ (inv_pos.2 ht) _ (isSkewMat_neg_smul hH t)).1 Set.univ

end CubeQ1

/-- (2.1) for the law `normalizedLaw`: almost surely, for every unit cell `C_z`, the weight is
finite and at least one, and the field and its transpose satisfy (2.1) on `C_z` with
`D = √(4 Π)` and this weight. -/
theorem ae_normalizedWeight_bound [NeZero d] {P : Measure (CoeffSpace d)} {K : ℝ} {Ψ : ℝ → ℝ}
    {S : CoeffSpace d → ℝ} (h : SatisfiesP123 P E₀ γ K Ψ S) :
    ∀ᵐ a ∂normalizedLaw P E₀ H₀ hH₀ ht, ∀ z : Fin d → ℤ,
      normalizedWeight E₀ γ H₀ hH₀ ht (translateCoeff z a) < ⊤ ∧
      1 ≤ (normalizedWeight E₀ γ H₀ hH₀ ht (translateCoeff z a)).toReal ∧
      HasDescendantBound γ √(4 * referenceContrast E₀)
        (normalizedWeight E₀ γ H₀ hH₀ ht (translateCoeff z a)).toReal (unitCell z) a ∧
      HasDescendantBound γ √(4 * referenceContrast E₀)
        (normalizedWeight E₀ γ H₀ hH₀ ht (translateCoeff z a)).toReal (unitCell z)
        (transposeCoeff a) := by
  refine (CubeQ1.rescaleEquiv ht hH₀.1).measurableEmbedding.ae_map_iff.2 ?_
  filter_upwards [NormalizedBoundAE.proof d P E₀ γ K Ψ S H₀ h hH₀ ht] with a ha z
  simp only [CubeQ1.rescaleEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    normalizedWeight_translate_rescale]
  exact ha z

/-- (2.1)-mom for the law `normalizedLaw`: every moment of the weights is at most `(2K)^{C₀}`, with
`C₀` chosen before the dimension, `K`, the law and the other data. -/
theorem lintegral_normalizedWeight_le {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ < 1) {m : ℝ} (hm : 0 < m) :
    ∃ C₀ : ℝ, ∀ K : ℝ, 1 < K → ∀ (d : ℕ) [NeZero d] (P : Measure (CoeffSpace d))
      (E₀ : BlockMat d) (Ψ : ℝ → ℝ) (S : CoeffSpace d → ℝ), SatisfiesP123 P E₀ γ K Ψ S →
        ∀ (H₀ : Mat d) (hH₀ : IsReferenceMinimizer E₀ H₀) (ht : 0 < balanceFactor E₀)
          (z : Fin d → ℤ),
          ∫⁻ a, normalizedWeight E₀ γ H₀ hH₀ ht (translateCoeff z a) ^ m
              ∂normalizedLaw P E₀ H₀ hH₀ ht ≤ ENNReal.ofReal ((2 * K) ^ C₀) := by
  obtain ⟨C₀, h⟩ := CellWeightMoments.proof γ hγ hγ1 m hm
  refine ⟨C₀, fun K hK d _ P E₀ Ψ S hP H₀ hH₀ ht z => ?_⟩
  refine le_of_eq_of_le ?_ ((h K hK d P E₀ Ψ S hP).1 z)
  refine (lintegral_map_equiv _ (CubeQ1.rescaleEquiv ht hH₀.1)).trans ?_
  refine lintegral_congr fun a => ?_
  change normalizedWeight E₀ γ H₀ hH₀ ht
    (translateCoeff z (rescaleCoeff (balanceFactor E₀) ht H₀ hH₀.1 a)) ^ m = _
  rw [normalizedWeight_translate_rescale]

end

end HDHC
