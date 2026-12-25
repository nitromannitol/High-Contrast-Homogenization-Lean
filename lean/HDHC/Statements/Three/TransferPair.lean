module

public import HDHC.Defs.Three.Change

/-!
# The transfer of two voltages between two samples

Theorem `th:ac17`, step 5 (the identity (th:onecell)), step 6 and step 7. Fourth part.
-/

@[expose] public section

open Matrix

namespace HDHC

/-- AC17, steps 5-7, for two fixed samples and any skew matrix `K`. The voltage `u` belongs to the
second sample and is transferred to the first, `w` belongs to the first and is transferred to the
second. `P₁`, `P₂` bound the energies of `u`, `w` and the numbers of their smoothings and
corrections; `η` bounds the weights near `N` and `√U` times the Lipschitz constant of the cutoff.
The conclusions are: nothing changes off `N`; the energy and the mass of the transferred `u'`; the
mass of the transferred `w'`; and (th:cross).

The two terms of the commutator must be taken together, and the terms with `K` cancel between the
two transfers, after the interpolation `𝓟`. No level, no law and no shape occur here. -/
def TransferPair.Stmt : Prop :=
  ∀ (d : ℕ) (c₁ : ℝ), 1 ≤ d → 1 ≤ c₁ → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n : ℕ) (U κ₀ t η P₁ P₂ : ℝ) (A₁ A₂ : (Fin d → ℤ) → CellMap d n) (H₁ H₂ : (Fin d → ℤ) → ℝ)
      (m₁ m₂ : Contact d n → ℝ) (K : Mat d) (p : Vec d),
      IsNetworkField U c₁ κ₀ A₁ H₁ → IsNetworkField U c₁ κ₀ A₂ H₂ →
      (∀ x, contactArea d n ≤ m₁ x) → (∀ x, contactArea d n ≤ m₂ x) → IsSkewMat K →
      0 < t → 1 ≤ η → 0 ≤ P₁ → 0 ≤ P₂ →
      ∀ (D : Set (Fin d → ℤ)) (N : Finset (Fin d → ℤ)), ContainsChanges D A₁ A₂ m₁ m₂ →
      (∀ z ∈ N.biUnion (latticeBox 3), H₁ z ≤ η ∧ H₂ z ≤ η) →
      ∀ χ : Vec d → ℝ, IsCellCut D N (η / √U) χ →
      ∀ (u w y y' : Contact d n → ℝ) (su sw : Vec d → ℝ) (h h' : (Fin d → ℤ) → Terminal d n → ℝ),
      IsCutSmoothing K p t P₁ χ su m₁ u → IsCutSmoothing K 0 t P₂ χ sw m₂ w →
      IsSlopeCorrection U t P₁ (fun z => (A₁ z)ᵀ) m₁ (cutSlope χ su u)
        (fun z => -(K *ᵥ cutSlope χ su u z)) N y h →
      IsSlopeCorrection U t P₂ A₂ m₂ (cutSlope χ sw w) (fun z => K *ᵥ cutSlope χ sw w z) N y' h' →
      ∑ z ∈ N.biUnion (latticeBox 3), cellE A₂ z u ≤ P₁ →
      t⁻¹ * ∑ z ∈ N, faceSum z (fun x => m₂ x * (u x - vecDot p x.point) ^ 2) ≤ P₁ →
      ∑ z ∈ N.biUnion (latticeBox 3), cellE A₁ z w ≤ P₂ →
      t⁻¹ * ∑ z ∈ N, faceSum z (fun x => m₁ x * w x ^ 2) ≤ P₂ →
      let u' := cutVolt χ su u y
      let w' := cutVolt χ sw w y'
      (∀ z ∉ N, cellVolt u' z = cellVolt u z ∧ cellVolt w' z = cellVolt w z) ∧
      ∑ z ∈ N, cellE A₁ z u' ≤ c * η ^ c * P₁ ∧
      t⁻¹ * ∑ z ∈ N, faceSum z (fun x => m₁ x * (u' x - vecDot p x.point) ^ 2) ≤ c * η ^ c * P₁ ∧
      t⁻¹ * ∑ z ∈ N, faceSum z (fun x => m₂ x * w' x ^ 2) ≤ c * η ^ c * P₂ ∧
      |∑ z ∈ N, ((A₁ z *ᵥ cellVolt u' z) ⬝ᵥ cellVolt w z -
        (A₂ z *ᵥ cellVolt u z) ⬝ᵥ cellVolt w' z)| ≤ c * η ^ c * √(P₁ * P₂)

end HDHC
