module

public import HDHC.Defs.Exterior.NodalClass
public import HDHC.Defs.Exterior.ThinBox
public import HDHC.Proofs.Cell.Closing
public import HDHC.Proofs.Cell.MeshDomination.Competitor
public import HDHC.Proofs.Cell.PatchPairing.Elliptic
public import HDHC.Proofs.Foundation.DescendantTranspose

/-!
# From the data of the cells back to the coefficients

Proposition E39, proof for `U = R`. A measurable property of the data holds almost surely, if it
holds for every sample with Robin arrays for the network and for its transpose. The arrays exist by
the description of the law as an image of a law of coefficients; the second one belongs to the
transposed coefficient.
-/

public section

open MeasureTheory Matrix

namespace HDHC.ExtF

variable {d n : ℕ}

private theorem robinMap_congr {X : Type} [Fintype X] {O : Box d} {𝒦 : ContactSystem d X}
    {a a' : CoeffField d} {Λ : Matrix X X ℝ} (h : a =ᵐ[volume] a') (hΛ : IsRobinMap O 𝒦 a Λ) :
    IsRobinMap O 𝒦 a' Λ := by
  intro f
  obtain ⟨u, g, hu, hf⟩ := hΛ f
  refine ⟨u, g, ⟨hu.trace, fun v k hv => ?_⟩, hf⟩
  refine (integral_congr_ae ?_).trans (hu.weak v k hv)
  filter_upwards [ae_restrict_of_ae h] with x hx
  rw [hx]

private theorem cellRobinMap_transpose [NeZero d] {a : CoeffSpace d} {Λ : CellMap d n}
    (h : IsCellRobinMap a.field 0 Λ) : IsCellRobinMap (transposeCoeff a).field 0 Λᵀ := by
  have h1 := ((RobinNetwork.proof d (unitCell 0).toBox (MeshDomination.unitCell_isNondegenerate 0) a.field
    (C6.isEllipticOn_coeff a _) _ _
    (MeshDomination.isValid_contacts CellContacts.proof 0 n)).2 Λ h).2.2
  exact robinMap_congr (transposeCoeff_field a).symm h1

/-- A measurable property that holds for every sample with Robin arrays for both orientations holds
almost surely. -/
theorem ae_of_robinArray {n : ℕ} {S : Type} [MeasurableSpace S] {γ : ℝ} (V : CellEnv 4 S)
    (F : Level 4 n S) (h : HasRobinMeans γ V F) (hU : 0 < F.U) (P : Sample 4 S → Prop)
    (hP : MeasurableSet {x | P x})
    (himp : ∀ x : Sample 4 S,
      (∃ α Mm, ∀ B, IsRobinArray γ F.U B α (fun z => V.weight (x z)) Mm
        (fun z => F.field x z)) →
      (∃ α Mm, ∀ B, IsRobinArray γ F.U B α (fun z => V.weight (x z)) Mm
        (fun z => (F.field x z)ᵀ)) →
      P x) :
    ∀ᵐ x ∂V.law, P x := by
  obtain ⟨Q, data, Mm, MmT, hdata, hlaw, _, _, hae⟩ := h
  rw [hlaw, ae_map_iff hdata.aemeasurable hP]
  filter_upwards [hae] with a ha
  have hr : √F.U ≠ 0 := (Real.sqrt_pos.2 hU).ne'
  have hfield : ∀ z : Fin 4 → ℤ,
      √F.U • F.field (fun z => data (translateCoeff z a)) z = F.net (data (translateCoeff z a)) :=
    fun z => smul_inv_smul₀ hr _
  refine himp _ ⟨fun z => translateCoeff z a, fun z => Mm (data (translateCoeff z a)),
      fun B z _ => ?_⟩
    ⟨fun z => transposeCoeff (translateCoeff z a), fun z => MmT (data (translateCoeff z a)),
      fun B z _ => ?_⟩
  · obtain ⟨h1, h2, h3, _⟩ := ha z
    refine ⟨h1, ?_, h3⟩
    rw [hfield]
    exact h2
  · obtain ⟨h1, h2, _, h4⟩ := ha z
    refine ⟨DescendantTranspose.proof 4 _ _ _ _ _ one_pos h1, ?_, h4⟩
    rw [← Matrix.transpose_smul, hfield]
    exact cellRobinMap_transpose h2

end HDHC.ExtF
