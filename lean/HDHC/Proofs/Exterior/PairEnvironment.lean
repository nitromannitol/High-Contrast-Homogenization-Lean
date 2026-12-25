module

public import HDHC.Statements.CellFour.LevelOneCompanion
public import HDHC.Statements.Exterior.PairEnvironment
import HDHC.Proofs.Compact.ChainExistence.NetworkEnvironment
import HDHC.Proofs.Compact.Closing
import HDHC.Proofs.Compact.MassLevel
import HDHC.Proofs.Exterior.PairEnvironment.Good
import HDHC.Proofs.Exterior.PairEnvironment.Mass

/-!
# `PairEnvironment`: the mass of Proposition 9.1 is admissible

Target `HDHC.PairEnvironment.Stmt`, setup of Part C, nodes (5.3), D5.5.

Hypothesis: `LevelOneCompanion.Stmt`, for the companion `D_C = Λ_1 / √U`. The rate bound and the
regularity of `A` are those of `LevelEnvironment`. The actual map is a companion of itself by
`CompanionInstances`. Data on which `A` or `D` is not an irreducible network form a null set; they
are replaced by one fixed good datum, so that the mass is measurable, shift covariant and local for
every sample. The mass is a speed mass by `PlateMassSpeed`.
-/

public section

open Matrix MeasureTheory

namespace HDHC

open X9 CompactK1 in
theorem PairEnvironment.proof_of (hcomp : LevelOneCompanion.Stmt) : PairEnvironment.Stmt := by
  intro d 𝔟 c c₁ hd h𝔟 hc hc₁
  obtain ⟨s₀, hs₀⟩ := isMassLevel_of LevelEnvironment.proof d 𝔟 c hd hc
  set cR : ℝ := max 1 s₀.c with hcR
  have hcR1 : (1 : ℝ) ≤ cR := le_max_left _ _
  set C : ℝ := max c c₁ with hC
  have hC1 : (1 : ℝ) ≤ C := hc.trans (le_max_left _ _)
  obtain ⟨cc, hcc, hCI⟩ := CompanionInstances.proof d cR hd hcR1
  obtain ⟨cL, hcL, hLOC⟩ := hcomp d hd C 𝔟.compare hC1 (by linarith only [h𝔟])
  set c₂ : ℝ := max cR (max cc cL) with hc₂def
  have hR2 : cR ≤ c₂ := le_max_left _ _
  have hcc2 : cc ≤ c₂ := (le_max_left _ _).trans (le_max_right _ _)
  have hcL2 : cL ≤ c₂ := (le_max_right _ _).trans (le_max_right _ _)
  have h12 : (1 : ℝ) ≤ c₂ := hcR1.trans hR2
  obtain ⟨cm, hcm, hPM⟩ := PlateMassSpeed.proof d (assignmentCount d) c₂ hd h12
  set c₃ : ℝ := max c₂ cm with hc₃def
  have h23 : c₂ ≤ c₃ := le_max_left _ _
  refine ⟨⟨c₃, 210 * d, assignmentCount d, 𝔟.moment⟩,
    fun n S _ _ V K hn hK hV F G hF hG hG1 hred => ?_⟩
  obtain ⟨m₀, κ₀, h₀⟩ := hs₀ n S V K hn hK hV F hF
  have hprob := hV.isProbabilityMeasure
  have hU1 := hF.one_le
  have hU0 : (0 : ℝ) ≤ F.U := zero_le_one.trans hU1
  set Af : S → CellMap d n := fun y => (√F.U)⁻¹ • F.net y with hAf
  set Df : S → CellMap d n := fun y => (√F.U)⁻¹ • G.net y with hDf
  have hAm : ∀ a b, Measurable fun y => Af y a b := fun a b =>
    (hF.measurable_net a b).const_mul _
  have hDm : ∀ a b, Measurable fun y => Df y a b := fun a b =>
    (hG.measurable_net a b).const_mul _
  -- the properties of almost every sample
  have hreg : ∀ᵐ x ∂V.law, IsNetworkField F.U cR κ₀ (fun z => Af (x z))
      (fun z => V.weight (x z)) := by
    filter_upwards [h₀.environment.isNetworkField] with x hx
    exact IsNetworkField.mono_const hx (le_max_right _ _)
  have hgood : ∀ᵐ x ∂V.law, ∀ z, IsCompanion F.U c₂ (V.weight (x z)) (Af (x z)) (Af (x z)) ∧
      IsCompanion F.U c₂ (V.weight (x z)) (Af (x z)) (Df (x z)) := by
    filter_upwards [hreg, hF.inClass, hG.inClass, hred.energy_le, hred.pairing_le,
      hred.price_le] with x hx hFc hGc he hpa hpr z
    set H := V.weight (x z) with hH
    have hH1 : 1 ≤ H := hx.one_le_H z
    have hH0 : (0 : ℝ) < H := zero_lt_one.trans_le hH1
    have hA := hx.regular z
    have hmono : ∀ c' : ℝ, 1 ≤ c' → c' ≤ C → c' * H ^ c' ≤ C * H ^ C := fun c' h1 h2 =>
      mul_rpow_self_mono (zero_le_one.trans h1) h2 hH1
    have hpos : ∀ c' : ℝ, 1 ≤ c' → 0 < c' * H ^ c' := fun c' h1 =>
      mul_pos (zero_lt_one.trans_le h1) (Real.rpow_pos_of_pos hH0 _)
    have hFC : InClass (√F.U) (C * H ^ C) (F.net (x z)) :=
      inClass_mono (Real.sqrt_pos.2 (zero_lt_one.trans_le hU1)) (hpos c hc)
        (hmono c hc (le_max_left _ _)) (hFc z)
    have hGC : InClass 1 (C * H ^ C) (G.net (x z)) := by
      have h := hGc z
      rw [hG1, Real.sqrt_one] at h
      exact inClass_mono one_pos (hpos c₁ hc₁) (hmono c₁ hc₁ (le_max_right _ _)) h
    have hcmp : IsCompared 𝔟.compare 1 F.U (G.net (x z)) (F.net (x z)) := by
      rw [← hG1]
      exact ⟨he z, hpa z, hpr z⟩
    have h1 := hLOC n F.U H hU1 hH1 (F.net (x z)) (G.net (x z)) hFC hGC (Or.inl hcmp)
      (Af (x z)) (Df (x z)) (Or.inl ⟨rfl, rfl⟩)
    refine ⟨?_, ?_⟩
    · exact X9.companion_mono (hCI n F.U H hU1 hH1 _ hA).1 hA.isNetwork hA.isIrreducible
        (zero_le_one.trans hcc) hU0 hH1 hcc2
    · exact X9.companion_mono h1.2.2.2.2.2.2 hA.isNetwork hA.isIrreducible
        (zero_le_one.trans hcL) hU0 hH1 hcL2
  -- the good data and the replacement of the others
  set Gd : Set S := {y | IsNetwork (Af y) ∧ IsIrreducible (Af y)} ∩
    {y | IsNetwork (Df y) ∧ IsIrreducible (Df y)} with hGd
  have hGdm : MeasurableSet Gd :=
    (measurableSet_irreducible hAm).inter (measurableSet_irreducible hDm)
  have hxG : ∀ᵐ x ∂V.law, ∀ z, x z ∈ Gd := by
    filter_upwards [hreg, hgood] with x h1 h2 z
    exact ⟨⟨(h1.regular z).isNetwork, (h1.regular z).isIrreducible⟩,
      ⟨(h2 z).2.isNetwork, (h2 z).2.isIrreducible⟩⟩
  obtain ⟨x₀, hx₀⟩ := hxG.exists
  classical
  set ψ : S → S := fun y => if y ∈ Gd then y else x₀ 0 with hψ
  have hψm : Measurable ψ := Measurable.ite hGdm measurable_id measurable_const
  have hψG : ∀ y, ψ y ∈ Gd := fun y => by
    rw [hψ]; dsimp only
    split_ifs with h
    exacts [h, hx₀ 0]
  have hpair : CellPair (fun y => Af (ψ y)) (fun y => Df (ψ y)) :=
    { netA := fun y => (hψG y).1.1
      irredA := fun y => (hψG y).1.2
      measA := fun a b => (hAm a b).comp hψm
      netD := fun y => (hψG y).2.1
      irredD := fun y => (hψG y).2.2
      measD := fun a b => (hDm a b).comp hψm }
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin (assignmentCount d) → PlateAssignment d,
      σ = (Fintype.equivFin (PlateAssignment d)).symm := ⟨_, rfl⟩
  have hσ' : ∀ α, ∃ i, σ i = α := fun α =>
    ⟨Fintype.equivFin (PlateAssignment d) α, by rw [hσ, Equiv.symm_apply_apply]⟩
  obtain ⟨h, hT, hp, hpT, hmm, hms, hml⟩ := exists_pairMass σ hd hpair
  set M := pairData σ (fun y => Af (ψ y)) (fun y => Df (ψ y)) h hT with hM
  set m : Sample d S → Contact d n → ℝ := fun x p => (M x).mass p with hm
  -- in a good sample the maps are the actual ones
  have hsample : ∀ᵐ x ∂V.law,
      IsNetworkField F.U c₂ κ₀ (fun z => Af (x z)) (fun z => V.weight (x z)) ∧
      (∀ α z, pairField (fun y => Af (ψ y)) (fun y => Df (ψ y)) α z x =
        assignedMap (fun c => Af (x c)) (fun c => Df (x c)) α z) ∧
      (∀ α z z', IsCompanion F.U c₂ (V.weight (x z')) (Af (x z')) ((M x).map α z z')) := by
    filter_upwards [hreg, hgood, hxG] with x h1 h2 h3
    have hid : ∀ z, ψ (x z) = x z := fun z => by rw [hψ]; exact ite_eq_left (h3 z)
    have hfield : ∀ α z, pairField (fun y => Af (ψ y)) (fun y => Df (ψ y)) α z x =
        assignedMap (fun c => Af (x c)) (fun c => Df (x c)) α z := fun α z => by
      simp only [pairField, hid]
    refine ⟨h1.mono_const hR2, hfield, fun α z z' => ?_⟩
    change IsCompanion F.U c₂ (V.weight (x z')) (Af (x z'))
      (pairField (fun y => Af (ψ y)) (fun y => Df (ψ y)) (σ α) z x z')
    exact pairField_cases (IsCompanion F.U c₂ (V.weight (x z')) (Af (x z'))) (σ α) z x z'
      (by rw [hid]; exact (h2 z').1) (by rw [hid]; exact (h2 z').2)
  have hplate : ∀ x, IsNetworkField F.U c₂ κ₀ (fun z => Af (x z)) (fun z => V.weight (x z)) →
      (∀ α z, pairField (fun y => Af (ψ y)) (fun y => Df (ψ y)) α z x =
        assignedMap (fun c => Af (x c)) (fun c => Df (x c)) α z) →
      (∀ α z z', IsCompanion F.U c₂ (V.weight (x z')) (Af (x z')) ((M x).map α z z')) →
      ∀ c' : ℝ, c₂ ≤ c' →
        (M x).IsAdmissible F.U c' (fun z => Af (x z)) (fun z => V.weight (x z)) := by
    intro x hx hfield hco c' hc'
    have hco' : ∀ α z z', IsCompanion F.U c' (V.weight (x z')) (Af (x z')) ((M x).map α z z') :=
      fun α z z' => X9.companion_mono (hco α z z') (hx.regular z').isNetwork
        (hx.regular z').isIrreducible (zero_le_one.trans h12) hU0 (hx.one_le_H z') hc'
    have hc'0 : (0 : ℝ) ≤ c' := (zero_le_one.trans h12).trans hc'
    have hHc : ∀ z, 0 ≤ c' * V.weight (x z) ^ c' := fun z =>
      mul_nonneg hc'0 (Real.rpow_nonneg (zero_le_one.trans (hx.one_le_H z)) _)
    refine
      { plateMap := fun α z z' => (hco' α z z').toIsPlateMap
        plate := fun _ z => hp _ z x
        plateT := fun _ z => hpT _ z x
        actual := fun z => ?_
        base_nonneg := fun _ _ => le_rfl
        base_sum_le := fun z => ?_
        companion := hco'
        base_le := fun z v => ?_ }
    · obtain ⟨i, hi⟩ := hσ' fun _ => false
      refine ⟨i, fun z' _ => ?_⟩
      change pairField (fun y => Af (ψ y)) (fun y => Df (ψ y)) (σ i) z x z' = Af (x z')
      rw [hi, hfield, assignedMap_false]
    · change ∑ _a : Terminal d n, (0 : ℝ) ≤ _
      rw [Finset.sum_const_zero]
      exact hHc z
    · change ∑ a : Terminal d n, (0 : ℝ) * v a ^ 2 ≤ _
      simp only [zero_mul, Finset.sum_const_zero]
      exact mul_nonneg (hHc z) (add_nonneg (mul_nonneg hU0
        ((hx.regular z).isNetwork.energy_nonneg v)) (areaNormSq_nonneg v))
  have henv : (F.walkEnv V m κ₀).IsEnvironment ⟨c₃, 210 * d, assignmentCount d, 𝔟.moment⟩ K
      F.U := by
    refine
      { isProbabilityMeasure := hV.isProbabilityMeasure
        stationary := hV.stationary
        rangeDependent := hV.rangeDependent
        measurable_map := hAm
        measurable_weight := hV.measurable_weight
        isNetworkField := ?_
        moment := hV.moment
        measurable_mass := hmm
        mass_shift := hms
        mass_local := hml
        isSpeedMass := ?_ }
    · filter_upwards [hsample] with x hx
      exact hx.1.mono_const h23
    · filter_upwards [hsample] with x ⟨hx, hfield, hco⟩
      have h1 := (hPM n F.U κ₀ _ _ hx _ (hplate x hx hfield hco c₂ le_rfl).toIsPlateMass).1
      exact h1.mono_const (zero_le_one.trans hcm) hx.one_le_H (le_max_right _ _)
  refine ⟨m, κ₀, ⟨hV, hF, henv, ?_⟩, hG, hG1, hred, ?_⟩
  · filter_upwards [hsample] with x ⟨hx, hfield, hco⟩
    exact ⟨M x, hplate x hx hfield hco c₃ h23, rfl⟩
  · filter_upwards [hsample] with x ⟨_, hfield, _⟩
    refine ⟨M x, fun i z => ?_, fun _ z => hp _ z x, fun _ z => hpT _ z x, rfl, rfl⟩
    change pairField (fun y => Af (ψ y)) (fun y => Df (ψ y)) (σ i) z x = _
    rw [hfield, hσ]
    rfl

end HDHC
