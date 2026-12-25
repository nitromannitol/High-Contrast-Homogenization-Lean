module

public import HDHC.Statements.Exterior.CutExists
import HDHC.Proofs.CellFour.LevelOneCompanion
import HDHC.Proofs.Compact.ChainExistence.NetworkEnvironment
import HDHC.Proofs.Exterior.AeTransfer
import HDHC.Proofs.Exterior.CutExists.Flat
import HDHC.Proofs.Exterior.CutExists.PairData
import HDHC.Proofs.Exterior.CutExists.Plates
import HDHC.Proofs.Exterior.PairEnvironment.Good
import HDHC.Proofs.Exterior.PairEnvironment.Mass
import HDHC.Proofs.Walk.ConstantMono
import HDHC.Proofs.Walk.PairMass.Network
import HDHC.Proofs.Walk.PlateMassSpeed

/-!
# `CutExists`: the conductor that is cut at the gaps exists

Target `HDHC.CutExists.Stmt`.

The data on the cells outside the gaps are completed by a marker in the gaps, and the two maps of a
marker are the flat map `D_0`. The mass `m'` is then the mass (5.4) with all assignments for these
two fields, as in `PairEnvironment`; so it is measurable and local by construction. The field `𝖠'`
is, on the cells of one plate, one of the assignments, so `m'` is a speed mass for `𝖠'` by
`PlateMassSpeed`. Far from the gaps `m'` is the mass of the statement, since the plates of an
irreducible field are unique. The collar maps are regular by `LevelOneCompanion`, which is also
used for the flat map.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace HDHC.ExtG

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

open Classical in
/-- The data outside the set `G`, completed by a marker in `G`. -/
private noncomputable def gapSample (G : Set (Fin d → ℤ)) (X : {z // z ∉ G} → S) :
    Sample d (S ⊕ Unit) :=
  fun z => if h : z ∈ G then .inr () else .inl (X ⟨z, h⟩)

omit [MeasurableSpace S] in
private theorem gapSample_mem {G : Set (Fin d → ℤ)} (X : {z // z ∉ G} → S) {z : Fin d → ℤ}
    (h : z ∈ G) : gapSample G X z = .inr () := dite_eq_left h

omit [MeasurableSpace S] in
private theorem gapSample_notMem {G : Set (Fin d → ℤ)} (X : {z // z ∉ G} → S) {z : Fin d → ℤ}
    (h : z ∉ G) : gapSample G X z = .inl (X ⟨z, h⟩) := dite_eq_right h

private theorem measurable_gapSample (G : Set (Fin d → ℤ)) :
    Measurable (gapSample (S := S) G) := by
  refine Measurable.of_eval fun z => ?_
  by_cases h : z ∈ G
  · simp only [gapSample_mem _ h]
    exact measurable_const
  · simp only [gapSample_notMem _ h]
    exact measurable_inl.comp (measurable_pi_apply _)

/-- A map in the orientation of the observation. -/
private def orient (side : Bool) (M : CellMap d n) : CellMap d n := if side then Mᵀ else M

private theorem orient_regular (side : Bool) {U c H : ℝ} {M : CellMap d n}
    (h : IsRegularCellMap U c H M) : IsRegularCellMap U c H (orient side M) := by
  cases side
  · exact h
  · exact ⟨h.isNetwork.transpose, h.isIrreducible.transpose, h.transpose.bounds⟩

private theorem orient_diag (side : Bool) (M : CellMap d n) (a : Terminal d n) :
    orient side M a a = M a a := by
  cases side <;> rfl

/-- The properties of the data of one cell that the cut needs: both maps are regular, with the
rate bound `κ₁`. -/
private structure GoodCell (U c H κ₁ : ℝ) (A D : CellMap d n) : Prop where
  one_le : 1 ≤ H
  regA : IsRegularCellMap U c H A
  regD : IsRegularCellMap U c H D
  diagA : ∀ a, A a a ≤ κ₁ * contactArea d n
  diagD : ∀ a, D a a ≤ κ₁ * contactArea d n

open CompactK1 in
/-- In almost every sample both maps of every cell are regular, with the rate bound
`max (max 1 κ₀) (κ √U κ₀)`. -/
private theorem ae_goodCell {𝔟 : CompactBase} {s : WalkConst} {K c c₁ cL c₀ κ₀ : ℝ}
    {V : CellEnv 4 S} {F G : Level 4 n S} {m : Sample 4 S → Contact 4 n → ℝ}
    (hP : IsPairLevel 𝔟 s K c c₁ V F G m κ₀) (h𝔟 : 2000 ≤ 𝔟.compare) (hc : 1 ≤ c)
    (hc₁ : 1 ≤ c₁) (hs : s.c ≤ c₀) (hL : cL ≤ c₀)
    (hLOC : ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ ΛU Λ₁ : CellMap 4 n,
      InClass (√U) (max c c₁ * H ^ max c c₁) ΛU → InClass 1 (max c c₁ * H ^ max c c₁) Λ₁ →
        (IsCompared 𝔟.compare 1 U Λ₁ ΛU ∨ (U = 1 ∧ Λ₁ = ΛU)) →
          ∀ A D : CellMap 4 n, ((A = (√U)⁻¹ • ΛU ∧ D = (√U)⁻¹ • Λ₁) ∨
            (A = (√U)⁻¹ • ΛUᵀ ∧ D = (√U)⁻¹ • Λ₁ᵀ)) →
            (∀ y k : Terminal 4 n → ℝ, IsZeroTotal k →
              price D y k ≤ 𝔟.compare * √U * price A y k) ∧
            (∀ y : Terminal 4 n → ℝ, energy D y ≤ 𝔟.compare * √U * energy A y) ∧
            (∀ x, D x x ≤ 𝔟.compare * √U * A x x) ∧
            (∀ y z : Terminal 4 n → ℝ, |pairing (D - A) z y| ≤
              2 * √𝔟.compare * √(√U) * √(energy A y * energy D z)) ∧
            IsRegularCellMap 1 cL H (√U • D) ∧ IsRegularCellMap U cL H D ∧
              IsCompanion U cL H A D) :
    ∀ᵐ x ∂V.law, ∀ z, GoodCell F.U c₀ (V.weight (x z))
      (max (max 1 κ₀) (𝔟.compare * √F.U * κ₀))
      ((√F.U)⁻¹ • F.net (x z)) ((√F.U)⁻¹ • G.net (x z)) := by
  have hV := hP.massLevel.cellEnv
  have hF := hP.massLevel.level
  have hG := hP.level_one
  have hG1 := hP.one
  have hred := hP.reduction
  have hU1 := hF.one_le
  have hU0 : (0 : ℝ) ≤ F.U := zero_le_one.trans hU1
  set C : ℝ := max c c₁ with hC
  have hC1 : (1 : ℝ) ≤ C := hc.trans (le_max_left _ _)
  have hA : ∀ᵐ x ∂V.law, IsNetworkField F.U s.c κ₀
      (fun z => (√F.U)⁻¹ • F.net (x z)) (fun z => V.weight (x z)) :=
    hP.massLevel.environment.isNetworkField
  filter_upwards [hA, hV.one_le_weight, hF.inClass, hG.inClass, hred.energy_le, hred.pairing_le,
    hred.price_le] with x hx h1 hFc hGc he hpa hpr z
  set H := V.weight (x z) with hH
  have hH1 : 1 ≤ H := h1 z
  have hH0 : (0 : ℝ) < H := zero_lt_one.trans_le hH1
  have hmono : ∀ c' : ℝ, 1 ≤ c' → c' ≤ C → c' * H ^ c' ≤ C * H ^ C := fun c' h2 h3 =>
    mul_rpow_self_mono (zero_le_one.trans h2) h3 hH1
  have hpos : ∀ c' : ℝ, 1 ≤ c' → 0 < c' * H ^ c' := fun c' h2 =>
    mul_pos (zero_lt_one.trans_le h2) (Real.rpow_pos_of_pos hH0 _)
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
  have h2 := hLOC n F.U H hU1 hH1 (F.net (x z)) (G.net (x z)) hFC hGC (Or.inl hcmp)
    _ _ (Or.inl ⟨rfl, rfl⟩)
  have hω := contactArea_pos 4 n
  have hreg := hx.regular z
  have hdiag : ∀ a, ((√F.U)⁻¹ • F.net (x z)) a a ≤ κ₀ * contactArea 4 n := fun a =>
    hx.rate_le z a
  have hk : (0 : ℝ) ≤ 𝔟.compare * √F.U :=
    mul_nonneg (by linarith only [h𝔟]) (Real.sqrt_nonneg _)
  refine
    { one_le := hH1
      regA := hreg.mono_const hU0 hH1 hs
      regD := h2.2.2.2.2.2.1.mono_const hU0 hH1 hL
      diagA := fun a => (hdiag a).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) hω.le)
      diagD := fun a => ?_ }
  refine (h2.2.2.1 a).trans ((mul_le_mul_of_nonneg_left (hdiag a) hk).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hω.le

end HDHC.ExtG

namespace HDHC

open ExtG X9 WalkW5 in
theorem CutExists.proof : CutExists.Stmt := by
  intro q hq
  have h𝔟 := hq.compare
  have hC1 : (1 : ℝ) ≤ max q.c q.c₁ := hq.one_le_c.trans (le_max_left _ _)
  obtain ⟨cL, hcL, hLOC⟩ := LevelOneCompanion.proof 4 (by norm_num) (max q.c q.c₁) q.𝔟.compare
    hC1 (by linarith only [h𝔟])
  obtain ⟨cf, hcf, hflat⟩ := exists_flat_regular 4 (by norm_num)
  set c₀ : ℝ := max (max q.s.c cL) cf with hc₀
  have hs₀ : q.s.c ≤ c₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hL₀ : cL ≤ c₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hf₀ : cf ≤ c₀ := le_max_right _ _
  have h1₀ : 1 ≤ c₀ := hcf.trans hf₀
  have h00 : (0 : ℝ) ≤ c₀ := zero_le_one.trans h1₀
  set c₂ : ℝ := c₀ + 1 with hc₂
  have h02 : c₀ ≤ c₂ := by linarith only [hc₂]
  have h12 : 1 ≤ c₂ := h1₀.trans h02
  obtain ⟨cm, hcm, hPM⟩ := PlateMassSpeed.proof 4 (assignmentCount 4) c₂ (by norm_num) h12
  set c₃ : ℝ := max c₂ cm with hc₃
  have h23 : c₂ ≤ c₃ := le_max_left _ _
  have hm3 : cm ≤ c₃ := le_max_right _ _
  refine ⟨c₃, 210 * 4, h12.trans h23, fun r₀ r₁ _ n S _ _ D hD lam => ?_⟩
  have hV := hD.level.massLevel.cellEnv
  have hprob := hV.isProbabilityMeasure
  have hF := hD.level.massLevel.level
  have hG := hD.level.level_one
  have hU1 : 1 ≤ D.F.U := hF.one_le
  have hU0 : (0 : ℝ) ≤ D.F.U := zero_le_one.trans hU1
  set κ₁ : ℝ := max (max 1 D.κ₀) (q.𝔟.compare * √D.F.U * D.κ₀) with hκ₁
  have hκ1 : 1 ≤ κ₁ := (le_max_left _ _).trans (le_max_left _ _)
  set Af : S → CellMap 4 n := fun y => (√D.F.U)⁻¹ • D.F.net y with hAf
  set Df : S → CellMap 4 n := fun y => (√D.F.U)⁻¹ • D.G.net y with hDf
  have hAm : ∀ a b, Measurable fun y => Af y a b := fun a b =>
    (hF.measurable_net a b).const_mul _
  have hDm : ∀ a b, Measurable fun y => Df y a b := fun a b =>
    (hG.measurable_net a b).const_mul _
  have hgoodx : ∀ᵐ x ∂D.V.law, ∀ z, GoodCell D.F.U c₀ (D.V.weight (x z)) κ₁
      (Af (x z)) (Df (x z)) :=
    ae_goodCell hD.level h𝔟 hq.one_le_c hq.one_le_c₁ hs₀ hL₀ hLOC
  -- the good data and the replacement of the others
  set Gd : Set S := {y | IsNetwork (Af y) ∧ IsIrreducible (Af y)} ∩
    {y | IsNetwork (Df y) ∧ IsIrreducible (Df y)} with hGd
  have hGdm : MeasurableSet Gd :=
    (measurableSet_irreducible hAm).inter (measurableSet_irreducible hDm)
  have hmemG : ∀ (y : S) (H : ℝ), GoodCell D.F.U c₀ H κ₁ (Af y) (Df y) → y ∈ Gd := fun y H h =>
    ⟨⟨h.regA.isNetwork, h.regA.isIrreducible⟩, ⟨h.regD.isNetwork, h.regD.isIrreducible⟩⟩
  obtain ⟨x₀, hx₀⟩ := hgoodx.exists
  classical
  set ψ : S → S := fun y => if y ∈ Gd then y else x₀ 0 with hψ
  have hψm : Measurable ψ := Measurable.ite hGdm measurable_id measurable_const
  have hψid : ∀ y ∈ Gd, ψ y = y := fun y hy => by
    rw [hψ]; exact ite_eq_left hy
  have hψG : ∀ y, ψ y ∈ Gd := fun y => by
    rw [hψ]; dsimp only
    split_ifs with h
    exacts [h, hmemG _ _ (hx₀ 0)]
  -- the two fields with the flat map at the marker
  set D₀ : CellMap 4 n := flatMap 4 n D.F.U with hD₀
  have hD₀reg : IsRegularCellMap D.F.U c₀ 1 D₀ :=
    (hflat n D.F.U hU1).mono_const hU0 le_rfl hf₀
  set Af' : S ⊕ Unit → CellMap 4 n := Sum.elim (fun y => Af (ψ y)) (fun _ => D₀) with hAf'
  set Df' : S ⊕ Unit → CellMap 4 n := Sum.elim (fun y => Df (ψ y)) (fun _ => D₀) with hDf'
  have hpair : CellPair Af' Df' :=
    { netA := fun y => by
        rcases y with y | u
        exacts [(hψG y).1.1, hD₀reg.isNetwork]
      irredA := fun y => by
        rcases y with y | u
        exacts [(hψG y).1.2, hD₀reg.isIrreducible]
      measA := fun a b => measurable_fun_sum ((hAm a b).comp hψm) measurable_const
      netD := fun y => by
        rcases y with y | u
        exacts [(hψG y).2.1, hD₀reg.isNetwork]
      irredD := fun y => by
        rcases y with y | u
        exacts [(hψG y).2.2, hD₀reg.isIrreducible]
      measD := fun a b => measurable_fun_sum ((hDm a b).comp hψm) measurable_const }
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin (assignmentCount 4) → PlateAssignment 4,
      σ = (Fintype.equivFin (PlateAssignment 4)).symm := ⟨_, rfl⟩
  have hσ' : ∀ α, ∃ i, σ i = α := fun α =>
    ⟨Fintype.equivFin (PlateAssignment 4) α, by rw [hσ, Equiv.symm_apply_apply]⟩
  obtain ⟨h, hT, hp, hpT, hmm, -, hml⟩ := exists_pairMass σ (by norm_num : 1 ≤ 4) hpair
  set M := pairData σ Af' Df' h hT with hM
  set G : Set (Fin 4 → ℤ) := D.gaps lam r₀ with hGap
  set N : Set (Fin 4 → ℤ) := latticeNbhd r₁ G with hN
  have hGN : ∀ z ∈ G, z ∈ N := fun z hz => ⟨z, hz, fun i => by simp⟩
  let C : ThinCut D :=
    { lam := lam
      r₀ := r₀
      r₁ := r₁
      κ₁ := κ₁
      mass := fun X y => (M (gapSample G X)).mass y }
  -- the data outside the gaps are good
  have hrm : Measurable C.restrict := Measurable.of_eval fun z => measurable_pi_apply _
  have hgood : ∀ᵐ X : D.CutIndex lam r₀ → S ∂C.law, ∀ z,
      GoodCell D.F.U c₀ (D.V.weight (X z)) κ₁ (Af (X z)) (Df (X z)) := by
    refine X10.ae_map_of_ae_comp hrm ?_
    filter_upwards [hgoodx] with x hx z
    exact hx z.1
  -- the properties of one good array, cell by cell
  have hcell : ∀ X : D.CutIndex lam r₀ → S,
      (∀ z, GoodCell D.F.U c₀ (D.V.weight (X z)) κ₁ (Af (X z)) (Df (X z))) →
      ∀ z, GoodCell D.F.U c₀ (C.weights X z) κ₁ (Af' (gapSample G X z))
        (Df' (gapSample G X z)) := by
    intro X hX z
    by_cases hz : z ∈ G
    · have hw : C.weights X z = 1 := dite_eq_left hz
      have hd : ∀ a, D₀ a a ≤ κ₁ * contactArea 4 n := fun a =>
        (flatMap_diag_le hU1 a).trans (le_mul_of_one_le_left (contactArea_pos 4 n).le hκ1)
      rw [hw, gapSample_mem (G := G) X hz]
      exact ⟨le_rfl, hD₀reg, hD₀reg, hd, hd⟩
    · have hw : C.weights X z = D.V.weight (X ⟨z, hz⟩) := dite_eq_right hz
      have hid : ψ (X ⟨z, hz⟩) = X ⟨z, hz⟩ := hψid _ (hmemG _ _ (hX _))
      have e1 : Af' (gapSample G X z) = Af (X ⟨z, hz⟩) := by
        rw [gapSample_notMem (G := G) X hz]
        exact congrArg Af hid
      have e2 : Df' (gapSample G X z) = Df (X ⟨z, hz⟩) := by
        rw [gapSample_notMem (G := G) X hz]
        exact congrArg Df hid
      rw [hw, e1, e2]
      exact hX _
  set A₀ : (D.CutIndex lam r₀ → S) → (Fin 4 → ℤ) → CellMap 4 n := fun X z =>
    if z ∈ N then Df' (gapSample G X z) else Af' (gapSample G X z) with hA₀
  have hfield : ∀ X : D.CutIndex lam r₀ → S,
      (∀ z, GoodCell D.F.U c₀ (D.V.weight (X z)) κ₁ (Af (X z)) (Df (X z))) →
      ∀ z, C.field X z = orient D.side (A₀ X z) := by
    intro X hX z
    by_cases hz : z ∈ G
    · have h1 : C.field X z = D₀ := dite_eq_left hz
      have h2 : A₀ X z = D₀ := by
        simp only [hA₀, ite_eq_left (hGN z hz), gapSample_mem (G := G) X hz]
        rfl
      rw [h1, h2]
      unfold orient
      split_ifs
      exacts [(flatMap_transpose _).symm, rfl]
    · have hid : ψ (X ⟨z, hz⟩) = X ⟨z, hz⟩ := hψid _ (hmemG _ _ (hX _))
      have h1 : C.field X z =
          if z ∈ N then D.companion (X ⟨z, hz⟩) else D.env.map (X ⟨z, hz⟩) := dite_eq_right hz
      have h2 : A₀ X z = if z ∈ N then Df (X ⟨z, hz⟩) else Af (X ⟨z, hz⟩) := by
        simp only [hA₀, gapSample_notMem (G := G) X hz]
        change (if z ∈ N then Df (ψ (X ⟨z, hz⟩)) else Af (ψ (X ⟨z, hz⟩))) = _
        rw [hid]
      have h3 : D.companion (X ⟨z, hz⟩) = orient D.side (Df (X ⟨z, hz⟩)) := rfl
      have h4 : D.env.map (X ⟨z, hz⟩) = orient D.side (Af (X ⟨z, hz⟩)) := by
        unfold ThinData.env orient
        cases D.side <;> rfl
      rw [h1, h2, h3, h4]
      split_ifs <;> rfl
  have hA₀good : ∀ X : D.CutIndex lam r₀ → S,
      (∀ z, GoodCell D.F.U c₀ (D.V.weight (X z)) κ₁ (Af (X z)) (Df (X z))) →
      ∀ z, IsRegularCellMap D.F.U c₀ (C.weights X z) (A₀ X z) ∧
        ∀ a, A₀ X z a a ≤ κ₁ * contactArea 4 n := by
    intro X hX z
    have h := hcell X hX z
    simp only [hA₀]
    split_ifs
    exacts [⟨h.regD, h.diagD⟩, ⟨h.regA, h.diagA⟩]
  -- `m'` is a speed mass for `𝖠'`
  have hspeed : ∀ X : D.CutIndex lam r₀ → S,
      (∀ z, GoodCell D.F.U c₀ (D.V.weight (X z)) κ₁ (Af (X z)) (Df (X z))) →
      IsSpeedMass c₃ (210 * 4) (C.field X) (C.weights X) (C.mass X) := by
    intro X hX
    have hH : ∀ z, 1 ≤ C.weights X z := fun z => (hcell X hX z).one_le
    have hnet : IsNetworkField D.F.U c₂ κ₁ (A₀ X) (C.weights X) :=
      { one_le_U := hU1
        one_le_H := hH
        regular := fun z => ((hA₀good X hX z).1).mono_const hU0 (hH z) h02
        rate_le := fun z a => (hA₀good X hX z).2 a }
    have hplate : (M (gapSample G X)).IsPlateMass c₂ (A₀ X) (C.weights X) := by
      have hpm : ∀ (H : ℝ) (B : CellMap 4 n), 1 ≤ H → IsRegularCellMap D.F.U c₀ H B →
          IsPlateMap (c₂ * H ^ c₂) B := fun H B h1 h2 => by
        have h3 := isPlateMap_of_regular h1 h2
        rwa [abs_of_nonneg h00] at h3
      exact isPlateMass_pairData σ hσ' Af' Df' h hT (gapSample G X) (fun α z => hp α z _)
        (fun α z => hpT α z _) N (C.weights X) c₂ (zero_le_one.trans h12)
        (fun z => zero_le_one.trans (hH z)) fun z =>
          ⟨hpm _ _ (hcell X hX z).one_le (hcell X hX z).regA,
            hpm _ _ (hcell X hX z).one_le (hcell X hX z).regD⟩
    obtain ⟨h1, h1T, -⟩ := hPM n D.F.U κ₁ (A₀ X) (C.weights X) hnet _ hplate
    have hf : C.field X = fun z => orient D.side (A₀ X z) := funext (hfield X hX)
    have h2 : IsSpeedMass cm (210 * 4) (C.field X) (C.weights X) (C.mass X) := by
      rw [hf]
      unfold orient
      cases D.side
      exacts [h1, h1T]
    exact h2.mono_const (zero_le_one.trans hcm) hH hm3
  refine ⟨C, rfl, rfl, rfl, ?_⟩
  refine
    { measurable_mass := fun y => (hmm y).comp (measurable_gapSample G)
      mass_local := fun X X' y hXX => ?_
      pairMass := ?_
      networkField := ?_
      isSpeedMass := ?_
      mass_eq := ?_ }
  · refine hml _ _ y fun c hc => ?_
    by_cases hg : c ∈ G
    · rw [gapSample_mem (G := G) X hg, gapSample_mem (G := G) X' hg]
    · rw [gapSample_notMem (G := G) X hg, gapSample_notMem (G := G) X' hg, hXX ⟨c, hg⟩ hc]
  · filter_upwards [hgood] with X hX
    have hid : ∀ (z : Fin 4 → ℤ) (hz : z ∉ G), ψ (X ⟨z, hz⟩) = X ⟨z, hz⟩ := fun z hz =>
      hψid _ (hmemG _ _ (hX _))
    have hl : ∀ (second : Bool) (z : Fin 4 → ℤ),
        C.listMap X second z = (if second then Df' else Af') (gapSample G X z) := by
      intro second z
      by_cases hz : z ∈ G
      · have h1 : C.listMap X second z = D₀ := dite_eq_left hz
        rw [h1, gapSample_mem (G := G) X hz]
        cases second <;> rfl
      · have h1 : C.listMap X second z = (√D.F.U)⁻¹ •
            (if second then D.G.net (X ⟨z, hz⟩) else D.F.net (X ⟨z, hz⟩)) := dite_eq_right hz
        rw [h1, gapSample_notMem (G := G) X hz]
        cases second
        · exact (congrArg Af (hid z hz)).symm
        · exact (congrArg Df (hid z hz)).symm
    have hl0 : C.listMap X false = fun z => Af' (gapSample G X z) := funext (hl false)
    have hl1 : C.listMap X true = fun z => Df' (gapSample G X z) := funext (hl true)
    rw [hl0, hl1]
    exact isPairMass_pairData σ hσ Af' Df' h hT (gapSample G X) (fun α z => hp α z _)
      (fun α z => hpT α z _)
  · filter_upwards [hgood] with X hX
    have hH : ∀ z, 1 ≤ C.weights X z := fun z => (hcell X hX z).one_le
    refine
      { one_le_U := hU1
        one_le_H := hH
        regular := fun z => ?_
        rate_le := fun z a => ?_ }
    · rw [hfield X hX]
      exact orient_regular _ ((hA₀good X hX z).1.mono_const hU0 (hH z) (h02.trans h23))
    · rw [hfield X hX, orient_diag]
      exact (hA₀good X hX z).2 a
  · filter_upwards [hgood] with X hX
    exact hspeed X hX
  · filter_upwards [hgoodx, hD.level.pairMass] with x hx hpm z hz s
    set x' : Sample 4 (S ⊕ Unit) := fun c => .inl (x c) with hx'
    have h1 : (M (gapSample G (C.restrict x))).mass (z, s) = (M x').mass (z, s) := by
      refine hml _ _ (z, s) fun c hc => ?_
      rw [gapSample_notMem (G := G) _ (hz c hc)]
      rfl
    have hid : ∀ c, ψ (x c) = x c := fun c => hψid _ (hmemG _ _ (hx c))
    have eA : (fun c => Af' (x' c)) = fun c => Af (x c) := funext fun c => congrArg Af (hid c)
    have eD : (fun c => Df' (x' c)) = fun c => Df (x c) := funext fun c => congrArg Df (hid c)
    have h2 : IsPairMass (fun c => Af (x c)) (fun c => Df (x c)) (M x').mass := by
      rw [← eA, ← eD]
      exact isPairMass_pairData σ hσ Af' Df' h hT x' (fun α z => hp α z _)
        (fun α z => hpT α z _)
    have h3 := pairMass_unique (by norm_num : 1 ≤ 4)
      (fun c => ⟨(hx c).regA.isNetwork, (hx c).regA.isIrreducible⟩)
      (fun c => ⟨(hx c).regD.isNetwork, (hx c).regD.isIrreducible⟩) h2 hpm
    exact h1.trans (congrFun h3 (z, s))

end HDHC
