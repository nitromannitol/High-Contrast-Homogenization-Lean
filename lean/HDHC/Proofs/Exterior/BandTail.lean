module

public import HDHC.Proofs.Compact.AssemblyFirstMoment
public import HDHC.Proofs.Compact.FieldIdentities.Potential
public import HDHC.Proofs.Compact.FieldRegularity
public import HDHC.Proofs.Compact.PotentialMoments.Cells
public import HDHC.Proofs.Compact.TailFour.Fields
public import HDHC.Proofs.Exterior.BandTail.Moments
public import HDHC.Proofs.Exterior.BandTail.Price
public import HDHC.Proofs.Exterior.Costs
public import HDHC.Statements.Exterior.BandTail

/-!
# The tail of a band

Target `BandTail.Stmt`.

A band is bounded on a cell by the suprema of the two mean fields over the cells nearby
(`BandTail/Pointwise.lean`, `BandTail/Price.lean`), and these have the mean square
`U^C l^{-1-ζ} 𝒢_U(b)` of `HasTail` (`BandTail/Loads.lean`, `BandTail/Moments.lean`). The multiplier
`r - 1` of the first pair
vanishes away from the `C l L^{d-1}` cells near the faces.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff Topology

namespace HDHC

open X6 in
theorem BandTail.proof : BandTail.Stmt := by
  intro d 𝔟 h ζ c M₁ hd hζ0 _ hc hM htail ρ χ M' hρ hχ
  have hd1 : 1 ≤ d := by omega
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  obtain ⟨c₁, e, -, -, hdata⟩ := exists_cellData 𝔟 hd hc
  obtain ⟨k, hk, hprice⟩ := exists_cellPrice (d := d) hd1 c₁
  have hk0 : 0 ≤ k := by linarith
  obtain ⟨Ct, hCt, htl⟩ := exists_tail_loads hd hc htail hρ (M₁ := M₁) (a := k) hM hk0
  obtain ⟨Cs, hCs, hsup⟩ := exists_supMoment hd1 hχ h
  set Λ : ℝ := bandConst d |M' 1| with hΛ
  have hΛ0 : 0 ≤ Λ := bandConst_nonneg _ _
  set C0 : ℝ := 640 * d * k * Λ * Cs with hC0
  have hC00 : 0 ≤ C0 := by positivity
  refine ⟨Ct + 2 * M₁ + C0, by linarith, ?_⟩
  intro n S _ _ V K hn hK hV F hF b u₁ u₂ hu A l hA hnorm hl hrad z₀ L₀ _
  have := hV.isProbabilityMeasure
  obtain ⟨hreg, -⟩ := hdata n S V K hn hK hV F hF
  have hl0 : 0 < l := by linarith
  have hU1 := hF.one_le
  set Z : ℝ := 2 * K * F.U with hZ
  have hZ1 : 1 ≤ Z := by rw [hZ]; nlinarith
  have hZ0 : 0 < Z := by linarith
  set P : ℝ := Z ^ M₁ with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hZ1 hM
  have hP0 : 0 ≤ P := by linarith
  have hf : 0 ≤ F.form b := div_nonneg (Level.meanForm_nonneg hF b) (Real.sqrt_nonneg _)
  -- the two ellipsoids
  set L : Mat d := l • A with hLdef
  set L' : Mat d := (2 * l) • A with hL'def
  have hL : L.PosDef := hA.smul hl0
  have hL' : L'.PosDef := hA.smul (by linarith : (0 : ℝ) < 2 * l)
  have e2 : L' = (2 : ℝ) • L := by rw [hL'def, hLdef, smul_smul]
  have hrad' : HasRadiusGE L' 1 := fun w => by
    have h1 := hrad w
    have h0 : 0 ≤ vecNormSq (L *ᵥ w) := by
      simp only [vecNormSq, vecDot]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [e2, smul_mulVec, vecNormSq_smul]
    nlinarith
  have hopL : opNorm L ≤ opNorm L' := by
    rw [e2, CompactK1.opNorm_smul_of_nonneg zero_le_two]
    have : 0 ≤ opNorm L := norm_nonneg _
    linarith
  have hopL' : opNorm L' ≤ 2 * l * P := by
    rw [hL'def, CompactK1.opNorm_smul_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * l)]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hnorm) (by linarith)
    exact le_add_of_nonneg_right (norm_nonneg _)
  -- the two fields
  set Φ : Sample d S → Vec d → ℝ := fun o => potential b.1 (u₁ o + u₂ o) with hΦdef
  set G : Sample d S → Vec d → Vec d := fun o => minGrad b u₁ u₂ o with hGdef
  set J : Sample d S → Vec d → Vec d := fun o => minFlux F ρ b u₁ u₂ o with hJdef
  have hu1 : ∀ y, Measurable fun x => u₁ x y := hu.forward.measurable_volt
  have hu2 : ∀ y, Measurable fun x => u₂ x y := hu.adjoint.measurable_volt
  have hGm : Measurable fun p : Sample d S × Vec d => G p.1 p.2 :=
    PairFields.measurable_gradField_param b.1 (v := fun o => u₁ o + u₂ o)
      fun y => (hu1 y).add (hu2 y)
  have hJm : Measurable fun p : Sample d S × Vec d => J p.1 p.2 :=
    K7.measurable_fluxField hρ b.2 (H := fun o => pairCurrent F (u₁ o) (u₂ o) o) fun z a =>
      PotentialMoments.measurable_pairCurrent F hF.measurable_net hu1 hu2 z a
  have hreg' := FieldRegularity.proof d n ρ hd1 hρ
  have hΦl : ∀ o, LocallyLipschitz (Φ o) := fun o => (hreg'.1 b.1 (u₁ o + u₂ o)).1
  have hGi : ∀ o, LocallyIntegrable (G o) := fun o => (hreg'.1 b.1 (u₁ o + u₂ o)).2
  have hJs : ∀ o, ContDiff ℝ ∞ (J o) := fun o =>
    (hreg'.2 b.2 (pairCurrent F (u₁ o) (u₂ o) o)).1
  have hJi : ∀ o, LocallyIntegrable (J o) := fun o => (hJs o).continuous.locallyIntegrable
  -- the mean squares
  set W : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun z o => ENNReal.ofReal (V.weight (o z) ^ k)
    with hWdef
  have hWm : ∀ z, Measurable (W z) := fun z =>
    ((hV.measurable_weight.comp (measurable_pi_apply z)).pow_const _).ennreal_ofReal
  set T : ℝ := Z ^ Ct * l ^ (-1 - ζ) * F.form b with hT
  have hT0 : 0 ≤ T := by
    have h1 : 0 ≤ Z ^ Ct := Real.rpow_nonneg hZ0.le _
    have h2 : 0 ≤ l ^ (-1 - ζ) := Real.rpow_nonneg hl0.le _
    positivity
  have htail' : ∀ (l' : ℝ), 1 ≤ l' → l' ^ (-1 - ζ) ≤ l ^ (-1 - ζ) → HasRadiusGE (l' • A) 1 →
      ∀ (z : Fin d → ℤ) (κ : Vec d → ℝ), IsKernel (h + 1) κ → ∀ x,
        ∫⁻ o, W z o * ‖kernelMean κ (l' • A) (G o) x‖ₑ ^ 2 ∂V.law ≤ ENNReal.ofReal T ∧
        ∫⁻ o, W z o * ‖kernelMean κ (l' • A) (J o) x‖ₑ ^ 2 ∂V.law ≤ ENNReal.ofReal T := by
    intro l' hl' hle hr z κ hκ x
    have h1 := htl n S V K hn hK hV F hF b u₁ u₂ hu A l' κ hA hnorm hl' hr hκ x z
    have h2 : Z ^ Ct * l' ^ (-1 - ζ) * F.form b ≤ T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hZ0.le _)) hf
    have h3 := h1.trans (ENNReal.ofReal_le_ofReal h2)
    have hv0 : ∀ v : Vec d, 0 ≤ vecNormSq v := fun v => by
      simp only [vecNormSq, vecDot]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have key : ∀ (v w : Vec d) (z' : ℝ), 1 ≤ z' →
        ENNReal.ofReal (z' ^ k) * ‖v‖ₑ ^ 2 ≤
          ENNReal.ofReal (z' ^ k * (vecNormSq v + vecNormSq w)) := by
      intro v w z' hz'
      have hz0 : 0 ≤ z' ^ k := Real.rpow_nonneg (by linarith) _
      rw [ENNReal.ofReal_mul hz0]
      refine mul_le_mul_right ((enorm_sq_le_vecNormSq v).trans ?_) _
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (hv0 w))
    constructor
    · refine le_trans (lintegral_mono_ae ?_) h3
      filter_upwards [hV.one_le_weight] with o ho
      exact key _ _ _ (ho z)
    · refine le_trans (lintegral_mono_ae ?_) h3
      filter_upwards [hV.one_le_weight] with o ho
      rw [add_comm]
      exact key _ _ _ (ho z)
  set B : ℝ≥0∞ := ENNReal.ofReal (Cs * T) with hB
  have hsupL : ∀ (z : Fin d → ℤ) (M : Mat d), M = L ∨ M = L' → ∀ a,
      ∫⁻ o, W z o * cellSupNorm (kernelMean χ M (G o)) a ^ 2 ∂V.law ≤ B ∧
      ∫⁻ o, W z o * cellSupNorm (kernelMean χ M (J o)) a ^ 2 ∂V.law ≤ B := by
    intro z M hMM a
    have hone : ∀ (l' : ℝ), 1 ≤ l' → l' ^ (-1 - ζ) ≤ l ^ (-1 - ζ) → HasRadiusGE (l' • A) 1 →
        (l' • A).PosDef →
        ∫⁻ o, W z o * cellSupNorm (kernelMean χ (l' • A) (G o)) a ^ 2 ∂V.law ≤ B ∧
        ∫⁻ o, W z o * cellSupNorm (kernelMean χ (l' • A) (J o)) a ^ 2 ∂V.law ≤ B := by
      intro l' hl' hle hr hpd
      exact ⟨hsup (Q := V.law) hGm hGi hpd hr (hWm z)
          (fun κ hκ x => (htail' l' hl' hle hr z κ hκ x).1) a,
        hsup (Q := V.law) hJm hJi hpd hr (hWm z)
          (fun κ hκ x => (htail' l' hl' hle hr z κ hκ x).2) a⟩
    rcases hMM with rfl | rfl
    · exact hone l hl le_rfl hrad hL
    · exact hone (2 * l) (by linarith)
        (Real.rpow_le_rpow_of_nonpos hl0 (by linarith) (by linarith)) hrad' hL'
  -- the majorant of one cell
  set g : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun z o => ENNReal.ofReal (k * Λ * P ^ 2) *
    (W z o * bandSize χ L L' (G o) (J o) (intVec z) ^ 2) with hgdef
  have hsize : ∀ z, Measurable fun o => bandSize χ L L' (G o) (J o) (intVec z) := fun z =>
    ((measurable_fieldSize (M' := L') hχ hL hGm hGi _).add
      (measurable_fieldSize (M' := L) hχ hL' hGm hGi _)).add
      ((measurable_fieldSize (M' := L') hχ hL hJm hJi _).add
        (measurable_fieldSize (M' := L) hχ hL' hJm hJi _))
  have hgm : ∀ z, Measurable (g z) := fun z =>
    ((hWm z).mul ((hsize z).pow_const 2)).const_mul _
  have hgi : ∀ z, ∫⁻ o, g z o ∂V.law ≤ ENNReal.ofReal (k * Λ * P ^ 2 * (64 * (Cs * T))) := by
    intro z
    have h1 := lintegral_sq_bandSize_le hχ hL hL' hGm hGi hJm hJi (Q := V.law) (hWm z)
      (B := B) (fun M hMM a => hsupL z M hMM a) (intVec z)
    rw [hgdef]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [hB, ENNReal.ofReal_mul (by positivity : 0 ≤ k * Λ * P ^ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64), ENNReal.ofReal_ofNat]
  -- the bounds on the cells
  have hgood : ∀ᵐ o ∂V.law, (∀ z, 1 ≤ V.weight (o z) ∧
      IsRegularCellMap F.U c₁ (V.weight (o z)) (F.field o z)) ∧ ∀ y, divergence (J o) y = 0 := by
    filter_upwards [hreg, hu.isCurrentField] with o ho hcur
    refine ⟨ho, MeanPotential.divergence_eq_zero_of_weak (hJs o) ?_⟩
    exact (hreg'.2 b.2 (pairCurrent F (u₁ o) (u₂ o) o)).2 hcur
  -- the absorption of the constants
  have hC0Z : C0 ≤ Z ^ C0 := by
    have h1 := X6.le_two_mul_rpow (show (1 : ℝ) ≤ K * F.U by nlinarith) hC00
    rwa [← mul_assoc, ← hZ] at h1
  have hZpow : C0 * Z ^ Ct * P ^ 2 ≤ Z ^ (Ct + 2 * M₁ + C0) := by
    have e3 : Z ^ (Ct + 2 * M₁ + C0) = Z ^ C0 * Z ^ Ct * P ^ 2 := by
      rw [hP, ← Real.rpow_natCast (Z ^ M₁) 2, ← Real.rpow_mul hZ0.le, ← Real.rpow_add hZ0,
        ← Real.rpow_add hZ0]
      congr 1
      push_cast
      ring
    rw [e3]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC0Z (Real.rpow_nonneg hZ0.le _)) (sq_nonneg _)
  constructor
  · -- the pair with the multiplier `r - 1`
    intro r hr
    set N : Finset (Fin d → ℤ) := nearCells z₀ L₀ (2 * l + 2) with hN
    have hcost : HasCost V F z₀ L₀
        (fun x => cellVolt (bandVolt (fun y => r y - 1) (minBandPot χ A l b u₁ u₂ x)))
        (fun x => bandCurrent (fun y => r y - 1) (minBandTensor F ρ χ A l 0 b u₁ u₂ x))
        (N.card * ENNReal.ofReal (k * Λ * P ^ 2 * (64 * (Cs * T)))) := by
      refine hasCost_of_majorant hgm (fun z _ => hgi z) ?_
      filter_upwards [hgood] with o ho z hz
      obtain ⟨hcell, hdiv⟩ := ho
      obtain ⟨hH, hA'⟩ := hcell z
      exact strip_cell_price (χ := χ) (Φ := Φ o) (J := J o) hχ hA hl hopL hP1 hopL' (hΦl o)
        (hGi o) (hJs o) hdiv hr hk0 hH (F.field o z) z hz
        (hprice n F.U (V.weight (o z)) hU1 hH (F.field o z) hA')
    refine hcost.mono ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (N.card : ℝ) ≤ 10 * d * l * (L₀ : ℝ) ^ (d - 1) := by
      refine (card_nearCells_le z₀ L₀ (by linarith : (0 : ℝ) ≤ 2 * l + 2)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      nlinarith
    have hll : l * l ^ (-1 - ζ) = l ^ (-ζ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one l]
      rw [← Real.rpow_add hl0]
      congr 1
      ring
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
    have e4 : 10 * d * l * (L₀ : ℝ) ^ (d - 1) * (k * Λ * P ^ 2 * (64 * (Cs * T))) =
        (C0 * Z ^ Ct * P ^ 2) * l ^ (-ζ) * F.form b * (L₀ : ℝ) ^ (d - 1) := by
      rw [hC0, hT, ← hll]
      ring
    rw [e4]
    have : 0 ≤ l ^ (-ζ) := Real.rpow_nonneg hl0.le _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hZpow this) hf) (by positivity)
  · -- the remaining pair
    have hcost : HasCost V F z₀ L₀
        (fun x z a => kernelMean χ (l • A) (potential b.1 (u₁ x + u₂ x)) (intVec z + a.point))
        (fun x => faceFlux (kernelMean χ (l • A) (minFlux F ρ b u₁ u₂ x)))
        ((cubeCells z₀ L₀).card * ENNReal.ofReal (k * Λ * P ^ 2 * (64 * (Cs * T)))) := by
      refine hasCost_of_majorant hgm (fun z _ => hgi z) ?_
      filter_upwards [hgood] with o ho z hz
      obtain ⟨hcell, -⟩ := ho
      obtain ⟨hH, hA'⟩ := hcell z
      rw [ite_eq_left hz]
      exact rest_cell_price (χ := χ) (Φ := Φ o) (J := J o) hd1 hχ hL hL' hopL hP1
        (abs_nonneg _) (hΦl o) (hGi o) (hJi o) hk0 hH (F.field o z) z
        (hprice n F.U (V.weight (o z)) hU1 hH (F.field o z) hA')
    refine hcost.mono ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), cubeCells_card]
    refine ENNReal.ofReal_le_ofReal ?_
    have e4 : (L₀ : ℝ) ^ d * (k * Λ * P ^ 2 * (64 * (Cs * T))) =
        (64 * k * Λ * Cs * Z ^ Ct * P ^ 2) * l ^ (-1 - ζ) * F.form b * (L₀ : ℝ) ^ d := by
      rw [hT]
      ring
    push_cast
    rw [e4]
    have h1 : 64 * k * Λ * Cs ≤ C0 := by
      have h2 : 0 ≤ k * Λ * Cs := by positivity
      have h3 : k * Λ * Cs * 1 ≤ k * Λ * Cs * (10 * d) :=
        mul_le_mul_of_nonneg_left (by linarith) h2
      rw [hC0]
      linarith
    have h4 : 64 * k * Λ * Cs * Z ^ Ct * P ^ 2 ≤ Z ^ (Ct + 2 * M₁ + C0) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hZ0.le _))
        (sq_nonneg _)).trans hZpow
    have : 0 ≤ l ^ (-1 - ζ) := Real.rpow_nonneg hl0.le _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h4 this) hf) (by positivity)

end HDHC
