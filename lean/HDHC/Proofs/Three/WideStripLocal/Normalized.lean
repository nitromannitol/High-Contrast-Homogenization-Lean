module

public import HDHC.Proofs.Compact.Closing
public import HDHC.Proofs.Compact.DifferenceCost.Fields
public import HDHC.Proofs.Compact.DifferenceCost.First
public import HDHC.Proofs.Compact.LocalPriceMeans
public import HDHC.Proofs.Exterior.FaceLoads
public import HDHC.Proofs.Exterior.StripLocal.Cell
public import HDHC.Proofs.Three.WideStripLocal.Deriv
public import HDHC.Proofs.Three.WideStripLocal.Total

/-!
# The local terms and the last pair of a strip with `e = 1/2`, for normalized loads

Helper of `WideStripLocal.Stmt`. The load is taken with `𝒢_U(b) = 1`.

In one sample the pair of a strip without the first slope is, cell by cell, the sum of the first
pair, the second pair minus the flat pair of the difference, the residual voltage with the face
error, the flat pair of `b' = -ξ (PF, PJ)` and a constant; it vanishes far from the faces up to the
correction. The first two pairs are priced by `LocalPriceMeans`, the third by the second bound of
C11a, the fourth by the moments of the derivatives of `(PF, PJ)` (`LowerLevelMeans` at the level
itself and `PotentialMoments`), and the flat pair is corrected on the cube by `FaceLoads` with
`Z_max = U`.

The structure of the proof is that of `Proofs/Exterior/StripLocal/Normalized.lean`, for `d ≥ 4`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.H13

open TrialLoad HDHC.MeanPotential
open HDHC.H8 (isReduction_refl)
open HDHC.X6 (exists_cellData exists_cellPrice nearCells nearCells_subset card_nearCells_le)
open HDHC.X7 (exists_currentNormSq_faceError_le loadConst loadConst_nonneg gConst gConst_nonneg
  hasCost_of_ae le_rpow_self opNorm_zero' opNorm_one_le HasDerivMoments stripG
  measurable_stripG lqNorm_stripG_le support_meanKernel flat_le_load cell_far cell_near sum_termPot)

variable {d n : ℕ}

/-- `WideStripLocal.Stmt` for the loads with `𝒢_U(b) = 1`. -/
theorem normalized (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β : ℝ) (m₀ : ℕ) (hd3 : 3 ≤ d)
    (h𝔟 : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀) (hsh : IsShape β (1 / 2)) (hm₀ : 2 ≤ m₀)
    (hCB : CompactBound d 𝔟 E₀ β (1 / 2) m₀) (ρ χ : Vec d → ℝ) (hρ : IsBump ρ) (hχ : IsBump χ)
    (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (c E : ℝ) (hc : 1 ≤ c) (hE : E₀ (1 / 2) c ≤ E) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (Cw : ℝ) (M : ℕ → ℝ), C₁ ≤ Cw → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      HasChildren 𝔟 (LevelClass.all d) c V K F →
      ∀ G : ℕ → Level d n S, IsLevelList 𝔟 V c N F G →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ → ∀ (z₀ : Fin d → ℤ) (L : ℕ)
        (ξ : Vec d → ℝ), 1 ≤ L →
      let w := F.rampWidth β Cw K
      IsWideStrip z₀ L w M ξ →
      let X := listCut F β (1 / 2) E K N G ρ χ ξ b u₁ u₂
      ∃ (y : Sample d S → Contact d n → ℝ) (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
        IsCubeCorrection V z₀ L y h ∧
        HasCost V F z₀ L
          (fun x z a => (X x).stripVolt z a - (X x).slopeVolt z a + cellVolt (y x) z a)
          (fun x z a => (X x).stripCurrent z a - (X x).slopeCurrent z a + h x z a)
          (lossFactor K F.U C δ * ENNReal.ofReal (w * (L : ℝ) ^ (d - 1))) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hE0 : 0 ≤ E := (hE₀.nonneg _ _).trans hE
  have h3d : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hβ1 := hsh.half_lt
  have hβ4 := hsh.le_four
  -- the constants of the class
  obtain ⟨s, k, C₀, δ₁, cw, hk, hδ₁, -, hdec⟩ := LevelDecay.proof d 𝔟 c (1 / 4) 5 hd3 hc
    (by norm_num) (lt_min (by norm_num) (by linarith))
    (by rw [div_lt_iff₀ (by linarith)]; linarith)
  obtain ⟨κ, hκ0, hκ⟩ := DiffCost.exists_levelBounds LevelDecay.proof d 𝔟 c hd3 hc
  obtain ⟨c₁, e, hc₁, he0, hcell⟩ := exists_cellData 𝔟 hd3 hc
  obtain ⟨kp, hkp, hprice⟩ := exists_cellPrice hd1 c₁
  obtain ⟨cF, hcF, hface⟩ := exists_currentNormSq_faceError_le d hd1
  obtain ⟨C₂, hC₂, htwo0⟩ := hE₀.two_levels (1 / 2) c 0 hsh.quarter_le le_rfl hc
  obtain ⟨C₃, hC₃, htwo1⟩ := hE₀.two_levels (1 / 2) c 1 hsh.quarter_le le_rfl hc
  obtain ⟨p₁, hp₁, hpm⟩ := PotentialMoments.proof d 𝔟 s c (1 / 4) C₀ δ₁ (k + 5) cw hd3 hc
    (by norm_num) hδ₁
  refine ⟨C₂ + E + κ, by positivity, fun Cw M hCw => ?_⟩
  have hCw0 : 0 ≤ Cw := le_trans (by positivity) hCw
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = δ / 4 := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := by rw [hδ']; linarith
  obtain ⟨p, hp⟩ : ∃ p, p = p₁ / 2 := ⟨_, rfl⟩
  have hp1 : 1 < p := by rw [hp]; linarith
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = p - 1 := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by rw [hζ]; linarith
  have hζp : 1 + ζ = p := by rw [hζ]; ring
  -- the kernels
  obtain ⟨Λ, hΛ1, hker⟩ := (KernelDerivative.proof d χ hd1 hχ.contDiff
    (hasCompactSupport_bump hχ) hχ.support).2 (m₀ + d + 1) (m₀ + d + 2)
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ1
  obtain ⟨Clp, hClp, hlp⟩ := LocalPriceMeans.proof d 𝔟 s c (1 / 4) C₀ δ₁ (k + 5) cw hd3 hc
    (by norm_num) hδ₁ ρ χ hρ hχ 0 0 δ' le_rfl hδ'0
  obtain ⟨Clf, hClf, hlf⟩ := exists_topBounds hd3 h𝔟 hE₀ hsh hm₀ hCB hc hE hρ
    (M := E + κ + 5) (δ := δ') (by positivity) hδ'0
  obtain ⟨Cfm, hCfm, hfmom⟩ := DiffCost.exists_fieldMoments LevelDecay.proof FieldBounds.proof
    FieldRegularity.proof d 𝔟 c hd3 hc ρ hρ δ' hδ'0
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = E + 2 * κ + C₂ + 7 := ⟨_, rfl⟩
  have hM₁0 : 0 ≤ M₁ := by rw [hM₁]; linarith
  choose Cpm hCpm hpm' using fun k' : ℕ => (hpm ρ χ hρ hχ k' M₁ hM₁0 :)
  obtain ⟨Cp, hCp⟩ : ∃ Cp, Cp = ∑ k' ∈ Finset.range (m₀ + d + 2), Cpm k' := ⟨_, rfl⟩
  have hCp0 : 0 ≤ Cp := by rw [hCp]; exact Finset.sum_nonneg fun _ _ => hCpm _
  have hCple : ∀ k' ≤ m₀ + d + 1, Cpm k' ≤ Cp := fun k' hk' => by
    rw [hCp]
    exact Finset.single_le_sum (f := Cpm) (fun _ _ => hCpm _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk'))
  -- the flat load
  obtain ⟨LC, hLC⟩ : ∃ LC, LC = loadConst d (m₀ + d + 1) M Λ := ⟨_, rfl⟩
  have hLC0 : 0 ≤ LC := by rw [hLC]; exact loadConst_nonneg _ _ _ _
  obtain ⟨LC1, hLC1⟩ : ∃ LC1, LC1 = loadConst d (m₀ + d + 1) M 1 := ⟨_, rfl⟩
  have hLC10 : 0 ≤ LC1 := by rw [hLC1]; exact loadConst_nonneg _ _ _ _
  obtain ⟨cX, hcX⟩ : ∃ cX, cX = LC + 1 := ⟨_, rfl⟩
  have hcX1 : 1 ≤ cX := by rw [hcX]; linarith
  obtain ⟨eX, heX⟩ : ∃ eX, eX = 2 * (2 * C₃) * ((m₀ + d + 1 : ℕ) : ℝ) + Clf + 1 := ⟨_, rfl⟩
  have heX0 : 0 ≤ eX := by
    rw [heX]
    have : 0 ≤ 2 * (2 * C₃) * ((m₀ + d + 1 : ℕ) : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  obtain ⟨MF, hMF⟩ : ∃ MF, MF = 6 * LC1 + 3 * κ + Cp + 2 := ⟨_, rfl⟩
  have hMF0 : 0 ≤ MF := by rw [hMF]; linarith
  obtain ⟨CF, hCF, hFL⟩ := FaceLoads.proof d 𝔟 E₀ β (1 / 2) m₀ hd3 h𝔟 hE₀ hsh hm₀ hCB
    c E ζ MF 1 δ' hc hE hζ0 hMF0 le_rfl hδ'0
  -- the weights
  obtain ⟨MG, hMG⟩ : ∃ MG, MG = Cp + gConst d := ⟨_, rfl⟩
  have hg0 := gConst_nonneg d
  have hMG0 : 0 ≤ MG := by rw [hMG]; linarith only [hCp0, hg0]
  obtain ⟨CW, hCW, hW1⟩ := X3.exists_lintegral_weight_mul_le 𝔟 (q := kp) (ζ := ζ) (M := MG)
    (δ := δ') hkp hζ0 hMG0 hδ'0
  obtain ⟨CW0, hCW0, hW0⟩ := X3.exists_lintegral_weight_mul_le 𝔟 (q := kp) (ζ := ζ) (M := 0)
    (δ := δ') hkp hζ0 le_rfl hδ'0
  -- the constants of the residual voltage
  obtain ⟨cB, hcB⟩ : ∃ cB, cB = 4 * Λ ^ 2 * ((d : ℝ) ^ (d + 1)) ^ 2 + 1 := ⟨_, rfl⟩
  have hcB1 : 1 ≤ cB := by
    rw [hcB]
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨eB, heB⟩ : ∃ eB, eB = Clf + κ * (2 * d + 3) + (2 * κ + Cfm) := ⟨_, rfl⟩
  have heBa : Clf + κ * (2 * d + 3) ≤ eB := by
    rw [heB]; linarith
  have heBb : 2 * κ + Cfm ≤ eB := by
    rw [heB]
    have : 0 ≤ κ * (2 * (d : ℝ) + 3) := mul_nonneg hκ0 (by positivity)
    linarith
  have heB0 : 0 ≤ eB := le_trans (by linarith) heBb
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = |M 0| + |M 1| + |M 2| := ⟨_, rfl⟩
  have hΘ0 : 0 ≤ Θ := by rw [hΘ]; positivity
  obtain ⟨c3, hc3⟩ : ∃ c3, c3 = kp * (4 * (d : ℝ) ^ 4 + 9 / 2 * d ^ 3) * Θ ^ 2 := ⟨_, rfl⟩
  have hkp0 : 0 ≤ kp := by linarith only [hkp]
  have hc30 : 0 ≤ c3 := by rw [hc3]; positivity
  obtain ⟨c4, hc4⟩ : ∃ c4, c4 = kp * (4 * (d : ℝ) ^ 4 + cF) * Θ ^ 2 := ⟨_, rfl⟩
  have hc40 : 0 ≤ c4 := by rw [hc4]; positivity
  obtain ⟨Ct, hCt⟩ : ∃ Ct, Ct = 5 * (26 * d * (2 * Θ ^ 2 + c3 + c4 * ((gConst d + 1) * cB)) +
      7 * cX) := ⟨_, rfl⟩
  have hCt0 : 0 ≤ Ct := by
    rw [hCt]
    have h1 : 0 ≤ c4 * ((gConst d + 1) * cB) := mul_nonneg hc40 (mul_nonneg (by linarith)
      (by linarith))
    have h2 : 0 ≤ 26 * (d : ℝ) * (2 * Θ ^ 2 + c3 + c4 * ((gConst d + 1) * cB)) :=
      mul_nonneg (by positivity) (add_nonneg (add_nonneg (by positivity) hc30) h1)
    linarith
  obtain ⟨Et, hEt⟩ : ∃ Et, Et = Clp + e + CW0 + CW + eB + CF + eX := ⟨_, rfl⟩
  have hEt0 : 0 ≤ Et := by rw [hEt]; linarith
  obtain ⟨C, hC⟩ : ∃ C, C = Et + Ct := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; linarith
  refine ⟨C, hC0, ?_⟩
  intro n S _ _ V K hn hK hV F hF hchild G hG b u₁ u₂ hb hu z₀ L ξ hL w hξ X
  have : NeZero d := ⟨by omega⟩
  have := hV.isProbabilityMeasure
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith only [hK]
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith only [hK]
  have h2K0 : (0 : ℝ) < 2 * K := by linarith only [hK]
  have hK1 : (1 : ℝ) ≤ K := hK.le
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith only [hU1]
  have h2KU : (2 : ℝ) ≤ 2 * K * F.U :=
    le_trans h2K (le_mul_of_one_le_right h2K0.le hU1)
  have h2KU1 : (1 : ℝ) ≤ 2 * K * F.U := by linarith only [h2KU]
  have h2KU0 : (0 : ℝ) < 2 * K * F.U := by linarith only [h2KU]
  have hKp : ∀ a b : ℝ, a ≤ b → (2 * K) ^ a ≤ (2 * K) ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le h2K1 h
  have hUp : ∀ a b : ℝ, a ≤ b → F.U ^ a ≤ F.U ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hU1 h
  have hKpos : ∀ a : ℝ, 0 < (2 * K) ^ a := fun a => Real.rpow_pos_of_pos h2K0 a
  have hUpos : ∀ a : ℝ, 0 < F.U ^ a := fun a => Real.rpow_pos_of_pos hU0 a
  -- the lengths
  have hFb := hκ n S V K hn hK hV F hF
  obtain ⟨SF, hSF⟩ : ∃ SF, SF = F.radius β (1 / 2) E K := ⟨_, rfl⟩
  obtain ⟨hSFlow, -, -⟩ := hE₀.one_level β (1 / 2) c E hsh hc hE n S V K hn hK hV F hF
  have hlen : TopLength K κ β E F := topLength hF hd1 hK hκ0 hFb hsh hSFlow
  have hSF1 : 1 ≤ SF := hSF ▸ hlen.one_le
  have hSF0 : 0 < SF := by linarith
  have hSFle : SF ≤ (2 * K) ^ (E + κ) * F.U ^ (β + 1 / 2) := hSF ▸ hlen.le
  -- the last mean
  obtain ⟨Lst, hLst⟩ : ∃ Lst : Mat d, Lst = F.L β (1 / 2) E K := ⟨_, rfl⟩
  have hLstpos : Lst.PosDef := hLst ▸ hlen.posDef
  have hLstN : opNorm Lst ≤ SF * ((2 * K) ^ κ * √F.U) := by
    rw [hLst, hSF]
    exact hlen.norm_le
  have hLstI : opNorm Lst⁻¹ ≤ (2 * K) ^ κ / SF := by
    rw [hLst, hSF]
    exact hlen.norm_inv_le
  have hLpos : ∀ i : Fin (N + 1), ((G i).L β (1 / 2) E K).PosDef := fun i => by
    have hGi := hG.level i (Nat.lt_succ_iff.1 i.2)
    have hU0' : 0 < (G i).U := by linarith [hGi.one_le]
    obtain ⟨h1, -, -⟩ := hE₀.one_level β (1 / 2) c E hsh hc hE n S V K hn hK hV _ hGi
    exact (hκ n S V K hn hK hV _ hGi).posDef.smul
      (lt_of_lt_of_le (Real.rpow_pos_of_pos hU0' _) h1)
  -- the width
  have hw : w = (2 * K) ^ Cw * F.U ^ (β + 1 / 2) := rfl
  have hw1U : F.U ^ (β + 1 / 2) ≤ w := by
    rw [hw]
    exact le_mul_of_one_le_left (hUpos _).le (Real.one_le_rpow h2K1 hCw0)
  have hUw : F.U ≤ w := by
    refine le_trans ?_ hw1U
    conv_lhs => rw [← Real.rpow_one F.U]
    exact hUp _ _ (by linarith)
  have hw1 : 1 ≤ w := hU1.trans hUw
  have hw0 : 0 < w := by linarith
  have hwsq : F.U ≤ w ^ 2 := hUw.trans (le_self_pow₀ hw1 two_ne_zero)
  have hsw : √F.U ≤ w := by
    rw [Real.sqrt_le_left hw0.le]
    exact hwsq
  have hSFw : SF ≤ w := by
    rw [hw]
    exact hSFle.trans (mul_le_mul_of_nonneg_right
      (hKp _ _ ((by linarith : E + κ ≤ C₂ + E + κ).trans hCw)) (hUpos _).le)
  have hsmooth : IsSmoothAt w Θ ξ := by
    refine ⟨hξ.contDiff, fun k' hk' j x => (hξ.deriv_le k' j x).trans ?_⟩
    rw [hΘ]
    have h0 := le_abs_self (M 0)
    have h1 := le_abs_self (M 1)
    have h2 := le_abs_self (M 2)
    have n0 := abs_nonneg (M 0)
    have n1 := abs_nonneg (M 1)
    have n2 := abs_nonneg (M 2)
    interval_cases k' <;> linarith only [h0, h1, h2, n0, n1, n2]
  -- the fields
  have hff : DiffCost.FieldFacts V F ρ b u₁ u₂ :=
    DiffCost.exists_fieldFacts LevelDecay.proof FieldBounds.proof FieldRegularity.proof d 𝔟 c
      hd3 hc ρ hρ n S V K hn hK hV F hF b u₁ u₂ hb hu
  obtain ⟨f, hf⟩ : ∃ f : Sample d S → Vec d → Vec d,
      f = fun x => kernelMean χ Lst (minGrad b u₁ u₂ x) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Sample d S → Vec d → Vec d,
      g = fun x => kernelMean χ Lst (minFlux F ρ b u₁ u₂ x) := ⟨_, rfl⟩
  have hJm : ∀ y, Measurable fun x => minFlux F ρ b u₁ u₂ x y := fun y =>
    hff.measurable_flux.of_uncurry_right
  have hreg := meanFields_regular FieldRegularity.proof hd1 F hρ hχ hLstpos hJm
    hff.measurable_grad
  have hfs : ∀ x, ContDiff ℝ ∞ (f x) := fun x => by rw [hf]; exact hreg.1.1 x
  have hfm : ∀ y, Measurable fun x => f x y := fun y => by rw [hf]; exact hreg.1.2 y
  have hgs : ∀ x, ContDiff ℝ ∞ (g x) := fun x => by rw [hg]; exact hreg.2.1 x
  have hgm : ∀ y, Measurable fun x => g x y := fun y => by rw [hg]; exact hreg.2.2 y
  have hli := fun x => locallyIntegrable_fields FieldRegularity.proof hd1 F hρ b u₁ u₂ x
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Sample d S → Vec d → ℝ,
      Φ = fun x => potential b.1 (u₁ x + u₂ x) := ⟨_, rfl⟩
  have hΦc : ∀ x, Continuous (Φ x) := fun x => by rw [hΦ]; exact (hff.lipschitz x).continuous
  have hΦm : Measurable (Function.uncurry Φ) :=
    measurable_uncurry_of_continuous hΦc fun y => by rw [hΦ]; exact hff.measurable_potential y
  have hgrad : ∀ x, vecGrad (kernelMean χ Lst (Φ x)) = f x := fun x => by
    rw [hf, hΦ]
    exact (meanPot_facts FieldRegularity.proof hd1 hρ hχ hLstpos b u₁ u₂ x).2
  have hPsm : ∀ x, ContDiff ℝ ∞ (kernelMean χ Lst (Φ x)) := fun x => by
    rw [hΦ]
    exact (meanPot_facts FieldRegularity.proof hd1 hρ hχ hLstpos b u₁ u₂ x).1
  obtain ⟨D, hD⟩ : ∃ D : (Fin d → ℤ) → Sample d S → ℝ,
      D = fun z x => meanDiff χ none Lst (Φ x) (intVec z) := ⟨_, rfl⟩
  have hDm : ∀ z, Measurable (D z) := fun z => by
    have h1 : Measurable fun x => Φ x (intVec z) :=
      hΦm.comp (measurable_id.prodMk measurable_const)
    have h2 := (measurable_kernelMean hχ.contDiff.continuous.measurable Lst hΦm).of_uncurry_right
      (y := intVec z)
    rw [hD]
    exact h1.sub h2
  obtain ⟨Gz, hGz⟩ : ∃ Gz : (Fin d → ℤ) → Sample d S → ℝ≥0∞,
      Gz = fun z x => stripG w (D z x) (f x) (g x) z := ⟨_, rfl⟩
  have hGzm : ∀ z, Measurable (Gz z) := fun z => by
    rw [hGz]
    exact measurable_stripG hfs hfm hgs hgm (hDm z) w z
  -- the second moments
  obtain ⟨B₁r, hB₁r⟩ : ∃ B₁r, B₁r = cB * (2 * K) ^ eB * F.U ^ δ' := ⟨_, rfl⟩
  have hcB0 : 0 ≤ cB := by linarith
  have hB₁0 : 0 ≤ B₁r := by
    rw [hB₁r]
    exact mul_nonneg (mul_nonneg hcB0 (hKpos _).le) (hUpos _).le
  have hUδ : 1 ≤ F.U ^ δ' := Real.one_le_rpow hU1 hδ'0.le
  have hSFM : F.radius β (1 / 2) E K ≤ (2 * K * F.U) ^ (E + κ + 5) := by
    rw [← hSF, Real.mul_rpow h2K0.le hU0.le]
    exact hSFle.trans (mul_le_mul (hKp _ _ (by linarith)) (hUp _ _ (by linarith)) (hUpos _).le
      (hKpos _).le)
  have hLF : ∀ k' : ℕ, k' ≤ m₀ + d + 1 → ∀ (l : Fin k' → Fin d) (y : Vec d),
      let ψ := fun v => Λ⁻¹ * coordDeriv 1 l χ v
      TopBounds V F ((2 * K) ^ Clf * F.U ^ δ')
        (fun x => kernelMean ψ (F.L β (1 / 2) E K) (minGrad b u₁ u₂ x) y)
        (fun x => kernelMean ψ (F.L β (1 / 2) E K) (minFlux F ρ b u₁ u₂ x) y) := by
    intro k' hk' l y ψ
    have hψ : IsKernel (m₀ + d + 2) ψ := hker k' hk' l
    exact hlf n S V K hn hK hV F hF b u₁ u₂ hb hu hSFM hlen.U_le_sq hlen.posDef ψ y hψ
  have hlast : HasDerivMoments V 1 w (ENNReal.ofReal B₁r) f ∧
      HasDerivMoments V 1 w (ENNReal.ofReal B₁r) g := by
    rw [hf, hg, hLst, hB₁r]
    exact second_moments hF hd1 hK hκ0 hFb hlen hwsq hcB heBa hΛ0 hχ (fun x => (hli x).1)
      (fun x => (hli x).2) hff.measurable_grad hff.measurable_flux
      (fun k' hk' => hLF k' (by omega))
  have hDsec : ∀ z, ENNReal.ofReal ((w ^ 2 * w ^ 2)⁻¹) *
      lqNorm 1 (fun x => ENNReal.ofReal (D z x ^ 2)) V.law ≤ ENNReal.ofReal B₁r := by
    intro z
    have hmom := (hfmom n S V K hn hK hV F hF b u₁ u₂ hb hu).1
    have h1 := DiffCost.lintegral_sq_first_pot MeanPotential.proof hd2 hχ hff hLstpos
      (opNorm_nonneg _) (support_meanKernel hχ hLstpos) hmom (intVec z)
    have h2 : ∫⁻ x, ENNReal.ofReal (D z x ^ 2) ∂V.law ≤
        ENNReal.ofReal (opNorm Lst ^ 2 * ((2 * K) ^ Cfm * F.U ^ δ' * F.U)) := by
      rw [hD, hΦ]
      exact h1
    rw [hB₁r]
    exact second_first_pot hK hU1 hUw hcB1 heBb
      (hLstN.trans (mul_le_mul_of_nonneg_right hSFw
        (mul_nonneg (hKpos _).le (Real.sqrt_nonneg _)))) h2
  -- the higher moments
  obtain ⟨m, κ₀, hmass, hdecay⟩ := hdec n S V K hn hK hV F hF
  have hT := DiffCost.time_bounds hK hF.one_le hk
  obtain ⟨B₂, hB₂⟩ : ∃ B₂, B₂ = (2 * K * F.U) ^ Cp := ⟨_, rfl⟩
  have hB₂1 : 1 ≤ B₂ := by rw [hB₂]; exact Real.one_le_rpow h2KU1 hCp0
  have hLcond : ∀ L' ∈ insert Lst (none : Option (Mat d)).toFinset,
      L'.PosDef ∧ opNorm L' + opNorm L'⁻¹ ≤ (2 * K * F.U) ^ M₁ := by
    intro L' hL'
    have hLL : L' = Lst := by simpa using hL'
    subst hLL
    refine ⟨hLstpos, ?_⟩
    have h1 : opNorm L' ≤ (2 * K) ^ (E + 2 * κ) * F.U ^ (5 : ℝ) := by
      refine hLstN.trans ?_
      have h2 : √F.U = F.U ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      have h3 : (2 * K) ^ (E + κ) * F.U ^ (β + 1 / 2) * ((2 * K) ^ κ * √F.U) =
          (2 * K) ^ (E + 2 * κ) * F.U ^ (β + 1) := by
        rw [h2, mul_mul_mul_comm, ← Real.rpow_add h2K0, ← Real.rpow_add hU0]
        ring_nf
      refine (mul_le_mul_of_nonneg_right hSFle
        (mul_nonneg (hKpos _).le (Real.sqrt_nonneg _))).trans (h3.trans_le ?_)
      exact mul_le_mul_of_nonneg_left (hUp _ _ (by linarith)) (hKpos _).le
    have h2 : opNorm L'⁻¹ ≤ (2 * K) ^ (E + 2 * κ) * F.U ^ (5 : ℝ) := by
      refine (hLstI.trans (div_le_self (hKpos _).le hSF1)).trans ?_
      exact (hKp _ _ (by linarith)).trans
        (le_mul_of_one_le_right (hKpos _).le (Real.one_le_rpow hU1 (by norm_num)))
    refine (add_le_add h1 h2).trans ?_
    have h3 : (2 * K) ^ (E + 2 * κ) * F.U ^ (5 : ℝ) ≤ (2 * K * F.U) ^ (E + 2 * κ + 5) := by
      rw [Real.mul_rpow h2K0.le hU0.le]
      exact mul_le_mul (hKp _ _ (by linarith)) (hUp _ _ (by linarith)) (hUpos _).le (hKpos _).le
    have h4 : 2 * (2 * K * F.U) ^ (E + 2 * κ + 5) ≤ (2 * K * F.U) ^ M₁ := by
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h2KU1
        (show E + 2 * κ + 5 + 1 ≤ M₁ by rw [hM₁]; linarith))
      rw [Real.rpow_add h2KU0 (E + 2 * κ + 5) 1, Real.rpow_one, mul_comm]
      exact mul_le_mul_of_nonneg_left h2KU (Real.rpow_nonneg h2KU0.le _)
    linarith
  have hPM : ∀ (A' : Mat d), opNorm A' ≤ (2 * K * F.U) ^ M₁ → ∀ k' ≤ m₀ + d + 1,
      ∀ (J : Fin k' → Fin d) (y : Vec d),
      lqNorm p (fun x => ENNReal.ofReal (vecNormSq (coordDeriv A' J (f x) y))) V.law ≤
          ENNReal.ofReal B₂ ∧
      lqNorm p (fun x => ENNReal.ofReal (vecNormSq (coordDeriv A' J (g x) y))) V.law ≤
          ENNReal.ofReal B₂ ∧
      (k' = 0 → lqNorm p (fun x => ENNReal.ofReal
        (coordDeriv A' J (meanDiff χ none Lst (Φ x)) y ^ 2)) V.law ≤ ENNReal.ofReal B₂) := by
    intro A' hA' k' hk' J y
    have h := hpm' k' n S V K hn hK F m κ₀ _ hmass hT.1 hT.2 hdecay b u₁ u₂ hb hu none Lst 0 A'
      hLcond (by simp [IsSkewMat]) (fun _ => rfl) (by rwa [opNorm_zero', zero_add]) J y
      (Pi.single ⟨0, by omega⟩ 1) (by simp [vecNormSq, vecDot, Pi.single_apply])
    have hB : ENNReal.ofReal ((2 * K * F.U) ^ Cpm k') ≤ ENNReal.ofReal B₂ := by
      rw [hB₂]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h2KU1 (hCple k' hk'))
    rw [← hp] at h
    rw [hf, hg, hΦ]
    exact ⟨h.1.trans hB, h.2.1.trans hB, fun hk0 => (h.2.2.1 (Or.inr hk0)).trans hB⟩
  have h1M : opNorm (1 : Mat d) ≤ (2 * K * F.U) ^ M₁ :=
    X7.opNorm_one_le.trans (Real.one_le_rpow h2KU1 hM₁0)
  have hhigh : HasDerivMoments V p w (ENNReal.ofReal B₂) f ∧
      HasDerivMoments V p w (ENNReal.ofReal B₂) g := by
    have h1 : ∀ k' : ℕ, (1 : ℝ≥0∞) ≤ if k' = 0 then ENNReal.ofReal (w ^ 2) else 1 := by
      intro k'
      split
      · rw [ENNReal.one_le_ofReal]
        exact one_le_pow₀ hw1
      · exact le_rfl
    constructor
    · intro k' hk' J y
      exact (hPM 1 h1M k' (by omega) J y).1.trans (le_mul_of_one_le_left zero_le (h1 k'))
    · intro k' hk' J y
      exact (hPM 1 h1M k' (by omega) J y).2.1.trans (le_mul_of_one_le_left zero_le (h1 k'))
  have hDhigh : ∀ z, ENNReal.ofReal ((w ^ 2 * w ^ 2)⁻¹) *
      lqNorm p (fun x => ENNReal.ofReal (D z x ^ 2)) V.law ≤ ENNReal.ofReal B₂ := by
    intro z
    have h := (hPM 1 h1M 0 (Nat.zero_le _) (fun i => i.elim0) (intVec z)).2.2 rfl
    simp only [coordDeriv_zero] at h
    have h2 : ENNReal.ofReal ((w ^ 2 * w ^ 2)⁻¹) ≤ 1 := by
      rw [ENNReal.ofReal_le_one]
      exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hw1)
        (one_le_pow₀ hw1))
    rw [hD]
    exact (mul_le_mul' h2 h).trans_eq (one_mul _)
  -- the norm of the residual voltage
  obtain ⟨XG, hXG⟩ : ∃ XG, XG = (gConst d + 1) * B₁r := ⟨_, rfl⟩
  have hXG0 : 0 ≤ XG := by rw [hXG]; exact mul_nonneg (by linarith only [hg0]) hB₁0
  have hG1 : ∀ z, ∫⁻ x, Gz z x ∂V.law ≤ ENNReal.ofReal XG := by
    intro z
    have h := lqNorm_stripG_le (V := V) le_rfl hw1 hfs hfm hgs hgm hlast.1 hlast.2 (hDm z)
      (hDsec z) z
    rw [lqNorm_one, ← ENNReal.ofReal_mul hg0] at h
    rw [hGz]
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hXG]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB₁0
  have hXG1 : 1 ≤ XG := by
    rw [hXG, hB₁r]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hg0]) (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hcB1 (Real.one_le_rpow h2K1 heB0)) hUδ)
  have hG2 : ∀ z, lqNorm (1 + ζ) (Gz z) V.law ≤
      ENNReal.ofReal ((2 * K * F.U) ^ MG * XG) := by
    intro z
    have h := lqNorm_stripG_le (V := V) hp1.le hw1 hfs hfm hgs hgm hhigh.1 hhigh.2 (hDm z)
      (hDhigh z) z
    rw [← ENNReal.ofReal_mul hg0] at h
    rw [hζp, hGz]
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ (le_mul_of_one_le_right (Real.rpow_nonneg h2KU0.le _) hXG1)
    rw [hMG, Real.rpow_add h2KU0, hB₂, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_rpow_self hg0 h2KU) (Real.rpow_nonneg h2KU0.le _)
  -- the weights
  have hHm : ∀ z : Fin d → ℤ, Measurable fun x : Sample d S => V.weight (x z) := fun z =>
    hV.measurable_weight.comp (measurable_pi_apply z)
  have hHq : ∀ (q : ℝ) (z : Fin d → ℤ),
      Measurable fun x : Sample d S => ENNReal.ofReal (V.weight (x z) ^ q) := fun q z =>
    ((hHm z).pow_const q).ennreal_ofReal
  have hI4 : ∀ z, ∫⁻ x, ENNReal.ofReal (V.weight (x z) ^ kp) * Gz z x ∂V.law ≤
      ENNReal.ofReal ((2 * K) ^ CW * F.U ^ δ') * ENNReal.ofReal XG := fun z =>
    hW1 d S V K F.U hV hK1 hU1 z XG (Gz z) (hGzm z) (hG1 z) (hG2 z)
  have hI3 : ∀ z, ∫⁻ x, ENNReal.ofReal (V.weight (x z) ^ kp) ∂V.law ≤
      ENNReal.ofReal ((2 * K) ^ CW0 * F.U ^ δ') := by
    intro z
    have h := hW0 d S V K F.U hV hK1 hU1 z 1 (fun _ => 1) measurable_const (by simp) (by
      have e1 : lqNorm (1 + ζ) (fun _ : Sample d S => (1 : ℝ≥0∞)) V.law = 1 := by
        simp [lqNorm]
      rw [e1, Real.rpow_zero, mul_one, ENNReal.ofReal_one])
    simpa only [mul_one, ENNReal.ofReal_one] using h
  -- the flat load
  have hrefl : IsReduction V 𝔟.compare F F := by
    refine isReduction_refl (by linarith) hU1 ?_
    filter_upwards [hF.isNetwork] with x hx z using hx z
  obtain ⟨Gl, hGlZ⟩ := exists_faceLevels hF hrefl hchild
  obtain ⟨b', hb'⟩ : ∃ b' : Sample d S → Vec d → BlockVec d,
      b' = fun x v => (-1 : ℝ) • (ξ v • (f x v, g x v)) := ⟨_, rfl⟩
  have hb'm : ∀ y, Measurable fun x => b' x y := fun y => by
    rw [hb']
    exact (((hfm y).prodMk (hgm y)).const_smul (ξ y)).const_smul (-1 : ℝ)
  obtain ⟨XF, hXF⟩ : ∃ XF, XF = cX * (2 * K) ^ eX * F.U ^ δ' := ⟨_, rfl⟩
  have hcX0 : 0 ≤ cX := by linarith
  have hXF1 : 1 ≤ XF := by
    rw [hXF]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hcX1
      (Real.one_le_rpow h2K1 heX0)) hUδ
  have hXF0 : 0 < XF := by linarith
  have hXFU : 1 ≤ 2 * K * F.U * XF := one_le_mul_of_one_le_of_one_le h2KU1 hXF1
  have hderiv : ∀ Z : ℝ, (Z = F.U ∨ Z < F.U ∧ ∃ i : ℕ, Z = 2 ^ i) → ∀ k' ≤ m₀ + d + 1,
      ∀ (j : Fin k' → Fin d) (y : Vec d),
      let g' := fun x => ENNReal.ofReal
        (F.form (coordDeriv ((Gl Z).L β (1 / 2) E K) j (b' x) y))
      ∫⁻ x, g' x ∂V.law ≤ ENNReal.ofReal XF ∧
        lqNorm (1 + ζ) g' V.law ≤ ENNReal.ofReal ((2 * K * F.U) ^ MF * XF) := by
    intro Z hZ k' hk' j y g'
    obtain ⟨hGU, hGlev, hGred⟩ := hGlZ Z hZ
    set H := Gl Z with hH
    set A' : Mat d := H.L β (1 / 2) E K with hA'
    have hHU1 : 1 ≤ H.U := hGlev.one_le
    have hHU0 : 0 < H.U := by linarith
    have hHF : H.U ≤ F.U := hGred.le
    have h6 := (htwo0 β E hsh hE n S V K hn hK hV H H hGlev rfl).2.2.2.2.2
    rw [← hA'] at h6
    have hHpow : H.U ^ (β + 1 / 2) ≤ F.U ^ (β + 1 / 2) :=
      Real.rpow_le_rpow hHU0.le hHF (by linarith)
    have hA'w : opNorm A' ≤ w := by
      rw [hw]
      exact h6.trans (mul_le_mul (hKp _ _ ((by linarith : C₂ + E ≤ C₂ + E + κ).trans hCw)) hHpow
        (Real.rpow_nonneg hHU0.le _) (hKpos _).le)
    have hA'M : opNorm A' ≤ (2 * K * F.U) ^ M₁ := by
      have h1 : H.U ^ (β + 1 / 2) ≤ F.U ^ M₁ :=
        hHpow.trans (hUp _ _ (by rw [hM₁]; linarith))
      have h3 : (2 * K) ^ (C₂ + E) ≤ (2 * K) ^ M₁ := hKp _ _ (by rw [hM₁]; linarith)
      refine h6.trans ((mul_le_mul h3 h1 (Real.rpow_nonneg hHU0.le _) (hKpos _).le).trans_eq ?_)
      rw [Real.mul_rpow h2K0.le hU0.le]
    have hb'x : ∀ x, b' x = fun v => (-1 : ℝ) • (ξ v • (f x v, g x v)) := fun x => by rw [hb']
    have hchain1 : IsChainBelow V 𝔟.compare c 1 F H := ⟨H, hGlev, hGred, rfl⟩
    have h1H := htwo1 β E hsh hE n S V K hn hK hV F H hF hchain1
    have haL : opNorm (Lst⁻¹ * A') ≤ (2 * K) ^ (2 * C₃) := by
      have h2 := h1H.2.1
      have h3 := h1H.2.2.2.1
      rw [hLst, hA']
      refine h3.trans ?_
      have h4 : (H.U / F.U) ^ β ≤ 1 := Real.rpow_le_one (div_nonneg hHU0.le hU0.le)
        ((div_le_one hU0).2 hHF) (by linarith)
      have h5 : H.radius β (1 / 2) E K / F.radius β (1 / 2) E K ≤ (2 * K) ^ C₃ :=
        h2.trans (mul_le_of_le_one_right (hKpos _).le h4)
      refine (mul_le_mul_of_nonneg_left h5 (hKpos _).le).trans_eq ?_
      rw [← Real.rpow_add h2K0, two_mul C₃]
    constructor
    · have e1 : g' = fun x => ENNReal.ofReal (F.form (coordDeriv A' j
          (fun v => (-1 : ℝ) • (ξ v • (kernelMean χ Lst (minGrad b u₁ u₂ x) v,
            kernelMean χ Lst (minFlux F ρ b u₁ u₂ x) v))) y)) := by
        funext x
        simp only [g', hb', hf, hg]
        rfl
      rw [e1]
      exact load_deriv_mean (Clf := Clf) (δ' := δ') hF hd1 hK
        (mul_nonneg zero_le_two hC₃) hΛ0 hχ hLstpos hξ hw0 A' hA'w haL (fun x => (hli x).1)
        (fun x => (hli x).2) hff.measurable_grad hff.measurable_flux
        (h := m₀ + d + 1) (hLst ▸ hLF) hk' j y (by rw [hXF, hcX, heX, hLC])
    · have e1 : g' = fun x => ENNReal.ofReal (F.form (coordDeriv A' j
          (fun v => (-1 : ℝ) • (ξ v • (f x v, g x v))) y)) := by
        funext x
        simp only [g', hb']
        rfl
      rw [hζp, e1]
      exact load_deriv_high hF hd1 hK hκ0 hCp0 hp1.le hFb hξ hw0 A' hA'w hfs hgs hfm hgm
        (fun i hi q y' => hB₂ ▸ ⟨(hPM A' hA'M i hi q y').1, (hPM A' hA'M i hi q y').2.1⟩)
        hk' j y (by rw [hMF, hLC1]) hXFU
  have hFLc := hFL n S V K hn hK hV F hF F.U Gl hU1 le_rfl
  dsimp only at hFLc
  have hb'0 : ∀ x y, (∀ i, z₀ i - 1 / 2 + 6 * w ≤ y i ∧ y i ≤ z₀ i + L - 1 / 2 - 6 * w) →
      b' x y = 0 := by
    intro x y hy
    rw [hb']
    have h0 : ξ y = 0 := hξ.eq_zero y hy
    simp only [h0, zero_smul, smul_zero]
  have hb's : ∀ x, ContDiff ℝ (m₀ + d + 1) (b' x) := fun x => by
    rw [hb']
    have h1 : ContDiff ℝ ∞ fun v => (-1 : ℝ) • (ξ v • (f x v, g x v)) :=
      (hξ.contDiff.smul ((hfs x).prodMk (hgs x))).const_smul (-1 : ℝ)
    exact h1.of_le (by exact_mod_cast le_top)
  obtain ⟨y, h, hym, hhm, hcorr, hload⟩ := hFLc (fun Z hZ => hGlZ Z hZ) z₀ L (6 * w) XF b' hL
    (by linarith) hXF0 hb'm hb's hb'0 (fun Z hZ k' hk' j y hy => hderiv Z hZ k' hk' j y)
  refine ⟨y, h, ⟨hym, hhm, hcorr⟩, ?_⟩
  -- the bound in one sample
  set T := nearCells z₀ L (6 * w + 6) with hTdef
  obtain ⟨Q1, hQ1⟩ : ∃ Q1 : (Fin d → ℤ) → Sample d S → ℝ≥0∞, Q1 = fun z x =>
      ENNReal.ofReal (V.weight (x z) ^ (0 : ℝ) * centeredPrice F.U (F.field x z)
        (fun a => kernelMean ρ 1 ξ (intVec z + a.point) *
          ((X x).v (glue z a) - (X x).cellValue z))
        fun a => kernelMean ρ 1 ξ (intVec z + a.point) * (X x).H z a) := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ Q2 : (Fin d → ℤ) → Sample d S → ℝ≥0∞, Q2 = fun z x =>
      ENNReal.ofReal (V.weight (x z) ^ (0 : ℝ) * centeredPrice F.U (F.field x z)
        (fun a => (ξ (intVec z) - kernelMean ρ 1 ξ (intVec z + a.point)) * cellFlatVolt b.1 a)
        fun a => (ξ (intVec z) - kernelMean ρ 1 ξ (intVec z + a.point)) * flatCurrent b.2 a +
          (X x).shift z a) := ⟨_, rfl⟩
  have hQ : ∀ z, (AEMeasurable (Q1 z) V.law ∧
        ∫⁻ x, Q1 z x ∂V.law ≤ lossFactor K F.U Clp δ' * ENNReal.ofReal (Θ ^ 2)) ∧
      AEMeasurable (Q2 z) V.law ∧
        ∫⁻ x, Q2 z x ∂V.law ≤ lossFactor K F.U Clp δ' * ENNReal.ofReal (Θ ^ 2 * F.U / w ^ 2) := by
    intro z
    have h0 := hlp n S V K hn hK F m κ₀ _ hmass hT.1 hT.2 hdecay b u₁ u₂ hb hu N
      (fun i => (G i).L β (1 / 2) E K) (fun i _ => (G i).Km) w Θ ξ hsw hΘ0 hsmooth z z
      (by simp [latticeBox])
    rw [hQ1, hQ2]
    exact h0
  obtain ⟨a3, ha3⟩ : ∃ a3 : ℝ≥0∞, a3 = ENNReal.ofReal (c3 * (2 * K) ^ e) := ⟨_, rfl⟩
  obtain ⟨a4, ha4⟩ : ∃ a4 : ℝ≥0∞, a4 = ENNReal.ofReal c4 := ⟨_, rfl⟩
  obtain ⟨Lz, hLz⟩ : ∃ Lz : (Fin d → ℤ) → Sample d S → ℝ≥0∞, Lz = fun z x =>
      ENNReal.ofReal (V.weight (x z) ^ (1 : ℝ)) * loadPrice F x (b' x) (y x) (h x) z := ⟨_, rfl⟩
  obtain ⟨Nz, hNz⟩ : ∃ Nz : (Fin d → ℤ) → Sample d S → ℝ≥0∞, Nz = fun z x =>
      Q1 z x + Q2 z x + a3 * ENNReal.ofReal (V.weight (x z) ^ kp) +
        a4 * (ENNReal.ofReal (V.weight (x z) ^ kp) * Gz z x) := ⟨_, rfl⟩
  have hzt : ∀ᵐ x ∂V.law, ∀ z, IsZeroTotal (h x z) := by
    filter_upwards [hcorr] with x hx z
    exact hx.isCurrentField.1 z
  have hLzm : ∀ z, AEMeasurable (Lz z) V.law := fun z => by
    rw [hLz]
    exact (hHq 1 z).aemeasurable.mul (X3.aemeasurable_loadPrice hF hb'm hym hhm hzt z)
  have hNzm : ∀ z, AEMeasurable (Nz z) V.law := fun z => by
    rw [hNz]
    exact (((hQ z).1.1.add (hQ z).2.1).add ((hHq kp z).aemeasurable.const_mul _)).add
      (((hHq kp z).mul (hGzm z)).aemeasurable.const_mul _)
  obtain ⟨gg, hgg⟩ : ∃ gg : Sample d S → ℝ≥0∞, gg = fun x =>
      5 * (∑ z ∈ T, Nz z x + ∑ z ∈ cubeCells z₀ L, Lz z x) := ⟨_, rfl⟩
  have hggm : AEMeasurable gg V.law := by
    rw [hgg]
    exact ((Finset.aemeasurable_fun_sum _ fun z _ => hNzm z).add
      (Finset.aemeasurable_fun_sum _ fun z _ => hLzm z)).const_mul _
  refine hasCost_of_ae (g := gg) hggm ?_ ?_
  swap
  · -- the sample
    filter_upwards [(hcell n S V K hn hK hV F hF).1, hzt] with x hx hzx
    have hPhi : (X x).Φ = Φ x := by rw [hΦ]; rfl
    have hLlast : (X x).L (Fin.last N) = Lst := by
      change (G (Fin.last N : ℕ)).L β (1 / 2) E K = Lst
      rw [Fin.val_last, hG.last, hLst]
    have hMP : (X x).meanPot = kernelMean χ Lst (Φ x) := by
      change kernelMean χ ((X x).L (Fin.last N)) (X x).Φ = _
      rw [hLlast, hPhi]
    have hMF' : (X x).meanFlux = g x := by
      change kernelMean χ ((X x).L (Fin.last N)) (minFlux F ρ b u₁ u₂ x) = _
      rw [hLlast, hg]
    have hGMP : vecGrad (X x).meanPot = f x := by rw [hMP, hgrad]
    have hsm : IsSmoothAt w Θ (X x).θ := hsmooth
    have hcellz : ∀ z ∈ cubeCells z₀ L,
        ENNReal.ofReal (centeredPrice F.U (F.field x z)
          (fun a => (X x).stripVolt z a - (X x).slopeVolt z a + cellVolt (y x) z a)
          (fun a => (X x).stripCurrent z a - (X x).slopeCurrent z a + h x z a)) ≤
        5 * ((if z ∈ T then Nz z x else 0) + Lz z x) := by
      intro z hz
      obtain ⟨hH1, hreg'⟩ := hx z
      have hLzz : ENNReal.ofReal (centeredPrice F.U (F.field x z)
          (fun a => cellFlatVolt (b' x (intVec z)).1 a + cellVolt (y x) z a)
          (fun a => flatCurrent (b' x (intVec z)).2 a + h x z a)) ≤ Lz z x := by
        rw [hLz]
        exact flat_le_load F x (b' x) (y x) (h x) z hH1 (hzx z)
      by_cases hzT : z ∈ T
      swap
      · rw [ite_eq_right hzT, zero_add]
        have h0 := eq_zero_of_far hξ hz (hTdef ▸ hzT)
        have hξz : ξ (intVec z) = 0 := (h0 _ fun i => by
          simp only [intVec, sub_self, abs_zero]
          norm_num).1
        have hb0 : b' x (intVec z) = 0 := by
          rw [hb']
          simp only [hξz, zero_smul, smul_zero]
        obtain ⟨e1, e2⟩ := cell_far (X x) hρ hξ.contDiff.continuous z h0 (y x) (h x z) hb0
        rw [e1, e2]
        exact hLzz.trans (le_mul_of_one_le_left zero_le (by norm_num))
      rw [ite_eq_left hzT]
      have hs : ∑ k', (chainTerm (X x).L (X x).K k').sign * (X x).termPot k' (intVec z) =
          (X x).Φ (intVec z) - (X x).meanPot (intVec z) :=
        sum_termPot hd2 (X x) hχ hLpos (by rw [hPhi]; exact (hΦc x).locallyIntegrable) _
      have hbb : vecNormSq (X x).a + vecNormSq (X x).c ≤ (2 * K) ^ e * F.U := by
        have h1 := (hcell n S V K hn hK hV F hF).2 b
        rw [hb, mul_one] at h1
        exact h1
      have hnear := cell_near hreg'.isNetwork hreg'.isIrreducible (X x) z (y x) (h x z) hd2 hH1
        h2K0 hkp0 hcF (hprice n F.U (V.weight (x z)) hU1 hH1 _ hreg') (hface n) hρ hsm hw0 hΘ0
        hwsq hbb (hMP ▸ hPsm x) (hGMP ▸ hfs x) (hMF' ▸ hgs x) hc3.symm hc4.symm hs
      refine hnear.trans (mul_le_mul_right ?_ _)
      rw [hNz]
      dsimp only
      refine add_le_add (add_le_add (add_le_add (add_le_add (le_of_eq ?_) (le_of_eq ?_))
        (le_of_eq ?_)) (le_of_eq ?_)) ?_
      · rw [hQ1]
        dsimp only
        rw [Real.rpow_zero, one_mul]
        rfl
      · rw [hQ2]
        dsimp only
        rw [Real.rpow_zero, one_mul]
        rfl
      · rw [ha3]
      · have hDz : D z x = (X x).Φ (intVec z) - (X x).meanPot (intVec z) := by
          rw [hD, hPhi, hMP]
          rfl
        rw [ha4, hGz]
        dsimp only
        rw [hDz, hGMP, hMF']
      · have e1 : (b' x (intVec z)).1 =
            -((X x).θ (intVec z) • vecGrad (X x).meanPot (intVec z)) := by
          rw [hb', hGMP]
          change (-1 : ℝ) • (ξ (intVec z) • f x (intVec z)) = -(ξ (intVec z) • f x (intVec z))
          rw [neg_one_smul]
        have e2 : (b' x (intVec z)).2 = -((X x).θ (intVec z) • (X x).meanFlux (intVec z)) := by
          rw [hb', hMF']
          change (-1 : ℝ) • (ξ (intVec z) • g x (intVec z)) = -(ξ (intVec z) • g x (intVec z))
          rw [neg_one_smul]
        rw [← e1, ← e2]
        exact hLzz
    refine (Finset.sum_le_sum hcellz).trans_eq ?_
    rw [hgg, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_mem]
    have hTsub : cubeCells z₀ L ∩ T = T :=
      Finset.inter_eq_right.2 (nearCells_subset _ _ _)
    rw [hTsub]
  · -- the mean
    rw [hgg, hNz, ha3, ha4]
    have hload' : ∫⁻ x, ∑ z ∈ cubeCells z₀ L, Lz z x ∂V.law ≤ lossFactor K F.U CF δ' *
        ENNReal.ofReal ((F.U ^ (β + 1 / 2) + 6 * w * F.U / F.U) *
          (cX * (2 * K) ^ eX * F.U ^ δ') * (L : ℝ) ^ (d - 1)) := by
      rw [hLz, ← hXF]
      exact hload
    have hI4' : ∀ z, ∫⁻ x, ENNReal.ofReal (V.weight (x z) ^ kp) * Gz z x ∂V.law ≤
        ENNReal.ofReal ((2 * K) ^ CW * F.U ^ δ') *
          ENNReal.ofReal ((gConst d + 1) * cB * (2 * K) ^ eB * F.U ^ δ') := by
      have e1 : XG = (gConst d + 1) * cB * (2 * K) ^ eB * F.U ^ δ' := by
        rw [hXG, hB₁r]
        ring
      rw [← e1]
      exact hI4
    have hcard : ((nearCells z₀ L (6 * w + 6)).card : ℝ) ≤ 26 * d * w * (L : ℝ) ^ (d - 1) := by
      refine (card_nearCells_le z₀ L (by linarith only [hw1])).trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have h1 : 6 * w + 6 + 1 ≤ 13 * w := by linarith only [hw1]
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * d by positivity)
      linarith only [h2]
    exact total_bound (Et := Et) (CW := CW) (eB := eB) (CF := CF) (eX := eX) (CW0 := CW0)
      (Clp := Clp) (e := e) (Ct := Ct) (C := C) (c3 := c3) (c4 := c4) (c5 := (gConst d + 1) * cB)
      (cX := cX) (Θ := Θ) (δ' := δ') (β := β) V.law (T := T) (cube := cubeCells z₀ L)
      (Hq := fun z x => ENNReal.ofReal (V.weight (x z) ^ kp)) h2K hU1 hw1U hw1 hwsq hδ'0.le
      (by rw [hδ']; linarith only [hδ]) hc30 hc40
      (mul_nonneg (by linarith only [hg0]) hcB0) hcX0 (by positivity) hCt
      (by rw [hEt]; linarith only [he0, hCW0, hCW, heB0, hCF, heX0])
      (by rw [hEt]; linarith only [hClp, hCW, heB0, hCF, heX0])
      (by rw [hEt]; linarith only [hClp, he0, hCW0, hCF, heX0])
      (by rw [hEt]; linarith only [hClp, he0, hCW0, hCW, heB0])
      (by rw [hC]; linarith only []) hQ (hHq kp) hGzm hI3 hI4' hLzm hload' hcard

end HDHC.H13
