module

public import HDHC.Proofs.Compact.Closing
public import HDHC.Proofs.Compact.DifferenceCost.Fields
public import HDHC.Proofs.Compact.DifferenceCost.First
public import HDHC.Proofs.Compact.LocalPriceMeans
public import HDHC.Proofs.Exterior.FaceLoads
public import HDHC.Proofs.Exterior.StripLocal.Cell
public import HDHC.Proofs.Exterior.StripLocal.Deriv
public import HDHC.Proofs.Exterior.StripLocal.Second
public import HDHC.Proofs.Exterior.StripLocal.Total
public import HDHC.Statements.Exterior.LastFields

/-!
# The local terms and the last pair of a strip, for normalized loads

Helper of `StripLocal.Stmt`. The load is taken with `𝒢_U(b) = 1`.

In one sample the pair of a strip without the first slope is, cell by cell, the sum of the first
  pair,
the second pair minus the flat pair of the difference, the residual voltage with the face error, the
flat pair of `b' = -ξ (PF, PJ)` and a constant; it vanishes far from the faces up to the correction.
The first two pairs are priced by `LocalPriceMeans`, the third by the second bound of C11a, the
fourth by the moments of the derivatives of `(PF, PJ)` (`LastFields` and `PotentialMoments`), and
  the
flat pair is corrected on the cube by `FaceLoads`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff
open HDHC.X6 (exists_cellPrice exists_cellData nearCells nearCells_subset)

namespace HDHC.X7

open TrialLoad HDHC.MeanPotential

variable {d n : ℕ}

/-- `StripLocal.Stmt` for the loads with `𝒢_U(b) = 1`. -/
def Normalized : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (m₀ : ℕ), 4 ≤ d → 2000 ≤ 𝔟.compare →
    IsThreshold d 𝔟 E₀ → 2 ≤ m₀ → CompactBound d 𝔟 E₀ Exterior.bet (1 / 4) m₀ →
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N₁ : ℕ) (c E : ℝ), N₀ ≤ N₁ →
    1 ≤ c → E₀ (1 / 4) c ≤ E → ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (Cw : ℝ) (M : ℕ → ℝ) (δ : ℝ), C₁ ≤ Cw →
    0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      HasChildren 𝔟 (LevelClass.all d) c V K F → (2 * K) ^ C ≤ F.U →
      ∀ (G : ℕ → Level d n S) (i₀ : ℕ), IsStripChain 𝔟 V c E K N₁ F G i₀ →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ → ∀ (z₀ : Fin d → ℤ) (L : ℕ)
        (ξ : Vec d → ℝ), 1 ≤ L →
      let w := (2 * K) ^ Cw * F.U ^ (1 - Exterior.eta / 8)
      IsStrip z₀ L w M ξ →
      let X := stripCut F ρ χ ξ b u₁ u₂ E K N₁ G i₀
      ∃ (y : Sample d S → Contact d n → ℝ) (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
        IsCubeCorrection V z₀ L y h ∧
        HasCost V F z₀ L
          (fun x z a => (X x).stripVolt z a - (X x).slopeVolt z a + cellVolt (y x) z a)
          (fun x z a => (X x).stripCurrent z a - (X x).slopeCurrent z a + h x z a)
          (lossFactor K F.U C δ * ENNReal.ofReal (w * (L : ℝ) ^ (d - 1)))

theorem normalized (hfields : LastFields.Stmt) : Normalized := by
  intro d 𝔟 E₀ m₀ hd h𝔟 hE₀ hm₀ hCB ρ χ hρ hχ
  refine ⟨1, le_rfl, fun N₁ c E _ hc hE => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd3 : 3 ≤ d := by omega
  have hsh : IsShape Exterior.bet (1 / 4) := by
    constructor <;> norm_num [Exterior.bet, Exterior.eps]
  have hE0 : 0 ≤ E := (hE₀.nonneg _ _).trans hE
  have h3d : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  -- the constants of the class
  obtain ⟨s, k, C₀, δ₁, cw, hk, hδ₁, -, hdec⟩ := LevelDecay.proof d 𝔟 c (1 / 4) 5 hd3 hc
    (by norm_num) (lt_min (by norm_num) (by linarith only [h3d]))
    (by rw [div_lt_iff₀ (by linarith only [h3d])]; linarith only [h3d])
  obtain ⟨κ, hκ0, hκ⟩ := DiffCost.exists_levelBounds LevelDecay.proof d 𝔟 c hd3 hc
  obtain ⟨c₁, e, hc₁, he0, hcell⟩ := exists_cellData 𝔟 hd3 hc
  obtain ⟨kp, hkp, hprice⟩ := exists_cellPrice hd1 c₁
  obtain ⟨cF, hcF, hface⟩ := exists_currentNormSq_faceError_le d hd1
  obtain ⟨C₂, hC₂, htwo0⟩ := hE₀.two_levels (1 / 4) c 0 le_rfl (by norm_num) hc
  obtain ⟨C₃, hC₃, htwo1⟩ := hE₀.two_levels (1 / 4) c 1 le_rfl (by norm_num) hc
  obtain ⟨p₁, hp₁, hpm⟩ := PotentialMoments.proof d 𝔟 s c (1 / 4) C₀ δ₁ (k + 5) cw hd3 hc
    (by norm_num) hδ₁
  refine ⟨C₂ + E, add_nonneg hC₂ hE0, fun Cw M δ hCw hδ => ?_⟩
  have hCw0 : 0 ≤ Cw := (add_nonneg hC₂ hE0).trans hCw
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = δ / 4 := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := by rw [hδ']; linarith only [hδ]
  obtain ⟨p, hp⟩ : ∃ p, p = p₁ / 2 := ⟨_, rfl⟩
  have hp1 : 1 < p := by rw [hp]; linarith only [hp₁]
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = p - 1 := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by rw [hζ]; linarith only [hp1]
  have hζp : 1 + ζ = p := by rw [hζ]; ring
  -- the kernels
  obtain ⟨Λ, hΛ1, hker⟩ := (KernelDerivative.proof d χ hd1 hχ.contDiff
    (hasCompactSupport_bump hχ) hχ.support).2 (m₀ + d + 1) (m₀ + d + 2)
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ1
  obtain ⟨Clp, hClp, hlp⟩ := LocalPriceMeans.proof d 𝔟 s c (1 / 4) C₀ δ₁ (k + 5) cw hd3 hc
    (by norm_num) hδ₁ ρ χ hρ hχ 0 0 δ' le_rfl hδ'0
  obtain ⟨Clf, hClf, hlf⟩ := hfields d 𝔟 E₀ m₀ hd h𝔟 hE₀ hm₀ hCB ρ hρ c E 2 δ' hc hE hδ'0
  obtain ⟨Cfm, hCfm, hfmom⟩ := DiffCost.exists_fieldMoments LevelDecay.proof FieldBounds.proof
    FieldRegularity.proof d 𝔟 c hd3 hc ρ hρ δ' hδ'0
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = E + 2 * κ + C₂ + 3 := ⟨_, rfl⟩
  have hM₁0 : 0 ≤ M₁ := by rw [hM₁]; linarith only [hE0, hκ0, hC₂]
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
  have hcX1 : 1 ≤ cX := by rw [hcX]; linarith only [hLC0]
  obtain ⟨eX, heX⟩ : ∃ eX, eX = 6 * C₃ * ((m₀ + d + 1 : ℕ) : ℝ) + Clf := ⟨_, rfl⟩
  have heX0 : 0 ≤ eX := by
    rw [heX]
    exact add_nonneg (mul_nonneg (by linarith only [hC₃]) (Nat.cast_nonneg _)) hClf
  obtain ⟨MF, hMF⟩ : ∃ MF, MF = 6 * LC1 + 3 * κ + Cp + 2 := ⟨_, rfl⟩
  have hMF0 : 0 ≤ MF := by rw [hMF]; linarith only [hLC10, hκ0, hCp0]
  obtain ⟨CF, hCF, hFL⟩ := FaceLoads.proof d 𝔟 E₀ Exterior.bet (1 / 4) m₀ hd3 h𝔟 hE₀ hsh hm₀ hCB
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
  obtain ⟨eB, heB⟩ : ∃ eB, eB = Clf + κ * (2 * d + 3) + (2 * (E + 2 * κ + 1) + Cfm) := ⟨_, rfl⟩
  have heBa : Clf + κ * (2 * d + 3) ≤ eB := by
    rw [heB]; linarith only [hE0, hκ0, hCfm]
  have heBb : 2 * (E + 2 * κ + 1) + Cfm ≤ eB := by
    rw [heB]
    have : 0 ≤ κ * (2 * (d : ℝ) + 3) := mul_nonneg hκ0 (by positivity)
    linarith only [this, hClf]
  have heB0 : 0 ≤ eB := le_trans (by linarith only [hE0, hκ0, hCfm]) heBb
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = |M 0| + |M 1| + |M 2| := ⟨_, rfl⟩
  have hΘ0 : 0 ≤ Θ := by rw [hΘ]; positivity
  obtain ⟨c3, hc3⟩ : ∃ c3, c3 = kp * (4 * (d : ℝ) ^ 4 + 9 / 2 * d ^ 3) * Θ ^ 2 := ⟨_, rfl⟩
  have hkp0 : 0 ≤ kp := by linarith only [hkp]
  have hc30 : 0 ≤ c3 := by rw [hc3]; positivity
  obtain ⟨c4, hc4⟩ : ∃ c4, c4 = kp * (4 * (d : ℝ) ^ 4 + cF) * Θ ^ 2 := ⟨_, rfl⟩
  have hc40 : 0 ≤ c4 := by rw [hc4]; positivity
  obtain ⟨Ct, hCt⟩ : ∃ Ct, Ct = 5 * (22 * d * (2 * Θ ^ 2 + c3 + c4 * ((gConst d + 1) * cB)) +
      5 * cX) := ⟨_, rfl⟩
  have hCt0 : 0 ≤ Ct := by
    rw [hCt]
    have h1 : 0 ≤ c4 * ((gConst d + 1) * cB) := mul_nonneg hc40 (mul_nonneg (by linarith only [hg0])
      (by linarith only [hcB1]))
    have h2 : 0 ≤ 22 * (d : ℝ) * (2 * Θ ^ 2 + c3 + c4 * ((gConst d + 1) * cB)) :=
      mul_nonneg (by positivity) (add_nonneg (add_nonneg (by positivity) hc30) h1)
    linarith only [h2, hcX1]
  obtain ⟨Et, hEt⟩ : ∃ Et, Et = Clp + e + CW0 + CW + eB + CF + eX := ⟨_, rfl⟩
  have hEt0 : 0 ≤ Et := by rw [hEt]; linarith only [hClp, he0, hCW0, hCW, heB0, hCF, heX0]
  obtain ⟨C, hC⟩ : ∃ C, C = Et + Ct + (E + κ + 1) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; linarith only [hEt0, hCt0, hE0, hκ0]
  refine ⟨C, hC0, ?_⟩
  intro n S _ _ V K hn hK hV F hF hchild hUC G i₀ hchain b u₁ u₂ hb hu z₀ L ξ hL w hξ X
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
  obtain ⟨W, hWdef⟩ : ∃ W, W = G N₁ := ⟨_, rfl⟩
  have hWL : IsLevel V c W := hWdef ▸ hchain.level N₁ le_rfl
  have hred : IsReduction V 𝔟.compare W F := hWdef ▸ hchain.reduction
  have hWU : W.U = F.U ^ (1 - Exterior.eta) := hWdef ▸ hchain.top
  have hW1' : 1 ≤ W.U := hWL.one_le
  have hW0' : 0 < W.U := by linarith only [hW1']
  have hFb := hκ n S V K hn hK hV F hF
  have hWb := hκ n S V K hn hK hV W hWL
  obtain ⟨SF, hSF⟩ : ∃ SF, SF = F.radius Exterior.bet (1 / 4) E K := ⟨_, rfl⟩
  obtain ⟨SW, hSW⟩ : ∃ SW, SW = W.radius Exterior.bet (1 / 4) E K := ⟨_, rfl⟩
  obtain ⟨ns, hns⟩ : ∃ ns, ns = 2 ^ i₀ * SW := ⟨_, rfl⟩
  obtain ⟨hSFlow, -, -⟩ := hE₀.one_level Exterior.bet (1 / 4) c E hsh hc hE n S V K hn hK hV F hF
  obtain ⟨hSFlow, -, -⟩ := hE₀.one_level Exterior.bet (1 / 4) c E hsh hc hE n S V K hn hK hV F hF
  rw [← hSF] at hSFlow
  have hSF0 : 0 < SF := lt_of_lt_of_le (hUpos _) hSFlow
  have hnslow : SF * F.U ^ (Exterior.sig / 2) ≤ ns := by
    rw [hns, hSF, hSW, hWdef]
    exact hchain.le_last
  have hnsup : ns ≤ 2 * (SF * F.U ^ (Exterior.sig / 2)) := by
    rw [hns, hSF, hSW, hWdef]
    exact hchain.last_le
  have hSWns : W.radius Exterior.bet (1 / 4) E K ≤ ns := by
    rw [← hSW, hns]
    refine le_mul_of_one_le_left ?_ (one_le_pow₀ one_le_two)
    rw [hSW]
    exact mul_nonneg (mul_nonneg (hKpos _).le (Real.rpow_nonneg hW0'.le _))
      (Real.rpow_nonneg (opNorm_nonneg _) _)
  have hKU : (2 * K) ^ (E + κ + 1) ≤ F.U := (hKp _ _
    (by rw [hC]; linarith only [hEt0, hCt0])).trans hUC
  have hlen : LastLength K κ E F W ns := by
    rw [hSF] at hSFlow hnslow hnsup
    exact lastLength hd1 hK hκ0 hU1 hFb hWb hW1' hred.le hF.posDef_M.posSemidef hSFlow hnslow
      hnsup hKU
  -- the last mean
  obtain ⟨Lst, hLst⟩ : ∃ Lst, Lst = stripMean E K N₁ G (Fin.last (N₁ + i₀)) := ⟨_, rfl⟩
  have hLsteq : Lst = ns • W.A := by rw [hLst, stripMean_last, hns, hSW, hWdef]
  have hLpos := posDef_stripMean hE₀ hd3 hc hE hn hK hV hchain
  have hLstpos : Lst.PosDef := hLsteq ▸ hlen.posDef
  have hLstN : opNorm Lst ≤ (2 * K) ^ (E + 2 * κ + 1) * F.U ^ (13 / 10 : ℝ) :=
    hLsteq ▸ hlen.norm_le
  have hLstI' : opNorm Lst⁻¹ ≤ (2 * K) ^ κ := by
    rw [hLsteq]
    exact hlen.norm_inv_le.trans (div_le_self (hKpos _).le hlen.one_le)
  -- the width
  have hw1U : F.U ^ (1 - Exterior.eta / 8) ≤ w :=
    le_mul_of_one_le_left (hUpos _).le (Real.one_le_rpow h2K1 hCw0)
  have hw1 : 1 ≤ w :=
    (Real.one_le_rpow hU1 (by norm_num [Exterior.eta])).trans hw1U
  have hw0 : 0 < w := by linarith only [hw1]
  have hwsq : F.U ≤ w ^ 2 := by
    have h1 : F.U ^ (1 / 2 : ℝ) ≤ w :=
      (hUp _ _ (by norm_num [Exterior.eta])).trans hw1U
    have h2 := pow_le_pow_left₀ (hUpos _).le h1 2
    rw [← Real.rpow_natCast (F.U ^ (1 / 2 : ℝ)), ← Real.rpow_mul hU0.le] at h2
    norm_num at h2
    exact h2
  have hsw : √F.U ≤ w := by
    rw [Real.sqrt_le_left hw0.le]
    exact hwsq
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
  have hcB0 : 0 ≤ cB := by linarith only [hcB1]
  have hB₁0 : 0 ≤ B₁r := by
    rw [hB₁r]
    exact mul_nonneg (mul_nonneg hcB0 (hKpos _).le) (hUpos _).le
  have hUδ : 1 ≤ F.U ^ δ' := Real.one_le_rpow hU1 hδ'0.le
  have hLF : ∀ k' : ℕ, k' ≤ m₀ + d + 1 → ∀ (l : Fin k' → Fin d) (y : Vec d),
      let ψ := fun v => Λ⁻¹ * coordDeriv 1 l χ v
      LastBounds V K Clf δ' E ns F W (fun x => kernelMean ψ (ns • W.A) (minGrad b u₁ u₂ x) y)
        (fun x => kernelMean ψ (ns • W.A) (minFlux F ρ b u₁ u₂ x) y) := by
    intro k' hk' l y ψ
    have hψ : IsKernel (m₀ + d + 2) ψ := hker k' hk' l
    exact hlf n S V K hn hK hV F W hF hWL hred hWU b u₁ u₂ hb hu ns ψ y hψ hSWns hlen.le_sq
  have hlast : HasDerivMoments V 1 w (ENNReal.ofReal B₁r) f ∧
      HasDerivMoments V 1 w (ENNReal.ofReal B₁r) g := by
    rw [hf, hg, hLsteq, hB₁r]
    exact second_moments hd1 hK hκ0 hU1 hW0' hWb hlen hwsq hcB heBa hΛ0 hχ (fun x => (hli x).1)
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
    exact second_first_pot hK hU1 hw1U hcB1 heBb hLstN h2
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
    have h1 : opNorm L' ≤ (2 * K) ^ (E + 2 * κ + 1) * F.U ^ (2 : ℝ) :=
      hLstN.trans (mul_le_mul_of_nonneg_left (hUp _ _ (by norm_num)) (hKpos _).le)
    have h2 : opNorm L'⁻¹ ≤ (2 * K) ^ (E + 2 * κ + 1) * F.U ^ (2 : ℝ) :=
      (hLstI'.trans (hKp _ _ (by linarith only [hE0, hκ0]))).trans
        (le_mul_of_one_le_right (hKpos _).le (Real.one_le_rpow hU1 (by norm_num)))
    refine (add_le_add h1 h2).trans ?_
    have h3 : (2 * K) ^ (E + 2 * κ + 1) * F.U ^ (2 : ℝ) ≤
        (2 * K * F.U) ^ (E + 2 * κ + 2) := by
      rw [Real.mul_rpow h2K0.le hU0.le]
      exact mul_le_mul (hKp _ _ (by linarith only [hE0, hκ0])) (hUp _ _
        (by linarith only [hE0, hκ0])) (hUpos _).le (hKpos _).le
    have h4 : 2 * (2 * K * F.U) ^ (E + 2 * κ + 2) ≤ (2 * K * F.U) ^ M₁ := by
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h2KU1
        (show E + 2 * κ + 2 + 1 ≤ M₁ by rw [hM₁]; linarith only [hC₂]))
      rw [Real.rpow_add h2KU0 (E + 2 * κ + 2) 1, Real.rpow_one, mul_comm]
      exact mul_le_mul_of_nonneg_left h2KU (Real.rpow_nonneg h2KU0.le _)
    linarith only [h3, h4]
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
    opNorm_one_le.trans (Real.one_le_rpow h2KU1 hM₁0)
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
  have hZex : ∀ Z : ℝ, (Z = W.U ∨ Z < W.U ∧ ∃ i : ℕ, Z = 2 ^ i) →
      ∃ G' : Level d n S, G'.U = Z ∧ IsLevel V c G' ∧ IsReduction V 𝔟.compare G' F := by
    rintro Z (rfl | ⟨hZ, i, rfl⟩)
    · exact ⟨W, rfl, hWL, hred⟩
    · obtain ⟨G', h1, h2, h3, -⟩ := hchild.2 i (hZ.trans_le hred.le)
      exact ⟨G', h1, h2, h3⟩
  classical
  obtain ⟨Gl, hGl⟩ : ∃ Gl : ℝ → Level d n S, Gl = fun Z => if h : ∃ G' : Level d n S,
      G'.U = Z ∧ IsLevel V c G' ∧ IsReduction V 𝔟.compare G' F then h.choose else W := ⟨_, rfl⟩
  have hGlZ : ∀ Z : ℝ, (Z = W.U ∨ Z < W.U ∧ ∃ i : ℕ, Z = 2 ^ i) →
      (Gl Z).U = Z ∧ IsLevel V c (Gl Z) ∧ IsReduction V 𝔟.compare (Gl Z) F := by
    intro Z hZ
    have h := hZex Z hZ
    have e1 : Gl Z = h.choose := by rw [hGl]; exact dite_eq_left h
    rw [e1]
    exact h.choose_spec
  obtain ⟨b', hb'⟩ : ∃ b' : Sample d S → Vec d → BlockVec d,
      b' = fun x v => (-1 : ℝ) • (ξ v • (f x v, g x v)) := ⟨_, rfl⟩
  have hb'm : ∀ y, Measurable fun x => b' x y := fun y => by
    rw [hb']
    exact (((hfm y).prodMk (hgm y)).const_smul (ξ y)).const_smul (-1 : ℝ)
  obtain ⟨XF, hXF⟩ : ∃ XF, XF = cX * (2 * K) ^ eX * F.U ^ (δ' - 2 * Exterior.eta) := ⟨_, rfl⟩
  have hcX0 : 0 ≤ cX := by linarith only [hcX1]
  have hXF0 : 0 < XF := by
    rw [hXF]
    exact mul_pos (mul_pos (by linarith only [hcX1]) (hKpos _)) (hUpos _)
  have hXFU : 1 ≤ 2 * K * F.U * XF := by
    have h1 : F.U⁻¹ ≤ XF := by
      rw [hXF, ← Real.rpow_neg_one]
      refine (hUp (-1) (δ' - 2 * Exterior.eta) ?_).trans
        (le_mul_of_one_le_left (hUpos _).le (one_le_mul_of_one_le_of_one_le hcX1
          (Real.one_le_rpow h2K1 heX0)))
      have : 2 * Exterior.eta ≤ 1 := by norm_num [Exterior.eta]
      linarith only [this, hδ'0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 h2KU0.le)
    rw [mul_assoc, mul_inv_cancel₀ hU0.ne', mul_one]
    exact h2K1
  have hderiv : ∀ Z : ℝ, (Z = W.U ∨ Z < W.U ∧ ∃ i : ℕ, Z = 2 ^ i) → ∀ k' ≤ m₀ + d + 1,
      ∀ (j : Fin k' → Fin d) (y : Vec d),
      let g' := fun x => ENNReal.ofReal
        (F.form (coordDeriv ((Gl Z).L Exterior.bet (1 / 4) E K) j (b' x) y))
      ∫⁻ x, g' x ∂V.law ≤ ENNReal.ofReal XF ∧
        lqNorm (1 + ζ) g' V.law ≤ ENNReal.ofReal ((2 * K * F.U) ^ MF * XF) := by
    intro Z hZ k' hk' j y g'
    obtain ⟨hGU, hGlev, hGred⟩ := hGlZ Z hZ
    set H := Gl Z with hH
    set A' : Mat d := H.L Exterior.bet (1 / 4) E K with hA'
    have hHU1 : 1 ≤ H.U := hGlev.one_le
    have hHU0 : 0 < H.U := by linarith only [hHU1]
    have hHW : H.U ≤ W.U := by
      rw [hGU]
      rcases hZ with h | ⟨h, -⟩
      · exact h.le
      · exact h.le
    have h6 := (htwo0 Exterior.bet E hsh hE n S V K hn hK hV H H hGlev rfl).2.2.2.2.2
    rw [← hA'] at h6
    have hbet12 : Exterior.bet + 1 / 2 = 1 + Exterior.eps := by
      unfold Exterior.bet; ring
    rw [hbet12] at h6
    have hHpow : H.U ^ (1 + Exterior.eps) ≤ F.U ^ (1 - Exterior.eta / 8) := by
      refine (Real.rpow_le_rpow hHU0.le hHW (by norm_num [Exterior.eps])).trans ?_
      rw [hWU, ← Real.rpow_mul hU0.le]
      exact hUp _ _ (by norm_num [Exterior.eta, Exterior.eps])
    have hA'w : opNorm A' ≤ w :=
      h6.trans (mul_le_mul (hKp _ _ hCw) hHpow (Real.rpow_nonneg hHU0.le _) (hKpos _).le)
    have hA'M : opNorm A' ≤ (2 * K * F.U) ^ M₁ := by
      have h1 : H.U ^ (1 + Exterior.eps) ≤ F.U ^ M₁ := by
        refine hHpow.trans (hUp _ _ ?_)
        have h2 : 1 - Exterior.eta / 8 ≤ 1 := by norm_num [Exterior.eta]
        refine h2.trans ?_
        rw [hM₁]
        linarith only [hE0, hκ0, hC₂]
      have h3 : (2 * K) ^ (C₂ + E) ≤ (2 * K) ^ M₁ := hKp _ _ (by rw [hM₁]; linarith only [hκ0])
      refine h6.trans ((mul_le_mul h3 h1 (Real.rpow_nonneg hHU0.le _) (hKpos _).le).trans_eq ?_)
      rw [Real.mul_rpow h2K0.le hU0.le]
    have hb'x : ∀ x, b' x = fun v => (-1 : ℝ) • (ξ v • (f x v, g x v)) := fun x => by rw [hb']
    have hchain1 : IsChainBelow V 𝔟.compare c 1 F H := ⟨H, hGlev, hGred, rfl⟩
    have hchainW : IsChainBelow V 𝔟.compare c 1 F W := ⟨W, hWL, hred, rfl⟩
    have h1H := htwo1 Exterior.bet E hsh hE n S V K hn hK hV F H hF hchain1
    have h1W := htwo1 Exterior.bet E hsh hE n S V K hn hK hV F W hF hchainW
    have haL : opNorm ((ns • W.A)⁻¹ * A') ≤ (2 * K) ^ (3 * C₃) := by
      obtain ⟨SH, hSH⟩ : ∃ SH, SH = H.radius Exterior.bet (1 / 4) E K := ⟨_, rfl⟩
      obtain ⟨hSHlow, -, -⟩ := hE₀.one_level Exterior.bet (1 / 4) c E hsh hc hE n S V K hn hK hV
        H hGlev
      rw [← hSH] at hSHlow
      have hSH0 : 0 < SH := lt_of_lt_of_le (Real.rpow_pos_of_pos hHU0 _) hSHlow
      have h2 := h1H.2.1
      rw [← hSH] at h2
      have e3 : A' = SH • H.A := by rw [hA', hSH]; rfl
      rw [e3]
      exact norm_last_inv_mul_le hK hU1 hHU0.le (hHW.trans hred.le) hFb hlen hWU hSH0.le
        (hSF ▸ hSF0) h2 h1H.2.2.1 h1W.2.2.2.2.1
    constructor
    · have e1 : g' = fun x => ENNReal.ofReal (F.form (coordDeriv A' j
          (fun v => (-1 : ℝ) • (ξ v • (kernelMean χ (ns • W.A) (minGrad b u₁ u₂ x) v,
            kernelMean χ (ns • W.A) (minFlux F ρ b u₁ u₂ x) v))) y)) := by
        funext x
        simp only [g', hb', hf, hg, hLsteq]
        rfl
      rw [e1]
      exact load_deriv_mean hF hd1 hK hC₃ hlen hΛ0 hχ hξ hw0 A' hA'w haL (fun x => (hli x).1)
        (fun x => (hli x).2) hff.measurable_grad hff.measurable_flux hLF hk' j y
        (by rw [hXF, hcX, heX, hLC])
    · have e1 : g' = fun x => ENNReal.ofReal (F.form (coordDeriv A' j
          (fun v => (-1 : ℝ) • (ξ v • (f x v, g x v))) y)) := by
        funext x
        simp only [g', hb']
        rfl
      rw [hζp, e1]
      exact load_deriv_high hF hd1 hK hκ0 hCp0 hp1.le hFb hξ hw0 A' hA'w hfs hgs hfm hgm
        (fun i hi q y' => hB₂ ▸ ⟨(hPM A' hA'M i hi q y').1, (hPM A' hA'M i hi q y').2.1⟩)
        hk' j y (by rw [hMF, hLC1]) hXFU
  have hFLc := hFL n S V K hn hK hV F hF W.U Gl hW1' hred.le
  dsimp only at hFLc
  have hb'0 : ∀ x y, (∀ i, z₀ i - 1 / 2 + 4 * w ≤ y i ∧ y i ≤ z₀ i + L - 1 / 2 - 4 * w) →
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
  obtain ⟨y, h, hym, hhm, hcorr, hload⟩ := hFLc (fun Z hZ => hGlZ Z hZ) z₀ L (4 * w) XF b' hL
    (by linarith only [hw1]) hXF0 hb'm hb's hb'0 (fun Z hZ k' hk' j y hy => hderiv Z hZ k' hk' j y)
  refine ⟨y, h, ⟨hym, hhm, hcorr⟩, ?_⟩
  -- the bound in one sample
  set T := nearCells z₀ L (4 * w + 6) with hTdef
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
    have h0 := hlp n S V K hn hK F m κ₀ _ hmass hT.1 hT.2 hdecay b u₁ u₂ hb hu (N₁ + i₀)
      (stripMean E K N₁ G) (stripSkew N₁ G) w Θ ξ hsw hΘ0 hsmooth z z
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
    have hLlast : (X x).L (Fin.last (N₁ + i₀)) = Lst := hLst.symm
    have hMP : (X x).meanPot = kernelMean χ Lst (Φ x) := by
      change kernelMean χ ((X x).L (Fin.last (N₁ + i₀))) (X x).Φ = _
      rw [hLlast, hPhi]
    have hMF' : (X x).meanFlux = g x := by
      change kernelMean χ ((X x).L (Fin.last (N₁ + i₀))) (minFlux F ρ b u₁ u₂ x) = _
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
        ENNReal.ofReal ((F.U ^ (Exterior.bet + 1 / 2) + 4 * w * F.U / W.U) *
          (cX * (2 * K) ^ eX * F.U ^ (δ' - 2 * Exterior.eta)) * (L : ℝ) ^ (d - 1)) := by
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
    exact total_bound (Et := Et) (CW := CW) (eB := eB) (CF := CF) (eX := eX) (CW0 := CW0)
      (Clp := Clp) (e := e) (Ct := Ct) (C := C) (c3 := c3) (c4 := c4) (c5 := (gConst d + 1) * cB)
      (cX := cX) (Θ := Θ) (δ' := δ') V.law (T := T) (cube := cubeCells z₀ L)
      (Hq := fun z x => ENNReal.ofReal (V.weight (x z) ^ kp)) h2K hU1 hWU hw1U hw1 hwsq
      hδ'0.le (by rw [hδ']; linarith only [hδ]) hc30 hc40 (mul_nonneg
        (by linarith only [hg0]) hcB0) hcX0 (by positivity)
      hCt (by rw [hEt]; linarith only [he0, hCW0, hCW, heB0, hCF, heX0])
        (by rw [hEt]; linarith only [hClp, hCW, heB0, hCF, heX0])
          (by rw [hEt]; linarith only [hClp, he0, hCW0, hCF, heX0])
      (by rw [hEt]; linarith only [hClp, he0, hCW0, hCW, heB0])
        (by rw [hC]; linarith only [hE0, hκ0]) hQ (hHq kp) hGzm hI3
      hI4' hLzm hload'
      (card_nearCells_le' z₀ L hw1)

end HDHC.X7
