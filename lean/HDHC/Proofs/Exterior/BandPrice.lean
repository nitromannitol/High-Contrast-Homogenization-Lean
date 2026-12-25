module

public import HDHC.Statements.Exterior.BandPrice
public import HDHC.Proofs.Exterior.BandPrice.Final
public import HDHC.Proofs.Exterior.FaceLoads

/-!
# Returning the last mean, prices

Target `BandPrice.Stmt`.

The trial of the band `(∇((r - 1) f), div ((r - 1) s))` is the sum of two pairs: the flat pair of
this load together with the correction of `FaceLoads.Stmt` for it, and the error made by sampling
the load at the centers of the cells. The load vanishes at distance `2 a + 1` from the boundary of
the cube, where `a` is the width of the ramp; its derivatives are bounded by the size of the band.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC

open X8

theorem BandPrice.proof : BandPrice.Stmt := by
  intro d 𝔟 E₀ m₀ hd h𝔟 hE₀ hm₀ hC ρ χ hρ hχ c E hc hE
  have hd1 : 1 ≤ d := by omega
  have hd3 : 3 ≤ d := by omega
  have hβ : IsShape Exterior.bet (1 / 4) := by
    constructor <;> norm_num [Exterior.bet, Exterior.eps]
  have hbet0 : 0 ≤ Exterior.bet := by norm_num [Exterior.bet, Exterior.eps]
  obtain ⟨Cr, hCr, hred⟩ := exists_redBounds (d := d) hE₀ hc hE hβ
  refine ⟨Cr, hCr, fun Cl M δ M' hCl hδ => ?_⟩
  have hCl0 : 0 ≤ Cl := hCr.trans hCl
  have hκ2 : 2 ≤ 𝔟.compare := by linarith
  obtain ⟨Cm, hCm, hmat⟩ := exists_matBounds (d := d) hκ2 hE₀ hd3 hc hE hβ
  obtain ⟨c₁, e, hc₁, he, hdata⟩ := X6.exists_cellData (d := d) 𝔟 hd3 hc
  obtain ⟨k, hk, hcell⟩ := X6.exists_cellPrice (d := d) hd1 c₁
  set N : ℕ := m₀ + d + 1 with hNdef
  have hN1 : 1 ≤ N := by omega
  obtain ⟨Cs, p, Ch, hCs, hp, hCh, hsize⟩ := exists_sizeMoments hd h𝔟 hE₀ hm₀ hC hρ hχ hc hE
    N M (δ / 4) Cm k (by linarith) hCm hk
  obtain ⟨CF, hCF, hface⟩ := FaceLoads.proof d 𝔟 E₀ Exterior.bet (1 / 4) m₀ hd3 h𝔟 hE₀ hβ hm₀ hC
    c E (p - 1) (Ch + 2 * |M|) 1 (δ / 2) hc hE (by linarith) (by positivity) le_rfl (by linarith)
  set Cb : ℝ := bandConst d N M' with hCbdef
  have hCb : 0 ≤ Cb := bandConst_nonneg _ _ _
  obtain ⟨c2, hc2def⟩ : ∃ t : ℝ, t = 2 * d * Cb ^ 2 := ⟨_, rfl⟩
  have hc2 : 0 ≤ c2 := by
    rw [hc2def]
    positivity
  set c4 : ℝ := 60 * d ^ 6 * k * Cb ^ 2 with hc4def
  have hk0 : 0 ≤ k := by linarith
  have hc4 : 0 ≤ c4 := by positivity
  set Cx : ℝ := Cs + 2 * Cr + c2 with hCxdef
  have hCx : 0 ≤ Cx := by positivity
  set Cbig : ℝ := CF + Cx + Cl + Cr + |E| + 2 + c4 + e + 2 * Cr + 3 * Cm + Cs with hCbig
  have hE0 := abs_nonneg E
  have hCbig0 : 0 ≤ Cbig := by positivity
  have hsig : 0 < Exterior.sig := by norm_num [Exterior.sig]
  set Cfin : ℝ := max (Cbig + 4) (1 + 8 * Cr / Exterior.sig) with hCfin
  have hCf1 : Cbig + 4 ≤ Cfin := le_max_left _ _
  have hCf2 : 1 + 8 * Cr / Exterior.sig ≤ Cfin := le_max_right _ _
  have hCfin0 : 0 ≤ Cfin := le_trans (by linarith) hCf1
  refine ⟨Cfin, hCfin0, ?_⟩
  intro n S _ _ V K hn hK hV F hF hch hbig W hW hWred hWU b u₁ u₂ hu z₀ L l r hL hlS hlM hr
  have := hV.isProbabilityMeasure
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have h2Kpow : ∀ x y : ℝ, x ≤ y → (2 * K) ^ x ≤ (2 * K) ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le h2K h
  -- the size of `U`
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hUpow : ∀ x y : ℝ, x ≤ y → F.U ^ x ≤ F.U ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le hU h
  obtain ⟨hU2, hCrU, hCr3⟩ := large_U hK hU hCr hCf2 hbig
  -- the two levels
  have hMF := hmat n S V K hn hK hV F hF
  have hMW := hmat n S V K hn hK hV W hW
  obtain ⟨hSF, hRW⟩ := hred n S V K hn hK hV F W hF hW hWred
  obtain ⟨hSFU, -, hSFM⟩ := hE₀.one_level Exterior.bet (1 / 4) c E hβ hc hE n S V K hn hK hV F hF
  obtain ⟨hSWU, hWrad, -⟩ := hE₀.one_level Exterior.bet (1 / 4) c E hβ hc hE n S V K hn hK hV W hW
  set SF := F.radius Exterior.bet (1 / 4) E K with hSFdef
  set SW := W.radius Exterior.bet (1 / 4) E K with hSWdef
  have hUbet : 1 ≤ F.U ^ Exterior.bet := Real.one_le_rpow hU hbet0
  have hSF1 : 1 ≤ SF := hUbet.trans hSFU
  have hSW0 : 0 < SW :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hW.one_le]) _) hSWU
  have hsig1 : 1 ≤ F.U ^ (Exterior.sig / 2) := Real.one_le_rpow hU (by linarith)
  have hl1 : 1 ≤ l := (one_le_mul_of_one_le_of_one_le hSF1 hsig1).trans hlS
  have hl0 : 0 < l := by linarith
  have hWU1 : W.U ≤ F.U := by
    rw [hWU]
    refine (hUpow _ 1 ?_).trans_eq (Real.rpow_one _)
    norm_num [Exterior.eta]
  have hSWl : SW ≤ l := by
    refine hRW.radius_le.trans (le_trans ?_ hlS)
    rw [mul_comm SF]
    refine mul_le_mul_of_nonneg_right ?_ hSF.le
    refine (mul_le_of_le_one_right (Real.rpow_nonneg h2K0.le _) ?_).trans
      (hCrU.trans (hUpow _ _ (by linarith)))
    exact Real.rpow_le_one (div_nonneg (by linarith [hW.one_le]) hU0.le)
      ((div_le_one hU0).2 hWU1) hbet0
  have hrad : HasRadiusGE (l • W.A) 1 := radius_band hd1 hW.one_le hWrad hSW0 hSWl
  -- the matrices and the ramp
  have hMpsd : F.M.PosSemidef :=
    (hF.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 hU0)).posSemidef
  set sM : ℝ := √(opNorm F.M) with hsM
  have hsM0 : 0 < sM := by
    refine pos_of_mul_pos_right (a := SF ^ 2) ?_ (sq_nonneg _)
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hU0 _) hSFM
  have hAsM : opNorm F.A ≤ sM := opNorm_A_le_sqrt hMpsd
  have hsMA : sM ≤ opNorm F.A := sqrt_opNorm_M_le hMpsd
  set ar : ℝ := (2 * K) ^ Cl * l * sM with har
  have hCl1 : 1 ≤ (2 * K) ^ Cl := Real.one_le_rpow h2K hCl0
  have har0 : 0 < ar := mul_pos (mul_pos (Real.rpow_pos_of_pos h2K0 _) hl0) hsM0
  set κ : ℝ := (2 * K) ^ Cr with hκdef
  have hκ1 : 1 ≤ κ := Real.one_le_rpow h2K hCr
  have hκ0 : 0 ≤ κ := by linarith
  have hκl : κ ≤ (2 * K) ^ Cl := h2Kpow _ _ hCl
  obtain ⟨hAr, hAe⟩ : (∀ v : Vec d, ‖(l • W.A) *ᵥ v‖ ≤ d * ar * ‖v‖) ∧
      ∀ i, ‖F.A *ᵥ Pi.single i 1‖ ≤ ar / l :=
    ramp_chart hd1 hl0 hMF.posDef hAsM hsM0 hRW.A_le hCl1 hκl
  -- the fields of one sample
  set Φ : Sample d S → Vec d → ℝ := fun o => potential b.1 (u₁ o + u₂ o) with hΦ
  set J : Sample d S → Vec d → Vec d := fun o => minFlux F ρ b u₁ u₂ o with hJ
  have hΦl : ∀ o, LocallyLipschitz (Φ o) := fun o => locallyLipschitz_minPot hd1 hρ o
  have hJs : ∀ o, ContDiff ℝ ∞ (J o) := fun o => contDiff_minFlux F hd1 hρ o
  have hband : ∀ o, BandData F χ W.A l κ (Φ o) (J o) := fun o =>
    { bump := hχ, posA := hMF.posDef, skew := hF.isMeanMatrix.skew, U_pos := hU0,
      posB := hMW.posDef, l_pos := hl0, kappa := hRW.A_le, lip := hΦl o, smooth := hJs o }
  have hdiv : ∀ᵐ o ∂V.law, ∀ x, divergence (J o) x = 0 := by
    have hreg' := FieldRegularity.proof d n ρ hd1 hρ
    filter_upwards [hu.isCurrentField] with o hcur
    refine MeanPotential.divergence_eq_zero_of_weak (hJs o) ?_
    exact (hreg'.2 b.2 (pairCurrent F (u₁ o) (u₂ o) o)).2 hcur
  set ρ' : Vec d → ℝ := fun y => r y - 1 with hρ'
  have hρ's : ContDiff ℝ ∞ ρ' := hr.contDiff.sub contDiff_const
  set b' : Sample d S → Vec d → BlockVec d :=
    fun o y => bandLoad F χ W.A l (Φ o) (J o) ρ' y with hb'
  set Y : Vec d → Sample d S → ℝ≥0∞ := fun a o =>
    cellSize χ (l • W.A) (bandMat W.A l) N (pairField F ρ b u₁ u₂ o) a with hY
  have hMpos : ∀ i, (bandMat W.A l i).PosDef := posDef_bandMat hMW.posDef hl0
  have hZi : ∀ o, LocallyIntegrable (pairField F ρ b u₁ u₂ o) := fun o =>
    locallyIntegrable_pairField F hd1 hρ o
  have hYfin : ∀ a o, Y a o ≠ ⊤ := fun a o => cellSize_ne_top hχ _ hMpos N (hZi o) a
  have hcb : ∀ a o, CellBound χ (l • W.A) (bandMat W.A l) N (formField F (Φ o) (J o)) a
      (Y a o).toReal := fun a o => cellBound_toReal hχ _ hMpos N (hZi o) a
  have hsz := hsize n S V K hn hK hV F W hF hW hWred hWU hMF hMW hU2 b u₁ u₂ hu l hSWl hl1
    hlM hrad hSF1
  have h2δ : 2 * (δ / 4) = δ / 2 := by ring
  set Q : ℝ := bandQ F E K l b with hQ
  have hf0 : 0 ≤ F.form b := div_nonneg (Level.meanForm_nonneg hF b) (Real.sqrt_nonneg _)
  -- the load vanishes if the energy does
  rcases hf0.eq_or_lt with hzero | hpos
  · have hQ0 : Q = 0 := by
      rw [hQ, bandQ, ← hzero, mul_zero]
    have hY0 : ∀ᵐ o ∂V.law, ∀ z : Fin d → ℤ, Y (intVec z) o = 0 := by
      refine ae_all_iff.2 fun z => ?_
      have h1 := (hsz (intVec z)).2.1
      rw [hQ0, ENNReal.ofReal_zero, mul_zero, nonpos_iff_eq_zero,
        lintegral_eq_zero_iff ((hsz (intVec z)).1.pow_const 2)] at h1
      filter_upwards [h1] with o ho
      exact eq_zero_of_pow_eq_zero ho
    have hb0 : ∀ᵐ o ∂V.law, ∀ x, b' o x = 0 := by
      filter_upwards [hdiv, hY0] with o ho hyo x
      set z : Fin d → ℤ := fun i => round (x i) with hz
      have hx : x ∈ cellAt (intVec z) := mem_cellAt.2 fun i => abs_sub_round (x i)
      have h1 := bdd_ramp_load (hband o) ho hκ1 hr har0 hAr hAe (hcb (intVec z) o) hx
      rw [hyo z, ENNReal.toReal_zero, mul_zero] at h1
      have h2 : formMap F (b' o x) = 0 := norm_le_zero_iff.1 (h1.norm_apply_le)
      have h3 := (hdata n S V K hn hK hV F hF).2 (b' o x)
      have e3 : F.form (b' o x) = 0 := by
        rw [form_eq hF, Prod.mk.eta, h2]
        simp [vecNormSq, vecDot]
      rw [e3, mul_zero] at h3
      have h4 : ∀ v : Vec d, vecNormSq v = 0 → v = 0 := fun v hv => by
        rw [CompactK1.vecNormSq_eq_dotProduct'] at hv
        exact dotProduct_self_eq_zero.1 hv
      have h5 := CompactK1.vecNormSq_nonneg' (b' o x).1
      have h6 := CompactK1.vecNormSq_nonneg' (b' o x).2
      exact Prod.ext (h4 _ (by linarith)) (h4 _ (by linarith))
    have hcz := zero_load_cost (V := V) (F := F) (χ := χ) (ρ' := ρ') (B := W.A) (l := l)
      (κ := κ) (Φ := Φ) (J := J) hband hρ's hk0 (fun H hH A hA => hcell n F.U H hU hH A hA)
      (hdata n S V K hn hK hV F hF).1 hb0 z₀ L
    refine ⟨fun _ _ => 0, fun _ _ _ => 0, ⟨fun _ => measurable_const,
      fun _ _ => measurable_const, ae_of_all _ fun _ => ?_⟩, ?_⟩
    · exact ⟨⟨fun _ => by simp [IsZeroTotal], fun _ => by simp [glueSum]⟩, fun _ _ => rfl,
        fun _ _ => rfl⟩
    obtain ⟨g, hg, hgi, hle⟩ := hcz
    refine ⟨g, hg, hgi.trans zero_le, ?_⟩
    filter_upwards [hle] with o ho
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) ho
    have e1 : minBandPot χ W.A l b u₁ u₂ o = bandPot χ W.A l (Φ o) := rfl
    have e2 : minBandTensor F ρ χ W.A l F.Km b u₁ u₂ o =
        bandTensor χ W.A l F.Km (Φ o) (J o) := rfl
    have f1 : (cellVolt (bandVolt ρ' (bandPot χ W.A l (Φ o))) z + cellVolt 0 z :
        Terminal d n → ℝ) = cellVolt (bandVolt ρ' (bandPot χ W.A l (Φ o))) z := by
      funext a
      exact add_zero _
    have f2 : (fun a => bandCurrent ρ' (bandTensor χ W.A l F.Km (Φ o) (J o)) z a + 0) =
        bandCurrent ρ' (bandTensor χ W.A l F.Km (Φ o) (J o)) z (n := n) := by
      funext a
      exact add_zero _
    rw [e1, e2]
    exact congrArg₂ (fun v w => ENNReal.ofReal (centeredPrice F.U (F.field o z) v w)) f1 f2
  -- positive energy
  have hD1 : 1 ≤ SF * F.U ^ (2 * Exterior.eta) :=
    one_le_mul_of_one_le_of_one_le hSF1 (Real.one_le_rpow hU (by norm_num [Exterior.eta]))
  have hQpos : 0 < Q :=
    mul_pos (div_pos (pow_pos (by linarith) 2) (pow_pos hl0 2)) hpos
  have hfQ : F.U ^ (-(2 * |M|)) * F.form b ≤ Q := by
    refine mul_le_mul_of_nonneg_right ?_ hf0
    have h1 : l ≤ F.U ^ |M| := hlM.trans (hUpow _ _ (le_abs_self M))
    have h2 : l ^ 2 ≤ F.U ^ (2 * |M|) := by
      refine (pow_le_pow_left₀ hl0.le h1 2).trans_eq ?_
      rw [← Real.rpow_natCast (F.U ^ |M|), ← Real.rpow_mul hU0.le, mul_comm]
      norm_num
    rw [Real.rpow_neg hU0.le, ← one_div]
    exact div_le_div₀ (sq_nonneg _) (one_le_pow₀ hD1) (pow_pos hl0 2) h2
  set X : ℝ := (2 * K) ^ Cx * F.U ^ (δ / 2) * Q with hX
  have hX0 : 0 < X :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos h2K0 _) (Real.rpow_pos_of_pos hU0 _)) hQpos
  -- the correction of the load
  obtain ⟨G, hG⟩ := exists_family hκ2 hF hch
  have hbm : ∀ y, Measurable fun o => b' o y := by
    have hGm := measurable_minGrad (V := V) (F := F) hu
    have hJm := measurable_minFlux (V := V) (F := F) hF hρ hu
    have hΦm := X5.measurable_potential_joint b.1 (v := fun o => u₁ o + u₂ o) fun y =>
      (hu.forward.measurable_volt y).add (hu.adjoint.measurable_volt y)
    exact fun y => measurable_bandLoad hχ hMW.posDef hl0 hΦl hJs hΦm hGm hJm hρ's y
  have hbs : ∀ o, ContDiff ℝ (m₀ + d + 1) (b' o) := fun o =>
    (((hband o).contDiff_load_fst hρ's).prodMk ((hband o).contDiff_load_snd hρ's)).of_le
      (by exact_mod_cast le_top)
  have hbz : ∀ o y, (∀ i, z₀ i - 1 / 2 + (2 * ar + 1) ≤ y i ∧
      y i ≤ z₀ i + L - 1 / 2 - (2 * ar + 1)) → b' o y = 0 := fun o y hy =>
    ramp_load_zero hr hy
  obtain ⟨y, h, hym, hhm, hcorr, hcost⟩ := hface n S V K hn hK hV F hF F.U G hU le_rfl hG z₀ L
    (2 * ar + 1) X b' hL (by linarith) hX0 hbm hbs hbz (by
      intro Z hZ k' hk' j x _ g
      obtain ⟨hGZU, hGZ, hGZr⟩ := hG Z hZ
      obtain ⟨-, hRG⟩ := hred n S V K hn hK hV F (G Z) hF hGZ hGZr
      have hZU : (G Z).U ≤ F.U := by
        rw [hGZU]
        rcases hZ with h1 | ⟨h1, -⟩
        · exact h1.le
        · exact h1.le
      have hsq : √(F.U / W.U) = F.U ^ (Exterior.eta / 2) := by
        have e1 : F.U / W.U = F.U ^ Exterior.eta := by
          rw [hWU, div_eq_iff (Real.rpow_pos_of_pos hU0 _).ne', ← Real.rpow_add hU0]
          rw [show Exterior.eta + (1 - Exterior.eta) = 1 by ring, Real.rpow_one]
        rw [e1, Real.sqrt_eq_rpow, ← Real.rpow_mul hU0.le, mul_one_div]
      have hchart : opNorm ((l • W.A)⁻¹ * (G Z).L Exterior.bet (1 / 4) E K) ≤ 1 :=
        chart_le hK hl0 hMF.posDef hMW.posDef hSF hRW hRG hbet0 hZU
          (by linarith [hGZ.one_le]) hU0 hsq hCr3 hlS
      have hpt : ∀ᵐ o ∂V.law, g o ≤ ENNReal.ofReal (c2 * κ ^ 2) * Y x o ^ 2 := by
        filter_upwards [hdiv] with o ho
        rw [hc2def, hCbdef]
        exact form_load_le hF (hband o) ho hκ1 hr hρ' har0 hAr hAe hchart hk' j (hYfin x o)
          (hcb x o)
      have hcx : c2 * κ ^ 2 ≤ (2 * K) ^ (Cx - Cs) := by
        have e1 : Cx - Cs = c2 + 2 * Cr := by
          rw [hCxdef]
          ring
        have e2 : κ ^ 2 = (2 * K) ^ (2 * Cr) := by
          rw [hκdef, ← Real.rpow_natCast, ← Real.rpow_mul h2K0.le, mul_comm Cr]
          norm_num
        rw [e1, Real.rpow_add h2K0, e2]
        exact mul_le_mul_of_nonneg_right (X6.le_two_mul_rpow hK.le hc2)
          (Real.rpow_nonneg h2K0.le _)
      have h2 := (hsz x).2.1
      rw [h2δ] at h2
      have h3 := face_moments (Q := V.law) (g := g) (hsz x).1 (M := M) (δ := δ / 2) hp.le hK hU
        (by linarith) (mul_nonneg hc2 (sq_nonneg _)) hCs hcx hCh hQpos.le hf0 hfQ hpt h2
        (hsz x).2.2.1
      rw [show 1 + (p - 1) = p by ring]
      exact h3)
  -- the two pairs
  have hweight : ∀ᵐ o ∂V.law, ∀ z, 1 ≤ V.weight (o z) ∧
      IsRegularCellMap F.U c₁ (V.weight (o z)) (F.field o z) := (hdata n S V K hn hK hV F hF).1
  have hhz : ∀ᵐ o ∂V.law, ∀ z, IsZeroTotal (h o z) := by
    filter_upwards [hcorr] with o ho
    exact ho.isCurrentField.1
  have hcost0 := hasCost_of_loadPrice hF hbm hym (fun z a => hhm z a) hhz
    (by
      filter_upwards [hweight] with o ho z
      exact (ho z).1) hcost
  have hHm : ∀ z, Measurable fun o : Sample d S => ENNReal.ofReal (V.weight (o z)) :=
    fun z => (hV.measurable_weight.comp (measurable_pi_apply z)).ennreal_ofReal
  have hform : ∀ p' q : Vec d, vecNormSq p' + vecNormSq q ≤ (2 * K) ^ e * F.U *
      (vecNormSq (formMap F (p', q)).1 + vecNormSq (formMap F (p', q)).2) := by
    intro p' q
    have h1 := (hdata n S V K hn hK hV F hF).2 (p', q)
    rwa [form_eq hF] at h1
  have hcost1 := sampling_cost (V := V) (F := F) (χ := χ) (ρ' := ρ') (B := W.A) (l := l)
    (κ := κ) (Φ := Φ) (J := J) hband hdiv hκ1 hr hρ' har0 hAr hAe hN1 (fun a => (hsz a).1)
    (Me := (2 * K) ^ e * F.U) (βB := (2 * K) ^ Cm)
    (mul_nonneg (Real.rpow_nonneg h2K0.le _) hU0.le) hform hMW.inv_le (k := k) (c₁ := c₁) hk
    (fun H hH A hA => hcell n F.U H hU hH A hA) hweight hHm (z₀ := z₀) (L := L)
    (T := lossFactor K F.U Cs (δ / 2) * ENNReal.ofReal Q) (fun z a => by
      have h1 := (hsz a).2.2.2 z
      rwa [h2δ] at h1)
  -- the bounds
  set f : ℝ := F.form b with hfdef
  set Lp : ℝ := (L : ℝ) ^ (d - 1) with hLp
  have hLp0 : 0 ≤ Lp := pow_nonneg (Nat.cast_nonneg _) _
  have htop : SF * opNorm F.A ≤ (2 * K) ^ (Cr + E) * F.U ^ (Exterior.bet + 1 / 2) := by
    have h1 := hRW.top
    rwa [Level.L, ← hSFdef, CompactK1.opNorm_smul_of_nonneg hSF.le] at h1
  have harA : ar ≤ (2 * K) ^ Cl * l * opNorm F.A :=
    mul_le_mul_of_nonneg_left hsMA (mul_nonneg (Real.rpow_nonneg h2K0.le _) hl0.le)
  have hB0 := face_bound (K := K) (U := F.U) (δ := δ) (Cbig := Cbig) (CF := CF) (Cx := Cx)
    (Cl := Cl) (Cr := Cr) (E := E) (l := l) (SF := SF) (opA := opNorm F.A) (ar := ar) (f := f)
    (Lp := Lp) hK hU hf0 hLp0 hSF1 hCl0 hCr htop harA hlS (by rw [hCbig]; linarith)
  have hcard : ((X6.nearCells z₀ L (2 * ar + 2)).card : ℝ) ≤ 2 * d * (2 * ar + 3) * Lp := by
    refine (X6.card_nearCells_le z₀ L (t := 2 * ar + 2) (by linarith)).trans_eq ?_
    rw [hLp]
    ring
  have hB1 := sample_bound (K := K) (U := F.U) (δ := δ) (Cbig := Cbig) (Cs := Cs) (Cl := Cl)
    (Cm := Cm) (Cr := Cr) (e := e) (k := k) (Cb := Cb) (l := l) (SF := SF) (opA := opNorm F.A)
    (ar := ar) (f := f) (Lp := Lp) (d := d) (T := (X6.nearCells z₀ L (2 * ar + 2)).card)
    hK hU hδ.le hf0 hLp0 hk0 hSFU hCl0 hCm hMF.A_le harA hlS hcard
    (by rw [hCbig, ← hc4def]; linarith)
  -- the sum of the pairs
  have h4B : 4 * (lossFactor K F.U Cbig δ *
      ENNReal.ofReal (F.U ^ (1 - Exterior.sig / 4) * f * Lp)) ≤
      lossFactor K F.U Cfin δ * ENNReal.ofReal (F.U ^ (1 - Exterior.sig / 4) * f * Lp) := by
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    have h5 := const_mul_loss_le (K := K) (U := F.U) (C := 4) (C' := 4) (x := Cbig) (y := Cfin)
      (δ := δ) (δ' := δ) hK hU (by norm_num) le_rfl hCf1 le_rfl
    rwa [ENNReal.ofReal_ofNat] at h5
  refine ⟨y, h, ⟨hym, hhm, hcorr⟩, ?_⟩
  refine two_pairs (V := V) (F := F) hd1 hc₁ hU hweight hcost0 hcost1 hB0 hB1 h4B
    (by
      filter_upwards [hhz] with o ho z
      have a1 := W8.isZeroTotal_flatCurrent (n := n) (b' o (intVec z)).2
      have a2 := ho z
      unfold IsZeroTotal at a1 a2 ⊢
      simp only [Pi.add_apply, Finset.sum_add_distrib, a1, a2, add_zero])
    (ae_of_all _ fun o z => by
      have a1 := W8.isZeroTotal_flatCurrent (n := n)
        (bandLoad F χ W.A l (Φ o) (J o) ρ' (intVec z)).2
      have a3 : IsZeroTotal (bandCurrent ρ' (bandTensor χ W.A l F.Km (Φ o) (J o)) z :
          Terminal d n → ℝ) := (hband o).isZeroTotal_load_flux hρ's z
      unfold IsZeroTotal at a1 a3 ⊢
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, a1, a3, sub_zero])
    (fun o z => ?_) (fun o z => ?_)
  · change cellVolt (bandVolt ρ' (bandPot χ W.A l (Φ o))) z + cellVolt (y o) z =
      (cellFlatVolt (b' o (intVec z)).1 + cellVolt (y o) z) +
        (cellVolt (bandVolt ρ' (bandPot χ W.A l (Φ o))) z - cellFlatVolt (b' o (intVec z)).1)
    abel
  · change (bandCurrent ρ' (bandTensor χ W.A l F.Km (Φ o) (J o)) z + h o z : Terminal d n → ℝ) =
      (flatCurrent (b' o (intVec z)).2 + h o z) +
        (bandCurrent ρ' (bandTensor χ W.A l F.Km (Φ o) (J o)) z -
          flatCurrent (b' o (intVec z)).2)
    abel

end HDHC
