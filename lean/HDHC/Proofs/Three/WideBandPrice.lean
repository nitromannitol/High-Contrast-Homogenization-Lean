module

public import HDHC.Statements.Three.WideBandPrice
public import HDHC.Proofs.Three.WideBandPrice.Random
public import HDHC.Proofs.Three.WideBandPrice.Steps
public import HDHC.Proofs.Three.WideStripSlope.Cost
public import HDHC.Proofs.Exterior.FaceLoads

/-!
# Returning the last mean at the lengths below a power of `2KU`, for `e = 1/2`

Target `WideBandPrice.Stmt`, (f) and (g). `LongWaves.Stmt` is taken as a hypothesis.

The trial of the band `(∇((r - 1) f), div ((r - 1) s))` is the sum of two pairs: the flat pair of
this load together with the correction of `FaceLoads.Stmt` for it, and the error made by sampling
the load at the centers of the cells. The load vanishes at distance `2 a + 1` from the boundary of
the cube, where `a = w_U l / S_U` is the width of the ramp; its second moments are of the size
`S_U / l` by `LongWaves.Stmt`.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC

open H14
open X8 hiding exists_redBounds exists_matBounds exists_sizeMoments bandQ chart_le face_moments
  form_load_le face_bound sample_bound

/-- The chart `l A` against a ramp of width `a`, if `|A| ≤ a / l`. -/
private theorem wide_ramp_chart {d : ℕ} {A : Mat d} {l a : ℝ} (hd : 1 ≤ d) (hl : 0 < l)
    (ha : 0 ≤ a) (hA : opNorm A ≤ a / l) :
    (∀ v : Vec d, ‖(l • A) *ᵥ v‖ ≤ d * a * ‖v‖) ∧ ∀ i, ‖A *ᵥ Pi.single i 1‖ ≤ a / l := by
  constructor
  · intro v
    have h3 : opNorm (l • A) ≤ a := by
      rw [CompactK1.opNorm_smul_of_nonneg hl.le]
      refine (mul_le_mul_of_nonneg_left hA hl.le).trans_eq ?_
      field_simp
    have h5 : √(d : ℝ) ≤ d := by
      refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    refine (norm_le_sqrt_vecNormSq' _).trans ((sqrt_vecNormSq_le_opNorm _ _).trans ?_)
    refine (mul_le_mul h3 (X6.sqrt_vecNormSq_le_norm v) (Real.sqrt_nonneg _) ha).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h5 (norm_nonneg v)) ha).trans_eq ?_
    ring
  · intro i
    have h1 : vecNormSq (Pi.single i (1 : ℝ) : Vec d) = 1 := by
      simp [vecNormSq, vecDot, Pi.single_apply]
    have h2 := sqrt_vecNormSq_le_opNorm A (Pi.single i 1)
    rw [h1, Real.sqrt_one, mul_one] at h2
    exact (norm_le_sqrt_vecNormSq' _).trans (h2.trans hA)

/-- The band at a length `l ≥ S` has radius at least one. -/
private theorem wide_radius_band {d n : ℕ} {S : Type} {F : Level d n S} {β e E K l ρ : ℝ}
    (hρ : 1 ≤ ρ) (hrad : HasRadiusGE (F.L β e E K) ρ) (hS : 0 < F.radius β e E K)
    (hl : F.radius β e E K ≤ l) : HasRadiusGE (l • F.A) 1 := by
  have h1 : HasRadiusGE (F.L β e E K) 1 := fun w => by
    refine le_trans ?_ (hrad w)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hρ 2)
      (CompactK1.vecNormSq_nonneg' w)
  have h2 := HasRadiusGE.smul_of_one_le h1 ((one_le_div hS).2 hl)
  have e1 : (l / F.radius β e E K) • F.L β e E K = l • F.A := by
    rw [Level.L, smul_smul, div_mul_cancel₀ _ hS.ne']
  rwa [e1] at h2

theorem WideBandPrice.proof_of (hlw : LongWaves.Stmt) : WideBandPrice.Stmt := by
  intro d 𝔟 E₀ β m₀ hd h𝔟 hE₀ hβ hm₀ hC ρ χ hρ hχ c E hc hE
  have hd1 : 1 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  have hE0 : 0 ≤ E := (hE₀.nonneg _ _).trans hE
  have hβ2 := hβ.half_lt
  have hβ0 : 0 ≤ β := by linarith
  have hκ2 : 2 ≤ 𝔟.compare := by linarith
  obtain ⟨C₂, hC₂, hred⟩ := exists_redBounds (d := d) hE₀ hc hE hβ
  refine ⟨C₂ + E, add_nonneg hC₂ hE0, fun Cw M δ M' hCw hδ => ?_⟩
  obtain ⟨Cm, hCm, hmat⟩ := exists_matBounds (d := d) hκ2 hE₀ hd hc hE hβ
  obtain ⟨c₁, e, hc₁, he, hdata⟩ := X6.exists_cellData (d := d) 𝔟 hd hc
  obtain ⟨k, hk, hcell⟩ := X6.exists_cellPrice (d := d) hd1 c₁
  set N : ℕ := m₀ + d + 1 with hNdef
  have hN1 : 1 ≤ N := by omega
  set M₁ : ℝ := max M 1 with hM₁
  have hM₁1 : 1 ≤ M₁ := le_max_right _ _
  obtain ⟨Cs, p, Ch, hCs, hp, hCh, hsize⟩ := exists_sizeMoments hlw hd h𝔟 hE₀ hβ hm₀ hC hρ hχ hc
    hE N M₁ (δ / 8) Cm k hM₁1 (by linarith) hCm hk
  obtain ⟨CF, hCF, hface⟩ := FaceLoads.proof d 𝔟 E₀ β (1 / 2) m₀ hd h𝔟 hE₀ hβ hm₀ hC
    c E (p - 1) (Ch + 2 * M₁) 1 (δ / 4) hc hE (by linarith) (by positivity) le_rfl (by linarith)
  set Cb : ℝ := bandConst d N M' with hCbdef
  have hCb : 0 ≤ Cb := bandConst_nonneg _ _ _
  obtain ⟨c2, hc2def⟩ : ∃ t : ℝ, t = 2 * d * Cb ^ 2 := ⟨_, rfl⟩
  have hc2 : 0 ≤ c2 := by
    rw [hc2def]
    positivity
  have hk0 : 0 ≤ k := by linarith
  set Cx : ℝ := Cs + 4 * C₂ * N + c2 with hCxdef
  have hCx : 0 ≤ Cx := by positivity
  set c4 : ℝ := 60 * d ^ 6 * k * Cb ^ 2 with hc4def
  have hc4 : 0 ≤ c4 := by positivity
  set Cbig : ℝ := CF + Cx + 2 + (c4 + 2 * Cm + e + Cs) with hCbig
  have hCbig0 : 0 ≤ Cbig := by positivity
  refine ⟨Cbig + 4, by linarith, ?_⟩
  intro n S _ _ V K hn hK hV F hF hch _ b u₁ u₂ hu z₀ L l r hL hlS hlM hr
  have := hV.isProbabilityMeasure
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  -- the radius and the length
  obtain ⟨hSFU, hrad1, -⟩ := hE₀.one_level β (1 / 2) c E hβ hc hE n S V K hn hK hV F hF
  obtain ⟨hS0, hRF⟩ := hred n S V K hn hK hV F F hF hF (reduction_refl hκ2 hF)
  have hMF := hmat n S V K hn hK hV F hF
  set SF := F.radius β (1 / 2) E K with hSFdef
  have hUβ : 1 ≤ F.U ^ β := Real.one_le_rpow hU hβ0
  have hSF1 : 1 ≤ SF := hUβ.trans hSFU
  have hl1 : 1 ≤ l := hSF1.trans hlS
  have hl0 : 0 < l := by linarith
  have hUl : F.U ≤ l ^ 2 := by
    have h1 : F.U ^ (1 / 2 : ℝ) ≤ l :=
      (Real.rpow_le_rpow_of_exponent_le hU hβ2.le).trans (hSFU.trans hlS)
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hU0.le _) h1 2
    have e1 : (F.U ^ (1 / 2 : ℝ)) ^ 2 = F.U := by
      rw [← Real.rpow_natCast (F.U ^ (1 / 2 : ℝ)), ← Real.rpow_mul hU0.le]
      norm_num
    rwa [e1] at h2
  have hlM₁ : l ≤ (2 * K * F.U) ^ M₁ :=
    hlM.trans (Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le h2K hU)
      (le_max_left _ _))
  have hrad : HasRadiusGE (l • F.A) 1 := by
    refine wide_radius_band (one_le_mul_of_one_le_of_one_le ?_ hUβ) hrad1 hS0 hlS
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  -- the ramp
  set w : ℝ := F.rampWidth β Cw K with hwdef
  have hCw0 : 0 ≤ Cw := (add_nonneg hC₂ hE0).trans hCw
  have hUP : 1 ≤ F.U ^ (β + 1 / 2) := Real.one_le_rpow hU (by linarith)
  have hPw : F.U ^ (β + 1 / 2) ≤ w :=
    le_mul_of_one_le_left (Real.rpow_nonneg hU0.le _) (Real.one_le_rpow h2K hCw0)
  have hw1 : 1 ≤ w := hUP.trans hPw
  have hw0 : 0 < w := by linarith
  have hAw : SF * opNorm F.A ≤ w := by
    have h1 := hRF.top
    rw [Level.L, ← hSFdef, CompactK1.opNorm_smul_of_nonneg hS0.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K hCw)
      (Real.rpow_nonneg hU0.le _))
  set ar : ℝ := w * (l / SF) with har
  have har0 : 0 < ar := mul_pos hw0 (div_pos hl0 hS0)
  have hAa : opNorm F.A ≤ ar / l := by
    have e1 : ar / l = w / SF := by
      rw [har]
      field_simp
    rw [e1, le_div_iff₀ hS0, mul_comm]
    exact hAw
  obtain ⟨hAr, hAe⟩ := wide_ramp_chart hd1 hl0 har0.le hAa
  -- the fields of one sample
  set Φ : Sample d S → Vec d → ℝ := fun o => potential b.1 (u₁ o + u₂ o) with hΦ
  set J : Sample d S → Vec d → Vec d := fun o => minFlux F ρ b u₁ u₂ o with hJ
  have hΦl : ∀ o, LocallyLipschitz (Φ o) := fun o => locallyLipschitz_minPot hd1 hρ o
  have hJs : ∀ o, ContDiff ℝ ∞ (J o) := fun o => contDiff_minFlux F hd1 hρ o
  have hone : opNorm (F.A⁻¹ * F.A) ≤ 1 := by
    rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hMF.posDef.det_pos.ne')]
    unfold opNorm
    rw [map_one]
    exact ContinuousLinearMap.norm_id_le
  have hband : ∀ o, BandData F χ F.A l 1 (Φ o) (J o) := fun o =>
    { bump := hχ, posA := hMF.posDef, skew := hF.isMeanMatrix.skew, U_pos := hU0,
      posB := hMF.posDef, l_pos := hl0, kappa := hone, lip := hΦl o, smooth := hJs o }
  have hdiv : ∀ᵐ o ∂V.law, ∀ x, divergence (J o) x = 0 := by
    have hreg' := FieldRegularity.proof d n ρ hd1 hρ
    filter_upwards [hu.isCurrentField] with o hcur
    refine MeanPotential.divergence_eq_zero_of_weak (hJs o) ?_
    exact (hreg'.2 b.2 (pairCurrent F (u₁ o) (u₂ o) o)).2 hcur
  set ρ' : Vec d → ℝ := fun y => r y - 1 with hρ'
  have hρ's : ContDiff ℝ ∞ ρ' := hr.contDiff.sub contDiff_const
  set b' : Sample d S → Vec d → BlockVec d :=
    fun o y => bandLoad F χ F.A l (Φ o) (J o) ρ' y with hb'
  set Y : Vec d → Sample d S → ℝ≥0∞ := fun a o =>
    cellSize χ (l • F.A) (bandMat F.A l) N (pairField F ρ b u₁ u₂ o) a with hY
  have hMpos : ∀ i, (bandMat F.A l i).PosDef := posDef_bandMat hMF.posDef hl0
  have hZi : ∀ o, LocallyIntegrable (pairField F ρ b u₁ u₂ o) := fun o =>
    locallyIntegrable_pairField F hd1 hρ o
  have hYfin : ∀ a o, Y a o ≠ ⊤ := fun a o => cellSize_ne_top hχ _ hMpos N (hZi o) a
  have hcb : ∀ a o, CellBound χ (l • F.A) (bandMat F.A l) N (formField F (Φ o) (J o)) a
      (Y a o).toReal := fun a o => cellBound_toReal hχ _ hMpos N (hZi o) a
  have hsz := hsize n S V K hn hK hV F hF hMF b u₁ u₂ hu l hlS hl1 hlM₁ hrad hSF1
  have h2δ : 2 * (δ / 8) = δ / 4 := by ring
  set Q : ℝ := bandQ F β E K l b with hQ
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
      have h1 := bdd_ramp_load (hband o) ho le_rfl hr har0 hAr hAe (hcb (intVec z) o) hx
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
    obtain ⟨g, hg, hgi, hle⟩ := zero_load_cost (V := V) (F := F) (χ := χ) (ρ' := ρ')
      (B := F.A) (l := l) (κ := 1) (Φ := Φ) (J := J) hband hρ's hk0
      (fun H hH A hA => hcell n F.U H hU hH A hA) (hdata n S V K hn hK hV F hF).1 hb0 z₀ L
    refine ⟨fun _ _ => 0, fun _ _ _ => 0, ⟨fun _ => measurable_const,
      fun _ _ => measurable_const, ae_of_all _ fun _ => ?_⟩, ?_⟩
    · exact ⟨⟨fun _ => by simp [IsZeroTotal], fun _ => by simp [glueSum]⟩, fun _ _ => rfl,
        fun _ _ => rfl⟩
    refine H8.hasCost_congr ⟨g, hg, hgi.trans zero_le, hle⟩ (ae_of_all _ fun o z _ => ?_)
    constructor
    · funext a
      exact add_zero _
    · funext a
      exact add_zero _
  -- positive energy
  have hQpos : 0 < Q := mul_pos (div_pos hS0 hl0) hpos
  have hfQ : (2 * K * F.U) ^ (-(2 * M₁)) * F.form b ≤ Q := by
    refine mul_le_mul_of_nonneg_right ?_ hf0
    have hZ1 : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K hU
    have hZ0 : 0 < 2 * K * F.U := by linarith
    have h1 : l ≤ (2 * K * F.U) ^ (2 * M₁) :=
      hlM₁.trans (Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith))
    rw [Real.rpow_neg hZ0.le, ← one_div]
    exact div_le_div₀ hS0.le hSF1 hl0 h1
  set X : ℝ := (2 * K) ^ Cx * F.U ^ (δ / 4) * Q with hX
  have hX0 : 0 < X :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos h2K0 _) (Real.rpow_pos_of_pos hU0 _)) hQpos
  -- the correction of the load
  obtain ⟨G, hG⟩ := exists_family hκ2 hF hch
  have hbm : ∀ y, Measurable fun o => b' o y := by
    have hGm := measurable_minGrad (V := V) (F := F) hu
    have hJm := measurable_minFlux (V := V) (F := F) hF hρ hu
    have hΦm := X5.measurable_potential_joint b.1 (v := fun o => u₁ o + u₂ o) fun y =>
      (hu.forward.measurable_volt y).add (hu.adjoint.measurable_volt y)
    exact fun y => measurable_bandLoad hχ hMF.posDef hl0 hΦl hJs hΦm hGm hJm hρ's y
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
      have hchart : opNorm ((l • F.A)⁻¹ * (G Z).L β (1 / 2) E K) ≤ (2 * K) ^ (2 * C₂) :=
        chart_le hK hl0 hMF.posDef hS0 hRG hβ0 hZU (by linarith [hGZ.one_le]) hU0 hlS
      have hlam : 1 ≤ (2 * K) ^ (2 * C₂) := Real.one_le_rpow h2K (by linarith)
      set c0 : ℝ := ((2 * K) ^ (2 * C₂)) ^ (2 * N) * (2 * d * Cb ^ 2 * 1 ^ 2) with hc0def
      have hc00 : 0 ≤ c0 :=
        mul_nonneg (pow_nonneg (zero_le_one.trans hlam) _) (by positivity)
      have hpt : ∀ᵐ o ∂V.law, g o ≤ ENNReal.ofReal c0 * Y x o ^ 2 := by
        filter_upwards [hdiv] with o ho
        exact form_load_le hF (hband o) ho le_rfl hr hρ' har0 hAr hAe hlam hchart hk' j
          (hYfin x o) (hcb x o)
      have hcx : c0 ≤ (2 * K) ^ (Cx - Cs) := by
        have e1 : Cx - Cs = 4 * C₂ * N + c2 := by
          rw [hCxdef]
          ring
        have e2 : ((2 * K) ^ (2 * C₂)) ^ (2 * N) = (2 * K) ^ (4 * C₂ * N) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le]
          congr 1
          push_cast
          ring
        rw [e1, Real.rpow_add h2K0, hc0def, e2, one_pow, mul_one, ← hc2def]
        exact mul_le_mul_of_nonneg_left (X6.le_two_mul_rpow hK.le hc2)
          (Real.rpow_nonneg h2K0.le _)
      have h2 := (hsz x).2.1
      rw [h2δ] at h2
      have h3 := face_moments (Q := V.law) (g := g) (hsz x).1 (M := M₁) (δ := δ / 4) hp.le hK hU
        (by linarith) hc00 hCs hcx hCh hQpos.le hf0 hfQ hpt h2 (hsz x).2.2.1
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
  have hcost1 := sampling_cost (V := V) (F := F) (χ := χ) (ρ' := ρ') (B := F.A) (l := l)
    (κ := 1) (Φ := Φ) (J := J) hband hdiv le_rfl hr hρ' har0 hAr hAe hN1 (fun a => (hsz a).1)
    (Me := (2 * K) ^ e * F.U) (βB := (2 * K) ^ Cm)
    (mul_nonneg (Real.rpow_nonneg h2K0.le _) hU0.le) hform hMF.inv_le (k := k) (c₁ := c₁) hk
    (fun H hH A hA => hcell n F.U H hU hH A hA) hweight hHm (z₀ := z₀) (L := L)
    (T := lossFactor K F.U Cs (δ / 4) * ENNReal.ofReal Q) (fun z a => by
      have h1 := (hsz a).2.2.2 z
      rwa [h2δ] at h1)
  -- the bounds
  set f : ℝ := F.form b with hfdef
  set Lp : ℝ := (L : ℝ) ^ (d - 1) with hLp
  have hLp0 : 0 ≤ Lp := pow_nonneg (Nat.cast_nonneg _) _
  have hQf : Q = SF / l * f := rfl
  have hB0 := face_bound (K := K) (U := F.U) (δ := δ) (Cbig := Cbig) (CF := CF) (Cx := Cx)
    (w := w) (P := F.U ^ (β + 1 / 2)) (l := l) (SF := SF) (f := f) (Lp := Lp) hK hU hpos.le hLp0
    hS0 hlS hPw hw1 (Real.rpow_nonneg hU0.le _)
    (by rw [hCbig]; linarith) hδ.le
  have hcard : ((X6.nearCells z₀ L (2 * ar + 2)).card : ℝ) ≤ 2 * d * (2 * ar + 3) * Lp := by
    refine (X6.card_nearCells_le z₀ L (t := 2 * ar + 2) (by linarith)).trans_eq ?_
    rw [hLp]
    ring
  have hB1 := sample_bound (K := K) (U := F.U) (δ := δ) (Cbig := Cbig) (Cs := Cs) (Cm := Cm)
    (e := e) (k := k) (Cb := Cb) (l := l) (SF := SF) (w := w) (f := f) (Lp := Lp) (d := d)
    (T := (X6.nearCells z₀ L (2 * ar + 2)).card) hK hU hδ.le hpos.le hLp0 hk0 hSF1 hlS hUl hw1
    hcard (by rw [hCbig, ← hc4def]; linarith)
  rw [← hQf] at hB0 hB1
  -- the sum of the pairs
  set B : ℝ≥0∞ := lossFactor K F.U Cbig δ * ENNReal.ofReal (w * f * Lp) with hBdef
  have h4B : 4 * B ≤ lossFactor K F.U (Cbig + 4) δ * ENNReal.ofReal (w * f * Lp) := by
    rw [hBdef, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    have h5 := const_mul_loss_le (K := K) (U := F.U) (C := 4) (C' := 4) (x := Cbig)
      (y := Cbig + 4) (δ := δ) (δ' := δ) hK hU (by norm_num) le_rfl le_rfl le_rfl
    rwa [ENNReal.ofReal_ofNat] at h5
  refine ⟨y, h, ⟨hym, hhm, hcorr⟩, ?_⟩
  have hsum := H8.hasCost_sum (V := V) (F := F) (z₀ := z₀) (L := L)
    (H8.hasNetworks_of_level 𝔟 hd hc hn hK hV hF) (Finset.univ : Finset (Fin 2))
    (f := ![fun o z => cellFlatVolt (b' o (intVec z)).1 + cellVolt (y o) z,
      fun o z => cellVolt (bandVolt ρ' (bandPot χ F.A l (Φ o))) z -
        cellFlatVolt (b' o (intVec z)).1])
    (h := ![fun o z => flatCurrent (b' o (intVec z)).2 + h o z,
      fun o z => bandCurrent ρ' (bandTensor χ F.A l F.Km (Φ o) (J o)) z -
        flatCurrent (b' o (intVec z)).2])
    (B := fun _ => B) (fun i _ => by
      fin_cases i
      · exact HasCost.mono hcost0 hB0
      · exact HasCost.mono hcost1 hB1)
  have hsB : ((Finset.univ : Finset (Fin 2)).card : ℝ≥0∞) * ∑ _i : Fin 2, B = 4 * B := by
    rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two]
    push_cast
    ring
  rw [hsB] at hsum
  refine HasCost.mono (H8.hasCost_congr hsum (ae_of_all _ fun o z _ => ?_)) h4B
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · change cellVolt (bandVolt ρ' (bandPot χ F.A l (Φ o))) z + cellVolt (y o) z =
      (cellFlatVolt (b' o (intVec z)).1 + cellVolt (y o) z) +
        (cellVolt (bandVolt ρ' (bandPot χ F.A l (Φ o))) z - cellFlatVolt (b' o (intVec z)).1)
    abel
  · change (bandCurrent ρ' (bandTensor χ F.A l F.Km (Φ o) (J o)) z + h o z : Terminal d n → ℝ) =
      (flatCurrent (b' o (intVec z)).2 + h o z) +
        (bandCurrent ρ' (bandTensor χ F.A l F.Km (Φ o) (J o)) z -
          flatCurrent (b' o (intVec z)).2)
    abel

end HDHC
