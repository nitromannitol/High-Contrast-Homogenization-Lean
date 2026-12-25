module

public import HDHC.Proofs.Compact.ChainSlope
public import HDHC.Proofs.Compact.ErrorArea
public import HDHC.Statements.Compact.TrialErrors

/-!
# `TrialErrors` from the named statements

Items 2, 4, 6, 7 and the area. The items are proved in `FirstTerm`, `ChainSlope`, `LastFace`,
`ErrorResidual` and `ErrorArea`; here the powers of the weight are inserted.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2 HDHC.MeanPotential
open scoped ENNReal ContDiff

namespace HDHC

/-- The five kinds of terms of `cellError`, each with a mean at most `ℓ`. -/
theorem TrialLoad.lintegral_terms_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {Q : Measure Ω}
    {f₁ f₂ f₄ f₅ : Ω → ℝ≥0∞} {f₃ : ι → Ω → ℝ≥0∞} (m₁ : Measurable f₁) (m₂ : Measurable f₂)
    (m₃ : ∀ q, Measurable (f₃ q)) (m₄ : Measurable f₄) (m₅ : Measurable f₅) {ℓ : ℝ≥0∞}
    (i₁ : ∫⁻ x, f₁ x ∂Q ≤ ℓ) (i₂ : ∫⁻ x, f₂ x ∂Q ≤ ℓ) (i₃ : ∀ q, ∫⁻ x, f₃ q x ∂Q ≤ ℓ)
    (i₄ : ∫⁻ x, f₄ x ∂Q ≤ ℓ) (i₅ : ∫⁻ x, f₅ x ∂Q ≤ ℓ) :
    Measurable (fun x => f₁ x + f₂ x + ∑ q, f₃ q x + f₄ x + f₅ x) ∧
      ∫⁻ x, (f₁ x + f₂ x + ∑ q, f₃ q x + f₄ x + f₅ x) ∂Q ≤
        ENNReal.ofReal (4 + (Fintype.card ι : ℝ)) * ℓ := by
  have m₃' : Measurable fun x => ∑ q, f₃ q x := Finset.measurable_fun_sum _ fun q _ => m₃ q
  refine ⟨(((m₁.add m₂).add m₃').add m₄).add m₅, ?_⟩
  rw [lintegral_add_right _ m₅, lintegral_add_right _ m₄, lintegral_add_right _ m₃',
    lintegral_add_right _ m₂, lintegral_finsetSum _ fun q _ => m₃ q]
  calc _ ≤ ℓ + ℓ + ∑ _q : ι, ℓ + ℓ + ℓ := by gcongr with q; exact i₃ q
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_add (by norm_num) (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_ofNat]
        ring

open TrialLoad in
/-- **`TrialErrors` from its inputs.** -/
theorem trialErrors_of (hDC : DifferenceCost.Stmt) (hPP : PotentialPrice.Stmt)
    (hPM : PotentialMoments.Stmt) (hFV : FaceValues.Stmt) (hRV : ResidualVoltage.Stmt)
    (hFR : FieldRegularity.Stmt) (hFB : FieldBounds.Stmt) (hdec : LevelDecay.Stmt)
    (hcomp : MeanComparison.Stmt) : TrialErrors.Stmt := by
  intro d 𝔟 E₀ β e η g Δ m₀ hd hκ hE₀ hβ hm₀ hη hη1 _hΔ h1 h3 h4 hCB hG
  have h5 : 3 * Δ - β * η ≤ 0 := by nlinarith
  have h2 : 1 / 2 ≤ β - 3 * Δ := by nlinarith
  obtain ⟨Na, hNa, hchain⟩ := chain_slope hDC hPP hPM hFR hFB hdec hcomp d 𝔟 E₀ β e η Δ m₀ hd hκ
    hE₀ hβ hm₀ hη hη1 h1 h3 hCB
  obtain ⟨Nb, hNb, hres⟩ := residual_small hRV hDC hPM hFR hFB hdec hcomp d 𝔟 E₀ β e η g Δ m₀ hd hκ
    hE₀ hβ hm₀ hη hη1 h1 h3 h5 h2 h4 hCB hG
  obtain ⟨Nc, hNc, harea⟩ := area_small hDC hPM hFR hFB hdec hcomp d 𝔟 E₀ β e η g Δ m₀ hd hκ
    hE₀ hβ hm₀ hη hη1 h1 h3 h5 h2 h4 hCB hG
  refine ⟨max Na (max Nb Nc), le_max_of_le_left hNa, ?_⟩
  intro N₁ hN₁ c E hc hE s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ r δ _hr hδ
  have hNa1 := (le_max_left _ _).trans hN₁
  have hNb1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hN₁
  have hNc1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hN₁
  have hδ2 : 0 < δ / 2 := by linarith
  obtain ⟨C'', hC'', hface⟩ := isSmall_faceError hFV d (by omega)
  obtain ⟨p₁, C₁, hp₁, hC₁, hfirst⟩ := first_terms hDC hPM hFR hFB hdec hcomp d 𝔟 E₀ β e η Δ m₀ hd
    hκ hE₀ hβ hm₀ hη hη1 h5 h2 hCB N₁ (hNa.trans hNa1) c E hc hE s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ
    (δ / 2) hδ2
  obtain ⟨p₂, C₂, hp₂, hC₂, hchain⟩ := hchain N₁ hNa1 c E hc hE s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ
    (δ / 2) hδ2
  obtain ⟨p₃, C₃, hp₃, hC₃, hlast⟩ := last_face hFV hPM hFR hFB hdec hcomp d 𝔟 E₀ β e η g Δ m₀ hd
    hE₀ hβ hη hη1 h5 h2 h4 hG N₁ c E hc hE s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ (δ / 2) hδ2
  obtain ⟨p₄, C₄, hp₄, hC₄, hres⟩ := hres N₁ hNb1 c E hc hE s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ
    (δ / 2) hδ2
  obtain ⟨C₅, hC₅, harea⟩ := harea N₁ hNc1 c E hc hE s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ δ hδ
  obtain ⟨D₁, hD₁, w1⟩ := weight_insert d (by omega) s r p₁ C₁ δ hp₁ hC₁ hδ
  obtain ⟨D₂, hD₂, w2⟩ := weight_insert d (by omega) s r p₂ (C₂ + C'') δ hp₂ (by positivity) hδ
  obtain ⟨D₃, hD₃, w3⟩ := weight_insert d (by omega) s r p₃ C₃ δ hp₃ hC₃ hδ
  obtain ⟨D₄, hD₄, w4⟩ := weight_insert d (by omega) s r p₄ C₄ δ hp₄ hC₄ hδ
  set D := max (max D₁ D₂) (max D₃ D₄) with hD
  have hD0 : 0 ≤ D := le_max_of_le_left (le_max_of_le_left hD₁)
  set k : ℝ := 4 + (Fintype.card (Fin N₁ × Bool) : ℝ) with hk
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) ≤ (Fintype.card (Fin N₁ × Bool) : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨max (D + k) C₅, le_max_of_le_right hC₅, ?_⟩
  intro n S _ _ V K hn hK F m κ₀ T₀ G hml hT1 hTM hdecay hL b u₁ u₂ hb hu x₀ θ R X hθ z
  have hs : Setting 𝔟 β e η Δ m₀ N₁ c E s a C₀ δ₁ M cw V K F m κ₀ T₀ G b u₁ u₂ x₀ θ :=
    ⟨hn, hK, hml, hT1, hTM, hdecay, hL, hb, hu, hθ⟩
  have hprob := hml.cellEnv.isProbabilityMeasure
  have hU := hml.level.one_le
  have hU0 : 0 < F.U := by linarith
  obtain ⟨t1, t2⟩ := hfirst n S V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs z
  have t3 := fun q : Fin N₁ × Bool => by
    obtain ⟨q1, q2, q3⟩ := hchain n S V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs q.1 q.2
    exact hface n S V K F.U C₂ (δ / 2) p₂ hK hU hp₂.le _ q1 q2 (fun y l => (q3 y l).1)
      (fun y l => (q3 y l).2) z
  have t4 := hlast n S V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs z
  obtain ⟨L, hLip, t5⟩ := hres n S V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs z
  obtain ⟨a1, a2⟩ := harea n S V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs z
  have hWm : Measurable fun x : Sample d S => ENNReal.ofReal (V.weight (x z) ^ r) :=
    ((hml.cellEnv.measurable_weight.comp (measurable_pi_apply z)).pow_const r).ennreal_ofReal
  have hloss : ∀ {t : ℝ}, t ≤ D → lossFactor K F.U t δ ≤ lossFactor K F.U D δ := fun ht =>
    lossFactor_mono hK hU0.le ht
  have i1 := (w1 𝔟 c n S V K F m κ₀ hK hml z _ t1.measurable t1.mean t1.moment).trans
    (hloss ((le_max_left _ _).trans (le_max_left _ _)))
  have i2 := (w1 𝔟 c n S V K F m κ₀ hK hml z _ t2.measurable t2.mean t2.moment).trans
    (hloss ((le_max_left _ _).trans (le_max_left _ _)))
  have i3 := fun q => (w2 𝔟 c n S V K F m κ₀ hK hml z _ (t3 q).measurable (t3 q).mean
    (t3 q).moment).trans (hloss ((le_max_right _ _).trans (le_max_left _ _)))
  have i4 := (w3 𝔟 c n S V K F m κ₀ hK hml z _ t4.measurable t4.mean t4.moment).trans
    (hloss ((le_max_left _ _).trans (le_max_right _ _)))
  have i5 := (w4 𝔟 c n S V K F m κ₀ hK hml z _ t5.measurable t5.mean t5.moment).trans
    (hloss ((le_max_right _ _).trans (le_max_right _ _)))
  have hcur : ∀ h : Terminal d n → ℝ, 0 ≤ currentNormSq h := fun h =>
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (contactArea_pos d n).le
  have herr : ∀ᵐ x ∂V.law, ENNReal.ofReal (V.weight (x z) ^ r * (X x).cellError z (L x)) =
      ENNReal.ofReal (V.weight (x z) ^ r) * ENNReal.ofReal
          ((X x).termPot none (intVec z) ^ 2 * vecNormSq (vecGrad θ (intVec z))) +
        ENNReal.ofReal (V.weight (x z) ^ r) * ENNReal.ofReal (currentNormSq
          (fun a : Terminal d n => faceFlux ((X x).termField none) z a)) +
        ∑ q : Fin N₁ × Bool, ENNReal.ofReal (V.weight (x z) ^ r) * ENNReal.ofReal (currentNormSq
          (fun a : Terminal d n => faceFlux ((X x).termField (some q)) z a -
            flatCurrent ((X x).termField (some q) (intVec z)) a)) +
        ENNReal.ofReal (V.weight (x z) ^ r) * ENNReal.ofReal (currentNormSq
          (fun a : Terminal d n => faceFlux (fun y => (X x).θ y • (X x).meanFlux y) z a -
            flatCurrent ((X x).θ (intVec z) • (X x).meanFlux (intVec z)) a)) +
        ENNReal.ofReal (V.weight (x z) ^ r) * ENNReal.ofReal (L x ^ 2) := by
    filter_upwards [hml.cellEnv.one_le_weight] with x hx
    have h6 : 0 ≤ V.weight (x z) ^ r := Real.rpow_nonneg (by linarith [hx z]) _
    have h7 : 0 ≤ (X x).termPot none (intVec z) ^ 2 * vecNormSq (vecGrad θ (intVec z)) :=
      mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _)
    have h8 := Finset.sum_nonneg (s := Finset.univ) fun (q : Fin N₁ × Bool) _ =>
      hcur fun a : Terminal d n => faceFlux ((X x).termField (some q)) z a -
        flatCurrent ((X x).termField (some q) (intVec z)) a
    rw [← Finset.mul_sum, ← mul_add, ← mul_add, ← mul_add, ← mul_add, ENNReal.ofReal_mul h6,
      ← ENNReal.ofReal_sum_of_nonneg fun q _ => hcur _, ← ENNReal.ofReal_add h7 (hcur _),
      ← ENNReal.ofReal_add (add_nonneg h7 (hcur _)) h8,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg h7 (hcur _)) h8) (hcur _),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg h7 (hcur _)) h8) (hcur _))
        (sq_nonneg _)]
    rfl
  obtain ⟨e1, e2⟩ := lintegral_terms_le (hWm.mul t1.measurable) (hWm.mul t2.measurable)
    (fun q => hWm.mul (t3 q).measurable) (hWm.mul t4.measurable) (hWm.mul t5.measurable)
    i1 i2 i3 i4 i5
  refine ⟨L, hLip, ⟨e1.aemeasurable.congr (herr.mono fun x hx => hx.symm), ?_⟩, a1.aemeasurable,
    a2.trans (lossFactor_mono hK hU0.le (le_max_right _ _))⟩
  exact (lintegral_congr_ae herr).trans_le (e2.trans
    ((const_mul_lossFactor_le hK hU0.le hk1).trans (lossFactor_mono hK hU0.le (le_max_left _ _))))

end HDHC
