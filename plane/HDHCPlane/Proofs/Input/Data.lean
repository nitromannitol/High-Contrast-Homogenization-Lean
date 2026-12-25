import HDHC.Proofs.Foundation.ContrastMinimizers
import HDHC.Proofs.Foundation.ReferenceContrastGeOne
import HDHC.Proofs.Foundation.RescaledLaw
import HDHC.Proofs.Foundation.ScaleMoments
import HDHCPlane.Proofs.Cube.GoodSymmetry
import HDHCPlane.Proofs.Input.Data.Law
import HDHCPlane.Proofs.Input.Input
import HDHCPlane.Proofs.Input.UnitsGood
import HDHCPlane.Proofs.Kernel.StreamFunction
import HDHCPlane.Statements.Input.Data
import HDHCPlane.Statements.Input.HomogenizedMatrix

/-!
# Proposition `p:data`: the normalized data

Target `HDHC.Plane.Data.Stmt`, node S14. It is proved here from the statements
`CorrectorEnergy.Stmt` (S12) and `HomogenizedMatrix.Stmt` (S13), which are hypotheses, and from
`StreamFunction.proof`.

`Input` gives the data of the law of `𝐚ⁿ` and of its transpose. One sample shows, by
`HomogenizedMatrix`, that the matrix of the transposed law is the transpose, and bounds the matrix
by `C √Π`. The skew part `k̄` is then removed (`InputRescaling`), so both matrices become `s̄`.
-/

open MeasureTheory Matrix Filter
open scoped ENNReal

namespace HDHC.Plane

namespace P6

theorem translateCoeff_translateCoeff (n m : Fin 2 → ℤ) (a : CoeffSpace 2) :
    translateCoeff n (translateCoeff m a) = translateCoeff (n + m) a := by
  refine Subtype.ext (AEEqFun.ext ?_)
  have h1 : intVec (n + m) = intVec n + intVec (d := 2) m := by
    funext i
    simp [intVec]
  filter_upwards [translateCoeff_field_ae n (translateCoeff m a),
    translateCoeff_field_ae (n + m) a,
    (measurePreserving_add_right (volume : Measure (Vec 2))
      (intVec n)).quasiMeasurePreserving.ae (translateCoeff_field_ae m a)] with x e1 e2 e3
  refine e1.trans (e3.trans (Eq.trans ?_ e2.symm))
  rw [h1, add_assoc]

/-- The change of units `𝐚 ↦ t (𝐚 - H)` has an inverse. -/
theorem rescaleCoeff_inv (t : ℝ) (ht : 0 < t) (H : Mat 2) (hH : IsSkewMat H)
    (hH' : IsSkewMat (-(t • H))) (a : CoeffSpace 2) :
    rescaleCoeff t⁻¹ (inv_pos.2 ht) (-(t • H)) hH' (rescaleCoeff t ht H hH a) = a := by
  refine Subtype.ext (AEEqFun.ext ?_)
  filter_upwards [rescaleCoeff_field t⁻¹ (inv_pos.2 ht) (-(t • H)) hH'
    (rescaleCoeff t ht H hH a), rescaleCoeff_field t ht H hH a] with x h1 h2
  refine h1.trans ?_
  rw [h2, sub_neg_eq_add, ← smul_add, sub_add_cancel, inv_smul_smul₀ ht.ne']
  rfl

/-- A measurable set of full measure inside a set given almost surely. -/
theorem exists_measurable_subset {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {p : Ω → Prop} (h : ∀ᵐ a ∂P, p a) :
    ∃ G : Set Ω, MeasurableSet G ∧ (∀ᵐ a ∂P, a ∈ G) ∧ ∀ a ∈ G, p a := by
  refine ⟨(toMeasurable P {a | ¬p a})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_,
    fun a ha => ?_⟩
  · refine compl_mem_ae_iff.2 ?_
    rw [measure_toMeasurable]
    exact ae_iff.1 h
  · by_contra hp
    exact ha (subset_toMeasurable P _ hp)

/-- A bound for the integral of `f^p` gives a bound for the norm in `L^p`. -/
theorem eLpNorm_le_of_integral_rpow_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (h0 : ∀ a, 0 ≤ f a) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {B : ℝ} (hi : Integrable (fun a => f a ^ p.toReal) P)
    (h : ∫ a, f a ^ p.toReal ∂P ≤ B) :
    eLpNorm f p P ≤ ENNReal.ofReal (B ^ (1 / p.toReal)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hn : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hB : 0 ≤ B := (integral_nonneg fun a => Real.rpow_nonneg (h0 a) _).trans h
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hf.aestronglyMeasurable,
    ← ENNReal.ofReal_rpow_of_nonneg hB (by positivity)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have h1 : ∫⁻ a, ‖f a‖ₑ ^ p.toReal ∂P = ENNReal.ofReal (∫ a, f a ^ p.toReal ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun a => Real.rpow_nonneg (h0 a) _)]
    refine lintegral_congr fun a => ?_
    rw [Real.enorm_eq_ofReal (h0 a), ENNReal.ofReal_rpow_of_nonneg (h0 a) hn.le]
  rw [h1]
  exact ENNReal.ofReal_le_ofReal h

end P6

open P6 in
/-- S14, `p:data`, from S12 and S13. -/
theorem Data.proof_of (hE : CorrectorEnergy.Stmt) (hHom : HomogenizedMatrix.Stmt) :
    Data.Stmt := by
  intro γ h0 h1
  have hSt := StreamFunction.proof
  obtain ⟨κ, CI, mI, hκ, hκ4, hCI, hIn⟩ := Input.proof γ h0 h1
  obtain ⟨CH, hCH, hHom⟩ := hHom γ h0 h1
  obtain ⟨mE, CE, hCE, hEn⟩ := hE γ h0 h1
  set C₁ : ℝ := 4 * (1 + CH ^ 2) with hC₁
  set Cc : ℝ := max (16 * CI) (3 * CE * (2 * CI) ^ mE) with hCc
  set c : Consts := ⟨γ, κ, mI + mE + 1, Cc⟩ with hc
  have hC11 : 1 ≤ C₁ := by nlinarith [sq_nonneg CH]
  have hvalid : c.IsValid :=
    ⟨h0, h1, hκ, hκ4, le_trans (by linarith) (le_max_left (16 * CI) _)⟩
  refine ⟨c, C₁, hvalid, rfl, hC11, fun K hK => ?_⟩
  obtain ⟨MI, hIn⟩ := hIn K hK
  -- the moments of `H`
  have hsm : ∀ n : ℝ, ∃ C₀ : ℝ, 0 < n → ∀ (P : Measure (CoeffSpace 2)) (E₀ : BlockMat 2)
      (Ψ : ℝ → ℝ) (S : CoeffSpace 2 → ℝ), IsProbabilityMeasure P →
      CoarseEllipticity P E₀ γ K Ψ S →
        Integrable (fun a => (3 * max 1 (S a)) ^ n) P ∧
          ∫ a, (3 * max 1 (S a)) ^ n ∂P ≤ (2 * K) ^ C₀ := by
    intro n
    by_cases hn : 0 < n
    · obtain ⟨C₀, h⟩ := ScaleMoments.proof n hn
      exact ⟨C₀, fun _ P E₀ Ψ S hP hco => (h K hK 2 P E₀ γ Ψ S hP hco).1⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose C0 hC0 using hsm
  set MH : ℝ≥0∞ → ℝ := fun p => ((2 * K) ^ C0 p.toReal) ^ (1 / p.toReal) with hMH
  set M : ℝ≥0∞ → ℝ := fun p => max (4 * max (MI p) 0) (MH p) with hM
  refine ⟨M, fun P E₀ Ψ S h => ?_⟩
  have hP := h.isProbabilityMeasure
  set Pi := referenceContrast E₀ with hPid
  have hPi : 1 ≤ Pi := ReferenceContrastGeOne.proof 2 P E₀ γ K Ψ S hP h.coarse
  have hPi0 : 0 ≤ Pi := zero_le_one.trans hPi
  set Λ := C₁ * Pi ^ (3 / 2 : ℝ) with hΛ
  obtain ⟨⟨H₀, hH₀⟩, -, -, -, -, ht⟩ :=
    ContrastMinimizers.proof 2 E₀ h.coarse.E₀_isSymm h.coarse.E₀_posDef
  set t := balanceFactor E₀ with htd
  -- the units of Section 2
  set T0 := rescaleCoeff t ht H₀ hH₀.1 with hT0
  have hskew0 : IsSkewMat (-(t • H₀)) := by
    have := hH₀.1
    unfold IsSkewMat at *
    rw [Matrix.transpose_neg, Matrix.transpose_smul, this, smul_neg]
  set Sn : CoeffSpace 2 → ℝ := fun b => S (rescaleCoeff t⁻¹ (inv_pos.2 ht) _ hskew0 b) with hSn
  have hSnT : ∀ a, Sn (T0 a) = S a := fun a =>
    congrArg S (rescaleCoeff_inv t ht H₀ hH₀.1 hskew0 a)
  obtain ⟨I, I', hI, hI', hΩ, hX⟩ := hIn P E₀ Ψ S h H₀ hH₀ ht Sn hSnT
  have hT0m : Measurable T0 := (RescaledLaw.proof 2 t ht H₀ hH₀.1).1 Set.univ
  set Pn := P.map T0 with hPn
  obtain ⟨hTm, hTt, hTr⟩ := TransposedLaw.proof 2
  have hTmeas : Measurable (transposeCoeff (d := 2)) := hTm Set.univ
  -- the cubes of `UnitsGood`
  have hunits := UnitsGood.proof P E₀ γ K Ψ S h H₀ hH₀ ht
  -- one sample, for `l:abar`
  obtain ⟨a₁, ha1, ha2⟩ : ∃ a, T0 a ∈ I.Ω ∧ _ :=
    ((ae_of_ae_map hT0m.aemeasurable hI.ae_mem).and hunits).exists
  have ha1' : transposeCoeff (T0 a₁) ∈ I'.Ω := (hΩ _).2 ha1
  have hgood1 : ∀ i : ℤ, I.X (T0 a₁) ≤ (3 : ℝ) ^ i →
      IsGood γ (2 * √Pi) (latticeCube 0 i) (T0 a₁) := by
    intro i hi
    have h3 := (ha2 0).1 i
    rw [translateCoeff_zero] at h3
    exact h3 ((hSnT a₁ ▸ hI.source_le _).trans hi)
  obtain ⟨hstar, hlow, hop⟩ := hHom κ CI Pi hκ hPi (T0 a₁) I.abar I'.abar _ _ _ _ hI.posDef
    hI'.posDef (hI.isCorrector _ ha1) (hI'.isCorrector _ ha1') hgood1
  -- the matrix `s̄` and the skew part
  set s := symmPart I.abar with hsd
  set k := skewPart I.abar with hkd
  have hs : s.PosDef := hI.posDef
  have hk : IsSkewMat k := isSkewMat_skewPart _
  set B := CH * √Pi with hBd
  have hsq : 1 ≤ √Pi := Real.one_le_sqrt.2 hPi
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hCH hsq
  have hsop : opNorm s ≤ B := (opNorm_symmPart_le _).trans hop
  have hkop : opNorm k ≤ B := (opNorm_skewPart_le _).trans hop
  have hsinv : opNorm s⁻¹ ≤ B := by
    have h3 := opNorm_inv_le hs (μ := B⁻¹) (inv_pos.2 (one_pos.trans_le hB)) fun x => by
      refine le_trans (le_of_eq ?_) (hlow x)
      rw [hBd, mul_inv]
    rwa [inv_inv] at h3
  have hsqsq : √Pi * √Pi = Pi := Real.mul_self_sqrt hPi0
  have hpow : Pi ^ (3 / 2 : ℝ) = Pi * √Pi := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (one_pos.trans_le hPi), Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hPiΛ : Pi ≤ Λ := by
    rw [hΛ, hpow]
    calc Pi = 1 * (Pi * 1) := by ring
      _ ≤ C₁ * (Pi * √Pi) :=
        mul_le_mul hC11 (mul_le_mul_of_nonneg_left hsq hPi0) (by positivity) (by positivity)
  have hBΛ : B ^ 2 ≤ Λ := by
    have h3 : B ^ 2 = CH ^ 2 * Pi := by rw [hBd, mul_pow, sq √Pi, hsqsq]
    rw [h3, hΛ, hpow]
    refine mul_le_mul (by nlinarith [sq_nonneg CH]) ?_ hPi0 (by positivity)
    exact le_mul_of_one_le_right hPi0 hsq
  have hΛk : 2 * (1 + opNorm k ^ 2) * (2 * √Pi) ≤ Λ := by
    have h3 : opNorm k ^ 2 ≤ CH ^ 2 * Pi := by
      have := pow_le_pow_left₀ (opNorm_nonneg k) hkop 2
      rwa [hBd, mul_pow, sq √Pi, hsqsq] at this
    have h4 : 1 + opNorm k ^ 2 ≤ (1 + CH ^ 2) * Pi := by nlinarith [sq_nonneg CH]
    rw [hΛ, hpow, hC₁]
    calc 2 * (1 + opNorm k ^ 2) * (2 * √Pi) = 4 * (1 + opNorm k ^ 2) * √Pi := by ring
      _ ≤ 4 * ((1 + CH ^ 2) * Pi) * √Pi := by gcongr
      _ = _ := by ring
  -- the new units
  set H := H₀ + t⁻¹ • k with hHd
  have hH : IsSkewMat H := by
    have h3 := hH₀.1
    have h4 := hk
    unfold IsSkewMat at *
    rw [hHd, Matrix.transpose_add, Matrix.transpose_smul, h3, h4, smul_neg, neg_add]
  have hskew : IsSkewMat (-(t • H)) := by
    have := hH
    unfold IsSkewMat at *
    rw [Matrix.transpose_neg, Matrix.transpose_smul, this, smul_neg]
  have hk' : IsSkewMat (-k) := by
    have := hk
    unfold IsSkewMat at *
    rw [Matrix.transpose_neg, this]
  set T := rescaleCoeff t ht H hH with hT
  set Tinv := rescaleCoeff t⁻¹ (inv_pos.2 ht) (-(t • H)) hskew with hTinv
  set R1 := rescaleCoeff 1 one_pos k hk with hR1
  set R1' := rescaleCoeff 1 one_pos (-k) hk' with hR1'
  have hTR : ∀ a, R1 (T0 a) = T a := by
    intro a
    refine Subtype.ext (AEEqFun.ext ?_)
    filter_upwards [rescaleCoeff_field 1 one_pos k hk (T0 a),
      rescaleCoeff_field t ht H₀ hH₀.1 a, rescaleCoeff_field t ht H hH a] with x e1 e2 e3
    refine e1.trans (Eq.trans ?_ e3.symm)
    rw [hT0, e2, one_smul, hHd, ← sub_sub, smul_sub t (a.field x - H₀), smul_inv_smul₀ ht.ne']
  have hTinvT : ∀ a, Tinv (T a) = a := rescaleCoeff_inv t ht H hH hskew
  have hTm' : Measurable T := (RescaledLaw.proof 2 t ht H hH).1 Set.univ
  have hTim : Measurable Tinv := (RescaledLaw.proof 2 _ (inv_pos.2 ht) _ hskew).1 Set.univ
  have hR1m : Measurable R1 := (RescaledLaw.proof 2 1 one_pos k hk).1 Set.univ
  have hR1m' : Measurable R1' := (RescaledLaw.proof 2 1 one_pos (-k) hk').1 Set.univ
  have htrR : ∀ a, transposeCoeff (R1 a) = R1' (transposeCoeff a) := fun a =>
    P4.transposeCoeff_rescaleCoeff 1 one_pos k hk hk' a
  have htrR' : ∀ c, transposeCoeff (R1' c) = R1 (transposeCoeff c) := fun c => by
    have h3 := congrArg transposeCoeff (htrR (transposeCoeff c))
    simpa only [transposeCoeff_transposeCoeff] using h3.symm
  have hR1T0 : ∀ a, Tinv (R1 (T0 a)) = a := fun a => by rw [hTR, hTinvT]
  -- the data of `p:input` in the new units
  set S0 : CoeffSpace 2 → ℝ := fun b => S (Tinv b) with hS0
  have hS0R : ∀ a, S0 (R1 (T0 a)) = S a := fun a => congrArg S (hR1T0 a)
  have hQR : Pn.map R1 = P.map T := by
    rw [hPn, Measure.map_map hR1m hT0m]
    exact congrArg (fun f => P.map f) (funext hTR)
  set Q := P.map T with hQd
  have hQR' : (Pn.map transposeCoeff).map R1' = Q.map transposeCoeff := by
    rw [← hQR, Measure.map_map hR1m' hTmeas, Measure.map_map hTmeas hR1m]
    exact congrArg (fun f => Pn.map f) (funext fun a => (htrR a).symm)
  obtain ⟨I1, habar, hΩ1, hX1, -, hI1⟩ :=
    InputRescaling.proof κ CI mI MI Pi Pn Sn S0 I 1 one_pos k hk hI (fun a => by
      change S0 (R1 a) = S (rescaleCoeff t⁻¹ (inv_pos.2 ht) _ hskew0 a)
      set b := rescaleCoeff t⁻¹ (inv_pos.2 ht) _ hskew0 a with hb
      have h3 : T0 b = a := by
        refine Subtype.ext (AEEqFun.ext ?_)
        filter_upwards [rescaleCoeff_field t ht H₀ hH₀.1 b,
          rescaleCoeff_field t⁻¹ (inv_pos.2 ht) _ hskew0 a] with x e1 e2
        refine e1.trans ?_
        rw [hb, e2, sub_neg_eq_add, smul_sub, smul_inv_smul₀ ht.ne', add_sub_cancel_right]
        rfl
      rw [← h3, hS0R])
  have hSn0 : ∀ a, S0 (R1 a) = Sn a := by
    intro a
    have h3 : T0 (rescaleCoeff t⁻¹ (inv_pos.2 ht) _ hskew0 a) = a := by
      refine Subtype.ext (AEEqFun.ext ?_)
      filter_upwards [rescaleCoeff_field t ht H₀ hH₀.1
          (rescaleCoeff t⁻¹ (inv_pos.2 ht) _ hskew0 a),
        rescaleCoeff_field t⁻¹ (inv_pos.2 ht) _ hskew0 a] with x e1 e2
      refine e1.trans ?_
      rw [e2, sub_neg_eq_add, smul_sub, smul_inv_smul₀ ht.ne', add_sub_cancel_right]
      rfl
    conv_lhs => rw [← h3]
    rw [hS0R]
  obtain ⟨I1', habar', hΩ1', hX1', -, hI1'⟩ :=
    InputRescaling.proof κ CI mI MI Pi (Pn.map transposeCoeff) (Sn ∘ transposeCoeff)
      (S0 ∘ transposeCoeff) I' 1 one_pos (-k) hk' hI' (fun c => by
        change S0 (transposeCoeff (R1' c)) = Sn (transposeCoeff c)
        rw [htrR', hSn0])
  rw [hQR] at hI1
  rw [hQR'] at hI1'
  have hab : I1.abar = s := by
    rw [habar, one_smul, sub_eq_iff_eq_add, symmPart_add_skewPart]
  have hab' : I1'.abar = s := by
    rw [habar', one_smul, sub_neg_eq_add, hstar, transpose_eq_symmPart_sub, sub_add_cancel]
  have hsurj : ∀ b, ∃ a, b = R1 a := by
    intro b
    have hk1 : IsSkewMat (-((1 : ℝ) • k)) := by rwa [one_smul]
    refine ⟨rescaleCoeff (1 : ℝ)⁻¹ (inv_pos.2 one_pos) (-((1 : ℝ) • k)) hk1 b, ?_⟩
    refine Subtype.ext (AEEqFun.ext ?_)
    filter_upwards [rescaleCoeff_field 1 one_pos k hk
        (rescaleCoeff (1 : ℝ)⁻¹ (inv_pos.2 one_pos) (-((1 : ℝ) • k)) hk1 b),
      rescaleCoeff_field (1 : ℝ)⁻¹ (inv_pos.2 one_pos) (-((1 : ℝ) • k)) hk1 b] with x e1 e2
    refine Eq.trans ?_ e1.symm
    rw [e2, inv_one, one_smul, one_smul, one_smul, sub_neg_eq_add, add_sub_cancel_right]
    rfl
  have hΩ2 : ∀ b, transposeCoeff b ∈ I1'.Ω ↔ b ∈ I1.Ω := by
    intro b
    obtain ⟨a, rfl⟩ := hsurj b
    rw [htrR, hΩ1', hΩ, hΩ1]
  have hX2 : ∀ b, I1'.X (transposeCoeff b) = I1.X b := by
    intro b
    obtain ⟨a, rfl⟩ := hsurj b
    rw [htrR, hX1', hX, hX1]
  -- the event on which the cubes are good
  have hQprob : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hTm'.aemeasurable).2 hP
  have hTcomm : ∀ (n : Fin 2 → ℤ) a, T (translateCoeff n a) = translateCoeff n (T a) :=
    (RescaledLaw.proof 2 t ht H hH).2.1
  have hTicomm : ∀ (n : Fin 2 → ℤ) a, Tinv (translateCoeff n a) = translateCoeff n (Tinv a) :=
    (RescaledLaw.proof 2 _ (inv_pos.2 ht) _ hskew).2.1
  obtain ⟨-, -, hQlaw⟩ := RescaledLaw.proof 2 t ht H hH
  have hQstat : IsStationaryLaw Q := (hQlaw P hP).1 h.stationary
  have hQunit : IsUnitRangeLaw Q := (hQlaw P hP).2.1 h.unitRange
  obtain ⟨G0, hG0m, hG0ae, hG0⟩ := exists_measurable_subset hunits
  set G : Set (CoeffSpace 2) := ⋂ n : Fin 2 → ℤ, translateCoeff n ⁻¹' (Tinv ⁻¹' G0) with hGd
  have hGm : MeasurableSet G :=
    MeasurableSet.iInter fun n => measurable_translateCoeff n (hTim hG0m)
  have hGae : ∀ᵐ b ∂Q, b ∈ G := by
    have h3 : ∀ᵐ b ∂Q, Tinv b ∈ G0 := by
      rw [hQd, ae_map_iff (p := fun b => Tinv b ∈ G0) hTm'.aemeasurable (hTim hG0m)]
      simpa only [hTinvT] using hG0ae
    have h4 : ∀ n : Fin 2 → ℤ, ∀ᵐ b ∂Q, Tinv (translateCoeff n b) ∈ G0 := by
      intro n
      have hmp : MeasurePreserving (translateCoeff n) Q Q :=
        ⟨measurable_translateCoeff n, hQstat n⟩
      exact hmp.quasiMeasurePreserving.ae h3
    filter_upwards [ae_all_iff.2 h4] with b hb
    exact Set.mem_iInter.2 hb
  have hGinv : ∀ m : Fin 2 → ℤ, translateCoeff m ⁻¹' G = G := by
    intro m
    ext b
    simp only [hGd, Set.mem_preimage, Set.mem_iInter, translateCoeff_translateCoeff]
    constructor
    · intro hb n
      have := hb (n - m)
      rwa [sub_add_cancel] at this
    · intro hb n
      exact hb (n + m)
  have hGunits : ∀ b ∈ G, ∀ n : Fin 2 → ℤ,
      (∀ i : ℤ, S0 (translateCoeff n b) ≤ (3 : ℝ) ^ i → IsGood γ Λ (latticeCube n i) b) ∧
        IsGood γ (Λ * (3 * max 1 (S0 (translateCoeff n b)))) (unitCell n) b := by
    intro b hb n
    have hb0 : Tinv b ∈ G0 := by
      have := Set.mem_iInter.1 hb 0
      rwa [Set.mem_preimage, translateCoeff_zero] at this
    set a := Tinv b with ha
    have hTa : T a = b := by
      refine Subtype.ext (AEEqFun.ext ?_)
      filter_upwards [rescaleCoeff_field t ht H hH a,
        rescaleCoeff_field t⁻¹ (inv_pos.2 ht) _ hskew b] with x e1 e2
      refine e1.trans ?_
      rw [ha, e2, sub_neg_eq_add, smul_sub, smul_inv_smul₀ ht.ne', add_sub_cancel_right]
      rfl
    have hSb : S0 (translateCoeff n b) = S (translateCoeff n a) := by
      rw [ha]
      exact congrArg S (hTicomm n b)
    have hsym : ∀ (R : Cube 2) (L : ℝ), IsGood γ L R (T0 a) →
        IsGood γ (2 * (1 + opNorm k ^ 2) * L) R b := by
      intro R L hR
      have h3 := (GoodSymmetry.proof γ L R (T0 a) h0).2.1 k hk hR
      change IsGood γ _ R (R1 (T0 a)) at h3
      rwa [hTR, hTa] at h3
    obtain ⟨g1, g2⟩ := hG0 a hb0 n
    rw [hSb]
    refine ⟨fun i hi => isGood_mono (hsym _ _ (g1 i hi)) hΛk, ?_⟩
    refine isGood_mono (hsym _ _ g2) ?_
    have h5 : 0 ≤ 3 * max 1 (S (translateCoeff n a)) := by
      have := le_max_left 1 (S (translateCoeff n a))
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hΛk h5
  -- the moments of `H`
  have hS0m : Measurable S0 := h.coarse.measurable_S.comp hTim
  have hHm : Measurable fun b => 3 * max 1 (S0 b) := (measurable_const.max hS0m).const_mul 3
  have hMHQ : ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
      eLpNorm (fun b => 3 * max 1 (S0 b)) p Q ≤ ENNReal.ofReal (M p) := by
    intro p hp hp'
    have hn : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
    obtain ⟨hi, hint⟩ := hC0 p.toReal hn P E₀ Ψ S hP h.coarse
    have h3 : eLpNorm (fun b => 3 * max 1 (S0 b)) p Q =
        eLpNorm (fun a => 3 * max 1 (S a)) p P := by
      rw [hQd, eLpNorm_map_measure hHm.aestronglyMeasurable hTm'.aemeasurable]
      congr 1
      funext a
      simp only [Function.comp, hS0, hTinvT]
    rw [h3]
    refine (eLpNorm_le_of_integral_rpow_le ((measurable_const.max
      h.coarse.measurable_S).const_mul 3) (fun a => ?_) hp hp' hi hint).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    have := le_max_left 1 (S a)
    linarith
  -- the transposed law
  obtain ⟨hPt, -⟩ := (hTr P hP).1 E₀ γ K Ψ S h
  have htrQ : Q.map transposeCoeff =
      (P.map transposeCoeff).map (rescaleCoeff t ht (-H) (by
        have := hH
        unfold IsSkewMat at *
        rw [Matrix.transpose_neg, this])) := by
    have hnH : IsSkewMat (-H) := by
      have := hH
      unfold IsSkewMat at *
      rw [Matrix.transpose_neg, this]
    rw [hQd, Measure.map_map hTmeas hTm',
      Measure.map_map ((RescaledLaw.proof 2 t ht (-H) hnH).1 Set.univ) hTmeas]
    exact congrArg (fun f => P.map f)
      (funext fun a => P4.transposeCoeff_rescaleCoeff t ht H hH hnH a)
  have hQt : IsProbabilityMeasure (Q.map transposeCoeff) :=
    (Measure.isProbabilityMeasure_map_iff hTmeas.aemeasurable).2 hQprob
  have hQtlaw : IsStationaryLaw (Q.map transposeCoeff) ∧
      IsUnitRangeLaw (Q.map transposeCoeff) := by
    have hnH : IsSkewMat (-H) := by
      have := hH
      unfold IsSkewMat at *
      rw [Matrix.transpose_neg, this]
    obtain ⟨-, -, hR⟩ := RescaledLaw.proof 2 t ht (-H) hnH
    have h3 := hR (P.map transposeCoeff) hPt.isProbabilityMeasure
    rw [htrQ]
    exact ⟨h3.1 hPt.stationary, h3.2.1 hPt.unitRange⟩
  have htrtr : ∀ f : CoeffSpace 2 → ℝ, Measurable f → ∀ p,
      eLpNorm (f ∘ transposeCoeff) p (Q.map transposeCoeff) = eLpNorm f p Q := by
    intro f hf p
    rw [eLpNorm_map_measure (hf.comp hTmeas).aestronglyMeasurable hTmeas.aemeasurable]
    congr 1
    funext a
    simp only [Function.comp, transposeCoeff_transposeCoeff]
  set G' : Set (CoeffSpace 2) := transposeCoeff ⁻¹' G with hG'd
  have hG'ae : ∀ᵐ b ∂(Q.map transposeCoeff), b ∈ G' := by
    rw [ae_map_iff (p := fun b => b ∈ G') hTmeas.aemeasurable (hTmeas hGm)]
    simpa only [hG'd, Set.mem_preimage, transposeCoeff_transposeCoeff] using hGae
  have hG'inv : ∀ m : Fin 2 → ℤ, translateCoeff m ⁻¹' G' = G' := by
    intro m
    ext b
    have h3 := Set.ext_iff.1 (hGinv m) (transposeCoeff b)
    rw [Set.mem_preimage] at h3
    change transposeCoeff (translateCoeff m b) ∈ G ↔ transposeCoeff b ∈ G
    rw [hTt]
    exact h3
  have hG'units : ∀ b ∈ G', ∀ n : Fin 2 → ℤ,
      (∀ i : ℤ, (S0 ∘ transposeCoeff) (translateCoeff n b) ≤ (3 : ℝ) ^ i →
        IsGood γ Λ (latticeCube n i) b) ∧
        IsGood γ (Λ * (3 * max 1 ((S0 ∘ transposeCoeff) (translateCoeff n b)))) (unitCell n)
          b := by
    intro b hb n
    have h3 := hGunits (transposeCoeff b) hb n
    have h4 : (S0 ∘ transposeCoeff) (translateCoeff n b) =
        S0 (translateCoeff n (transposeCoeff b)) := congrArg S0 (hTt n b)
    rw [h4]
    exact ⟨fun i hi => (GoodSymmetry.proof γ _ _ b h0).1.1 (h3.1 i hi),
      (GoodSymmetry.proof γ _ _ b h0).1.1 h3.2⟩
  -- the two sets of data
  have hmE : mE + 1 ≤ c.m := by change mE + 1 ≤ mI + mE + 1; omega
  have hmI : mI ≤ c.m := by change mI ≤ mI + mE + 1; omega
  have hD := isHomLaw_homData (c := c) (M := M) (Q := Q) (I := I1) (G := G) (S := S0) (s := s)
    (Λ := Λ) hSt hs hB hsop hsinv hBΛ hPi0 hPiΛ hκ rfl hCI hCE hmE hmI (le_max_left _ _)
    (le_max_right _ _) hEn hQprob hQstat hQunit hI1 hab hS0m hGm hGae hGinv
    (fun b hb n => (hGunits b hb n).1) (fun b hb n => (hGunits b hb n).2)
    (fun p => le_max_left _ _) hMHQ
  have hD' := isHomLaw_homData (c := c) (M := M) (Q := Q.map transposeCoeff) (I := I1') (G := G')
    (S := S0 ∘ transposeCoeff) (s := s) (Λ := Λ) hSt hs hB hsop hsinv hBΛ hPi0 hPiΛ hκ rfl hCI
    hCE hmE hmI (le_max_left _ _) (le_max_right _ _) hEn hQt hQtlaw.1 hQtlaw.2 hI1' hab'
    (hS0m.comp hTmeas) (hTmeas hGm) hG'ae hG'inv (fun b hb n => (hG'units b hb n).1)
    (fun b hb n => (hG'units b hb n).2) (fun p => le_max_left _ _) (fun p hp hp' => by
      refine le_trans (le_of_eq ?_) (hMHQ p hp hp')
      exact htrtr _ hHm p)
  refine ⟨t, ht, H, hH, homData s I1 G S0, homData s I1' G' (S0 ∘ transposeCoeff), hD, hD', rfl,
    fun a => ?_, fun a => ?_, fun a => ?_⟩
  · change transposeCoeff a ∈ I1'.Ω ∩ G' ↔ a ∈ I1.Ω ∩ G
    rw [Set.mem_inter_iff, Set.mem_inter_iff, hΩ2, hG'd, Set.mem_preimage,
      transposeCoeff_transposeCoeff]
  · change 4 * I1'.X (transposeCoeff a) = 4 * I1.X a
    rw [hX2]
  · change 3 * max 1 (S0 (transposeCoeff (transposeCoeff a))) = 3 * max 1 (S0 a)
    rw [transposeCoeff_transposeCoeff]

end HDHC.Plane
