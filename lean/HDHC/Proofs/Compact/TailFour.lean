module

public import HDHC.Statements.Compact.TailFour
public import HDHC.Statements.Compact.FieldBounds
public import HDHC.Statements.Compact.LevelDecay
public import HDHC.Statements.Compact.CellSamples
public import HDHC.Proofs.Compact.CellSumVariance
public import HDHC.Proofs.Compact.FirstAverages.Sum
public import HDHC.Proofs.Compact.TailFour.Fields
public import HDHC.Proofs.Compact.TailFour.LongMoment

/-!
# The tail of kernel means for `d ≥ 4`

`TailFour.Stmt`, node C8. With `Π` a power of `2KU`, the second moment of the mean over `l A B(0,1)`
is at most `Π l^(-7/4)`: for `l ≤ Π` by the field bounds of C4, for `l > Π` by C7g and C5 at `a =
15/16` and `t ≈ Π l²`. The field bounds give a moment of an order `p > 1` of the square, and
Hölder's inequality with the exponents `7/6`, `7` inserts the weight and leaves `l^(-3/2)`.

Inputs: `FluxVariance.Stmt`, `CellSamples.Stmt`, `FieldBounds.Stmt` and `LevelDecay.Stmt`.
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ContDiff ENNReal

namespace HDHC

open K7

/-- C8, from (6.6), (7.7), C4 and N4 with N8. -/
theorem TailFour.proof_of (hFlux : FluxVariance.Stmt) (hSam : CellSamples.Stmt)
    (hFB : FieldBounds.Stmt) (hLD : LevelDecay.Stmt) : TailFour.Stmt := by
  intro d 𝔟 h c hd hh hc ρ hρ M₁ a hM₁ ha
  have hd1 : 1 ≤ d := by omega
  have hd3 : 3 ≤ d := by omega
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨s, k, C₀, δ₁, cw, hk, hδ₁, -, hlevel⟩ :=
    hLD d 𝔟 c (15 / 16) 3 hd3 hc (by norm_num)
      (lt_min (by norm_num) (by linarith))
      (by
        rw [div_lt_iff₀ (by linarith : (0 : ℝ) < d - 2)]
        linarith)
  set M : ℝ := max k 3 with hM
  obtain ⟨p₁, hp₁, hfb⟩ := hFB d 𝔟 s c (15 / 16) C₀ δ₁ M cw hd3 hc (by norm_num) hδ₁
  obtain ⟨CB, hCB, hfield⟩ := hfb ρ hρ 0 0 0 1 le_rfl one_pos
  obtain ⟨Cv, hCv, hvar⟩ := CellSumVariance.proof_of hFlux d 𝔟 s c (15 / 16) C₀ δ₁ cw hd3 hc
    (by norm_num) hδ₁ (1 / 32) (by norm_num)
  obtain ⟨Cs, hCs, hsam⟩ := hSam d 𝔟 s c (15 / 16) C₀ δ₁ M cw hd3 hc (by norm_num) hδ₁ ρ hρ
    1 one_pos
  set p : ℝ := p₁ / 2 with hp
  have hp1 : 1 < p := by rw [hp]; linarith
  set q : ℝ := p.conjExponent with hq
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  set N₁ : ℝ := 2 ^ d * (1 + 3 ^ d) * 2 ^ d * 3 ^ d with hN₁
  set Θ : ℝ := (2 * (d + 1)) ^ d with hΘdef
  have hN₁0 : 0 ≤ N₁ := by positivity
  have hΘ0 : 0 ≤ Θ := by positivity
  set eT : ℝ := 1 + 2 * M₁ + k + 3 with heT
  set eI : ℝ := 2 + 2 * d + (Cs + 2 + 2 * M₁) + (Cv + 2 * eT + 3 + M₁ * d + 2 * Θ) with heI
  set e1 : ℝ := N₁ + CB + 2 * M₁ + eI with he1
  set bm : ℝ := max 1 (7 * a * q) with hbm
  set mb : ℝ := max 0 (𝔟.moment bm) with hmb
  have heT0 : 0 ≤ eT := by linarith
  have hM₁d : 0 ≤ M₁ * d := mul_nonneg hM₁ (Nat.cast_nonneg _)
  have heI0 : 0 ≤ eI := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  have he10 : 0 ≤ e1 := by linarith
  have hmb0 : 0 ≤ mb := le_max_left _ _
  refine ⟨e1 + mb + N₁ + CB, by linarith, ?_⟩
  intro n S _ _ V K hn hK hV F hF b u₁ u₂ hform hmin A l χ hA hnorm hl hrad hχ x z₀
  have := hV.isProbabilityMeasure
  obtain ⟨m, κ₀, hML, hdec⟩ := hlevel n S V K hn hK hV F hF
  set E := F.walkEnv V m κ₀ with hEdef
  have hE : E.IsEnvironment s K F.U := hML.environment
  have : IsProbabilityMeasure E.law := hE.isProbabilityMeasure
  have hK1 : 1 ≤ K := hK.le
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU : 1 ≤ F.U := by
    obtain ⟨y, hy⟩ := hE.isNetworkField.exists
    exact hy.one_le_U
  have hU0 : 0 < F.U := by linarith
  -- the number `D = 2 K U`
  set D : ℝ := 2 * K * F.U with hD
  have h2KD : 2 * K ≤ D := le_mul_of_one_le_right h2K0.le hU
  have hD2 : 2 ≤ D := le_trans (by linarith) h2KD
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have hUD : F.U ≤ D := le_mul_of_one_le_left hU0.le h2K1
  have hDm : ∀ e e' : ℝ, e ≤ e' → D ^ e ≤ D ^ e' := fun e e' h =>
    Real.rpow_le_rpow_of_exponent_le hD1 h
  have hDp : ∀ e : ℝ, 0 ≤ D ^ e := fun e => Real.rpow_nonneg hD0.le _
  have hDa : ∀ e e' : ℝ, D ^ e * D ^ e' = D ^ (e + e') := fun e e' =>
    (Real.rpow_add hD0 e e').symm
  have hconst : ∀ C : ℝ, 0 ≤ C → C ≤ D ^ C := by
    intro C hC
    have h1 := const_le_rpow hC (le_trans hK1 (le_mul_of_one_le_right (by linarith) hU) :
      (1 : ℝ) ≤ K * F.U)
    rwa [← mul_assoc] at h1
  have h2KpD : ∀ e : ℝ, 0 ≤ e → (2 * K) ^ e ≤ D ^ e := fun e he =>
    Real.rpow_le_rpow h2K0.le h2KD he
  -- the ellipsoid
  set P : ℝ := D ^ M₁ with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hD1 hM₁
  have hP0 : 0 < P := by linarith
  have hAn : opNorm A ≤ P := le_trans (le_add_of_nonneg_right (norm_nonneg _)) hnorm
  have hAin : opNorm A⁻¹ ≤ P := le_trans (le_add_of_nonneg_left (norm_nonneg _)) hnorm
  have hl0 : 0 < l := by linarith
  set L : Mat d := l • A with hL
  have hLpd : L.PosDef := hA.smul hl0
  have hχ2 : IsKernel 2 χ := isKernel_mono hχ (by omega)
  -- the fields
  set G : Sample d S → Vec d → Vec d := minGrad b u₁ u₂ with hG
  set H : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ :=
    fun s' => pairCurrent F (u₁ s') (u₂ s') s' with hH
  have hET : E.transpose.IsEnvironment s K F.U :=
    (EnvironmentTranspose.proof d n s S E K F.U hE).1
  have hHm : ∀ z a', Measurable fun s' => H s' z a' := by
    intro z a'
    have h1 := measurable_cellVolt_mulVec hE (g := u₁) hmin.forward.measurable_volt z a'
    have h2 := measurable_cellVolt_mulVec hET (g := u₂) hmin.adjoint.measurable_volt z a'
    exact (h1.sub h2).const_mul √F.U
  have hT₀ : (1 : ℝ) ≤ (2 * K) ^ k := Real.one_le_rpow h2K1 hk
  set T₀ : ℝ := (2 * K) ^ k * F.U ^ (3 : ℝ) with hT₀def
  have hU3 : F.U ≤ F.U ^ (3 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hU (show (1 : ℝ) ≤ 3 by norm_num)
    rwa [Real.rpow_one] at h
  have hUT : F.U ≤ T₀ := hU3.trans (le_mul_of_one_le_left (Real.rpow_nonneg hU0.le _) hT₀)
  have hT1 : 1 ≤ T₀ := hU.trans hUT
  have hTM : T₀ ≤ D ^ M := by
    rw [hD, Real.mul_rpow h2K0.le hU0.le]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le hU (le_max_right _ _)) (Real.rpow_nonneg hU0.le _)
      (Real.rpow_nonneg h2K0.le _)
  obtain ⟨-, hGm, hX⟩ := hfield n S V K hn hK F m κ₀ T₀ hML hT1 hTM hdec b u₁ u₂ hform hmin
  have hcell : ∀ z, lqNorm p (cellSup ρ b.2 G H z) V.law ≤ ENNReal.ofReal (D ^ CB) := by
    intro z
    have hz : z ∈ latticeBox 0 z := mem_latticeBox_iff.2 fun i => by simp
    exact lqNorm_cellSup_le (by linarith) ρ b.2 G H z Fin.elim0 _ _ (hX Fin.elim0 z z hz).2
  -- the two kernel means
  set PF : Sample d S → Vec d := fun s' => kernelMean χ L (G s') x with hPF
  set PJ : Sample d S → Vec d := fun s' => kernelMean χ L (minFlux F ρ b u₁ u₂ s') x with hPJ
  set Y : Sample d S → ℝ≥0∞ := fun s' =>
    ENNReal.ofReal (vecNormSq (PF s')) + ENNReal.ofReal (vecNormSq (PJ s')) with hY
  have hPFm : Measurable PF := measurable_kernelMean_sample hχ.contDiff.continuous L x hGm
  have hPJm : Measurable PJ := measurable_kernelMean_sample hχ.contDiff.continuous L x
    (g := fun s' y => fluxField ρ b.2 (H s') y) (measurable_fluxField hρ b.2 hHm)
  have hY1 : Measurable fun s' => ENNReal.ofReal (vecNormSq (PF s')) :=
    (continuous_vecNormSq.measurable.comp hPFm).ennreal_ofReal
  have hY2 : Measurable fun s' => ENNReal.ofReal (vecNormSq (PJ s')) :=
    (continuous_vecNormSq.measurable.comp hPJm).ennreal_ofReal
  have hYm : Measurable Y := hY1.add hY2
  -- the cells near the ellipsoid
  obtain ⟨Z, hZc, -⟩ := exists_ellipsoid_cells L x
  have hZy : ∀ y, χ (L⁻¹ *ᵥ (x - y)) ≠ 0 → cellOf y ∈ Z := by
    intro y hy
    obtain ⟨w, hw, hyw⟩ := exists_eq_add_mulVec hχ2 hLpd x y hy
    exact hZc y w hw hyw
  -- the moment of order `p`
  have hYp : lqNorm p Y V.law ≤ ENNReal.ofReal (D ^ (N₁ + CB)) := by
    have h1 := lqNorm_kernelMean_le (Q := V.law) (G := G) (H := H) hρ hχ2 b.2 hGm hHm hLpd x
      hp1.le _ hcell Z hZy
    refine h1.trans ?_
    have h2 : (2 : ℝ≥0∞) ^ d * (1 + 3 ^ d) * 2 ^ d * 3 ^ d = ENNReal.ofReal N₁ := by
      rw [hN₁, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    rw [h2, ← ENNReal.ofReal_mul hN₁0, ← hDa]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hconst _ hN₁0) (hDp _))
  -- the second moment of the means
  have hlpow : 0 ≤ l ^ (-(7 / 4) : ℝ) := Real.rpow_nonneg hl0.le _
  have hsecond : ∫⁻ s', Y s' ∂V.law ≤ ENNReal.ofReal (D ^ e1 * l ^ (-(7 / 4) : ℝ)) := by
    rcases le_or_gt l P with hlP | hPl
    · refine (lintegral_le_lqNorm hYm.aemeasurable hp1).trans
        (hYp.trans (ENNReal.ofReal_le_ofReal ?_))
      have h1 : 1 ≤ D ^ (2 * M₁) * l ^ (-(7 / 4) : ℝ) := by
        have h2 : l ^ (7 / 4 : ℝ) ≤ D ^ (2 * M₁) := by
          refine (Real.rpow_le_rpow hl0.le hlP (by norm_num)).trans ?_
          rw [hP, ← Real.rpow_mul hD0.le]
          exact hDm _ _ (by linarith)
        rw [Real.rpow_neg hl0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hl0 _)]
        exact h2
      refine (le_mul_of_one_le_right (hDp (N₁ + CB)) h1).trans ?_
      rw [← mul_assoc, hDa]
      exact mul_le_mul_of_nonneg_right (hDm _ _ (by linarith)) hlpow
    -- long ellipsoids
    have hls1 : 1 ≤ l / P := (one_le_div hP0).2 hPl.le
    have herr : ∀ ψ : (Fin d → ℤ) → ℝ,
        (∀ z, ψ z = (l • A).det⁻¹ * χ ((l • A)⁻¹ *ᵥ (x - intVec z))) →
        meanNormSq V (fun s' => PF s' -
            ∑' z, ψ z • (cellSlope (cellVolt (u₁ s' + u₂ s') z) - b.1)) +
          meanNormSq V (fun s' => PJ s' -
            ∑' z, ψ z • (cellMoment (pairCurrent F (u₁ s') (u₂ s') s' z) - b.2)) ≤
        lossFactor K F.U Cs 1 * ENNReal.ofReal (F.U / (l / P) ^ 2) := by
      intro ψ hψ
      obtain rfl : ψ = fun z => (l • A).det⁻¹ * χ ((l • A)⁻¹ *ᵥ (x - intVec z)) := funext hψ
      exact hsam n S V K hn hK F m κ₀ T₀ hML hT1 hTM hdec b u₁ u₂ hform hmin (l • A) (l / P) χ x
        hLpd hls1 (hasRadiusGE_smul hA hP0 hAin) hχ2
    have hlong := tail_long_le (e1 := e1) hd hK1 hML hdec hmin hU hk hCv hCs hM₁ hD hP hT₀def
      (le_of_eq_of_le (by rw [heI, heT, hΘdef]) (le_add_of_nonneg_left (by linarith)))
      hA hAn hAin hPl hrad hχ2 x PF PJ
      (hvar n S V K hn hK F m κ₀ T₀ hML hT1 hdec b u₁ u₂ hform hmin) herr
    have hsplit : ∫⁻ s', Y s' ∂V.law = meanNormSq V PF + meanNormSq V PJ :=
      lintegral_add_left hY1 _
    exact hsplit.le.trans hlong

  -- the weight
  have h := tail_weight_le (V := V) (a := a) hV hK1 h2KD hpq z₀ PF PJ hPFm hPJm (l := l) hl0
    (e1 := e1) (e2 := N₁ + CB) hsecond hYp
  have hmbeq : max 0 (𝔟.moment (max 1 (7 * a * q))) = mb := rfl
  rw [hmbeq] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hDm _ _ ?_)
    (Real.rpow_nonneg hl0.le _)))
  linarith

end HDHC
