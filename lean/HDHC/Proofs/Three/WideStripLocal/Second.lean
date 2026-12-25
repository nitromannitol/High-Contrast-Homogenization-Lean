module

public import HDHC.Proofs.Closing.Means
public import HDHC.Proofs.Compact.LowerLevelMeans
public import HDHC.Proofs.Exterior.StripLocal.Moments
public import HDHC.Proofs.Three.WideStripLocal.Levels

/-!
# The second moments of the last fields

Helper of `WideStripLocal.Stmt`. The last mean of a strip is `P_{L_U}`, so its two fields are
bounded by `LowerLevelMeans` at the level itself and the length `S_U`, with a loss only. From this
the second moments of the derivatives of `(PF, PJ)`, their mean price, and the second moment of `(I
- P) Φ`.

`second_moments` is that of `Proofs/Exterior/StripLocal/Second.lean`, the proof for `d ≥ 4`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.H13

open TrialLoad HDHC.MeanPotential
open HDHC.X7 (HasDerivMoments coordDeriv_eq_sum_kernels abs_coeff_le
  vecNormSq_sum_smul_le lintegral_fields_le le_rpow_self)

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {V : CellEnv d S}

/-- The bounds for the means `f` and `j` of the two fields with one kernel at the level `F`. -/
def TopBounds (V : CellEnv d S) (F : Level d n S) (Y : ℝ) (f j : Sample d S → Vec d) : Prop :=
  meanNormSq V (fun x => F.A *ᵥ f x) ≤ ENNReal.ofReal (F.U * Y) ∧
    meanNormSq V (fun x => F.A⁻¹ *ᵥ (j x - F.Km *ᵥ f x)) ≤ ENNReal.ofReal Y

/-- `LowerLevelMeans` at the level itself and the length `S_U`. -/
theorem exists_topBounds {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ} {β : ℝ} {m₀ : ℕ} (hd : 3 ≤ d)
    (h𝔟 : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀) (hsh : IsShape β (1 / 2)) (hm₀ : 2 ≤ m₀)
    (hCB : CompactBound d 𝔟 E₀ β (1 / 2) m₀) {c E : ℝ} (hc : 1 ≤ c) (hE : E₀ (1 / 2) c ≤ E)
    {ρ : Vec d → ℝ} (hρ : IsBump ρ) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
    ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      F.radius β (1 / 2) E K ≤ (2 * K * F.U) ^ M → F.U ≤ F.radius β (1 / 2) E K ^ 2 →
      (F.L β (1 / 2) E K).PosDef → ∀ (χ : Vec d → ℝ) (y : Vec d), IsKernel (m₀ + d + 2) χ →
      TopBounds V F ((2 * K) ^ C * F.U ^ δ)
        (fun x => kernelMean χ (F.L β (1 / 2) E K) (minGrad b u₁ u₂ x) y)
        (fun x => kernelMean χ (F.L β (1 / 2) E K) (minFlux F ρ b u₁ u₂ x) y) := by
  obtain ⟨CL, hCL, h⟩ := LowerLevelMeans.proof d 𝔟 E₀ β (1 / 2) m₀ hd h𝔟 hE₀ hsh hm₀ hCB c E hc
    hE ρ hρ 0 M δ hM hδ
  refine ⟨2 * CL + 1, by linarith, ?_⟩
  intro n S _ _ V K hn hK hV F hF b u₁ u₂ hb hu hr hsq hL χ y hχ
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h0 := h n S V K hn hK hV F F hF hF rfl b u₁ u₂ hb hu (F.radius β (1 / 2) E K) χ y le_rfl
    hr hχ
  dsimp only at h0
  obtain ⟨hR, hsum⟩ := h0
  have hli := locallyIntegrable_fields FieldRegularity.proof (by omega : 1 ≤ d) F hρ b u₁ u₂
  have hsub : (fun x => F.A⁻¹ *ᵥ kernelMean χ (F.radius β (1 / 2) E K • F.A)
        (fun y' => minFlux F ρ b u₁ u₂ x y' - F.Km *ᵥ minGrad b u₁ u₂ x y') y) =
      fun x => F.A⁻¹ *ᵥ (kernelMean χ (F.L β (1 / 2) E K) (minFlux F ρ b u₁ u₂ x) y -
        F.Km *ᵥ kernelMean χ (F.L β (1 / 2) E K) (minGrad b u₁ u₂ x) y) := by
    funext x
    rw [CompactK12.kernelMean_sub_mulVec_eq hχ (show (F.radius β (1 / 2) E K • F.A).PosDef from hL)
      y (hli x).2 (hli x).1 F.Km]
    rfl
  rw [hsub, div_self hU0.ne', ENNReal.ofReal_one, one_mul] at hsum
  have hsum' : ENNReal.ofReal F.U⁻¹ * meanNormSq V (fun x => F.A *ᵥ
          kernelMean χ (F.L β (1 / 2) E K) (minGrad b u₁ u₂ x) y) +
        meanNormSq V (fun x => F.A⁻¹ *ᵥ
          (kernelMean χ (F.L β (1 / 2) E K) (minFlux F ρ b u₁ u₂ x) y -
            F.Km *ᵥ kernelMean χ (F.L β (1 / 2) E K) (minGrad b u₁ u₂ x) y)) ≤
      ENNReal.ofReal ((2 * K) ^ (2 * CL + 1) * F.U ^ δ) := by
    refine hsum.trans ?_
    have h1 : ENNReal.ofReal (F.U / F.radius β (1 / 2) E K ^ 2) ≤ 1 := by
      rw [ENNReal.ofReal_le_one]
      exact div_le_one_of_le₀ hsq (sq_nonneg _)
    refine (add_le_add (mul_le_mul_right hR _) (mul_le_mul_right h1 _)).trans ?_
    have hP : 0 ≤ (2 * K) ^ CL * F.U ^ δ :=
      mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)
    rw [mul_one, lossFactor, ← ENNReal.ofReal_mul hCL, ← ENNReal.ofReal_add (mul_nonneg hCL hP) hP]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : CL + 1 ≤ (2 * K) ^ (CL + 1) := le_rpow_self (by linarith) h2K
    have h3 := mul_le_mul_of_nonneg_right h2 hP
    have e : (2 * K) ^ (CL + 1) * ((2 * K) ^ CL * F.U ^ δ) =
        (2 * K) ^ (2 * CL + 1) * F.U ^ δ := by
      rw [← mul_assoc, ← Real.rpow_add h2K0]
      ring_nf
    linarith only [h3, e]
  refine ⟨?_, le_trans le_add_self hsum'⟩
  have h4 := le_trans le_self_add hsum'
  have e : ENNReal.ofReal F.U * ENNReal.ofReal F.U⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hU0.le, mul_inv_cancel₀ hU0.ne', ENNReal.ofReal_one]
  refine le_of_eq_of_le ?_ ((mul_le_mul_right h4 (ENNReal.ofReal F.U)).trans_eq
    (ENNReal.ofReal_mul hU0.le).symm)
  rw [← mul_assoc, e, one_mul]

/-- The mean price of the two means. -/
theorem lintegral_form_top {F : Level d n S} {c Y : ℝ} (hF : IsLevel V c F) (hY : 0 ≤ Y)
    {f j : Sample d S → Vec d} (hf : Measurable f) (hj : Measurable j)
    (h : TopBounds V F Y f j) :
    ∫⁻ x, ENNReal.ofReal (F.form (f x, j x)) ∂V.law ≤ ENNReal.ofReal (2 * Y) := by
  have hU0 : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
  have hv : Continuous fun v : Vec d => vecNormSq v := by
    unfold vecNormSq vecDot
    fun_prop
  have hm1 : Measurable fun x => ENNReal.ofReal (vecNormSq (F.A *ᵥ f x)) :=
    ((hv.comp (continuous_const.matrix_mulVec continuous_id)).measurable.comp hf).ennreal_ofReal
  have hm2 : Measurable fun x =>
      ENNReal.ofReal (vecNormSq (F.A⁻¹ *ᵥ (j x - F.Km *ᵥ f x))) := by
    have h : Continuous fun v : Vec d × Vec d =>
        vecNormSq (F.A⁻¹ *ᵥ (v.2 - F.Km *ᵥ v.1)) := by
      unfold vecNormSq vecDot
      fun_prop
    exact (h.measurable.comp (hf.prodMk hj)).ennreal_ofReal
  have e : ∀ x, ENNReal.ofReal (F.form (f x, j x)) =
      ENNReal.ofReal F.U⁻¹ * ENNReal.ofReal (vecNormSq (F.A *ᵥ f x)) +
        ENNReal.ofReal (vecNormSq (F.A⁻¹ *ᵥ (j x - F.Km *ᵥ f x))) := by
    intro x
    have h0 : ∀ v : Vec d, 0 ≤ vecNormSq v := vecNormSq_nonneg
    rw [DiffCost.form_eq hF, ← ENNReal.ofReal_mul (inv_nonneg.2 hU0.le), ← ENNReal.ofReal_add
      (mul_nonneg (inv_nonneg.2 hU0.le) (h0 _)) (h0 _), inv_mul_eq_div]
  rw [lintegral_congr e, lintegral_add_left (hm1.const_mul _), lintegral_const_mul _ hm1]
  refine (add_le_add (mul_le_mul_right h.1 _) h.2).trans_eq ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hU0.le), inv_mul_cancel_left₀ hU0.ne',
    ← ENNReal.ofReal_add hY hY, two_mul]

theorem second_moments {F : Level d n S} {K κ β E Clf δ' Λ w cB eB : ℝ} {c : ℝ}
    (hF : IsLevel V c F) (hd1 : 1 ≤ d) (hK : 1 < K) (hκ0 : 0 ≤ κ)
    (hFb : DiffCost.LevelBounds K κ F) (hlen : TopLength K κ β E F) (hwsq : F.U ≤ w ^ 2)
    (hcB : cB = 4 * Λ ^ 2 * ((d : ℝ) ^ (d + 1)) ^ 2 + 1)
    (heBa : Clf + κ * (2 * d + 3) ≤ eB) (hΛ0 : 0 < Λ) {χ : Vec d → ℝ} (hχ : IsBump χ)
    {FF JJ : Sample d S → Vec d → Vec d} (hu1F : ∀ x, LocallyIntegrable (FF x))
    (hu1J : ∀ x, LocallyIntegrable (JJ x)) (huF : Measurable (Function.uncurry FF))
    (huJ : Measurable (Function.uncurry JJ))
    (hLF : ∀ k' ≤ d + 1, ∀ (l : Fin k' → Fin d) (y : Vec d),
      let ψ := fun v => Λ⁻¹ * coordDeriv 1 l χ v
      TopBounds V F ((2 * K) ^ Clf * F.U ^ δ')
        (fun x => kernelMean ψ (F.L β (1 / 2) E K) (FF x) y)
        (fun x => kernelMean ψ (F.L β (1 / 2) E K) (JJ x) y)) :
    HasDerivMoments V 1 w (ENNReal.ofReal (cB * (2 * K) ^ eB * F.U ^ δ'))
        (fun x => kernelMean χ (F.L β (1 / 2) E K) (FF x)) ∧
      HasDerivMoments V 1 w (ENNReal.ofReal (cB * (2 * K) ^ eB * F.U ^ δ'))
        (fun x => kernelMean χ (F.L β (1 / 2) E K) (JJ x)) := by
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hKp : ∀ a b : ℝ, a ≤ b → (2 * K) ^ a ≤ (2 * K) ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le h2K1 h
  have hKpos : ∀ a : ℝ, 0 < (2 * K) ^ a := fun a => Real.rpow_pos_of_pos h2K0 a
  have hUpos : ∀ a : ℝ, 0 < F.U ^ a := fun a => Real.rpow_pos_of_pos hU0 a
  obtain ⟨ns, hns⟩ : ∃ ns, ns = F.radius β (1 / 2) E K := ⟨_, rfl⟩
  have hns1 : 1 ≤ ns := hns ▸ hlen.one_le
  have hns0 : 0 < ns := by linarith
  have hnsU : F.U ≤ ns ^ 2 := hns ▸ hlen.U_le_sq
  have hLstpos := hlen.posDef
  have hLstI : opNorm (F.L β (1 / 2) E K)⁻¹ ≤ (2 * K) ^ κ / ns := hns ▸ hlen.norm_inv_le
  obtain ⟨Lst, hLst⟩ : ∃ Lst : Mat d, Lst = F.L β (1 / 2) E K := ⟨_, rfl⟩
  simp only [← hLst] at hLF hLstpos hLstI ⊢
  obtain ⟨B₁r, hB₁r⟩ : ∃ B₁r, B₁r = cB * (2 * K) ^ eB * F.U ^ δ' := ⟨_, rfl⟩
  have hcB0 : 0 ≤ cB := by rw [hcB]; positivity
  rw [← hB₁r]
  obtain ⟨A, hA⟩ : ∃ A, A = (2 * K) ^ Clf * F.U ^ δ' * F.U := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact mul_nonneg (mul_nonneg (hKpos _).le (hUpos _).le) hU0.le
  have hsec : ∀ k' ≤ d + 1, ∀ (l : Fin k' → Fin d) (y : Vec d),
      let ψ := fun v => Λ⁻¹ * coordDeriv 1 l χ v
      (∫⁻ x, ENNReal.ofReal (vecNormSq (kernelMean ψ Lst (FF x) y)) ∂V.law ≤
        ENNReal.ofReal (4 * (2 * K) ^ κ * A)) ∧
      ∫⁻ x, ENNReal.ofReal (vecNormSq (kernelMean ψ Lst (JJ x) y)) ∂V.law ≤
        ENNReal.ofReal (4 * (2 * K) ^ κ * A) := by
    intro k' hk' l y ψ
    obtain ⟨h1, h2⟩ := hLF k' hk' l y
    have hψm : Measurable ψ :=
      ((contDiff_coordDeriv 1 l hχ.contDiff).continuous.const_mul _).measurable
    have hm1 := (measurable_kernelMean hψm Lst huF).of_uncurry_right (y := y)
    have hm2 := (measurable_kernelMean hψm Lst huJ).of_uncurry_right (y := y)
    have h3 := lintegral_fields_le (W := F) hK hU0 hFb hm1 hm2 hA0
      (h1.trans_eq (by rw [hA, mul_comm]))
      (h2.trans_eq (by rw [hA, mul_div_assoc, div_self hU0.ne', mul_one]))
    refine ⟨h3.1.trans (ENNReal.ofReal_le_ofReal ?_), h3.2⟩
    refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hKpos _).le (by norm_num)) hA0
  have key : ∀ (u : Sample d S → Vec d → Vec d), (∀ x, LocallyIntegrable (u x)) →
      Measurable (Function.uncurry u) →
      (∀ k' ≤ d + 1, ∀ (l : Fin k' → Fin d) (y : Vec d),
        ∫⁻ x, ENNReal.ofReal (vecNormSq (kernelMean (fun v => Λ⁻¹ * coordDeriv 1 l χ v) Lst
          (u x) y)) ∂V.law ≤ ENNReal.ofReal (4 * (2 * K) ^ κ * A)) →
      HasDerivMoments V 1 w (ENNReal.ofReal B₁r) fun x => kernelMean χ Lst (u x) := by
    intro u hu1 hu2 hu3 k' hk' J y
    rw [lqNorm_one]
    set a : ℝ := (2 * K) ^ κ / ns with ha
    have ha0 : 0 ≤ a := div_nonneg (hKpos _).le hns0.le
    have hψm : ∀ l : Fin k' → Fin d,
        Measurable fun x => ENNReal.ofReal (vecNormSq (kernelMean
          (fun v => Λ⁻¹ * coordDeriv 1 l χ v) Lst (u x) y)) := by
      intro l
      have h1 : Measurable fun v => Λ⁻¹ * coordDeriv 1 l χ v :=
        ((contDiff_coordDeriv 1 l hχ.contDiff).continuous.const_mul _).measurable
      have h2 := (measurable_kernelMean h1 Lst hu2).of_uncurry_right (y := y)
      have h3 : Continuous fun v : Vec d => vecNormSq v := by
        unfold vecNormSq vecDot
        fun_prop
      exact (h3.measurable.comp h2).ennreal_ofReal
    have hpt : ∀ x, ENNReal.ofReal (vecNormSq (coordDeriv 1 J (kernelMean χ Lst (u x)) y)) ≤
        ENNReal.ofReal ((d : ℝ) ^ k' * (a ^ k' * Λ) ^ 2) * ∑ l : Fin k' → Fin d,
          ENNReal.ofReal (vecNormSq (kernelMean (fun v => Λ⁻¹ * coordDeriv 1 l χ v) Lst
            (u x) y)) := by
      intro x
      rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => vecNormSq_nonneg _,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [coordDeriv_eq_sum_kernels hd1 hχ hLstpos (hu1 x) 1 J y hΛ0.ne', mul_one]
      refine (vecNormSq_sum_smul_le Finset.univ _ _ (a := a ^ k' * Λ) fun l _ =>
        abs_coeff_le _ hLstI hΛ0.le l J).trans_eq ?_
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    have hint : ∫⁻ x, ENNReal.ofReal (vecNormSq (coordDeriv 1 J (kernelMean χ Lst (u x)) y))
        ∂V.law ≤ ENNReal.ofReal (((d : ℝ) ^ k') ^ 2 * (a ^ k' * Λ) ^ 2 *
          (4 * (2 * K) ^ κ * A)) := by
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun l _ => hψm l),
        lintegral_finsetSum _ fun l _ => hψm l]
      refine (mul_le_mul_right (Finset.sum_le_sum fun l _ => hu3 k' hk' l y) _).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        Nat.cast_pow]
      congr 1
      ring
    refine hint.trans ?_
    have hdk : ((d : ℝ) ^ k') ^ 2 ≤ ((d : ℝ) ^ (d + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast hd1) hk') 2
    have hcst : 4 * Λ ^ 2 * ((d : ℝ) ^ k') ^ 2 ≤ cB := by
      rw [hcB]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hdk (by positivity)) zero_le_one
    have hKprod : (((2 * K) ^ κ) ^ k') ^ 2 * (2 * K) ^ κ * (2 * K) ^ Clf ≤ (2 * K) ^ eB := by
      have h1 : (((2 * K) ^ κ) ^ k') ^ 2 = (2 * K) ^ (κ * k' * 2) := by
        rw [← pow_mul, ← Real.rpow_natCast ((2 * K) ^ κ), ← Real.rpow_mul h2K0.le]
        push_cast
        ring_nf
      rw [h1, ← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
      refine hKp _ _ (le_trans ?_ heBa)
      have h2 : (k' : ℝ) ≤ d + 1 := by exact_mod_cast hk'
      have h3 := mul_le_mul_of_nonneg_left h2 hκ0
      nlinarith only [h3]
    have hna : (a ^ k') ^ 2 * A ≤ (((2 * K) ^ κ) ^ k') ^ 2 * (2 * K) ^ Clf * F.U ^ δ' *
        (if k' = 0 then F.U else 1) := by
      rw [ha, div_pow, div_pow, hA]
      split
      · next h0 =>
        subst h0
        simp only [pow_zero, one_pow, div_one, one_mul]
        exact le_of_eq (by ring)
      · next h0 =>
        have h1 : F.U ≤ (ns ^ k') ^ 2 := by
          refine hnsU.trans (pow_le_pow_left₀ hns0.le ?_ 2)
          exact le_self_pow₀ hns1 h0
        rw [mul_one, div_mul_eq_mul_div, div_le_iff₀ (pow_pos (pow_pos hns0 _) 2)]
        have h2 : 0 ≤ (((2 * K) ^ κ) ^ k') ^ 2 * (2 * K) ^ Clf * F.U ^ δ' :=
          mul_nonneg (mul_nonneg (sq_nonneg _) (hKpos _).le) (hUpos _).le
        refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h1 h2)
    have hfin : ((d : ℝ) ^ k') ^ 2 * (a ^ k' * Λ) ^ 2 * (4 * (2 * K) ^ κ * A) ≤
        B₁r * (if k' = 0 then F.U else 1) := by
      have e1 : ((d : ℝ) ^ k') ^ 2 * (a ^ k' * Λ) ^ 2 * (4 * (2 * K) ^ κ * A) =
          (4 * Λ ^ 2 * ((d : ℝ) ^ k') ^ 2) * ((2 * K) ^ κ * ((a ^ k') ^ 2 * A)) := by ring
      have hI : 0 ≤ (if k' = 0 then F.U else 1) := by split <;> linarith
      rw [e1, hB₁r]
      refine (mul_le_mul hcst (mul_le_mul_of_nonneg_left hna (hKpos _).le)
        (mul_nonneg (hKpos _).le (mul_nonneg (sq_nonneg _) hA0)) hcB0).trans ?_
      have e2 : cB * ((2 * K) ^ κ * ((((2 * K) ^ κ) ^ k') ^ 2 * (2 * K) ^ Clf * F.U ^ δ' *
          (if k' = 0 then F.U else 1))) =
          cB * ((((2 * K) ^ κ) ^ k') ^ 2 * (2 * K) ^ κ * (2 * K) ^ Clf) * F.U ^ δ' *
            (if k' = 0 then F.U else 1) := by ring
      rw [e2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hKprod hcB0) (hUpos _).le) hI
    refine (ENNReal.ofReal_le_ofReal hfin).trans ?_
    rw [mul_comm B₁r, ENNReal.ofReal_mul (by split <;> linarith)]
    refine mul_le_mul_left ?_ _
    split
    · exact ENNReal.ofReal_le_ofReal hwsq
    · rw [ENNReal.ofReal_one]
  constructor
  · exact key _ hu1F huF fun k' hk' l y => (hsec k' hk' l y).1
  · exact key _ hu1J huJ fun k' hk' l y => (hsec k' hk' l y).2

/-- The second moment of `(I - P) Φ` against `w^4`. -/
theorem second_first_pot {F : Level d n S} {K a Cfm δ' w cB eB : ℝ} (hK : 1 < K) (hU1 : 1 ≤ F.U)
    (hUw : F.U ≤ w) (hcB : 1 ≤ cB) (heBb : 2 * a + Cfm ≤ eB)
    {L : Mat d} (hL : opNorm L ≤ w * ((2 * K) ^ a * √F.U)) {D : Sample d S → ℝ}
    (h1 : ∫⁻ x, ENNReal.ofReal (D x ^ 2) ∂V.law ≤
      ENNReal.ofReal (opNorm L ^ 2 * ((2 * K) ^ Cfm * F.U ^ δ' * F.U))) :
    ENNReal.ofReal ((w ^ 2 * w ^ 2)⁻¹) * lqNorm 1 (fun x => ENNReal.ofReal (D x ^ 2)) V.law ≤
      ENNReal.ofReal (cB * (2 * K) ^ eB * F.U ^ δ') := by
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < F.U := by linarith
  have hKpos : ∀ a : ℝ, 0 < (2 * K) ^ a := fun a => Real.rpow_pos_of_pos h2K0 a
  have hUpos : ∀ a : ℝ, 0 < F.U ^ a := fun a => Real.rpow_pos_of_pos hU0 a
  have hw0 : 0 < w := lt_of_lt_of_le hU0 hUw
  have hcB0 : 0 ≤ cB := by linarith
  rw [lqNorm_one]
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 (by positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_le_iff₀ (by positivity)]
  have hQ : 0 ≤ (2 * K) ^ Cfm * F.U ^ δ' * F.U :=
    mul_nonneg (mul_nonneg (hKpos _).le (hUpos _).le) hU0.le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (opNorm_nonneg _) hL 2) hQ).trans ?_
  have hUU : F.U * F.U ≤ w ^ 2 := by
    rw [sq]
    exact mul_le_mul hUw hUw hU0.le hw0.le
  have e : (w * ((2 * K) ^ a * √F.U)) ^ 2 * ((2 * K) ^ Cfm * F.U ^ δ' * F.U) =
      w ^ 2 * (F.U * F.U) * ((2 * K) ^ (2 * a + Cfm) * F.U ^ δ') := by
    have e2 : (2 * K) ^ (2 * a + Cfm) = (2 * K) ^ a * (2 * K) ^ a * (2 * K) ^ Cfm := by
      rw [← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
      ring_nf
    rw [e2, mul_pow, mul_pow, Real.sq_sqrt hU0.le]
    ring
  rw [e]
  refine mul_le_mul (mul_le_mul_of_nonneg_left hUU (sq_nonneg _)) ?_
    (mul_nonneg (hKpos _).le (hUpos _).le) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  refine mul_le_mul_of_nonneg_right ?_ (hUpos _).le
  exact (Real.rpow_le_rpow_of_exponent_le h2K1 heBb).trans (le_mul_of_one_le_left (hKpos _).le hcB)

end HDHC.H13
