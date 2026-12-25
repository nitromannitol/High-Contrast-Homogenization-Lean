module

public import HDHC.Proofs.Exterior.StripLocal.Means
public import HDHC.Proofs.Exterior.StripLocal.Moments

/-!
# The second moments of the last fields

Helper of `StripLocal.Stmt`. The second moments of the derivatives of `(PF, PJ)` for the last mean,
from `LastFields`, and of `(I - P) Φ`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X7

open TrialLoad HDHC.MeanPotential

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {V : CellEnv d S}

theorem second_moments {F W : Level d n S} {K κ E Clf δ' Λ ns w cB eB : ℝ} (hd1 : 1 ≤ d)
    (hK : 1 < K) (hκ0 : 0 ≤ κ) (hU1 : 1 ≤ F.U) (hW0' : 0 < W.U)
    (hWb : DiffCost.LevelBounds K κ W) (hlen : LastLength K κ E F W ns) (hwsq : F.U ≤ w ^ 2)
    (hcB : cB = 4 * Λ ^ 2 * ((d : ℝ) ^ (d + 1)) ^ 2 + 1)
    (heBa : Clf + κ * (2 * d + 3) ≤ eB) (hΛ0 : 0 < Λ) {χ : Vec d → ℝ} (hχ : IsBump χ)
    {FF JJ : Sample d S → Vec d → Vec d} (hu1F : ∀ x, LocallyIntegrable (FF x))
    (hu1J : ∀ x, LocallyIntegrable (JJ x)) (huF : Measurable (Function.uncurry FF))
    (huJ : Measurable (Function.uncurry JJ))
    (hLF : ∀ k' ≤ d + 1, ∀ (l : Fin k' → Fin d) (y : Vec d),
      let ψ := fun v => Λ⁻¹ * coordDeriv 1 l χ v
      LastBounds V K Clf δ' E ns F W (fun x => kernelMean ψ (ns • W.A) (FF x) y)
        (fun x => kernelMean ψ (ns • W.A) (JJ x) y)) :
    HasDerivMoments V 1 w (ENNReal.ofReal (cB * (2 * K) ^ eB * F.U ^ δ'))
        (fun x => kernelMean χ (ns • W.A) (FF x)) ∧
      HasDerivMoments V 1 w (ENNReal.ofReal (cB * (2 * K) ^ eB * F.U ^ δ'))
        (fun x => kernelMean χ (ns • W.A) (JJ x)) := by
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < F.U := by linarith
  have hKp : ∀ a b : ℝ, a ≤ b → (2 * K) ^ a ≤ (2 * K) ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le h2K1 h
  have hUp : ∀ a b : ℝ, a ≤ b → F.U ^ a ≤ F.U ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hU1 h
  have hKpos : ∀ a : ℝ, 0 < (2 * K) ^ a := fun a => Real.rpow_pos_of_pos h2K0 a
  have hUpos : ∀ a : ℝ, 0 < F.U ^ a := fun a => Real.rpow_pos_of_pos hU0 a
  have hns1 := hlen.one_le
  have hns0 : 0 < ns := by linarith
  have hnsU := hlen.U_le_sq
  have hLstpos := hlen.posDef
  have hLstI := hlen.norm_inv_le
  have hnslow := hlen.low
  obtain ⟨SF, hSF⟩ : ∃ SF, SF = F.radius Exterior.bet (1 / 4) E K := ⟨_, rfl⟩
  rw [← hSF] at hnslow
  have hSF0 : 0 ≤ SF := by
    rw [hSF]
    exact mul_nonneg (mul_nonneg (hKpos _).le (hUpos _).le)
      (Real.rpow_nonneg (opNorm_nonneg _) _)
  obtain ⟨Lst, hLst⟩ : ∃ Lst : Mat d, Lst = ns • W.A := ⟨_, rfl⟩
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
    have h := hLF k' hk' l y
    unfold LastBounds at h
    rw [← hSF] at h
    obtain ⟨h1, h2, -⟩ := h
    have hψm : Measurable ψ :=
      ((contDiff_coordDeriv 1 l hχ.contDiff).continuous.const_mul _).measurable
    have hm1 := (measurable_kernelMean hψm Lst huF).of_uncurry_right (y := y)
    have hm2 := (measurable_kernelMean hψm Lst huJ).of_uncurry_right (y := y)
    have hDl : (SF * F.U ^ (2 * Exterior.eta)) ^ 2 / ns ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hns0 2)]
      refine pow_le_pow_left₀ (mul_nonneg hSF0 (hUpos _).le) (le_trans ?_ hnslow) 2
      exact mul_le_mul_of_nonneg_left
        (hUp _ _ (by norm_num [Exterior.eta, Exterior.sig])) hSF0
    have hloss : ∀ t : ℝ, 0 ≤ t →
        lossFactor K F.U Clf δ' * ENNReal.ofReal
            (t * (SF * F.U ^ (2 * Exterior.eta)) ^ 2 / ns ^ 2) ≤
          ENNReal.ofReal ((2 * K) ^ Clf * F.U ^ δ' * t) := by
      intro t ht
      rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (hKpos _).le (hUpos _).le)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (hKpos _).le (hUpos _).le))
      rw [mul_div_assoc]
      exact mul_le_of_le_one_right ht hDl
    have h3 := lintegral_fields_le (W := W) hK hW0' hWb hm1 hm2 hA0
      (hA ▸ h1.trans (hloss _ hU0.le))
      (h2.trans (by
        refine (hloss _ (div_nonneg hU0.le hW0'.le)).trans_eq ?_
        rw [hA, mul_div_assoc]))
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
    (hw1 : F.U ^ (1 - Exterior.eta / 8) ≤ w) (hcB : 1 ≤ cB) (heBb : 2 * a + Cfm ≤ eB)
    {L : Mat d} (hL : opNorm L ≤ (2 * K) ^ a * F.U ^ (13 / 10 : ℝ)) {D : Sample d S → ℝ}
    (h1 : ∫⁻ x, ENNReal.ofReal (D x ^ 2) ∂V.law ≤
      ENNReal.ofReal (opNorm L ^ 2 * ((2 * K) ^ Cfm * F.U ^ δ' * F.U))) :
    ENNReal.ofReal ((w ^ 2 * w ^ 2)⁻¹) * lqNorm 1 (fun x => ENNReal.ofReal (D x ^ 2)) V.law ≤
      ENNReal.ofReal (cB * (2 * K) ^ eB * F.U ^ δ') := by
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < F.U := by linarith
  have hKp : ∀ a b : ℝ, a ≤ b → (2 * K) ^ a ≤ (2 * K) ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le h2K1 h
  have hUp : ∀ a b : ℝ, a ≤ b → F.U ^ a ≤ F.U ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hU1 h
  have hKpos : ∀ a : ℝ, 0 < (2 * K) ^ a := fun a => Real.rpow_pos_of_pos h2K0 a
  have hUpos : ∀ a : ℝ, 0 < F.U ^ a := fun a => Real.rpow_pos_of_pos hU0 a
  have hw0 : 0 < w := lt_of_lt_of_le (hUpos _) hw1
  have hcB0 : 0 ≤ cB := by linarith
  rw [lqNorm_one]
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 (by positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw4 : F.U ^ (39 / 10 : ℝ) ≤ w ^ 2 * w ^ 2 := by
    have h2 := pow_le_pow_left₀ (hUpos _).le hw1 4
    rw [← Real.rpow_natCast (F.U ^ (1 - Exterior.eta / 8)), ← Real.rpow_mul hU0.le] at h2
    rw [← pow_add]
    exact (hUp _ _ (by norm_num [Exterior.eta])).trans h2
  rw [inv_mul_le_iff₀ (by positivity)]
  have h3 : opNorm L ^ 2 * ((2 * K) ^ Cfm * F.U ^ δ' * F.U) ≤
      (2 * K) ^ eB * F.U ^ δ' * F.U ^ (39 / 10 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (opNorm_nonneg _) hL 2)
      (mul_nonneg (mul_nonneg (hKpos _).le (hUpos _).le) hU0.le)).trans ?_
    have e1 : ((2 * K) ^ a * F.U ^ (13 / 10 : ℝ)) ^ 2 *
        ((2 * K) ^ Cfm * F.U ^ δ' * F.U) =
        (2 * K) ^ (2 * a + Cfm) * F.U ^ δ' * F.U ^ (36 / 10 : ℝ) := by
      have e2 : F.U ^ (36 / 10 : ℝ) = F.U ^ (13 / 10 : ℝ) * F.U ^ (13 / 10 : ℝ) * F.U := by
        have e0 : F.U ^ (13 / 10 : ℝ) * F.U ^ (13 / 10 : ℝ) * F.U ^ (1 : ℝ) =
            F.U ^ (36 / 10 : ℝ) := by
          rw [← Real.rpow_add hU0, ← Real.rpow_add hU0]
          norm_num
        rw [Real.rpow_one] at e0
        exact e0.symm
      have e3 : (2 * K) ^ (2 * a + Cfm) = (2 * K) ^ a * (2 * K) ^ a * (2 * K) ^ Cfm := by
        rw [← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
        ring_nf
      rw [e2, e3]
      ring
    rw [e1]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hKp _ _ heBb) (hUpos _).le)
      (hUp _ _ (by norm_num)) (hUpos _).le (mul_nonneg (hKpos _).le (hUpos _).le)
  refine h3.trans ?_
  rw [mul_comm (w ^ 2 * w ^ 2)]
  refine mul_le_mul ?_ hw4 (hUpos _).le (mul_nonneg (mul_nonneg hcB0 (hKpos _).le) (hUpos _).le)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hKpos _).le hcB) (hUpos _).le

end HDHC.X7
