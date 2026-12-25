module

public import HDHC.Proofs.Walk.WalkProjection.Ingredients
public import HDHC.Statements.Walk.LossMoments

/-!
# The near part of the first factor of the projection

The maximum of the weights over the deterministic box is removed by (6.16), and the total cost has
the loss profile. -/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.W8

theorem exists_lintegral_near (hLM : LossMoments.Stmt) (d : ℕ) (s : WalkConst) (b : ℝ)
    (prof : ℝ → ℝ → ℝ) (hd : 1 ≤ d) (kE KN kbar : ℕ) (cR : ℝ) (hcR1 : 1 ≤ cR) (aY : ℝ)
    (haY : 1 ≤ aY) {δ' : ℝ} (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1) :
    ∃ cn : ℝ, ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S)
      (K U : ℝ), 1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (t B : ℝ)
      (o : Observation d) (lo hi : Fin d → ℤ), IsVarianceSetting E K U b t B prof o lo hi →
      ∀ lo' hi' : Fin d → ℤ, (∀ i, ((hi' i : ℝ) - lo' i + 1) ≤ (2 * K * t) ^ max b 0) →
      ENNReal.ofReal (t ^ (1 + δ')) * (ENNReal.ofReal (cR * t) *
          (((2 * KN + 1) ^ d : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal ((((2 * kbar + 1) ^ d : ℕ) : ℝ) ^ aY) *
          (((2 * kE + 1) ^ d : ℕ) : ℝ≥0∞)) *
        ∫⁻ x, ((growBox lo' hi' (KN + ⌈t ^ (1 + δ')⌉₊ + kbar)).sup fun z =>
          ENNReal.ofReal (E.weights x z) ^ aY) * E.totalCost U t o x ∂E.law ≤
      lossFactor K t cn (2 + 3 * δ') * ENNReal.ofReal B := by
  classical
  set b0 : ℝ := max b 0 with hb0
  have hb00 : 0 ≤ b0 := le_max_right _ _
  set Nk : ℕ := (2 * kE + 1) ^ d with hNk
  set NK : ℕ := (2 * KN + 1) ^ d with hNK
  set Nbar : ℕ := (2 * kbar + 1) ^ d with hNbar
  set bY : ℝ := (((2 * KN + 2 * kbar + 6) * d : ℕ) : ℝ) + b0 * d + 2 * d + |prof 2 1| + 1 with hbY
  have hbY1 : 1 ≤ bY := by
    have : 0 ≤ b0 * d := mul_nonneg hb00 (Nat.cast_nonneg _)
    linarith [Nat.cast_nonneg (α := ℝ) ((2 * KN + 2 * kbar + 6) * d),
      Nat.cast_nonneg (α := ℝ) d, abs_nonneg (prof 2 1)]
  obtain ⟨cL, qL', hL⟩ := hLM d s aY bY 2 1 δ' hd haY hbY1 one_lt_two le_rfl hδ'0
  set cn : ℝ := (⌈cR⌉₊ : ℝ) + (NK : ℝ) + (⌈(Nbar : ℝ) ^ aY⌉₊ : ℝ) + (Nk : ℝ) + cL +
    (max (prof 1 δ') 0 + 1) with hcn
  refine ⟨cn, fun n S _ _ E K U hK hU hE t B o lo hi hV lo' hi' hsideL => ?_⟩
  have ht : 1 ≤ t := hU.trans hV.level_le
  have ht0 : 0 < t := by linarith
  have hK0 : (0 : ℝ) < 2 * K := by linarith
  set Q : Measure (Sample d S) := E.law with hQdef
  have hM := isMeasurableEnv hE
  set ρ : ℝ := t ^ (1 + δ') with hρ
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow ht (by linarith)
  set L : ℝ := (2 * K * t) ^ b0 with hLdef
  have h2Kt : 1 ≤ 2 * K * t := by
    have h1 : 2 * K ≤ 2 * K * t := le_mul_of_one_le_right hK0.le ht
    linarith
  have hL1 : 1 ≤ L := Real.one_le_rpow h2Kt hb00
  set Z : Sample d S → ℝ≥0∞ := E.totalCost U t o with hZdef
  have hZm : Measurable Z := hM.totalCost U t o
  have hprof := hV.profile
  have hZ2 : lqNorm 2 Z Q ≤ lossFactor K t (prof 2 1) 1 * ENNReal.ofReal B :=
    hprof 2 1 (by norm_num) one_pos
  have hZ1 : ∫⁻ x, Z x ∂Q ≤ lossFactor K t (prof 1 δ') δ' * ENNReal.ofReal B := by
    have h := hprof 1 δ' le_rfl hδ'0
    simpa [lqNorm] using h
  set Ab : Finset (Fin d → ℤ) := growBox lo' hi' (KN + ⌈ρ⌉₊ + kbar) with hAb
  set Ymax : Sample d S → ℝ≥0∞ := fun x => Ab.sup fun z => ENNReal.ofReal (E.weights x z) ^ aY
    with hYmax
  set cst : ℝ≥0∞ := ENNReal.ofReal ρ * (ENNReal.ofReal (cR * t) * (NK : ℝ≥0∞) *
    ENNReal.ofReal ((Nbar : ℝ) ^ aY) * (Nk : ℝ≥0∞)) with hcst
  set Bn : ℝ≥0∞ := ENNReal.ofReal B with hBn
  change cst * ∫⁻ x, Ymax x * Z x ∂Q ≤ lossFactor K t cn (2 + 3 * δ') * Bn
  have hcard : (Ab.card : ℝ) ≤ (2 * K * t) ^ bY := by
    have h1 : (Ab.card : ℝ) ≤ (L + 2 * (KN + ⌈ρ⌉₊ + kbar : ℕ)) ^ d :=
      card_growBox_le (le_trans zero_le_one hL1) hsideL
    set X : ℝ := (2 * K * t) ^ (b0 + 2) with hX
    have hX1 : 1 ≤ X := Real.one_le_rpow h2Kt (by linarith)
    have hLX : L ≤ X := Real.rpow_le_rpow_of_exponent_le h2Kt (by linarith)
    have hρX : ρ ≤ X := by
      have h2 : ρ ≤ t ^ (b0 + 2) := Real.rpow_le_rpow_of_exponent_le ht (by linarith)
      refine h2.trans (Real.rpow_le_rpow ht0.le ?_ (by linarith))
      exact le_mul_of_one_le_left ht0.le (by linarith)
    have hceil : (⌈ρ⌉₊ : ℝ) ≤ ρ + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    set Nc : ℕ := 2 * KN + 2 * kbar + 6 with hNc
    have h3 : L + 2 * (KN + ⌈ρ⌉₊ + kbar : ℕ) ≤ (Nc : ℝ) * X := by
      have h4 : (0 : ℝ) ≤ 2 * KN + 2 * kbar + 2 := by positivity
      have h5 := mul_le_mul_of_nonneg_left hX1 h4
      rw [hNc]
      push_cast
      nlinarith [hρX, hLX, hceil]
    have h6 : (Nc : ℝ) ^ d ≤ (2 * K * t) ^ ((Nc * d : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, pow_mul]
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
      have h7 := natCast_le_two_mul_pow hK Nc
      rw [Real.rpow_natCast] at h7
      refine h7.trans (pow_le_pow_left₀ hK0.le ?_ _)
      exact le_mul_of_one_le_right hK0.le ht
    have h8 : X ^ d = (2 * K * t) ^ ((b0 + 2) * d) := by
      rw [hX, ← Real.rpow_mul_natCast (by linarith)]
    have h9 : (L + 2 * (KN + ⌈ρ⌉₊ + kbar : ℕ)) ^ d ≤
        (2 * K * t) ^ (((Nc * d : ℕ) : ℝ) + (b0 + 2) * d) := by
      refine (pow_le_pow_left₀ (by positivity) h3 d).trans ?_
      rw [mul_pow, h8, Real.rpow_add (by linarith)]
      exact mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg (by linarith) _)
    refine h1.trans (h9.trans (Real.rpow_le_rpow_of_exponent_le h2Kt ?_))
    rw [hbY]
    linarith [abs_nonneg (prof 2 1)]
  have hZb : lqNorm 2 Z Q ≤ ENNReal.ofReal ((2 * K * t) ^ bY) * Bn := by
    refine hZ2.trans (mul_le_mul_left ?_ _)
    have h1 : ENNReal.ofReal ((2 * K * t) ^ bY) = lossFactor K t bY bY := by
      rw [lossFactor, Real.mul_rpow hK0.le ht0.le]
    have h2 : prof 2 1 ≤ bY := by
      have : 0 ≤ b0 * d := mul_nonneg hb00 (Nat.cast_nonneg _)
      linarith [le_abs_self (prof 2 1), Nat.cast_nonneg (α := ℝ) d,
        Nat.cast_nonneg (α := ℝ) ((2 * KN + 2 * kbar + 6) * d)]
    rw [h1]
    exact lossFactor_mono hK ht h2 hbY1
  have hLMY := ((hL n S E K U hK hU hE t Ab ht hcard).2.2 Z Bn hZm hZb).1
  have h1 : ∫⁻ x, Z x ∂Q + ENNReal.ofReal (t ^ (-(1 : ℝ))) * Bn ≤
      lossFactor K t (max (prof 1 δ') 0 + 1) δ' * Bn := by
    have h2 : ENNReal.ofReal (t ^ (-(1 : ℝ))) ≤ 1 := by
      rw [Real.rpow_neg_one]
      exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ht)
    refine (add_le_add (hZ1.trans (mul_le_mul_left (lossFactor_mono hK ht
      (le_max_left (prof 1 δ') 0) le_rfl) _)) (mul_le_mul_left h2 _)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_left (lossFactor_add_one_le hK ht _ _ (le_max_right _ _) hδ'0.le) _
  have h3 : ∫⁻ x, Ymax x * Z x ∂Q ≤
      lossFactor K t cL δ' * (lossFactor K t (max (prof 1 δ') 0 + 1) δ' * Bn) :=
    hLMY.trans (mul_le_mul_right h1 _)
  have hρL : ENNReal.ofReal ρ = lossFactor K t 0 (1 + δ') := ofReal_rpow_eq_lossFactor _ ht
  have hcRL : ENNReal.ofReal (cR * t) ≤ lossFactor K t ⌈cR⌉₊ 1 := by
    rw [ENNReal.ofReal_mul (by linarith), ofReal_self_eq_lossFactor (K := K) ht]
    refine (mul_le_mul_left (ofReal_le_lossFactor (T := t) hK cR) _).trans (le_of_eq ?_)
    rw [lossFactor_mul hK ht]
    norm_num
  have h4 : cst ≤ lossFactor K t 0 (1 + δ') * (lossFactor K t ⌈cR⌉₊ 1 *
      lossFactor K t NK 0 * lossFactor K t ⌈(Nbar : ℝ) ^ aY⌉₊ 0 * lossFactor K t Nk 0) := by
    rw [hcst, hρL]
    exact mul_le_mul_right (mul_le_mul' (mul_le_mul' (mul_le_mul' hcRL
      (natCast_le_lossFactor hK NK)) (ofReal_le_lossFactor hK _))
      (natCast_le_lossFactor hK Nk)) _
  refine (mul_le_mul' h4 h3).trans (le_of_eq ?_)
  simp only [← mul_assoc]
  simp only [lossFactor_mul hK ht]
  congr 2
  · rw [hcn]; ring
  · ring

end HDHC.W8
