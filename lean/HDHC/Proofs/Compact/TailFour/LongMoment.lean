module

public import HDHC.Proofs.Compact.TailFour.Long

/-!
# The second moment of the means over long ellipsoids

Used for `TailFour.Stmt`, node C8: for `l > P` the second moment of the two means is at most `D^e
l^(-7/4)`, by C7g at `a = 15/16` and `t ≈ 2 P² T₀ l²` and by C5.
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ContDiff ENNReal

namespace HDHC.K7

variable {d n : ℕ}

/-- The second moment for `l > P = D^M₁`, `D = 2 K U`. The hypotheses `hvar` and `herr` are C7g and
C5 for the pair at hand. -/
theorem tail_long_le {S : Type} [MeasurableSpace S] [StandardBorelSpace S] {𝔟 : CompactBase}
    {s : WalkConst} {K c C₀ δ₁ T₀ κ₀ k Cv Cs M₁ D P l e1 : ℝ} {cw : ℝ → ℝ → ℕ → ℝ → ℝ}
    {V : CellEnv d S} {F : Level d n S} {m : Sample d S → Contact d n → ℝ}
    (hd : 4 ≤ d) (hK : 1 ≤ K) (hML : IsMassLevel 𝔟 s K c V F m κ₀)
    (hdec : HasDecay (F.walkEnv V m κ₀) K F.U T₀ (15 / 16) C₀ δ₁ cw) {b : BlockVec d}
    {u₁ u₂ : Sample d S → Contact d n → ℝ} (hmin : IsMinimizer V F b u₁ u₂) (hU : 1 ≤ F.U)
    (hk : 0 ≤ k) (hCv : 0 ≤ Cv) (hCs : 0 ≤ Cs) (hM₁ : 0 ≤ M₁) (hD : D = 2 * K * F.U)
    (hP : P = D ^ M₁) (hT₀ : T₀ = (2 * K) ^ k * F.U ^ (3 : ℝ))
    (he1 : 2 + 2 * d + (Cs + 2 + 2 * M₁) +
      (Cv + 2 * (1 + 2 * M₁ + k + 3) + 3 + M₁ * d + 2 * (2 * (d + 1)) ^ d) ≤ e1)
    {A : Mat d} (hA : A.PosDef) (hAn : opNorm A ≤ P) (hAin : opNorm A⁻¹ ≤ P) (hPl : P < l)
    (hrad : HasRadiusGE (l • A) 1) {χ : Vec d → ℝ} (hχ : IsKernel 2 χ) (x : Vec d)
    (PF PJ : Sample d S → Vec d)
    (hvar : ∀ (r Θ q : ℝ) (y ν : Vec d) (ψ : (Fin d → ℤ) → ℝ) (j : ℕ), 1 ≤ r → vecNormSq ν = 1 →
      (∀ z, r < eucDist (intVec z) y → ψ z = 0) → ∑' z, |ψ z| ≤ Θ → ∑' z, ψ z ^ 2 ≤ q →
      let t := dyadicTime T₀ j
      F.U ≤ t → r ^ 2 ≤ t →
      evariance (fun x => ∑' z, ψ z *
          vecDot ν (cellSlope (cellVolt (u₁ x + u₂ x) z))) V.law +
        evariance (fun x => ∑' z, ψ z *
          vecDot ν (cellMoment (pairCurrent F (u₁ x) (u₂ x) x z))) V.law ≤
        lossFactor K t Cv (1 / 32) *
          ENNReal.ofReal (F.U * (F.U * t * q + Θ ^ 2 * (T₀ / t) ^ (15 / 16 : ℝ))))
    (herr : ∀ ψ : (Fin d → ℤ) → ℝ,
      (∀ z, ψ z = (l • A).det⁻¹ * χ ((l • A)⁻¹ *ᵥ (x - intVec z))) →
      meanNormSq V (fun s' => PF s' -
          ∑' z, ψ z • (cellSlope (cellVolt (u₁ s' + u₂ s') z) - b.1)) +
        meanNormSq V (fun s' => PJ s' -
          ∑' z, ψ z • (cellMoment (pairCurrent F (u₁ s') (u₂ s') s' z) - b.2)) ≤
      lossFactor K F.U Cs 1 * ENNReal.ofReal (F.U / (l / P) ^ 2)) :
    meanNormSq V PF + meanNormSq V PJ ≤ ENNReal.ofReal (D ^ e1 * l ^ (-(7 / 4) : ℝ)) := by
  have hd1 : 1 ≤ d := by omega
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hU0 : 0 < F.U := by linarith
  have h2KD : 2 * K ≤ D := hD ▸ le_mul_of_one_le_right h2K0.le hU
  have hD2 : 2 ≤ D := le_trans (by linarith) h2KD
  have hD0 : 0 < D := by linarith
  have hD1 : 1 ≤ D := by linarith
  have hUD : F.U ≤ D := hD ▸ le_mul_of_one_le_left hU0.le h2K1
  have hDp : ∀ e : ℝ, 0 ≤ D ^ e := fun e => Real.rpow_nonneg hD0.le _
  have hP1 : 1 ≤ P := hP ▸ Real.one_le_rpow hD1 hM₁
  have hP0 : 0 < P := by linarith
  have hl : 1 ≤ l := le_trans hP1 hPl.le
  have hl0 : 0 < l := by linarith
  -- the weight
  set Θ : ℝ := (2 * (d + 1)) ^ d with hΘ
  have hΘ0 : 0 ≤ Θ := by rw [hΘ]; positivity
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin d → ℤ) → ℝ,
      ∀ z, ψ z = (l • A).det⁻¹ * χ ((l • A)⁻¹ *ᵥ (x - intVec z)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Z, hψZ, hfar, hsum1, hsum2⟩ :=
    long_weight_bounds hd1 hχ hA hl hAin hrad x ψ hψ
  -- the time
  have hk1 : (1 : ℝ) ≤ (2 * K) ^ k := Real.one_le_rpow h2K1 hk
  have hU3 : F.U ≤ F.U ^ (3 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hU (show (1 : ℝ) ≤ 3 by norm_num)
    rwa [Real.rpow_one] at h
  have hUT : F.U ≤ T₀ :=
    hT₀ ▸ hU3.trans (le_mul_of_one_le_left (Real.rpow_nonneg hU0.le _) hk1)
  have hT1 : 1 ≤ T₀ := hU.trans hUT
  set r : ℝ := max 1 (l * opNorm A) with hr
  have hr1 : 1 ≤ r := le_max_left _ _
  have hrP : r ≤ l * P := max_le (one_le_mul_of_one_le_of_one_le hl hP1)
    (mul_le_mul_of_nonneg_left hAn hl0.le)
  obtain ⟨j, hTt, hrt, hlt, htTp⟩ := exists_long_time hT1 hr1 hl hP1 hrP
  have hUt : F.U ≤ dyadicTime T₀ j := hUT.trans hTt
  have ht0 : 0 < dyadicTime T₀ j := by linarith
  have hTp1 : 1 ≤ 2 * P ^ 2 * T₀ := by
    have h1 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
    exact one_le_mul_of_one_le_of_one_le (by linarith) hT1
  set eT : ℝ := 1 + 2 * M₁ + k + 3 with heT
  have hTpD : 2 * P ^ 2 * T₀ ≤ D ^ eT := by
    have h1 : (2 : ℝ) ≤ D ^ (1 : ℝ) := by rwa [Real.rpow_one]
    have h2 : P ^ 2 = D ^ (2 * M₁) := by
      rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le, mul_comm]
      norm_num
    have h3 : T₀ ≤ D ^ (k + 3) := by
      rw [hT₀, Real.rpow_add hD0]
      exact mul_le_mul (Real.rpow_le_rpow h2K0.le h2KD hk)
        (Real.rpow_le_rpow hU0.le hUD (by norm_num)) (Real.rpow_nonneg hU0.le _) (hDp _)
    rw [show eT = 1 + 2 * M₁ + (k + 3) by rw [heT]; ring, Real.rpow_add hD0, Real.rpow_add hD0,
      h2]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (hDp _)) h3 (by linarith)
      (mul_nonneg (hDp _) (hDp _))
  have hΘD : Θ ≤ D ^ Θ := by
    have h1 := const_le_rpow (C := Θ) (K := D / 2) hΘ0 (by linarith)
    rwa [show 2 * (D / 2) = D by ring] at h1
  -- the two bounds
  have hEs := tail_error_le (M₁ := M₁) hK hU hl hCs hD hP
  have hEv := tail_variance_le (d := d) (ψmax := P ^ d / l ^ d) hd4 hK hU hl hCv hM₁ hD hP
    (by linarith : 0 ≤ eT) (by linarith) ht0 htTp hlt hTp1 hTpD hΘ0 hΘD rfl
  have hvi := fun i : Fin d => hvar r Θ (P ^ d / l ^ d * Θ) x (Pi.single i 1) ψ j hr1
    (by simp [vecNormSq, vecDot, Pi.single_apply]) hfar hsum1 hsum2 hUt hrt
  have hsum := meanNormSq_fields_le hd1 hK hML hdec hmin ψ Z hψZ PF PJ _ _ (herr ψ hψ) hvi
  refine hsum.trans ?_
  have hM₁d : 0 ≤ M₁ * d := mul_nonneg hM₁ (Nat.cast_nonneg _)
  refine tail_sum_le (es := Cs + 2 + 2 * M₁) (ev := Cv + 2 * eT + 3 + M₁ * d + 2 * Θ) hD2
    (by linarith) (by linarith) rfl ?_ (Real.rpow_nonneg hl0.le _) hEs hEv
  linarith

end HDHC.K7
