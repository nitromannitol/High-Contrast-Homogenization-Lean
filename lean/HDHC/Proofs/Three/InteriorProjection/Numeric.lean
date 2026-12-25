module

public import HDHC.Proofs.Three.InteriorProjection.Arithmetic

/-!
# The arithmetic of the variance of the projection

Helpers for `InteriorProjection.Stmt`: the inequality `V² ≤ a V + b` for the variance `V`, with `w =
2K`, `σ₀ = e / V_S`, the masses of the near cells, the number of boxes, the probabilities of the
exceptional events and the moments, gives `V ≤ w^C T^δ σ₀ H`.
-/

@[expose] public section

namespace HDHC.H7

/-- `V² ≤ a V + b` gives `V ≤ a + √b`. -/
theorem le_of_sq_le_mul_add {V a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : V ^ 2 ≤ a * V + b) :
    V ≤ a + √b := by
  by_contra hcon
  rw [not_le] at hcon
  have h1 := Real.sqrt_nonneg b
  have h2 := Real.sq_sqrt hb
  have h3 : 0 < V := lt_of_le_of_lt (add_nonneg ha h1) hcon
  have h4 : V * (a + √b) < V * V := mul_lt_mul_of_pos_left hcon h3
  have h5 : √b * √b ≤ V * √b := mul_le_mul_of_nonneg_right (by linarith) h1
  nlinarith

theorem variance_arith (d : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 8 * ε ≤ δ)
    (Ce cB x0 a0 C4 C8 cE w0 cm2 cm1 ph1 cR LS cA YN : ℝ) (k k1 k2 : ℕ)
    (hx0 : 0 ≤ x0) (hcR : 0 ≤ cR) (hLS : 0 ≤ LS) (hcA : 0 ≤ cA) (hYN : 0 ≤ YN)
    (hk1 : 6 * ε + YN + 4 * C4 ≤ ε * ((k1 : ℝ) - 1) / 2)
    (hk2 : 3 * ε + YN + 4 * C4 ≤ ε * k2)
    (hw1 : 3 * ε + YN + 4 * C8 ≤ w0 / 2)
    (hw2 : ε + 1 + a0 * (d + 2) + 4 * C8 ≤ w0 / 2)
    (hk : ε + 1 + (2 * d + 4 + k) + 4 * C4 ≤ a0 * (k + 2)) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ w T t σ0 H V e pN βE μ N A Q h0 M2 Mm X : ℝ,
      2 ≤ w → 1 ≤ T → 1 ≤ t → t ≤ T → 0 ≤ σ0 → 1 ≤ H → 0 < V → e = σ0 * V →
      0 ≤ pN → pN ≤ T * e → 0 ≤ βE → βE ≤ w ^ cB * T ^ ε →
      0 ≤ μ → μ ≤ (4 + 2 * (cA * w ^ ((d : ℝ) * x0)) + 2 * YN / ε) * T ^ ε →
      0 ≤ N → N ≤ (36 * w ^ x0) ^ d * T ^ YN →
      0 ≤ A → A ≤ cA * w ^ ((d : ℝ) * x0) * T ^ YN →
      0 ≤ Q → Q ≤ (3 * (4 * w ^ x0 * T ^ a0)) ^ d →
      0 ≤ h0 → h0 ≤ w ^ cE * T ^ (-w0) → 0 ≤ M2 → M2 ≤ w ^ cm2 → 0 ≤ Mm → Mm ≤ w ^ cm1 →
      0 ≤ X →
      X ^ 2 ≤ 2 / t * (βE / V) *
        (9 * (T ^ ε) ^ 2 * t * e *
          ((T ^ ε * (8 * μ ^ 2 * (T ^ ε * H * X +
              A * ((T ^ ε * H)⁻¹) ^ k1 * (σ0 * (4 * w ^ Ce * T ^ (4 * C4))) *
                (w ^ ph1 * T ^ (ε / 2) * H) ^ (k1 + 1))) +
            N * ((T ^ ε)⁻¹) ^ k2 * (σ0 * (4 * w ^ Ce * T ^ (4 * C4))) * Mm ^ (k2 + 1)) +
          N * √h0 * √M2 * (σ0 * (4 * w ^ Ce * T ^ (4 * C8)))) +
        pN * d * (4 * w ^ x0 * T ^ a0) ^ 2 *
          (Q * √h0 * √M2 * (σ0 * (4 * w ^ Ce * T ^ (4 * C8)))) +
        pN * d * 2 ^ (2 * d + 4 + k) * ((4 * w ^ x0 * T ^ a0) ^ k)⁻¹ *
          ((4 * w ^ x0 * T ^ a0) ^ 2)⁻¹ * 3 ^ (2 * d) *
          (cR * t ^ (2 * d + 4 + k) * LS * M2 * (σ0 * (4 * w ^ Ce * T ^ (4 * C4))))) →
      X ≤ w ^ C * T ^ δ * (σ0 * H) := by
  set j : ℕ := 2 * d + 4 + k with hj
  have hjr : (j : ℝ) = 2 * d + 4 + k := by rw [hj]; push_cast; ring
  have key : ∃ x : ℝ, ∀ w T t μ N A Q h0 M2 Mm βE : ℝ, 2 ≤ w → 1 ≤ T → 1 ≤ t → t ≤ T →
      0 ≤ βE → βE ≤ w ^ cB * T ^ ε →
      0 ≤ μ → μ ≤ (4 + 2 * (cA * w ^ ((d : ℝ) * x0)) + 2 * YN / ε) * T ^ ε →
      0 ≤ N → N ≤ (36 * w ^ x0) ^ d * T ^ YN →
      0 ≤ A → A ≤ cA * w ^ ((d : ℝ) * x0) * T ^ YN →
      0 ≤ Q → Q ≤ (3 * (4 * w ^ x0 * T ^ a0)) ^ d →
      0 ≤ h0 → h0 ≤ w ^ cE * T ^ (-w0) → 0 ≤ M2 → M2 ≤ w ^ cm2 → 0 ≤ Mm → Mm ≤ w ^ cm1 →
      PowBd w T
        (18 * βE * (T ^ ε) ^ 2 * (T ^ ε * (8 * μ ^ 2 * T ^ ε)) +
          √(18 * βE * (T ^ ε) ^ 2 * (T ^ ε * (8 * μ ^ 2)) * A * w ^ (ph1 * (k1 + 1 : ℕ)) *
                (T ^ (-(ε * k1)) * T ^ (ε / 2 * (k1 + 1 : ℕ))) * (4 * w ^ Ce * T ^ (4 * C4)) +
              18 * βE * (T ^ ε) ^ 2 * N * T ^ (-(ε * k2)) * (4 * w ^ Ce * T ^ (4 * C4)) *
                Mm ^ (k2 + 1) +
              18 * βE * (T ^ ε) ^ 2 * N * √h0 * √M2 * (4 * w ^ Ce * T ^ (4 * C8)) +
              2 * βE * T * d * (4 * w ^ x0 * T ^ a0) ^ 2 * Q * √h0 * √M2 *
                (4 * w ^ Ce * T ^ (4 * C8)) +
              2 * βE * T * d * 2 ^ j * ((4 * w ^ x0 * T ^ a0)⁻¹) ^ (k + 2) * 3 ^ (2 * d) * cR *
                t ^ j * LS * M2 * (4 * w ^ Ce * T ^ (4 * C4)))) x δ := by
    refine ⟨?x, fun w T t μ N A Q h0 M2 Mm βE hw hT ht htT hβ0 hβ hμ0 hμ hN0 hN hA0 hA hQ0 hQ
      hh0 hh hM0 hM hm0 hm => ?body⟩
    case body =>
    have hw0' : 0 < w := by linarith
    have hw1' : 1 ≤ w := by linarith
    have hwn : 0 ≤ w := hw0'.le
    have hT0 : 0 < T := by linarith
    have hTn : 0 ≤ T := hT0.le
    have C : ∀ c : ℝ, 0 ≤ c → PowBd w T c (c + 1) 0 := fun c hc => PowBd.const hw hc
    have Wp : ∀ z : ℝ, PowBd w T (w ^ z) z 0 := fun z => PowBd.base hwn z
    have Tp : ∀ z : ℝ, PowBd w T (T ^ z) 0 z := fun z => PowBd.time hTn z
    have Tm : ∀ {f g x y x' y' : ℝ}, PowBd w T f x y → PowBd w T g x' y' →
        PowBd w T (f * g) (x + x') (y + y') := fun hf hg => PowBd.mul hw0' hT0 hf hg
    have hβE : PowBd w T βE cB ε := ⟨hβ0, hβ⟩
    have hτ := Tp ε
    have hμb : PowBd w T μ _ ε :=
      (Tm (((C 4 (by norm_num)).add hw hT ((C 2 (by norm_num)).mul hw0' hT0
          ((C cA hcA).mul hw0' hT0 (Wp ((d : ℝ) * x0))))).add hw hT
          (C (2 * YN / ε) (by positivity))) hτ).of_le hμ0 hμ |>.mono hw1' hT le_rfl
        (show max (max (0 : ℝ) (0 + (0 + 0))) 0 + ε ≤ ε by simp)
    have hNb : PowBd w T N _ YN :=
      (Tm (((C 36 (by norm_num)).mul hw0' hT0 (Wp x0)).pow hwn hTn d) (Tp YN)).of_le hN0 hN
        |>.mono hw1' hT le_rfl (show (0 + 0) * (d : ℝ) + YN ≤ YN by simp)
    have hAb : PowBd w T A _ YN :=
      (Tm (Tm (C cA hcA) (Wp ((d : ℝ) * x0))) (Tp YN)).of_le hA0 hA
        |>.mono hw1' hT le_rfl (show 0 + 0 + YN ≤ YN by simp)
    have hRb : PowBd w T (4 * w ^ x0 * T ^ a0) _ a0 :=
      (Tm (Tm (C 4 (by norm_num)) (Wp x0)) (Tp a0)).mono hw1' hT le_rfl
        (show 0 + 0 + a0 ≤ a0 by simp)
    have hQb : PowBd w T Q _ (a0 * d) :=
      (Tm (C 3 (by norm_num)) hRb |>.pow hwn hTn d).of_le hQ0 hQ |>.mono hw1' hT le_rfl
        (show (0 + a0) * (d : ℝ) ≤ a0 * d by rw [zero_add])
    have hhb : PowBd w T h0 cE (-w0) := ⟨hh0, hh⟩
    have hM2b : PowBd w T M2 cm2 0 := ⟨hM0, by rw [Real.rpow_zero, mul_one]; exact hM⟩
    have hMmb : PowBd w T Mm cm1 0 := ⟨hm0, by rw [Real.rpow_zero, mul_one]; exact hm⟩
    have hsh := hhb.sqrt hwn hTn
    have hsM := hM2b.sqrt hwn hTn
    have h18 := C 18 (by norm_num)
    have h8 := C 8 (by norm_num)
    have h2 := C 2 (by norm_num)
    have hP4 := Tm (Tm (C 4 (by norm_num)) (Wp Ce)) (Tp (4 * C4))
    have hP8 := Tm (Tm (C 4 (by norm_num)) (Wp Ce)) (Tp (4 * C8))
    have hτ2 := hτ.pow hwn hTn 2
    have hμ2 := hμb.pow hwn hTn 2
    have hhead := Tm (Tm h18 hβE) hτ2
    -- the coefficient of the variance
    have ha := Tm hhead (Tm hτ (Tm (Tm h8 hμ2) hτ))
    -- the five remainders
    have b1 := Tm (Tm (Tm (Tm (Tm hhead (Tm hτ (Tm h8 hμ2))) hAb)
      (Wp (ph1 * (k1 + 1 : ℕ)))) (Tm (Tp (-(ε * k1))) (Tp (ε / 2 * (k1 + 1 : ℕ))))) hP4
    have b2 := Tm (Tm (Tm (Tm hhead hNb) (Tp (-(ε * k2)))) hP4) (hMmb.pow hwn hTn (k2 + 1))
    have b3 := Tm (Tm (Tm (Tm hhead hNb) hsh) hsM) hP8
    have b4 := Tm (Tm (Tm (Tm (Tm (Tm (Tm (Tm h2 hβE) (PowBd.time hTn 1)) (C d (Nat.cast_nonneg d)))
      (hRb.pow hwn hTn 2)) hQb) hsh) hsM) hP8
    have hinv : PowBd w T ((4 * w ^ x0 * T ^ a0)⁻¹) 0 (-a0) := by
      have h1 : 0 < 4 * w ^ x0 * T ^ a0 := by
        have := Real.rpow_pos_of_pos hw0' x0
        have := Real.rpow_pos_of_pos hT0 a0
        positivity
      refine ⟨inv_nonneg.2 h1.le, ?_⟩
      rw [Real.rpow_zero, one_mul, Real.rpow_neg hTn]
      refine inv_anti₀ (Real.rpow_pos_of_pos hT0 a0) ?_
      refine le_mul_of_one_le_left (Real.rpow_nonneg hTn _) ?_
      have h2 := Real.one_le_rpow hw1' hx0
      linarith
    have htj : PowBd w T (t ^ j) 0 j := by
      refine ⟨pow_nonneg (by linarith) _, ?_⟩
      rw [Real.rpow_zero, one_mul, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by linarith) htT _
    have b5 := Tm (Tm (Tm (Tm (Tm (Tm (Tm (Tm (Tm (Tm (Tm h2 hβE) (PowBd.time hTn 1))
      (C d (Nat.cast_nonneg d))) (C (2 ^ j) (by positivity))) (hinv.pow hwn hTn (k + 2)))
      (C (3 ^ (2 * d)) (by positivity))) (C cR hcR)) htj) (C LS hLS)) hM2b) hP4
    rw [show T ^ (1 : ℝ) = T from Real.rpow_one T] at b4 b5
    have c1 := b1.mono (y' := 0) hw1' hT le_rfl (by
      have h1 : ε / 2 * (k1 + 1 : ℕ) = ε * ((k1 : ℝ) + 1) / 2 := by push_cast; ring
      rw [h1]
      push_cast
      linarith)
    have c2 := b2.mono (y' := 0) hw1' hT le_rfl (by push_cast; linarith)
    have c3 := b3.mono (y' := 0) hw1' hT le_rfl (by push_cast; linarith)
    have c4 := b4.mono (y' := 0) hw1' hT le_rfl (by
      push_cast
      have : a0 * ((d : ℝ) + 2) = a0 * 2 + a0 * d := by ring
      linarith)
    have c5 := b5.mono (y' := 0) hw1' hT le_rfl (by
      have h1 : -a0 * ((k + 2 : ℕ) : ℝ) = -(a0 * ((k : ℝ) + 2)) := by push_cast; ring
      rw [h1, hjr]
      linarith)
    have hsum := (((c1.add hw hT c2).add hw hT c3).add hw hT c4).add hw hT c5
    have hfinal := (ha.mono (y' := δ) hw1' hT le_rfl (by push_cast; linarith)).add hw hT
      ((hsum.sqrt hwn hTn).mono (y' := δ) hw1' hT le_rfl (by
        simp only [max_self, zero_div]
        linarith))
    simp only [max_self] at hfinal
    exact hfinal
  obtain ⟨x, hx⟩ := key
  refine ⟨max x 0, le_max_right _ _, fun w T t σ0 H V e pN βE μ N A Q h0 M2 Mm X hw hT ht htT
    hσ hH hV he hpN0 hpN hβ0 hβ hμ0 hμ hN0 hN hA0 hA hQ0 hQ hh0 hh hM0 hM hm0 hm hX hmain => ?_⟩
  have hb := hx w T t μ N A Q h0 M2 Mm βE hw hT ht htT hβ0 hβ hμ0 hμ hN0 hN hA0 hA hQ0 hQ hh0 hh
    hM0 hM hm0 hm
  have hw0' : 0 < w := by linarith
  have hw1' : 1 ≤ w := by linarith
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have hH0 : 0 < H := by linarith
  set τ : ℝ := T ^ ε with hτd
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hT0 _
  set Rb : ℝ := 4 * w ^ x0 * T ^ a0 with hRbd
  have hRb0 : 0 < Rb := by
    have := Real.rpow_pos_of_pos hw0' x0
    have := Real.rpow_pos_of_pos hT0 a0
    positivity
  set P4 : ℝ := 4 * w ^ Ce * T ^ (4 * C4) with hP4d
  set P8 : ℝ := 4 * w ^ Ce * T ^ (4 * C8) with hP8d
  have hP40 : 0 ≤ P4 := by
    have := Real.rpow_nonneg hw0'.le Ce
    have := Real.rpow_nonneg hT0.le (4 * C4)
    positivity
  have hP80 : 0 ≤ P8 := by
    have := Real.rpow_nonneg hw0'.le Ce
    have := Real.rpow_nonneg hT0.le (4 * C8)
    positivity
  set Pa : ℝ := 18 * βE * τ ^ 2 * (τ * (8 * μ ^ 2 * τ)) with hPa
  set B1 : ℝ := 18 * βE * τ ^ 2 * (τ * (8 * μ ^ 2)) * A * w ^ (ph1 * (k1 + 1 : ℕ)) *
    (T ^ (-(ε * k1)) * T ^ (ε / 2 * (k1 + 1 : ℕ))) * P4 with hB1
  set B2 : ℝ := 18 * βE * τ ^ 2 * N * T ^ (-(ε * k2)) * P4 * Mm ^ (k2 + 1) with hB2
  set B3 : ℝ := 18 * βE * τ ^ 2 * N * √h0 * √M2 * P8 with hB3
  set B4 : ℝ := 2 * βE * T * d * Rb ^ 2 * Q * √h0 * √M2 * P8 with hB4
  set B5 : ℝ := 2 * βE * T * d * 2 ^ j * (Rb⁻¹) ^ (k + 2) * 3 ^ (2 * d) * cR * t ^ j * LS *
    M2 * P4 with hB5
  have hPa0 : 0 ≤ Pa := by positivity
  have hB10 : 0 ≤ B1 := by
    have := Real.rpow_nonneg hw0'.le (ph1 * (k1 + 1 : ℕ))
    have := Real.rpow_nonneg hT0.le (-(ε * k1))
    have := Real.rpow_nonneg hT0.le (ε / 2 * (k1 + 1 : ℕ))
    positivity
  have hB20 : 0 ≤ B2 := by
    have := Real.rpow_nonneg hT0.le (-(ε * k2))
    positivity
  have hB30 : 0 ≤ B3 := by positivity
  have hB40 : 0 ≤ B4 := by positivity
  have hB50 : 0 ≤ B5 := by
    have : 0 ≤ t ^ j := pow_nonneg ht0.le _
    positivity
  -- the two terms of the load
  have hpow1 : (w ^ ph1 * T ^ (ε / 2) * H) ^ (k1 + 1) * ((τ * H)⁻¹) ^ k1 =
      H * (w ^ (ph1 * (k1 + 1 : ℕ)) * (T ^ (-(ε * k1)) * T ^ (ε / 2 * (k1 + 1 : ℕ)))) := by
    have h1 : τ⁻¹ ^ k1 = T ^ (-(ε * k1)) := by
      rw [hτd, inv_pow, ← Real.rpow_mul_natCast hT0.le, Real.rpow_neg hT0.le]
    rw [Real.rpow_mul_natCast hw0'.le, Real.rpow_mul_natCast hT0.le, ← h1, mul_inv, mul_pow,
      mul_pow, mul_pow, pow_succ H, inv_pow H]
    field_simp
  have hpow2 : (τ⁻¹) ^ k2 = T ^ (-(ε * k2)) := by
    rw [hτd, inv_pow, ← Real.rpow_mul_natCast hT0.le, Real.rpow_neg hT0.le]
  have hpow3 : (Rb ^ k)⁻¹ * (Rb ^ 2)⁻¹ = (Rb⁻¹) ^ (k + 2) := by
    rw [inv_pow, pow_add, mul_inv]
  set a : ℝ := σ0 * H * Pa with had
  set b : ℝ := σ0 ^ 2 * H * (B1 + B2 + B3 + B4 + B5) with hbd
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hsq : X ^ 2 ≤ a * X + b := by
    set L1 : ℝ := A * ((τ * H)⁻¹) ^ k1 * (σ0 * P4) * (w ^ ph1 * T ^ (ε / 2) * H) ^ (k1 + 1)
      with hL1
    set L2 : ℝ := N * (τ⁻¹) ^ k2 * (σ0 * P4) * Mm ^ (k2 + 1) with hL2
    set T2 : ℝ := N * √h0 * √M2 * (σ0 * P8) with hT2
    set T3 : ℝ := Q * √h0 * √M2 * (σ0 * P8) with hT3
    set T4 : ℝ := cR * t ^ j * LS * M2 * (σ0 * P4) with hT4
    have hT30 : 0 ≤ T3 := by positivity
    have hT40 : 0 ≤ T4 := by
      have : 0 ≤ t ^ j := pow_nonneg ht0.le _
      positivity
    have hpV : pN / V ≤ T * σ0 := by
      rw [div_le_iff₀ hV, mul_assoc, ← he]
      exact hpN
    have hsplit : 2 / t * (βE / V) *
        (9 * τ ^ 2 * t * e * (τ * (8 * μ ^ 2 * (τ * H * X + L1)) + L2 + T2) +
          pN * d * Rb ^ 2 * T3 +
          pN * d * 2 ^ j * (Rb ^ k)⁻¹ * (Rb ^ 2)⁻¹ * 3 ^ (2 * d) * T4) =
        18 * βE * τ ^ 2 * σ0 * (τ * (8 * μ ^ 2 * (τ * H * X + L1)) + L2 + T2) +
          (2 * βE * d * Rb ^ 2 * T3) * (pN / V) * t⁻¹ +
          (2 * βE * d * 2 ^ j * ((Rb ^ k)⁻¹ * (Rb ^ 2)⁻¹) * 3 ^ (2 * d) * T4) * (pN / V) *
            t⁻¹ := by
      have h1 : e / V = σ0 := by rw [he, mul_div_assoc, div_self hV.ne', mul_one]
      rw [← h1]
      field_simp
      ring
    have h3 : (pN / V) * t⁻¹ ≤ T * σ0 := by
      refine (mul_le_of_le_one_right (div_nonneg hpN0 hV.le) ?_).trans hpV
      exact inv_le_one_of_one_le₀ ht
    have h4 : ∀ Y : ℝ, 0 ≤ Y → Y * (pN / V) * t⁻¹ ≤ Y * (T * σ0) := fun Y hY => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 hY
    have h5 := h4 (2 * βE * d * Rb ^ 2 * T3) (by positivity)
    have h6 := h4 (2 * βE * d * 2 ^ j * ((Rb ^ k)⁻¹ * (Rb ^ 2)⁻¹) * 3 ^ (2 * d) * T4)
      (by positivity)
    refine hmain.trans ?_
    rw [hsplit]
    refine (add_le_add (add_le_add le_rfl h5) h6).trans ?_
    have e1 : 18 * βE * τ ^ 2 * σ0 * (τ * (8 * μ ^ 2 * (τ * H * X))) = a * X := by
      rw [had, hPa]
      ring
    have e2 : 18 * βE * τ ^ 2 * σ0 * (τ * (8 * μ ^ 2 * L1)) = σ0 ^ 2 * H * B1 := by
      have h7 : L1 = A * (σ0 * P4) *
          ((w ^ ph1 * T ^ (ε / 2) * H) ^ (k1 + 1) * ((τ * H)⁻¹) ^ k1) := by
        rw [hL1]
        ring
      rw [h7, hpow1, hB1]
      ring
    have e3 : 18 * βE * τ ^ 2 * σ0 * L2 = σ0 ^ 2 * B2 := by
      rw [hL2, hpow2, hB2]
      ring
    have e4 : 18 * βE * τ ^ 2 * σ0 * T2 = σ0 ^ 2 * B3 := by
      rw [hT2, hB3]
      ring
    have e5 : 2 * βE * d * Rb ^ 2 * T3 * (T * σ0) = σ0 ^ 2 * B4 := by
      rw [hT3, hB4]
      ring
    have e6 : 2 * βE * d * 2 ^ j * ((Rb ^ k)⁻¹ * (Rb ^ 2)⁻¹) * 3 ^ (2 * d) * T4 * (T * σ0) =
        σ0 ^ 2 * B5 := by
      rw [hpow3, hT4, hB5]
      ring
    have e7 : 18 * βE * τ ^ 2 * σ0 * (τ * (8 * μ ^ 2 * (τ * H * X + L1)) + L2 + T2) =
        a * X + σ0 ^ 2 * H * B1 + σ0 ^ 2 * B2 + σ0 ^ 2 * B3 := by
      rw [← e1, ← e2, ← e3, ← e4]
      ring
    rw [e7, e5, e6, hbd]
    have h8 : ∀ Y : ℝ, 0 ≤ Y → σ0 ^ 2 * Y ≤ σ0 ^ 2 * H * Y := fun Y hY =>
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hH) hY
    have := h8 B2 hB20
    have := h8 B3 hB30
    have := h8 B4 hB40
    have := h8 B5 hB50
    linarith
  have h1 := le_of_sq_le_mul_add ha0 hb0 hsq
  have h2 : √b ≤ σ0 * H * √(B1 + B2 + B3 + B4 + B5) := by
    rw [show σ0 * H * √(B1 + B2 + B3 + B4 + B5) =
        √((σ0 * H) ^ 2 * (B1 + B2 + B3 + B4 + B5)) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]]
    refine Real.sqrt_le_sqrt ?_
    rw [hbd, mul_pow]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      (by positivity)
    exact le_self_pow₀ hH two_ne_zero
  have h3 : X ≤ σ0 * H * (Pa + √(B1 + B2 + B3 + B4 + B5)) := by
    refine h1.trans ((add_le_add le_rfl h2).trans_eq ?_)
    rw [had]
    ring
  refine h3.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hσ hH0.le)
  exact hb.le.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hw1' (le_max_left _ _)) (Real.rpow_nonneg hT0.le _))

end HDHC.H7
