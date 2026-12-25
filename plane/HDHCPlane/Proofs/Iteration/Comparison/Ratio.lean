import HDHC.Defs.Linear
import HDHCPlane.Defs.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The ratio `F G⁻¹`: algebra and estimates

Helpers for `l:cmp` (S27).
-/

open MeasureTheory

namespace HDHC.Plane.P10

theorem continuous_opNorm_two : Continuous (opNorm : Mat 2 → ℝ) :=
  ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
    |>.continuous_of_finiteDimensional).norm

theorem opNorm_nonneg' (A : Mat 2) : 0 ≤ opNorm A := norm_nonneg _

theorem opNorm_add_le' (A B : Mat 2) : opNorm (A + B) ≤ opNorm A + opNorm B := by
  unfold opNorm
  rw [map_add]
  exact norm_add_le _ _

theorem opNorm_sub_le' (A B : Mat 2) : opNorm (A - B) ≤ opNorm A + opNorm B := by
  unfold opNorm
  rw [map_sub]
  exact norm_sub_le _ _

theorem opNorm_mul_le' (A B : Mat 2) : opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold opNorm
  rw [map_mul]
  exact norm_mul_le _ _

theorem opNorm_neg' (A : Mat 2) : opNorm (-A) = opNorm A := by
  unfold opNorm
  rw [map_neg, norm_neg]

theorem opNorm_one' : opNorm (1 : Mat 2) = 1 := by
  unfold opNorm
  rw [map_one]
  exact ContinuousLinearMap.norm_id

/-- A symmetric matrix with `0 ≤ x · S x ≤ Λ |x|²` has norm at most `Λ`. -/
theorem opNorm_le_of_form {S : Mat 2} (hsym : S.transpose = S) {Λ : ℝ} (hΛ : 0 < Λ)
    (h0 : ∀ x : Vec 2, 0 ≤ vecDot x (matVecMul S x))
    (h1 : ∀ x : Vec 2, vecDot x (matVecMul S x) ≤ Λ * vecNormSq x) : opNorm S ≤ Λ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hΛ.le fun v => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hΛ.le (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have e : ∀ i, (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) S v) i =
      S i 0 * v 0 + S i 1 * v 1 := fun i => by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, e]
  have hs : S 1 0 = S 0 1 := by
    have := congrFun (congrFun hsym 0) 1
    simpa using this
  set y : Vec 2 := ![v 0, v 1] with hy
  set w : Vec 2 := ![S 0 0 * v 0 + S 0 1 * v 1, S 1 0 * v 0 + S 1 1 * v 1] with hw
  have a := h0 (w - Λ • y)
  have b := h1 w
  have c := h1 y
  simp only [vecDot, matVecMul, vecNormSq, Fin.sum_univ_two, hy, hw, hs, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at a b c ⊢
  have c' := mul_le_mul_of_nonneg_left c (sq_nonneg Λ)
  refine le_of_mul_le_mul_left ?_ hΛ
  nlinarith only [a, b, c']

/-- A matrix within `1/2` of the identity is invertible, with `|G⁻¹| ≤ 2`. -/
theorem inv_near_one {G : Mat 2} (h : opNorm (G - 1) ≤ 1 / 2) :
    IsUnit G.det ∧ opNorm G⁻¹ ≤ 2 ∧ opNorm (G⁻¹ - 1) ≤ 2 * opNorm (G - 1) := by
  set e := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) with he
  have hsub : ‖1 - e G‖ < 1 := by
    have : ‖1 - e G‖ = opNorm (G - 1) := by
      unfold opNorm
      rw [← he, map_sub, map_one, norm_sub_rev]
    rw [this]
    exact h.trans_lt (by norm_num)
  have hu : IsUnit (e G) := by
    have := isUnit_one_sub_of_norm_lt_one hsub
    rwa [sub_sub_cancel] at this
  have hG : IsUnit G := by
    have := hu.map e.symm
    rwa [e.symm_apply_apply] at this
  have hd : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).1 hG
  have hinv : G⁻¹ - 1 = (1 - G) * G⁻¹ := by
    rw [sub_mul, one_mul, Matrix.mul_nonsing_inv _ hd]
  have h1 : opNorm (1 - G) = opNorm (G - 1) := by rw [← neg_sub, opNorm_neg']
  have h2 : opNorm (G⁻¹ - 1) ≤ opNorm (G - 1) * opNorm G⁻¹ := by
    rw [hinv, ← h1]
    exact opNorm_mul_le' _ _
  have h3 : opNorm G⁻¹ ≤ 2 := by
    have h4 := opNorm_add_le' (G⁻¹ - 1) 1
    rw [sub_add_cancel, opNorm_one'] at h4
    have h5 := mul_le_mul_of_nonneg_right h (opNorm_nonneg' G⁻¹)
    linarith
  refine ⟨hd, h3, h2.trans ?_⟩
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left h3 (opNorm_nonneg' _)

/-- The algebra of the ratio. -/
theorem ratio_algebra {G F g f S X EG EF : Mat 2} (hG : IsUnit G.det) (hg : IsUnit (1 + g).det)
    (hEG : EG = G - (1 + g) * (1 - X)) (hEF : EF = F - (S + f) * (1 - X)) :
    F * G⁻¹ - (S + f) * (1 + g)⁻¹ = (EF - (S + f) * (1 + g)⁻¹ * EG) * G⁻¹ ∧
    (S + f) * (1 + g)⁻¹ - S = (f - S * g) * (1 + g)⁻¹ := by
  have a : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ hG
  have b : (1 + g)⁻¹ * (1 + g) = 1 := Matrix.nonsing_inv_mul _ hg
  have b' : (1 + g) * (1 + g)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hg
  constructor
  · have k : (S + f) * (1 + g)⁻¹ * ((1 + g) * (1 - X)) = (S + f) * (1 - X) := by
      rw [← mul_assoc, mul_assoc (S + f), b, mul_one]
    have e : EF - (S + f) * (1 + g)⁻¹ * EG = F - (S + f) * (1 + g)⁻¹ * G := by
      rw [hEF, hEG, mul_sub ((S + f) * (1 + g)⁻¹), k]
      abel
    rw [e, sub_mul, mul_assoc _ G, a, mul_one]
  · have k : S = S * (1 + g) * (1 + g)⁻¹ := by rw [mul_assoc, b', mul_one]
    calc (S + f) * (1 + g)⁻¹ - S = (S + f) * (1 + g)⁻¹ - S * (1 + g) * (1 + g)⁻¹ := by rw [← k]
      _ = _ := by
          rw [← sub_mul]
          congr 1
          rw [mul_add, mul_one]
          abel

open Classical in
/-- `𝐀 = F G⁻¹` if `G` is close to `I` and `F` to `s̄`, and `s̄` otherwise. -/
noncomputable def ratioMat (S G F : Mat 2) : Mat 2 :=
  if opNorm (G - 1) ≤ 1 / 2 ∧ opNorm (F - S) ≤ 1 then F * G⁻¹ else S

/-- `|𝐀 - s̄| ≤ 3 Λ`. -/
theorem opNorm_ratioMat_sub_le {Λ : ℝ} (hΛ : 1 ≤ Λ) {S : Mat 2} (hS : opNorm S ≤ Λ)
    (G F : Mat 2) : opNorm (ratioMat S G F - S) ≤ 3 * Λ := by
  unfold ratioMat
  split_ifs with h
  · obtain ⟨hd, h2, h3⟩ := inv_near_one h.1
    have e : F * G⁻¹ - S = (F - S) * G⁻¹ + S * (G⁻¹ - 1) := by
      rw [sub_mul, mul_sub, mul_one]
      abel
    rw [e]
    refine (opNorm_add_le' _ _).trans ?_
    have a : opNorm ((F - S) * G⁻¹) ≤ 1 * 2 :=
      (opNorm_mul_le' _ _).trans (mul_le_mul h.2 h2 (opNorm_nonneg' _) zero_le_one)
    have b : opNorm (S * (G⁻¹ - 1)) ≤ Λ * 1 := by
      refine (opNorm_mul_le' _ _).trans (mul_le_mul hS ?_ (opNorm_nonneg' _) (by linarith))
      linarith [h.1]
    linarith
  · rw [sub_self]
    have : opNorm (0 : Mat 2) = 0 := by
      unfold opNorm
      rw [map_zero, norm_zero]
    rw [this]
    linarith

/-- The estimate on the good event. -/
theorem ratio_estimate {Λ ε : ℝ} (hΛ : 1 ≤ Λ) {G F g f S Ξ : Mat 2} (hS : opNorm S ≤ Λ)
    (hg : opNorm g ≤ 1 / (32 * Λ)) (hf : opNorm f ≤ 1 / (32 * Λ))
    (hΞ : opNorm Ξ ≤ 1 / (32 * Λ))
    (hε : opNorm (G - (1 + g) * (1 - Ξ)) + opNorm (F - (S + f) * (1 - Ξ)) ≤ ε)
    (hε' : ε ≤ 1 / (32 * Λ)) :
    (opNorm (G - 1) ≤ 1 / 2 ∧ opNorm (F - S) ≤ 1) ∧
      opNorm (F * G⁻¹ - S - (f - S * g)) ≤
        8 * Λ * ε + 4 * Λ * (opNorm g ^ 2 + opNorm f ^ 2) := by
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  set τ : ℝ := 1 / (32 * Λ) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hτΛ : Λ * τ = 1 / 32 := by
    rw [hτ]
    field_simp
  set EG := G - (1 + g) * (1 - Ξ) with hEG
  set EF := F - (S + f) * (1 - Ξ) with hEF
  have hEG0 := opNorm_nonneg' EG
  have hEF0 := opNorm_nonneg' EF
  have hg0 := opNorm_nonneg' g
  have hf0 := opNorm_nonneg' f
  have hΞ0 := opNorm_nonneg' Ξ
  have hε0 : 0 ≤ ε := (add_nonneg hEG0 hEF0).trans hε
  have h1 : opNorm (G - 1) ≤ 1 / 2 := by
    have e : G - 1 = EG + (g - Ξ - g * Ξ) := by
      rw [hEG]
      noncomm_ring
    rw [e]
    have a := opNorm_add_le' EG (g - Ξ - g * Ξ)
    have b := opNorm_sub_le' (g - Ξ) (g * Ξ)
    have c := opNorm_sub_le' g Ξ
    have d : opNorm (g * Ξ) ≤ τ * τ :=
      (opNorm_mul_le' _ _).trans (mul_le_mul hg hΞ hΞ0 hτ0.le)
    have d' : τ * τ ≤ 1 / 32 := by nlinarith
    linarith
  have h2 : opNorm (F - S) ≤ 1 := by
    have e : F - S = EF + (f - S * Ξ - f * Ξ) := by
      rw [hEF]
      noncomm_ring
    rw [e]
    have a := opNorm_add_le' EF (f - S * Ξ - f * Ξ)
    have b := opNorm_sub_le' (f - S * Ξ) (f * Ξ)
    have c := opNorm_sub_le' f (S * Ξ)
    have d : opNorm (f * Ξ) ≤ τ * τ :=
      (opNorm_mul_le' _ _).trans (mul_le_mul hf hΞ hΞ0 hτ0.le)
    have d' : τ * τ ≤ 1 / 32 := by nlinarith
    have g' : opNorm (S * Ξ) ≤ Λ * τ :=
      (opNorm_mul_le' _ _).trans (mul_le_mul hS hΞ hΞ0 hΛ0.le)
    linarith
  refine ⟨⟨h1, h2⟩, ?_⟩
  obtain ⟨hd, hG2, -⟩ := inv_near_one h1
  have hg2 : opNorm (1 + g - 1) ≤ 1 / 2 := by
    rw [add_sub_cancel_left]
    linarith
  obtain ⟨hdg, hB2, hB1⟩ := inv_near_one hg2
  rw [add_sub_cancel_left] at hB1
  obtain ⟨k1, k2⟩ := ratio_algebra (S := S) (f := f) (X := Ξ) hd hdg hEG hEF
  set B := (1 + g)⁻¹ with hB
  have hB0 := opNorm_nonneg' B
  have e : F * G⁻¹ - S - (f - S * g) =
      (EF - (S + f) * B * EG) * G⁻¹ + (f - S * g) * (B - 1) := by
    rw [← k1, mul_sub (f - S * g), mul_one, ← k2]
    abel
  rw [e]
  refine (opNorm_add_le' _ _).trans (add_le_add ?_ ?_)
  · have hSf : opNorm (S + f) ≤ 2 * Λ := by
      refine (opNorm_add_le' _ _).trans ?_
      linarith
    have a : opNorm ((S + f) * B * EG) ≤ 4 * Λ * opNorm EG := by
      refine (opNorm_mul_le' _ _).trans (mul_le_mul_of_nonneg_right ?_ hEG0)
      refine (opNorm_mul_le' _ _).trans ?_
      refine (mul_le_mul hSf hB2 hB0 (by linarith)).trans (le_of_eq (by ring))
    have b : opNorm (EF - (S + f) * B * EG) ≤ 4 * Λ * ε := by
      refine (opNorm_sub_le' _ _).trans ?_
      have c1 : opNorm EF ≤ 4 * Λ * opNorm EF := le_mul_of_one_le_left hEF0 (by linarith)
      have c2 := mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ 4 * Λ)
      linarith
    refine (opNorm_mul_le' _ _).trans ?_
    refine (mul_le_mul b hG2 (opNorm_nonneg' _) (by positivity)).trans (le_of_eq (by ring))
  · have a : opNorm (f - S * g) ≤ opNorm f + Λ * opNorm g := by
      refine (opNorm_sub_le' _ _).trans (add_le_add le_rfl ?_)
      exact (opNorm_mul_le' _ _).trans (mul_le_mul_of_nonneg_right hS hg0)
    refine (opNorm_mul_le' _ _).trans ?_
    refine (mul_le_mul a hB1 (opNorm_nonneg' _) (by positivity)).trans ?_
    have p1 : 0 ≤ (Λ - 1) * opNorm f ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have p2 : 0 ≤ (Λ - 1) * opNorm g ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith only [p1, p2, sq_nonneg (opNorm f - opNorm g), sq_nonneg (opNorm g), hΛ]

/-- One inequality for every sample: `t = 𝒳(y)/r`, `w` the bound of `|𝖷|`, `ε` the bound of the two
errors. -/
theorem ratio_delta_le {Λ ε t w : ℝ} (hΛ : 1 ≤ Λ) {G F g f S : Mat 2} (hS : opNorm S ≤ Λ)
    (ht : 0 ≤ t) (hw : 0 ≤ w) (hε : 0 ≤ ε) (hεw : w ≤ 1 / (32 * Λ) → ε ≤ 1 / (32 * Λ))
    (hloc : t ≤ 1 → ∃ Ξ : Mat 2, opNorm Ξ ≤ w ∧
      opNorm (G - (1 + g) * (1 - Ξ)) + opNorm (F - (S + f) * (1 - Ξ)) ≤ ε) :
    opNorm (ratioMat S G F - S - (f - S * g)) ≤
      8 * Λ * ε + 3200 * Λ ^ 3 * (opNorm g ^ 2 + opNorm f ^ 2 + w ^ 2) + 3 * Λ * t +
        Λ * (opNorm g * t + opNorm f * t) := by
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hg0 := opNorm_nonneg' g
  have hf0 := opNorm_nonneg' f
  have h13 : Λ ≤ Λ ^ 3 := le_self_pow₀ hΛ three_ne_zero
  have h23 : Λ ^ 2 ≤ Λ ^ 3 := pow_le_pow_right₀ hΛ (by norm_num)
  set S2 := opNorm g ^ 2 + opNorm f ^ 2 + w ^ 2 with hS2
  have hS20 : 0 ≤ S2 := by positivity
  have hrest : 0 ≤ 3 * Λ * t + Λ * (opNorm g * t + opNorm f * t) := by positivity
  by_cases hgood : t ≤ 1 ∧ opNorm g ≤ 1 / (32 * Λ) ∧ opNorm f ≤ 1 / (32 * Λ) ∧
      w ≤ 1 / (32 * Λ)
  · obtain ⟨h1, h2, h3, h4⟩ := hgood
    obtain ⟨Ξ, hΞ, herr⟩ := hloc h1
    obtain ⟨hc, hb⟩ := ratio_estimate hΛ hS h2 h3 (hΞ.trans h4) herr (hεw h4)
    have e : ratioMat S G F = F * G⁻¹ := by
      unfold ratioMat
      exact ite_eq_left hc
    rw [e]
    have a : 4 * Λ * (opNorm g ^ 2 + opNorm f ^ 2) ≤ 3200 * Λ ^ 3 * S2 :=
      mul_le_mul (by linarith) (le_add_of_nonneg_right (sq_nonneg w)) (by positivity)
        (by positivity)
    linarith
  · have hA := opNorm_ratioMat_sub_le hΛ hS G F
    have hD : opNorm (f - S * g) ≤ Λ * (opNorm g + opNorm f) := by
      refine (opNorm_sub_le' _ _).trans ?_
      have a : opNorm (S * g) ≤ Λ * opNorm g :=
        (opNorm_mul_le' _ _).trans (mul_le_mul_of_nonneg_right hS hg0)
      have b := le_mul_of_one_le_left hf0 hΛ
      linarith
    have hone : 1 ≤ t + 32 * Λ * (opNorm g + opNorm f + w) ∧
        1 ≤ t + (32 * Λ) ^ 2 * S2 := by
      have key : ∀ z : ℝ, 1 / (32 * Λ) < z → 1 ≤ 32 * Λ * z := fun z hz => by
        rw [div_lt_iff₀ (by positivity)] at hz
        linarith
      have big : ∀ z : ℝ, 0 ≤ z → z ≤ opNorm g + opNorm f + w → z ^ 2 ≤ S2 →
          1 / (32 * Λ) < z →
          1 ≤ t + 32 * Λ * (opNorm g + opNorm f + w) ∧ 1 ≤ t + (32 * Λ) ^ 2 * S2 := by
        intro z _ hz1 hz2 hz
        have k := key z hz
        constructor
        · have := mul_le_mul_of_nonneg_left hz1 (by positivity : 0 ≤ 32 * Λ)
          linarith
        · have k2 : 1 ≤ (32 * Λ * z) ^ 2 := one_le_pow₀ k
          rw [mul_pow] at k2
          have := mul_le_mul_of_nonneg_left hz2 (sq_nonneg (32 * Λ))
          linarith
      by_cases h1 : t ≤ 1
      swap
      · have p : 0 ≤ 32 * Λ * (opNorm g + opNorm f + w) := by positivity
        have q : 0 ≤ (32 * Λ) ^ 2 * S2 := by positivity
        constructor <;> linarith
      by_cases h2 : opNorm g ≤ 1 / (32 * Λ)
      swap
      · refine big _ hg0 (by linarith) ?_ (not_le.1 h2)
        rw [hS2]
        nlinarith only [sq_nonneg (opNorm f), sq_nonneg w]
      by_cases h3 : opNorm f ≤ 1 / (32 * Λ)
      swap
      · refine big _ hf0 (by linarith) ?_ (not_le.1 h3)
        rw [hS2]
        nlinarith only [sq_nonneg (opNorm g), sq_nonneg w]
      refine big _ hw (by linarith) ?_ (not_le.1 fun h4 => hgood ⟨h1, h2, h3, h4⟩)
      rw [hS2]
      nlinarith only [sq_nonneg (opNorm g), sq_nonneg (opNorm f)]
    have hLHS : opNorm (ratioMat S G F - S - (f - S * g)) ≤
        3 * Λ + opNorm (f - S * g) := (opNorm_sub_le' _ _).trans (add_le_add hA le_rfl)
    have a : 3 * Λ ≤ 3 * Λ * t + 3072 * Λ ^ 3 * S2 := by
      have := mul_le_mul_of_nonneg_left hone.2 (by positivity : 0 ≤ 3 * Λ)
      refine le_trans (by rw [mul_one]) (this.trans (le_of_eq (by ring)))
    have b : opNorm (f - S * g) ≤
        Λ * (opNorm g * t + opNorm f * t) + 96 * Λ ^ 3 * S2 := by
      have b1 : opNorm (f - S * g) ≤
          opNorm (f - S * g) * (t + 32 * Λ * (opNorm g + opNorm f + w)) :=
        le_mul_of_one_le_right (opNorm_nonneg' _) hone.1
      have b2 := mul_le_mul_of_nonneg_right hD
        (by positivity : 0 ≤ t + 32 * Λ * (opNorm g + opNorm f + w))
      have b3 : (opNorm g + opNorm f) * (opNorm g + opNorm f + w) ≤ 3 * S2 := by
        rw [hS2]
        nlinarith only [sq_nonneg (opNorm g - opNorm f), sq_nonneg (opNorm g + opNorm f - w),
          sq_nonneg w]
      have b4 : Λ ^ 2 * ((opNorm g + opNorm f) * (opNorm g + opNorm f + w)) ≤
          Λ ^ 3 * (3 * S2) := mul_le_mul h23 b3 (by positivity) (by positivity)
      nlinarith only [b1, b2, b4]
    have c : 0 ≤ 8 * Λ * ε := by positivity
    have d : 0 ≤ Λ ^ 3 * S2 := by positivity
    linarith

/-- The entries of `𝐀` are measurable if those of `G` and `F` are. -/
theorem measurable_ratioMat {α : Type*} [MeasurableSpace α] (S : Mat 2) {G F : α → Mat 2}
    (hG : ∀ j i, Measurable fun x => G x j i) (hF : ∀ j i, Measurable fun x => F x j i)
    (j i : Fin 2) : Measurable fun x => ratioMat S (G x) (F x) j i := by
  have norm_meas : ∀ A : α → Mat 2, (∀ j i, Measurable fun x => A x j i) →
      Measurable fun x => opNorm (A x) := by
    intro A hA
    have h1 : Measurable (fun x => (fun j i => A x j i : Fin 2 → Fin 2 → ℝ)) :=
      measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun i => hA j i
    have h2 : Continuous (fun B : Fin 2 → Fin 2 → ℝ => opNorm (d := 2) B) :=
      continuous_opNorm_two
    exact h2.measurable.comp h1
  have hinv : ∀ l, Measurable fun x => (G x)⁻¹ l i := by
    intro l
    have e : (fun x => (G x)⁻¹ l i) = fun x =>
        (G x 0 0 * G x 1 1 - G x 0 1 * G x 1 0)⁻¹ *
          (!![G x 1 1, -G x 0 1; -G x 1 0, G x 0 0] : Mat 2) l i := by
      funext x
      rw [Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      rfl
    rw [e]
    have hadj : Measurable fun x =>
        (!![G x 1 1, -G x 0 1; -G x 1 0, G x 0 0] : Mat 2) l i := by
      fin_cases l <;> fin_cases i
      · exact hG 1 1
      · exact (hG 0 1).neg
      · exact (hG 1 0).neg
      · exact hG 0 0
    exact ((((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))).inv).mul hadj
  set s : Set α := {x | opNorm (G x - 1) ≤ 1 / 2 ∧ opNorm (F x - S) ≤ 1} with hs
  have hset : MeasurableSet s := by
    refine (measurableSet_le (norm_meas _ fun j i => ?_) measurable_const).inter
      (measurableSet_le (norm_meas _ fun j i => ?_) measurable_const)
    · exact (hG j i).sub measurable_const
    · exact (hF j i).sub measurable_const
  classical
  have e : (fun x => ratioMat S (G x) (F x) j i) = s.piecewise
      (fun x => F x j 0 * (G x)⁻¹ 0 i + F x j 1 * (G x)⁻¹ 1 i) (fun _ => S j i) := by
    funext x
    unfold ratioMat
    by_cases h : x ∈ s
    · rw [Set.piecewise_eq_of_mem _ _ _ h, ite_eq_left (show _ ∧ _ from h), Matrix.mul_apply,
        Fin.sum_univ_two]
    · rw [Set.piecewise_eq_of_notMem _ _ _ h, ite_eq_right (show ¬(_ ∧ _) from h)]
  rw [e]
  exact Measurable.piecewise hset
    (((hF j 0).mul (hinv 0)).add ((hF j 1).mul (hinv 1))) measurable_const

end HDHC.Plane.P10
