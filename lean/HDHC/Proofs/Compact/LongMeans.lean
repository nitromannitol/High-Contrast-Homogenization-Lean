module

public import HDHC.Proofs.Compact.LowerLevelMeans.CorrectedTest
public import HDHC.Proofs.Compact.LowerLevelMeans.LevelBounds
public import HDHC.Proofs.Compact.Closing
public import HDHC.Proofs.Compact.MassLevel
public import HDHC.Proofs.Compact.EarlierDecay.Matrices
public import HDHC.Statements.Compact.LowerLevelMeans
public import HDHC.Statements.Compact.LowerLevelFields
public import HDHC.Statements.Compact.EarlierDecay
public import HDHC.Statements.Compact.LongMeans

/-!
# `LongMeans.Stmt`: gain at long lengths

The other targets used as hypotheses: `LowerLevelMeans`, `LowerLevelFields`, `EarlierDecay` and
`LevelDecay`; the last one only for the matrices of a level.

The means at the lower level `W` are bounded by the sample variance, and the sample variance by
the observations at the first dyadic time `t ≥ U max(S_U², r²)`, with `DEC(U S_U² U^{-δ/3}, a)`
for an `a` close to one.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

namespace CompactK12

variable {d n : ℕ}

/-- The first dyadic time beyond `Q`. -/
theorem exists_dyadicTime {T₀ Q : ℝ} (hT₀ : 0 < T₀) (hQ : T₀ ≤ Q) :
    ∃ j : ℕ, Q ≤ dyadicTime T₀ j ∧ dyadicTime T₀ j ≤ 2 * Q := by
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ((one_le_div hT₀).2 hQ) one_lt_two
  refine ⟨k + 1, ((div_lt_iff₀ hT₀).1 hk2).le, ?_⟩
  have h := (le_div_iff₀ hT₀).1 hk1
  rw [dyadicTime, pow_succ, mul_comm ((2 : ℝ) ^ k), mul_assoc]
  exact mul_le_mul_of_nonneg_left h zero_le_two

/-- `r² √U t / (r^d D) ≤ 2 U^{3/2} P² / D` for `t ≤ 2 U max(S², r²)` and `S ≤ P r`. -/
theorem sq_mul_time_div_le {U r t D S P : ℝ} {d : ℕ} (hd : 4 ≤ d) (hr : 1 ≤ r) (hD : 0 < D)
    (hU : 0 ≤ U) (hP : 1 ≤ P) (hS : 0 ≤ S) (hSr : S ≤ P * r) (ht : t ≤ 2 * (U * max S r ^ 2)) :
    r ^ 2 * (√U * t / (r ^ d * D)) ≤ 2 * (√U * U) * P ^ 2 / D := by
  have hr0 : 0 < r := by linarith
  have hmax : max S r ≤ P * r := max_le hSr (le_mul_of_one_le_left hr0.le hP)
  have h1 : t ≤ 2 * (U * (P * r) ^ 2) := ht.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hS.trans (le_max_left _ _)) hmax 2) hU)
    zero_le_two)
  have h2 : r ^ 4 ≤ r ^ d := pow_le_pow_right₀ hr hd
  rw [mul_div_assoc', div_le_div_iff₀ (mul_pos (pow_pos hr0 _) hD) hD]
  have h3 : r ^ 2 * (√U * t) ≤ 2 * (√U * U) * P ^ 2 * r ^ 4 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
      (sq_nonneg _)).trans_eq ?_
    ring
  have h4 : (0 : ℝ) ≤ 2 * (√U * U) * P ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _) hU)) (sq_nonneg _)
  calc r ^ 2 * (√U * t) * D ≤ 2 * (√U * U) * P ^ 2 * r ^ 4 * D :=
        mul_le_mul_of_nonneg_right h3 hD.le
    _ ≤ 2 * (√U * U) * P ^ 2 * r ^ d * D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h4) hD.le
    _ = 2 * (√U * U) * P ^ 2 * (r ^ d * D) := by ring

/-- `r² (T₀/t)^a ≤ S² U^{-aδ/3} ρ^{2-2a}` for `T₀ = U S² U^{-δ/3}`, `t ≥ U max(S², r²)` and
`ρ ≥ max(1, r/S)`. -/
theorem sq_mul_ratio_rpow_le {U S r t a δ ρ : ℝ} (hU : 1 ≤ U) (hS : 0 < S) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hρ : 1 ≤ ρ) (hrρ : r ≤ S * ρ) (ht : U * max S r ^ 2 ≤ t) :
    r ^ 2 * (U * S ^ 2 * U ^ (-(δ / 3)) / t) ^ a ≤
      S ^ 2 * U ^ (-(a * (δ / 3))) * ρ ^ (2 - 2 * a) := by
  have hU0 : 0 < U := by linarith
  have hρ0 : 0 < ρ := by linarith
  set μ : ℝ := max 1 (r / S) with hμ
  have hμ1 : 1 ≤ μ := le_max_left _ _
  have hμ0 : 0 < μ := by linarith
  have hμρ : μ ≤ ρ := max_le hρ ((div_le_iff₀ hS).2 (by linarith))
  have hrμ : r ≤ S * μ := by
    have := (div_le_iff₀ hS).1 (le_max_right 1 (r / S))
    linarith
  have hmax : S * μ ≤ max S r := by
    rw [hμ, mul_max_of_nonneg _ _ hS.le, mul_one, mul_div_cancel₀ _ hS.ne']
  have ht' : U * (S * μ) ^ 2 ≤ t := le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hS.le hμ0.le) hmax 2) hU0.le) ht
  have ht0 : 0 < t := lt_of_lt_of_le (mul_pos hU0 (pow_pos (mul_pos hS hμ0) 2)) ht'
  have h1 : U * S ^ 2 * U ^ (-(δ / 3)) / t ≤ U ^ (-(δ / 3)) * μ ^ (-(2 : ℝ)) := by
    rw [div_le_iff₀ ht0, Real.rpow_neg hμ0.le, Real.rpow_two]
    have h2 : U * S ^ 2 * U ^ (-(δ / 3)) =
        U ^ (-(δ / 3)) * (μ ^ 2)⁻¹ * (U * (S * μ) ^ 2) := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left ht' (mul_nonneg (Real.rpow_nonneg hU0.le _)
      (inv_nonneg.2 (sq_nonneg _)))
  have h3 := Real.rpow_le_rpow (div_nonneg (mul_nonneg (mul_nonneg hU0.le (sq_nonneg _))
    (Real.rpow_nonneg hU0.le _)) ht0.le) h1 ha
  rw [Real.mul_rpow (Real.rpow_nonneg hU0.le _) (Real.rpow_nonneg hμ0.le _),
    ← Real.rpow_mul hU0.le, ← Real.rpow_mul hμ0.le] at h3
  have h4 := mul_le_mul (pow_le_pow_left₀ hr hrμ 2) h3
    (Real.rpow_nonneg (div_nonneg (mul_nonneg (mul_nonneg hU0.le (sq_nonneg _))
      (Real.rpow_nonneg hU0.le _)) ht0.le) _) (sq_nonneg _)
  have e1 : -(δ / 3) * a = -(a * (δ / 3)) := by ring
  have e2 : μ ^ 2 * μ ^ (-2 * a) = μ ^ (2 - 2 * a) := by
    rw [← Real.rpow_two, ← Real.rpow_add hμ0]
    congr 1
    ring
  have e3 : (S * μ) ^ 2 * (U ^ (-(δ / 3) * a) * μ ^ (-2 * a)) =
      S ^ 2 * U ^ (-(a * (δ / 3))) * μ ^ (2 - 2 * a) := by
    rw [← e2, e1]
    ring
  refine h4.trans (e3.trans_le ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hμ0.le hμρ (by linarith))
    (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hU0.le _))

/-- The radius of a level from the bounds of `L_U` and `A_U`. -/
theorem radius_le_of_opNorm (hd : 1 ≤ d) {A : Mat d} {S C B : ℝ} (hC : 1 ≤ C)
    (hop : opNorm (S • A) ≤ B) (hA : ∀ a, vecNormSq a ≤ C * vecNormSq (A *ᵥ a)) :
    S ≤ C * B := by
  set v : Vec d := Pi.single ⟨0, by omega⟩ 1 with hv
  have hv1 : vecNormSq v = 1 := by
    simp [hv, vecNormSq, vecDot, Pi.single_apply]
  have h1 := K13.vecNormSq_mulVec_le (S • A) v
  have h3 : vecNormSq ((S • A) *ᵥ v) = S ^ 2 * vecNormSq (A *ᵥ v) := by
    rw [smul_mulVec]
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3, hv1, mul_one] at h1
  have h4 := hA v
  rw [hv1] at h4
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have h5 : S ^ 2 ≤ (C * opNorm (S • A)) ^ 2 := by
    have h6 : S ^ 2 ≤ C * (S ^ 2 * vecNormSq (A *ᵥ v)) :=
      (le_mul_of_one_le_right (sq_nonneg S) h4).trans_eq (by ring)
    refine h6.trans ((mul_le_mul_of_nonneg_left h1 hC0).trans ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hC two_ne_zero) (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' h5 (mul_nonneg hC0 (norm_nonneg _))).2.trans
    (mul_le_mul_of_nonneg_left hop hC0)

/-- The radii of the two levels and the range of `r`. -/
theorem radii_bounds {K U SF SW r C₂ Cb E β e η M : ℝ} (hK : 1 < K) (hU : 1 ≤ U)
    (hC₂ : 0 ≤ C₂) (hCb : 0 ≤ Cb) (hM : 0 ≤ M) (hβ0 : 0 ≤ β) (hβ : β ≤ 3) (_he : 0 ≤ e)
    (hη : 0 ≤ η) (hSF : 0 < SF) (hr : SW ≤ r) (hrM : r ≤ SW * (2 * K * U) ^ M)
    (hlow : (2 * K) ^ (-C₂) * (U ^ (-η)) ^ (β + e) ≤ SW / SF)
    (hup : SW / SF ≤ (2 * K) ^ C₂ * (U ^ (-η)) ^ β)
    (hSFup : SF ≤ (2 * K) ^ Cb * ((2 * K) ^ (C₂ + E) * U ^ (β + 1 / 2))) :
    SF ≤ (2 * K) ^ C₂ * U ^ (η * (β + e)) * r ∧
      r ≤ SF * ((2 * K) ^ (C₂ + M) * U ^ M) ∧
      SF ≤ (2 * K * U) ^ (M + 2 * C₂ + Cb + |E| + 4) ∧
      r ≤ (2 * K * U) ^ (M + 2 * C₂ + Cb + |E| + 4) := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have h2KU1 : (1 : ℝ) ≤ 2 * K * U := one_le_mul_of_one_le_of_one_le h2K hU
  have h2KU0 : (0 : ℝ) < 2 * K * U := by linarith
  have hrp : ∀ x : ℝ, 0 < (2 * K) ^ x := fun x => Real.rpow_pos_of_pos h2K0 _
  have hUp : ∀ x : ℝ, 0 < U ^ x := fun x => Real.rpow_pos_of_pos hU0 _
  have hE := abs_nonneg E
  have hSWF : SW ≤ (2 * K) ^ C₂ * SF := by
    have h := hup
    rw [div_le_iff₀ hSF] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hrp _).le ?_) hSF.le)
    exact Real.rpow_le_one (hUp _).le
      (Real.rpow_le_one_of_one_le_of_nonpos hU (by linarith)) hβ0
  have hSFW : SF ≤ (2 * K) ^ C₂ * U ^ (η * (β + e)) * SW := by
    have h := hlow
    rw [le_div_iff₀ hSF, ← Real.rpow_mul hU0.le] at h
    have e1 : (2 * K) ^ C₂ * U ^ (η * (β + e)) *
        ((2 * K) ^ (-C₂) * U ^ (-η * (β + e))) = 1 := by
      have e2 : (2 * K) ^ C₂ * (2 * K) ^ (-C₂) = 1 := by
        rw [← Real.rpow_add h2K0, add_neg_cancel, Real.rpow_zero]
      have e3 : U ^ (η * (β + e)) * U ^ (-η * (β + e)) = 1 := by
        rw [← Real.rpow_add hU0, neg_mul, add_neg_cancel, Real.rpow_zero]
      rw [mul_mul_mul_comm, e2, e3, one_mul]
    have h' := mul_le_mul_of_nonneg_left h (mul_nonneg (hrp C₂).le (hUp (η * (β + e))).le)
    rwa [← mul_assoc, e1, one_mul] at h'
  have hSFB : SF ≤ (2 * K) ^ (C₂ + |E| + Cb) * U ^ (β + 1 / 2) := by
    refine hSFup.trans ?_
    rw [← mul_assoc, ← Real.rpow_add h2K0]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K ?_) (hUp _).le
    linarith [le_abs_self E]
  have hSFM : SF ≤ (2 * K * U) ^ (M + 2 * C₂ + Cb + |E| + 4) := by
    refine hSFB.trans ?_
    rw [Real.mul_rpow h2K0.le hU0.le]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K (by linarith))
      (Real.rpow_le_rpow_of_exponent_le hU (by linarith)) (hUp _).le (hrp _).le
  refine ⟨hSFW.trans (mul_le_mul_of_nonneg_left hr (mul_nonneg (hrp _).le (hUp _).le)), ?_,
    hSFM, ?_⟩
  · refine hrM.trans ((mul_le_mul_of_nonneg_right hSWF (Real.rpow_nonneg h2KU0.le _)).trans_eq
      ?_)
    rw [Real.mul_rpow h2K0.le hU0.le, Real.rpow_add h2K0]
    ring
  · have h1 : SW ≤ (2 * K * U) ^ (2 * C₂ + |E| + Cb + (β + 1 / 2)) := by
      refine hSWF.trans ((mul_le_mul_of_nonneg_left hSFB (hrp _).le).trans ?_)
      rw [← mul_assoc, ← Real.rpow_add h2K0, Real.mul_rpow h2K0.le hU0.le]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K (by linarith))
        (Real.rpow_le_rpow_of_exponent_le hU (by linarith)) (hUp _).le (hrp _).le
    refine hrM.trans ((mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h2KU0.le _)).trans ?_)
    rw [← Real.rpow_add h2KU0]
    exact Real.rpow_le_rpow_of_exponent_le h2KU1 (by linarith)

/-- The determinant at the lower level against the radius of the level. -/
theorem rpow_le_radius_mul_det (hd : 1 ≤ d) {M N : Mat d} (hM : M.PosDef) (hN : N.PosDef)
    {K U η β SF C₂ Cb : ℝ} (hK : 1 ≤ K) (hU : 0 < U) (hCb : 0 ≤ Cb)
    (hlow : ∀ a, (2 * K) ^ (-Cb) * vecNormSq a ≤ a ⬝ᵥ (N *ᵥ a))
    (hτ : opNorm ((psdSqrt N)⁻¹ * psdSqrt M) ≤ (2 * K) ^ C₂ * √(U / U ^ (1 - η)))
    (hS : U ^ (2 * β + 1 / 2) ≤ SF ^ 2 * √(opNorm M)) :
    U ^ (2 * β + 1 / 2) ≤
      (2 * K) ^ (C₂ + Cb * d) * U ^ (η / 2) * SF ^ 2 * (psdSqrt N).det := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hrp : ∀ x : ℝ, 0 < (2 * K) ^ x := fun x => Real.rpow_pos_of_pos h2K0 _
  have hUp : ∀ x : ℝ, 0 < U ^ x := fun x => Real.rpow_pos_of_pos hU _
  have h1 := K13.det_psdSqrt_lower hd hM hN hK hU hlow hτ
  have hdet0 := (psdSqrt_posSemidef N).det_nonneg
  set DW : ℝ := (psdSqrt N).det
  set cD : ℝ := C₂ + Cb * ((d - 1 : ℕ) : ℝ) / 2 with hcD
  have hcD' : cD ≤ C₂ + Cb * d := by
    have h3 : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
    have h4 := mul_le_mul_of_nonneg_left h3 hCb
    have h5 := mul_nonneg hCb (Nat.cast_nonneg (α := ℝ) (d - 1))
    rw [hcD]
    linarith
  have h6 : √(opNorm M) ≤ (2 * K) ^ cD * U ^ (η / 2) * DW := by
    have e1 : (2 * K) ^ cD * (2 * K) ^ (-cD) = 1 := by
      rw [← Real.rpow_add h2K0, add_neg_cancel, Real.rpow_zero]
    have e2 : U ^ (η / 2) * U ^ (-(η / 2)) = 1 := by
      rw [← Real.rpow_add hU, add_neg_cancel, Real.rpow_zero]
    have h7 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hrp cD).le (hUp (η / 2)).le)
    have e3 : (2 * K) ^ cD * U ^ (η / 2) *
        ((2 * K) ^ (-cD) * U ^ (-(η / 2)) * √(opNorm M)) = √(opNorm M) := by
      linear_combination (U ^ (η / 2) * U ^ (-(η / 2)) * √(opNorm M)) * e1 +
        √(opNorm M) * e2
    rwa [e3] at h7
  refine hS.trans ((mul_le_mul_of_nonneg_left h6 (sq_nonneg _)).trans ?_)
  have h8 : (2 * K) ^ cD ≤ (2 * K) ^ (C₂ + Cb * d) :=
    Real.rpow_le_rpow_of_exponent_le h2K hcD'
  have e4 : SF ^ 2 * ((2 * K) ^ cD * U ^ (η / 2) * DW) =
      (2 * K) ^ cD * (U ^ (η / 2) * SF ^ 2 * DW) := by ring
  have e5 : (2 * K) ^ (C₂ + Cb * d) * U ^ (η / 2) * SF ^ 2 * DW =
      (2 * K) ^ (C₂ + Cb * d) * (U ^ (η / 2) * SF ^ 2 * DW) := by ring
  rw [e4, e5]
  exact mul_le_mul_of_nonneg_right h8 (mul_nonneg (mul_nonneg (hUp _).le (sq_nonneg _)) hdet0)

/-- The first term of the sample variance. -/
theorem first_term_le {d : ℕ} (hd : 4 ≤ d) {K U r t DW SF C₂ Cb β e η δ : ℝ} (hK : 1 < K)
    (hU : 1 ≤ U) (hr : 1 ≤ r) (hDW : 0 < DW) (hSF : 0 ≤ SF) (hC₂ : 0 ≤ C₂) (_hβ0 : 0 ≤ β)
    (hβ : β ≤ 3) (he : 0 ≤ e) (he1 : e ≤ 1 / 2) (hη : 0 ≤ η) (hηδ : η ≤ δ / 1000)
    (hδβ : δ ≤ (2 * β - 1) / 20) (hSr : SF ≤ (2 * K) ^ C₂ * U ^ (η * (β + e)) * r)
    (ht : t ≤ 2 * (U * max SF r ^ 2))
    (hdet : U ^ (2 * β + 1 / 2) ≤ (2 * K) ^ (C₂ + Cb * d) * U ^ (η / 2) * SF ^ 2 * DW) :
    r ^ 2 * (√U * t / (r ^ d * DW)) ≤
      2 * ((2 * K) ^ (3 * C₂ + Cb * d) * U ^ (-(δ / 4)) * SF ^ 2) := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have hrp : ∀ x : ℝ, 0 < (2 * K) ^ x := fun x => Real.rpow_pos_of_pos h2K0 _
  have hUp : ∀ x : ℝ, 0 < U ^ x := fun x => Real.rpow_pos_of_pos hU0 _
  have hP1 : 1 ≤ (2 * K) ^ C₂ * U ^ (η * (β + e)) := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow h2K hC₂) (Real.one_le_rpow hU (mul_nonneg hη (by linarith)))
  refine (sq_mul_time_div_le hd hr hDW hU0.le hP1 hSF hSr ht).trans ?_
  rw [div_le_iff₀ hDW]
  have e2 : √U * U = U ^ (1 - 2 * β) * U ^ (2 * β + 1 / 2) := by
    rw [← Real.rpow_add hU0, show 1 - 2 * β + (2 * β + 1 / 2) = 1 / 2 + (1 : ℝ) by ring,
      Real.rpow_add hU0, Real.rpow_one, Real.sqrt_eq_rpow]
  have h3 : √U * U * ((2 * K) ^ C₂ * U ^ (η * (β + e))) ^ 2 ≤
      (2 * K) ^ (3 * C₂ + Cb * d) * U ^ (-(δ / 4)) * SF ^ 2 * DW := by
    have e3 : ((2 * K) ^ C₂ * U ^ (η * (β + e))) ^ 2 =
        (2 * K) ^ (2 * C₂) * U ^ (2 * η * (β + e)) := by
      rw [mul_pow, ← Real.rpow_mul_natCast h2K0.le, ← Real.rpow_mul_natCast hU0.le]
      congr 2
      · push_cast
        ring
      · push_cast
        ring
    have e4 : (2 * K) ^ (3 * C₂ + Cb * d) = (2 * K) ^ (C₂ + Cb * d) * (2 * K) ^ (2 * C₂) := by
      rw [← Real.rpow_add h2K0]
      congr 1
      ring
    have h4 : U ^ (1 - 2 * β) * U ^ (η / 2) * U ^ (2 * η * (β + e)) ≤ U ^ (-(δ / 4)) := by
      rw [← Real.rpow_add hU0, ← Real.rpow_add hU0]
      refine Real.rpow_le_rpow_of_exponent_le hU ?_
      have h5 : η * (β + e) ≤ η * (7 / 2) := mul_le_mul_of_nonneg_left (by linarith) hη
      linarith
    rw [e2, e3, e4]
    calc U ^ (1 - 2 * β) * U ^ (2 * β + 1 / 2) * ((2 * K) ^ (2 * C₂) * U ^ (2 * η * (β + e)))
        ≤ U ^ (1 - 2 * β) * ((2 * K) ^ (C₂ + Cb * d) * U ^ (η / 2) * SF ^ 2 * DW) *
          ((2 * K) ^ (2 * C₂) * U ^ (2 * η * (β + e))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdet (hUp _).le)
            (mul_nonneg (hrp _).le (hUp _).le)
      _ = (2 * K) ^ (C₂ + Cb * d) * (2 * K) ^ (2 * C₂) *
          (U ^ (1 - 2 * β) * U ^ (η / 2) * U ^ (2 * η * (β + e))) * SF ^ 2 * DW := by ring
      _ ≤ (2 * K) ^ (C₂ + Cb * d) * (2 * K) ^ (2 * C₂) * U ^ (-(δ / 4)) * SF ^ 2 * DW :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h4 (mul_nonneg (hrp _).le (hrp _).le))
            (sq_nonneg _)) hDW.le
  have e6 : ∀ x y : ℝ, 2 * (√U * U) * x = 2 * (√U * U * x) ∧ 2 * y * DW = 2 * (y * DW) :=
    fun x y => ⟨by ring, by ring⟩
  rw [(e6 _ 0).1, (e6 0 _).2]
  exact mul_le_mul_of_nonneg_left h3 zero_le_two

/-- The remainder of the sample variance, for `a = 1 - ε`. -/
theorem second_term_le {K U r t SF C₂ M ε δ : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hr : 0 ≤ r)
    (hSF : 0 < SF) (hC₂ : 0 ≤ C₂) (hM : 0 ≤ M) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε : ε * (δ / 3 + 2 * M) = δ / 12)
    (hrρ : r ≤ SF * ((2 * K) ^ (C₂ + M) * U ^ M)) (ht : U * max SF r ^ 2 ≤ t) :
    r ^ 2 * (U * SF ^ 2 * U ^ (-(δ / 3)) / t) ^ (1 - ε) ≤
      (2 * K) ^ (2 * C₂ + 2 * M) * U ^ (-(δ / 4)) * SF ^ 2 := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have hrp : ∀ x : ℝ, 0 < (2 * K) ^ x := fun x => Real.rpow_pos_of_pos h2K0 _
  have hUp : ∀ x : ℝ, 0 < U ^ x := fun x => Real.rpow_pos_of_pos hU0 _
  have hρ1 : 1 ≤ (2 * K) ^ (C₂ + M) * U ^ M := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow h2K (by linarith)) (Real.one_le_rpow hU hM)
  refine (sq_mul_ratio_rpow_le hU hSF hr (by linarith) (by linarith) hρ1 hrρ ht).trans ?_
  have e1 : 2 - 2 * (1 - ε) = 2 * ε := by ring
  have e2 : ((2 * K) ^ (C₂ + M) * U ^ M) ^ (2 * ε) =
      (2 * K) ^ ((C₂ + M) * (2 * ε)) * U ^ (M * (2 * ε)) := by
    rw [Real.mul_rpow (hrp _).le (hUp _).le, ← Real.rpow_mul h2K0.le, ← Real.rpow_mul hU0.le]
  have h1 : (2 * K) ^ ((C₂ + M) * (2 * ε)) ≤ (2 * K) ^ (2 * C₂ + 2 * M) := by
    refine Real.rpow_le_rpow_of_exponent_le h2K ?_
    have := mul_le_mul_of_nonneg_left (by linarith : 2 * ε ≤ 2) (by linarith : 0 ≤ C₂ + M)
    linarith
  have h3 : U ^ (-((1 - ε) * (δ / 3))) * U ^ (M * (2 * ε)) = U ^ (-(δ / 4)) := by
    rw [← Real.rpow_add hU0]
    congr 1
    linear_combination hε
  rw [e1, e2]
  calc SF ^ 2 * U ^ (-((1 - ε) * (δ / 3))) *
        ((2 * K) ^ ((C₂ + M) * (2 * ε)) * U ^ (M * (2 * ε)))
      = (2 * K) ^ ((C₂ + M) * (2 * ε)) *
          (U ^ (-((1 - ε) * (δ / 3))) * U ^ (M * (2 * ε))) * SF ^ 2 := by ring
    _ ≤ (2 * K) ^ (2 * C₂ + 2 * M) * U ^ (-(δ / 4)) * SF ^ 2 := by
        rw [h3]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (hUp _).le)
          (sq_nonneg _)

/-- The two terms together. -/
theorem two_terms_le {K X C₂ Cbd M Cn : ℝ} (hK : 1 < K) (hX : 0 ≤ X) (hC₂ : 0 ≤ C₂)
    (hCbd : 0 ≤ Cbd) (hM : 0 ≤ M) (hCn : Cn = 5 * C₂ + Cbd + 2 * M + 3) :
    2 * ((2 * K) ^ (3 * C₂ + Cbd) * X) + (2 * K) ^ (2 * C₂ + 2 * M) * X ≤ (2 * K) ^ Cn * X := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h1 : (2 * K) ^ (3 * C₂ + Cbd) ≤ (2 * K) ^ (Cn - 2) :=
    Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
  have h3 : (2 * K) ^ (2 * C₂ + 2 * M) ≤ (2 * K) ^ (Cn - 2) :=
    Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
  have h4 : 3 * (2 * K) ^ (Cn - 2) ≤ (2 * K) ^ Cn := by
    have e1 : (2 * K) ^ Cn = (2 * K) ^ (Cn - 2) * (2 * K) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add h2K0, sub_add_cancel]
    rw [e1, mul_comm 3]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h2K0.le _)
    have := pow_le_pow_left₀ zero_le_two (by linarith : (2 : ℝ) ≤ 2 * K) 2
    linarith
  have e : 2 * ((2 * K) ^ (3 * C₂ + Cbd) * X) + (2 * K) ^ (2 * C₂ + 2 * M) * X =
      (2 * (2 * K) ^ (3 * C₂ + Cbd) + (2 * K) ^ (2 * C₂ + 2 * M)) * X := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) hX

/-- The bound of the sample variance and the loss of the means are at most `(2K)^C D²`. -/
theorem total_le {K U r q W SF Cm C18 Cn Ct β δ δ' η : ℝ} (hK : 1 < K) (hU : 1 ≤ U)
    (hq : 0 ≤ q) (hC18 : 0 ≤ C18) (hCn : 0 ≤ Cn) (hCm : 0 ≤ Cm) (hδ : 0 ≤ δ)
    (hδ' : δ' = δ / 40) (hη : 0 ≤ η) (hδβ : δ ≤ (2 * β - 1) / 20)
    (hW : W = U ^ (1 - η)) (hS : U ^ β ≤ SF)
    (hqb : r ^ 2 * q ≤ (2 * K) ^ Cn * U ^ (-(δ / 4)) * SF ^ 2)
    (hCt : Ct = max Cm 1 + 1 + C18 + Cn + Cm + 1) :
    Cm * (r ^ 2 * ((2 * K) ^ C18 * U ^ δ' * q)) + (2 * K) ^ Cm * U ^ δ' * W ≤
      (2 * K) ^ Ct * (U ^ (-(δ / 5)) * SF ^ 2) := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have hrp : ∀ x : ℝ, 0 < (2 * K) ^ x := fun x => Real.rpow_pos_of_pos h2K0 _
  have hUp : ∀ x : ℝ, 0 < U ^ x := fun x => Real.rpow_pos_of_pos hU0 _
  have hY0 : 0 ≤ U ^ (-(δ / 5)) * SF ^ 2 := mul_nonneg (hUp _).le (sq_nonneg _)
  have h1 : Cm * (r ^ 2 * ((2 * K) ^ C18 * U ^ δ' * q)) ≤
      (2 * K) ^ (max Cm 1 + 1 + C18 + Cn) * (U ^ (-(δ / 5)) * SF ^ 2) := by
    have h3 : Cm ≤ (2 * K) ^ (max Cm 1 + 1) :=
      (le_max_left _ _).trans ((self_le_two_mul_rpow hK (le_max_right Cm 1)).trans
        (Real.rpow_le_rpow_of_exponent_le h2K (le_add_of_nonneg_right zero_le_one)))
    have h4 : U ^ δ' * U ^ (-(δ / 4)) ≤ U ^ (-(δ / 5)) := by
      rw [← Real.rpow_add hU0]
      exact Real.rpow_le_rpow_of_exponent_le hU (by rw [hδ']; linarith)
    have h5 : r ^ 2 * ((2 * K) ^ C18 * U ^ δ' * q) ≤
        (2 * K) ^ (C18 + Cn) * (U ^ (-(δ / 5)) * SF ^ 2) := by
      have e1 : r ^ 2 * ((2 * K) ^ C18 * U ^ δ' * q) =
          (2 * K) ^ C18 * U ^ δ' * (r ^ 2 * q) := by ring
      rw [e1]
      refine (mul_le_mul_of_nonneg_left hqb (mul_nonneg (hrp _).le (hUp _).le)).trans ?_
      have e2 : (2 * K) ^ C18 * U ^ δ' * ((2 * K) ^ Cn * U ^ (-(δ / 4)) * SF ^ 2) =
          (2 * K) ^ C18 * (2 * K) ^ Cn * ((U ^ δ' * U ^ (-(δ / 4))) * SF ^ 2) := by ring
      rw [e2, Real.rpow_add h2K0 C18 Cn]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (sq_nonneg _))
        (mul_nonneg (hrp _).le (hrp _).le)
    have h6 : 0 ≤ r ^ 2 * ((2 * K) ^ C18 * U ^ δ' * q) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (hrp _).le (hUp _).le) hq)
    refine (mul_le_mul h3 h5 h6 (hrp _).le).trans_eq ?_
    rw [← mul_assoc, ← Real.rpow_add h2K0]
    congr 2
    ring
  have h2 : (2 * K) ^ Cm * U ^ δ' * W ≤ (2 * K) ^ Cm * (U ^ (-(δ / 5)) * SF ^ 2) := by
    rw [mul_assoc, hW]
    refine mul_le_mul_of_nonneg_left ?_ (hrp _).le
    have h3 : U ^ (2 * β) ≤ SF ^ 2 := by
      have h := pow_le_pow_left₀ (hUp _).le hS 2
      rw [← Real.rpow_mul_natCast hU0.le] at h
      refine le_of_eq_of_le (congrArg _ ?_) h
      push_cast
      ring
    rw [← Real.rpow_add hU0]
    refine (Real.rpow_le_rpow_of_exponent_le hU
      (show δ' + (1 - η) ≤ -(δ / 5) + 2 * β by rw [hδ']; linarith)).trans ?_
    rw [Real.rpow_add hU0]
    exact mul_le_mul_of_nonneg_left h3 (hUp _).le
  refine (add_le_add h1 h2).trans ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hY0
  set x : ℝ := max (max Cm 1 + 1 + C18 + Cn) Cm with hx
  have h7 : (2 * K) ^ (max Cm 1 + 1 + C18 + Cn) ≤ (2 * K) ^ x :=
    Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)
  have h8 : (2 * K) ^ Cm ≤ (2 * K) ^ x :=
    Real.rpow_le_rpow_of_exponent_le h2K (le_max_right _ _)
  have h9 : x + 1 ≤ Ct := by
    have h10 := le_max_right Cm 1
    have h11 : x ≤ max Cm 1 + 1 + C18 + Cn + Cm := max_le (by linarith) (by linarith)
    rw [hCt]
    linarith
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h2K h9)
  rw [Real.rpow_add h2K0 x 1, Real.rpow_one]
  have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ 2 * K) (hrp x).le
  linarith

/-- From the two targets of C18 to the two bounds of C19a. -/
theorem means_of_bounds {K U r q W Cm C18 Ct δ' D : ℝ} {R X Y : ℝ≥0∞} (hK : 1 < K) (hU : 0 < U)
    (hW : 0 < W) (hr : 0 < r) (hq : 0 ≤ q) (hCm : 0 ≤ Cm)
    (hR : R ≤ lossFactor K U C18 δ' * ENNReal.ofReal q)
    (hmn : ENNReal.ofReal U⁻¹ * X + ENNReal.ofReal (W / U) * Y ≤
      ENNReal.ofReal Cm * R + lossFactor K U Cm δ' * ENNReal.ofReal (W / r ^ 2))
    (hreal : Cm * (r ^ 2 * ((2 * K) ^ C18 * U ^ δ' * q)) + (2 * K) ^ Cm * U ^ δ' * W ≤
      (2 * K) ^ Ct * D ^ 2) :
    ENNReal.ofReal (r ^ 2) * X ≤ ENNReal.ofReal ((2 * K) ^ Ct * (U * D ^ 2)) ∧
      ENNReal.ofReal (r ^ 2) * Y ≤ ENNReal.ofReal ((2 * K) ^ Ct * (U / W * D ^ 2)) := by
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hl : ∀ x : ℝ, 0 ≤ (2 * K) ^ x * U ^ δ' := fun x =>
    mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU.le _)
  set Z : ℝ≥0∞ := ENNReal.ofReal ((2 * K) ^ Ct * D ^ 2) with hZ
  have hsum : ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal Cm * R +
      lossFactor K U Cm δ' * ENNReal.ofReal (W / r ^ 2)) ≤ Z := by
    have h1 : ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal Cm * R) ≤
        ENNReal.ofReal (Cm * (r ^ 2 * ((2 * K) ^ C18 * U ^ δ' * q))) := by
      refine (mul_le_mul_right (mul_le_mul_right hR _) _).trans_eq ?_
      rw [lossFactor, ← ENNReal.ofReal_mul (hl _), ← ENNReal.ofReal_mul hCm,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      ring
    have h3 : ENNReal.ofReal (r ^ 2) * (lossFactor K U Cm δ' * ENNReal.ofReal (W / r ^ 2)) =
        ENNReal.ofReal ((2 * K) ^ Cm * U ^ δ' * W) := by
      rw [lossFactor, ← ENNReal.ofReal_mul (hl _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      have : r ≠ 0 := hr.ne'
      field_simp
    rw [mul_add, h3]
    refine (add_le_add h1 le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hCm (mul_nonneg (sq_nonneg _)
      (mul_nonneg (hl _) hq))) (mul_nonneg (hl _) hW.le)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hmain := (mul_le_mul_right hmn (ENNReal.ofReal (r ^ 2))).trans hsum
  rw [mul_add] at hmain
  have hfin : ∀ (κ κ' : ℝ) (X : ℝ≥0∞), 0 ≤ κ → κ * κ' = 1 →
      ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal κ' * X) ≤ Z →
      ENNReal.ofReal (r ^ 2) * X ≤ ENNReal.ofReal ((2 * K) ^ Ct * (κ * D ^ 2)) := by
    intro κ κ' X hκ h1 h
    have e1 : ENNReal.ofReal (r ^ 2) * X =
        ENNReal.ofReal κ * (ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal κ' * X)) := by
      have e2 : ENNReal.ofReal κ * ENNReal.ofReal κ' = 1 := by
        rw [← ENNReal.ofReal_mul hκ, h1, ENNReal.ofReal_one]
      calc ENNReal.ofReal (r ^ 2) * X
          = ENNReal.ofReal κ * ENNReal.ofReal κ' * (ENNReal.ofReal (r ^ 2) * X) := by
            rw [e2, one_mul]
        _ = _ := by ring
    have e3 : (2 * K) ^ Ct * (κ * D ^ 2) = κ * ((2 * K) ^ Ct * D ^ 2) := by ring
    rw [e1, e3, ENNReal.ofReal_mul hκ]
    exact mul_le_mul_right h _
  exact ⟨hfin U U⁻¹ _ hU.le (mul_inv_cancel₀ hU.ne') (le_self_add.trans hmain),
    hfin (U / W) (W / U) _ (div_nonneg hU.le hW.le) (by field_simp) (le_add_self.trans hmain)⟩

end CompactK12

open CompactK12 in
theorem LongMeans.proof_of (hmeans : LowerLevelMeans.Stmt) (hfields : LowerLevelFields.Stmt)
    (hearly : EarlierDecay.Stmt) (hdec : LevelDecay.Stmt) : LongMeans.Stmt := by
  intro d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hs hβ hm hC δ η hη hηδ ρ hρ c E M hc hE hM
  have hd1 : 1 ≤ d := by omega
  have hd3 : 3 ≤ d := by omega
  have hβ1 := hs.half_lt
  have hβ0 : 0 ≤ β := by linarith
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 40 := min_le_left _ _
  have hδβ : δ ≤ (2 * β - 1) / 20 := min_le_right _ _
  have he0 : 0 ≤ e := le_trans (by norm_num) hs.quarter_le
  have he1 := hs.le_half
  obtain ⟨C₂, hC₂, htwo⟩ := hE₀.two_levels e c 1 hs.quarter_le hs.le_half hc
  obtain ⟨Cb, hCb, hbounds⟩ := exists_level_bounds hdec d 𝔟 c hd3 hc
  have hCbd : 0 ≤ Cb * d := mul_nonneg hCb (Nat.cast_nonneg d)
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = M + 2 * C₂ + Cb + |E| + 4 := ⟨_, rfl⟩
  have hM'0 : 0 ≤ M' := by
    rw [hM']
    positivity
  -- the exponent of `DEC`
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = δ / 12 / (δ / 3 + 2 * M) := ⟨_, rfl⟩
  have hden : 0 < δ / 3 + 2 * M := by linarith
  have hε0 : 0 < ε := by
    rw [hε]
    exact div_pos (by linarith) hden
  have hε1 : ε < 1 := by
    rw [hε, div_lt_one hden]
    linarith
  have hεeq : ε * (δ / 3 + 2 * M) = δ / 12 := by
    rw [hε, div_mul_cancel₀ _ hden.ne']
  have ha0 : 0 < 1 - ε := by linarith
  have ha1 : 1 - ε < 1 := by linarith
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ, δ' = δ / 40 := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := by
    rw [hδ']
    linarith
  obtain ⟨s, hmass⟩ := isMassLevel_of LevelEnvironment.proof d 𝔟 c hd1 hc
  obtain ⟨C₀, δ₁, cw, hδ₁, -, hearly'⟩ :=
    hearly d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hs hβ hm hC c E hc hE s (1 - ε) ha0 ha1
  obtain ⟨C18, hC18, h18⟩ := hfields d 𝔟 E₀ β e m₀ hd3 h𝔟 hE₀ hs hm hC c E hc hE s 1 0
    (2 * M' + 2) δ' le_rfl (by linarith) hδ'0 (1 - ε) C₀ δ₁ cw ha0 hδ₁
  obtain ⟨Cm, hCm, hmean⟩ :=
    hmeans d 𝔟 E₀ β e m₀ hd3 h𝔟 hE₀ hs hm hC c E hc hE ρ hρ 1 M' δ' hM'0 hδ'0
  obtain ⟨Cn, hCn⟩ : ∃ Cn : ℝ, Cn = 5 * C₂ + Cb * d + 2 * M + 3 := ⟨_, rfl⟩
  obtain ⟨Ct, hCt⟩ : ∃ Ct : ℝ, Ct = max Cm 1 + 1 + C18 + Cn + Cm + 1 := ⟨_, rfl⟩
  have hCn0 : 0 ≤ Cn := by
    rw [hCn]
    linarith
  have hCt0 : 0 ≤ Ct := by
    rw [hCt]
    have := le_max_right Cm 1
    linarith
  refine ⟨Ct, hCt0, fun n S _ _ V K hn hK hV F W hF hW hred hWU b u₁ u₂ hb hu r χ y hr hrM
    hχ => ?_⟩
  intro D
  have hchain : IsChainBelow V 𝔟.compare c 1 F W := ⟨W, hW, hred, rfl⟩
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2KU1 : (1 : ℝ) ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K hU1
  have h2KU0 : (0 : ℝ) < 2 * K * F.U := by linarith
  have hWU1 := hW.one_le
  have hW0 : 0 < W.U := by linarith
  obtain ⟨hSW1, hr0, -, -, -⟩ := posDef_and_radius hd1 hE₀ hs hc hE hn hK hV hW hr
  have hr1 : 1 ≤ r := hSW1.trans hr
  obtain ⟨hSFU, -, hdetS⟩ := hE₀.one_level β e c E hs hc hE n S V K hn hK hV F hF
  have hSF1 : 1 ≤ F.radius β e E K := le_trans (Real.one_le_rpow hU1 hβ0) hSFU
  have hSF0 : 0 < F.radius β e E K := by linarith
  have h2 := htwo β E hs hE n S V K hn hK hV F W hF hchain
  have hUW : W.U / F.U = F.U ^ (-η) := by
    rw [hWU, ← Real.rpow_sub_one hU0.ne']
    congr 1
    ring
  have hSFup : F.radius β e E K ≤
      (2 * K) ^ Cb * ((2 * K) ^ (C₂ + E) * F.U ^ (β + 1 / 2)) :=
    radius_le_of_opNorm hd1 (Real.one_le_rpow h2K hCb) h2.2.2.2.2.2
      (hbounds n S V K hn hK hV F hF).1
  have hlow := h2.1
  have hup := h2.2.1
  rw [hUW] at hlow hup
  obtain ⟨hSFr, hrρ, hSFM, hrM'⟩ := radii_bounds (E := E) hK hU1 hC₂ hCb hM hβ0 hβ he0 hη.le
    hSF0 hr hrM hlow hup hSFup
  rw [← hM'] at hSFM hrM'
  -- the time
  have hT₀1 : 1 ≤ F.U * F.radius β e E K ^ 2 * F.U ^ (-(δ / 3)) := by
    have h1 : 1 ≤ F.U * F.U ^ (-(δ / 3)) := by
      nth_rewrite 1 [← Real.rpow_one F.U]
      rw [← Real.rpow_add hU0]
      exact Real.one_le_rpow hU1 (by linarith)
    rw [mul_right_comm]
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hSF1)
  have hmax1 : 1 ≤ max (F.radius β e E K) r := hSF1.trans (le_max_left _ _)
  have hT₀Q : F.U * F.radius β e E K ^ 2 * F.U ^ (-(δ / 3)) ≤
      F.U * max (F.radius β e E K) r ^ 2 := by
    refine (mul_le_of_le_one_right (mul_nonneg hU0.le (sq_nonneg _))
      (Real.rpow_le_one_of_one_le_of_nonpos hU1 (by linarith))).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSF0.le (le_max_left _ _) 2) hU0.le
  obtain ⟨j, hj1, hj2⟩ := exists_dyadicTime (by linarith) hT₀Q
  obtain ⟨t, ht⟩ : ∃ t, t = dyadicTime (F.U * F.radius β e E K ^ 2 * F.U ^ (-(δ / 3))) j :=
    ⟨_, rfl⟩
  rw [← ht] at hj1 hj2
  have hUt : F.U ≤ t :=
    le_trans (le_mul_of_one_le_right hU0.le (one_le_pow₀ hmax1)) hj1
  have htM : t ≤ (2 * K * F.U) ^ (2 * M' + 2) := by
    have h1 : max (F.radius β e E K) r ^ 2 ≤ (2 * K * F.U) ^ (2 * M') := by
      refine (pow_le_pow_left₀ (by linarith) (max_le hSFM hrM') 2).trans_eq ?_
      rw [← Real.rpow_mul_natCast h2KU0.le]
      congr 1
      push_cast
      ring
    have h3 : 2 * F.U ≤ 2 * K * F.U := mul_le_mul_of_nonneg_right (by linarith) hU0.le
    have h4 : 2 * (F.U * max (F.radius β e E K) r ^ 2) ≤ (2 * K * F.U) ^ (2 * M' + 1) := by
      rw [Real.rpow_add h2KU0, Real.rpow_one, mul_comm ((2 * K * F.U) ^ (2 * M')), ← mul_assoc]
      exact mul_le_mul h3 h1 (sq_nonneg _) h2KU0.le
    exact hj2.trans (h4.trans (Real.rpow_le_rpow_of_exponent_le h2KU1 (by linarith)))
  have hlate : F.U ≤ t ∧ t ≤ (2 * K * F.U) ^ (2 * M' + 2) ∧
      (2 * K) ^ (-(0 : ℝ)) * (F.U * max (F.radius β e E K) r ^ 2) ≤ t := by
    refine ⟨hUt, htM, ?_⟩
    rw [neg_zero, Real.rpow_zero, one_mul]
    exact hj1
  -- the two targets of C18
  obtain ⟨m, κ₀, hml⟩ := hmass n S V K hn hK hV F hF
  have hrM18 : r ≤ (2 * K * F.U) ^ (2 * M' + 2) :=
    hrM'.trans (Real.rpow_le_rpow_of_exponent_le h2KU1 (by linarith))
  have h18' := ((h18 n S V K hn hK F W m κ₀ hml hW hchain r χ y hr hrM18 hχ).2 _ hT₀1
    (hearly' n S V K hn hK F m κ₀ hml)).2 b u₁ u₂ hb hu j
  dsimp only at h18'
  rw [← ht] at h18'
  have hR := h18' hlate
  have hmn := (hmean n S V K hn hK hV F W hF hW hchain b u₁ u₂ hb hu r χ y hr hrM' hχ).2
  -- the determinant
  have hDW0 : 0 < W.A.det := (posDef_levelA hW).det_pos
  have hdetr : (r • W.A).det = r ^ d * W.A.det := by
    rw [det_smul, Fintype.card_fin]
  have hdet : F.U ^ (2 * β + 1 / 2) ≤
      (2 * K) ^ (C₂ + Cb * d) * F.U ^ (η / 2) * F.radius β e E K ^ 2 * W.A.det := by
    refine rpow_le_radius_mul_det hd1 (posDef_levelM hF) (posDef_levelM hW) hK.le hU0 hCb
      (fun a' => ?_) ?_ hdetS
    · have h := (hbounds n S V K hn hK hV W hW).1 a'
      rw [← CompactK1.vecNormSq_psdSqrt (posDef_levelM hW).posSemidef,
        Real.rpow_neg h2K0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos h2K0 _)]
      exact h
    · rw [← hWU]
      exact h2.2.2.2.2.1
  -- the two terms
  have hfirst := first_term_le hd hK hU1 hr1 hDW0 hSF0.le hC₂ hβ0 hβ he0 he1 hη.le hηδ hδβ
    hSFr hj2 hdet
  have hsecond := second_term_le hK hU1 hr0.le hSF0 hC₂ hM hε0.le hε1.le hεeq hrρ hj1
  rw [← hdetr] at hfirst
  have hq0 : 0 ≤ √F.U * t / (r • W.A).det +
      (F.U * F.radius β e E K ^ 2 * F.U ^ (-(δ / 3)) / t) ^ (1 - ε) := by
    have ht0 : 0 ≤ t := hU0.le.trans hUt
    refine add_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) ht0) ?_)
      (Real.rpow_nonneg (div_nonneg (zero_le_one.trans hT₀1) ht0) _)
    rw [hdetr]
    exact mul_nonneg (pow_nonneg hr0.le _) hDW0.le
  have hqb : r ^ 2 * (√F.U * t / (r • W.A).det +
      (F.U * F.radius β e E K ^ 2 * F.U ^ (-(δ / 3)) / t) ^ (1 - ε)) ≤
      (2 * K) ^ Cn * F.U ^ (-(δ / 4)) * F.radius β e E K ^ 2 := by
    have h := two_terms_le (X := F.U ^ (-(δ / 4)) * F.radius β e E K ^ 2) hK
      (mul_nonneg (Real.rpow_nonneg hU0.le _) (sq_nonneg _)) hC₂ hCbd hM hCn
    simp only [← mul_assoc ((2 * K) ^ (_ : ℝ))] at h
    rw [mul_add]
    exact (add_le_add hfirst hsecond).trans h
  have hD2 : D ^ 2 = F.U ^ (-(δ / 5)) * F.radius β e E K ^ 2 := by
    change (F.radius β e E K * F.U ^ (-(δ / 10))) ^ 2 = _
    rw [mul_pow, ← Real.rpow_mul_natCast hU0.le, mul_comm]
    congr 2
    push_cast
    ring
  have hreal := total_le hK hU1 hq0 hC18 hCn0 hCm hδ0.le hδ' hη.le hδβ hWU hSFU hqb hCt
  rw [← hD2] at hreal
  exact means_of_bounds hK hU0 hW0 hr0 hq0 hCm hR hmn hreal

end HDHC
