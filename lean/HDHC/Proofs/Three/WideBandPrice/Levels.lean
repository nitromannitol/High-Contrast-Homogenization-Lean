module

public import HDHC.Proofs.Exterior.BandPrice.Levels

/-!
# Levels for the returned bands, `e = 1/2`

Helper of `WideBandPrice.Stmt`. The bounds C1a for a level and a reduction, and for the matrices of
a level, at `e = 1/2`; the proofs are those of `Exterior.BandPrice` at `e = 1/4`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H14

open X8

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

theorem exists_redBounds {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ} (hE₀ : IsThreshold d 𝔟 E₀) {c : ℝ}
    (hc : 1 ≤ c) {E : ℝ} (hE : E₀ (1 / 2) c ≤ E) {β : ℝ} (hβ : IsShape β (1 / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (V : CellEnv d S) (K : ℝ), 1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F G : Level d n S,
      IsLevel V c F → IsLevel V c G → IsReduction V 𝔟.compare G F →
      0 < F.radius β (1 / 2) E K ∧ RedBounds C E β (1 / 2) K F G := by
  obtain ⟨C, hC, h⟩ := hE₀.two_levels (1 / 2) c 1 (by norm_num) le_rfl hc
  refine ⟨C, hC, fun n S _ _ V K hn hK hV F G hF hG hr => ?_⟩
  have hchain : IsChainBelow V 𝔟.compare c 1 F G := ⟨G, hG, hr, rfl⟩
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := h β E hβ hE n S V K hn hK hV F G hF hchain
  have hS : 0 < F.radius β (1 / 2) E K := by
    have h1 := (hE₀.one_level β (1 / 2) c E hβ hc hE n S V K hn hK hV F hF).1
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hF.one_le]) _) h1
  refine ⟨hS, ?_, h3, h5, h4, h6⟩
  exact (div_le_iff₀ hS).1 h2

/-! ## The matrices of a level -/

theorem exists_matBounds {𝔟 : CompactBase} (hκ : 2 ≤ 𝔟.compare) {E₀ : ℝ → ℝ → ℝ}
    (hE₀ : IsThreshold d 𝔟 E₀) (hd : 3 ≤ d) {c : ℝ} (hc : 1 ≤ c) {E : ℝ} (hE : E₀ (1 / 2) c ≤ E)
    {β : ℝ} (hβ : IsShape β (1 / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (V : CellEnv d S) (K : ℝ), 1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S,
      IsLevel V c F → MatBounds C K F := by
  obtain ⟨c₀, e, -, he, hdata⟩ := X6.exists_cellData (d := d) 𝔟 hd hc
  obtain ⟨C₂, hC₂, hred⟩ := exists_redBounds hE₀ hc hE hβ
  have hE0 : 0 ≤ E := (hE₀.nonneg _ _).trans hE
  set c₁ : ℝ := C₂ + E + e with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  refine ⟨3 * c₁ + d + 1, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F hF
  obtain ⟨-, hform⟩ := hdata n S V K hn hK hV F hF
  obtain ⟨hS, hb⟩ := hred n S V K hn hK hV F F hF hF (reduction_refl hκ hF)
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hsq : 0 < √F.U := Real.sqrt_pos.2 hU0
  have hsq1 : 1 ≤ √F.U := Real.one_le_sqrt.2 hU
  have hA := Level.posDef_A hF
  have hpow : ∀ x y : ℝ, x ≤ y → (2 * K) ^ x ≤ (2 * K) ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le h2K h
  have hAdet : IsUnit F.A.det := isUnit_iff_ne_zero.2 hA.det_pos.ne'
  -- the upper bound of `A`
  have hAle : opNorm F.A ≤ (2 * K) ^ c₁ * √F.U := by
    have h1 := hb.top
    have h2 := (hE₀.one_level β (1 / 2) c E hβ hc hE n S V K hn hK hV F hF).1
    rw [Level.L, CompactK1.opNorm_smul_of_nonneg hS.le] at h1
    have h3 : F.U ^ (β + 1 / 2) = F.U ^ β * √F.U := by
      rw [Real.rpow_add hU0, Real.sqrt_eq_rpow]
    have h4 : F.U ^ β * opNorm F.A ≤ F.U ^ β * ((2 * K) ^ (C₂ + E) * √F.U) := by
      refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (h1.trans_eq ?_)
      rw [h3]
      ring
    refine (le_of_mul_le_mul_left h4 (Real.rpow_pos_of_pos hU0 _)).trans ?_
    exact mul_le_mul_of_nonneg_right (hpow _ _ (by rw [hc₁]; linarith)) hsq.le
  -- the lower bound of `A`, and the bound of `K`
  have hlow : ∀ p : Vec d, vecNormSq p + vecNormSq (F.Km *ᵥ p) ≤
      (2 * K) ^ e * vecNormSq (F.A *ᵥ p) := by
    intro p
    have h1 := hform (p, F.Km *ᵥ p)
    have h2 : F.form (p, F.Km *ᵥ p) = vecNormSq (F.A *ᵥ p) / F.U := by
      rw [form_eq hF, formMap_apply]
      have h0 : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
      simp only [sub_self, mulVec_zero, h0, add_zero]
      rw [CompactK1.vecNormSq_smul, inv_pow, Real.sq_sqrt hU0.le, inv_mul_eq_div]
    rw [h2] at h1
    refine h1.trans_eq ?_
    field_simp
  have he1 : (2 * K) ^ e ≤ (2 * K) ^ c₁ := hpow _ _ (by rw [hc₁]; linarith)
  have hB1 : 1 ≤ (2 * K) ^ c₁ := Real.one_le_rpow h2K hc₁0
  set B : ℝ := (2 * K) ^ c₁ with hB
  have hB0 : 0 ≤ B := by linarith
  have hlowB : ∀ p : Vec d, vecNormSq p + vecNormSq (F.Km *ᵥ p) ≤ B ^ 2 * vecNormSq (F.A *ᵥ p) :=
    fun p => (hlow p).trans (mul_le_mul_of_nonneg_right
      (he1.trans (le_self_pow₀ hB1 two_ne_zero)) (CompactK1.vecNormSq_nonneg' _))
  have hinv : opNorm F.A⁻¹ ≤ B := by
    refine CompactK1.opNorm_le_of_sq hB0 fun w => ?_
    have h1 := hlowB (F.A⁻¹ *ᵥ w)
    rw [mulVec_mulVec _ F.A, mul_nonsing_inv _ hAdet, one_mulVec] at h1
    exact (le_add_of_nonneg_right (CompactK1.vecNormSq_nonneg' _)).trans h1
  have hC1 : c₁ ≤ 3 * c₁ + d + 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  refine ⟨hA, hAle.trans (mul_le_mul_of_nonneg_right (hpow _ _ hC1) hsq.le),
    hinv.trans (hpow _ _ hC1), ?_⟩
  -- the norm of the form map
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast le_trans (by norm_num : 1 ≤ 3) hd
  have hvec : ∀ p : Vec d, √(vecNormSq p) ≤ d * ‖p‖ := fun p => by
    refine (X6.sqrt_vecNormSq_le_norm p).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩
    nlinarith
  have hmain : ‖formMap F‖ ≤ 2 * d * B ^ 3 * √F.U := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    obtain ⟨p, q⟩ := v
    set N : ℝ := ‖((p, q) : Vec d × Vec d)‖ with hN
    have hN0 : 0 ≤ N := norm_nonneg _
    have hp : √(vecNormSq p) ≤ d * N :=
      (hvec p).trans (mul_le_mul_of_nonneg_left (norm_fst_le (p, q)) (Nat.cast_nonneg _))
    have hq : √(vecNormSq q) ≤ d * N :=
      (hvec q).trans (mul_le_mul_of_nonneg_left (norm_snd_le (p, q)) (Nat.cast_nonneg _))
    have hAp : √(vecNormSq (F.A *ᵥ p)) ≤ B * √F.U * (d * N) :=
      (sqrt_vecNormSq_le_opNorm _ _).trans
        (mul_le_mul hAle hp (Real.sqrt_nonneg _) (by positivity))
    have hKp : √(vecNormSq (F.Km *ᵥ p)) ≤ B * (B * √F.U * (d * N)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hAp hB0)
      refine (Real.sqrt_le_sqrt ((le_add_of_nonneg_left (CompactK1.vecNormSq_nonneg' p)).trans
        (hlowB p))).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB0]
    have hsub : √(vecNormSq (q - F.Km *ᵥ p)) ≤
        √(vecNormSq q) + √(vecNormSq (F.Km *ᵥ p)) := by
      have h := norm_sub_le (WithLp.toLp 2 q) (WithLp.toLp 2 (F.Km *ᵥ p))
      rw [← WithLp.toLp_sub] at h
      have e : ∀ w : Vec d, ‖WithLp.toLp 2 w‖ = √(vecNormSq w) := fun w => by
        rw [EuclideanSpace.norm_eq]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by
          rw [Real.norm_eq_abs, sq_abs, sq]
      rwa [e, e, e] at h
    have hd3 : (d : ℝ) * N ≤ B ^ 3 * √F.U * (d * N) :=
      le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB1) hsq1)
    rw [formMap_apply]
    refine max_le ?_ ?_
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hsq.le]
      have h1 := (norm_le_sqrt_vecNormSq' (F.A *ᵥ p)).trans hAp
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
      have h2 : (√F.U)⁻¹ * (B * √F.U * (d * N)) = B * (d * N) := by field_simp
      rw [h2]
      have h3 : B * (d * N) ≤ B ^ 3 * √F.U * (d * N) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (le_self_pow₀ hB1 (by norm_num : (3 : ℕ) ≠ 0)).trans
          (le_mul_of_one_le_right (by positivity) hsq1)
      have h4 : 0 ≤ B ^ 3 * √F.U * (d * N) := by positivity
      linarith
    · refine (norm_le_sqrt_vecNormSq' _).trans ((sqrt_vecNormSq_le_opNorm _ _).trans ?_)
      refine (mul_le_mul hinv (hsub.trans (add_le_add hq hKp)) (Real.sqrt_nonneg _) hB0).trans ?_
      have h1 : B * (d * N) ≤ B ^ 3 * √F.U * (d * N) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (le_self_pow₀ hB1 (by norm_num : (3 : ℕ) ≠ 0)).trans
          (le_mul_of_one_le_right (by positivity) hsq1)
      have h2 : B * (d * N + B * (B * √F.U * (d * N))) =
          B * (d * N) + B ^ 3 * √F.U * (d * N) := by ring
      rw [h2]
      linarith
  refine hmain.trans ?_
  have h2d : 2 * (d : ℝ) ≤ (2 * K) ^ (d : ℝ) := by
    rw [Real.rpow_natCast]
    have h1 : 2 * d ≤ 2 ^ d := by
      have h2 := @Nat.lt_two_pow_self (d - 1)
      have h3 : 2 ^ d = 2 * 2 ^ (d - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      omega
    refine le_trans (by exact_mod_cast h1) (pow_le_pow_left₀ zero_le_two (by linarith) d)
  have h3 : B ^ 3 = (2 * K) ^ (3 * c₁) := by
    rw [hB, ← Real.rpow_natCast ((2 * K) ^ c₁), ← Real.rpow_mul h2K0.le]
    congr 1
    push_cast
    ring
  have h4 : √F.U ≤ F.U ^ (3 * c₁ + d + 1) := by
    rw [Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_le hU ?_
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  rw [h3, Real.mul_rpow h2K0.le hU0.le]
  refine mul_le_mul ?_ h4 hsq.le (Real.rpow_nonneg h2K0.le _)
  refine (mul_le_mul_of_nonneg_right h2d (Real.rpow_nonneg h2K0.le _)).trans ?_
  rw [← Real.rpow_add h2K0]
  exact hpow _ _ (by linarith)

end HDHC.H14
