module

public import HDHC.Proofs.Network.ClassCellBounds.Tests
public import HDHC.Proofs.Network.PriceValues

/-!
# The four bounds for a map of the class

Helpers for `ClassCellBounds.Stmt`.

Here `P = l² A` is a map of the class at the scale `l`, so that `l² = U`. The voltage, product and
commutator bounds are proved first for a multiplier that vanishes at one terminal.
-/

@[expose] public section

open Matrix

namespace HDHC.ClassN2

open PriceN2

noncomputable section

variable {d n : ℕ} {l B b : ℝ} {A : CellMap d n}

/-- The hypotheses on `A`: `l² A` is a map of the class at the scale `l ≥ 1`, and `B ≥ 1`. -/
structure IsScaled (l B : ℝ) (A : CellMap d n) : Prop where
  dim : 1 ≤ d
  one_le_scale : 1 ≤ l
  one_le_const : 1 ≤ B
  regular : IsTestRegular l B (l ^ 2 • A)
  isNetwork : IsNetwork A
  isIrreducible : IsIrreducible A

theorem IsScaled.sqrt_dim (_ : IsScaled l B A) : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _

theorem pairing_one_right (hA : IsNetwork A) (g : Terminal d n → ℝ) :
    pairing A g 1 = 0 := by
  rw [pairing_eq_dotProduct, show (1 : Terminal d n → ℝ) = fun _ => 1 from rfl,
    mulVec_const_of_row_sum hA.row_sum, dotProduct_zero]

theorem pairing_one_left (hA : IsNetwork A) (f : Terminal d n → ℝ) :
    pairing A 1 f = 0 := by
  rw [← pairing_transpose, pairing_one_right hA.transpose]

theorem pairing_sub_const_right (hA : IsNetwork A) (g f : Terminal d n → ℝ) (c : ℝ) :
    pairing A g (f - c • 1) = pairing A g f := by
  have h := pairing_one_right hA g
  rw [pairing_eq_dotProduct] at h
  simp only [pairing_eq_dotProduct, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, h,
    smul_zero, sub_zero]

theorem energy_sub_const (hA : IsNetwork A) (f : Terminal d n → ℝ) (c : ℝ) :
    energy A (f - c • 1) = energy A f := by
  unfold energy
  rw [pairing_sub_const_right hA, ← pairing_transpose A, pairing_sub_const_right hA.transpose,
    pairing_transpose]

theorem areaMean_sub_mean (hd : 1 ≤ d) (v : Terminal d n → ℝ) :
    areaMean (v - areaMean v • 1) = 0 := by
  have h1 : areaMean (areaMean v • (1 : Terminal d n → ℝ)) = areaMean v := by
    rw [areaMean_smul, show areaMean (1 : Terminal d n → ℝ) = 1 from areaMean_const hd 1,
      mul_one]
  have h2 := areaMean_sub v (areaMean v • (1 : Terminal d n → ℝ))
  rw [h1, sub_self] at h2
  exact h2

theorem areaNormSq_sub_mean_le (hd : 1 ≤ d) (v : Terminal d n → ℝ) :
    areaNormSq (v - areaMean v • 1) ≤ areaNormSq v := by
  set m := areaMean v with hm
  have h2d : (2 * (d : ℝ)) ≠ 0 := by positivity
  have h1 : ∑ x, contactArea d n * v x = 2 * d * m := by
    rw [hm, areaMean]
    simp only [smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ h2d, one_mul]
  have h2 : areaNormSq (v - m • 1) = areaNormSq v - 2 * m * (∑ x, contactArea d n * v x) +
      m ^ 2 * ∑ _x : Terminal d n, contactArea d n := by
    simp only [areaNormSq, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Real.norm_eq_abs, sq_abs, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h2, h1, sum_contactArea]
  have h3 : 0 ≤ 2 * (d : ℝ) * m ^ 2 := by positivity
  linear_combination h3

theorem abs_areaMean_le_sqrt (hd : 1 ≤ d) (v : Terminal d n → ℝ) :
    |areaMean v| ≤ √(areaNormSq v) :=
  Real.abs_le_sqrt (by simpa using norm_areaMean_sq_le hd v)

theorem IsScaled.testNorm_eq (_ : IsScaled l B A) (z : Terminal d n → ℝ) :
    testNorm (l ^ 2 • A) z = l ^ 2 * energy A z + areaMean z ^ 2 := by
  rw [testNorm, energy_smul]

theorem abs_le_of_hasLipBound {ℓ : Terminal d n → ℝ} (hb : 0 ≤ b) (hℓ : HasLipBound ℓ b)
    {t₀ : Terminal d n} (h0 : ℓ t₀ = 0) (x : Terminal d n) : |ℓ x| ≤ b * √(d : ℝ) := by
  have h := hℓ x t₀
  rw [h0, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (eucDist_le_of_mem x.point_mem t₀.point_mem) hb)

/-- The polarized test with the multiplier `ℓ`. -/
theorem abs_pairing_lip_le (h : IsScaled l B A) {ℓ : Terminal d n → ℝ} (hb : 0 ≤ b)
    (hℓ : HasLipBound ℓ b) {t₀ : Terminal d n} (h0 : ℓ t₀ = 0) (v w : Terminal d n → ℝ) :
    |pairing (l ^ 2 • A) (ℓ * v) w + pairing (l ^ 2 • A) (ℓ * w) v| ≤
      8 * √(d : ℝ) * B * l * b * √(testNorm (l ^ 2 • A) v * testNorm (l ^ 2 • A) w) := by
  have hl : 0 < l := zero_lt_one.trans_le h.one_le_scale
  have hB : 0 < B := zero_lt_one.trans_le h.one_le_const
  have hd : (1 : ℝ) ≤ √(d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast h.dim)
  have hd0 : (0 : ℝ) < √(d : ℝ) := zero_lt_one.trans_le hd
  rcases hb.eq_or_lt with rfl | hb'
  · have hz : ℓ = 0 := funext fun x => abs_eq_zero.1 <| le_antisymm
      (by simpa using abs_le_of_hasLipBound le_rfl hℓ h0 x) (abs_nonneg _)
    simp [hz, pairing_eq_dotProduct]
  · obtain ⟨g, hg, hglip, hgb⟩ := exists_extension hb' hℓ h0
    set c := (√(d : ℝ) * B * l)⁻¹ with hc
    have hc0 : 0 < c := by positivity
    have h1 : ∀ x ∈ closedCell d, |c * g x| ≤ 1 := by
      intro x hx
      rw [abs_mul, abs_of_pos hc0]
      refine (mul_le_mul_of_nonneg_left (hgb x hx) hc0.le).trans ?_
      have : c * √(d : ℝ) = (B * l)⁻¹ := by rw [hc]; field_simp
      rw [this]
      exact inv_le_one_of_one_le₀
        (one_le_mul_of_one_le_of_one_le h.one_le_const h.one_le_scale)
    have h2 : ∀ x ∈ closedCell d, ∀ y ∈ closedCell d,
        |c * g x - c * g y| ≤ (B * l)⁻¹ * eucDist x y := by
      intro x _ y _
      rw [← mul_sub, abs_mul, abs_of_pos hc0]
      refine mul_le_mul ?_ (hglip x y) (abs_nonneg _) (by positivity)
      rw [hc]
      refine inv_anti₀ (mul_pos hB hl) ?_
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_pos hB hl).le hd
    have h3 := abs_pairing_add_le h.regular (fun x => c * g x) h1 h2 v w
    have hm : ∀ z : Terminal d n → ℝ,
        ℓ * z = (b * (√(d : ℝ) * B * l)) • fun x => c * g x.point * z x := by
      intro z
      funext x
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hg, hc]
      field_simp
    have hs : ∀ (s : ℝ) (g' f : Terminal d n → ℝ),
        pairing (l ^ 2 • A) (s • g') f = s * pairing (l ^ 2 • A) g' f := by
      intro s g' f
      simp only [pairing_eq_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [hm v, hm w, hs, hs, ← mul_add, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    ring

/-- The test with the multiplier `ℓ²`. -/
theorem abs_pairing_sq_le (h : IsScaled l B A) {ℓ : Terminal d n → ℝ} (hb : 0 ≤ b)
    (hℓ : HasLipBound ℓ b) {t₀ : Terminal d n} (h0 : ℓ t₀ = 0) (v : Terminal d n → ℝ) :
    |pairing (l ^ 2 • A) (ℓ * (ℓ * v)) v| ≤
      8 * d * B * l * b ^ 2 * testNorm (l ^ 2 • A) v := by
  have hl : 0 < l := zero_lt_one.trans_le h.one_le_scale
  have hB : 0 < B := zero_lt_one.trans_le h.one_le_const
  have hd : (1 : ℝ) ≤ √(d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast h.dim)
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast h.dim
  have hd2 : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  have hBl : 1 ≤ B * l := one_le_mul_of_one_le_of_one_le h.one_le_const h.one_le_scale
  rcases hb.eq_or_lt with rfl | hb'
  · have hz : ℓ = 0 := funext fun x => abs_eq_zero.1 <| le_antisymm
      (by simpa using abs_le_of_hasLipBound le_rfl hℓ h0 x) (abs_nonneg _)
    simp [hz, pairing_eq_dotProduct]
  · obtain ⟨g, hg, hglip, hgb⟩ := exists_extension hb' hℓ h0
    set c := (2 * d * B * l)⁻¹ with hc
    have hc0 : 0 < c := by positivity
    have h1 : ∀ x ∈ closedCell d, |c * g x ^ 2| ≤ 1 := by
      intro x hx
      rw [abs_mul, abs_of_pos hc0, abs_pow]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hgb x hx) 2)
        hc0.le).trans ?_
      rw [hd2, hc, inv_mul_le_iff₀ (by positivity), mul_one]
      calc (d : ℝ) ≤ 2 * d * 1 := by linarith
        _ ≤ 2 * d * (B * l) := mul_le_mul_of_nonneg_left hBl (by positivity)
        _ = 2 * d * B * l := by ring
    have h2 : ∀ x ∈ closedCell d, ∀ y ∈ closedCell d,
        |c * g x ^ 2 - c * g y ^ 2| ≤ (B * l)⁻¹ * eucDist x y := by
      intro x hx y hy
      have h3 : |g x + g y| ≤ 2 * √(d : ℝ) :=
        (abs_add_le _ _).trans (by linarith [hgb x hx, hgb y hy])
      rw [← mul_sub, sq_sub_sq, abs_mul, abs_of_pos hc0, abs_mul]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul h3 (hglip x y) (abs_nonneg _)
        (by positivity)) hc0.le).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (eucDist_nonneg x y)
      rw [hc, inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have h4 : √(d : ℝ) ≤ d := by nlinarith
      calc 2 * √(d : ℝ) * (B * l) ≤ 2 * d * (B * l) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * d * B * l := by ring
    have h5 := abs_pairing_le_testNorm h.regular (fun x => c * g x ^ 2) h1 h2 v
    have hm : ℓ * (ℓ * v) =
        (b ^ 2 * (2 * d * B * l)) • fun x => c * g x.point ^ 2 * v x := by
      have : (d : ℝ) ≠ 0 := by positivity
      funext x
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hg, hc]
      field_simp
    have hs : ∀ (s : ℝ) (g' f : Terminal d n → ℝ),
        pairing (l ^ 2 • A) (s • g') f = s * pairing (l ^ 2 • A) g' f := by
      intro s g' f
      simp only [pairing_eq_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [hm, hs, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
    ring

/-! ## The linear load and the voltage bound -/

theorem abs_pairing_load_le (h : IsScaled l B A) {ℓ : Terminal d n → ℝ} (hb : 0 ≤ b)
    (hℓ : HasLipBound ℓ b) {t₀ : Terminal d n} (h0 : ℓ t₀ = 0) (w : Terminal d n → ℝ) :
    |pairing A ℓ w| ≤ 8 * √(d : ℝ) * B * b * √(energy A w) := by
  have hl : 0 < l := zero_lt_one.trans_le h.one_le_scale
  set w' := w - areaMean w • 1 with hw'
  have hP := h.regular.isNetwork
  have h1 := abs_pairing_lip_le h hb hℓ h0 1 w'
  have h2 : pairing (l ^ 2 • A) (ℓ * w') 1 = 0 := pairing_one_right hP _
  have h3 : pairing (l ^ 2 • A) (ℓ * 1) w' = l ^ 2 * pairing A ℓ w := by
    rw [mul_one, hw', pairing_sub_const_right hP, pairing_smul]
  have h4 : testNorm (l ^ 2 • A) (1 : Terminal d n → ℝ) = 1 := by
    rw [testNorm, show areaMean (1 : Terminal d n → ℝ) = 1 from areaMean_const h.dim 1,
      energy, pairing_one_right hP, zero_add, one_pow]
  have h5 : testNorm (l ^ 2 • A) w' = l ^ 2 * energy A w := by
    rw [h.testNorm_eq, hw', areaMean_sub_mean h.dim, energy_sub_const h.isNetwork]
    ring
  rw [h2, h3, h4, h5, add_zero, one_mul, abs_mul, abs_of_pos (pow_pos hl 2),
    Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le] at h1
  refine le_of_mul_le_mul_left (h1.trans_eq ?_) (pow_pos hl 2)
  ring

theorem energy_lip_le (h : IsScaled l B A) {ℓ : Terminal d n → ℝ} (hb : 0 ≤ b)
    (hℓ : HasLipBound ℓ b) {t₀ : Terminal d n} (h0 : ℓ t₀ = 0) :
    √(energy A ℓ) ≤ 8 * √(d : ℝ) * B * b := by
  have hB : 0 ≤ B := zero_le_one.trans h.one_le_const
  have h1 := (le_abs_self _).trans (abs_pairing_load_le h hb hℓ h0 ℓ)
  change energy A ℓ ≤ _ at h1
  have h2 := Real.sq_sqrt (h.isNetwork.energy_nonneg ℓ)
  rcases (Real.sqrt_nonneg (energy A ℓ)).eq_or_lt with h3 | h3
  · rw [← h3]; positivity
  · refine le_of_mul_le_mul_right ?_ h3
    linear_combination h1 + h2

theorem abs_pairing_load_le' (h : IsScaled l B A) {ℓ : Terminal d n → ℝ} (hb : 0 ≤ b)
    (hℓ : HasLipBound ℓ b) {t₀ : Terminal d n} (h0 : ℓ t₀ = 0) (w : Terminal d n → ℝ) :
    |pairing A w ℓ| ≤ 24 * √(d : ℝ) * B * b * √(energy A w) := by
  have h1 := abs_pairing_load_le h hb hℓ h0 w
  have h2 : pairing A w ℓ = 2 * (w ⬝ᵥ (symPart A *ᵥ ℓ)) - pairing A ℓ w := by
    rw [pairing_eq_dotProduct, pairing_eq_dotProduct, mulVec_eq_parts A ℓ, mulVec_eq_parts A w,
      dotProduct_add, dotProduct_add, dot_symPart_comm A ℓ w, dot_antiPart_comm A ℓ w]
    ring
  have h3 : |w ⬝ᵥ (symPart A *ᵥ ℓ)| ≤ √(energy A w) * √(energy A ℓ) := by
    rw [← Real.sqrt_mul (h.isNetwork.energy_nonneg w)]
    exact Real.abs_le_sqrt (sq_dot_symPart_le h.isNetwork w ℓ)
  have h4 := h3.trans (mul_le_mul_of_nonneg_left (energy_lip_le h hb hℓ h0) (Real.sqrt_nonneg _))
  rw [h2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_two]
  linarith

theorem price_lip_le (h : IsScaled l B A) {ℓ : Terminal d n → ℝ} (hb : 0 ≤ b)
    (hℓ : HasLipBound ℓ b) {t₀ : Terminal d n} (h0 : ℓ t₀ = 0) :
    price A ℓ 0 ≤ 320 * d * B ^ 2 * b ^ 2 := by
  have hB : 0 ≤ B := zero_le_one.trans h.one_le_const
  obtain ⟨s, hs⟩ := exists_price_solution h.isNetwork h.isIrreducible ℓ
    (h := (0 : Terminal d n → ℝ)) (by simp [IsZeroTotal])
  rw [price_eq_of_solution h.isNetwork hs]
  rw [zero_sub] at hs
  set K := 8 * √(d : ℝ) * B * b with hK
  have hK0 : 0 ≤ K := by positivity
  have hEs := h.isNetwork.energy_nonneg s
  have h1 : energy A s = pairing A ℓ s - s ⬝ᵥ (symPart A *ᵥ ℓ) := by
    have e1 : energy A s = -(s ⬝ᵥ (antiPart A *ᵥ ℓ)) := by
      rw [energy_eq_dot_symPart, hs, dotProduct_neg]
    have e2 : pairing A ℓ s = s ⬝ᵥ (symPart A *ᵥ ℓ) - s ⬝ᵥ (antiPart A *ᵥ ℓ) := by
      rw [pairing_eq_dotProduct, mulVec_eq_parts A s, dotProduct_add, dot_symPart_comm A ℓ s,
        dot_antiPart_comm A ℓ s, ← sub_eq_add_neg]
    linarith
  have h2 := energy_lip_le h hb hℓ h0
  have h3 := (le_abs_self _).trans (abs_pairing_load_le h hb hℓ h0 s)
  have h4 : -(s ⬝ᵥ (symPart A *ᵥ ℓ)) ≤ √(energy A s) * √(energy A ℓ) := by
    rw [← Real.sqrt_mul hEs]
    exact (neg_le_abs _).trans (Real.abs_le_sqrt (sq_dot_symPart_le h.isNetwork s ℓ))
  have h5 := h4.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
  have h6 : energy A s ≤ 2 * K * √(energy A s) := by
    rw [← hK] at h3
    linarith
  have h7 : √(energy A s) ≤ 2 * K := by
    rcases (Real.sqrt_nonneg (energy A s)).eq_or_lt with h8 | h8
    · rw [← h8]; positivity
    · refine le_of_mul_le_mul_right ?_ h8
      rwa [Real.mul_self_sqrt hEs]
  have h9 : energy A ℓ ≤ K ^ 2 := by
    rw [← Real.sq_sqrt (h.isNetwork.energy_nonneg ℓ)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  have h10 : energy A s ≤ (2 * K) ^ 2 := by
    rw [← Real.sq_sqrt hEs]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h7 2
  have h11 : K ^ 2 = 64 * d * B ^ 2 * b ^ 2 := by
    rw [hK, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    ring
  linear_combination h9 + h10 + 5 * h11

/-! ## The product bound -/

theorem energy_lip_mul_le (h : IsScaled l B A) {ℓ : Terminal d n → ℝ} (hb : 0 ≤ b)
    (hℓ : HasLipBound ℓ b) {t₀ : Terminal d n} (h0 : ℓ t₀ = 0) (v : Terminal d n → ℝ) :
    energy A (ℓ * v) ≤ 81 * d * B ^ 2 * b ^ 2 * (l ^ 2 * energy A v + areaNormSq v) := by
  have hl : 0 < l := zero_lt_one.trans_le h.one_le_scale
  have hB : 0 < B := zero_lt_one.trans_le h.one_le_const
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast h.dim
  have hd2 : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  set R := l ^ 2 * energy A v + areaNormSq v with hR
  set w := ℓ * v with hw
  set e := l ^ 2 * energy A w with he
  have hEv := h.isNetwork.energy_nonneg v
  have hEw := h.isNetwork.energy_nonneg w
  have he0 : 0 ≤ e := mul_nonneg (sq_nonneg _) hEw
  have hv0 := areaNormSq_nonneg v
  have hR0 : 0 ≤ R := add_nonneg (mul_nonneg (sq_nonneg _) hEv) hv0
  set q := B * l * b with hq
  have hq0 : 0 ≤ q := by positivity
  have hbq : b ≤ q := le_mul_of_one_le_left hb
    (one_le_mul_of_one_le_of_one_le h.one_le_const h.one_le_scale)
  have hNv : testNorm (l ^ 2 • A) v ≤ R := by
    rw [h.testNorm_eq, hR]
    exact add_le_add le_rfl (by simpa using norm_areaMean_sq_le h.dim v)
  have hNv0 := testNorm_nonneg h.regular v
  have hwn : areaNormSq w ≤ d * b ^ 2 * areaNormSq v := by
    rw [areaNormSq, areaNormSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := abs_le_of_hasLipBound hb hℓ h0 x
    have h2 : ℓ x ^ 2 ≤ d * b ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow, hd2] at this
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2
      (mul_nonneg (contactArea_pos d n).le (sq_nonneg (v x)))
    simp only [hw, Pi.mul_apply, Real.norm_eq_abs, sq_abs, mul_pow]
    linear_combination h3
  have hNw : testNorm (l ^ 2 • A) w ≤ e + d * q ^ 2 * R := by
    rw [h.testNorm_eq, ← he]
    refine add_le_add le_rfl ?_
    have h1 : areaMean w ^ 2 ≤ areaNormSq w := by simpa using norm_areaMean_sq_le h.dim w
    refine h1.trans (hwn.trans ?_)
    refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hbq 2) (by positivity))
      ?_ hv0 (by positivity)
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hEv)
  have h1 := abs_pairing_lip_le h hb hℓ h0 v w
  have h2 := abs_pairing_sq_le h hb hℓ h0 v
  rw [← hw] at h1 h2
  have h3 : pairing (l ^ 2 • A) w w = e := by rw [pairing_smul]; rfl
  rw [h3] at h1
  -- `e ≤ 8√d q √R √(e + d q² R) + 8 d q² R`
  have h4 : √(testNorm (l ^ 2 • A) v * testNorm (l ^ 2 • A) w) ≤
      √R * √(e + d * q ^ 2 * R) := by
    rw [← Real.sqrt_mul hR0]
    exact Real.sqrt_le_sqrt (mul_le_mul hNv hNw (testNorm_nonneg h.regular w) hR0)
  have h5 : 8 * d * B * l * b ^ 2 * testNorm (l ^ 2 • A) v ≤ 8 * d * q ^ 2 * R := by
    refine mul_le_mul ?_ hNv hNv0 (by positivity)
    have h6 : B * l * b ^ 2 ≤ q ^ 2 := by
      rw [hq, mul_pow (B * l)]
      refine mul_le_mul_of_nonneg_right (le_self_pow₀
        (one_le_mul_of_one_le_of_one_le h.one_le_const h.one_le_scale) two_ne_zero) (sq_nonneg _)
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 8 * d)
    linear_combination h7
  have h8 : e ≤ 8 * √(d : ℝ) * q * (√R * √(e + d * q ^ 2 * R)) + 8 * d * q ^ 2 * R := by
    have h9 : e ≤ |e + pairing (l ^ 2 • A) (ℓ * w) v| + |pairing (l ^ 2 • A) (ℓ * w) v| := by
      have := abs_sub (e + pairing (l ^ 2 • A) (ℓ * w) v) (pairing (l ^ 2 • A) (ℓ * w) v)
      rwa [add_sub_cancel_right, abs_of_nonneg he0] at this
    refine h9.trans (add_le_add (h1.trans ?_) (h2.trans h5))
    rw [show 8 * √(d : ℝ) * B * l * b = 8 * √(d : ℝ) * q by rw [hq]; ring]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have h10 : e ≤ 81 * d * (q ^ 2 * R) := by
    have h11 := two_mul_le_add_sq (8 * √(d : ℝ) * q * √R) (√(e + d * q ^ 2 * R))
    have h12 : (8 * √(d : ℝ) * q * √R) ^ 2 = 64 * d * (q ^ 2 * R) := by
      rw [mul_pow, mul_pow, mul_pow, hd2, Real.sq_sqrt hR0]
      ring
    rw [h12, Real.sq_sqrt (by positivity)] at h11
    linear_combination 2 * h8 + h11
  refine le_of_mul_le_mul_left ?_ (pow_pos hl 2)
  rw [← he]
  refine h10.trans_eq ?_
  rw [hq]
  ring

/-! ## The commutator bound -/

theorem commutator_dot (ℓ v w : Terminal d n → ℝ) :
    commutator A ℓ v ⬝ᵥ w = pairing A w (ℓ * v) - pairing A (ℓ * w) v := by
  rw [commutator, sub_dotProduct, pairing_eq_dotProduct, pairing_eq_dotProduct,
    dotProduct_comm (A *ᵥ (ℓ * v))]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring

theorem commutator_sub_const (ℓ v : Terminal d n → ℝ) (c : ℝ) :
    commutator A (ℓ - c • 1) v = commutator A ℓ v := by
  have h1 : (ℓ - c • 1) * v = ℓ * v - c • v := by
    rw [sub_mul, smul_mul_assoc, one_mul]
  have h2 : (ℓ - c • 1) * (A *ᵥ v) = ℓ * (A *ᵥ v) - c • (A *ᵥ v) := by
    rw [sub_mul, smul_mul_assoc, one_mul]
  rw [commutator, commutator, h1, h2, mulVec_sub, mulVec_smul]
  abel

/-- The commutator bound for voltages of mean zero. -/
theorem abs_comm_centered_le (h : IsScaled l B A) {ℓ : Terminal d n → ℝ} (hb : 0 ≤ b)
    (hℓ : HasLipBound ℓ b) {t₀ : Terminal d n} (h0 : ℓ t₀ = 0) {v w : Terminal d n → ℝ}
    (hv : areaMean v = 0) (hw : areaMean w = 0) :
    |commutator A ℓ v ⬝ᵥ w| ≤ √(d : ℝ) * B * b *
      (26 * l * (√(energy A v) * √(energy A w)) + 18 * √(areaNormSq v) * √(energy A w)) := by
  have hl : 0 < l := zero_lt_one.trans_le h.one_le_scale
  have hB : 0 < B := zero_lt_one.trans_le h.one_le_const
  have hd2 : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  have hEv := h.isNetwork.energy_nonneg v
  have hEw := h.isNetwork.energy_nonneg w
  have hv0 := areaNormSq_nonneg v
  set a := √(energy A v) with ha
  set c := √(energy A w) with hc
  set m := √(areaNormSq v) with hm
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have h1 : commutator A ℓ v ⬝ᵥ w = 2 * ((ℓ * v) ⬝ᵥ (symPart A *ᵥ w)) -
      (pairing A (ℓ * v) w + pairing A (ℓ * w) v) := by
    have e1 : pairing A w (ℓ * v) + pairing A (ℓ * v) w =
        2 * ((ℓ * v) ⬝ᵥ (symPart A *ᵥ w)) := by
      rw [pairing_eq_dotProduct, pairing_eq_dotProduct, mulVec_eq_parts A w,
        mulVec_eq_parts A (ℓ * v), dotProduct_add, dotProduct_add, dot_symPart_comm A w,
        dot_antiPart_comm A w]
      ring
    rw [commutator_dot]
    linarith
  have h2 : |(ℓ * v) ⬝ᵥ (symPart A *ᵥ w)| ≤ 9 * √(d : ℝ) * B * b * (l * a + m) * c := by
    refine abs_le_of_sq_le_sq ((sq_dot_symPart_le h.isNetwork _ w).trans ?_) (by positivity)
    have h3 := energy_lip_mul_le h hb hℓ h0 v
    have h4 : l ^ 2 * energy A v + areaNormSq v ≤ (l * a + m) ^ 2 := by
      have e1 : a ^ 2 = energy A v := Real.sq_sqrt hEv
      have e2 : m ^ 2 = areaNormSq v := Real.sq_sqrt hv0
      have e3 : 0 ≤ 2 * (l * a) * m := by positivity
      rw [← e1, ← e2]
      linear_combination e3
    have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    have h6 := mul_le_mul_of_nonneg_right h5 hEw
    have e4 : c ^ 2 = energy A w := Real.sq_sqrt hEw
    refine h6.trans_eq ?_
    rw [← e4, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hd2]
    ring
  have h7 : |pairing A (ℓ * v) w + pairing A (ℓ * w) v| ≤
      8 * √(d : ℝ) * B * b * (l * (a * c)) := by
    have h8 := abs_pairing_lip_le h hb hℓ h0 v w
    have h9 : testNorm (l ^ 2 • A) v * testNorm (l ^ 2 • A) w = (l ^ 2 * (a * c)) ^ 2 := by
      have e1 : a ^ 2 = energy A v := Real.sq_sqrt hEv
      have e4 : c ^ 2 = energy A w := Real.sq_sqrt hEw
      rw [h.testNorm_eq, h.testNorm_eq, hv, hw, ← e1, ← e4]
      ring
    rw [h9, Real.sqrt_sq (by positivity), pairing_smul, pairing_smul, ← mul_add, abs_mul,
      abs_of_pos (pow_pos hl 2)] at h8
    refine le_of_mul_le_mul_left (h8.trans_eq ?_) (pow_pos hl 2)
    ring
  rw [h1]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_two]
  linear_combination 2 * h2 + h7

theorem abs_comm_lip_le (h : IsScaled l B A) {ℓ : Terminal d n → ℝ} (hb : 0 ≤ b)
    (hℓ : HasLipBound ℓ b) {t₀ : Terminal d n} (h0 : ℓ t₀ = 0) (v w : Terminal d n → ℝ) :
    |commutator A ℓ v ⬝ᵥ w| ≤ 42 * √(d : ℝ) * B * b *
      (l * (√(energy A v) * √(energy A w)) + √(areaNormSq v) * √(energy A w) +
        √(areaNormSq w) * √(energy A v)) := by
  have hl : 0 < l := zero_lt_one.trans_le h.one_le_scale
  have hB : 0 < B := zero_lt_one.trans_le h.one_le_const
  set v' := v - areaMean v • 1 with hv'
  set w' := w - areaMean w • 1 with hw'
  have hsplit : commutator A ℓ v ⬝ᵥ w = commutator A ℓ v' ⬝ᵥ w' +
      areaMean v * pairing A w' ℓ - areaMean w * pairing A ℓ v' := by
    have ev : v = v' + areaMean v • 1 := by rw [hv', sub_add_cancel]
    have ew : w = w' + areaMean w • 1 := by rw [hw', sub_add_cancel]
    have hlin : ∀ (x y : Terminal d n → ℝ) (s t : ℝ),
        pairing A (x + s • 1) (y + t • 1) = pairing A x y := by
      intro x y s t
      have e1 := pairing_sub_const_right h.isNetwork (x + s • 1) (y + t • 1) t
      rw [add_sub_cancel_right] at e1
      rw [← e1, ← pairing_transpose A]
      have e2 := pairing_sub_const_right h.isNetwork.transpose y (x + s • 1) s
      rw [add_sub_cancel_right] at e2
      rw [← e2]
      exact pairing_transpose A y x
    have hr : ∀ (x y : Terminal d n → ℝ) (t : ℝ), pairing A x (y + t • 1) = pairing A x y := by
      intro x y t
      simpa using hlin x y 0 t
    have hl' : ∀ (x y : Terminal d n → ℝ) (s : ℝ), pairing A (x + s • 1) y = pairing A x y := by
      intro x y s
      simpa using hlin x y s 0
    have m1 : ∀ (x : Terminal d n → ℝ) (s : ℝ), ℓ * (x + s • 1) = ℓ * x + s • ℓ := by
      intro x s
      rw [mul_add, mul_smul_comm, mul_one]
    have a1 : ∀ (x y z : Terminal d n → ℝ) (s : ℝ),
        pairing A x (y + s • z) = pairing A x y + s * pairing A x z := by
      intro x y z s
      simp only [pairing_eq_dotProduct, mulVec_add, mulVec_smul, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
    have a2 : ∀ (x y z : Terminal d n → ℝ) (s : ℝ),
        pairing A (x + s • z) y = pairing A x y + s * pairing A z y := by
      intro x y z s
      simp only [pairing_eq_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [commutator_dot, commutator_dot]
    conv_lhs => rw [ev, ew]
    rw [m1, m1, hl', a1, hr, a2]
    ring
  have hmv : areaMean v' = 0 := areaMean_sub_mean h.dim v
  have hmw : areaMean w' = 0 := areaMean_sub_mean h.dim w
  have h1 := abs_comm_centered_le h hb hℓ h0 hmv hmw
  have h2 := abs_pairing_load_le' h hb hℓ h0 w'
  have h3 := abs_pairing_load_le h hb hℓ h0 v'
  have ev : energy A v' = energy A v := energy_sub_const h.isNetwork v _
  have ew : energy A w' = energy A w := energy_sub_const h.isNetwork w _
  rw [ev, ew] at h1
  rw [ew] at h2
  rw [ev] at h3
  have h4 : √(areaNormSq v') ≤ √(areaNormSq v) :=
    Real.sqrt_le_sqrt (areaNormSq_sub_mean_le h.dim v)
  set a := √(energy A v)
  set c := √(energy A w)
  set m := √(areaNormSq v) with hm
  set k := √(areaNormSq w) with hk
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  set K := √(d : ℝ) * B * b with hK
  have hK0 : 0 ≤ K := by positivity
  have h5 : |commutator A ℓ v' ⬝ᵥ w'| ≤ K * (26 * l * (a * c) + 18 * m * c) := by
    refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hK0)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) hc0
  have h6 : |areaMean v * pairing A w' ℓ| ≤ m * (24 * K * c) := by
    rw [abs_mul]
    refine mul_le_mul (abs_areaMean_le_sqrt h.dim v) (h2.trans_eq ?_) (abs_nonneg _) hm0
    rw [hK]; ring
  have h7 : |areaMean w * pairing A ℓ v'| ≤ k * (8 * K * a) := by
    rw [abs_mul]
    refine mul_le_mul (abs_areaMean_le_sqrt h.dim w) (h3.trans_eq ?_) (abs_nonneg _) hk0
    rw [hK]; ring
  rw [hsplit, show 42 * √(d : ℝ) * B * b = 42 * K by rw [hK]; ring]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have p1 : 0 ≤ K * (l * (a * c)) := by positivity
  have p3 : 0 ≤ K * (k * a) := by positivity
  linear_combination h5 + h6 + h7 + 16 * p1 + 34 * p3

end

end HDHC.ClassN2
