module

public import HDHC.Proofs.Three.UnitTestSize.Sums

/-!
# The size of a unit test: the moments and the arithmetic

Helpers for `UnitTestSize.Stmt`: the moment `q` of the energy, the moment `q` of the sum over the
starts, and the product of the two.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H7

/-- A bound `f² ≤ c g h` gives a bound for the moment of `f` by those of `g` and `h`. -/
theorem lqNorm_le_of_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g h : Ω → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hg : AEMeasurable g μ) (hh : AEMeasurable h μ) {q : ℝ}
    (hq : 1 ≤ q) (hf : ∀ᵐ x ∂μ, f x ^ 2 ≤ c * (g x * h x)) :
    lqNorm q f μ ≤ (c * (lqNorm q g μ * lqNorm q h μ)) ^ (1 / 2 : ℝ) := by
  have hq0 : 0 < q := by linarith
  have hsq : ∀ u : ℝ≥0∞, (u ^ 2) ^ (q / 2) = u ^ q := fun u => by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    congr 1
    ring
  have h1 : ∫⁻ x, f x ^ q ∂μ ≤
      c ^ (q / 2) * ∫⁻ x, g x ^ (q / 2) * h x ^ (q / 2) ∂μ := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) hc)]
    refine lintegral_mono_ae (hf.mono fun x hx => ?_)
    rw [← hsq, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact ENNReal.rpow_le_rpow hx (by positivity)
  have h2 := W8.lintegral_mul_sq_le (μ := μ) (f := fun x => g x ^ (q / 2))
    (g := fun x => h x ^ (q / 2)) (hg.pow_const _) (hh.pow_const _)
  have h3 : ∀ u : ℝ≥0∞, (u ^ (q / 2)) ^ 2 = u ^ q := fun u => by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    congr 1
    ring
  simp only [h3] at h2
  have h4 : ∫⁻ x, g x ^ (q / 2) * h x ^ (q / 2) ∂μ ≤
      ((∫⁻ x, g x ^ q ∂μ) * ∫⁻ x, h x ^ q ∂μ) ^ (1 / 2 : ℝ) := by
    have h5 := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h5
  have h6 := ENNReal.rpow_le_rpow (h1.trans (mul_le_mul' le_rfl h4))
    (one_div_nonneg.2 hq0.le)
  refine h6.trans (le_of_eq ?_)
  have e1 : q / 2 * (1 / q) = 1 / 2 := by field_simp
  have e2 : (1 / 2 : ℝ) * (1 / q) = 1 / q * (1 / 2) := mul_comm _ _
  unfold lqNorm
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq0.le), ← ENNReal.rpow_mul, e1,
    ← ENNReal.rpow_mul, e2, ENNReal.rpow_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq0.le),
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- The arithmetic of the middle starts. -/
theorem mid_arith {K T e t pN D R R0 X y a b w q : ℝ} {d : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T)
    (he : 0 ≤ e) (ht : 1 ≤ t) (hpN : pN ≤ T * e) (hD : D = d)
    (hR : R = R0 * (2 * K) ^ X * T ^ a) (hR0 : 0 ≤ R0)
    (hw : w = 2 * q * (a * (d + 2) + 2)) (hq : 1 ≤ q) :
    pN * (D * R ^ 2) * ((3 * R) ^ d * ((2 * K) ^ (y / (2 * q) + b) * T ^ (-w / (2 * q)))) ≤
      (d * 3 ^ d * R0 ^ (d + 2)) * (2 * K) ^ (X * (d + 2) + (y / (2 * q) + b)) * (t * e) := by
  have h2K : (0 : ℝ) < 2 * K := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have h1 : R ^ (d + 2) =
      R0 ^ (d + 2) * (2 * K) ^ (X * (d + 2)) * T ^ (a * (d + 2)) := by
    rw [hR, mul_pow, mul_pow, ← Real.rpow_mul_natCast h2K.le, ← Real.rpow_mul_natCast hT0.le]
    push_cast
    ring
  have h2 : -w / (2 * q) = -(a * (d + 2)) - 2 := by
    rw [hw]
    field_simp
    ring
  have h3 : T ^ (a * (d + 2)) * T ^ (-w / (2 * q)) * T = T ^ (-1 : ℝ) := by
    rw [h2, ← Real.rpow_add hT0]
    nth_rewrite 2 [← Real.rpow_one T]
    rw [← Real.rpow_add hT0]
    congr 1
    ring
  have h4 : T ^ (-1 : ℝ) ≤ t :=
    (Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)).trans ht
  have h5 : pN * (D * R ^ 2) * ((3 * R) ^ d * ((2 * K) ^ (y / (2 * q) + b) *
        T ^ (-w / (2 * q)))) =
      pN * (d * 3 ^ d * R ^ (d + 2) * (2 * K) ^ (y / (2 * q) + b) * T ^ (-w / (2 * q))) := by
    rw [hD, mul_pow, pow_add]
    ring
  have hR00 : 0 ≤ R := by
    rw [hR]
    exact mul_nonneg (mul_nonneg hR0 (Real.rpow_nonneg h2K.le _)) (Real.rpow_nonneg hT0.le _)
  have h6 : 0 ≤ (d : ℝ) * 3 ^ d * R ^ (d + 2) * (2 * K) ^ (y / (2 * q) + b) *
      T ^ (-w / (2 * q)) := by
    have := Real.rpow_nonneg h2K.le (y / (2 * q) + b)
    have := Real.rpow_nonneg hT0.le (-w / (2 * q))
    positivity
  rw [h5]
  refine (mul_le_mul_of_nonneg_right hpN h6).trans ?_
  have h7 : T * e * (d * 3 ^ d * R ^ (d + 2) * (2 * K) ^ (y / (2 * q) + b) *
        T ^ (-w / (2 * q))) =
      (d * 3 ^ d * R0 ^ (d + 2)) * (2 * K) ^ (X * (d + 2) + (y / (2 * q) + b)) *
        (T ^ (-1 : ℝ) * e) := by
    rw [h1, Real.rpow_add h2K (X * (d + 2)), ← h3]
    ring
  rw [h7]
  have := Real.rpow_nonneg h2K.le (X * (d + 2) + (y / (2 * q) + b))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 he) (by positivity)

/-- The arithmetic of the far starts. -/
theorem far_arith {K T e t pN D R a c L y : ℝ} {d : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T)
    (he : 0 ≤ e) (ht : 1 ≤ t) (htT : t ≤ T) (hpN0 : 0 ≤ pN) (hpN : pN ≤ T * e) (hD : D = d)
    (hR : T ^ a ≤ R) (ha : (d : ℝ) + 8 = a) (hc : 0 ≤ c) (hL : 0 ≤ L) :
    pN * D * 2 ^ (2 * d + 4) * c * t ^ (2 * d + 4) * (R ^ 2)⁻¹ * 3 ^ (2 * d) *
        (L * (2 * K) ^ y) ≤
      (d * 2 ^ (2 * d + 4) * c * 3 ^ (2 * d) * L) * (2 * K) ^ y * (t * e) := by
  have h2K : (0 : ℝ) < 2 * K := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have ht0 : (0 : ℝ) < t := by linarith
  have hTa : 0 < T ^ a := Real.rpow_pos_of_pos hT0 _
  have h1 : pN * t ^ (2 * d + 4) * (R ^ 2)⁻¹ ≤ t * e := by
    have h2 : (R ^ 2)⁻¹ ≤ ((T ^ a) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hTa.le hR 2)
    have h3 : t ^ (2 * d + 4) ≤ t * T ^ (2 * d + 3) := by
      rw [show 2 * d + 4 = (2 * d + 3) + 1 by ring, pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htT _) ht0.le
    have h4 : T ^ (2 * d + 4) ≤ (T ^ a) ^ 2 := by
      rw [← Real.rpow_natCast T, ← Real.rpow_mul_natCast hT0.le]
      refine Real.rpow_le_rpow_of_exponent_le hT ?_
      push_cast
      linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    have h5 : pN * t ^ (2 * d + 4) ≤ t * e * (T ^ a) ^ 2 := by
      calc pN * t ^ (2 * d + 4) ≤ (T * e) * (t * T ^ (2 * d + 3)) :=
            mul_le_mul hpN h3 (by positivity) (by positivity)
        _ = t * e * T ^ (2 * d + 4) := by
            rw [show 2 * d + 4 = (2 * d + 3) + 1 by ring, pow_succ' T]
            ring
        _ ≤ t * e * (T ^ a) ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact h5
  have h6 : 0 ≤ (d : ℝ) * 2 ^ (2 * d + 4) * c * 3 ^ (2 * d) * L * (2 * K) ^ y := by
    have := Real.rpow_nonneg h2K.le y
    positivity
  have h7 := mul_le_mul_of_nonneg_left h1 h6
  refine le_of_eq_of_le ?_ (h7.trans_eq (by ring))
  rw [hD]
  ring

/-- The moment of the energy, from the moments of the random factors of the loads. -/
theorem energy_moment {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {μ : Measure Ω} {q P B : ℝ}
    (hq : 1 ≤ q) (hP : 0 ≤ P) {PI : ι → ℝ≥0∞} {Z : ι → Ω → ℝ≥0∞} (hZ : ∀ k, Measurable (Z k))
    (hZq : ∀ k, lqNorm q (Z k) μ ≤ ENNReal.ofReal B)
    (hPI : ∑' k, PI k ≤ ENNReal.ofReal P) :
    lqNorm q (fun x => 6 * ∑' k, PI k * Z k x) μ ≤ ENNReal.ofReal (6 * P * B) := by
  have hq0 : 0 < q := by linarith
  have hPItop : ∀ k, PI k ≠ ∞ := fun k =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.le_tsum k).trans hPI)
  rw [lqNorm_const_mul hq0 (by norm_num : (6 : ℝ≥0∞) ≠ ∞),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), mul_assoc,
    show ENNReal.ofReal 6 = 6 by norm_num]
  refine mul_le_mul' le_rfl ?_
  refine (lqNorm_tsum_le hq fun k => ((hZ k).const_mul _).aemeasurable).trans ?_
  have h1 : ∀ k, lqNorm q (fun x => PI k * Z k x) μ ≤ PI k * ENNReal.ofReal B := fun k => by
    rw [lqNorm_const_mul hq0 (hPItop k)]
    exact mul_le_mul' le_rfl (hZq k)
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul' hPI le_rfl

/-- The moment of the sum over the starts. -/
theorem starts_moment {d n : ℕ} {S : Type} [MeasurableSpace S] (hd : 1 ≤ d)
    {E : WalkEnv d n S} {s : WalkConst} {K U q t T τ r rt eS C₂E a w₀ cm cm' cE cR : ℝ}
    {A : Mat d} (hframe : Frame A r rt) (hrad1 : HasRadiusGE (r • A) 1)
    (hE : E.IsEnvironment s K U) (hG : E.transpose.IsEnvironment s K U) (hq : 1 ≤ q)
    (hK : 1 ≤ K) (hτ : 1 ≤ τ) (ht : 1 ≤ t) (htT : t ≤ T) (hT : 1 ≤ T) (heS : 0 ≤ eS)
    (hVt : 1 ≤ rt ^ d * A.det) (x₀ p : Vec d) (z₀ : Fin d → ℤ)
    (hX : 0 ≤ C₂E) (hcm : 0 ≤ cm) (hcm' : 0 ≤ cm') (hcE : 0 ≤ cE) (hcR : 0 ≤ cR)
    (ha : (d : ℝ) + 8 = a) (hw₀ : w₀ = 2 * q * (a * (d + 2) + 2))
    (hrt2 : rt ^ 2 * vecNormSq (A *ᵥ p) = t * eS) (hpN : vecNormSq p ≤ T * eS)
    (hfq : ∀ w, lqNorm q (fun x => ENNReal.ofReal (faceSum w (E.mass x))) E.law ≤
      ENNReal.ofReal ((2 * K) ^ cm))
    (hfq' : ∀ w, lqNorm (2 * q - 1) (fun x => ENNReal.ofReal (faceSum w (E.mass x))) E.law ≤
      ENNReal.ofReal ((2 * K) ^ cm'))
    (h0 : ∑ u : FacePlace d n, ∫⁻ x, ENNReal.ofReal (E.mass x (0, u)) *
        (E.transpose.walk t x).prob (0, u) (exitSet ((τ * rt) • A) (0, u)) ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ cE * T ^ (-w₀))) :
    let R : ℝ := 4 * (2 * K) ^ C₂E * T ^ a
    lqNorm q (fun x =>
        ENNReal.ofReal (9 * τ ^ 2 * rt ^ 2 * vecNormSq (A *ᵥ p)) *
            ∑ w ∈ cellsIn x₀ ((4 * τ * rt) • A), ENNReal.ofReal (faceSum w (E.mass x)) +
          ENNReal.ofReal (vecNormSq p * ((d : ℝ) * R ^ 2)) *
            exitSum E t ((τ * rt) • A)
              (Finset.Icc (W8.cellBoxLo x₀ R) (W8.cellBoxHi x₀ R)) x +
          ENNReal.ofReal (vecNormSq p * (d : ℝ) * 2 ^ (2 * d + 4) * cR * t ^ (2 * d + 4) *
              (R ^ 2)⁻¹ * 3 ^ (2 * d)) * farSum E z₀ x) E.law ≤
      ENNReal.ofReal
        ((9 * (4 * ((d : ℝ) + 1)) ^ d * CompactK10.ballVol d + d * 3 ^ d * 4 ^ (d + 2) +
            d * 2 ^ (2 * d + 4) * cR * 3 ^ (2 * d) * (W8.latticeSum d).toReal) *
          (2 * K) ^ (C₂E * (d + 2) + (cE / (2 * q) + cm') + cm) *
          (τ ^ (d + 2) * (t * eS) * (rt ^ d * A.det))) := by
  intro R
  have hq0 : 0 < q := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have hbv := CompactK10.ballVol_nonneg d
  set L : ℝ := (W8.latticeSum d).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  set A1 : ℝ := 9 * (4 * ((d : ℝ) + 1)) ^ d * CompactK10.ballVol d with hA1
  have hA10 : 0 ≤ A1 := by positivity
  set A2 : ℝ := d * 3 ^ d * 4 ^ (d + 2) with hA2
  set A3 : ℝ := d * 2 ^ (2 * d + 4) * cR * 3 ^ (2 * d) * L with hA3
  have hA20 : 0 ≤ A2 := by positivity
  have hA30 : 0 ≤ A3 := by positivity
  set X2 : ℝ := C₂E * (d + 2) + (cE / (2 * q) + cm') with hX2
  have hX20 : 0 ≤ X2 := by positivity
  set X : ℝ := X2 + cm with hXd
  set Vt : ℝ := rt ^ d * A.det with hVtd
  have hP1 : 1 ≤ (2 * K) ^ C₂E := Real.one_le_rpow h2K1 hX
  have ha0 : 0 ≤ a := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hTa1 : 1 ≤ T ^ a := Real.one_le_rpow hT ha0
  have hTaR : T ^ a ≤ R := le_mul_of_one_le_left (by positivity) (by linarith)
  have hR4 : 4 ≤ R := by
    change 4 ≤ 4 * (2 * K) ^ C₂E * T ^ a
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hP1 hTa1)
  have hpn := vecNormSq_nonneg p
  have hAp := vecNormSq_nonneg (A *ᵥ p)
  set N := cellsIn x₀ ((4 * τ * rt) • A) with hN
  set Q := Finset.Icc (W8.cellBoxLo x₀ R) (W8.cellBoxHi x₀ R) with hQ
  set S1 : Sample d S → ℝ≥0∞ := fun x =>
    ∑ w ∈ N, ENNReal.ofReal (faceSum w (E.mass x)) with hS1
  set c1 : ℝ := 9 * τ ^ 2 * rt ^ 2 * vecNormSq (A *ᵥ p) with hc1
  set c2 : ℝ := vecNormSq p * ((d : ℝ) * R ^ 2) with hc2
  set c3 : ℝ := vecNormSq p * (d : ℝ) * 2 ^ (2 * d + 4) * cR * t ^ (2 * d + 4) *
    (R ^ 2)⁻¹ * 3 ^ (2 * d) with hc3
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  have hc30 : 0 ≤ c3 := by positivity
  have hS1m : Measurable S1 := Finset.measurable_sum _ fun w _ =>
    W8.measurable_ofReal_faceSum_mass hE w
  have hzEm := measurable_exitSum hE hG t ((τ * rt) • A) Q
  have hS3m := measurable_farSum hE z₀
  -- near
  have hNcard : (N.card : ℝ) ≤ (4 * ((d : ℝ) + 1)) ^ d * τ ^ d * Vt *
      CompactK10.ballVol d := card_cellsIn_le hd hframe hrad1 hτ x₀
  have hn1 : lqNorm q S1 E.law ≤ ENNReal.ofReal
      (((4 * ((d : ℝ) + 1)) ^ d * τ ^ d * Vt * CompactK10.ballVol d) * (2 * K) ^ cm) :=
    (lqNorm_sum_faceSum_le hE hq N hfq).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hNcard (by positivity)))
  have hnear : lqNorm q (fun x => ENNReal.ofReal c1 * S1 x) E.law ≤ ENNReal.ofReal
      (A1 * (2 * K) ^ cm * (τ ^ (d + 2) * (t * eS) * Vt)) := by
    rw [lqNorm_const_mul hq0 ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl hn1).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hc10]
    refine congrArg _ ?_
    have e1 : c1 = 9 * τ ^ 2 * (t * eS) := by
      rw [hc1, ← hrt2]
      ring
    rw [e1, hA1, pow_add]
    ring
  -- middle
  have hQcard : (Q.card : ℝ) ≤ (3 * R) ^ d :=
    (W8.card_cellBox x₀ (by linarith)).trans
      (pow_le_pow_left₀ (by linarith) (by linarith) d)
  have hzEq : lqNorm q (exitSum E t ((τ * rt) • A) Q) E.law ≤ ENNReal.ofReal ((3 * R) ^ d *
      ((2 * K) ^ (cE / (2 * q) + cm') * T ^ (-w₀ / (2 * q)))) :=
    (lqNorm_exitSum_le hd hE hG ht0 hq hK hT0 hcm' ((τ * rt) • A) Q h0 hfq').trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hQcard (by positivity)))
  have hmid : lqNorm q (fun x => ENNReal.ofReal c2 * exitSum E t ((τ * rt) • A) Q x) E.law ≤
      ENNReal.ofReal (A2 * (2 * K) ^ X2 * (t * eS)) := by
    rw [lqNorm_const_mul hq0 ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl hzEq).trans ?_
    rw [← ENNReal.ofReal_mul hc20]
    refine ENNReal.ofReal_le_ofReal ?_
    exact mid_arith (R0 := 4) (X := C₂E) (a := a) (d := d) hK hT heS ht hpN
      rfl rfl (by norm_num) hw₀ hq
  -- far
  have hS3q : lqNorm q (farSum E z₀) E.law ≤ ENNReal.ofReal (L * (2 * K) ^ cm) :=
    lqNorm_farSum_le hE hq z₀ hfq
  have hfar : lqNorm q (fun x => ENNReal.ofReal c3 * farSum E z₀ x) E.law ≤
      ENNReal.ofReal (A3 * (2 * K) ^ cm * (t * eS)) := by
    rw [lqNorm_const_mul hq0 ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl hS3q).trans ?_
    rw [← ENNReal.ofReal_mul hc30]
    refine ENNReal.ofReal_le_ofReal ?_
    exact far_arith (a := a) (d := d) hK hT heS ht htT hpn hpN rfl hTaR ha hcR hL0
  -- the sum
  have hcmX : (2 * K) ^ cm ≤ (2 * K) ^ X :=
    Real.rpow_le_rpow_of_exponent_le h2K1 (by rw [hXd]; linarith)
  have hX2X : (2 * K) ^ X2 ≤ (2 * K) ^ X :=
    Real.rpow_le_rpow_of_exponent_le h2K1 (by rw [hXd]; linarith)
  set Ybig : ℝ := τ ^ (d + 2) * (t * eS) * Vt with hYbig
  have hτp : 1 ≤ τ ^ (d + 2) := one_le_pow₀ hτ
  have hte : 0 ≤ t * eS := mul_nonneg ht0.le heS
  have hVt0 : 0 ≤ Vt := by linarith
  have hYbig0 : 0 ≤ Ybig := by
    have : 0 ≤ τ := by linarith
    positivity
  have hteY : t * eS ≤ Ybig :=
    (le_mul_of_one_le_left hte hτp).trans
      (le_mul_of_one_le_right (mul_nonneg (by linarith) hte) hVt)
  refine (lqNorm_add_le hq ((hS1m.const_mul _).add (hzEm.const_mul _)).aemeasurable
    (hS3m.const_mul _).aemeasurable).trans ?_
  refine (add_le_add ((lqNorm_add_le hq (hS1m.const_mul _).aemeasurable
    (hzEm.const_mul _).aemeasurable).trans (add_le_add hnear hmid)) hfar).trans ?_
  have h1 : 0 ≤ A1 * (2 * K) ^ cm * Ybig := by
    have : 0 ≤ (2 * K) ^ cm := Real.rpow_nonneg (by linarith) _
    positivity
  have h2 : 0 ≤ A2 * (2 * K) ^ X2 * (t * eS) := by
    have : 0 ≤ (2 * K) ^ X2 := Real.rpow_nonneg (by linarith) _
    positivity
  have h3 : 0 ≤ A3 * (2 * K) ^ cm * (t * eS) := by
    have : 0 ≤ (2 * K) ^ cm := Real.rpow_nonneg (by linarith) _
    positivity
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : A1 * (2 * K) ^ cm * Ybig ≤ A1 * (2 * K) ^ X * Ybig :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcmX hA10) hYbig0
  have h5 : A2 * (2 * K) ^ X2 * (t * eS) ≤ A2 * (2 * K) ^ X * Ybig :=
    mul_le_mul (mul_le_mul_of_nonneg_left hX2X hA20) hteY hte
      (mul_nonneg hA20 (Real.rpow_nonneg (by linarith) _))
  have h6 : A3 * (2 * K) ^ cm * (t * eS) ≤ A3 * (2 * K) ^ X * Ybig :=
    mul_le_mul (mul_le_mul_of_nonneg_left hcmX hA30) hteY hte
      (mul_nonneg hA30 (Real.rpow_nonneg (by linarith) _))
  exact (add_le_add (add_le_add h4 h5) h6).trans_eq (by ring)

/-- The product of the energy and the sum over the starts. -/
theorem final_arith {K T t τ ε δ e U r rt detA CPi Asum cZ X K0 : ℝ} {d : ℕ} (hK : 1 ≤ K)
    (hT : 1 ≤ T) (ht : 0 < t) (hr : 0 < r) (hrt : 0 < rt) (hU : 0 < U) (hdetA : 0 < detA)
    (he : 0 ≤ e) (hrt2 : rt ^ 2 = t / U) (hτ : τ = T ^ ε) (hε : ε * (d + 4) = δ) (hε0 : 0 ≤ ε)
    (hK0 : K0 = 12 * CPi * Asum) (hK00 : 0 ≤ K0) :
    2 * t⁻¹ * ((6 * (CPi / (r ^ d * detA)) * ((2 * K) ^ cZ * T ^ ε)) *
        (Asum * (2 * K) ^ X * (τ ^ (d + 2) * (t * e) * (rt ^ d * detA)))) ≤
      ((2 * K) ^ ((cZ + X + K0) / 2) * T ^ δ) ^ 2 *
        (e * (t / (U * r ^ 2)) ^ (d / 2 : ℝ)) := by
  have h2K : (0 : ℝ) < 2 * K := by linarith
  have hT0 : 0 < T := by linarith
  have hrtd : (t / (U * r ^ 2)) ^ (d / 2 : ℝ) = rt ^ d / r ^ d := by
    have h1 : t / (U * r ^ 2) = (rt / r) ^ 2 := by
      rw [div_pow, hrt2, div_div]
    rw [h1, ← Real.rpow_natCast (rt / r) 2, ← Real.rpow_mul (by positivity), ← div_pow,
      ← Real.rpow_natCast (rt / r) d]
    congr 1
    push_cast
    ring
  set Y2 : ℝ := e * (t / (U * r ^ 2)) ^ (d / 2 : ℝ) with hY2
  have hY20 : 0 ≤ Y2 := mul_nonneg he (Real.rpow_nonneg (by positivity) _)
  have h1 : 2 * t⁻¹ * ((6 * (CPi / (r ^ d * detA)) * ((2 * K) ^ cZ * T ^ ε)) *
      (Asum * (2 * K) ^ X * (τ ^ (d + 2) * (t * e) * (rt ^ d * detA)))) =
        K0 * ((2 * K) ^ cZ * (2 * K) ^ X) * (T ^ ε * τ ^ (d + 2)) * Y2 := by
    rw [hY2, hrtd, hK0]
    have := ht.ne'
    have := hdetA.ne'
    have := hr.ne'
    field_simp
    ring
  have h2 : T ^ ε * τ ^ (d + 2) ≤ (T ^ δ) ^ 2 := by
    rw [hτ, ← Real.rpow_mul_natCast hT0.le, ← Real.rpow_add hT0,
      ← Real.rpow_mul_natCast hT0.le]
    refine Real.rpow_le_rpow_of_exponent_le hT ?_
    push_cast
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have h4 : K0 * ((2 * K) ^ cZ * (2 * K) ^ X) ≤ ((2 * K) ^ ((cZ + X + K0) / 2)) ^ 2 := by
    have h5 : K0 ≤ (2 * K) ^ K0 := W8.le_two_mul_rpow_self hK00 hK
    have h6 : ((2 * K) ^ ((cZ + X + K0) / 2)) ^ 2 =
        (2 * K) ^ cZ * (2 * K) ^ X * (2 * K) ^ K0 := by
      rw [← Real.rpow_mul_natCast h2K.le, ← Real.rpow_add h2K, ← Real.rpow_add h2K]
      congr 1
      push_cast
      ring
    rw [h6, mul_comm K0]
    exact mul_le_mul_of_nonneg_left h5 (mul_nonneg (Real.rpow_nonneg h2K.le _)
      (Real.rpow_nonneg h2K.le _))
  have hTε : 0 ≤ T ^ ε * τ ^ (d + 2) := by
    rw [hτ]
    have := Real.rpow_nonneg hT0.le ε
    positivity
  rw [h1, mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h4 h2 hTε (sq_nonneg _)) hY20

end HDHC.H7
