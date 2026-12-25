module

public import HDHC.Statements.Three.ConditionalCompletion
public import HDHC.Statements.Three.FirstSizeVariance
public import HDHC.Statements.Three.InteriorProjection
public import HDHC.Statements.Three.LayerChange
public import HDHC.Statements.Three.UnitTestSize
public import HDHC.Defs.SanityLinear
public import Mathlib.Analysis.Matrix.Order

/-!
# The variance of a unit test at the first size

The variance is the one of the projection on the interiors plus half the mean square of the change
of the layers; the mean square is bounded by the first moment, averaged over the phases, and a high
moment.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal MatrixOrder

namespace HDHC

theorem sq_le_mul_add_rpow {Λ q y : ℝ} (hΛ : 0 < Λ) (hq : 0 ≤ q) (hy : 0 ≤ y) :
    y ^ 2 ≤ Λ * y + Λ ^ (-q) * y ^ (2 + q) := by
  have h2 : 0 ≤ Λ ^ (-q) * y ^ (2 + q) := by positivity
  rcases le_total y Λ with h | h
  · nlinarith [mul_le_mul_of_nonneg_right h hy]
  · have hy' : 0 < y := hΛ.trans_le h
    have h3 : Λ ^ (-q) * y ^ (2 + q) = y ^ 2 * (y / Λ) ^ q := by
      rw [Real.rpow_add hy', Real.div_rpow hy hΛ.le, Real.rpow_neg hΛ.le, Real.rpow_two]
      ring
    have h4 : 1 ≤ (y / Λ) ^ q := Real.one_le_rpow ((one_le_div hΛ).2 h) hq
    rw [h3]
    nlinarith [mul_nonneg hΛ.le hy, mul_le_mul_of_nonneg_left h4 (sq_nonneg y)]

section Pair

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {γ : Measure (Ω × Ω)} {f : Ω → ℝ}

/-- The mean square of a difference by the first moment and a moment of order `2 + q`. -/
theorem lintegral_sq_sub_le {Λ q : ℝ} (hΛ : 0 < Λ) (hq : 0 ≤ q) (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal ((f x.1 - f x.2) ^ 2) ∂γ ≤
      ENNReal.ofReal Λ * ∫⁻ x, ENNReal.ofReal |f x.1 - f x.2| ∂γ +
        ENNReal.ofReal (Λ ^ (-q)) * ∫⁻ x, ENNReal.ofReal |f x.1 - f x.2| ^ (2 + q) ∂γ := by
  have hm : Measurable fun x : Ω × Ω => ENNReal.ofReal |f x.1 - f x.2| :=
    (continuous_abs.measurable.comp
      ((hf.comp measurable_fst).sub (hf.comp measurable_snd))).ennreal_ofReal
  rw [← lintegral_const_mul _ hm, ← lintegral_const_mul _ (hm.pow_const _),
    ← lintegral_add_left (hm.const_mul _)]
  refine lintegral_mono fun x => ?_
  have h0 := abs_nonneg (f x.1 - f x.2)
  rw [ENNReal.ofReal_rpow_of_nonneg h0 (by linarith), ← ENNReal.ofReal_mul hΛ.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← sq_abs]
  exact ENNReal.ofReal_le_ofReal (sq_le_mul_add_rpow hΛ hq h0)

/-- A moment of the difference by the moment of the two parts, which have the same law. -/
theorem lintegral_rpow_sub_le {p : ℝ} (hp : 1 ≤ p) (hf : Measurable f)
    (h₁ : γ.map Prod.fst = Q) (h₂ : γ.map Prod.snd = Q) :
    ∫⁻ x, ENNReal.ofReal |f x.1 - f x.2| ^ p ∂γ ≤
      2 ^ p * ∫⁻ x, ENNReal.ofReal |f x| ^ p ∂Q := by
  have hg : Measurable fun x => ENNReal.ofReal |f x| ^ p :=
    (continuous_abs.measurable.comp hf).ennreal_ofReal.pow_const _
  have e₁ : ∫⁻ x, ENNReal.ofReal |f x.1| ^ p ∂γ = ∫⁻ x, ENNReal.ofReal |f x| ^ p ∂Q := by
    rw [← h₁, lintegral_map hg measurable_fst]
  have e₂ : ∫⁻ x, ENNReal.ofReal |f x.2| ^ p ∂γ = ∫⁻ x, ENNReal.ofReal |f x| ^ p ∂Q := by
    rw [← h₂, lintegral_map hg measurable_snd]
  calc ∫⁻ x, ENNReal.ofReal |f x.1 - f x.2| ^ p ∂γ
      ≤ ∫⁻ x, 2 ^ (p - 1) *
          (ENNReal.ofReal |f x.1| ^ p + ENNReal.ofReal |f x.2| ^ p) ∂γ := by
        refine lintegral_mono fun x => ?_
        refine le_trans ?_ (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (abs_sub _ _)) (by linarith)
    _ = 2 ^ (p - 1) * (2 * ∫⁻ x, ENNReal.ofReal |f x| ^ p ∂Q) := by
        have m₁ : Measurable fun x : Ω × Ω => ENNReal.ofReal |f x.1| ^ p := hg.comp measurable_fst
        have m₃ : Measurable fun x : Ω × Ω =>
            ENNReal.ofReal |f x.1| ^ p + ENNReal.ofReal |f x.2| ^ p :=
          m₁.add (hg.comp measurable_snd)
        rw [lintegral_const_mul _ m₃, lintegral_add_left m₁, e₁, e₂, two_mul]
    _ = 2 ^ p * ∫⁻ x, ENNReal.ofReal |f x| ^ p ∂Q := by
        rw [← mul_assoc]
        congr 1
        nth_rewrite 2 [← ENNReal.rpow_one 2]
        rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, sub_add_cancel]

end Pair

/-- The arithmetic of AC19d. The numbers are `s = (e V_r / V_S)^{1/2}` and `u = √U / l ≥ 1 / T`; the
first moment is at most `k^a T^{δ/2} u s`, and the moment of order `p = 2 + 4/δ` is at most
`(2 k^b T^{1/p} s)^p`. -/
theorem layer_arith {k T δ a b s u : ℝ} {X Y Z : ℝ≥0∞} (hk : 2 ≤ k) (hT : 1 ≤ T) (hδ : 0 < δ)
    (hs : 0 ≤ s) (hu : T⁻¹ ≤ u) (_hb : 0 ≤ b)
    (hX : X ≤ ENNReal.ofReal (k ^ a * T ^ (δ / 2) * (u * s)))
    (hY : Y ≤ ENNReal.ofReal ((2 * (k ^ b * T ^ (1 / (2 + 4 / δ)) * s)) ^ (2 + 4 / δ)))
    (hZ : ∀ Λ : ℝ, 0 < Λ → Z ≤ ENNReal.ofReal Λ * X + ENNReal.ofReal (Λ ^ (-(4 / δ))) * Y) :
    Z ≤ ENNReal.ofReal (2 * (k ^ max a ((1 + b) * (2 + 4 / δ)) * T ^ δ * (u * s ^ 2))) := by
  have hT0 : 0 < T := one_pos.trans_le hT
  have hk0 : 0 < k := by linarith
  have hu0 : 0 < u := (inv_pos.2 hT0).trans_le hu
  set p := 2 + 4 / δ with hp
  have hq : 0 < 4 / δ := by positivity
  have hp2 : 2 < p := by rw [hp]; linarith
  have hp0 : 0 < p := by linarith
  rcases hs.eq_or_lt with rfl | hs0
  · have hX0 : X = 0 := by simpa using hX
    have hY0 : Y = 0 := by simpa [Real.zero_rpow hp0.ne'] using hY
    simpa [hX0, hY0] using hZ 1 one_pos
  have hΛ : 0 < T ^ (δ / 2) * s := by positivity
  refine (hZ _ hΛ).trans ?_
  refine le_trans (b := ENNReal.ofReal (T ^ (δ / 2) * s) *
    ENNReal.ofReal (k ^ a * T ^ (δ / 2) * (u * s)) + ENNReal.ofReal
      ((T ^ (δ / 2) * s) ^ (-(4 / δ))) *
        ENNReal.ofReal ((2 * (k ^ b * T ^ (1 / p) * s)) ^ p)) (by gcongr) ?_
  rw [← ENNReal.ofReal_mul hΛ.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (add_le_add ?_ ?_).trans_eq (two_mul _).symm
  · have h1 : T ^ (δ / 2) * s * (k ^ a * T ^ (δ / 2) * (u * s)) = k ^ a * T ^ δ * (u * s ^ 2) := by
      have : T ^ δ = T ^ (δ / 2) * T ^ (δ / 2) := by rw [← Real.rpow_add hT0]; ring_nf
      rw [this]; ring
    rw [h1]
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ k) (le_max_left a ((1 + b) * p))
    gcongr
  · have h2 : (T ^ (δ / 2) * s) ^ (-(4 / δ)) * (2 * (k ^ b * T ^ (1 / p) * s)) ^ p =
        2 ^ p * k ^ (b * p) * T⁻¹ * s ^ 2 := by
      have e1 : (T ^ (δ / 2)) ^ (-(4 / δ)) = T ^ (-2 : ℝ) := by
        rw [← Real.rpow_mul hT0.le]; congr 1; field_simp; norm_num
      have e2 : (T ^ (1 / p)) ^ p = T := by
        rw [← Real.rpow_mul hT0.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      have e3 : s ^ (-(4 / δ)) * s ^ p = s ^ 2 := by
        rw [← Real.rpow_add hs0, hp, ← Real.rpow_two]; congr 1; ring
      have e4 : T ^ (-2 : ℝ) * T = T⁻¹ := by
        rw [← Real.rpow_add_one hT0.ne', ← Real.rpow_neg_one]; norm_num
      rw [Real.mul_rpow (by positivity) hs, Real.mul_rpow (by norm_num) (by positivity),
        Real.mul_rpow (by positivity) hs, Real.mul_rpow (by positivity) (by positivity), e1, e2,
        ← Real.rpow_mul hk0.le, ← e3, ← e4]
      ring
    rw [h2]
    have h3 : (2 : ℝ) ^ p * k ^ (b * p) ≤ k ^ max a ((1 + b) * p) := by
      calc (2 : ℝ) ^ p * k ^ (b * p) ≤ k ^ p * k ^ (b * p) := by gcongr
        _ = k ^ ((1 + b) * p) := by rw [← Real.rpow_add hk0]; ring_nf
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
    calc 2 ^ p * k ^ (b * p) * T⁻¹ * s ^ 2 ≤ k ^ max a ((1 + b) * p) * u * s ^ 2 := by gcongr
      _ = k ^ max a ((1 + b) * p) * 1 * (u * s ^ 2) := by ring
      _ ≤ _ := by gcongr; exact Real.one_le_rpow hT hδ.le

/-- AC19d. -/
theorem FirstSizeVariance_of (h₁ : InteriorProjection.Stmt) (h₂ : UnitTestSize.Stmt)
    (h₃ : LayerChange.Stmt) (h₄ : ConditionalCompletion.Stmt) : FirstSizeVariance.Stmt := by
  intro d 𝔟 E₀ β e m₀ c E M hstd s Ce prof δ hδ
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ d 𝔟 E₀ β e m₀ c E M hstd s Ce prof δ hδ
  obtain ⟨prof₂, h₂⟩ := h₂ d 𝔟 E₀ β e m₀ c E M hstd s
  obtain ⟨C₃, hC₃, h₃⟩ := h₃ d 𝔟 E₀ β e m₀ c E M hstd s Ce (δ / 2) (half_pos hδ)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2 + 4 / δ := ⟨_, rfl⟩
  have hq : 0 < 4 / δ := by positivity
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = |prof₂ p (1 / p)| := ⟨_, rfl⟩
  refine ⟨max C₁ (max C₃ ((1 + b) * p)), hC₁.trans (le_max_left _ _), ?_⟩
  intro n S _ _ V K F m κ₀ t side χ bb hset r T W l H hl hlT hH hHit x₀ v he
  have hK : 2 ≤ 2 * K := by linarith [hset.one_lt]
  have hU : 1 ≤ F.U := hset.level.level.one_le
  have hT : 1 ≤ T := Real.one_le_rpow (by nlinarith) (by linarith [hstd.one_le_range])
  have hprob : IsProbabilityMeasure V.law := hset.level.cellEnv.isProbabilityMeasure
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have ht0 : 0 ≤ t := le_trans (by positivity) hset.le_time
  obtain ⟨hfm, hsize⟩ := h₂ n S V K F m κ₀ t side χ bb hset x₀ v
  have hproj := h₁ n S V K F m κ₀ t side χ bb hset l H hl hlT hH hHit x₀ v he
  have hlayer := h₃ n S V K F m κ₀ t side χ bb hset l hl hlT x₀ v he
  set f := W.observe F.U v t (F.unitTest r χ x₀ bb) with hf
  set y : ℝ := (t / (F.U * r ^ 2)) ^ (d / 2 : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  have he0 : 0 ≤ F.slopeSq v := div_nonneg (vecNormSq_nonneg _) (by linarith)
  set σ : ℝ := √(F.slopeSq v * y) with hσ
  have hσ2 : σ ^ 2 = F.slopeSq v * y := Real.sq_sqrt (by positivity)
  -- the moment of order `p`
  have hmom : ∫⁻ x, ENNReal.ofReal |f x| ^ p ∂V.law ≤
      ENNReal.ofReal (((2 * K) ^ b * T ^ (1 / p) * σ) ^ p) := by
    have h := hsize p (1 / p) hp1 (by positivity)
    rw [lqNorm, lossFactor, ← ENNReal.ofReal_mul (by positivity)] at h
    have h' := ENNReal.rpow_le_rpow h hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le] at h'
    refine h'.trans (ENNReal.ofReal_le_ofReal ?_)
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2 * K) 
      (hb ▸ le_abs_self (prof₂ p (1 / p)))
    gcongr
  have hL2 : MemLp f 2 V.law := by
    have hLp : MemLp f (ENNReal.ofReal p) V.law := by
      refine memLp_iff.2 ?_
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hp0) ENNReal.ofReal_ne_top
        hfm.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
      simp only [← ofReal_norm, Real.norm_eq_abs]
      exact hmom.trans_lt ENNReal.ofReal_lt_top
    refine hLp.mono_exponent ?_
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- a completion for every phase
  have hgm : ∀ a : Fin d → ℤ, Measurable fun x : Sample d S => gridData l a x := fun a =>
    Measurable.of_eval fun j => Measurable.of_eval fun i => measurable_pi_apply i.1
  choose γ hγ₁ hγ₂ hγ₃ hγ₄ using fun a : Fin d → Fin l =>
    h₄ (Sample d S) (∀ j : Fin d → ℤ, gridInterior l (fun i => (a i : ℤ)) j → S) V.law
      (gridData l fun i => (a i : ℤ)) (hgm _)
  have hav := hlayer γ fun a => ⟨hγ₁ a, hγ₂ a, hγ₃ a⟩
  have hcard : (Finset.univ : Finset (Fin d → Fin l)).card = l ^ d := by simp
  have hN0 : ((l : ℝ≥0∞) ^ d) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : l ≠ 0))
  have hN1 : ((l : ℝ≥0∞) ^ d) ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top l)
  have hmean : ∀ A : ℝ≥0∞, ((l : ℝ≥0∞) ^ d)⁻¹ * ∑ _a : Fin d → Fin l, A = A := fun A => by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc,
      ENNReal.inv_mul_cancel hN0 hN1, one_mul]
  set Z := ((l : ℝ≥0∞) ^ d)⁻¹ * ∑ a, ∫⁻ x, ENNReal.ofReal ((f x.1 - f x.2) ^ 2) ∂γ a with hZ
  have hZle : Z ≤ ENNReal.ofReal
      (2 * ((2 * K) ^ max C₃ ((1 + b) * p) * T ^ δ * (√F.U / l * σ ^ 2))) := by
    rw [hp]
    refine layer_arith (X := ((l : ℝ≥0∞) ^ d)⁻¹ * ∑ a, ∫⁻ x, ENNReal.ofReal |f x.1 - f x.2| ∂γ a)
      (Y := ENNReal.ofReal ((2 * ((2 * K) ^ b * T ^ (1 / p) * σ)) ^ p)) hK hT hδ
      (Real.sqrt_nonneg _) ?_ (hb ▸ abs_nonneg _) ?_ (by rw [hp]) fun Λ hΛ => ?_
    · rw [inv_eq_one_div]
      exact div_le_div₀ (Real.sqrt_nonneg _) (Real.one_le_sqrt.2 hU) hl0 hlT
    · refine hav.trans (le_of_eq ?_)
      rw [lossFactor, ← ENNReal.ofReal_mul (by positivity)]
    · rw [mul_left_comm, Finset.mul_sum, ← hmean (ENNReal.ofReal (Λ ^ (-(4 / δ))) * _), ← mul_add,
        ← Finset.sum_add_distrib]
      refine mul_le_mul_right (Finset.sum_le_sum fun a _ => ?_) _
      refine (lintegral_sq_sub_le hΛ hq.le hfm).trans (add_le_add_right (mul_le_mul_right ?_ _) _)
      rw [← hp]
      refine (lintegral_rpow_sub_le hp1 hfm (hγ₁ a) (hγ₂ a)).trans ?_
      rw [Real.mul_rpow (by norm_num) (by positivity), ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le, ENNReal.ofReal_ofNat]
      exact mul_le_mul_right hmom _
  -- the average of the identity for the variance
  set A := lossFactor K T C₁ δ * ENNReal.ofReal (F.slopeSq v * (H / (r ^ d * F.A.det))) with hA
  have hvar : evariance f V.law ≤ A + 2⁻¹ * Z := by
    rw [← hmean (evariance f V.law), ← hmean A, hZ, mul_left_comm, Finset.mul_sum (a := 2⁻¹),
      ← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_right (Finset.sum_le_sum fun a _ => ?_) _
    rw [hγ₄ a f hfm hL2]
    exact add_le_add_left (hproj _) _
  refine hvar.trans ?_
  have h2 : 2⁻¹ * Z ≤ ENNReal.ofReal
      ((2 * K) ^ max C₃ ((1 + b) * p) * T ^ δ * (√F.U / l * σ ^ 2)) := by
    refine (mul_le_mul_right hZle _).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  refine (add_le_add_right h2 _).trans ?_
  have hmax : ∀ {i : ℝ}, i ≤ max C₁ (max C₃ ((1 + b) * p)) →
      (2 * K) ^ i ≤ (2 * K) ^ max C₁ (max C₃ ((1 + b) * p)) := fun h =>
    Real.rpow_le_rpow_of_exponent_le (by linarith) h
  have hX0 : 0 ≤ F.slopeSq v * (√F.U / l * y) := by positivity
  rw [hA, lossFactor, lossFactor, mul_add, hσ2]
  refine le_trans (add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (hmax (le_max_left _ _)) (by positivity))) _)
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hmax (le_max_right _ _)) (by positivity)) (by positivity)))) ?_
  have hdet : 0 ≤ F.A.det :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg F.M)).det_nonneg
  have hr : 0 ≤ r := by
    have : 0 ≤ opNorm F.M := norm_nonneg _
    have : 0 < K := by linarith
    have : 0 < F.U := by linarith
    simp only [r, Level.radius]
    positivity
  have hX1 : 0 ≤ F.slopeSq v * (H / (r ^ d * F.A.det)) := by positivity
  rw [ENNReal.ofReal_add hX1 hX0, mul_add]
  refine add_le_add_right (le_of_eq ?_) _
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

end HDHC
