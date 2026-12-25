module

public import HDHC.Statements.Compact.GoodPatches
public import HDHC.Proofs.Compact.GoodPatches.Counting
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# The good event

Proof of `GoodPatches.Stmt`: a union bound over the patches near the ball and the cells near their
supports, with Markov's inequality for a high moment.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK5

open CompactK2

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

/-- Markov's inequality for a moment: if the threshold is larger than the norm by the losses, the
probability is at most `T^{-m}`. -/
theorem measure_lt_le_of_lqNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℝ≥0∞}
    (hZ : Measurable Z) {q K T p C δ η m : ℝ} (hq : 0 < q) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hC : p ≤ C) (hm : m ≤ (δ - η) * q) (h : lqNorm q Z μ ≤ lossFactor K T p η) :
    μ {x | lossFactor K T C δ < Z x} ≤ ENNReal.ofReal (T ^ (-m)) := by
  have hK0 : (0 : ℝ) < 2 * K := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  set t : ℝ := (2 * K) ^ C * T ^ δ with ht
  have ht0 : 0 < t := by positivity
  have h1 : μ {x | lossFactor K T C δ < Z x} ≤ μ {x | ENNReal.ofReal t ^ q ≤ Z x ^ q} :=
    measure_mono fun x (hx : lossFactor K T C δ < Z x) => ENNReal.rpow_le_rpow hx.le hq.le
  have h2 := meas_ge_le_lintegral_div (μ := μ) (f := fun x => Z x ^ q)
    (ε := ENNReal.ofReal t ^ q) (hZ.pow_const q).aemeasurable
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ht0) ENNReal.ofReal_ne_top).ne'
    (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
  have h3 : ∫⁻ x, Z x ^ q ∂μ ≤ ENNReal.ofReal (((2 * K) ^ p * T ^ η) ^ q) := by
    have h4 := ENNReal.rpow_le_rpow h hq.le
    rw [lqNorm, one_div, ENNReal.rpow_inv_rpow hq.ne', lossFactor,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le] at h4
    exact h4
  refine h1.trans (h2.trans ((ENNReal.div_le_div_right h3 _).trans ?_))
  rw [ENNReal.ofReal_rpow_of_pos ht0, ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).2 ?_)
  have h5 : (2 * K) ^ p * T ^ η ≤ (2 * K) ^ C * T ^ (δ - (δ - η)) := by
    rw [sub_sub_cancel]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) hC)
      (by positivity)
  refine (Real.rpow_le_rpow (by positivity) h5 hq.le).trans ?_
  have h6 : (2 * K) ^ C * T ^ (δ - (δ - η)) = t * T ^ (-(δ - η)) := by
    rw [ht, mul_assoc, ← Real.rpow_add hT0, ← sub_eq_add_neg]
  rw [h6, Real.mul_rpow ht0.le (by positivity), mul_comm, ← Real.rpow_mul hT0.le]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hT ?_) (by positivity)
  linarith [show -(δ - η) * q = -((δ - η) * q) by ring]

/-- The moments of a weight do not depend on the cell. -/
theorem lintegral_weight_eq {𝔟 : CompactBase} {K : ℝ} {V : CellEnv d S} (hV : IsCellEnv 𝔟 K V)
    (z : Fin d → ℤ) (a : ℝ) :
    ∫⁻ x, ENNReal.ofReal (V.weight (x z)) ^ a ∂V.law =
      ∫⁻ x, ENNReal.ofReal (V.weight (x 0)) ^ a ∂V.law := by
  have hs : Measurable fun x : Sample d S => shiftSample z x :=
    Measurable.of_eval fun w => measurable_pi_apply (w + z)
  have hw : Measurable fun x : Sample d S => ENNReal.ofReal (V.weight (x 0)) ^ a :=
    (hV.measurable_weight.comp (measurable_pi_apply 0)).ennreal_ofReal.pow_const a
  conv_rhs => rw [← hV.stationary z, lintegral_map hw hs]
  simp only [shiftSample, zero_add]

theorem measurable_weight_apply {𝔟 : CompactBase} {K : ℝ} {V : CellEnv d S}
    (hV : IsCellEnv 𝔟 K V) (z : Fin d → ℤ) :
    Measurable fun x : Sample d S => ENNReal.ofReal (V.weight (x z)) :=
  (hV.measurable_weight.comp (measurable_pi_apply z)).ennreal_ofReal

/-- The tail of a power of one weight. -/
theorem measure_lt_weight_le {𝔟 : CompactBase} {K : ℝ} {V : CellEnv d S}
    (hV : IsCellEnv 𝔟 K V) (z : Fin d → ℤ) {a p C T δ m : ℝ} (hp : 0 < p)
    (hap : 1 ≤ a * p) (hK : 1 ≤ K) (hT : 1 ≤ T) (hC : 𝔟.moment (a * p) ≤ C) (hC0 : 0 ≤ C)
    (hp1 : 1 ≤ p) (hm : m ≤ δ * p) :
    V.law {x | lossFactor K T C δ < ENNReal.ofReal (V.weight (x z)) ^ a} ≤
      ENNReal.ofReal (T ^ (-m)) := by
  have hK0 : (0 : ℝ) < 2 * K := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  set t : ℝ := (2 * K) ^ C * T ^ δ with ht
  have ht0 : 0 < t := by positivity
  have h1 : V.law {x | lossFactor K T C δ < ENNReal.ofReal (V.weight (x z)) ^ a} ≤
      V.law {x | ENNReal.ofReal t ^ p ≤ ENNReal.ofReal (V.weight (x z)) ^ (a * p)} := by
    refine measure_mono fun x (hx : lossFactor K T C δ < _) => ?_
    simp only [Set.mem_ofPred_eq]
    rw [ENNReal.rpow_mul]
    exact ENNReal.rpow_le_rpow hx.le hp.le
  have h2 := meas_ge_le_lintegral_div (μ := V.law)
    (f := fun x => ENNReal.ofReal (V.weight (x z)) ^ (a * p)) (ε := ENNReal.ofReal t ^ p)
    ((measurable_weight_apply hV z).pow_const _).aemeasurable
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ht0) ENNReal.ofReal_ne_top).ne'
    (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
  have h3 := hV.moment (a * p) hap
  rw [← lintegral_weight_eq hV z] at h3
  refine h1.trans (h2.trans ((ENNReal.div_le_div_right h3 _).trans ?_))
  rw [ENNReal.ofReal_rpow_of_pos ht0, ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).2 ?_)
  have h4 : (2 * K) ^ 𝔟.moment (a * p) ≤ (2 * K) ^ (C * p) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith)
      (hC.trans (le_mul_of_one_le_right hC0 hp1))
  have h5 : t ^ p = (2 * K) ^ (C * p) * T ^ (δ * p) := by
    rw [ht, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hK0.le,
      ← Real.rpow_mul hT0.le]
  have h6 : 1 ≤ T ^ (-m) * T ^ (δ * p) := by
    rw [← Real.rpow_add hT0]
    exact Real.one_le_rpow hT (by linarith)
  rw [h5]
  calc (2 * K) ^ 𝔟.moment (a * p) ≤ (2 * K) ^ (C * p) * 1 := by rwa [mul_one]
    _ ≤ (2 * K) ^ (C * p) * (T ^ (-m) * T ^ (δ * p)) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = T ^ (-m) * ((2 * K) ^ (C * p) * T ^ (δ * p)) := by ring

theorem card_latticeBox (r : ℕ) (z : Fin d → ℤ) : (latticeBox r z).card = (2 * r + 1) ^ d := by
  rw [latticeBox, Pi.card_Icc]
  refine (Finset.prod_congr rfl (g := fun _ => 2 * r + 1) fun i _ => ?_).trans (by simp)
  rw [Int.card_Icc]
  omega

/-- A power `(c R)^d` with `R ≤ (2K)^M T^N` as a power of `2K` and a power of `T`. -/
theorem mul_pow_le_rpow {K T c M N x : ℝ} (hK : 1 ≤ K) (hT : 1 ≤ T) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (h : x ≤ c * ((2 * K) ^ M * T ^ N)) (d : ℕ) :
    x ^ d ≤ (2 * K) ^ ((c + M) * d) * T ^ (N * d) := by
  have hK0 : (0 : ℝ) < 2 * K := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have h1 : x ≤ (2 * K) ^ (c + M) * T ^ N := by
    refine h.trans ?_
    rw [Real.rpow_add hK0, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_two_mul_rpow hK hc) (by positivity)
  refine (pow_le_pow_left₀ hx h1 d).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (T ^ N), ← Real.rpow_mul hK0.le,
    ← Real.rpow_mul hT0.le]

end HDHC.CompactK5

namespace HDHC

open CompactK2 CompactK5

/-- **C3b**, the good event. -/
theorem GoodPatches.proof : GoodPatches.Stmt := by
  intro d 𝔟 E₀ β e hd hThr hsh c E G prof M δ a w r₀ hc hE hG hM hδ ha hw
  obtain ⟨C₀, hC₀, htwo⟩ := hThr.two_levels e c 0 hsh.quarter_le hsh.le_half hc
  have hE0 : 0 ≤ E := (hThr.nonneg e c).trans hE
  have hβ : 0 < β + 1 / 2 := by linarith [hsh.half_lt]
  have hϱ : 0 < patchMesh d := patchMesh_pos (by omega)
  have hdM : 0 ≤ (M : ℝ) * d := by positivity
  have hdβ : 0 ≤ (β + 1 / 2) * d := by positivity
  -- the exponents of the counts
  set A₁ : ℝ := 6 / patchMesh d + 1 with hA₁
  set A₂ : ℝ := 3 + √d with hA₂
  set B₁ : ℝ := (A₁ + M) * d with hB₁
  set Bc : ℝ := (A₂ + (G + (C₀ + E))) * d with hBc
  set Bb : ℝ := (2 * r₀ + 1 : ℝ) * d with hBb
  set m₁ : ℝ := M * d + w with hm₁
  set m₂ : ℝ := M * d + (β + 1 / 2) * d + w with hm₂
  -- the moments
  set q : ℝ := max 1 (2 * m₁ / δ) with hq
  set p : ℝ := max (max 1 a⁻¹) (m₂ / δ) with hp
  have hq1 : 1 ≤ q := le_max_left _ _
  have hp1 : 1 ≤ p := (le_max_left _ _).trans (le_max_left _ _)
  have hap : 1 ≤ a * p := by
    have h := (le_max_right 1 a⁻¹).trans (le_max_left (max 1 a⁻¹) (m₂ / δ))
    rw [← hp] at h
    have h2 := mul_le_mul_of_nonneg_left h ha.le
    rwa [mul_inv_cancel₀ ha.ne'] at h2
  have hmq : m₁ ≤ (δ - δ / 2) * q := by
    have h := (div_le_iff₀ hδ).1 (le_max_right 1 (2 * m₁ / δ))
    rw [← hq] at h
    nlinarith only [h]
  have hmp : m₂ ≤ δ * p := by
    have h := (div_le_iff₀ hδ).1 (le_max_right (max 1 a⁻¹) (m₂ / δ))
    rw [← hp] at h
    linarith
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hBc0 : 0 ≤ Bc := by positivity
  have hBb0 : 0 ≤ Bb := by positivity
  set C : ℝ := max (max (prof q (δ / 2)) (𝔟.moment (a * p))) 0 + (B₁ + Bc + Bb + 1) with hC
  have hC1 : prof q (δ / 2) ≤ C := by
    have := (le_max_left (prof q (δ / 2)) (𝔟.moment (a * p))).trans (le_max_left _ 0)
    linarith
  have hC2 : 𝔟.moment (a * p) ≤ C := by
    have := (le_max_right (prof q (δ / 2)) (𝔟.moment (a * p))).trans (le_max_left _ 0)
    linarith
  have hC3 : B₁ + Bc + Bb + 1 ≤ C := by
    have := le_max_right (max (prof q (δ / 2)) (𝔟.moment (a * p))) 0
    linarith
  have hC0' : 0 ≤ C := by linarith
  refine ⟨C, hC0', ?_⟩
  intro n S _ _ V K hn hK hV F hF Z T y₀ hUT hZ L
  have hK1 : 1 ≤ K := hK.le
  have hK0 : (0 : ℝ) < 2 * K := by linarith
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have hU : 1 ≤ F.U := hF.one_le
  have hT : 1 ≤ T := hU.trans hUT
  have hT0 : (0 : ℝ) < T := by linarith
  -- the radii of the ellipsoid
  have hrad : HasRadiusGE L 1 := by
    have h := (hThr.one_level β e c E hsh hc hE n S V K hn hK hV F hF).2.1
    refine hasRadiusGE_mono h zero_le_one ?_
    have h1 : (1 : ℝ) ≤ F.U ^ β := Real.one_le_rpow hU (by linarith [hsh.half_lt])
    have h2 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    nlinarith only [h1, h2]
  have hnorm : opNorm L ≤ (2 * K) ^ (C₀ + E) * T ^ (β + 1 / 2) :=
    ((htwo β E hsh hE n S V K hn hK hV F F hF rfl).2.2.2.2.2).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hUT hβ.le) (by positivity))
  -- the patches
  set R : ℝ := (2 * K * T) ^ M with hR
  have h2KT : 1 ≤ 2 * K * T := one_le_mul_of_one_le_of_one_le h2K hT
  have hR1 : 1 ≤ R := Real.one_le_rpow h2KT hM.le
  obtain ⟨Kf, hKf, hKc⟩ := exists_finset_patches_near (by omega : 1 ≤ d) hrad
    (by linarith : 0 < R) y₀
  have hKc' : (Kf.card : ℝ) ≤ (2 * K) ^ B₁ * T ^ (M * d) := by
    refine hKc.trans (mul_pow_le_rpow hK1 hT hA₁0 (by positivity) ?_ d)
    rw [← Real.mul_rpow hK0.le hT0.le, ← hR, hA₁]
    have h1 : 2 * (R + 2) / patchMesh d ≤ 6 / patchMesh d * R := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hϱ.le
    linarith
  -- the cells
  set Γ : ℝ := (2 * K) ^ G with hΓ
  have hΓ1 : 1 ≤ Γ := Real.one_le_rpow h2K hG
  choose Cf hCf hCc using fun k => exists_finset_patchCells hrad (by linarith : 0 < Γ) k
  have hCc' : ∀ k, ((Cf k).card : ℝ) ≤ (2 * K) ^ Bc * T ^ ((β + 1 / 2) * d) := by
    intro k
    refine (hCc k).trans (mul_pow_le_rpow hK1 hT hA₂0 ?_ ?_ d)
    · have := opNorm_nonneg' L
      positivity
    rw [Real.rpow_add hK0, ← hΓ, mul_assoc Γ, hA₂]
    set Lm : ℝ := (2 * K) ^ (C₀ + E) * T ^ (β + 1 / 2) with hLm
    have hLm1 : 1 ≤ Lm := one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow h2K (by linarith)) (Real.one_le_rpow hT hβ.le)
    have h1 : opNorm L * (Γ + √d / 2) ≤ Lm * (Γ + √d / 2) :=
      mul_le_mul_of_nonneg_right hnorm (by positivity)
    have h2 : 1 ≤ Γ * Lm := one_le_mul_of_one_le_of_one_le hΓ1 hLm1
    have h3 : √(d : ℝ) * Lm ≤ √d * (Γ * Lm) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hΓ1) (Real.sqrt_nonneg _)
    nlinarith only [h1, h2, h3]
  have hbox : ∀ z' : Fin d → ℤ, ((latticeBox r₀ z').card : ℝ) ≤ (2 * K) ^ Bb := by
    intro z'
    rw [card_latticeBox, hBb, Real.rpow_mul hK0.le, Real.rpow_natCast]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (le_two_mul_rpow hK1 (by positivity)) d
  -- the two tails
  have hZt : ∀ k, V.law {x | lossFactor K T C δ < Z k x} ≤ ENNReal.ofReal (T ^ (-m₁)) := by
    intro k
    refine measure_lt_le_of_lqNorm (hZ.measurable k) (by linarith : 0 < q) hK1 hT hC1 hmq ?_
    simpa using hZ.tame k q (δ / 2) hq1 (by linarith)
  have hWt : ∀ z, V.law {x | lossFactor K T C δ < ENNReal.ofReal (V.weight (x z)) ^ a} ≤
      ENNReal.ofReal (T ^ (-m₂)) := fun z =>
    measure_lt_weight_le hV z (by linarith) hap hK1 hT hC2 hC0' hp1 hmp
  -- the union
  set N : ℝ := (2 * K) ^ Bc * T ^ ((β + 1 / 2) * d) * (2 * K) ^ Bb with hN
  have hone : ∀ k, V.law ({x | lossFactor K T C δ < Z k x} ∪
      ⋃ z' ∈ Cf k, ⋃ z ∈ latticeBox r₀ z',
        {x | lossFactor K T C δ < ENNReal.ofReal (V.weight (x z)) ^ a}) ≤
      ENNReal.ofReal (T ^ (-m₁) + N * T ^ (-m₂)) := by
    intro k
    have h1 : V.law (⋃ z' ∈ Cf k, ⋃ z ∈ latticeBox r₀ z',
        {x | lossFactor K T C δ < ENNReal.ofReal (V.weight (x z)) ^ a}) ≤
        ENNReal.ofReal (N * T ^ (-m₂)) := by
      have h2 : ∀ z', V.law (⋃ z ∈ latticeBox r₀ z',
          {x | lossFactor K T C δ < ENNReal.ofReal (V.weight (x z)) ^ a}) ≤
          ENNReal.ofReal ((2 * K) ^ Bb * T ^ (-m₂)) := by
        intro z'
        refine (measure_biUnion_finset_le _ _).trans
          ((Finset.sum_le_sum fun z _ => hWt z).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_natCast]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hbox z')) _
      refine (measure_biUnion_finset_le _ _).trans
        ((Finset.sum_le_sum fun z' _ => h2 z').trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, hN, mul_assoc _ ((2 * K) ^ Bb),
        ENNReal.ofReal_mul (p := (2 * K) ^ Bc * _) (by positivity), ← ENNReal.ofReal_natCast]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hCc' k)) _
    refine (measure_union_le _ _).trans ((add_le_add (hZt k) h1).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hsub : {x | ∃ k, (patch L k ∩ ellipsoid y₀ (R • 1)).Nonempty ∧
        (lossFactor K T C δ < Z k x ∨ ∃ z' ∈ patchCells L Γ k, ∃ z ∈ latticeBox r₀ z',
          lossFactor K T C δ < ENNReal.ofReal (V.weight (x z)) ^ a)} ⊆
      ⋃ k ∈ Kf, ({x | lossFactor K T C δ < Z k x} ∪ ⋃ z' ∈ Cf k, ⋃ z ∈ latticeBox r₀ z',
        {x | lossFactor K T C δ < ENNReal.ofReal (V.weight (x z)) ^ a}) := by
    rintro x ⟨k, hk, h⟩
    refine Set.mem_biUnion (hKf k hk) ?_
    rcases h with h | ⟨z', hz', z, hz, h⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_biUnion (hCf k z' hz') (Set.mem_biUnion hz h))
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun k _ => hone k).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : T ^ (M * d) * T ^ (-m₁) = T ^ (-w) := by
    rw [← Real.rpow_add hT0, hm₁]
    ring_nf
  have h2 : T ^ (M * d) * (T ^ ((β + 1 / 2) * d) * T ^ (-m₂)) = T ^ (-w) := by
    rw [← Real.rpow_add hT0, ← Real.rpow_add hT0, hm₂]
    ring_nf
  have h3 : (2 * K) ^ B₁ * (1 + (2 * K) ^ Bc * (2 * K) ^ Bb) ≤ (2 * K) ^ C := by
    have h4 : 1 + (2 * K) ^ Bc * (2 * K) ^ Bb ≤ (2 * K) ^ (Bc + Bb + 1) := by
      rw [Real.rpow_add hK0 (Bc + Bb), Real.rpow_one, ← Real.rpow_add hK0]
      have : 1 ≤ (2 * K) ^ (Bc + Bb) := Real.one_le_rpow h2K (by linarith)
      nlinarith only [this, hK1]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
    rw [← Real.rpow_add hK0]
    exact Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
  calc (Kf.card : ℝ) * (T ^ (-m₁) + N * T ^ (-m₂))
      ≤ (2 * K) ^ B₁ * T ^ (M * d) * (T ^ (-m₁) + N * T ^ (-m₂)) :=
        mul_le_mul_of_nonneg_right hKc' (by positivity)
    _ = (2 * K) ^ B₁ * (T ^ (M * d) * T ^ (-m₁) + (2 * K) ^ Bc * (2 * K) ^ Bb *
          (T ^ (M * d) * (T ^ ((β + 1 / 2) * d) * T ^ (-m₂)))) := by rw [hN]; ring
    _ = (2 * K) ^ B₁ * (1 + (2 * K) ^ Bc * (2 * K) ^ Bb) * T ^ (-w) := by rw [h1, h2]; ring
    _ ≤ (2 * K) ^ C * T ^ (-w) := mul_le_mul_of_nonneg_right h3 (by positivity)

end HDHC
