import HDHC.Bridge.ScaleMoments
import HDHC.Proofs.Foundation.ReferenceContrastGeOne

/-!
# Moments of the radius from its tail

Used by `HDHC.Plane.TheoremD.proof` (clause (a) of `p:input`): the two-part tail of the radius `X`
of Theorem D, with `Ψ(M^j) ≥ M^{j(j-1)/2}`, and the moments of the source scale `S` from (P3) give
all moments of `max X S`.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

noncomputable section

/-- The series that bounds the moment of order `n` of a variable with the two-part tail. -/
private theorem summable_tail_terms {M cd β : ℝ} (hM : 2 ≤ M) (hcd : 0 < cd) (hβ : 0 < β)
    (n : ℝ) :
    Summable fun j : ℕ => M ^ (n * (j + 1)) *
      (Real.exp (-cd * (M ^ j) ^ β) + 1 / M ^ ((j : ℝ) * (j - 1) / 2)) := by
  have hM0 : 0 < M := by linarith
  set k : ℕ := ⌈(n + 1) / β⌉₊ with hk
  have hkβ : n + 1 ≤ β * k := by
    have h := Nat.le_ceil ((n + 1) / β)
    rw [← hk, div_le_iff₀ hβ, mul_comm] at h
    exact h
  have h1 : Summable fun j : ℕ => M ^ (n * (j + 1)) * Real.exp (-cd * (M ^ j) ^ β) := by
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
      (summable_geometric_two.mul_left ((k.factorial : ℝ) / cd ^ k * M ^ n))
    set x := cd * (M ^ j) ^ β with hx
    have hx0 : 0 < x := by positivity
    have hexp : Real.exp (-cd * (M ^ j) ^ β) ≤ (k.factorial : ℝ) / x ^ k := by
      rw [neg_mul, Real.exp_neg, ← hx, ← inv_div]
      exact inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp _ hx0.le k)
    have hxk : x ^ k = cd ^ k * M ^ ((j : ℝ) * (β * k)) := by
      rw [hx, mul_pow, ← Real.rpow_natCast M j, ← Real.rpow_mul hM0.le,
        ← Real.rpow_natCast (M ^ ((j : ℝ) * β)), ← Real.rpow_mul hM0.le, mul_assoc]
    have hpow : M ^ (n * (j + 1)) / M ^ ((j : ℝ) * (β * k)) ≤ M ^ n * (1 / 2) ^ j := by
      rw [← Real.rpow_sub hM0]
      have h2 : n * ((j : ℝ) + 1) - (j : ℝ) * (β * k) ≤ n - j := by
        nlinarith [mul_le_mul_of_nonneg_left hkβ (Nat.cast_nonneg (α := ℝ) j)]
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith) h2).trans ?_
      rw [Real.rpow_sub hM0, Real.rpow_natCast, one_div_pow, ← div_eq_mul_one_div]
      gcongr
    calc M ^ (n * (j + 1)) * Real.exp (-cd * (M ^ j) ^ β)
        ≤ M ^ (n * (j + 1)) * ((k.factorial : ℝ) / x ^ k) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (k.factorial : ℝ) / cd ^ k * (M ^ (n * (j + 1)) / M ^ ((j : ℝ) * (β * k))) := by
          rw [hxk]; ring
      _ ≤ (k.factorial : ℝ) / cd ^ k * (M ^ n * (1 / 2) ^ j) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  have h2 : Summable fun j : ℕ => M ^ (n * (j + 1)) * (1 / M ^ ((j : ℝ) * (j - 1) / 2)) :=
    Summable.of_nonneg_of_le (fun j => by positivity) (fun j => rpow_piece_le hM j)
      (summable_geometric_two.mul_left _)
  simpa only [mul_add] using h1.add h2

/-- A bound for `∫ f^n` in real numbers gives a bound for the norm in `L^n`. -/
private theorem eLpNorm_le_of_lintegral_rpow_le {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) (h0 : ∀ a, 0 ≤ f a) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ∞) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ p.toReal) ∂P ≤ ENNReal.ofReal B) :
    eLpNorm f p P ≤ ENNReal.ofReal (B ^ (1 / p.toReal)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hn : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hf.aestronglyMeasurable,
    ← ENNReal.ofReal_rpow_of_nonneg hB (by positivity)]
  refine ENNReal.rpow_le_rpow (le_of_eq_of_le (lintegral_congr fun a => ?_) h) (by positivity)
  rw [Real.enorm_eq_ofReal (h0 a), ENNReal.ofReal_rpow_of_nonneg (h0 a) hn.le]

/-- All moments of a variable with the two-part tail, uniformly in the law. -/
private theorem lintegral_le_of_tail {M cd β n : ℝ} (hM : 2 ≤ M) (hcd : 0 < cd) (hβ : 0 < β)
    (hn : 0 < n) {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Measurable Z) (hZ0 : ∀ a, 0 ≤ Z a)
    (htail : ∀ j : ℕ, P.real {a | M ^ j < Z a} ≤
      Real.exp (-cd * (M ^ j) ^ β) + 1 / M ^ ((j : ℝ) * (j - 1) / 2)) :
    ∫⁻ a, ENNReal.ofReal (Z a ^ n) ∂P ≤
      ENNReal.ofReal (1 + ∑' j : ℕ, M ^ (n * (j + 1)) *
        (Real.exp (-cd * (M ^ j) ^ β) + 1 / M ^ ((j : ℝ) * (j - 1) / 2))) := by
  have hM0 : 0 < M := by linarith
  have hsum := summable_tail_terms hM hcd hβ n
  have hset : ∀ j : ℕ, MeasurableSet {a | M ^ j < Z a} := fun j =>
    measurableSet_lt measurable_const hZ
  have hpiece : ∀ j : ℕ,
      ∫⁻ a, (if M ^ j < Z a then ENNReal.ofReal (M ^ (n * (j + 1))) else 0) ∂P ≤
        ENNReal.ofReal (M ^ (n * (j + 1)) *
          (Real.exp (-cd * (M ^ j) ^ β) + 1 / M ^ ((j : ℝ) * (j - 1) / 2))) := by
    intro j
    have e : (fun a => if M ^ j < Z a then ENNReal.ofReal (M ^ (n * (j + 1))) else 0) =
        {a | M ^ j < Z a}.indicator fun _ => ENNReal.ofReal (M ^ (n * (j + 1))) := by
      funext a
      simp only [Set.indicator, Set.mem_ofPred_eq]
    rw [e, lintegral_indicator_const (hset j), ← ofReal_measureReal,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (htail j) (by positivity))
  calc ∫⁻ a, ENNReal.ofReal (Z a ^ n) ∂P
      ≤ ∫⁻ a, (1 + ∑' j : ℕ,
          if M ^ j < Z a then ENNReal.ofReal (M ^ (n * (j + 1))) else 0) ∂P := by
        refine lintegral_mono fun a => ?_
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) (max_one_rpow_le_tsum hM hn)
        exact Real.rpow_le_rpow (hZ0 a) (le_max_right _ _) hn.le
    _ = 1 + ∑' j : ℕ,
          ∫⁻ a, (if M ^ j < Z a then ENNReal.ofReal (M ^ (n * (j + 1))) else 0) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun j =>
            (Measurable.ite (hset j) measurable_const measurable_const).aemeasurable]
    _ ≤ 1 + ∑' j : ℕ, ENNReal.ofReal (M ^ (n * (j + 1)) *
          (Real.exp (-cd * (M ^ j) ^ β) + 1 / M ^ ((j : ℝ) * (j - 1) / 2))) := by
        gcongr with j
        exact hpiece j
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum,
          ENNReal.ofReal_add zero_le_one (tsum_nonneg fun j => by positivity),
          ENNReal.ofReal_one]

/-- The moments of `max X S`, where `X` has the tail of Theorem D and `S` is the source scale of
(P3): at most `M_p Π^{⌈C⌉}` with `M_p` depending on `γ`, `cd`, `C`, `cSrc`, `K` and `p` only. -/
theorem P1.theoremD_tailMoments :
    ∀ γ cd C cSrc : ℝ, 0 ≤ γ → γ < 1 → 0 < cd → 0 < C → 0 < cSrc → ∀ K : ℝ, 1 < K →
      ∃ M : ℝ≥0∞ → ℝ, ∀ (P : Measure (CoeffSpace 2)) (E₀ : BlockMat 2) (Ψ : ℝ → ℝ)
        (S : CoeffSpace 2 → ℝ), SatisfiesP123 P E₀ γ K Ψ S → ∀ (X : CoeffSpace 2 → ℝ)
          (Lpoly : ℝ), Measurable X → (∀ a, 1 ≤ X a) → 1 ≤ Lpoly →
          Lpoly ≤ (2 + referenceContrast E₀ * K) ^ C →
          (∀ t : ℝ, 1 ≤ t → P.real {a | C * Lpoly * t ≤ X a} ≤
            Real.exp (-cd * t ^ (((2 : ℕ) : ℝ) - 2 * γ)) + (Ψ (cSrc * t))⁻¹) →
          ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
            eLpNorm (fun a => max (X a) (S a)) p P ≤
              ENNReal.ofReal (M p * referenceContrast E₀ ^ ⌈C⌉₊) := by
  intro γ cd C cSrc _ hγ1 hcd hC hcS K hK
  set M : ℝ := 2 * K with hMd
  have hM : 2 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  set β : ℝ := ((2 : ℕ) : ℝ) - 2 * γ with hβd
  have hβ : 0 < β := by
    rw [hβd]; push_cast; linarith
  set c : ℝ := min cSrc 1 with hc
  have hc0 : 0 < c := lt_min hcS one_pos
  set B : ℝ → ℝ := fun n => 1 + ∑' j : ℕ, M ^ (n * (j + 1)) *
    (Real.exp (-cd * (M ^ j) ^ β) + 1 / M ^ ((j : ℝ) * (j - 1) / 2)) with hB
  have hB0 : ∀ n, 0 ≤ B n := fun n =>
    add_nonneg zero_le_one (tsum_nonneg fun j => by positivity)
  set e : ℝ → ℝ := fun n => 2 * n + (n + (n + 3 / 2) ^ 2 / 2 + 2) with he
  refine ⟨fun p => C * (3 * K) ^ C / c * B p.toReal ^ (1 / p.toReal) +
    (M ^ e p.toReal) ^ (1 / p.toReal), ?_⟩
  intro P E₀ Ψ S h X L hXm hX1 hL1 hL htail p hp1 hp
  have := h.isProbabilityMeasure
  have hn : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  set Q := referenceContrast E₀ with hPid
  have hPi : 1 ≤ Q :=
    ReferenceContrastGeOne.proof 2 P E₀ γ K Ψ S h.isProbabilityMeasure h.coarse
  set m := ⌈C⌉₊ with hm
  have hPim : 1 ≤ Q ^ m := one_le_pow₀ hPi
  have hCL : 0 < C * L := mul_pos hC (by linarith)
  -- The source scale.
  have hSm : Measurable S := h.coarse.measurable_S
  have hS0 : ∀ a, 0 ≤ S a := h.coarse.S_nonneg
  have hS : eLpNorm S p P ≤ ENNReal.ofReal ((M ^ e p.toReal) ^ (1 / p.toReal)) := by
    refine eLpNorm_le_of_lintegral_rpow_le hSm hS0 hp1 hp (by positivity) ?_
    refine le_trans (lintegral_mono fun a => ?_) (h.coarse.lintegral_scale_le hn)
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hS0 a) ?_ hn.le)
    have := le_max_right 1 (S a)
    linarith [hS0 a]
  -- The normalized radius.
  set Z : CoeffSpace 2 → ℝ := fun a => c / (C * L) * X a with hZd
  have hZm : Measurable Z := hXm.const_mul _
  have hZ0 : ∀ a, 0 ≤ Z a := fun a =>
    mul_nonneg (div_nonneg hc0.le hCL.le) (zero_le_one.trans (hX1 a))
  have hZtail : ∀ j : ℕ, P.real {a | M ^ j < Z a} ≤
      Real.exp (-cd * (M ^ j) ^ β) + 1 / M ^ ((j : ℝ) * (j - 1) / 2) := by
    intro j
    set t := M ^ j / c with ht
    have hMj : 1 ≤ M ^ j := one_le_pow₀ (by linarith)
    have htM : M ^ j ≤ t := by
      rw [ht, le_div_iff₀ hc0]
      exact mul_le_of_le_one_right (by positivity) (min_le_right _ _)
    have h1 : {a | M ^ j < Z a} ⊆ {a | C * L * t ≤ X a} := by
      intro a ha
      have ha' : M ^ j < c / (C * L) * X a := ha
      rw [div_mul_eq_mul_div, lt_div_iff₀ hCL] at ha'
      change C * L * t ≤ X a
      rw [ht, mul_div_assoc', div_le_iff₀ hc0, mul_comm (C * L), mul_comm (X a)]
      exact ha'.le
    refine (measureReal_mono h1).trans ((htail t (hMj.trans htM)).trans (add_le_add ?_ ?_))
    · rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) htM hβ.le) hcd.le
    · have h2 : M ^ j ≤ cSrc * t := by
        have h3 : c * t = M ^ j := by rw [ht]; exact mul_div_cancel₀ _ hc0.ne'
        rw [← h3]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (div_nonneg (by positivity) hc0.le)
      have h4 : M ^ ((j : ℝ) * (j - 1) / 2) ≤ Ψ (cSrc * t) :=
        (h.coarse.isGauge.rpow_le hK j).trans (h.coarse.isGauge.monotone
          (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (le_trans (by positivity) h2)) h2)
      rw [one_div]
      exact inv_anti₀ (by positivity) h4
  have hZ : eLpNorm Z p P ≤ ENNReal.ofReal (B p.toReal ^ (1 / p.toReal)) :=
    eLpNorm_le_of_lintegral_rpow_le hZm hZ0 hp1 hp (hB0 _)
      (lintegral_le_of_tail hM hcd hβ hn hZm hZ0 hZtail)
  -- The radius of Theorem D.
  have hLle : L ≤ (3 * K) ^ C * Q ^ m := by
    have h1 : 2 + Q * K ≤ 3 * K * Q := by
      nlinarith [mul_le_mul hPi hK.le zero_le_one (zero_le_one.trans hPi)]
    have h2 : Q ^ C ≤ Q ^ m := by
      rw [← Real.rpow_natCast Q m]
      exact Real.rpow_le_rpow_of_exponent_le hPi (Nat.le_ceil C)
    calc L ≤ (2 + Q * K) ^ C := hL
      _ ≤ (3 * K * Q) ^ C := Real.rpow_le_rpow (by positivity) h1 hC.le
      _ = (3 * K) ^ C * Q ^ C := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hX : eLpNorm X p P ≤
      ENNReal.ofReal (C * (3 * K) ^ C / c * B p.toReal ^ (1 / p.toReal) * Q ^ m) := by
    have h1 : X = (C * L / c) • Z := by
      funext a
      simp only [Pi.smul_apply, smul_eq_mul, hZd]
      field_simp
    have h2 : (0 : ℝ) ≤ C * L / c := div_nonneg hCL.le hc0.le
    rw [h1, eLpNorm_const_smul, Real.enorm_eq_ofReal h2]
    refine (mul_le_mul_right hZ _).trans ?_
    rw [← ENNReal.ofReal_mul h2]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 0 ≤ B p.toReal ^ (1 / p.toReal) := Real.rpow_nonneg (hB0 _) _
    calc C * L / c * B p.toReal ^ (1 / p.toReal)
        ≤ C * ((3 * K) ^ C * Q ^ m) / c * B p.toReal ^ (1 / p.toReal) := by gcongr
      _ = _ := by ring
  have hmax : eLpNorm (fun a => max (X a) (S a)) p P ≤ eLpNorm X p P + eLpNorm S p P := by
    refine le_trans (eLpNorm_mono_real (hXm.max hSm).aestronglyMeasurable fun a => ?_)
      (eLpNorm_add_le (f := X) (g := S) hp1)
    have h0 : 0 ≤ X a := zero_le_one.trans (hX1 a)
    rw [Real.norm_of_nonneg (le_max_of_le_left h0)]
    exact max_le (le_add_of_nonneg_right (hS0 a)) (le_add_of_nonneg_left h0)
  refine hmax.trans ((add_le_add hX hS).trans ?_)
  have h1 : 0 ≤ C * (3 * K) ^ C / c * B p.toReal ^ (1 / p.toReal) :=
    mul_nonneg (div_nonneg (mul_nonneg hC.le (by positivity)) hc0.le)
      (Real.rpow_nonneg (hB0 _) _)
  have h2 : 0 ≤ (M ^ e p.toReal) ^ (1 / p.toReal) := by positivity
  rw [← ENNReal.ofReal_add (mul_nonneg h1 (zero_le_one.trans hPim)) h2]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right h2 hPim)

end

end HDHC.Plane
