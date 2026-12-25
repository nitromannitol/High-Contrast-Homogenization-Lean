module

public import HDHC.Defs.Walk.Environment
public import HDHC.Proofs.Compact.KernelMean
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Minkowski's inequality for integrals of random fields

Shared facts of the part Compact.

`‖∫ Z(·, y) dν(y)‖_{L^q(μ)} ≤ ∫ ‖Z(·, y)‖_{L^q(μ)} dν(y)` for `q ≥ 1`, the triangle inequality of
`lqNorm` for finite and countable sums, and the same bounds for means `kernelMean` of random fields.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

variable {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]

/-! ## The integral inequality -/

private theorem lintegral_rpow_lintegral_le_of_ne_top {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {p : ℝ} (hp : 1 < p) {f : α → β → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f))
    (hfin : ∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ ≠ ∞) :
    (∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν := by
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp
  set q := Real.conjExponent p with hq
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hsum : 1 / p + 1 / q = 1 := by
    simpa only [one_div] using hpq.inv_add_inv_eq_one
  have hpq1 : (p - 1) * q = p := by
    rw [hq, Real.conjExponent]
    have : p - 1 ≠ 0 := by linarith
    field_simp
  set F : α → ℝ≥0∞ := fun x => ∫⁻ y, f x y ∂ν with hF
  have hFm : Measurable F := hf.lintegral_prod_right'
  set A := ∫⁻ x, F x ^ p ∂μ with hA
  set B := ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν with hB
  by_cases hA0 : A = 0
  · rw [hA0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  have hfy : ∀ y, Measurable fun x => f x y := fun y => hf.comp measurable_prodMk_right
  have hsplit : ∀ x, F x ^ p = ∫⁻ y, F x ^ (p - 1) * f x y ∂ν := by
    intro x
    have hfx : Measurable (f x) := hf.comp measurable_prodMk_left
    rw [lintegral_const_mul _ hfx]
    conv_lhs => rw [show p = (p - 1) + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
  have hmain : A ≤ A ^ (1 / q) * B := by
    have hswap : A = ∫⁻ y, ∫⁻ x, F x ^ (p - 1) * f x y ∂μ ∂ν := by
      rw [hA, lintegral_congr hsplit]
      exact lintegral_lintegral_swap ((hFm.comp measurable_fst).pow_const _ |>.mul hf).aemeasurable
    have hle : ∀ y, ∫⁻ x, F x ^ (p - 1) * f x y ∂μ ≤
        A ^ (1 / q) * (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) := by
      intro y
      have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq.symm
        (hFm.pow_const (p - 1)).aemeasurable (hfy y).aemeasurable
      simp only [Pi.mul_apply] at H
      refine H.trans (le_of_eq ?_)
      congr 2
      rw [hA]
      refine lintegral_congr fun x => ?_
      rw [← ENNReal.rpow_mul, hpq1]
    have hqt : A ^ (1 / q) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
    conv_lhs => rw [hswap]
    rw [hB, ← lintegral_const_mul' _ _ hqt]
    exact lintegral_mono hle
  have h0 : A ^ (1 / q) ≠ 0 := by
    simp only [ne_eq, ENNReal.rpow_eq_zero_iff, not_or, not_and]
    exact ⟨fun h => (hA0 h).elim, fun h => (hfin h).elim⟩
  have ht : A ^ (1 / q) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  have hAA : A = A ^ (1 / p) * A ^ (1 / q) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hsum, ENNReal.rpow_one]
  have h2 : A ^ (1 / p) * A ^ (1 / q) ≤ B * A ^ (1 / q) := by
    rw [← hAA, mul_comm]; exact hmain
  exact (ENNReal.mul_le_mul_iff_left h0 ht).1 h2

private theorem lintegral_rpow_lintegral_le_measurable {μ : Measure α} {ν : Measure β}
    [SigmaFinite μ] [SigmaFinite ν] {p : ℝ} (hp : 1 < p) {f : α → β → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    (∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν := by
  have hp0 : 0 < p := by linarith
  set B := ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν with hB
  set s := spanningSets μ with hs
  set t := spanningSets ν with ht
  set g : ℕ → α → β → ℝ≥0∞ := fun n x y =>
    (s n).indicator 1 x * (t n).indicator 1 y * min (f x y) n with hg
  have hgm : ∀ n, Measurable (Function.uncurry (g n)) := by
    intro n
    refine Measurable.mul (Measurable.mul ?_ ?_) (hf.min measurable_const)
    · exact (measurable_one.indicator (measurableSet_spanningSets μ n)).comp measurable_fst
    · exact (measurable_one.indicator (measurableSet_spanningSets ν n)).comp measurable_snd
  have hgf : ∀ n x y, g n x y ≤ f x y := by
    intro n x y
    have h1 : (s n).indicator (1 : α → ℝ≥0∞) x ≤ 1 :=
      Set.indicator_le_self' (fun _ _ => zero_le) x
    have h2 : (t n).indicator (1 : β → ℝ≥0∞) y ≤ 1 :=
      Set.indicator_le_self' (fun _ _ => zero_le) y
    calc g n x y ≤ 1 * 1 * f x y := mul_le_mul' (mul_le_mul' h1 h2) (min_le_left _ _)
      _ = f x y := by simp
  have hmono : ∀ x y, Monotone fun n => g n x y := by
    intro x y n m hnm
    refine mul_le_mul' (mul_le_mul' ?_ ?_) (min_le_min le_rfl (by exact_mod_cast hnm))
    · exact Set.indicator_le_indicator_of_subset (monotone_spanningSets μ hnm)
        (fun _ => zero_le) x
    · exact Set.indicator_le_indicator_of_subset (monotone_spanningSets ν hnm)
        (fun _ => zero_le) y
  have hsup : ∀ x y, ⨆ n, g n x y = f x y := by
    intro x y
    refine le_antisymm (iSup_le fun n => hgf n x y) ?_
    have h1 : f x y = ⨆ n : ℕ, min (f x y) n := by
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    conv_lhs => rw [h1]
    refine iSup_le fun n => ?_
    set m := max n (max (spanningSetsIndex μ x) (spanningSetsIndex ν y)) with hm
    refine le_iSup_of_le m ?_
    have hx : x ∈ s m := mem_spanningSets_of_index_le μ x
      ((le_max_left _ _).trans (le_max_right _ _))
    have hy : y ∈ t m := mem_spanningSets_of_index_le ν y
      ((le_max_right _ _).trans (le_max_right _ _))
    simp only [hg, Set.indicator_of_mem hx, Set.indicator_of_mem hy, Pi.one_apply, one_mul]
    exact min_le_min le_rfl (by exact_mod_cast le_max_left _ _)
  have hFm : ∀ n, Measurable fun x => ∫⁻ y, g n x y ∂ν := fun n => (hgm n).lintegral_prod_right'
  have hfin : ∀ n, ∫⁻ x, (∫⁻ y, g n x y ∂ν) ^ p ∂μ ≠ ∞ := by
    intro n
    have hb : ∀ x, ∫⁻ y, g n x y ∂ν ≤ (s n).indicator (fun _ => (n : ℝ≥0∞) * ν (t n)) x := by
      intro x
      by_cases hx : x ∈ s n
      · rw [Set.indicator_of_mem hx]
        refine (lintegral_mono (g := (t n).indicator fun _ => (n : ℝ≥0∞)) fun y => ?_).trans
          (lintegral_indicator_const_le _ _)
        by_cases hy : y ∈ t n
        · simp only [hg, Set.indicator_of_mem hx, Set.indicator_of_mem hy, Pi.one_apply, one_mul]
          exact min_le_right _ _
        · simp [hg, hy]
      · simp [hg, hx]
    have hC : ((n : ℝ≥0∞) * ν (t n)) ^ p ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hp0.le
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (measure_spanningSets_lt_top ν n).ne)
    refine ne_top_of_le_ne_top (b := ((n : ℝ≥0∞) * ν (t n)) ^ p * μ (s n))
      (ENNReal.mul_ne_top hC (measure_spanningSets_lt_top μ n).ne) ?_
    refine (lintegral_mono
      (g := (s n).indicator fun _ => ((n : ℝ≥0∞) * ν (t n)) ^ p) fun x => ?_).trans
      (lintegral_indicator_const_le _ _)
    refine (ENNReal.rpow_le_rpow (hb x) hp0.le).trans (le_of_eq ?_)
    by_cases hx : x ∈ s n
    · simp [hx]
    · simp [hx, ENNReal.zero_rpow_of_pos hp0]
  have hbound : ∀ n, ∫⁻ x, (∫⁻ y, g n x y ∂ν) ^ p ∂μ ≤ B ^ p := by
    intro n
    have h1 := lintegral_rpow_lintegral_le_of_ne_top hp (hgm n) (hfin n)
    have h2 : (∫⁻ x, (∫⁻ y, g n x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤ B :=
      h1.trans (lintegral_mono fun y => ENNReal.rpow_le_rpow
        (lintegral_mono fun x => ENNReal.rpow_le_rpow (hgf n x y) hp0.le) (by positivity))
    have h3 := ENNReal.rpow_le_rpow h2 hp0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h3
  have hpow : ∀ c : ℕ → ℝ≥0∞, (⨆ n, c n) ^ p = ⨆ n, c n ^ p := fun c =>
    (ENNReal.orderIsoRpow p hp0).map_iSup c
  have hA : ∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ = ⨆ n, ∫⁻ x, (∫⁻ y, g n x y ∂ν) ^ p ∂μ := by
    have h1 : ∀ x, ∫⁻ y, f x y ∂ν = ⨆ n, ∫⁻ y, g n x y ∂ν := by
      intro x
      rw [← lintegral_iSup (f := fun n y => g n x y)
        (fun n => (hgm n).comp measurable_prodMk_left) fun n m hnm y => hmono x y hnm]
      exact lintegral_congr fun y => (hsup x y).symm
    simp_rw [h1, hpow]
    exact lintegral_iSup (fun n => (hFm n).pow_const p) fun n m hnm x =>
      ENNReal.rpow_le_rpow (lintegral_mono fun y => hmono x y hnm) hp0.le
  have h4 : ∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ ≤ B ^ p := hA ▸ iSup_le hbound
  have h5 := ENNReal.rpow_le_rpow h4 (show (0 : ℝ) ≤ 1 / p by positivity)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h5

/-- **Minkowski's integral inequality** for `p ≥ 1`. -/
theorem lintegral_rpow_lintegral_le {μ : Measure α} {ν : Measure β} [SigmaFinite μ]
    [SigmaFinite ν] {p : ℝ} (hp : 1 ≤ p) {f : α → β → ℝ≥0∞}
    (hf : AEMeasurable (Function.uncurry f) (μ.prod ν)) :
    (∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp only [ENNReal.rpow_one, div_one]
    exact (lintegral_lintegral_swap hf).le
  set g : α → β → ℝ≥0∞ := fun x y => hf.mk _ (x, y) with hg
  have hgm : Measurable (Function.uncurry g) := hf.measurable_mk
  have hfg : ∀ᵐ z ∂μ.prod ν, f z.1 z.2 = g z.1 z.2 := hf.ae_eq_mk
  have h1 : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f x y = g x y := Measure.ae_ae_of_ae_prod hfg
  have h2 : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, f x y = g x y :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hfg)
  have e1 : ∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ = ∫⁻ x, (∫⁻ y, g x y ∂ν) ^ p ∂μ :=
    lintegral_congr_ae (h1.mono fun x hx => by
      simp only; rw [lintegral_congr_ae hx])
  have e2 : ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν =
      ∫⁻ y, (∫⁻ x, g x y ^ p ∂μ) ^ (1 / p) ∂ν :=
    lintegral_congr_ae (h2.mono fun y hy => by
      simp only
      rw [lintegral_congr_ae (hy.mono fun x hx => show f x y ^ p = g x y ^ p by rw [hx])])
  rw [e1, e2]
  exact lintegral_rpow_lintegral_le_measurable hp1 hgm

/-! ## The norm `lqNorm` -/

theorem lqNorm_mono_ae {μ : Measure Ω} {q : ℝ} (hq : 0 ≤ q) {Z Z' : Ω → ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, Z x ≤ Z' x) : lqNorm q Z μ ≤ lqNorm q Z' μ :=
  ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun _ hx => ENNReal.rpow_le_rpow hx hq))
    (one_div_nonneg.2 hq)

theorem lqNorm_mono {μ : Measure Ω} {q : ℝ} (hq : 0 ≤ q) {Z Z' : Ω → ℝ≥0∞} (h : ∀ x, Z x ≤ Z' x) :
    lqNorm q Z μ ≤ lqNorm q Z' μ :=
  lqNorm_mono_ae hq (Filter.Eventually.of_forall h)

theorem lqNorm_const_mul {μ : Measure Ω} {q : ℝ} (hq : 0 < q) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (Z : Ω → ℝ≥0∞) : lqNorm q (fun x => c * Z x) μ = c * lqNorm q Z μ := by
  simp only [lqNorm, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one]

theorem lqNorm_const {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ} (hq : 0 < q) (c : ℝ≥0∞) :
    lqNorm q (fun _ => c) μ = c := by
  rw [lqNorm, lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one]

theorem lqNorm_add_le {μ : Measure Ω} {q : ℝ} (hq : 1 ≤ q) {Z Z' : Ω → ℝ≥0∞}
    (hZ : AEMeasurable Z μ) (hZ' : AEMeasurable Z' μ) :
    lqNorm q (fun x => Z x + Z' x) μ ≤ lqNorm q Z μ + lqNorm q Z' μ :=
  ENNReal.lintegral_Lp_add_le hZ hZ' hq

theorem lqNorm_finset_sum_le {μ : Measure Ω} {q : ℝ} (hq : 1 ≤ q) {ι : Type*} (s : Finset ι)
    {Z : ι → Ω → ℝ≥0∞} (hZ : ∀ i ∈ s, AEMeasurable (Z i) μ) :
    lqNorm q (fun x => ∑ i ∈ s, Z i x) μ ≤ ∑ i ∈ s, lqNorm q (Z i) μ := by
  classical
  have hq0 : 0 < q := by linarith
  induction s using Finset.induction_on with
  | empty => simp [lqNorm, ENNReal.zero_rpow_of_pos hq0,
      ENNReal.zero_rpow_of_pos (inv_pos.2 hq0)]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine (lqNorm_add_le hq (hZ a (Finset.mem_insert_self _ _))
      (Finset.aemeasurable_fun_sum s fun i hi => hZ i (Finset.mem_insert_of_mem hi))).trans ?_
    exact add_le_add le_rfl (ih fun i hi => hZ i (Finset.mem_insert_of_mem hi))

theorem lqNorm_tsum_le {μ : Measure Ω} {q : ℝ} (hq : 1 ≤ q) {ι : Type*} [Countable ι]
    {Z : ι → Ω → ℝ≥0∞} (hZ : ∀ i, AEMeasurable (Z i) μ) :
    lqNorm q (fun x => ∑' i, Z i x) μ ≤ ∑' i, lqNorm q (Z i) μ := by
  have hq0 : 0 < q := by linarith
  set T := ∑' i, lqNorm q (Z i) μ with hT
  have hpow : ∀ c : Finset ι → ℝ≥0∞, (⨆ s, c s) ^ q = ⨆ s, c s ^ q := fun c =>
    (ENNReal.orderIsoRpow q hq0).map_iSup c
  have h1 : ∫⁻ x, (∑' i, Z i x) ^ q ∂μ ≤ T ^ q := by
    simp_rw [ENNReal.tsum_eq_iSup_sum, hpow]
    rw [lintegral_iSup_directed
      (fun s => (Finset.aemeasurable_fun_sum s fun i _ => hZ i).pow_const q)]
    · refine iSup_le fun s => ?_
      have h2 := (lqNorm_finset_sum_le hq s fun i _ => hZ i).trans (ENNReal.sum_le_tsum s)
      have h3 := ENNReal.rpow_le_rpow h2 hq0.le
      rwa [lqNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at h3
    · refine Monotone.directed_le fun s t hst x => ?_
      exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset hst) hq0.le
  have h4 := ENNReal.rpow_le_rpow h1 (one_div_nonneg.2 hq0.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at h4

/-- **Minkowski** for an integral of a random field in `L^q(μ)`. -/
theorem lqNorm_lintegral_le {μ : Measure Ω} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {q : ℝ} (hq : 1 ≤ q) {Z : Ω → β → ℝ≥0∞}
    (hZ : AEMeasurable (Function.uncurry Z) (μ.prod ν)) :
    lqNorm q (fun x => ∫⁻ y, Z x y ∂ν) μ ≤ ∫⁻ y, lqNorm q (fun x => Z x y) μ ∂ν :=
  lintegral_rpow_lintegral_le hq hZ

/-- Minkowski with a finite deterministic weight. -/
theorem lqNorm_lintegral_mul_le {μ : Measure Ω} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {q : ℝ} (hq : 1 ≤ q) {κ : β → ℝ≥0∞} (hκ : AEMeasurable κ ν) (hκt : ∀ y, κ y ≠ ∞)
    {Z : Ω → β → ℝ≥0∞} (hZ : AEMeasurable (Function.uncurry Z) (μ.prod ν)) :
    lqNorm q (fun x => ∫⁻ y, κ y * Z x y ∂ν) μ ≤
      ∫⁻ y, κ y * lqNorm q (fun x => Z x y) μ ∂ν := by
  have h : AEMeasurable (Function.uncurry fun x y => κ y * Z x y) (μ.prod ν) :=
    (hκ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul hZ
  refine (lqNorm_lintegral_le hq h).trans (lintegral_mono fun y => ?_)
  exact (lqNorm_const_mul (by linarith) (hκt y) _).le

/-! ## Vectors and means of random fields -/

/-- The Euclidean length of an integral is at most the integral of the length. -/
theorem ofReal_sqrt_vecNormSq_integral_le {d : ℕ} {ν : Measure β} (G : β → Vec d) :
    ENNReal.ofReal √(vecNormSq (∫ y, G y ∂ν)) ≤ ∫⁻ y, ENNReal.ofReal √(vecNormSq (G y)) ∂ν := by
  have e : ∀ v : Vec d, ENNReal.ofReal √(vecNormSq v) = ‖WithLp.toLp 2 v‖ₑ := by
    intro v
    rw [← ofReal_norm, EuclideanSpace.norm_eq]
    congr 2
    simp [vecNormSq, vecDot, Real.norm_eq_abs, sq]
  simp_rw [e]
  have h := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).symm.integral_comp_comm (μ := ν) G
  simp only [PiLp.coe_symm_continuousLinearEquiv] at h
  rw [← h]
  exact enorm_integral_le_lintegral_enorm _

theorem lqNorm_enorm_kernelMean_le {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {μ : Measure Ω} [SigmaFinite μ]
    {q : ℝ} (hq : 1 ≤ q) {χ : Vec d → ℝ} (hχ : AEMeasurable χ) {L : Mat d} (hL : 0 < L.det)
    {g : Ω → Vec d → V} (hg : Measurable (Function.uncurry g)) (x : Vec d) :
    lqNorm q (fun s => ‖kernelMean χ L (g s) x‖ₑ) μ ≤
      ∫⁻ w, ‖χ w‖ₑ * lqNorm q (fun s => ‖g s (x - L *ᵥ w)‖ₑ) μ := by
  have hm : Measurable fun z : Ω × Vec d => ‖g z.1 (x - L *ᵥ z.2)‖ₑ := by
    have hmeas : Measurable fun w : Vec d => L *ᵥ w :=
      (measurableEmbedding_mulVec hL.ne').measurable
    exact (hg.comp (measurable_fst.prodMk ((hmeas.comp measurable_snd).const_sub x))).enorm
  refine (lqNorm_mono (by linarith) fun s => enorm_kernelMean_le χ hL (g s) x).trans ?_
  exact lqNorm_lintegral_mul_le hq hχ.enorm (fun _ => enorm_ne_top) hm.aemeasurable

/-- `‖ |P g|² ‖_{L^q} ≤ (∫ |χ|) ∫ |χ(w)| ‖ |g(x - L w)|² ‖_{L^q} dw`, Euclidean norm. -/
theorem lqNorm_vecNormSq_kernelMean_le {d : ℕ} {μ : Measure Ω} [SigmaFinite μ] {q : ℝ}
    (hq : 1 ≤ q) {χ : Vec d → ℝ} (hχ : AEMeasurable χ) (hχi : ∫⁻ w, ‖χ w‖ₑ ≠ ∞) {L : Mat d}
    (hL : 0 < L.det) {g : Ω → Vec d → Vec d} (hg : Measurable (Function.uncurry g)) (x : Vec d) :
    lqNorm q (fun s => ENNReal.ofReal (vecNormSq (kernelMean χ L (g s) x))) μ ≤
      (∫⁻ w, ‖χ w‖ₑ) * ∫⁻ w, ‖χ w‖ₑ *
        lqNorm q (fun s => ENNReal.ofReal (vecNormSq (g s (x - L *ᵥ w)))) μ := by
  have hm : Measurable fun z : Ω × Vec d =>
      ENNReal.ofReal (vecNormSq (g z.1 (x - L *ᵥ z.2))) := by
    have hmeas : Measurable fun w : Vec d => L *ᵥ w :=
      (measurableEmbedding_mulVec hL.ne').measurable
    have h1 : Measurable fun z : Ω × Vec d => g z.1 (x - L *ᵥ z.2) :=
      hg.comp (measurable_fst.prodMk ((hmeas.comp measurable_snd).const_sub x))
    have h2 : Measurable fun v : Vec d => ENNReal.ofReal (vecNormSq v) := by
      unfold vecNormSq vecDot; fun_prop
    exact h2.comp h1
  have hs : ∀ s, Measurable (g s) := fun s => hg.comp measurable_prodMk_left
  refine (lqNorm_mono (by linarith) fun s =>
    ofReal_vecNormSq_kernelMean_le hχ hL (hs s).aemeasurable x).trans ?_
  rw [lqNorm_const_mul (by linarith) hχi]
  exact mul_le_mul' le_rfl
    (lqNorm_lintegral_mul_le hq hχ.enorm (fun _ => enorm_ne_top) hm.aemeasurable)

end HDHC
