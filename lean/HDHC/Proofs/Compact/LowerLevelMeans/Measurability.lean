module

public import HDHC.Proofs.Compact.LowerLevelMeans.Patches
public import HDHC.Proofs.Walk.InterpolationBounds.Corner
public import HDHC.Statements.Compact.FieldRegularity
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The kernel means of the two fields are measurable in the sample

For `LowerLevelMeans`: the second moments of the errors of the cell samples can be split, since `x ↦
P F(x)` and `x ↦ P J(x)` are measurable.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK12

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem continuous_cornerInterp_param {X : Type*} [TopologicalSpace X]
    {f : X → (Fin d → ℤ) → ℝ} (hf : ∀ q, Continuous fun v => f v q) :
    Continuous fun p : X × Vec d => cornerInterp (f p.1) p.2 := by
  rw [continuous_iff_continuousAt]
  intro p₀
  set S : Finset (Fin d → ℤ) :=
    Finset.Icc (fun i => ⌊p₀.2 i⌋ - 2) (fun i => ⌊p₀.2 i⌋ + 3) with hS
  have hw : ∀ q, Continuous fun y : Vec d => Interp.weight y q := by
    intro q
    unfold Interp.weight
    fun_prop
  have hfin : Continuous fun p : X × Vec d => ∑ q ∈ S, Interp.weight p.2 q * f p.1 q :=
    continuous_finsetSum S fun q _ =>
      ((hw q).comp continuous_snd).mul ((hf q).comp continuous_fst)
  refine hfin.continuousAt.congr ?_
  have hnear : ∀ᶠ p : X × Vec d in nhds p₀, ∀ i, |p.2 i - p₀.2 i| < 1 := by
    refine Filter.eventually_all.2 fun i => ?_
    have hc : Continuous fun p : X × Vec d => |p.2 i - p₀.2 i| :=
      (((continuous_apply i).comp continuous_snd).sub continuous_const).abs
    exact hc.continuousAt.eventually_lt_const (by simp)
  filter_upwards [hnear] with p hp
  rw [Interp.cornerInterp_eq_tsum]
  refine (tsum_eq_sum fun q hq => ?_).symm
  have h : ∃ i, q i < ⌊p₀.2 i⌋ - 2 ∨ ⌊p₀.2 i⌋ + 3 < q i := by
    by_contra hc
    push Not at hc
    exact hq (Finset.mem_Icc.2 ⟨fun i => (hc i).1, fun i => (hc i).2⟩)
  obtain ⟨i, hi⟩ := h
  have h0 : Interp.weight p.2 q = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_left ?_)
    have h1 := abs_lt.1 (hp i)
    have h2 := Int.floor_le (p₀.2 i)
    have h3 := Int.lt_floor_add_one (p₀.2 i)
    rw [sub_nonpos]
    rcases hi with hi | hi
    · have : (q i : ℝ) ≤ ⌊p₀.2 i⌋ - 3 := by
        exact_mod_cast (show q i ≤ ⌊p₀.2 i⌋ - 3 by omega)
      exact le_trans (by linarith) (le_abs_self _)
    · have : (⌊p₀.2 i⌋ : ℝ) + 4 ≤ q i := by
        exact_mod_cast (show ⌊p₀.2 i⌋ + 4 ≤ q i by omega)
      exact le_trans (by linarith) (neg_le_abs _)
  rw [h0, zero_mul]

theorem continuous_potential_uncurry (a : Vec d) :
    Continuous (Function.uncurry fun (v : Contact d n → ℝ) (y : Vec d) => potential a v y) := by
  unfold Function.uncurry potential interp
  refine continuous_cornerInterp_param
    (f := fun (v : Contact d n → ℝ) q => (2 ^ d : ℝ)⁻¹ * ∑ z ∈ cornerCells q,
      areaMean (cellVolt (fun y => v y - vecDot a y.point) z)) fun q => ?_
  refine continuous_const.mul (continuous_finsetSum _ fun z _ => ?_)
  unfold areaMean cellVolt
  fun_prop

theorem measurable_gradField_uncurry (a : Vec d) :
    Measurable fun p : (Contact d n → ℝ) × Vec d => gradField a p.1 p.2 := by
  unfold gradField
  exact Measurable.of_eval fun i => measurable_fderiv_apply_const_with_param ℝ
    (f := fun (v : Contact d n → ℝ) (y : Vec d) => potential a v y)
    (continuous_potential_uncurry a) (Pi.single i 1)

/-- The kernel mean of a jointly measurable field is measurable in the parameter. -/
theorem measurable_kernelMean_param (χ : Vec d → ℝ) (hχ : Continuous χ) (L : Mat d)
    (y : Vec d) {g : Ω → Vec d → Vec d} (hg : StronglyMeasurable fun p : Ω × Vec d => g p.1 p.2) :
    Measurable fun x => kernelMean χ L (g x) y := by
  have hw : Measurable fun w : Vec d => L.det⁻¹ * χ (L⁻¹ *ᵥ (y - w)) :=
    (continuous_const.mul (hχ.comp (continuous_mulVec_sub L⁻¹ y))).measurable
  have h : StronglyMeasurable fun p : Ω × Vec d =>
      (L.det⁻¹ * χ (L⁻¹ *ᵥ (y - p.2))) • g p.1 p.2 :=
    (hw.comp measurable_snd).stronglyMeasurable.smul hg
  exact (StronglyMeasurable.integral_prod_right' (ν := volume) h).measurable

theorem measurable_kernelMean_gradField (χ : Vec d → ℝ) (hχ : Continuous χ) (L : Mat d)
    (y a : Vec d) {u : Ω → Contact d n → ℝ} (hu : ∀ c, Measurable fun x => u x c) :
    Measurable fun x => kernelMean χ L (gradField a (u x)) y :=
  measurable_kernelMean_param χ hχ L y (g := fun x => gradField a (u x))
    ((measurable_gradField_uncurry a).comp
      (((Measurable.of_eval hu).comp measurable_fst).prodMk
        measurable_snd)).stronglyMeasurable

/-! ## The flux -/

/-- A radius for the points of the terminals. -/
noncomputable def pointRadius (d n : ℕ) : ℝ := ∑ y : Terminal d n, ∑ i, |y.point i|

/-- The cells whose flux does not vanish near `w`. -/
noncomputable def fluxBox (d n : ℕ) (w : Vec d) : Finset (Fin d → ℤ) :=
  Finset.Icc (fun i => ⌊w i - pointRadius d n - 1⌋) fun i => ⌈w i + pointRadius d n + 1⌉

theorem cellFlux_eq_zero {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d) (H : Terminal d n → ℝ)
    {z : Fin d → ℤ} {w : Vec d} (hz : z ∉ fluxBox d n w) : cellFlux ρ c H z w = 0 := by
  refine Finset.sum_eq_zero fun y _ => ?_
  have h0 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ρ (w - intVec z - t • y.point) = 0 := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    by_contra h
    obtain ⟨v, hv, he⟩ := hρ.support (subset_tsupport _ h)
    rw [zero_add, one_mulVec] at he
    refine hz (Finset.mem_Icc.2 ?_)
    have hb : ∀ i, |w i - z i| ≤ pointRadius d n + 1 := by
      intro i
      have h1 := abs_le_of_vecNormSq_lt_one hv i
      have h2 : |y.point i| ≤ pointRadius d n :=
        (Finset.single_le_sum (f := fun j => |y.point j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)).trans
          (Finset.single_le_sum (f := fun y : Terminal d n => ∑ j, |y.point j|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ y))
      have h3 : w i - z i = v i + t * y.point i := by
        have := congrFun he i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, intVec] at this
        linarith
      rw [h3]
      refine (abs_add_le _ _).trans ?_
      have h4 : |t * y.point i| ≤ pointRadius d n := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans h2
      linarith
    refine ⟨fun i => ?_, fun i => ?_⟩
    all_goals have := abs_le.1 (hb i)
    · exact Int.floor_le_iff.2 (by linarith [this.2])
    · exact Int.le_ceil_iff.2 (by linarith [this.1])
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) h0, intervalIntegral.integral_zero,
    mul_zero, zero_smul]

theorem measurable_fluxField_param {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    {H : Ω → (Fin d → ℤ) → Terminal d n → ℝ} (hH : ∀ z a, Measurable fun x => H x z a)
    (w : Vec d) : Measurable fun x => fluxField ρ c (H x) w := by
  have e : (fun x => fluxField ρ c (H x) w) =
      fun x => ∑ z ∈ fluxBox d n w, cellFlux ρ c (H x z) z w :=
    funext fun x => tsum_eq_sum fun z hz => cellFlux_eq_zero hρ c (H x z) hz
  rw [e]
  refine Finset.measurable_sum _ fun z _ => Finset.measurable_sum _ fun y _ => ?_
  exact (((hH z y).sub_const _).mul_const _).smul_const _

theorem measurable_kernelMean_fluxField (hreg : FieldRegularity.Stmt) (hd : 1 ≤ d)
    {ρ : Vec d → ℝ} (hρ : IsBump ρ) (χ : Vec d → ℝ) (hχ : Continuous χ) (L : Mat d)
    (y c : Vec d) {H : Ω → (Fin d → ℤ) → Terminal d n → ℝ}
    (hH : ∀ z a, Measurable fun x => H x z a) :
    Measurable fun x => kernelMean χ L (fluxField ρ c (H x)) y := by
  have hj : StronglyMeasurable
      (Function.uncurry fun (w : Vec d) (x : Ω) => fluxField ρ c (H x) w) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun x => ((hreg d n ρ hd hρ).2 c (H x)).1.continuous)
      fun w => (measurable_fluxField_param hρ c hH w).stronglyMeasurable
  exact measurable_kernelMean_param χ hχ L y (g := fun x => fluxField ρ c (H x))
    (hj.comp_measurable measurable_swap)

end HDHC.CompactK12
