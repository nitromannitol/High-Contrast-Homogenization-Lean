module

public import HDHC.Defs.Compact.Level
public import HDHC.Defs.Network.Facts
public import HDHC.Statements.Compact.FieldRegularity
public import HDHC.Proofs.Compact.CoordDeriv
public import HDHC.Proofs.Compact.PotentialMoments.Derivatives
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The cells of the flux, and measurability of suprema, for `PotentialMoments`

Last assertion. The flux `J` is near a cell the sum of the `J_z` of the cells at distance at most
two; the suprema over a cell that `FieldBounds` controls are measurable functions of the sample.
-/

@[expose] public section

open MeasureTheory Matrix Filter
open scoped ENNReal ContDiff Topology

namespace HDHC

namespace PotentialMoments

variable {d n : ℕ}

/-! ## The boxes of cells -/

theorem mem_latticeBox {k : ℕ} {z w : Fin d → ℤ} :
    w ∈ latticeBox k z ↔ ∀ i, |w i - z i| ≤ k := by
  simp only [latticeBox, Finset.mem_Icc, Pi.le_def, abs_le]
  constructor
  · intro h i
    have h1 := h.1 i
    have h2 := h.2 i
    omega
  · intro h
    exact ⟨fun i => by have := h i; omega, fun i => by have := h i; omega⟩

theorem card_latticeBox (k : ℕ) (z : Fin d → ℤ) : (latticeBox k z).card = (2 * k + 1) ^ d := by
  have h : ∀ i, (Finset.Icc (z i - k) (z i + k)).card = 2 * k + 1 := fun i => by
    rw [Int.card_Icc]
    omega
  rw [latticeBox, Pi.card_Icc]
  simp [h]

/-! ## The flux near a cell -/

theorem cellFlux_eq_zero {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d) (H : Terminal d n → ℝ)
    (z : Fin d → ℤ) {x : Vec d} (i : Fin d) (hx : 3 / 2 < |x i - z i|) :
    cellFlux ρ c H z x = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  have h0 : ∫ t in (0 : ℝ)..1, ρ (x - intVec z - t • a.point) = 0 := by
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht => ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    by_contra hne
    obtain ⟨v, hv, e⟩ := hρ.support (subset_tsupport ρ hne)
    rw [zero_add, one_mulVec] at e
    have h1 : |(x - intVec z - t • a.point) i| ≤ 1 := by
      rw [e, ← Real.norm_eq_abs]
      exact (norm_le_pi_norm v i).trans
        ((norm_le_sqrt_vecNormSq v).trans (Real.sqrt_le_one.2 hv.le))
    have h2 : |t * a.point i| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (a.point_mem i)
    have e2 : x i - z i = (x - intVec z - t • a.point) i + t * a.point i := by
      simp [intVec]
    rw [e2] at hx
    exact absurd (hx.trans_le ((abs_add_le _ _).trans (add_le_add h1 h2))) (by norm_num)
  rw [h0, mul_zero, zero_smul]

theorem fluxField_eventuallyEq {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    (H : (Fin d → ℤ) → Terminal d n → ℝ) (w : Fin d → ℤ) {x : Vec d}
    (hx : ∀ i, |x i - w i| ≤ 1 / 2) :
    fluxField ρ c H =ᶠ[𝓝 x] fun y => ∑ z ∈ latticeBox 2 w, cellFlux ρ c (H z) z y := by
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
  refine tsum_eq_sum fun z hz => ?_
  rw [mem_latticeBox, not_forall] at hz
  obtain ⟨i, hi⟩ := hz
  refine cellFlux_eq_zero hρ c (H z) z i ?_
  have h3 : (3 : ℝ) ≤ |(z i : ℝ) - w i| := by
    have : (3 : ℤ) ≤ |z i - w i| := by
      push Not at hi
      omega
    exact_mod_cast this
  have h1 : |y i - x i| < 1 / 4 := by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact (norm_le_pi_norm (y - x) i).trans_lt hy
  have h2 : |(z i : ℝ) - w i| ≤ |y i - z i| + |y i - x i| + |x i - w i| := by
    have e : (z i : ℝ) - w i = -(y i - z i) + (y i - x i) + (x i - w i) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans_eq ?_) le_rfl)
    rw [abs_neg]
  have h4 := hx i
  linarith

theorem contDiff_cellFlux (hFR : FieldRegularity.Stmt) (hd : 1 ≤ d) {ρ : Vec d → ℝ}
    (hρ : IsBump ρ) (c : Vec d) (H : Terminal d n → ℝ) (z : Fin d → ℤ) :
    ContDiff ℝ ∞ (cellFlux ρ c H z) := by
  classical
  have e : cellFlux ρ c H z =
      fluxField ρ c (fun z' => if z' = z then H else flatCurrent c) := by
    funext x
    rw [fluxField, tsum_eq_single z]
    · simp
    · intro z' hz'
      simp [cellFlux, hz']
  rw [e]
  exact ((hFR d n ρ hd hρ).2 c _).1

theorem measurable_cellFlux {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Vec d → ℝ) (c : Vec d) {H : Ω → Terminal d n → ℝ} (hH : ∀ a, Measurable fun s => H s a)
    (z : Fin d → ℤ) (x : Vec d) : Measurable fun s => cellFlux ρ c (H s) z x :=
  Finset.measurable_sum _ fun a _ => (((hH a).sub_const _).mul_const _).smul_const _

theorem measurable_pairCurrent {S : Type*} [MeasurableSpace S] (F : Level d n S)
    (hnet : ∀ a b, Measurable fun s => F.net s a b) {u₁ u₂ : Sample d S → Contact d n → ℝ}
    (h₁ : ∀ y, Measurable fun x => u₁ x y) (h₂ : ∀ y, Measurable fun x => u₂ x y)
    (z : Fin d → ℤ) (a : Terminal d n) :
    Measurable fun x => pairCurrent F (u₁ x) (u₂ x) x z a := by
  have hf : ∀ a b, Measurable fun x : Sample d S => F.field x z a b := fun a b =>
    ((hnet a b).comp (measurable_pi_apply z)).const_mul _
  simp only [pairCurrent, Pi.smul_apply, Pi.sub_apply, mulVec, dotProduct, transpose_apply,
    cellVolt, smul_eq_mul]
  exact ((Finset.measurable_sum _ fun b _ => (hf a b).mul (h₁ _)).sub
    (Finset.measurable_sum _ fun b _ => (hf b a).mul (h₂ _))).const_mul _

/-- The derivatives of `J` on a cell, from those of the `J_z`. -/
theorem vecNormSq_coordDeriv_flux_le (hFR : FieldRegularity.Stmt) (hd : 1 ≤ d) {ρ : Vec d → ℝ}
    (hρ : IsBump ρ) (c : Vec d) (H : (Fin d → ℤ) → Terminal d n → ℝ) (w : Fin d → ℤ)
    {x : Vec d} (hx : ∀ i, |x i - w i| ≤ 1 / 2) {k : ℕ} (l : Fin k → Fin d) :
    ENNReal.ofReal (vecNormSq (coordDeriv 1 l (fluxField ρ c H) x)) ≤
      (latticeBox 2 w).card * ∑ z ∈ latticeBox 2 w,
        ⨆ y, ENNReal.ofReal (vecNormSq (coordDeriv 1 l (cellFlux ρ c (H z) z) y)) := by
  have hz : ∀ z, ContDiff ℝ ∞ (cellFlux ρ c (H z) z) := fun z =>
    contDiff_cellFlux hFR hd hρ c (H z) z
  have hsum : ContDiff ℝ ∞ fun y => ∑ z ∈ latticeBox 2 w, cellFlux ρ c (H z) z y :=
    ContDiff.sum fun z _ => hz z
  have e : coordDeriv 1 l (fluxField ρ c H) x =
      ∑ z ∈ latticeBox 2 w, coordDeriv 1 l (cellFlux ρ c (H z) z) x := by
    rw [coordDeriv_eq_apply 1 l ((hFR d n ρ hd hρ).2 c H).1,
      ((fluxField_eventuallyEq hρ c H w hx).iteratedFDeriv ℝ k).eq_of_nhds,
      iteratedFDeriv_fun_sum_apply fun z _ => ((hz z).of_le (by exact_mod_cast le_top)).contDiffAt,
      _root_.sum_apply]
    exact Finset.sum_congr rfl fun z _ => (coordDeriv_eq_apply 1 l (hz z) x).symm
  set v : (Fin d → ℤ) → Vec d := fun z => coordDeriv 1 l (cellFlux ρ c (H z) z) x with hv
  have h1 : vecNormSq (∑ z ∈ latticeBox 2 w, v z) ≤
      (latticeBox 2 w).card * ∑ z ∈ latticeBox 2 w, vecNormSq (v z) := by
    unfold vecNormSq vecDot
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_apply, ← sq]
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    simp only [sq]
  have h0 : ∀ u : Vec d, 0 ≤ vecNormSq u := fun u => by
    unfold vecNormSq vecDot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [e]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun z _ => h0 _]
  exact mul_le_mul' le_rfl (Finset.sum_le_sum fun z _ =>
    le_iSup (fun y => ENNReal.ofReal (vecNormSq (coordDeriv 1 l (cellFlux ρ c (H z) z) y))) x)

/-! ## Measurability of suprema -/

theorem measurable_essSup_section {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [SFinite ν] {f : α → β → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable fun a => essSup (f a) ν := by
  refine measurable_of_Ioi fun t => ?_
  have e : (fun a => essSup (f a) ν) ⁻¹' Set.Ioi t =
      {a | ν (Prod.mk a ⁻¹' {p : α × β | t < f p.1 p.2}) = 0}ᶜ := by
    ext a
    have h : essSup (f a) ν ≤ t ↔ ν (Prod.mk a ⁻¹' {p : α × β | t < f p.1 p.2}) = 0 := by
      have h1 : ν (Prod.mk a ⁻¹' {p : α × β | t < f p.1 p.2}) = 0 ↔ ∀ᵐ b ∂ν, f a b ≤ t := by
        rw [ae_iff]
        simp only [not_le]
        rfl
      rw [h1]
      exact ⟨fun h => (ENNReal.ae_le_essSup (f a)).mono fun b hb => hb.trans h,
        fun h => essSup_le_of_ae_le t h⟩
    rw [Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_ofPred_eq, ← h, not_le]
  rw [e]
  exact ((measurable_measure_prodMk_left (measurableSet_lt measurable_const hf))
    (measurableSet_singleton 0)).compl

theorem measurable_iSup_of_continuous {α X : Type*} [MeasurableSpace α] [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X] {f : α → X → ℝ≥0∞}
    (hc : ∀ a, Continuous (f a)) (hm : ∀ x, Measurable fun a => f a x) :
    Measurable fun a => ⨆ x, f a x := by
  have e : (fun a => ⨆ x, f a x) = fun a => ⨆ m, f a (TopologicalSpace.denseSeq X m) := by
    funext a
    refine le_antisymm (iSup_le fun x => ?_) (iSup_le fun m => le_iSup (f a) _)
    refine (TopologicalSpace.denseRange_denseSeq X).induction_on
      (p := fun x => f a x ≤ ⨆ m, f a (TopologicalSpace.denseSeq X m)) x
      (isClosed_le (hc a) continuous_const) fun m => ?_
    exact le_iSup (fun m => f a (TopologicalSpace.denseSeq X m)) m
  rw [e]
  exact Measurable.iSup fun m => hm _

end PotentialMoments

end HDHC
