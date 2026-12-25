module

public import HDHC.Defs.Compact.Fields
public import HDHC.Defs.Network.Facts
public import HDHC.Defs.SanityLinear
public import HDHC.Proofs.Compact.EllipsoidCells
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Deterministic facts for the tail of kernel means

Used for `TailFour.Stmt`, node C8: the second moment of a kernel mean is at most the mean of the
second moment of the field, the fields are bounded cell by cell, and the determinant and the support
of a long ellipsoidal kernel.
-/

public section

open MeasureTheory Matrix
open scoped ContDiff ENNReal

namespace HDHC.K7

variable {d n : ℕ}

/-! ## The cell of a point -/

/-- The center of a cell that contains `y`. -/
noncomputable def cellOf (y : Vec d) : Fin d → ℤ := fun i => round (y i)

theorem abs_sub_cellOf_le (y : Vec d) (i : Fin d) : |y i - (cellOf y i : ℝ)| ≤ 1 / 2 :=
  abs_sub_round (y i)

theorem sub_cellOf_mem (y : Vec d) : y - intVec (cellOf y) ∈ closedCell d := fun i =>
  abs_sub_cellOf_le y i

theorem measurable_cellOf : Measurable (cellOf (d := d)) := by
  refine Measurable.of_eval fun i => ?_
  unfold cellOf
  simp only [round_eq]
  exact Int.measurable_floor.comp ((measurable_pi_apply i).add_const _)

theorem measurableSet_cell (z : Fin d → ℤ) :
    MeasurableSet {y : Vec d | y - intVec z ∈ closedCell d} := by
  have h : {y : Vec d | y - intVec z ∈ closedCell d} =
      ⋂ i, {y : Vec d | |y i - (z i : ℝ)| ≤ 1 / 2} := by
    ext y
    simp [closedCell, intVec]
  rw [h]
  exact MeasurableSet.iInter fun i => measurableSet_le
    (continuous_abs.measurable.comp ((measurable_pi_apply i).sub_const _)) measurable_const

/-! ## The flux of one cell -/

/-- `J_z` vanishes at the points which are farther than `3/2` from the center of the cell. -/
theorem abs_sub_lt_of_cellFlux_ne_zero {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    (H : Terminal d n → ℝ) (z : Fin d → ℤ) (x : Vec d) (h : cellFlux ρ c H z x ≠ 0)
    (i : Fin d) : |x i - (z i : ℝ)| < 3 / 2 := by
  by_contra hfar
  rw [not_lt] at hfar
  refine h (Finset.sum_eq_zero fun a _ => ?_)
  have h0 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ρ (x - intVec z - t • a.point) = 0 := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    obtain ⟨w, hw, hxw⟩ := hρ.support hmem
    rw [zero_add, one_mulVec] at hxw
    have h1 := Finset.single_le_sum (f := fun k => w k * w k) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
    have h2 : w i * w i < 1 := h1.trans_lt hw
    have h3 : w i = x i - (z i : ℝ) - t * a.point i := by
      rw [← hxw]
      simp [intVec]
    have h4 : |a.point i| ≤ 1 / 2 := a.point_mem i
    have h5 : |t * a.point i| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans h4
    have h6 : (1 : ℝ) ≤ |w i| := by
      have h7 := abs_sub_abs_le_abs_sub (x i - (z i : ℝ)) (t * a.point i)
      rw [h3]
      linarith
    nlinarith [sq_abs (w i), abs_nonneg (w i)]
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) h0]
  simp

theorem continuous_cellFlux {ρ : Vec d → ℝ} (hρ : Continuous ρ) (c : Vec d)
    (H : Terminal d n → ℝ) (z : Fin d → ℤ) : Continuous (cellFlux ρ c H z) := by
  unfold cellFlux
  refine continuous_finsetSum _ fun a _ => ?_
  have h : Continuous fun x : Vec d => ∫ t in (0 : ℝ)..1, ρ (x - intVec z - t • a.point) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : Vec d) (t : ℝ) => ρ (x - intVec z - t • a.point)) ?_ 0 1
    exact hρ.comp ((continuous_fst.sub continuous_const).sub
      (continuous_snd.smul continuous_const))
  exact (h.const_mul (H a - flatCurrent c a)).smul continuous_const

theorem measurable_cellFlux_apply {S : Type*} [MeasurableSpace S] (ρ : Vec d → ℝ) (c : Vec d)
    {H : S → Terminal d n → ℝ} (hH : ∀ a, Measurable fun s => H s a) (z : Fin d → ℤ)
    (x : Vec d) : Measurable fun s => cellFlux ρ c (H s) z x := by
  unfold cellFlux
  refine Measurable.of_eval fun j => ?_
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.measurable_sum _ fun a _ =>
    (((hH a).sub_const _).mul_const _).mul_const _

/-- `J` is the sum of the fluxes of the cells next to the cell of the point. -/
theorem fluxField_eq_sum {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    (H : (Fin d → ℤ) → Terminal d n → ℝ) (y : Vec d) :
    fluxField ρ c H y =
      ∑ z ∈ Fintype.piFinset (fun i => Finset.Icc (cellOf y i - 1) (cellOf y i + 1)),
        cellFlux ρ c (H z) z y := by
  refine tsum_eq_sum fun z hz => ?_
  by_contra h
  refine hz (Fintype.mem_piFinset.2 fun i => ?_)
  have h1 := abs_lt.1 (abs_sub_lt_of_cellFlux_ne_zero hρ c (H z) z y h i)
  have h2 := abs_le.1 (abs_sub_cellOf_le y i)
  have h3 : ((cellOf y i - 2 : ℤ) : ℝ) < z i := by push_cast; linarith
  have h4 : (z i : ℝ) < ((cellOf y i + 2 : ℤ) : ℝ) := by push_cast; linarith
  rw [Int.cast_lt] at h3 h4
  exact Finset.mem_Icc.2 ⟨by omega, by omega⟩

theorem card_neighbours (z : Fin d → ℤ) :
    (Fintype.piFinset fun i => Finset.Icc (z i - 1) (z i + 1)).card = 3 ^ d := by
  rw [Fintype.card_piFinset]
  have h : ∀ i, (Finset.Icc (z i - 1) (z i + 1)).card = 3 := fun i => by
    rw [Int.card_Icc, show z i + 1 + 1 - (z i - 1) = 3 by ring]
    rfl
  simp [h]

theorem vecNormSq_sum_le {ι : Type*} (t : Finset ι) (f : ι → Vec d) :
    vecNormSq (∑ i ∈ t, f i) ≤ t.card * ∑ i ∈ t, vecNormSq (f i) := by
  unfold vecNormSq vecDot
  rw [Finset.sum_comm (s := t), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := sq_sum_le_card_mul_sum_sq (s := t) (f := fun i => f i j)
  simpa only [Finset.sum_apply, sq] using h

/-! ## Measurability of the suprema over a cell -/

theorem measurable_essSup_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} [SFinite μ] {f : α × β → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun a => essSup (fun b => f (a, b)) μ := by
  refine measurable_of_Iic fun c => ?_
  have h : (fun a => essSup (fun b => f (a, b)) μ) ⁻¹' Set.Iic c =
      {a | μ (Prod.mk a ⁻¹' {p | c < f p}) = 0} := by
    ext a
    have h1 : essSup (fun b => f (a, b)) μ ≤ c ↔ ∀ᵐ b ∂μ, f (a, b) ≤ c :=
      ⟨fun h => (ENNReal.ae_le_essSup _).mono fun b hb => hb.trans h,
        fun h => essSup_le_of_ae_le c h⟩
    rw [Set.mem_preimage, Set.mem_Iic, h1, ae_iff]
    simp only [not_le]
    rfl
  rw [h]
  exact measurable_measure_prodMk_left (measurableSet_lt measurable_const hf)
    (measurableSet_singleton 0)

theorem measurable_iSup_of_continuous {S X : Type*} [MeasurableSpace S] [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X] {g : S → X → ℝ≥0∞}
    (hm : ∀ x, Measurable fun s => g s x) (hc : ∀ s, Continuous (g s)) :
    Measurable fun s => ⨆ x, g s x := by
  have h : (fun s => ⨆ x, g s x) =
      fun s => ⨆ k : ℕ, g s (TopologicalSpace.denseSeq X k) := by
    funext s
    refine le_antisymm (iSup_le fun x => ?_) (iSup_le fun k => le_iSup (g s) _)
    have h1 : IsClosed {x | g s x ≤ ⨆ k : ℕ, g s (TopologicalSpace.denseSeq X k)} :=
      isClosed_le (hc s) continuous_const
    have h2 := h1.closure_subset_iff.2
      (Set.range_subset_iff.2 fun k => le_iSup (fun k => g s (TopologicalSpace.denseSeq X k)) k)
    rw [(TopologicalSpace.denseRange_denseSeq X).closure_range] at h2
    exact h2 (Set.mem_univ x)
  rw [h]
  exact Measurable.iSup fun k => hm _

/-! ## Cauchy-Schwarz for a kernel mean -/

/-- `|∫ k g|² ≤ (∫ |k|) ∫ |k| |g|²`. -/
theorem ofReal_vecNormSq_integral_le {k : Vec d → ℝ} {g : Vec d → Vec d} (hk : Measurable k)
    (hg : Measurable g) :
    ENNReal.ofReal (vecNormSq (∫ y, k y • g y)) ≤
      (∫⁻ y, ENNReal.ofReal |k y|) *
        ∫⁻ y, ENNReal.ofReal |k y| * ENNReal.ofReal (vecNormSq (g y)) := by
  by_cases hi : Integrable (fun y => k y • g y)
  swap
  · have : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
    rw [integral_undef hi, this, ENNReal.ofReal_zero]
    exact zero_le
  have hcomp : ∀ i, (∫ y, k y • g y) i = ∫ y, k y * g y i := fun i =>
    eval_integral (fun j => hi.eval j) i
  have hsq : ∀ v : Vec d, ENNReal.ofReal (vecNormSq v) = ∑ i, ENNReal.ofReal (v i ^ 2) := by
    intro v
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    congr 1
    simp only [vecNormSq, vecDot, sq]
  have hone : ∀ i, ENNReal.ofReal ((∫ y, k y * g y i) ^ 2) ≤
      (∫⁻ y, ENNReal.ofReal |k y|) *
        ∫⁻ y, ENNReal.ofReal |k y| * ENNReal.ofReal (g y i ^ 2) := by
    intro i
    set a : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal |k y| with ha
    set b : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal |g y i| with hb
    have ham : Measurable a := (continuous_abs.measurable.comp hk).ennreal_ofReal
    have hbm : Measurable b :=
      (continuous_abs.measurable.comp ((measurable_pi_apply i).comp hg)).ennreal_ofReal
    have h1 : ‖∫ y, k y * g y i‖ₑ ≤ ∫⁻ y, a y * b y := by
      refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun y => ?_)
      rw [enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    have hhalf : ∀ x : ℝ≥0∞, x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := fun x => by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), add_halves,
        ENNReal.rpow_one]
    have hsqhalf : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
    have h2 : ∫⁻ y, a y * b y ≤ (∫⁻ y, a y) ^ (1 / 2 : ℝ) *
        (∫⁻ y, a y * b y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        (f := fun y => a y ^ (1 / 2 : ℝ)) (g := fun y => a y ^ (1 / 2 : ℝ) * b y)
        (ham.pow_const _).aemeasurable ((ham.pow_const _).mul hbm).aemeasurable
      have h4 : ∀ y, ((fun y => a y ^ (1 / 2 : ℝ)) * fun y => a y ^ (1 / 2 : ℝ) * b y) y =
          a y * b y := fun y => by
        rw [Pi.mul_apply, ← mul_assoc, hhalf]
      have h5 : ∀ y, (a y ^ (1 / 2 : ℝ) * b y) ^ (2 : ℝ) = a y * b y ^ (2 : ℝ) := fun y => by
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, hsqhalf]
      simp only [h4, h5, hsqhalf] at h3
      exact h3
    have h6 := ENNReal.rpow_le_rpow (h1.trans h2) zero_le_two
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, hsqhalf, hsqhalf] at h6
    have h7 : ‖∫ y, k y * g y i‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((∫ y, k y * g y i) ^ 2) := by
      rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
        sq_abs]
    have h8 : ∀ y, b y ^ (2 : ℝ) = ENNReal.ofReal (g y i ^ 2) := fun y => by
      rw [hb]
      simp only
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [h7] at h6
    simpa only [h8] using h6
  rw [hsq]
  simp only [hcomp]
  refine (Finset.sum_le_sum fun i _ => hone i).trans_eq ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← lintegral_finsetSum]
  · exact lintegral_congr fun y => by rw [← Finset.mul_sum, hsq]
  · intro i _
    exact (continuous_abs.measurable.comp hk).ennreal_ofReal.mul
      (((measurable_pi_apply i).comp hg).pow_const 2).ennreal_ofReal

/-! ## Long ellipsoids -/

theorem vecNormSq_mulVec_le (A : Mat d) (w : Vec d) :
    vecNormSq (A *ᵥ w) ≤ opNorm A ^ 2 * vecNormSq w := by
  have h := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).le_opNorm (WithLp.toLp 2 w)
  have h1 : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A (WithLp.toLp 2 w) =
      WithLp.toLp 2 (A *ᵥ w) := Matrix.toEuclideanCLM_toLp A w
  rw [h1] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rwa [mul_pow, norm_toLp_sq, norm_toLp_sq] at h2

/-- `|det M| ≤ ‖M‖^d`, by comparing the volumes of the ellipsoids. -/
theorem abs_det_le_opNorm_pow (M : Mat d) (hM : 0 < opNorm M) : |M.det| ≤ opNorm M ^ d := by
  have hsub : ellipsoid 0 M ⊆ ellipsoid 0 (opNorm M • 1) := by
    rintro x ⟨w, hw, rfl⟩
    refine ⟨(opNorm M)⁻¹ • (M *ᵥ w), ?_, ?_⟩
    · have h1 : vecNormSq ((opNorm M)⁻¹ • (M *ᵥ w)) =
          (opNorm M)⁻¹ ^ 2 * vecNormSq (M *ᵥ w) := by
        unfold vecNormSq vecDot
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
      rw [h1, inv_pow, inv_mul_lt_iff₀ (pow_pos hM 2), mul_one]
      exact (vecNormSq_mulVec_le M w).trans_lt
        ((mul_lt_mul_of_pos_left hw (pow_pos hM 2)).trans_eq (mul_one _))
    · rw [smul_mulVec, one_mulVec, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
  have h := measure_mono (μ := volume) hsub
  rw [volume_ellipsoid, volume_ellipsoid, det_smul, det_one, mul_one, Fintype.card_fin,
    ENNReal.mul_le_mul_iff_left volume_eucBall_pos.ne' volume_eucBall_lt_top.ne,
    abs_of_nonneg (pow_nonneg hM.le d)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hM.le d)).1 h

theorem volume_eucBall_le : volume (eucBall d) ≤ 2 ^ d := by
  have h : eucBall d ⊆ Metric.closedBall (0 : Vec d) 1 := by
    intro w hw
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : w i * w i ≤ vecNormSq w :=
      Finset.single_le_sum (f := fun i => w i * w i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    exact abs_le_one_iff_mul_self_le_one.2 (h1.trans (le_of_lt hw))
  refine (measure_mono h).trans_eq ?_
  rw [Real.volume_pi_closedBall _ zero_le_one, mul_one, Fintype.card_fin,
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

end HDHC.K7
