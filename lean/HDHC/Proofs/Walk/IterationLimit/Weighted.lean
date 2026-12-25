module

public import HDHC.Statements.Walk.LossMoments
public import HDHC.Proofs.Walk.IterationLimit.Constant
public import HDHC.Proofs.Walk.IterationLimit.Limit
public import HDHC.Proofs.Walk.IterationChoice.Data
public import HDHC.Proofs.Walk.IterationChoice.Facts
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The bounds with weights for the limit voltage

Helpers for `IterationLimit.Stmt`: the tail `u_{T_j} - u` is bounded by the energies of the
increments, and the weights are removed from the energies of the increments by (6.16).
-/

public section

open MeasureTheory Filter Topology Matrix
open scoped ENNReal

namespace HDHC.W9

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst}
  {K U T₀ ca cq : ℝ} {p : Vec d}

/-- The energy of a cell is continuous in the differences of the voltage. -/
theorem tendsto_cellE {A : (Fin d → ℤ) → CellMap d n} {z : Fin d → ℤ} (hA : IsNetwork (A z))
    {v : ℕ → Contact d n → ℝ} {w : Contact d n → ℝ}
    (h : ∀ y y', Tendsto (fun m => v m y - v m y') atTop (𝓝 (w y - w y'))) :
    Tendsto (fun m => cellE A z (v m)) atTop (𝓝 (cellE A z w)) := by
  have e : ∀ u : Terminal d n → ℝ,
      energy (A z) u = 1 / 2 * ∑ x, ∑ y, -A z x y * ‖u x - u y‖ ^ 2 := hA.energy_eq
  simp only [cellE, e, cellVolt]
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_)
  exact ((h _ _).norm.pow 2).const_mul _

/-- `E Y E(u_{T_j} - u) ≤ C r^{2j+2} / (1-r)²` if `E Y E(v_i) ≤ C r^{2i}`. -/
theorem tail_bound (hE : E.IsEnvironment s K U)
    (hvm : ∀ j y, Measurable fun x => E.volt p (dyadicTime T₀ j) x y)
    {u : Sample d S → Contact d n → ℝ}
    (hlim : ∀ᵐ x ∂E.law, ∀ y y', Tendsto (fun j =>
      E.volt p (dyadicTime T₀ j) x y - E.volt p (dyadicTime T₀ j) x y') atTop
        (𝓝 (u x y - u x y')))
    {Y : Sample d S → ℝ≥0∞} (hY : Measurable Y) (hYt : ∀ x, Y x ≠ ∞)
    {r C : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hC : 0 ≤ C)
    (h : ∀ i, ∫⁻ x, Y x * ENNReal.ofReal
      (cellE (E.field x) 0 (E.increment p T₀ (i + 1) x)) ∂E.law ≤
        ENNReal.ofReal (C * r ^ (2 * (i + 1)))) (j : ℕ) :
    ∫⁻ x, Y x * ENNReal.ofReal
        (cellE (E.field x) 0 fun y => E.volt p (dyadicTime T₀ j) x y - u x y) ∂E.law ≤
      ENNReal.ofReal (C * r ^ (2 * j + 2) / (1 - r) ^ 2) := by
  set F : ℕ → Sample d S → ℝ≥0∞ := fun m x => Y x * ENNReal.ofReal
    (cellE (E.field x) 0 fun y =>
      E.volt p (dyadicTime T₀ j) x y - E.volt p (dyadicTime T₀ m) x y) with hF
  have hFm : ∀ m, Measurable (F m) := fun m =>
    hY.mul (measurable_cellE hE (fun y => (hvm j y).sub (hvm m y)) 0).ennreal_ofReal
  have hvmi : ∀ i y, Measurable fun x => E.increment p T₀ (i + 1) x y := fun i y =>
    ((hvm (i + 1) y).sub_const _).sub ((hvm i y).sub_const _)
  have hXm : ∀ i, Measurable fun x => Y x * ENNReal.ofReal
      (cellE (E.field x) 0 (E.increment p T₀ (i + 1) x)) := fun i =>
    hY.mul (measurable_cellE hE (hvmi i) 0).ennreal_ofReal
  have hlimF : ∀ᵐ x ∂E.law, Y x * ENNReal.ofReal
        (cellE (E.field x) 0 fun y => E.volt p (dyadicTime T₀ j) x y - u x y) =
      liminf (fun m => F m x) atTop := by
    filter_upwards [hlim, hE.isNetworkField] with x hx hnet
    refine (Tendsto.liminf_eq ?_).symm
    refine ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal ?_) (Or.inr (hYt x))
    refine tendsto_cellE (hnet.regular 0).isNetwork fun y y' => ?_
    have h1 := (tendsto_const_nhds (x := E.volt p (dyadicTime T₀ j) x y -
      E.volt p (dyadicTime T₀ j) x y')).sub (hx y y')
    convert h1 using 2 <;> ring
  rw [lintegral_congr_ae hlimF]
  refine (lintegral_liminf_le hFm).trans (liminf_le_of_frequently_le'
    (Eventually.frequently (eventually_atTop.2 ⟨j, fun m hm => ?_⟩)))
  set Λ : ℝ := ∑ i ∈ Finset.Ico j m, r ^ i with hΛ
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun _ _ => by positivity
  have hΛ1 : Λ ≤ r ^ j / (1 - r) := geom_sum_Ico_le_of_lt_one hr0.le hr1
  have hpt : ∀ᵐ x ∂E.law, F m x ≤ ENNReal.ofReal Λ * ∑ i ∈ Finset.Ico j m,
      ENNReal.ofReal (r ^ i)⁻¹ * (Y x * ENNReal.ofReal
        (cellE (E.field x) 0 (E.increment p T₀ (i + 1) x))) := by
    filter_upwards [hE.isNetworkField] with x hnet
    have hn := (hnet.regular 0).isNetwork
    have htel : cellVolt (fun y => E.volt p (dyadicTime T₀ j) x y -
          E.volt p (dyadicTime T₀ m) x y) 0 =
        -∑ i ∈ Finset.Ico j m, cellVolt (E.increment p T₀ (i + 1) x) 0 := by
      funext a
      have h1 := Finset.sum_Ico_sub
        (fun i => E.corr p (dyadicTime T₀ i) x (glue 0 a)) hm
      simp only [Pi.neg_apply, Finset.sum_apply, cellVolt, WalkEnv.increment]
      rw [h1]
      simp only [WalkEnv.corr]
      ring
    have he : ∀ i, 0 ≤ cellE (E.field x) 0 (E.increment p T₀ (i + 1) x) := fun i =>
      cellE_nonneg hn _
    have h2 : cellE (E.field x) 0 (fun y => E.volt p (dyadicTime T₀ j) x y -
          E.volt p (dyadicTime T₀ m) x y) ≤
        Λ * ∑ i ∈ Finset.Ico j m,
          cellE (E.field x) 0 (E.increment p T₀ (i + 1) x) / r ^ i := by
      rw [cellE, htel, energy_neg_eq hn]
      exact energy_sum_le hn _ _ (fun i _ => by positivity) _
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal h2) _).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hΛ0, ENNReal.ofReal_sum_of_nonneg
      (fun i _ => div_nonneg (he i) (by positivity)), mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), mul_left_comm]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => (hXm i).const_mul _),
    lintegral_finsetSum _ fun i _ => (hXm i).const_mul _]
  have h3 : ∑ i ∈ Finset.Ico j m, ∫⁻ x, ENNReal.ofReal (r ^ i)⁻¹ * (Y x * ENNReal.ofReal
        (cellE (E.field x) 0 (E.increment p T₀ (i + 1) x))) ∂E.law ≤
      ENNReal.ofReal (C * r ^ 2 * Λ) := by
    rw [hΛ, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
      (fun i _ => mul_nonneg (mul_nonneg hC (sq_nonneg _)) (by positivity))]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [lintegral_const_mul _ (hXm i)]
    refine (mul_le_mul_right (h i) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_add, two_mul i, pow_add, pow_add]
    field_simp
  refine (mul_le_mul_right h3 _).trans ?_
  rw [← ENNReal.ofReal_mul hΛ0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : 0 ≤ C * r ^ 2 := mul_nonneg hC (sq_nonneg _)
  have h5 := pow_le_pow_left₀ hΛ0 hΛ1 2
  refine le_trans (le_of_eq (show Λ * (C * r ^ 2 * Λ) = C * r ^ 2 * Λ ^ 2 by ring)) ?_
  refine (mul_le_mul_of_nonneg_left h5 h4).trans (le_of_eq ?_)
  rw [div_pow, ← pow_mul, mul_comm j, pow_add]
  ring

/-- The levels of the iteration with the scale `M`. -/
structure Levels (E : WalkEnv d n S) (p : Vec d) (T₀ σ M : ℝ) : Prop where
  nonneg : 0 ≤ M
  corr : ∀ j : ℕ, E.corrLevel p T₀ j ≤ ENNReal.ofReal (2 ^ (-(σ * j)) * M)
  incr : ∀ j : ℕ, E.meanEnergy (E.increment p T₀ (j + 1)) ≤
    ENNReal.ofReal (2 ^ (-(σ * (j + 1 : ℕ))) * M)
  slope : ∀ j : ℕ, E.slopeEnergy p (dyadicTime T₀ j) ≤ ENNReal.ofReal M

/-- `X_0 = E(u_{T_0})`, `X_j = E(v_j)` on the cell `C_0`. -/
@[expose] noncomputable def cellPart (E : WalkEnv d n S) (p : Vec d) (T₀ : ℝ) :
    ℕ → Sample d S → ℝ≥0∞
  | 0 => fun x => ENNReal.ofReal (cellE (E.field x) 0 (E.volt p T₀ x))
  | j + 1 => fun x => ENNReal.ofReal (cellE (E.field x) 0 (E.increment p T₀ (j + 1) x))

theorem dyadicTime_ge (hT : 1 ≤ T₀) (j : ℕ) : T₀ ≤ dyadicTime T₀ j :=
  le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))

theorem measurable_cellPart (hE : E.IsEnvironment s K U) (hf : MassiveFacts E p K U ca cq)
    (hT : 1 ≤ T₀) (j : ℕ) : Measurable (cellPart E p T₀ j) := by
  cases j with
  | zero => exact (measurable_cellE hE (hf.measurable_volt hT) 0).ennreal_ofReal
  | succ j =>
    refine (measurable_cellE hE (fun y => ?_) 0).ennreal_ofReal
    exact (hf.meas _ (hT.trans (dyadicTime_ge hT _)) y).sub
      (hf.meas _ (hT.trans (dyadicTime_ge hT _)) y)

theorem lintegral_cellPart_le {σ M : ℝ} (hL : Levels E p T₀ σ M) (j : ℕ) :
    ∫⁻ x, cellPart E p T₀ j x ∂E.law ≤ ENNReal.ofReal (2 ^ (-(σ * j)) * M) := by
  cases j with
  | zero =>
    have h := hL.slope 0
    rw [show dyadicTime T₀ 0 = T₀ by simp [dyadicTime]] at h
    simpa [cellPart, WalkEnv.meanEnergy] using le_trans le_self_add h
  | succ j => exact hL.incr j

theorem vecNormSq_le_scale (hf : MassiveFacts E p K U ca cq) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hT : 1 ≤ T₀) {σ M : ℝ} (hL : Levels E p T₀ σ M) :
    vecNormSq p ≤ (2 * K) ^ ca * U * M := by
  have h := (hf.slope T₀ hT).trans (mul_le_mul_right
    (show E.slopeEnergy p T₀ ≤ ENNReal.ofReal M by
      simpa [dyadicTime] using hL.slope 0) _)
  have h0 : 0 ≤ (2 * K) ^ ca * U := mul_nonneg (Real.rpow_nonneg (by linarith) _) hU
  rw [← ENNReal.ofReal_mul h0, ENNReal.ofReal_le_ofReal_iff (mul_nonneg h0 hL.nonneg)] at h
  exact h

/-- `‖X_j‖_{L²} ≤ (2K)^{c_q + c_a + 2} T_j³ M`. -/
theorem lqNorm_cellPart_le (hE : E.IsEnvironment s K U) (hf : MassiveFacts E p K U ca cq)
    (hK : 1 ≤ K) (hU : 0 ≤ U) (hT : 1 ≤ T₀) (hUT : U ≤ T₀) {σ M : ℝ}
    (hL : Levels E p T₀ σ M) (j : ℕ) :
    lqNorm 2 (cellPart E p T₀ j) E.law ≤
      ENNReal.ofReal ((2 * K) ^ (cq + ca + 2) * dyadicTime T₀ j ^ 3 * M) := by
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hM := hL.nonneg
  have hp := vecNormSq_le_scale hf (by linarith) hU hT hL
  have hp0 : 0 ≤ vecNormSq p := by
    rw [vecNormSq, vecDot]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)
  have h1 : ∀ t, 1 ≤ t → lqNorm 2 (fun x =>
      ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t x))) E.law ≤
        ENNReal.ofReal ((2 * K) ^ cq * t ^ 2 * vecNormSq p) := fun t ht =>
    le_trans le_self_add (hf.moment t ht)
  -- the final arithmetic
  have hfin : ∀ t, U ≤ t → 0 ≤ t → 4 * ((2 * K) ^ cq * t ^ 2 * vecNormSq p) ≤
      (2 * K) ^ (cq + ca + 2) * t ^ 3 * M := by
    intro t hUt ht
    have h4 : (4 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    have h5 : vecNormSq p ≤ (2 * K) ^ ca * t * M :=
      hp.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hUt (Real.rpow_nonneg h2K0.le _)) hM)
    have h6 : (2 * K) ^ (cq + ca + 2) = (2 * K) ^ cq * (2 * K) ^ ca * (2 * K) ^ (2 : ℝ) := by
      rw [Real.rpow_add h2K0, Real.rpow_add h2K0]
    have h7 : 0 ≤ (2 * K) ^ cq * t ^ 2 := by positivity
    rw [h6]
    refine (mul_le_mul h4 (mul_le_mul_of_nonneg_left h5 h7) (mul_nonneg h7 hp0)
      (by positivity)).trans (le_of_eq ?_)
    ring
  have htj : ∀ j, U ≤ dyadicTime T₀ j := fun j => hUT.trans (dyadicTime_ge hT j)
  cases j with
  | zero =>
    have e : dyadicTime T₀ 0 = T₀ := by simp [dyadicTime]
    rw [e]
    refine (h1 T₀ hT).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ (hfin T₀ hUT (by linarith))))
    have : 0 ≤ (2 * K) ^ cq * T₀ ^ 2 * vecNormSq p :=
      mul_nonneg (by positivity) hp0
    linarith
  | succ j =>
    have ht1 : 1 ≤ dyadicTime T₀ (j + 1) := hT.trans (dyadicTime_ge hT _)
    have ht0 : 1 ≤ dyadicTime T₀ j := hT.trans (dyadicTime_ge hT _)
    have hle : dyadicTime T₀ j ≤ dyadicTime T₀ (j + 1) := by
      simp only [dyadicTime, pow_succ]
      have : 0 ≤ 2 ^ j * T₀ := mul_nonneg (by positivity) (by linarith)
      linarith
    have hm : ∀ t, 1 ≤ t → Measurable fun x =>
        ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t x)) := fun t ht =>
      (measurable_cellE hE (hf.measurable_volt ht) 0).ennreal_ofReal
    have hpt : ∀ᵐ x ∂E.law, cellPart E p T₀ (j + 1) x ≤
        2 * ENNReal.ofReal (cellE (E.field x) 0 (E.volt p (dyadicTime T₀ (j + 1)) x)) +
          2 * ENNReal.ofReal (cellE (E.field x) 0 (E.volt p (dyadicTime T₀ j) x)) := by
      filter_upwards [hE.isNetworkField] with x hx
      have hn := (hx.regular 0).isNetwork
      have h0 : ∀ v : Contact d n → ℝ, 0 ≤ cellE (E.field x) 0 v := fun v => cellE_nonneg hn v
      have e : cellVolt (E.increment p T₀ (j + 1) x) 0 =
          cellVolt (E.volt p (dyadicTime T₀ (j + 1)) x) 0 -
            cellVolt (E.volt p (dyadicTime T₀ j) x) 0 := by
        funext a
        simp only [cellVolt, WalkEnv.increment, WalkEnv.corr, Pi.sub_apply]
        ring
      simp only [cellPart]
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add
          (mul_nonneg zero_le_two (h0 _)) (mul_nonneg zero_le_two (h0 _))]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [cellE]
      rw [e]
      exact energy_sub_le_two hn _ _
    refine (lqNorm_two_le (hm _ ht1) (hm _ ht0) hpt).trans ?_
    have h2 := h1 _ ht1
    have h3 : lqNorm 2 (fun x => ENNReal.ofReal
        (cellE (E.field x) 0 (E.volt p (dyadicTime T₀ j) x))) E.law ≤
          ENNReal.ofReal ((2 * K) ^ cq * dyadicTime T₀ (j + 1) ^ 2 * vecNormSq p) := by
      refine (h1 _ ht0).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) hle 2) (Real.rpow_nonneg h2K0.le _)) hp0
    refine (add_le_add (mul_le_mul_right h2 _) (mul_le_mul_right h3 _)).trans ?_
    set A : ℝ := (2 * K) ^ cq * dyadicTime T₀ (j + 1) ^ 2 * vecNormSq p with hA
    have hA0 : 0 ≤ A := mul_nonneg (by positivity) hp0
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (mul_nonneg zero_le_two hA0) (mul_nonneg zero_le_two hA0)]
    refine ENNReal.ofReal_le_ofReal (le_trans (by linarith) (hfin _ (htj (j + 1)) (by linarith)))

/-- The maximum of a power of the weights near the cell `C_0`. -/
@[expose] noncomputable def weightMax (E : WalkEnv d n S) (k : ℕ) (a : ℝ) (x : Sample d S) : ℝ≥0∞ :=
  (latticeBox k 0).sup fun z => ENNReal.ofReal (E.weights x z) ^ a

theorem measurable_weightMax (hE : E.IsEnvironment s K U) (k : ℕ) (a : ℝ) :
    Measurable (weightMax E k a) := by
  have h : weightMax E k a = fun x => ⨆ z ∈ latticeBox (d := d) k 0,
      ENNReal.ofReal (E.weights x z) ^ a := by
    funext x
    exact Finset.sup_eq_iSup _ _
  rw [h]
  exact Measurable.biSup _ (latticeBox (d := d) k 0).countable_toSet fun z _ =>
    ((hE.measurable_weight.comp (measurable_pi_apply z)).ennreal_ofReal).pow_const a

theorem weightMax_ne_top (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (x : Sample d S) :
    weightMax E k a x ≠ ∞ := by
  refine ne_of_lt ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun z _ => ?_)
  exact ENNReal.rpow_lt_top_of_nonneg ha ENNReal.ofReal_ne_top

/-- (6.16) for the levels: `E H^a Z ≤ (2K)^c T_0^δ 2^{-a' j} M`. -/
theorem weighted_level (hloss : LossMoments.Stmt) (d : ℕ) (s : WalkConst) (hd : 1 ≤ d)
    (ca cq aw δ σ a' : ℝ) (k : ℕ) (haw : 1 ≤ aw) (hδ : 0 < δ) (hσ : σ ≤ 1)
    (ha' : a' + δ ≤ σ) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ T₀ M : ℝ, 1 ≤ T₀ → 0 ≤ M →
      ∀ (j : ℕ) (Z : Sample d S → ℝ≥0∞), Measurable Z →
      ∫⁻ x, Z x ∂E.law ≤ ENNReal.ofReal (2 ^ (-(σ * j)) * M) →
      lqNorm 2 Z E.law ≤ ENNReal.ofReal ((2 * K) ^ (cq + ca + 2) * dyadicTime T₀ j ^ 3 * M) →
      ∫⁻ x, weightMax E k aw x * Z x ∂E.law ≤
        ENNReal.ofReal ((2 * K) ^ c * T₀ ^ δ * 2 ^ (-(a' * j)) * M) := by
  set N : ℝ := (((2 * k + 1) ^ d : ℕ) : ℝ) with hN
  set b : ℝ := max (max (cq + ca + 2) 3) N with hb
  have hb1 : 1 ≤ b := le_trans (by norm_num) ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨c, q', h⟩ := hloss d s aw b 2 1 δ hd haw hb1 one_lt_two le_rfl hδ
  refine ⟨max c 0 + 1, add_nonneg (le_max_right _ _) zero_le_one, ?_⟩
  intro n S _ _ E K U hK hU hE T₀ M hT hM j Z hZ hZ1 hZ2
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  set t := dyadicTime T₀ j with ht
  have htT : T₀ ≤ t := dyadicTime_ge hT j
  have ht1 : 1 ≤ t := hT.trans htT
  have ht0 : 0 < t := by linarith
  have h2Kt : (2 : ℝ) ≤ 2 * K * t := by nlinarith
  have hcard : ((latticeBox (d := d) k 0).card : ℝ) ≤ (2 * K * t) ^ b := by
    rw [card_latticeBox]
    refine (le_rpow_self_of_two_le h2Kt (Nat.cast_nonneg _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
  have hlq : lqNorm 2 Z E.law ≤ ENNReal.ofReal ((2 * K * t) ^ b) * ENNReal.ofReal M := by
    refine hZ2.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hM)
    rw [Real.mul_rpow h2K0.le ht0.le]
    refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith)
      ((le_max_left _ _).trans (le_max_left _ _))) ?_ (by positivity) (by positivity)
    rw [← Real.rpow_natCast t 3]
    exact Real.rpow_le_rpow_of_exponent_le ht1
      (by exact_mod_cast (le_max_right (cq + ca + 2) 3).trans (le_max_left _ N))
  have h1 := ((h n S E K U hK hU hE t (latticeBox k 0) ht1 hcard).2.2 Z (ENNReal.ofReal M) hZ
    hlq).1
  refine le_trans h1 ?_
  have h2 : ENNReal.ofReal (t ^ (-(1 : ℝ))) * ENNReal.ofReal M ≤
      ENNReal.ofReal (2 ^ (-(σ * j)) * M) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hM)
    rw [Real.rpow_neg_one]
    have h3 : t⁻¹ ≤ (2 ^ j : ℝ)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      rw [ht, dyadicTime]
      exact le_mul_of_one_le_right (by positivity) hT
    refine h3.trans ?_
    rw [← Real.rpow_natCast 2 j, ← Real.rpow_neg zero_le_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (neg_le_neg (mul_le_of_le_one_left (Nat.cast_nonneg _) hσ))
  refine (mul_le_mul_right (add_le_add hZ1 h2) _).trans ?_
  have h4 : 0 ≤ (2 : ℝ) ^ (-(σ * j)) * M := mul_nonneg (by positivity) hM
  rw [lossFactor, ← ENNReal.ofReal_add h4 h4, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : t ^ δ = 2 ^ (δ * j) * T₀ ^ δ := by
    rw [ht, dyadicTime, Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_natCast 2 j,
      ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ)]
  have h6 : (2 : ℝ) ^ (δ * j) * 2 ^ (-(σ * j)) ≤ 2 ^ (-(a' * j)) := by
    rw [← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have := mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    nlinarith
  have h7 : 2 * (2 * K) ^ c ≤ (2 * K) ^ (max c 0 + 1) := by
    rw [Real.rpow_add h2K0, Real.rpow_one, mul_comm]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)) h2K
      zero_le_two (by positivity)
  have hT0 : 0 ≤ T₀ ^ δ := Real.rpow_nonneg (by linarith) _
  rw [h5]
  calc (2 * K) ^ c * (2 ^ (δ * j) * T₀ ^ δ) * (2 ^ (-(σ * j)) * M + 2 ^ (-(σ * j)) * M)
      = (2 * (2 * K) ^ c) * T₀ ^ δ * (2 ^ (δ * j) * 2 ^ (-(σ * j))) * M := by ring
    _ ≤ (2 * K) ^ (max c 0 + 1) * T₀ ^ δ * 2 ^ (-(a' * j)) * M := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right h7 hT0) h6
          (by positivity) (mul_nonneg (by positivity) hT0)) hM

end HDHC.W9
