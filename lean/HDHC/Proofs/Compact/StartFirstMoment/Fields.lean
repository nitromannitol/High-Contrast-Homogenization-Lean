module

public import HDHC.Proofs.Compact.ResidualVoltage.Cutoff
public import HDHC.Defs.Compact.Fields
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The variables of one cell of the two continuous fields

Helpers for node C12. The variable `X_z` of (7.6) on the cell `z`, a majorant `G` of `|F|² + |J|²`
at almost every point by the variables of the cells nearby, and the regularity of `Φ` and `J`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.K9

variable {d n : ℕ}

/-! ## The potential is locally Lipschitz -/

theorem locallyLipschitz_cornerInterp (f : (Fin d → ℤ) → ℝ) :
    LocallyLipschitz (cornerInterp f) := by
  intro y₀
  obtain ⟨z, hz⟩ := Interp.exists_mem_closedCell y₀
  set S := Finset.Icc (z - 2) (z + 3) with hS
  set M := ∑ q ∈ S, |f q| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨Real.toNNReal (2 ^ (d + 1) * d * M * √(d : ℝ)), Metric.ball y₀ (1 / 2),
    Metric.ball_mem_nhds _ (by norm_num), LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_⟩
  have hbox : ∀ w ∈ Metric.ball y₀ (1 / 2), ∀ x : Fin d → ℤ, w - intVec x ∈ closedCell d →
      ∀ q ∈ Finset.Icc x (x + 1), q ∈ S := by
    intro w hw x hx q hq
    rw [Finset.mem_Icc] at hq
    have hb : ∀ i, z i - 1 ≤ x i ∧ x i ≤ z i + 1 := fun i => by
      have h1 := abs_le.1 (hz i)
      have h2 := abs_le.1 (hx i)
      have h3 : |w i - y₀ i| < 1 / 2 := by
        rw [← Real.norm_eq_abs, ← Pi.sub_apply]
        exact (norm_le_pi_norm _ i).trans_lt (mem_ball_iff_norm.1 hw)
      rw [abs_lt] at h3
      simp only [Pi.sub_apply, intVec] at h1 h2
      have h4 : (x i : ℝ) < z i + 2 := by linarith
      have h5 : (z i : ℝ) < x i + 2 := by linarith
      norm_cast at h4 h5
      omega
    refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
    · have h6 : x i ≤ q i := hq.1 i
      have := hb i
      change z i - 2 ≤ q i
      omega
    · have h6 : q i ≤ x i + 1 := hq.2 i
      have := hb i
      change q i ≤ z i + 3
      omega
  obtain ⟨x, hx⟩ := Interp.exists_mem_closedCell y
  obtain ⟨x', hx'⟩ := Interp.exists_mem_closedCell y'
  have h := Interp.abs_cornerInterp_diff_le f hx hx' (b := 0) (M := M) hM0 fun q hq => by
    rw [sub_zero]
    refine Finset.single_le_sum (f := fun q => |f q|) (fun _ _ => abs_nonneg _) ?_
    rcases hq with hq | hq
    · exact hbox y hy x hx q hq
    · exact hbox y' hy' x' hx' q hq
  have he : eucDist y y' ≤ √(d : ℝ) * dist y y' := by
    rw [eucDist, ← Real.sqrt_sq (dist_nonneg (x := y) (y := y')), ← Real.sqrt_mul d.cast_nonneg]
    refine Real.sqrt_le_sqrt ?_
    simp only [vecNormSq, vecDot]
    refine (Finset.sum_le_sum (g := fun _ => dist y y' ^ 2) fun i _ => ?_).trans_eq ?_
    · have h1 : |(y - y') i| ≤ dist y y' := by
        rw [dist_eq_norm]
        exact norm_le_pi_norm (y - y') i
      rw [sq, ← abs_mul_abs_self ((y - y') i)]
      exact mul_le_mul h1 h1 (abs_nonneg _) dist_nonneg
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  refine h.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))

theorem locallyLipschitz_potential (a : Vec d) (v : Contact d n → ℝ) :
    LocallyLipschitz (potential a v) := locallyLipschitz_cornerInterp _

/-! ## Measurability -/

theorem measurable_cornerInterp {Ω : Type*} [MeasurableSpace Ω] {f : Ω → (Fin d → ℤ) → ℝ}
    (hf : ∀ q, Measurable fun x => f x q) (y : Vec d) :
    Measurable fun x => cornerInterp (f x) y := by
  obtain ⟨z, hz⟩ := Interp.exists_mem_closedCell y
  simp only [Interp.cornerInterp_eq_sum _ hz]
  exact Finset.measurable_fun_sum _ fun q _ => (hf q).const_mul _

theorem measurable_potential {Ω : Type*} [MeasurableSpace Ω] (a : Vec d)
    {v : Ω → Contact d n → ℝ} (hv : ∀ c, Measurable fun x => v x c) (y : Vec d) :
    Measurable fun x => potential a (v x) y := by
  refine measurable_cornerInterp (fun q => ?_) y
  refine (Finset.measurable_fun_sum _ fun z _ => ?_).const_mul _
  simp only [areaMean, smul_eq_mul, cellVolt]
  exact (Finset.measurable_fun_sum _ fun c _ => ((hv _).sub_const _).const_mul _).const_mul _

/-- The essential supremum of a jointly measurable function is measurable. -/
theorem measurable_essSup_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] {f : α → β → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable fun x => essSup (f x) ν := by
  refine measurable_of_Iic fun t => ?_
  have e : (fun x => essSup (f x) ν) ⁻¹' Set.Iic t =
      (fun x => ν (Prod.mk x ⁻¹' {p : α × β | t < f p.1 p.2})) ⁻¹' {0} := by
    ext x
    have h : Prod.mk x ⁻¹' {p : α × β | t < f p.1 p.2} = {y | ¬ f x y ≤ t} := by
      ext y; simp
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_singleton_iff, h]
    constructor
    · intro h1
      exact ae_iff.1 ((ENNReal.ae_le_essSup (f x)).mono fun y hy => hy.trans h1)
    · intro h1
      exact essSup_le_of_ae_le t (ae_iff.2 h1)
  rw [e]
  exact measurable_measure_prodMk_left (measurableSet_lt measurable_const hf)
    (measurableSet_singleton 0)

/-! ## The field `J` -/

/-- A point of the support of `J_z` lies within two cells of `z`. -/
theorem abs_sub_le_of_cellFlux_ne {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    (H : Terminal d n → ℝ) (z : Fin d → ℤ) {y : Vec d} (h : cellFlux ρ c H z y ≠ 0)
    (i : Fin d) : |y i - z i| ≤ 3 / 2 := by
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : (∫ t in (0 : ℝ)..1, ρ (y - intVec z - t • a.point)) ≠ 0 := fun h0 =>
    ha (by rw [h0, mul_zero, zero_smul])
  have h2 : ∃ t ∈ Set.uIoc (0 : ℝ) 1, ρ (y - intVec z - t • a.point) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h1 (intervalIntegral.integral_zero_ae (ae_of_all _ hc))
  obtain ⟨t, ht, h3⟩ := h2
  rw [Set.uIoc_of_le zero_le_one] at ht
  have h4 := (norm_le_pi_norm _ i).trans
    (norm_le_one_of_vecNormSq (norm_le_one_of_bump hρ h3))
  rw [Real.norm_eq_abs] at h4
  have h5 := a.point_mem i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, intVec] at h4
  have h6 : |t * a.point i| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos ht.1]
    exact (mul_le_mul ht.2 h5 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h7 := abs_le.1 h4
  have h8 := abs_le.1 h6
  rw [abs_le]
  constructor <;> linarith

theorem continuous_cellFlux {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    (H : Terminal d n → ℝ) (z : Fin d → ℤ) : Continuous (cellFlux ρ c H z) := by
  unfold cellFlux
  refine continuous_finsetSum _ fun a _ =>
    Continuous.fun_smul (Continuous.fun_mul continuous_const ?_) continuous_const
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact hρ.contDiff.continuous.comp ((continuous_fst.sub continuous_const).sub
    (continuous_snd.smul continuous_const))

/-- The cell of a point. -/
noncomputable def cellOf (y : Vec d) : Fin d → ℤ := fun i => ⌊y i + 1 / 2⌋

theorem sub_cellOf_mem (y : Vec d) : y - intVec (cellOf y) ∈ closedCell d := fun i => by
  have h1 := Int.floor_le (y i + 1 / 2)
  have h2 := Int.lt_floor_add_one (y i + 1 / 2)
  rw [abs_le]
  simp only [Pi.sub_apply, intVec, cellOf]
  constructor <;> linarith

theorem measurable_cellOf : Measurable (cellOf (d := d)) :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).add_const _).floor

theorem mem_latticeBox_iff (k : ℕ) (z w : Fin d → ℤ) :
    w ∈ latticeBox k z ↔ ∀ i, |w i - z i| ≤ k := by
  simp only [latticeBox, Finset.mem_Icc, Pi.le_def, abs_le]
  constructor
  · rintro ⟨h1, h2⟩ i
    have := h1 i
    have := h2 i
    omega
  · intro h
    exact ⟨fun i => by have := (h i).1; omega, fun i => by have := (h i).2; omega⟩

theorem card_latticeBox_two (z : Fin d → ℤ) : (latticeBox 2 z).card = 5 ^ d := by
  rw [latticeBox, Pi.card_Icc]
  have h : ∀ i, (Finset.Icc (z i - (2 : ℕ)) (z i + (2 : ℕ))).card = 5 := fun i => by
    simp only [Int.card_Icc]; omega
  rw [Finset.prod_congr rfl fun i _ => h i]
  simp

theorem cellFlux_eq_zero {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d) (H : Terminal d n → ℝ)
    {z : Fin d → ℤ} {y y' : Vec d} (hy : ‖y' - y‖ < 1 / 2)
    (hz : z ∉ latticeBox 2 (cellOf y)) : cellFlux ρ c H z y' = 0 := by
  by_contra h
  refine hz ((mem_latticeBox_iff _ _ _).2 fun i => ?_)
  have h1 := abs_le.1 (abs_sub_le_of_cellFlux_ne hρ c H z h i)
  have h2 := abs_le.1 (sub_cellOf_mem y i)
  have h3 : |y' i - y i| < 1 / 2 := by
    rw [← Real.norm_eq_abs, ← Pi.sub_apply]
    exact (norm_le_pi_norm _ i).trans_lt hy
  rw [abs_lt] at h3
  simp only [Pi.sub_apply, intVec] at h2
  have h4 : ((z i : ℝ) - cellOf y i) < 3 := by linarith
  have h5 : -(3 : ℝ) < (z i : ℝ) - cellOf y i := by linarith
  norm_cast at h4 h5
  rw [abs_le]
  omega

theorem fluxField_eq_sum {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    (H : (Fin d → ℤ) → Terminal d n → ℝ) {y y' : Vec d} (hy : ‖y' - y‖ < 1 / 2) :
    fluxField ρ c H y' = ∑ z ∈ latticeBox 2 (cellOf y), cellFlux ρ c (H z) z y' :=
  tsum_eq_sum fun _ hz => cellFlux_eq_zero hρ c _ hy hz

theorem contDiff_fluxField {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    {H : (Fin d → ℤ) → Terminal d n → ℝ} (h : ∀ z, ContDiff ℝ ∞ (cellFlux ρ c (H z) z)) :
    ContDiff ℝ ∞ (fluxField ρ c H) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  refine (ContDiff.sum (s := latticeBox 2 (cellOf y)) fun z _ => h
    z).contDiffAt.congr_of_eventuallyEq
    ?_
  filter_upwards [Metric.ball_mem_nhds y (by norm_num : (0 : ℝ) < 1 / 2)] with y' hy'
  exact fluxField_eq_sum hρ c H (mem_ball_iff_norm.1 hy')

theorem continuous_fluxField {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    (H : (Fin d → ℤ) → Terminal d n → ℝ) : Continuous (fluxField ρ c H) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  refine ((continuous_finsetSum (latticeBox 2 (cellOf y)) fun z _ =>
    continuous_cellFlux hρ c (H z) z).continuousAt).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds y (by norm_num : (0 : ℝ) < 1 / 2)] with y' hy'
  exact fluxField_eq_sum hρ c H (mem_ball_iff_norm.1 hy')

/-! ## The variable of a cell -/

section Cell

variable {S : Type*}

/-- The oscillation `‖φ - Φ(z)‖²_{ω, C_z}`. -/
noncomputable def oscVar (a : Vec d) (v : Contact d n → ℝ) (z : Fin d → ℤ) : ℝ :=
  areaNormSq fun i : Terminal d n =>
    v (glue z i) - vecDot a (glue z i).point - potential a v (intVec z)

/-- The variable `X_z` of (7.6) with the derivative of order zero. -/
noncomputable def cellVar (F : Level d n S) (ρ : Vec d → ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (z : Fin d → ℤ) (x : Sample d S) : ℝ≥0∞ :=
  essSup (fun y => ENNReal.ofReal (vecNormSq (minGrad b u₁ u₂ x y)))
      (volume.restrict {y | y - intVec z ∈ closedCell d}) +
    ENNReal.ofReal (oscVar b.1 (u₁ x + u₂ x) z) +
    ⨆ y, ENNReal.ofReal
      (vecNormSq (cellFlux ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x z) z y))

/-- The variable of `FieldBounds` with `k = 0` is `X_z`. -/
theorem cellVar_eq (F : Level d n S) (ρ : Vec d → ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (z : Fin d → ℤ) (x : Sample d S)
    (j : Fin 0 → Fin d) :
    essSup (fun y => ENNReal.ofReal (vecNormSq (minGrad b u₁ u₂ x y)))
        (volume.restrict {y | y - intVec z ∈ closedCell d}) +
      ENNReal.ofReal (areaNormSq fun i : Terminal d n => (u₁ x + u₂ x) (glue z i) -
        vecDot b.1 (glue z i).point - potential b.1 (u₁ x + u₂ x) (intVec z)) +
      (⨆ y, ENNReal.ofReal (vecNormSq
        (coordDeriv 1 j (cellFlux ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x z) z) y))) =
      cellVar F ρ b u₁ u₂ z x := by
  have h : ∀ (f : Vec d → Vec d) (y : Vec d), coordDeriv 1 j f y = f y := fun f y => by
    simp [coordDeriv, iteratedFDeriv_zero_apply]
  simp only [h]
  rfl

/-- The majorant of `|F|² + |J|²` by the variables of the cells nearby. -/
noncomputable def majorant (F : Level d n S) (ρ : Vec d → ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) (y : Vec d) : ℝ≥0∞ :=
  (1 + 5 ^ d) * ∑ z ∈ latticeBox 2 (cellOf y), cellVar F ρ b u₁ u₂ z x

theorem vecNormSq_sum_le {ι : Type*} (s : Finset ι) (f : ι → Vec d) :
    vecNormSq (∑ i ∈ s, f i) ≤ s.card * ∑ i ∈ s, vecNormSq (f i) := by
  simp only [vecNormSq, vecDot, Finset.sum_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => f i j)
  simpa only [sq] using h

theorem ae_le_majorant {ρ : Vec d → ℝ} (hρ : IsBump ρ) (F : Level d n S) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) :
    ∀ᵐ y ∂(volume : Measure (Vec d)),
      ENNReal.ofReal (vecNormSq (minGrad b u₁ u₂ x y)) +
        ENNReal.ofReal (vecNormSq (minFlux F ρ b u₁ u₂ x y)) ≤
          majorant F ρ b u₁ u₂ x y := by
  have hF : ∀ᵐ y ∂(volume : Measure (Vec d)), ∀ z : Fin d → ℤ,
      y ∈ {y | y - intVec z ∈ closedCell d} →
      ENNReal.ofReal (vecNormSq (minGrad b u₁ u₂ x y)) ≤
        essSup (fun y => ENNReal.ofReal (vecNormSq (minGrad b u₁ u₂ x y)))
          (volume.restrict {y | y - intVec z ∈ closedCell d}) := by
    refine ae_all_iff.2 fun z => ?_
    have hm : MeasurableSet {y : Vec d | y - intVec z ∈ closedCell d} := by
      have h : IsClosed (closedCell d) := by
        have e : closedCell d = ⋂ i, {y : Vec d | |y i| ≤ 1 / 2} := by
          ext y; simp [closedCell]
        rw [e]
        exact isClosed_iInter fun i => isClosed_le (continuous_apply i).abs continuous_const
      exact (h.preimage (continuous_id.sub continuous_const)).measurableSet
    exact (ae_restrict_iff' hm).1 (ENNReal.ae_le_essSup _)
  filter_upwards [hF] with y hy
  set N := latticeBox 2 (cellOf y) with hN
  have h0 : cellOf y ∈ N := (mem_latticeBox_iff _ _ _).2 fun i => by simp
  have h1 : ENNReal.ofReal (vecNormSq (minGrad b u₁ u₂ x y)) ≤
      ∑ z ∈ N, cellVar F ρ b u₁ u₂ z x := by
    refine (hy (cellOf y) (sub_cellOf_mem y)).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) h0)
    exact le_add_right (le_add_right le_rfl)
  have h2 : ENNReal.ofReal (vecNormSq (minFlux F ρ b u₁ u₂ x y)) ≤
      5 ^ d * ∑ z ∈ N, cellVar F ρ b u₁ u₂ z x := by
    have e : minFlux F ρ b u₁ u₂ x y =
        ∑ z ∈ N, cellFlux ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x z) z y :=
      fluxField_eq_sum hρ _ _ (by rw [sub_self, norm_zero]; norm_num)
    rw [e]
    refine (ENNReal.ofReal_le_ofReal (vecNormSq_sum_le _ _)).trans ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => vecNormSq_nonneg _, hN, card_latticeBox_two]
    push_cast
    refine mul_le_mul_right (Finset.sum_le_sum fun z _ => ?_) _
    refine le_trans ?_ (le_add_left le_rfl)
    exact le_iSup (fun y => ENNReal.ofReal
      (vecNormSq (cellFlux ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x z) z y))) y
  refine (add_le_add h1 h2).trans_eq ?_
  rw [majorant, add_mul, one_mul]

variable [MeasurableSpace S]

theorem measurable_cellVar {ρ : Vec d → ℝ} (hρ : IsBump ρ) (F : Level d n S) (b : BlockVec d)
    {u₁ u₂ : Sample d S → Contact d n → ℝ}
    (hF : Measurable fun q : Sample d S × Vec d => minGrad b u₁ u₂ q.1 q.2)
    (hu : ∀ c, Measurable fun x => (u₁ x + u₂ x) c)
    (hH : ∀ z a, Measurable fun x => pairCurrent F (u₁ x) (u₂ x) x z a) (z : Fin d → ℤ) :
    Measurable (cellVar F ρ b u₁ u₂ z) := by
  refine ((measurable_essSup_right ?_).add ?_).add ?_
  · refine ENNReal.measurable_ofReal.comp ?_
    unfold vecNormSq vecDot
    exact Finset.measurable_fun_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hF).mul ((measurable_pi_apply i).comp hF)
  · refine ENNReal.measurable_ofReal.comp ?_
    unfold oscVar areaNormSq
    refine Finset.measurable_fun_sum _ fun i _ => Measurable.const_mul ?_ _
    exact (((hu _).sub_const _).sub (measurable_potential _ hu _)).norm.pow_const 2
  · have hm : ∀ y, Measurable fun x => ENNReal.ofReal
        (vecNormSq (cellFlux ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x z) z y)) := fun y => by
      refine ENNReal.measurable_ofReal.comp ?_
      have h : ∀ i, Measurable fun x =>
          cellFlux ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x z) z y i := fun i => by
        simp only [cellFlux, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.measurable_fun_sum _ fun a _ => (((hH z a).sub_const _).mul_const
          _).mul_const _
      unfold vecNormSq vecDot
      exact Finset.measurable_fun_sum _ fun i _ => (h i).mul (h i)
    have hc : ∀ x, Continuous fun y => ENNReal.ofReal
        (vecNormSq (cellFlux ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x z) z y)) := fun x => by
      refine ENNReal.continuous_ofReal.comp ?_
      have h := continuous_cellFlux hρ b.2 (pairCurrent F (u₁ x) (u₂ x) x z) z
      unfold vecNormSq vecDot
      exact continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp h).mul ((continuous_apply i).comp h)
    have e : (fun x => ⨆ y, ENNReal.ofReal
        (vecNormSq (cellFlux ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x z) z y))) =
        fun x => ⨆ m : ℕ, ENNReal.ofReal (vecNormSq (cellFlux ρ b.2
          (pairCurrent F (u₁ x) (u₂ x) x z) z (TopologicalSpace.denseSeq (Vec d) m))) := by
      funext x
      refine le_antisymm (iSup_le fun y => ?_)
        (iSup_le fun m => le_iSup (fun y => ENNReal.ofReal (vecNormSq
          (cellFlux ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x z) z y))) _)
      refine (TopologicalSpace.denseRange_denseSeq (Vec d)).induction_on y ?_ fun m =>
        le_iSup (fun m => ENNReal.ofReal (vecNormSq (cellFlux ρ b.2
          (pairCurrent F (u₁ x) (u₂ x) x z) z (TopologicalSpace.denseSeq (Vec d) m)))) m
      exact isClosed_le (hc x) continuous_const
    rw [e]
    exact Measurable.iSup fun m => hm _

theorem measurable_majorant {ρ : Vec d → ℝ} (F : Level d n S) (b : BlockVec d)
    {u₁ u₂ : Sample d S → Contact d n → ℝ} (h : ∀ z, Measurable (cellVar F ρ b u₁ u₂ z)) :
    Measurable fun q : Sample d S × Vec d => majorant F ρ b u₁ u₂ q.1 q.2 := by
  have e : (fun q : Sample d S × Vec d => majorant F ρ b u₁ u₂ q.1 q.2) =
      fun q => (1 + 5 ^ d) * ∑' z : Fin d → ℤ,
        if z ∈ latticeBox 2 (cellOf q.2) then cellVar F ρ b u₁ u₂ z q.1 else 0 := by
    funext q
    rw [majorant, tsum_eq_sum (s := latticeBox 2 (cellOf q.2)) fun z hz => ite_eq_right hz]
    exact congrArg _ (Finset.sum_congr rfl fun z hz => (ite_eq_left hz).symm)
  rw [e]
  refine (Measurable.tsum fun z => ?_).const_mul _
  refine Measurable.ite ?_ ((h z).comp measurable_fst) measurable_const
  exact (measurable_cellOf.comp measurable_snd)
    (MeasurableSet.of_discrete (s := {c : Fin d → ℤ | z ∈ latticeBox 2 c}))

end Cell

end HDHC.K9
