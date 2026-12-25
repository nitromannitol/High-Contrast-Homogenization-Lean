module

public import HDHC.Defs.Cell.RefinedFields
public import HDHC.Proofs.Cell.TraceOperations.Limits

/-!
# Composition: the map `W` and convergence in `L²`

Derivatives of `W`, their bounds under linear growth, and lemmas on convergence in `L²`.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace HDHC.CellB.Composition

variable {d m : ℕ}

/-- `∂_x W(x, a) e_k`. -/
@[expose] noncomputable def dX (W : Vec d → Volt m → ℝ) (k : Fin d) (x : Vec d)
    (a : Volt m) : ℝ :=
  fderiv ℝ (fun y => W y a) x (Pi.single k 1)

/-- `∂_{a_i} W(x, a)`. -/
@[expose] noncomputable def dA (W : Vec d → Volt m → ℝ) (i : Fin m) (x : Vec d)
    (a : Volt m) : ℝ :=
  fderiv ℝ (W x) a (EuclideanSpace.single i 1)

/-- The gradient of `W(x, f)` for values `f` with gradients `D`. -/
@[expose] noncomputable def gradComp (W : Vec d → Volt m → ℝ) (f : Fin m → Vec d → ℝ)
    (D : Fin m → Vec d → Vec d) (x : Vec d) : Vec d := fun k =>
  dX W k x (voltOf f x) + ∑ i, dA W i x (voltOf f x) * D i x k

theorem compGrad_eq {U : Set (Vec d)} (W : Vec d → Volt m → ℝ)
    (u : Fin m → H1Function U) :
    compGrad W u = gradComp W (fun i => (u i).toFun) fun i => (u i).grad := rfl

/-! ## The map `W` -/

variable {W : Vec d → Volt m → ℝ} {l₀ l₁ : ℝ} {O : Box d}

theorem hasFDerivAt_space (hW : IsSmoothMap W) (x : Vec d) (a : Volt m) :
    HasFDerivAt (fun y => W y a) ((fderiv ℝ (fun q : Vec d × Volt m => W q.1 q.2) (x, a)).comp
      (ContinuousLinearMap.inl ℝ (Vec d) (Volt m))) x := by
  have h : HasFDerivAt (fun q : Vec d × Volt m => W q.1 q.2)
      (fderiv ℝ (fun q : Vec d × Volt m => W q.1 q.2) (x, a)) (x, a) :=
    (ContDiff.differentiable hW (by simp) (x, a)).hasFDerivAt
  exact h.comp (f := fun y : Vec d => (y, a)) x (hasFDerivAt_prodMk_left x a)

theorem hasFDerivAt_volt (hW : IsSmoothMap W) (x : Vec d) (a : Volt m) :
    HasFDerivAt (W x) ((fderiv ℝ (fun q : Vec d × Volt m => W q.1 q.2) (x, a)).comp
      (ContinuousLinearMap.inr ℝ (Vec d) (Volt m))) a := by
  have h : HasFDerivAt (fun q : Vec d × Volt m => W q.1 q.2)
      (fderiv ℝ (fun q : Vec d × Volt m => W q.1 q.2) (x, a)) (x, a) :=
    (ContDiff.differentiable hW (by simp) (x, a)).hasFDerivAt
  exact h.comp (f := fun b : Volt m => (x, b)) a (hasFDerivAt_prodMk_right x a)

theorem continuous_dX (hW : IsSmoothMap W) (k : Fin d) :
    Continuous fun q : Vec d × Volt m => dX W k q.1 q.2 := by
  have h : (fun q : Vec d × Volt m => dX W k q.1 q.2) = fun q =>
      fderiv ℝ (fun q : Vec d × Volt m => W q.1 q.2) q (Pi.single k 1, 0) := by
    funext q
    rw [dX, (hasFDerivAt_space hW q.1 q.2).fderiv]
    rfl
  rw [h]
  exact (hW.continuous_fderiv (by simp)).clm_apply continuous_const

theorem continuous_dA (hW : IsSmoothMap W) (i : Fin m) :
    Continuous fun q : Vec d × Volt m => dA W i q.1 q.2 := by
  have h : (fun q : Vec d × Volt m => dA W i q.1 q.2) = fun q =>
      fderiv ℝ (fun q : Vec d × Volt m => W q.1 q.2) q (0, EuclideanSpace.single i 1) := by
    funext q
    rw [dA, (hasFDerivAt_volt hW q.1 q.2).fderiv]
    rfl
  rw [h]
  exact (hW.continuous_fderiv (by simp)).clm_apply continuous_const

theorem abs_dX (hg : HasLinearGrowth O.closedSet l₀ l₁ W) {x : Vec d}
    (hx : x ∈ O.closedSet) (k : Fin d) (a : Volt m) :
    |dX W k x a| ≤ l₁ * (1 + ‖a‖) := by
  have h := (fderiv ℝ (fun y => W y a) x).le_opNorm (Pi.single k 1)
  rw [Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
  exact h.trans (hg.space x hx a)

theorem abs_dA (hg : HasLinearGrowth O.closedSet l₀ l₁ W) {x : Vec d}
    (hx : x ∈ O.closedSet) (i : Fin m) (a : Volt m) : |dA W i x a| ≤ l₀ := by
  have h := (fderiv ℝ (W x) a).le_opNorm (EuclideanSpace.single i 1)
  rw [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
  exact h.trans (hg.volt x hx a)

theorem growth_nonneg (hO : O.IsNondegenerate) (hg : HasLinearGrowth O.closedSet l₀ l₁ W) :
    0 ≤ l₀ ∧ 0 ≤ l₁ := by
  have hx : O.lo ∈ O.closedSet := fun i => ⟨le_rfl, (hO i).le⟩
  refine ⟨(norm_nonneg _).trans (hg.volt _ hx 0), ?_⟩
  have h := (norm_nonneg _).trans (hg.space _ hx 0)
  simpa using h

theorem lip (hW : IsSmoothMap W) (hg : HasLinearGrowth O.closedSet l₀ l₁ W)
    {x : Vec d} (hx : x ∈ O.closedSet) (a b : Volt m) : |W x a - W x b| ≤ l₀ * ‖a - b‖ := by
  rw [← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hasFDerivAt_volt hW x y).differentiableAt)
    (fun y _ => hg.volt x hx y) (Set.mem_univ b) (Set.mem_univ a)

/-! ## Convergence in `L²` -/

/-- Dominated convergence in `L²`. -/
theorem tendsto_zero_of_dominated {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : ℕ → α → ℝ}
    {G : α → ℝ} (hG : MemLp G 2 μ) (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hle : ∀ n, ∀ᵐ x ∂μ, |F n x| ≤ G x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n) 2 μ) atTop (𝓝 0) := by
  set a : ℕ → α → ℝ := fun n x => max (-1) (min 1 (F n x / G x)) with ha
  have ha1 : ∀ n x, |a n x - 0| ≤ 1 := fun n x => by
    rw [sub_zero]
    exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have ham : ∀ n, AEStronglyMeasurable (a n) μ := fun n =>
    (aemeasurable_const.max (aemeasurable_const.min
      ((hF n).aemeasurable.div hG.aestronglyMeasurable.aemeasurable))).aestronglyMeasurable
  have h := CellC2.tendsto_eLpNorm_bdd_mul (a := fun _ => 0) hG ham aestronglyMeasurable_const 1
    ha1 (by
      filter_upwards [hlim] with x hx
      have h := tendsto_const_nhds (x := (-1 : ℝ)).max
        (tendsto_const_nhds (x := (1 : ℝ)).min (hx.div_const (G x)))
      simpa [ha] using h)
  refine h.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [hle n] with x hx
  have hG0 : 0 ≤ G x := (abs_nonneg _).trans hx
  rcases hG0.eq_or_lt with h0 | h0
  · have : F n x = 0 := abs_eq_zero.1 (le_antisymm (h0 ▸ hx) (abs_nonneg _))
    simp [this, ← h0]
  · have h1 := abs_le.1 hx
    have h2 : F n x / G x ≤ 1 := (div_le_one h0).2 h1.2
    have h3 : -1 ≤ F n x / G x := by rw [le_div_iff₀ h0]; linarith [h1.1]
    simp only [ha, sub_zero, min_eq_right h2, max_eq_right h3]
    exact div_mul_cancel₀ _ h0.ne'

theorem const_mul_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (c : ℝ) (hf : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => c * f n x) 2 μ) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul hf (a := ‖c‖ₑ) (Or.inr enorm_ne_top)
  rw [mul_zero] at h
  exact h.congr fun n => (eLpNorm_const_smul c (f n) 2 μ).symm

theorem sum_tendsto {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι]
    {f : ι → ℕ → α → ℝ}
    (hf : ∀ i, Tendsto (fun n => eLpNorm (f i n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => ∑ i, f i n x) 2 μ) atTop (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ fun i _ => hf i
  rw [Finset.sum_const_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => ?_
  have e : (fun x => ∑ i, f i n x) = ∑ i, f i n := by
    funext x
    rw [Finset.sum_apply]
  rw [e]
  exact eLpNorm_sum_le one_le_two

theorem norm_volt (f : Fin m → Vec d → ℝ) (x : Vec d) :
    ‖voltOf f x‖ ≤ ∑ i, |f i x| := by
  have e : voltOf f x = ∑ i, EuclideanSpace.single i (f i x) := by
    ext j
    simp [voltOf, Finset.sum_apply, Pi.single_apply]
  rw [e]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [PiLp.norm_single, Real.norm_eq_abs]

theorem norm_volt_sub (f g : Fin m → Vec d → ℝ) (x : Vec d) :
    ‖voltOf f x - voltOf g x‖ ≤ ∑ i, |f i x - g i x| :=
  norm_volt (fun i y => f i y - g i y) x

theorem aesm_volt {μ : Measure (Vec d)} {f : Fin m → Vec d → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) : AEStronglyMeasurable (voltOf f) μ :=
  (PiLp.continuous_toLp 2 fun _ : Fin m => ℝ).comp_aestronglyMeasurable
    (AEMeasurable.of_eval fun i => (hf i).aemeasurable).aestronglyMeasurable

theorem aesm_comp {μ : Measure (Vec d)} {f : Fin m → Vec d → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) {G : Vec d → Volt m → ℝ}
    (hG : Continuous fun q : Vec d × Volt m => G q.1 q.2) :
    AEStronglyMeasurable (fun x => G x (voltOf f x)) μ :=
  hG.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk (aesm_volt hf))

theorem memLp_abs_sum {μ : Measure (Vec d)} {f : Fin m → Vec d → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) : MemLp (fun x => ∑ i, |f i x|) 2 μ :=
  memLp_finsetSum _ fun i _ => (hf i).abs

end HDHC.CellB.Composition
