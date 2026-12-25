module

public import HDHC.Proofs.CellFour.Composition.Basic

/-!
# Composition: continuity of `W(x, u)` and of its gradient

The maps `u ↦ W(x, u)` and `u ↦ ∂_x W + ∂_a W ∇u` are continuous in `L²`; for smooth values they
are related by the chain rule.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace HDHC.CellB.Composition

variable {d m : ℕ} {W : Vec d → Volt m → ℝ} {l₀ l₁ : ℝ} {O : Box d}

variable {μ : Measure (Vec d)} [IsFiniteMeasure μ]

theorem memLp (hW : IsSmoothMap W) (hg : HasLinearGrowth O.closedSet l₀ l₁ W)
    (hO : O.IsNondegenerate) (hμ : ∀ᵐ x ∂μ, x ∈ O.closedSet) {f : Fin m → Vec d → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) : MemLp (fun x => W x (voltOf f x)) 2 μ := by
  obtain ⟨C, hC⟩ := O.isCompact_closedSet.exists_bound_of_continuousOn
    (f := fun x => W x 0) (hW.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  refine ((memLp_abs_sum hf).const_mul l₀ |>.add (memLp_const C)).mono'
    (aesm_comp (fun i => (hf i).aestronglyMeasurable) hW.continuous) ?_
  filter_upwards [hμ] with x hx
  have h1 := lip hW hg hx (voltOf f x) 0
  rw [sub_zero] at h1
  have h2 := hC x hx
  rw [Real.norm_eq_abs] at h2 ⊢
  have h3 := abs_sub_abs_le_abs_sub (W x (voltOf f x)) (W x 0)
  have h4 := mul_le_mul_of_nonneg_left (norm_volt f x) (growth_nonneg hO hg).1
  simp only [Pi.add_apply]
  linarith

theorem grad_memLp (hW : IsSmoothMap W) (hg : HasLinearGrowth O.closedSet l₀ l₁ W)
    (hO : O.IsNondegenerate) (hμ : ∀ᵐ x ∂μ, x ∈ O.closedSet) {f : Fin m → Vec d → ℝ}
    {D : Fin m → Vec d → Vec d} (hf : ∀ i, MemLp (f i) 2 μ)
    (hD : ∀ i k, MemLp (fun x => D i x k) 2 μ) (k : Fin d) :
    MemLp (fun x => gradComp W f D x k) 2 μ := by
  have hf' := fun i => (hf i).aestronglyMeasurable
  refine (((memLp_abs_sum hf).add (memLp_const 1)).const_mul l₁ |>.add
    ((memLp_abs_sum fun i => hD i k).const_mul l₀)).mono'
    ((aesm_comp hf' (continuous_dX hW k)).add
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (aesm_comp hf' (continuous_dA hW i)).mul
          (hD i k).aestronglyMeasurable)) ?_
  filter_upwards [hμ] with x hx
  rw [Real.norm_eq_abs]
  simp only [gradComp, Pi.add_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_dX hg hx k _).trans
      (mul_le_mul_of_nonneg_left ?_ (growth_nonneg hO hg).2)
    linarith [norm_volt f x]
  · rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_dA hg hx i _) (abs_nonneg _)

omit [IsFiniteMeasure μ] in
theorem volt_tendsto {f : Fin m → Vec d → ℝ} {fn : ℕ → Fin m → Vec d → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) (hfn : ∀ n i, MemLp (fn n i) 2 μ)
    (ht : ∀ i, Tendsto (fun n => eLpNorm (fun x => fn n i x - f i x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => ∑ i, |fn n i x - f i x|) 2 μ) atTop (𝓝 0) := by
  have hm : ∀ i n, AEStronglyMeasurable (fun x => fn n i x - f i x) μ := fun i n =>
    ((hfn n i).sub (hf i)).aestronglyMeasurable
  refine sum_tendsto fun i => ?_
  refine (ht i).congr fun n => ?_
  exact (eLpNorm_norm _ (hm i n)).symm

theorem fun_tendsto (hW : IsSmoothMap W) (hg : HasLinearGrowth O.closedSet l₀ l₁ W)
    (hO : O.IsNondegenerate) (hμ : ∀ᵐ x ∂μ, x ∈ O.closedSet) {f : Fin m → Vec d → ℝ}
    {fn : ℕ → Fin m → Vec d → ℝ} (hf : ∀ i, MemLp (f i) 2 μ) (hfn : ∀ n i, MemLp (fn n i) 2 μ)
    (ht : ∀ i, Tendsto (fun n => eLpNorm (fun x => fn n i x - f i x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => W x (voltOf (fn n) x) - W x (voltOf f x)) 2 μ) atTop
      (𝓝 0) := by
  refine CellC2.tendsto_eLpNorm_of_le (fun n => ?_) (fun n => ?_)
    (const_mul_tendsto l₀ (volt_tendsto hf hfn ht))
  · exact (memLp hW hg hO hμ (hfn n)).aestronglyMeasurable.sub
      (memLp hW hg hO hμ hf).aestronglyMeasurable
  · filter_upwards [hμ] with x hx
    refine le_trans ?_ (le_abs_self _)
    exact (lip hW hg hx _ _).trans
      (mul_le_mul_of_nonneg_left (norm_volt_sub _ _ x) (growth_nonneg hO hg).1)

/-- The gradients converge along a sequence whose values converge almost everywhere. -/
theorem grad_ae (hW : IsSmoothMap W) (hg : HasLinearGrowth O.closedSet l₀ l₁ W)
    (hO : O.IsNondegenerate) (hμ : ∀ᵐ x ∂μ, x ∈ O.closedSet) {f : Fin m → Vec d → ℝ}
    {fn : ℕ → Fin m → Vec d → ℝ} {D : Fin m → Vec d → Vec d} {Dn : ℕ → Fin m → Vec d → Vec d}
    (hf : ∀ i, MemLp (f i) 2 μ) (hfn : ∀ n i, MemLp (fn n i) 2 μ)
    (hD : ∀ i k, MemLp (fun x => D i x k) 2 μ) (hDn : ∀ n i k, MemLp (fun x => Dn n i x k) 2 μ)
    (ht : ∀ i, Tendsto (fun n => eLpNorm (fun x => fn n i x - f i x) 2 μ) atTop (𝓝 0))
    (htD : ∀ i k, Tendsto (fun n => eLpNorm (fun x => Dn n i x k - D i x k) 2 μ) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => voltOf (fn n) x) atTop (𝓝 (voltOf f x))) (k : Fin d) :
    Tendsto (fun n => eLpNorm (fun x => gradComp W (fn n) (Dn n) x k -
      gradComp W f D x k) 2 μ) atTop (𝓝 0) := by
  have h0 := (growth_nonneg hO hg).1
  have h1 := (growth_nonneg hO hg).2
  have hfm := fun i => (hf i).aestronglyMeasurable
  have hfnm := fun n i => (hfn n i).aestronglyMeasurable
  set M : Vec d → ℝ := fun x => l₁ * (2 + 2 * ∑ i, |f i x|) with hM
  set δ : ℕ → Vec d → ℝ := fun n x =>
    dX W k x (voltOf (fn n) x) - dX W k x (voltOf f x) with hδ
  set c : ℕ → Vec d → ℝ := fun n x => max (-M x) (min (M x) (δ n x)) with hc
  have hMm : MemLp M 2 μ := by
    have h1 : MemLp (fun x => 2 + 2 * ∑ i, |f i x|) 2 μ :=
      (memLp_const (2 : ℝ)).add ((memLp_abs_sum hf).const_mul 2)
    exact h1.const_mul l₁
  have hM0 : ∀ x, 0 ≤ M x := fun x =>
    mul_nonneg h1 (add_nonneg two_pos.le (mul_nonneg two_pos.le
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hδm : ∀ n, AEStronglyMeasurable (δ n) μ := fun n =>
    (aesm_comp (hfnm n) (continuous_dX hW k)).sub
      (aesm_comp hfm (continuous_dX hW k))
  have hcm : ∀ n, AEStronglyMeasurable (c n) μ := fun n =>
    (hMm.aestronglyMeasurable.aemeasurable.neg.max
      (hMm.aestronglyMeasurable.aemeasurable.min (hδm n).aemeasurable)).aestronglyMeasurable
  -- the bounded part of the difference of the space derivatives
  have T1 : Tendsto (fun n => eLpNorm (c n) 2 μ) atTop (𝓝 0) := by
    refine tendsto_zero_of_dominated hMm hcm (fun n => ae_of_all _ fun x => ?_) ?_
    · exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith [hM0 x]) (min_le_left _ _)⟩
    filter_upwards [hae] with x hx
    have hd : Tendsto (fun n => δ n x) atTop (𝓝 0) := by
      have h := ((continuous_dX hW k).tendsto (x, voltOf f x)).comp
        (tendsto_const_nhds.prodMk_nhds hx)
      have := h.sub_const (dX W k x (voltOf f x))
      rwa [sub_self] at this
    have h := tendsto_const_nhds (x := -M x).max
      (tendsto_const_nhds (x := M x).min hd)
    rwa [min_eq_right (hM0 x), max_eq_right (neg_nonpos.2 (hM0 x))] at h
  -- the rest
  have T2 : Tendsto (fun n => eLpNorm (fun x => δ n x - c n x) 2 μ) atTop (𝓝 0) := by
    refine CellC2.tendsto_eLpNorm_of_le (fun n => (hδm n).sub (hcm n)) (fun n => ?_)
      (const_mul_tendsto l₁ (volt_tendsto hf hfn ht))
    filter_upwards [hμ] with x hx
    refine le_trans ?_ (le_abs_self _)
    set e : ℝ := ∑ i, |fn n i x - f i x| with he
    have he0 : 0 ≤ e := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hle : |δ n x| ≤ M x + l₁ * e := by
      refine (abs_sub _ _).trans ?_
      have a1 := abs_dX hg hx k (voltOf (fn n) x)
      have a2 := abs_dX hg hx k (voltOf f x)
      have a3 := norm_volt f x
      have a4 : ‖voltOf (fn n) x‖ ≤ (∑ i, |f i x|) + e := by
        have := norm_le_norm_add_norm_sub' (voltOf (fn n) x) (voltOf f x)
        linarith [norm_volt_sub (fn n) f x]
      have a5 := mul_le_mul_of_nonneg_left (add_le_add_right a3 1) h1
      have a6 := mul_le_mul_of_nonneg_left (add_le_add_right a4 1) h1
      simp only [hM]
      linarith
    have hle' := abs_le.1 hle
    have hle0 : 0 ≤ l₁ * e := mul_nonneg h1 he0
    rw [abs_le]
    simp only [hc]
    rcases le_total (δ n x) (M x) with h | h
    · rw [min_eq_right h]
      rcases le_total (-M x) (δ n x) with h' | h'
      · rw [max_eq_right h']; constructor <;> linarith
      · rw [max_eq_left h']; constructor <;> linarith
    · rw [min_eq_left h, max_eq_right (by linarith [hM0 x])]
      constructor <;> linarith
  have T3 : ∀ i, Tendsto (fun n => eLpNorm (fun x =>
      dA W i x (voltOf (fn n) x) * (Dn n i x k - D i x k)) 2 μ) atTop (𝓝 0) := by
    intro i
    refine CellC2.tendsto_eLpNorm_of_le (fun n => ?_) (fun n => ?_)
      (const_mul_tendsto l₀ (htD i k))
    · exact (aesm_comp (hfnm n) (continuous_dA hW i)).mul
        ((hDn n i k).sub (hD i k)).aestronglyMeasurable
    · filter_upwards [hμ] with x hx
      rw [abs_mul, abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right (abs_dA hg hx i _) (abs_nonneg _)
  have T4 : ∀ i, Tendsto (fun n => eLpNorm (fun x => (dA W i x (voltOf (fn n) x) -
      dA W i x (voltOf f x)) * D i x k) 2 μ) atTop (𝓝 0) := by
    intro i
    refine tendsto_zero_of_dominated ((hD i k).abs.const_mul (2 * l₀)) (fun n => ?_) (fun n => ?_) ?_
    · exact ((aesm_comp (hfnm n) (continuous_dA hW i)).sub
        (aesm_comp hfm (continuous_dA hW i))).mul (hD i k).aestronglyMeasurable
    · filter_upwards [hμ] with x hx
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (abs_nonneg _)
      linarith [abs_dA hg hx i (voltOf (fn n) x),
        abs_dA hg hx i (voltOf f x)]
    · filter_upwards [hae] with x hx
      have h := ((continuous_dA hW i).tendsto (x, voltOf f x)).comp
        (tendsto_const_nhds.prodMk_nhds hx)
      have := (h.sub_const (dA W i x (voltOf f x))).mul_const (D i x k)
      rwa [sub_self, zero_mul] at this
  have S3 := sum_tendsto T3
  have S4 := sum_tendsto T4
  refine (CellC2.tendsto_eLpNorm_add (CellC2.tendsto_eLpNorm_add T1 T2)
    (CellC2.tendsto_eLpNorm_add S3 S4)).congr fun n => congrArg (fun F => eLpNorm F 2 μ) ?_
  funext x
  simp only [gradComp, hδ]
  rw [← Finset.sum_add_distrib]
  have e : ∑ i, (dA W i x (voltOf (fn n) x) * (Dn n i x k - D i x k) +
      (dA W i x (voltOf (fn n) x) - dA W i x (voltOf f x)) * D i x k) =
      (∑ i, dA W i x (voltOf (fn n) x) * Dn n i x k) -
        ∑ i, dA W i x (voltOf f x) * D i x k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  ring

theorem grad_tendsto (hW : IsSmoothMap W)
    (hg : HasLinearGrowth O.closedSet l₀ l₁ W) (hO : O.IsNondegenerate)
    (hμ : ∀ᵐ x ∂μ, x ∈ O.closedSet) {f : Fin m → Vec d → ℝ} {fn : ℕ → Fin m → Vec d → ℝ}
    {D : Fin m → Vec d → Vec d} {Dn : ℕ → Fin m → Vec d → Vec d} (hf : ∀ i, MemLp (f i) 2 μ)
    (hfn : ∀ n i, MemLp (fn n i) 2 μ) (hD : ∀ i k, MemLp (fun x => D i x k) 2 μ)
    (hDn : ∀ n i k, MemLp (fun x => Dn n i x k) 2 μ)
    (ht : ∀ i, Tendsto (fun n => eLpNorm (fun x => fn n i x - f i x) 2 μ) atTop (𝓝 0))
    (htD : ∀ i k, Tendsto (fun n => eLpNorm (fun x => Dn n i x k - D i x k) 2 μ) atTop (𝓝 0))
    (k : Fin d) :
    Tendsto (fun n => eLpNorm (fun x => gradComp W (fn n) (Dn n) x k -
      gradComp W f D x k) 2 μ) atTop (𝓝 0) := by
  have hV : Tendsto (fun n => eLpNorm (fun x => voltOf (fn n) x - voltOf f x) 2 μ) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (volt_tendsto hf hfn ht) (fun _ => zero_le) fun n => ?_
    refine eLpNorm_mono_ae
      ((aesm_volt fun i => (hfn n i).aestronglyMeasurable).sub
        (aesm_volt fun i => (hf i).aestronglyMeasurable)) (ae_of_all _ fun x => ?_)
    exact (norm_volt_sub (fn n) f x).trans (le_abs_self _)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hm : TendstoInMeasure μ (fun n => voltOf (fn (ns n))) atTop (voltOf f) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero (hV.comp hns)
  obtain ⟨ms, hms, hae⟩ := hm.exists_seq_tendsto_ae
  have hns' : Tendsto (fun n => ns (ms n)) atTop atTop := hns.comp hms.tendsto_atTop
  exact ⟨ms, grad_ae hW hg hO hμ hf (fun n => hfn _) hD (fun n => hDn _)
    (fun i => (ht i).comp hns') (fun i k => (htD i k).comp hns') hae k⟩

/-! ## Smooth values -/

theorem contDiff_volt {f : Fin m → Vec d → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (voltOf f) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin m => ℝ).symm.contDiff.comp (contDiff_pi.2 hf)

theorem contDiff_comp (hW : IsSmoothMap W) {f : Fin m → Vec d → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ fun x => W x (voltOf f x) :=
  ContDiff.comp hW (contDiff_id.prodMk (contDiff_volt hf))

theorem fderiv_comp (hW : IsSmoothMap W) {f : Fin m → Vec d → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (x : Vec d) (k : Fin d) :
    fderiv ℝ (fun y => W y (voltOf f y)) x (Pi.single k 1) =
      gradComp W f (fun i y j => fderiv ℝ (f i) y (Pi.single j 1)) x k := by
  have hV : HasFDerivAt (voltOf f)
      (∑ i, (fderiv ℝ (f i) x).smulRight (EuclideanSpace.single i (1 : ℝ))) x := by
    have e : voltOf f = fun y => ∑ i, f i y • EuclideanSpace.single i (1 : ℝ) := by
      funext y
      ext j
      simp [voltOf, Finset.sum_apply, Pi.single_apply]
    rw [e]
    exact HasFDerivAt.fun_sum fun i _ =>
      (((hf i).differentiable (by simp)) x).hasFDerivAt.smul_const _
  have h := ((hW.differentiable (by simp) (x, voltOf f x)).hasFDerivAt).comp x
    ((hasFDerivAt_id x).prodMk hV)
  have e : (fun y => W y (voltOf f y)) =
      (fun q : Vec d × Volt m => W q.1 q.2) ∘ fun y => (id y, voltOf f y) := rfl
  rw [e, h.fderiv]
  set L := fderiv ℝ (fun q : Vec d × Volt m => W q.1 q.2) (x, voltOf f x) with hL
  have hx : ∀ j, dX W j x (voltOf f x) = L (Pi.single j 1, 0) := fun j => by
    rw [dX, (hasFDerivAt_space hW x (voltOf f x)).fderiv]
    rfl
  have ha : ∀ i, dA W i x (voltOf f x) = L (0, EuclideanSpace.single i 1) := fun i => by
    rw [dA, (hasFDerivAt_volt hW x (voltOf f x)).fderiv]
    rfl
  have hp : ((Pi.single k 1 : Vec d),
      ∑ i, fderiv ℝ (f i) x (Pi.single k 1) • EuclideanSpace.single i (1 : ℝ)) =
      (Pi.single k 1, 0) + ∑ i, fderiv ℝ (f i) x (Pi.single k 1) •
        ((0 : Vec d), EuclideanSpace.single i (1 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, _root_.sum_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [hp, map_add, map_sum]
  simp only [map_smul, smul_eq_mul, gradComp, hx, ha]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => mul_comm _ _)

end HDHC.CellB.Composition
