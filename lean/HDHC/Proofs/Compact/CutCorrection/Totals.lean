module

public import HDHC.Proofs.Compact.MeanPotential.Segment
public import HDHC.Proofs.Compact.CutCorrection.Faces
public import HDHC.Defs.Compact.Fields

/-!
# Supports and totals for C10

The supports of `J_z` and `θ̄`, the pairing of `J_z` with `∇θ` against the total of `θ̄ (H - H⁰)` on
the cell, and the integral over `ℝ^d` as a sum over the cells.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

namespace CutCorrection

variable {d n : ℕ}

theorem abs_le_one_of_bump {ρ : Vec d → ℝ} (hρ : IsBump ρ) {v : Vec d} (h : ρ v ≠ 0) (i : Fin d) :
    |v i| ≤ 1 := by
  obtain ⟨w, hw, rfl⟩ := hρ.support (subset_tsupport _ h)
  have h1 : w i * w i ≤ vecNormSq w :=
    Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [zero_add, one_mulVec, abs_le]
  constructor <;> nlinarith

/-- `J_z` lives near the cell `z`. -/
theorem abs_sub_le_of_cellFlux_ne_zero {ρ : Vec d → ℝ} (hρ : IsBump ρ) {c : Vec d}
    {h : Terminal d n → ℝ} {z : Fin d → ℤ} {x : Vec d} (hx : cellFlux ρ c h z x ≠ 0) (i : Fin d) :
    |x i - z i| ≤ 3 / 2 := by
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have h1 : ∫ t in (0 : ℝ)..1, ρ (x - intVec z - t • a.point) ≠ 0 := by
    intro h0
    exact ha (by rw [h0, mul_zero, zero_smul])
  obtain ⟨t, ht, h2⟩ : ∃ t ∈ Set.uIcc (0 : ℝ) 1, ρ (x - intVec z - t • a.point) ≠ 0 := by
    by_contra hc
    refine h1 (intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun t ht => ?_))
    by_contra h3
    exact hc ⟨t, Set.uIoc_subset_uIcc ht, h3⟩
  rw [Set.uIcc_of_le zero_le_one] at ht
  have h3 := abs_le_one_of_bump hρ h2 i
  have h4 : |a.point i| ≤ 1 / 2 := Terminal.point_mem a i
  have h5 : |t * a.point i| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans h4
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, intVec] at h3
  rw [abs_le] at h3 h5 ⊢
  constructor <;> linarith [h3.1, h3.2, h5.1, h5.2]

/-- `θ̄ x` does not vanish only near the support of `θ`. -/
theorem exists_of_kernelMean_one_ne_zero {ρ θ : Vec d → ℝ} (hρ : IsBump ρ) {x : Vec d}
    (h : kernelMean ρ 1 θ x ≠ 0) : ∃ y, θ y ≠ 0 ∧ ∀ i, |x i - y i| ≤ 1 := by
  obtain ⟨y, hy⟩ : ∃ y, ((1 : Mat d).det⁻¹ * ρ ((1 : Mat d)⁻¹ *ᵥ (x - y))) • θ y ≠ 0 := by
    by_contra hc
    refine h (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_))
    by_contra h0
    exact hc ⟨y, h0⟩
  simp only [det_one, inv_one, one_mul, one_mulVec, smul_eq_mul] at hy
  exact ⟨y, right_ne_zero_of_mul hy, fun i => abs_le_one_of_bump hρ (left_ne_zero_of_mul hy) i⟩

theorem continuous_cellPairing {ρ θ : Vec d → ℝ} (hρ : Continuous ρ) (hθ : ContDiff ℝ ∞ θ)
    (p u : Vec d) :
    Continuous fun x => (∫ t in (0 : ℝ)..1, ρ (x - u - t • p)) * vecDot p (vecGrad θ x) := by
  refine Continuous.mul ?_ ?_
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => ρ (x - u - t • p))
      (hρ.comp ((continuous_fst.sub continuous_const).sub
        (continuous_snd.smul continuous_const))) 0 1
  · refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact (hθ.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem hasCompactSupport_dirGrad {θ : Vec d → ℝ} (hθc : HasCompactSupport θ)
    (p : Vec d) : HasCompactSupport fun x => vecDot p (vecGrad θ x) := by
  simp only [← MeanPotential.fderiv_apply_eq_vecDot]
  exact hθc.fderiv_apply ℝ p

/-- `∫ (∫_0^1 ρ(x - u - t p) dt) p · ∇θ(x) dx = θ̄(u + p) - θ̄(u)`. -/
private theorem integral_cellPairing {ρ θ : Vec d → ℝ} (hρ : IsBump ρ) (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (p u : Vec d) :
    ∫ x, (∫ t in (0 : ℝ)..1, ρ (x - u - t • p)) * vecDot p (vecGrad θ x) =
      kernelMean ρ 1 θ (u + p) - kernelMean ρ 1 θ u := by
  set g : Vec d → ℝ := fun x => vecDot p (vecGrad θ x) with hg
  have hgc : Continuous g := by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact (hθ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgs : HasCompactSupport g := hasCompactSupport_dirGrad hθc p
  have hρc : Continuous ρ := hρ.contDiff.continuous
  have h1 : (1 : Mat d).PosDef := PosDef.one
  have hθl : LocallyLipschitz θ := (contDiff_infty.1 hθ 1).locallyLipschitz
  have hbar : ContDiff ℝ ∞ (kernelMean ρ 1 θ) :=
    MeanPotential.contDiff_kernelMean hρ h1 hθ.continuous.locallyIntegrable
  have hmean : ∀ q, ∫ x, ρ (x - u - q) * g x = fderiv ℝ (kernelMean ρ 1 θ) (u + q) p := by
    intro q
    rw [MeanPotential.fderiv_apply_eq_vecDot, MeanPotential.vecGrad_kernelMean hρ h1 hθl]
    have h2 := MeanPotential.clm_kernelMean
      (∑ i, p i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) hρ h1
      (MeanPotential.locallyIntegrable_vecGrad hθl) (u + q)
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul] at h2
    change _ = ∑ i, p i * kernelMean ρ 1 (vecGrad θ) (u + q) i
    rw [h2, kernelMean]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [det_one, inv_one, one_mul, one_mulVec, smul_eq_mul]
    rw [show u + q - x = -(x - u - q) by abel, hρ.even]
    rfl
  have hint : Integrable (fun q : ℝ × Vec d => ρ (q.2 - u - q.1 • p) * g q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
    have hc : Continuous fun q : ℝ × Vec d => ρ (q.2 - u - q.1 • p) * g q.2 :=
      (hρc.comp ((continuous_snd.sub continuous_const).sub
        (continuous_fst.smul continuous_const))).mul (hgc.comp continuous_snd)
    have h2 : IntegrableOn (fun q : ℝ × Vec d => ρ (q.2 - u - q.1 • p) * g q.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (volume.prod volume) := by
      refine IntegrableOn.of_forall_sdiff_eq_zero (s := Set.Icc (0 : ℝ) 1 ×ˢ tsupport g)
        (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod hgs.isCompact))
        (measurableSet_Icc.prod MeasurableSet.univ) fun q hq => ?_
      have : q.2 ∉ tsupport g := fun h => hq.2 ⟨hq.1.1, h⟩
      rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h2
  have hIcc : ∀ f : ℝ → ℝ, ∫ t in (0 : ℝ)..1, f t = ∫ t in Set.Icc (0 : ℝ) 1, f t := fun f => by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
  have hswap : ∫ x, (∫ t in (0 : ℝ)..1, ρ (x - u - t • p)) * g x =
      ∫ t in (0 : ℝ)..1, ∫ x, ρ (x - u - t • p) * g x := by
    simp only [← intervalIntegral.integral_mul_const]
    simp only [hIcc]
    exact (integral_integral_swap (f := fun t x => ρ (x - u - t • p) * g x) hint).symm
  rw [hswap]
  simp only [hmean]
  have h3 := MeanPotential.integral_fderiv_segment hbar u (-p)
  simp only [smul_neg, sub_neg_eq_add, map_neg, intervalIntegral.integral_neg] at h3
  linarith

/-- The pairing of `J_u` with `∇θ` is the total of `θ̄ (H - H⁰)` on the cell `u`. -/
theorem sum_kernelMean_mul_eq {ρ θ : Vec d → ℝ} (hρ : IsBump ρ) (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (c : Vec d) {h : Terminal d n → ℝ} (hh : IsZeroTotal h)
    (u : Fin d → ℤ) :
    ∑ a, kernelMean ρ 1 θ (intVec u + a.point) * (h a - flatCurrent c a) =
      ∫ x, vecDot (cellFlux ρ c h u x) (vecGrad θ x) := by
  have e : ∀ x, vecDot (cellFlux ρ c h u x) (vecGrad θ x) =
      ∑ a : Terminal d n, (h a - flatCurrent c a) *
        ((∫ t in (0 : ℝ)..1, ρ (x - intVec u - t • a.point)) *
          vecDot a.point (vecGrad θ x)) := by
    intro x
    change cellFlux ρ c h u x ⬝ᵥ vecGrad θ x = _
    rw [cellFlux, sum_dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_dotProduct, smul_eq_mul, mul_assoc]
    rfl
  have hi : ∀ a : Terminal d n, Integrable fun x => (h a - flatCurrent c a) *
      ((∫ t in (0 : ℝ)..1, ρ (x - intVec u - t • a.point)) *
        vecDot a.point (vecGrad θ x)) := by
    intro a
    refine Integrable.const_mul ?_ _
    exact (continuous_cellPairing hρ.contDiff.continuous hθ _ _).integrable_of_hasCompactSupport
      (hasCompactSupport_dirGrad hθc _).mul_left
  simp only [e]
  rw [integral_finsetSum _ fun a _ => hi a]
  simp only [integral_const_mul, integral_cellPairing hρ hθ hθc]
  have h0 : ∑ a : Terminal d n, (h a - flatCurrent c a) = 0 := by
    rw [Finset.sum_sub_distrib, hh, WalkW10.sum_flatCurrent c, sub_zero]
  have h1 : ∑ a : Terminal d n, (h a - flatCurrent c a) * kernelMean ρ 1 θ (intVec u) = 0 := by
    rw [← Finset.sum_mul, h0, zero_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, h1, sub_zero]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The integral over `ℝ^d` is the sum of the integrals over the cells that the function
meets. -/
theorem integral_eq_sum_cells {f : Vec d → ℝ} (hf : Integrable f) (S : Finset (Fin d → ℤ))
    (hS : ∀ w, ∀ y ∈ closedCell d, f (intVec w + y) ≠ 0 → w ∈ S) :
    ∫ x, f x = ∑ w ∈ S, ∫ y in closedCell d, f (intVec w + y) := by
  set C : (Fin d → ℤ) → Set (Vec d) := fun w => (fun x => -intVec w + x) ⁻¹' halfCell d with hC
  have hm : ∀ w, MeasurableSet (C w) := fun w =>
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage (measurable_const_add _)
  have hmem : ∀ (w : Fin d → ℤ) (x : Vec d), x ∈ C w → w = fun i => ⌊x i + 1 / 2⌋ := by
    intro w x hx
    funext i
    have h1 := hx i (Set.mem_univ _)
    simp only [Pi.add_apply, Pi.neg_apply, intVec, Set.mem_Ico] at h1
    symm
    rw [Int.floor_eq_iff]
    constructor <;> linarith [h1.1, h1.2]
  have hpt : ∀ x, f x = ∑ w ∈ S, (C w).indicator f x := by
    intro x
    set w0 : Fin d → ℤ := fun i => ⌊x i + 1 / 2⌋ with hw0
    have h0 : x ∈ C w0 := by
      intro i _
      simp only [Pi.add_apply, Pi.neg_apply, intVec, hw0, Set.mem_Ico]
      have h1 := Int.floor_le (x i + 1 / 2)
      have h2 := Int.lt_floor_add_one (x i + 1 / 2)
      constructor <;> linarith
    have h1 : ∀ w, w ≠ w0 → (C w).indicator f x = 0 := fun w hw =>
      Set.indicator_of_notMem (fun h => hw (hmem w x h)) _
    by_cases hw : w0 ∈ S
    · rw [Finset.sum_eq_single_of_mem w0 hw fun w _ h => h1 w h, Set.indicator_of_mem h0]
    · rw [Finset.sum_eq_zero fun w hwS => h1 w fun h => hw (h ▸ hwS)]
      by_contra hfx
      refine hw (hS w0 (-intVec w0 + x) (fun i => ?_) ?_)
      · have h2 := h0 i (Set.mem_univ _)
        rw [Set.mem_Ico] at h2
        exact abs_le.2 ⟨h2.1, h2.2.le⟩
      · rwa [add_neg_cancel_left]
  calc ∫ x, f x = ∫ x, ∑ w ∈ S, (C w).indicator f x :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∑ w ∈ S, ∫ x, (C w).indicator f x :=
        integral_finsetSum _ fun w _ => hf.indicator (hm w)
    _ = ∑ w ∈ S, ∫ y in closedCell d, f (intVec w + y) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← integral_add_left_eq_self _ (intVec w), ← setIntegral_congr_set (halfCell_ae_eq d),
          ← integral_indicator (show MeasurableSet (halfCell d) from
            MeasurableSet.univ_pi fun _ => measurableSet_Ico)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        classical
        simp only [Set.indicator_apply, hC, Set.mem_preimage, neg_add_cancel_left]

end CutCorrection

end HDHC
