module

public import HDHC.Proofs.Compact.MeanFields

/-!
# Random suprema over a cell

A measurable number that bounds a smooth field on a closed cell, and its moments, by the Sobolev
bound of `CubeSup`.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2 HDHC.MeanPotential
open scoped ENNReal ContDiff

namespace HDHC

namespace TrialLoad

variable {d : ℕ} {S : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Sobolev bound of the supremum of `f` on the cell `z`. -/
noncomputable def cellSup (f : Vec d → E) (z : Fin d → ℤ) : ℝ≥0∞ :=
  2 ^ d * ∫⁻ y in cellAt (intVec z), ∑ I : DerivIndex d, ‖coordDeriv 1 I.2 f y‖ₑ

theorem cellSup_lt_top {f : Vec d → E} (hf : ContDiff ℝ ∞ f) (z : Fin d → ℤ) :
    cellSup f z < ⊤ := by
  refine ENNReal.mul_lt_top (by simp) ?_
  have hc : IsCompact (cellAt (intVec z)) := isCompact_univ_pi fun _ => isCompact_Icc
  have h1 : Continuous fun y => ∑ I : DerivIndex d, ‖coordDeriv 1 I.2 f y‖₊ :=
    continuous_finsetSum _ fun I _ => (contDiff_coordDeriv 1 I.2 hf).continuous.nnnorm
  have h2 := setLIntegral_lt_top_of_isCompact (μ := volume) (by simp [volume_cellAt]) hc h1
  refine lt_of_eq_of_lt (lintegral_congr fun y => ?_) h2
  push_cast
  rfl

theorem norm_le_cellSup [CompleteSpace E] {f : Vec d → E} (hf : ContDiff ℝ ∞ f) (z : Fin d → ℤ)
    {x : Vec d} (hx : x ∈ cellAt (intVec z)) : ‖f x‖ ≤ (cellSup f z).toReal := by
  have h1 : ‖f x‖ₑ ≤ cellSup f z := (enorm_le_lintegral_cell hf hx).trans (by
    unfold cellSup
    gcongr with y
    exact derivSum_le hf y)
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono (cellSup_lt_top hf z).ne h1

theorem coordDeriv_partial {f : Vec d → E} (hf : ContDiff ℝ ∞ f) {k : ℕ} (j : Fin k → Fin d)
    (i : Fin d) (y : Vec d) : coordDeriv 1 j (fun y => fderiv ℝ f y (Pi.single i 1)) y =
      coordDeriv 1 (Fin.snoc j i : Fin (k + 1) → Fin d) f y := by
  have h1 : (fun y => fderiv ℝ f y (Pi.single i 1)) =
      ContinuousLinearMap.apply ℝ E (Pi.single i (1 : ℝ) : Vec d) ∘ fderiv ℝ f := rfl
  have h2 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h3 : ContDiff ℝ ∞ fun y => fderiv ℝ f y (Pi.single i (1 : ℝ)) :=
    h2.clm_apply contDiff_const
  rw [coordDeriv_eq_apply 1 j h3, coordDeriv_eq_apply 1 _ hf, h1,
    ContinuousLinearMap.iteratedFDeriv_comp_left _ h2.contDiffAt (by exact_mod_cast le_top),
    iteratedFDeriv_succ_apply_right]
  simp only [one_mulVec, ContinuousLinearMap.compContinuousMultilinearMap_coe,
    Function.comp_apply, ContinuousLinearMap.apply_apply, Fin.snoc_last]
  congr 2
  funext l
  simp [Fin.init]

/-! ## Lipschitz bounds on the cell -/

theorem norm_fderiv_le_sum (f : Vec d → E) (x : Vec d) :
    ‖fderiv ℝ f x‖ ≤ ∑ i, ‖fderiv ℝ f x (Pi.single i 1)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun v => ?_
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [map_smul, norm_smul, mul_comm]
  gcongr
  exact norm_le_pi_norm v i

theorem norm_sub_le_of_partial {f : Vec d → E} (hf : ContDiff ℝ ∞ f) (z : Fin d → ℤ) {t : ℝ}
    (ht : ∀ x ∈ cellAt (intVec z), ∑ i, ‖fderiv ℝ f x (Pi.single i 1)‖ ≤ t) {x y : Vec d}
    (hx : x ∈ cellAt (intVec z)) (hy : y ∈ cellAt (intVec z)) : ‖f x - f y‖ ≤ t * ‖x - y‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => (hf.differentiable (by simp)).differentiableAt)
    (fun w hw => (norm_fderiv_le_sum f w).trans (ht w hw))
    (convex_pi fun _ _ => convex_Icc _ _) hy hx

theorem add_mem_cellAt (z : Fin d → ℤ) {y : Vec d} (hy : y ∈ closedCell d) :
    intVec z + y ∈ cellAt (intVec z) := by rw [mem_cellAt, add_sub_cancel_left]; exact hy

theorem norm_le_eucNorm (v : Vec d) : ‖v‖ ≤ √(vecNormSq v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [vecNormSq, vecDot, sq]
  exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- The Lipschitz constant of a smooth field on the closed cell. -/
noncomputable def cellLip (f : Vec d → Vec d) (z : Fin d → ℤ) : ℝ :=
  d * ∑ i, (cellSup (fun y => fderiv ℝ f y (Pi.single i 1)) z).toReal

theorem cellLip_nonneg (f : Vec d → Vec d) (z : Fin d → ℤ) : 0 ≤ cellLip f z :=
  mul_nonneg (Nat.cast_nonneg d) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

theorem contDiff_partial {f : Vec d → E} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ fun y => fderiv ℝ f y (Pi.single i (1 : ℝ)) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem eucDist_le_cellLip {f : Vec d → Vec d} (hf : ContDiff ℝ ∞ f) (z : Fin d → ℤ) {y y' : Vec d}
    (hy : y ∈ closedCell d) (hy' : y' ∈ closedCell d) :
    eucDist (f (intVec z + y)) (f (intVec z + y')) ≤ cellLip f z * eucDist y y' := by
  have h1 := norm_sub_le_of_partial hf z (t := ∑ i,
    (cellSup (fun y => fderiv ℝ f y (Pi.single i 1)) z).toReal)
    (fun x hx => Finset.sum_le_sum fun i _ => norm_le_cellSup (contDiff_partial hf i) z hx)
    (add_mem_cellAt z hy) (add_mem_cellAt z hy')
  rw [add_sub_add_left_eq_sub] at h1
  have h2 : 0 ≤ ∑ i, (cellSup (fun y => fderiv ℝ f y (Pi.single i 1)) z).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  unfold eucDist cellLip
  refine (sqrt_vecNormSq_le (norm_nonneg (f (intVec z + y) - f (intVec z + y')))
    fun a => norm_le_pi_norm (f (intVec z + y) - f (intVec z + y')) a).trans ?_
  rw [mul_assoc]
  gcongr
  exact h1.trans (by gcongr; exact norm_le_eucNorm _)

/-! ## Moments -/

theorem lqNorm_sq {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {q : ℝ} (X : Ω → ℝ≥0∞) :
    lqNorm q (fun x => X x ^ 2) Q = lqNorm (2 * q) X Q ^ 2 := by
  have h : ∀ x, (X x ^ 2) ^ q = X x ^ (2 * q) := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  unfold lqNorm
  simp only [h]
  rw [← ENNReal.rpow_natCast (_ ^ (1 / (2 * q))), ← ENNReal.rpow_mul]
  congr 1
  push_cast
  rw [one_div, one_div, mul_inv]
  ring

theorem enorm_sq_le (v : Vec d) : ‖v‖ₑ ^ 2 ≤ ENNReal.ofReal (vecNormSq v) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_le_eucNorm v) 2
  rwa [Real.sq_sqrt (vecNormSq_nonneg _)] at h

variable [MeasurableSpace S]

theorem measurable_cellInt {f : Sample d S → Vec d → Vec d} (hf : ∀ x, ContDiff ℝ ∞ (f x))
    (hm : ∀ y, Measurable fun x => f x y) : Measurable (Function.uncurry fun (y : Vec d)
      (x : Sample d S) => ∑ I : DerivIndex d, ‖coordDeriv 1 I.2 (f x) y‖ₑ) := by
  refine Finset.measurable_fun_sum _ fun I _ => ?_
  exact ((measurable_uncurry_of_continuous (g := fun x y => coordDeriv 1 I.2 (f x) y)
    (fun x => (contDiff_coordDeriv 1 I.2 (hf x)).continuous)
      fun y => measurable_coordDeriv 1 hf hm I.2 y).comp measurable_swap).enorm

theorem measurable_cellSup {f : Sample d S → Vec d → Vec d} (hf : ∀ x, ContDiff ℝ ∞ (f x))
    (hm : ∀ y, Measurable fun x => f x y) (z : Fin d → ℤ) :
    Measurable fun x => cellSup (f x) z :=
  (measurable_cellInt hf hm).lintegral_prod_left'.const_mul _

/-- The moments of `cellSup` by those of the derivatives of order at most `d`. -/
theorem lqNorm_cellSup_sq_le {V : CellEnv d S} [SFinite V.law] {q : ℝ} (hq : 1 ≤ q)
    {f : Sample d S → Vec d → Vec d} (hf : ∀ x, ContDiff ℝ ∞ (f x))
    (hm : ∀ y, Measurable fun x => f x y) {B : ℝ≥0∞} (hB : ∀ (I : DerivIndex d) (y : Vec d),
      lqNorm q (fun x => ENNReal.ofReal (vecNormSq (coordDeriv 1 I.2 (f x) y))) V.law ≤ B)
    (z : Fin d → ℤ) : lqNorm q (fun x => cellSup (f x) z ^ 2) V.law ≤
      ((2 : ℝ≥0∞) ^ d * Fintype.card (DerivIndex d)) ^ 2 * B := by
  have hq0 : 0 < 2 * q := by linarith
  have hsqrt : ∀ {t : ℝ≥0∞}, t ^ 2 ≤ B → t ≤ B ^ (1 / 2 : ℝ) := fun {t} h => by
    calc t = (t ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      _ ≤ _ := by gcongr
  have h1 : ∀ (I : DerivIndex d) (y : Vec d),
      lqNorm (2 * q) (fun x => ‖coordDeriv 1 I.2 (f x) y‖ₑ) V.law ≤ B ^ (1 / 2 : ℝ) :=
    fun I y => hsqrt (by
      rw [← lqNorm_sq]
      exact (CompactK2.lqNorm_mono_ae (by linarith) (.of_forall fun x => enorm_sq_le _)).trans
        (hB I y))
  have h2 : ∀ y, lqNorm (2 * q) (fun x => ∑ I : DerivIndex d, ‖coordDeriv 1 I.2 (f x) y‖ₑ) V.law ≤
      Fintype.card (DerivIndex d) * B ^ (1 / 2 : ℝ) := fun y => by
    refine (CompactK2.lqNorm_sum_le (by linarith) _ fun I _ =>
      (measurable_coordDeriv 1 hf hm I.2 y).enorm.aemeasurable).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun I _ => h1 I y).trans_eq ?_
    rw [Finset.card_univ, nsmul_eq_mul]
  have hfin : IsFiniteMeasure (volume.restrict (cellAt (intVec z))) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_cellAt]; simp⟩
  have h3 := lqNorm_lintegral_le' (μ := volume.restrict (cellAt (intVec z))) (Q := V.law)
    (by linarith : 1 ≤ 2 * q) (measurable_cellInt hf hm) h2
  rw [Measure.restrict_apply_univ, volume_cellAt, one_mul] at h3
  rw [lqNorm_sq]
  unfold cellSup
  rw [CompactK2.lqNorm_const_mul hq0 (by simp)]
  calc _ ≤ (2 ^ d * (Fintype.card (DerivIndex d) * B ^ (1 / 2 : ℝ))) ^ 2 := by gcongr
    _ = ((2 : ℝ≥0∞) ^ d * Fintype.card (DerivIndex d)) ^ 2 * (B ^ (1 / 2 : ℝ)) ^ 2 := by ring
    _ = _ := by
      congr 1
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

end TrialLoad

end HDHC
