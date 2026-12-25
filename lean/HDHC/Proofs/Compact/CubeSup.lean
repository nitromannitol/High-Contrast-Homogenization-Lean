module

public import HDHC.Proofs.Compact.CoordDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The supremum over a cell by derivatives of order at most `d`

Used in C22, item 7: The fundamental theorem of calculus is applied in one coordinate after the
other.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace HDHC

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One coordinate: the value at a point of a unit interval by the integrals of `g` and `g'`. -/
theorem enorm_le_lintegral_deriv [CompleteSpace E] {g g' : ℝ → E}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') {a u : ℝ} (hu : u ∈ Icc a (a + 1)) :
    ‖g u‖ₑ ≤ ∫⁻ t in Icc a (a + 1), (‖g t‖ₑ + ‖g' t‖ₑ) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hvol : volume (Icc a (a + 1)) = 1 := by simp
  have h : ∀ t ∈ Icc a (a + 1), ‖g u‖ₑ ≤ ‖g t‖ₑ + ∫⁻ s in Icc a (a + 1), ‖g' s‖ₑ := by
    intro t ht
    have h1 : ∫ s in t..u, g' s = g u - g t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg s) (hg'.intervalIntegrable _ _)
    have h2 : g u = g t + ∫ s in t..u, g' s := by rw [h1]; abel
    rw [h2]
    refine (enorm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [← ofReal_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc, ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_set ?_)
    exact uIoc_subset_uIcc.trans (uIcc_subset_Icc ht hu)
  calc ‖g u‖ₑ = ∫⁻ _t in Icc a (a + 1), ‖g u‖ₑ := by simp [hvol]
    _ ≤ ∫⁻ t in Icc a (a + 1), (‖g t‖ₑ + ∫⁻ s in Icc a (a + 1), ‖g' s‖ₑ) :=
        setLIntegral_mono' measurableSet_Icc h
    _ = _ := by
        rw [lintegral_add_left hgc.enorm.measurable, lintegral_add_left hgc.enorm.measurable]
        simp [hvol]

/-- The sum of the norms of the derivatives of order at most `k`. -/
noncomputable def derivSum (k : ℕ) (f : Vec d → E) (y : Vec d) : ℝ≥0∞ :=
  ∑ m ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ m f y‖ₑ

theorem measurable_derivSum {k : ℕ} {f : Vec d → E} (hf : ContDiff ℝ ∞ f) :
    Measurable (derivSum k f) := by
  unfold derivSum
  refine Finset.measurable_fun_sum _ fun m _ => ?_
  exact (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).enorm.measurable

theorem derivSum_le_succ (k : ℕ) (f : Vec d → E) (y : Vec d) :
    derivSum k f y ≤ derivSum (k + 1) f y :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))

theorem derivSum_partial_le (k : ℕ) {f : Vec d → E} (hf : ContDiff ℝ ∞ f) (i : Fin d)
    (y : Vec d) :
    derivSum k (fun x => fderiv ℝ f x (Pi.single i 1)) y ≤ derivSum (k + 1) f y := by
  have h1 : ∀ m, ‖iteratedFDeriv ℝ m (fun x => fderiv ℝ f x (Pi.single i 1)) y‖ₑ ≤
      ‖iteratedFDeriv ℝ (m + 1) f y‖ₑ := fun m => by
    have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    let T : (Vec d →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (Pi.single i (1 : ℝ))
    have hT : ‖T‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun l => ?_
      have h2 : ‖(Pi.single i (1 : ℝ) : Vec d)‖ ≤ 1 := by
        rw [Pi.norm_single]; simp
      calc ‖l (Pi.single i 1)‖ ≤ ‖l‖ * ‖(Pi.single i (1 : ℝ) : Vec d)‖ := l.le_opNorm _
        _ ≤ ‖l‖ * 1 := by gcongr
        _ = 1 * ‖l‖ := mul_comm _ _
    have h3 : ‖iteratedFDeriv ℝ m (T ∘ fderiv ℝ f) y‖ ≤ ‖T‖ * ‖iteratedFDeriv ℝ m (fderiv ℝ f) y‖ :=
      T.norm_iteratedFDeriv_comp_left hf'.contDiffAt (by exact_mod_cast le_top)
    rw [enorm_le_iff_norm_le, ← norm_iteratedFDeriv_fderiv]
    exact h3.trans (mul_le_of_le_one_left (norm_nonneg _) hT)
  unfold derivSum
  rw [Finset.sum_range_succ' _ (k + 1)]
  exact (Finset.sum_le_sum fun m _ => h1 m).trans le_self_add

/-- The unit cell with center `a`. -/
def cellAt (a : Vec d) : Set (Vec d) := univ.pi fun i => Icc (a i - 1 / 2) (a i - 1 / 2 + 1)

theorem mem_cellAt {a y : Vec d} : y ∈ cellAt a ↔ y - a ∈ closedCell d := by
  simp only [cellAt, mem_univ_pi, mem_Icc, closedCell, mem_ofPred_eq, Pi.sub_apply, abs_le]
  exact forall_congr' fun i => by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem enorm_le_lmarginal [CompleteSpace E] (a : Vec d) (s : Finset (Fin d)) :
    ∀ f : Vec d → E, ContDiff ℝ ∞ f → ∀ x ∈ cellAt a, ‖f x‖ₑ ≤ 2 ^ s.card *
      (∫⋯∫⁻_s, derivSum s.card f
        ∂fun i => volume.restrict (Icc (a i - 1 / 2) (a i - 1 / 2 + 1))) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro f _ x _
    simp only [Finset.card_empty, pow_zero, one_mul, lmarginal_empty, derivSum, zero_add,
      Finset.range_one, Finset.sum_singleton]
    rw [enorm_le_iff_norm_le, norm_iteratedFDeriv_zero]
  | insert i s hi ih =>
    intro f hf x hx
    have hf' : ContDiff ℝ ∞ fun y => fderiv ℝ f y (Pi.single i 1) :=
      (hf.fderiv_right (by simp)).clm_apply contDiff_const
    have hup : ∀ t, HasDerivAt (fun t => Function.update x i t) (Pi.single i 1) t := fun t => by
      exact hasDerivAt_update x i t
    have h1 := enorm_le_lintegral_deriv (g := fun t => f (Function.update x i t))
      (g' := fun t => fderiv ℝ f (Function.update x i t) (Pi.single i 1)) (fun t =>
        ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hup t)))
      (hf'.continuous.comp (continuous_const.update i continuous_id)) (hx i (mem_univ i))
    simp only [Function.update_eq_self] at h1
    refine h1.trans ?_
    rw [lmarginal_insert _ (measurable_derivSum hf) hi, Finset.card_insert_of_notMem hi, pow_succ,
      mul_assoc, ← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    have hx' : Function.update x i t ∈ cellAt a := fun l _ => by
      by_cases hl : l = i
      · subst hl; simpa using ht
      · rw [Function.update_of_ne hl]; exact hx l (mem_univ l)
    refine (add_le_add (ih f hf _ hx') (ih _ hf' _ hx')).trans ?_
    rw [two_mul, mul_add]
    exact add_le_add (mul_le_mul_right (lmarginal_mono (derivSum_le_succ _ f) _) _)
      (mul_le_mul_right (lmarginal_mono (derivSum_partial_le _ hf i) _) _)

/-- **The bound of the supremum over a cell.** -/
theorem enorm_le_lintegral_cell [CompleteSpace E] {f : Vec d → E} (hf : ContDiff ℝ ∞ f)
    {a x : Vec d} (hx : x ∈ cellAt a) :
    ‖f x‖ₑ ≤ 2 ^ d * ∫⁻ y in cellAt a, derivSum d f y := by
  have h := enorm_le_lmarginal a Finset.univ f hf x hx
  rw [Finset.card_univ, Fintype.card_fin, lmarginal_univ] at h
  rw [cellAt, volume_pi, Measure.restrict_pi_pi]
  exact h

/-! ## Random fields -/

/-- The multi-indices of order at most `d`, as lists of directions. -/
abbrev DerivIndex (d : ℕ) : Type := Σ m : Fin (d + 1), Fin m → Fin d

theorem enorm_iteratedFDeriv_le {f : Vec d → E} (hf : ContDiff ℝ ∞ f) (m : ℕ) (y : Vec d) :
    ‖iteratedFDeriv ℝ m f y‖ₑ ≤ ∑ j : Fin m → Fin d, ‖coordDeriv 1 j f y‖ₑ := by
  have h : ‖iteratedFDeriv ℝ m f y‖ ≤ ∑ j : Fin m → Fin d, ‖coordDeriv 1 j f y‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
    have hv : v = fun i => ∑ l, v i l • (Pi.single l (1 : ℝ) : Vec d) := by
      funext i
      exact pi_eq_sum_univ' (v i)
    conv_lhs => rw [hv]
    rw [ContinuousMultilinearMap.map_sum, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ, coordDeriv_eq_apply 1 j hf, norm_smul, mul_comm,
      norm_prod]
    simp only [Matrix.one_mulVec]
    gcongr with i
    exact norm_le_pi_norm (v i) (j i)
  calc ‖iteratedFDeriv ℝ m f y‖ₑ = ENNReal.ofReal ‖iteratedFDeriv ℝ m f y‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (∑ j : Fin m → Fin d, ‖coordDeriv 1 j f y‖) := ENNReal.ofReal_le_ofReal h
    _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
        simp only [ofReal_norm]

theorem derivSum_le {f : Vec d → E} (hf : ContDiff ℝ ∞ f) (y : Vec d) :
    derivSum d f y ≤ ∑ I : DerivIndex d, ‖coordDeriv 1 I.2 f y‖ₑ := by
  rw [derivSum, Finset.sum_range fun m => ‖iteratedFDeriv ℝ m f y‖ₑ, Fintype.sum_sigma]
  exact Finset.sum_le_sum fun m _ => enorm_iteratedFDeriv_le hf m y

theorem volume_cellAt (a : Vec d) : volume (cellAt a) = 1 := by
  rw [cellAt, volume_pi_pi]
  simp

/-- The mean square of the supremum over a cell of a random smooth field, by the mean squares of its
derivatives of order at most `d` at the points of the cell. -/
theorem lintegral_iSup_cell_sq_le [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [SFinite Q]
    {f : Ω → Vec d → E} (hf : ∀ o, ContDiff ℝ ∞ (f o)) (hm : ∀ y, Measurable fun o => f o y)
    {a : Vec d} {M : ℝ≥0∞} (hM : ∀ (I : DerivIndex d), ∀ y ∈ cellAt a,
      ∫⁻ o, ‖coordDeriv 1 I.2 (f o) y‖ₑ ^ (2 : ℝ) ∂Q ≤ M) :
    ∫⁻ o, (⨆ y ∈ cellAt a, ‖f o y‖ₑ) ^ (2 : ℝ) ∂Q ≤
      ((2 : ℝ≥0∞) ^ d * Fintype.card (DerivIndex d)) ^ (2 : ℝ) * M := by
  set N : ℝ≥0∞ := (Fintype.card (DerivIndex d) : ℝ≥0∞) with hN
  have hcell : MeasurableSet (cellAt a) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hjoint : ∀ I : DerivIndex d,
      Measurable fun p : Ω × Vec d => ‖coordDeriv 1 I.2 (f p.1) p.2‖ₑ := fun I => by
    have h1 : Measurable fun p : Vec d × Ω => coordDeriv 1 I.2 (f p.2) p.1 :=
      (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (u := fun y o => coordDeriv 1 I.2 (f o) y)
        (fun o => (contDiff_coordDeriv 1 I.2 (hf o)).continuous)
        fun y => (measurable_coordDeriv 1 hf hm I.2 y).stronglyMeasurable).measurable
    exact (h1.comp measurable_swap).enorm
  have hsq : ∀ o, (⨆ y ∈ cellAt a, ‖f o y‖ₑ) ^ (2 : ℝ) ≤ ((2 : ℝ≥0∞) ^ d) ^ (2 : ℝ) *
      (N * ∑ I : DerivIndex d, ∫⁻ y in cellAt a, ‖coordDeriv 1 I.2 (f o) y‖ₑ ^ (2 : ℝ)) := by
    intro o
    have hme : ∀ I : DerivIndex d, Measurable fun y => ‖coordDeriv 1 I.2 (f o) y‖ₑ := fun I =>
      (hjoint I).comp measurable_prodMk_left
    have h1 : ⨆ y ∈ cellAt a, ‖f o y‖ₑ ≤
        2 ^ d * ∑ I : DerivIndex d, ∫⁻ y in cellAt a, ‖coordDeriv 1 I.2 (f o) y‖ₑ := by
      refine iSup₂_le fun y hy => (enorm_le_lintegral_cell (hf o) hy).trans ?_
      gcongr
      rw [← lintegral_finsetSum _ fun I _ => hme I]
      exact lintegral_mono fun z => derivSum_le (hf o) z
    refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    gcongr
    refine (ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ (by norm_num)).trans ?_
    rw [Finset.card_univ, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one]
    gcongr with I
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (cellAt a))
      Real.HolderConjugate.two_two (hme I).aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ,
      volume_cellAt] at h2
    calc _ ≤ ((∫⁻ y in cellAt a, ‖coordDeriv 1 I.2 (f o) y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow h2 (by norm_num)
      _ = _ := by rw [← ENNReal.rpow_mul]; norm_num
  calc _ ≤ ∫⁻ o, ((2 : ℝ≥0∞) ^ d) ^ (2 : ℝ) *
        (N * ∑ I : DerivIndex d, ∫⁻ y in cellAt a, ‖coordDeriv 1 I.2 (f o) y‖ₑ ^ (2 : ℝ)) ∂Q :=
        lintegral_mono hsq
    _ = ((2 : ℝ≥0∞) ^ d) ^ (2 : ℝ) * (N * ∑ I : DerivIndex d,
        ∫⁻ y in cellAt a, ∫⁻ o, ‖coordDeriv 1 I.2 (f o) y‖ₑ ^ (2 : ℝ) ∂Q) := by
        have hmI : ∀ I : DerivIndex d, Measurable fun p : Ω × Vec d =>
            ‖coordDeriv 1 I.2 (f p.1) p.2‖ₑ ^ (2 : ℝ) := fun I => (hjoint I).pow_const _
        rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp [hN]),
          lintegral_finsetSum _ fun I _ => (hmI I).lintegral_prod_right']
        congr 2
        exact Finset.sum_congr rfl fun I _ =>
          lintegral_lintegral_swap (f := fun o y => ‖coordDeriv 1 I.2 (f o) y‖ₑ ^ (2 : ℝ))
            (hmI I).aemeasurable
    _ ≤ ((2 : ℝ≥0∞) ^ d) ^ (2 : ℝ) * (N * ∑ _I : DerivIndex d, M) := by
        gcongr with I
        refine (setLIntegral_mono' hcell fun y hy => hM I y hy).trans (le_of_eq ?_)
        rw [lintegral_const, Measure.restrict_apply_univ, volume_cellAt, mul_one]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        simp only [ENNReal.rpow_two]
        ring

end HDHC
