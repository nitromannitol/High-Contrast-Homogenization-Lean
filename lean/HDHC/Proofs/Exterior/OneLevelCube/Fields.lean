module

public import HDHC.Proofs.Compact.CubeSup
public import HDHC.Proofs.Compact.KernelDerivative
public import HDHC.Proofs.Compact.MeanPotential.Means
public import HDHC.Proofs.Compact.PotentialMoments.Cells
public import HDHC.Proofs.Compact.PotentialPrice.Rules

/-!
# The means of the two fields over a cell, for `OneLevelCube.Stmt`

For the fields `F`, `J` of one sample: the supremum over a cell of the means at the length `l`, and
the average of this supremum over the displacements of length at most `L`. Their second moments
follow from the second moments of the means with derived kernels, by the bound of the supremum over
a cell.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X4

open MeanPotential PotentialMoments PriceRules

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The supremum of `‖f‖` over the closed unit cell with center `w`. -/
@[expose] noncomputable def cellSup (f : Vec d → Vec d) (w : Vec d) : ℝ≥0∞ :=
  ⨆ t : closedCell d, ‖f (w + t.1)‖ₑ

theorem le_cellSup {f : Vec d → Vec d} {w y : Vec d} (h : y - w ∈ closedCell d) :
    ‖f y‖ₑ ≤ cellSup f w :=
  le_iSup_of_le (f := fun t : closedCell d => ‖f (w + t.1)‖ₑ) ⟨y - w, h⟩
    (by rw [add_sub_cancel])

theorem cellSup_eq (f : Vec d → Vec d) (w : Vec d) : cellSup f w = ⨆ y ∈ cellAt w, ‖f y‖ₑ := by
  refine le_antisymm (iSup_le fun t => ?_) (iSup₂_le fun y hy => le_cellSup (mem_cellAt.1 hy))
  refine le_iSup₂_of_le (w + t.1) (mem_cellAt.2 ?_) le_rfl
  rw [add_sub_cancel_left]
  exact t.2

/-- The mean of `g` at the length `l`. -/
@[expose] noncomputable def lengthMean (ρ : Vec d → ℝ) (l : ℝ) (g : Vec d → Vec d) :
    Vec d → Vec d :=
  kernelMean ρ (l • (1 : Mat d)) g

/-- The suprema of the two means at the length `l` over the cell with center `w`. -/
@[expose] noncomputable def fieldSup (ρ : Vec d → ℝ) (l : ℝ) (F J : Vec d → Vec d) (w : Vec d) :
    ℝ≥0∞ :=
  cellSup (lengthMean ρ l F) w + cellSup (lengthMean ρ l J) w

/-- `fieldSup` at the length `l`, averaged over the displacements `t y`, `0 ≤ t ≤ 1`, with `y`
distributed by the kernel of the length `M`. -/
@[expose] noncomputable def shiftSup (ρ : Vec d → ℝ) (l M : ℝ) (F J : Vec d → Vec d) (z : Vec d) :
    ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (meanKernel ρ (M • (1 : Mat d)) y) *
    ∫⁻ t in Set.Icc (0 : ℝ) 1, fieldSup ρ l F J (z - t • y)

/-- The size of the band of the length `l` near the cell with center `z`. -/
@[expose] noncomputable def bandSup (ρ : Vec d → ℝ) (l : ℝ) (F J : Vec d → Vec d) (z : Vec d) :
    ℝ≥0∞ :=
  fieldSup ρ l F J z + fieldSup ρ (2 * l) F J z + shiftSup ρ l (2 * l) F J z +
    shiftSup ρ (2 * l) l F J z

theorem posDef_length {l : ℝ} (hl : 0 < l) : (l • (1 : Mat d)).PosDef := Matrix.PosDef.one.smul hl

/-! ## Measurability -/

theorem lintegral_meanKernel_length {ρ : Vec d → ℝ} (hρ : IsBump ρ) {l : ℝ} (hl : 0 < l) :
    ∫⁻ y, ENNReal.ofReal (meanKernel ρ (l • (1 : Mat d)) y) = 1 := by
  have hL := posDef_length (d := d) hl
  have hi : Integrable (meanKernel ρ (l • (1 : Mat d))) :=
    (contDiff_meanKernel hρ.contDiff _).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_meanKernel (hasCompactSupport_bump hρ) hL)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun y => meanKernel_nonneg hρ hL y),
    integral_meanKernel hρ hL, ENNReal.ofReal_one]

theorem measurable_lengthMean {ρ : Vec d → ℝ} (hρ : IsBump ρ) {F : Ω → Vec d → Vec d}
    (hF : Measurable fun p : Ω × Vec d => F p.1 p.2) (l : ℝ) (y : Vec d) :
    Measurable fun x => lengthMean ρ l (F x) y := by
  have e : (fun x => lengthMean ρ l (F x) y) = fun x =>
      ∫ t, meanKernel ρ (l • (1 : Mat d)) t • F x (y - t) :=
    funext fun x => kernelMean_eq_integral _ _ _ _
  rw [e]
  refine (StronglyMeasurable.integral_prod_right (ν := (volume : Measure (Vec d)))
    (f := fun x t => meanKernel ρ (l • (1 : Mat d)) t • F x (y - t)) ?_).measurable
  refine Measurable.stronglyMeasurable (show Measurable fun q : Ω × Vec d =>
    meanKernel ρ (l • (1 : Mat d)) q.2 • F q.1 (y - q.2) from ?_)
  have h1 : Measurable fun q : Ω × Vec d => meanKernel ρ (l • (1 : Mat d)) q.2 :=
    (contDiff_meanKernel hρ.contDiff _).continuous.measurable.comp measurable_snd
  have h2 : Measurable fun q : Ω × Vec d => F q.1 (y - q.2) :=
    hF.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))
  exact measurable_smul.comp (h1.prodMk h2)

theorem contDiff_lengthMean {ρ : Vec d → ℝ} (hρ : IsBump ρ) {g : Vec d → Vec d}
    (hg : LocallyIntegrable g) {l : ℝ} (hl : 0 < l) : ContDiff ℝ ∞ (lengthMean ρ l g) :=
  contDiff_kernelMean hρ (posDef_length hl) hg

theorem measurable_cellSup {f : Ω → Vec d → Vec d} (hc : ∀ x, Continuous (f x))
    (hm : ∀ y, Measurable fun x => f x y) :
    Measurable fun p : Ω × Vec d => cellSup (f p.1) p.2 := by
  have : Nonempty (closedCell d) := ⟨⟨0, fun i => by simp⟩⟩
  have hj : Measurable fun q : Vec d × Ω => f q.2 q.1 :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun y x => f x y) hc
      fun y => (hm y).stronglyMeasurable).measurable
  refine measurable_iSup_of_continuous (X := closedCell d)
    (f := fun (p : Ω × Vec d) (t : closedCell d) => ‖f p.1 (p.2 + t.1)‖ₑ) (fun p => ?_)
    fun t => ?_
  · exact ((hc p.1).comp (continuous_const.add continuous_subtype_val)).enorm
  · exact (hj.comp ((measurable_snd.add_const t.1).prodMk measurable_fst)).enorm

theorem measurable_cellSup_const {f : Ω → Vec d → Vec d} (hc : ∀ x, Continuous (f x))
    (hm : ∀ y, Measurable fun x => f x y) (w : Vec d) :
    Measurable fun x => cellSup (f x) w :=
  Measurable.comp (g := fun p : Ω × Vec d => cellSup (f p.1) p.2) (f := fun x => (x, w))
    (measurable_cellSup hc hm) (measurable_id.prodMk measurable_const)

section Random

variable {ρ : Vec d → ℝ} {F J : Ω → Vec d → Vec d}

/-- The data on the two fields that the lemmas below use. -/
structure IsFieldPair (F J : Ω → Vec d → Vec d) : Prop where
  measF : Measurable fun p : Ω × Vec d => F p.1 p.2
  measJ : Measurable fun p : Ω × Vec d => J p.1 p.2
  intF : ∀ x, LocallyIntegrable (F x)
  intJ : ∀ x, LocallyIntegrable (J x)

theorem measurable_fieldSup (hρ : IsBump ρ) (h : IsFieldPair F J) {l : ℝ} (hl : 0 < l) :
    Measurable fun p : Ω × Vec d => fieldSup ρ l (F p.1) (J p.1) p.2 :=
  (measurable_cellSup (f := fun x => lengthMean ρ l (F x))
      (fun x => (contDiff_lengthMean hρ (h.intF x) hl).continuous)
      (measurable_lengthMean hρ h.measF l)).add
    (measurable_cellSup (f := fun x => lengthMean ρ l (J x))
      (fun x => (contDiff_lengthMean hρ (h.intJ x) hl).continuous)
      (measurable_lengthMean hρ h.measJ l))

theorem measurable_fieldSup_comp {β : Type*} [MeasurableSpace β] (hρ : IsBump ρ)
    (h : IsFieldPair F J) {l : ℝ} (hl : 0 < l) {a : β → Ω} {w : β → Vec d} (ha : Measurable a)
    (hw : Measurable w) : Measurable fun q => fieldSup ρ l (F (a q)) (J (a q)) (w q) :=
  Measurable.comp (g := fun p : Ω × Vec d => fieldSup ρ l (F p.1) (J p.1) p.2)
    (f := fun q => (a q, w q)) (measurable_fieldSup hρ h hl) (ha.prodMk hw)

theorem measurable_shiftSup (hρ : IsBump ρ) (h : IsFieldPair F J) {l : ℝ} (hl : 0 < l) (M : ℝ)
    (z : Vec d) : Measurable fun x => shiftSup ρ l M (F x) (J x) z := by
  have h1 : Measurable fun q : (Ω × Vec d) × ℝ =>
      fieldSup ρ l (F q.1.1) (J q.1.1) (z - q.2 • q.1.2) := by
    refine measurable_fieldSup_comp hρ h hl measurable_fst.fst ?_
    exact measurable_const.sub (measurable_smul.comp (measurable_snd.prodMk measurable_fst.snd))
  have h2 : Measurable fun p : Ω × Vec d =>
      ∫⁻ t in Set.Icc (0 : ℝ) 1, fieldSup ρ l (F p.1) (J p.1) (z - t • p.2) :=
    h1.lintegral_prod_right'
  have h3 : Measurable fun p : Ω × Vec d => ENNReal.ofReal (meanKernel ρ (M • (1 : Mat d)) p.2) *
      ∫⁻ t in Set.Icc (0 : ℝ) 1, fieldSup ρ l (F p.1) (J p.1) (z - t • p.2) :=
    (((contDiff_meanKernel hρ.contDiff _).continuous.measurable.comp
      measurable_snd).ennreal_ofReal).mul h2
  exact h3.lintegral_prod_right'

theorem measurable_bandSup (hρ : IsBump ρ) (h : IsFieldPair F J) {l : ℝ} (hl : 0 < l)
    (z : Vec d) : Measurable fun x => bandSup ρ l (F x) (J x) z := by
  have h2 : 0 < 2 * l := by linarith
  have h3 : ∀ {m : ℝ}, 0 < m → Measurable fun x => fieldSup ρ m (F x) (J x) z := fun hm =>
    measurable_fieldSup_comp hρ h hm measurable_id measurable_const
  exact (((h3 hl).add (h3 h2)).add (measurable_shiftSup hρ h hl _ z)).add
    (measurable_shiftSup hρ h h2 _ z)

/-! ## Second moments -/

theorem sq_add_le_two (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) (by norm_num)
  rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at h
  simpa only [ENNReal.rpow_two] using h

/-- A weighted second moment of an average over displacements is at most the largest weighted
second moment at one point. -/
theorem lintegral_weight_average_sq {μ : Measure Ω} [SFinite μ] {h : Ω → ℝ≥0∞} (hh : Measurable h)
    {T : Ω → Vec d → ℝ≥0∞} (hT : Measurable fun p : Ω × Vec d => T p.1 p.2) {κ : Vec d → ℝ≥0∞}
    (hκ : Measurable κ) (hκ1 : ∫⁻ y, κ y = 1) {B : ℝ≥0∞}
    (hB : ∀ w, ∫⁻ x, h x * T x w ^ 2 ∂μ ≤ B) (z : Vec d) :
    ∫⁻ x, h x * (∫⁻ y, κ y * ∫⁻ t in Set.Icc (0 : ℝ) 1, T x (z - t • y)) ^ 2 ∂μ ≤ B := by
  set ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1) with hν
  have hν1 : ν Set.univ = 1 := by simp [hν]
  have hTm : Measurable fun q : (Ω × Vec d) × ℝ => T q.1.1 (z - q.2 • q.1.2) :=
    hT.comp (measurable_fst.fst.prodMk
      (measurable_const.sub (measurable_snd.smul measurable_fst.snd)))
  have hsl : ∀ x y, Measurable fun t : ℝ => T x (z - t • y) := fun x y =>
    hTm.comp (measurable_const (a := (x, y)) |>.prodMk measurable_id)
  have hin : ∀ n : ℕ, Measurable fun p : Ω × Vec d =>
      ∫⁻ t, T p.1 (z - t • p.2) ^ n ∂ν := fun n => (hTm.pow_const n).lintegral_prod_right'
  have hin1 : Measurable fun p : Ω × Vec d => ∫⁻ t, T p.1 (z - t • p.2) ∂ν := by
    simpa only [pow_one] using hin 1
  have hJ : ∀ (x : Ω) (y : Vec d), (∫⁻ t, T x (z - t • y) ∂ν) ^ 2 ≤
      ∫⁻ t, T x (z - t • y) ^ 2 ∂ν := by
    intro x y
    have h1 := sq_lintegral_mul_le (μ := ν) (κ := fun _ => 1) (f := fun t => T x (z - t • y))
      aemeasurable_const (hsl x y).aemeasurable
    simpa only [one_mul, lintegral_one, hν1] using h1
  have hpt : ∀ x, h x * (∫⁻ y, κ y * ∫⁻ t, T x (z - t • y) ∂ν) ^ 2 ≤
      ∫⁻ y, κ y * ∫⁻ t, h x * T x (z - t • y) ^ 2 ∂ν := by
    intro x
    have h1 := sq_lintegral_mul_le (μ := (volume : Measure (Vec d))) (κ := κ)
      (f := fun y => ∫⁻ t, T x (z - t • y) ∂ν) hκ.aemeasurable
      (hin1.comp (measurable_prodMk_left (x := x))).aemeasurable
    rw [hκ1, one_mul] at h1
    have hm2 : Measurable fun y => κ y * ∫⁻ t, T x (z - t • y) ^ 2 ∂ν :=
      hκ.mul ((hin 2).comp (measurable_prodMk_left (x := x)))
    have h2 : ∫⁻ y, κ y * (∫⁻ t, T x (z - t • y) ∂ν) ^ 2 ≤
        ∫⁻ y, κ y * ∫⁻ t, T x (z - t • y) ^ 2 ∂ν :=
      lintegral_mono fun y => mul_le_mul' le_rfl (hJ x y)
    refine (mul_le_mul' le_rfl (h1.trans h2)).trans (le_of_eq ?_)
    rw [← lintegral_const_mul _ hm2]
    refine lintegral_congr fun y => ?_
    rw [lintegral_const_mul _ (show Measurable fun t => T x (z - t • y) ^ 2 from
      (hsl x y).pow_const 2)]
    ring
  refine (lintegral_mono hpt).trans ?_
  have hm3 : Measurable fun q : (Ω × Vec d) × ℝ => h q.1.1 * T q.1.1 (z - q.2 • q.1.2) ^ 2 :=
    (hh.comp measurable_fst.fst).mul (hTm.pow_const 2)
  have hm4 : Measurable fun p : Ω × Vec d => κ p.2 * ∫⁻ t, h p.1 * T p.1 (z - t • p.2) ^ 2 ∂ν :=
    (hκ.comp measurable_snd).mul hm3.lintegral_prod_right'
  rw [lintegral_lintegral_swap (f := fun x y => κ y * ∫⁻ t, h x * T x (z - t • y) ^ 2 ∂ν)
    hm4.aemeasurable]
  have h5 : ∀ y, ∫⁻ x, κ y * ∫⁻ t, h x * T x (z - t • y) ^ 2 ∂ν ∂μ ≤ κ y * B := by
    intro y
    have hm5 : Measurable fun q : Ω × ℝ => h q.1 * T q.1 (z - q.2 • y) ^ 2 :=
      hm3.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    have hm6 : Measurable fun x => ∫⁻ t, h x * T x (z - t • y) ^ 2 ∂ν := hm5.lintegral_prod_right'
    rw [lintegral_const_mul _ hm6, lintegral_lintegral_swap
      (f := fun x t => h x * T x (z - t • y) ^ 2) hm5.aemeasurable]
    refine mul_le_mul' le_rfl ?_
    refine (lintegral_mono (μ := ν) fun t => hB (z - t • y)).trans (le_of_eq ?_)
    rw [lintegral_const, hν1, mul_one]
  refine (lintegral_mono h5).trans (le_of_eq ?_)
  rw [lintegral_mul_const _ hκ, hκ1, one_mul]

/-- The constant of the bound of the supremum over a cell. -/
@[expose] noncomputable def supConst (d : ℕ) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ d * Fintype.card (DerivIndex d)) ^ (2 : ℝ)

theorem supConst_ne_top (d : ℕ) : supConst d ≠ ⊤ := by
  refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top ?_ ?_)
  · exact ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  · exact ENNReal.natCast_ne_top _

theorem lintegral_weight_cellSup_sq {μ : Measure Ω} [SFinite μ] {h : Ω → ℝ≥0∞}
    (hh : Measurable h) {f : Ω → Vec d → Vec d} (hf : ∀ x, ContDiff ℝ ∞ (f x))
    (hm : ∀ y, Measurable fun x => f x y) {M : ℝ≥0∞}
    (hM : ∀ (I : DerivIndex d) (y : Vec d),
      ∫⁻ x, h x * ‖coordDeriv 1 I.2 (f x) y‖ₑ ^ 2 ∂μ ≤ M) (w : Vec d) :
    ∫⁻ x, h x * cellSup (f x) w ^ 2 ∂μ ≤ supConst d * M := by
  have hQ : ∀ g : Ω → ℝ≥0∞, Measurable g → ∫⁻ x, g x ∂(μ.withDensity h) = ∫⁻ x, h x * g x ∂μ :=
    fun g hg => lintegral_withDensity_eq_lintegral_mul μ hh hg
  have hcs : Measurable fun x => cellSup (f x) w :=
    measurable_cellSup_const (fun x => (hf x).continuous) hm w
  have h1 := lintegral_iSup_cell_sq_le (Q := μ.withDensity h) (f := f) hf hm (a := w) (M := M)
    fun I y _ => by
      have hmI : Measurable fun x => ‖coordDeriv 1 I.2 (f x) y‖ₑ ^ (2 : ℝ) :=
        ((measurable_coordDeriv 1 hf hm I.2 y).enorm).pow_const _
      rw [hQ _ hmI]
      simpa only [ENNReal.rpow_two] using hM I y
  have e : ∀ x, (⨆ y ∈ cellAt w, ‖f x y‖ₑ) = cellSup (f x) w := fun x => (cellSup_eq _ _).symm
  simp only [e, ENNReal.rpow_two] at h1
  rw [hQ _ (show Measurable fun x => cellSup (f x) w ^ 2 from hcs.pow_const 2)] at h1
  simpa only [supConst, ENNReal.rpow_two] using h1

theorem enorm_sq_le_vecNormSq (v : Vec d) : ‖v‖ₑ ^ 2 ≤ ENNReal.ofReal (vecNormSq v) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := norm_le_sqrt_vecNormSq v
  have h0 : 0 ≤ vecNormSq v := vecNormSq_nonneg v
  calc ‖v‖ ^ 2 ≤ (√(vecNormSq v)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = vecNormSq v := Real.sq_sqrt h0

/-- A derivative of a mean at a length `l ≥ 1` is at most the mean with a derived kernel. -/
theorem enorm_coordDeriv_lengthMean_le {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : HasCompactSupport χ) {g : Vec d → Vec d} (hg : LocallyIntegrable g) {l : ℝ}
    (hl : 1 ≤ l) {k : ℕ} (j : Fin k → Fin d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (y : Vec d) :
    ‖coordDeriv 1 j (lengthMean χ l g) y‖ₑ ≤ ENNReal.ofReal Λ *
      ‖kernelMean (fun x => Λ⁻¹ * coordDeriv 1 j χ x) (l • (1 : Mat d)) g y‖ₑ := by
  have hl0 : 0 < l := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hL := posDef_length (d := d) hl0
  have hsm : ContDiff ℝ ∞ (kernelMean χ (l • (1 : Mat d)) g) := by
    rw [kernelMean_eq_convolution]
    have hu : IsUnit (l • (1 : Mat d)).det := isUnit_iff_ne_zero.2 hL.det_pos.ne'
    have hK : IsCompact ((fun w => (l • (1 : Mat d)) *ᵥ w) '' tsupport χ) :=
      hχs.isCompact.image (Matrix.mulVecLin (l • (1 : Mat d))).continuous_of_finiteDimensional
    have hcs : HasCompactSupport (meanKernel χ (l • (1 : Mat d))) := by
      refine HasCompactSupport.intro hK fun z hz => ?_
      have h0 : χ ((l • (1 : Mat d))⁻¹ *ᵥ z) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem => hz ⟨_, hmem, ?_⟩
        simp only [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
      simp only [meanKernel, h0, mul_zero]
    exact hcs.contDiff_convolution_left _ (contDiff_meanKernel hχ _) hg
  have h1 := KernelDerivative.coordDeriv_kernelMean hχ hχs hL.det_pos hg j y
  rw [PriceRules.coordDeriv_smul_matrix l 1 j hsm] at h1
  have h2 : kernelMean (coordDeriv 1 j χ) (l • (1 : Mat d)) g y =
      Λ • kernelMean (fun x => Λ⁻¹ * coordDeriv 1 j χ x) (l • (1 : Mat d)) g y := by
    simp only [kernelMean]
    rw [← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [smul_smul]
    congr 1
    field_simp
  have hlk : (1 : ℝ) ≤ l ^ k := one_le_pow₀ hl
  have h3 : ‖coordDeriv 1 j (kernelMean χ (l • (1 : Mat d)) g) y‖ₑ ≤
      ‖(l ^ k) • coordDeriv 1 j (kernelMean χ (l • (1 : Mat d)) g) y‖ₑ := by
    rw [enorm_smul, Real.enorm_of_nonneg (zero_le_one.trans hlk)]
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 hlk)
  refine h3.trans (le_of_eq ?_)
  rw [h1, h2, enorm_smul, Real.enorm_of_nonneg hΛ0.le]

/-- **The second moment of the suprema over a cell**, from the second moments of the means with
the kernels `∂^α ρ / Λ`. -/
theorem lintegral_weight_fieldSup_sq {μ : Measure Ω} [SFinite μ] {h : Ω → ℝ≥0∞}
    (hh : Measurable h) (hρ : IsBump ρ) (hFJ : IsFieldPair F J) {l : ℝ} (hl : 1 ≤ l) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) {B : ℝ≥0∞}
    (hB : ∀ (I : DerivIndex d) (y : Vec d), ∫⁻ x, h x * ENNReal.ofReal
      (vecNormSq (kernelMean (fun u => Λ⁻¹ * coordDeriv 1 I.2 ρ u) (l • (1 : Mat d)) (F x) y) +
        vecNormSq (kernelMean (fun u => Λ⁻¹ * coordDeriv 1 I.2 ρ u) (l • (1 : Mat d)) (J x) y))
      ∂μ ≤ B) (w : Vec d) :
    ∫⁻ x, h x * fieldSup ρ l (F x) (J x) w ^ 2 ∂μ ≤
      4 * supConst d * ENNReal.ofReal (Λ ^ 2) * B := by
  have hl0 : 0 < l := by linarith
  have hcs := hasCompactSupport_bump hρ
  have hΛ0 : 0 ≤ Λ := by linarith
  have key : ∀ G : Ω → Vec d → Vec d, (Measurable fun p : Ω × Vec d => G p.1 p.2) →
      (∀ x, LocallyIntegrable (G x)) → (∀ (I : DerivIndex d) (y : Vec d) x,
        ENNReal.ofReal (vecNormSq (kernelMean (fun u => Λ⁻¹ * coordDeriv 1 I.2 ρ u)
            (l • (1 : Mat d)) (G x) y)) ≤ ENNReal.ofReal
          (vecNormSq (kernelMean (fun u => Λ⁻¹ * coordDeriv 1 I.2 ρ u) (l • (1 : Mat d))
              (F x) y) +
            vecNormSq (kernelMean (fun u => Λ⁻¹ * coordDeriv 1 I.2 ρ u) (l • (1 : Mat d))
              (J x) y))) →
      ∫⁻ x, h x * cellSup (lengthMean ρ l (G x)) w ^ 2 ∂μ ≤
        supConst d * (ENNReal.ofReal (Λ ^ 2) * B) := by
    intro G hGm hGi hGle
    refine lintegral_weight_cellSup_sq hh (fun x => contDiff_lengthMean hρ (hGi x) hl0)
      (measurable_lengthMean hρ hGm l) (fun I y => ?_) w
    have h1 : ∀ x, h x * ‖coordDeriv 1 I.2 (lengthMean ρ l (G x)) y‖ₑ ^ 2 ≤
        ENNReal.ofReal (Λ ^ 2) * (h x * ENNReal.ofReal
          (vecNormSq (kernelMean (fun u => Λ⁻¹ * coordDeriv 1 I.2 ρ u) (l • (1 : Mat d))
              (F x) y) +
            vecNormSq (kernelMean (fun u => Λ⁻¹ * coordDeriv 1 I.2 ρ u) (l • (1 : Mat d))
              (J x) y))) := by
      intro x
      have h2 := enorm_coordDeriv_lengthMean_le hρ.contDiff hcs (hGi x) hl I.2 hΛ y
      have h3 := pow_le_pow_left' h2 2
      rw [mul_pow, ← ENNReal.ofReal_pow hΛ0] at h3
      refine (mul_le_mul' le_rfl (h3.trans (mul_le_mul' le_rfl
        ((enorm_sq_le_vecNormSq _).trans (hGle I y x))))).trans (le_of_eq ?_)
      ring
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (hB I y)
  have hF := key F hFJ.measF hFJ.intF fun I y x =>
    ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (vecNormSq_nonneg _))
  have hJ := key J hFJ.measJ hFJ.intJ fun I y x =>
    ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (vecNormSq_nonneg _))
  have hm : ∀ G : Ω → Vec d → Vec d, (Measurable fun p : Ω × Vec d => G p.1 p.2) →
      (∀ x, LocallyIntegrable (G x)) →
      Measurable fun x => h x * cellSup (lengthMean ρ l (G x)) w ^ 2 := fun G hGm hGi =>
    hh.mul (((measurable_cellSup (fun x => (contDiff_lengthMean hρ (hGi x) hl0).continuous)
      (measurable_lengthMean hρ hGm l)).comp (measurable_id.prodMk measurable_const)).pow_const 2)
  have hpt : ∀ x, h x * fieldSup ρ l (F x) (J x) w ^ 2 ≤
      2 * (h x * cellSup (lengthMean ρ l (F x)) w ^ 2 +
        h x * cellSup (lengthMean ρ l (J x)) w ^ 2) := by
    intro x
    refine (mul_le_mul' le_rfl (sq_add_le_two _ _)).trans (le_of_eq ?_)
    ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    lintegral_add_left (hm F hFJ.measF hFJ.intF)]
  refine (mul_le_mul' le_rfl (add_le_add hF hJ)).trans (le_of_eq ?_)
  ring

/-- **The second moment of the size of a band.** -/
theorem lintegral_weight_bandSup_sq {μ : Measure Ω} [SFinite μ] {h : Ω → ℝ≥0∞} (hh : Measurable h)
    (hρ : IsBump ρ) (hFJ : IsFieldPair F J) {l : ℝ} (hl : 1 ≤ l) {B : ℝ≥0∞}
    (h1 : ∀ w, ∫⁻ x, h x * fieldSup ρ l (F x) (J x) w ^ 2 ∂μ ≤ B)
    (h2 : ∀ w, ∫⁻ x, h x * fieldSup ρ (2 * l) (F x) (J x) w ^ 2 ∂μ ≤ B) (z : Vec d) :
    ∫⁻ x, h x * bandSup ρ l (F x) (J x) z ^ 2 ∂μ ≤ 16 * B := by
  have hl0 : 0 < l := by linarith
  have hl2 : 0 < 2 * l := by linarith
  have hsh : ∀ {a b : ℝ}, 0 < a → 0 < b →
      (∀ w, ∫⁻ x, h x * fieldSup ρ a (F x) (J x) w ^ 2 ∂μ ≤ B) →
      ∫⁻ x, h x * shiftSup ρ a b (F x) (J x) z ^ 2 ∂μ ≤ B := fun ha hb hB =>
    lintegral_weight_average_sq hh (measurable_fieldSup hρ hFJ ha)
      (contDiff_meanKernel hρ.contDiff _).continuous.measurable.ennreal_ofReal
      (lintegral_meanKernel_length hρ hb) hB z
  have hfm : ∀ {a : ℝ}, 0 < a → Measurable fun x => h x * fieldSup ρ a (F x) (J x) z ^ 2 :=
    fun ha => hh.mul
      ((measurable_fieldSup_comp hρ hFJ ha measurable_id measurable_const).pow_const 2)
  have hsm : ∀ {a : ℝ}, 0 < a → ∀ b,
      Measurable fun x => h x * shiftSup ρ a b (F x) (J x) z ^ 2 :=
    fun ha b => hh.mul ((measurable_shiftSup hρ hFJ ha b z).pow_const 2)
  have hpt : ∀ x, h x * bandSup ρ l (F x) (J x) z ^ 2 ≤
      4 * (h x * fieldSup ρ l (F x) (J x) z ^ 2 + h x * fieldSup ρ (2 * l) (F x) (J x) z ^ 2 +
        h x * shiftSup ρ l (2 * l) (F x) (J x) z ^ 2 +
        h x * shiftSup ρ (2 * l) l (F x) (J x) z ^ 2) := by
    intro x
    have h4 : ∀ a b c e : ℝ≥0∞, (a + b + c + e) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) := by
      intro a b c e
      rw [add_assoc (a + b)]
      refine (sq_add_le_two _ _).trans ?_
      refine (mul_le_mul' le_rfl
        (add_le_add (sq_add_le_two a b) (sq_add_le_two c e))).trans (le_of_eq ?_)
      ring
    refine (mul_le_mul' le_rfl (h4 _ _ _ _)).trans (le_of_eq ?_)
    ring
  refine (lintegral_mono hpt).trans ?_
  have m1 := hfm hl0
  have m2 := hfm hl2
  have m3 := hsm hl0 (2 * l)
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    lintegral_add_left (show Measurable (fun x => h x * fieldSup ρ l (F x) (J x) z ^ 2 +
      h x * fieldSup ρ (2 * l) (F x) (J x) z ^ 2 +
      h x * shiftSup ρ l (2 * l) (F x) (J x) z ^ 2) from (m1.add m2).add m3),
    lintegral_add_left (show Measurable (fun x => h x * fieldSup ρ l (F x) (J x) z ^ 2 +
      h x * fieldSup ρ (2 * l) (F x) (J x) z ^ 2) from m1.add m2),
    lintegral_add_left m1]
  refine (mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add (h1 z) (h2 z))
    (hsh hl0 hl2 h1)) (hsh hl2 hl0 h2))).trans (le_of_eq ?_)
  ring

end Random

end HDHC.X4
