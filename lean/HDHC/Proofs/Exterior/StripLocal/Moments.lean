module

public import HDHC.Proofs.Compact.DifferenceCost.Core
public import HDHC.Proofs.Compact.DifferenceCost.Levels
public import HDHC.Proofs.Compact.ErrorResidual
public import HDHC.Proofs.Compact.KernelDerivative
public import HDHC.Proofs.Compact.ListGeometry
public import HDHC.Proofs.Exterior.FaceLoads.Form
public import HDHC.Proofs.Exterior.TrialPrices

/-!
# Moments for the residual voltage of a strip

Helper of `StripLocal.Stmt`. The norm that bounds the price of the residual voltage and of the face
error, its moments by those of the derivatives of `(PF, PJ)`, the derivatives of a mean as sums of
means with other kernels, and the second moments of such means from `LastFields`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X7

open TrialLoad HDHC.MeanPotential

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {V : CellEnv d S}

theorem lqNorm_one (X : Sample d S → ℝ≥0∞) : lqNorm 1 X V.law = ∫⁻ x, X x ∂V.law := by
  simp [lqNorm]

theorem lqNorm_add_le' {q : ℝ} (hq : 1 ≤ q) {X Y : Sample d S → ℝ≥0∞} (hX : Measurable X)
    (hY : Measurable Y) :
    lqNorm q (fun x => X x + Y x) V.law ≤ lqNorm q X V.law + lqNorm q Y V.law :=
  ENNReal.lintegral_Lp_add_le hX.aemeasurable hY.aemeasurable hq

/-! ## The norm of the residual voltage and of the face error -/

/-- The norm that bounds the price of the residual voltage and of the face error of a cell. -/
noncomputable def stripG (w D : ℝ) (f g : Vec d → Vec d) (z : Fin d → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (resLip 1 1 w D f z ^ 2) + ENNReal.ofReal (resLip 1 1 w 0 g z ^ 2)

theorem measurable_resLip {f : Sample d S → Vec d → Vec d} (hf : ∀ x, ContDiff ℝ ∞ (f x))
    (hm : ∀ y, Measurable fun x => f x y) {D : Sample d S → ℝ} (hD : Measurable D) (w : ℝ)
    (z : Fin d → ℤ) : Measurable fun x => resLip 1 1 w (D x) (f x) z := by
  have h1 := (measurable_cellSup hf hm z).ennreal_toReal
  have h2 : Measurable fun x => cellLip (f x) z := by
    unfold cellLip
    refine (Finset.measurable_fun_sum _ fun i _ => ?_).const_mul _
    exact (measurable_cellSup (fun x => contDiff_partial (hf x) i)
      (fun y => measurable_partial hf hm y i) z).ennreal_toReal
  unfold resLip
  exact ((((_root_.continuous_abs.measurable.comp hD).div_const _).add
    ((h1.const_mul _).div_const _)).add h2).const_mul _

theorem measurable_stripG {f g : Sample d S → Vec d → Vec d} (hf : ∀ x, ContDiff ℝ ∞ (f x))
    (hfm : ∀ y, Measurable fun x => f x y) (hg : ∀ x, ContDiff ℝ ∞ (g x))
    (hgm : ∀ y, Measurable fun x => g x y) {D : Sample d S → ℝ} (hD : Measurable D) (w : ℝ)
    (z : Fin d → ℤ) : Measurable fun x => stripG w (D x) (f x) (g x) z :=
  ((measurable_resLip hf hfm hD w z).pow_const 2).ennreal_ofReal.add
    ((measurable_resLip hg hgm measurable_const w z).pow_const 2).ennreal_ofReal

/-- The bounds of the derivatives of order at most `d + 1`; the field itself may be larger by
`w²`. -/
def HasDerivMoments (V : CellEnv d S) (q w : ℝ) (B : ℝ≥0∞) (f : Sample d S → Vec d → Vec d) :
    Prop :=
  ∀ k ≤ d + 1, ∀ (J : Fin k → Fin d) (y : Vec d),
    lqNorm q (fun x => ENNReal.ofReal (vecNormSq (coordDeriv 1 J (f x) y))) V.law ≤
      (if k = 0 then ENNReal.ofReal (w ^ 2) else 1) * B

theorem lqNorm_resLip_of_moments [SFinite V.law] {q w : ℝ} (hq : 1 ≤ q) (hw : 1 ≤ w) {B : ℝ≥0∞}
    {f : Sample d S → Vec d → Vec d} (hf : ∀ x, ContDiff ℝ ∞ (f x))
    (hm : ∀ y, Measurable fun x => f x y) (hB : HasDerivMoments V q w B f)
    {D : Sample d S → ℝ} (hD : Measurable D)
    (hDB : ENNReal.ofReal ((w ^ 2 * w ^ 2)⁻¹) *
      lqNorm q (fun x => ENNReal.ofReal (D x ^ 2)) V.law ≤ B) (z : Fin d → ℤ) :
    lqNorm q (fun x => ENNReal.ofReal (resLip 1 1 w (D x) (f x) z ^ 2)) V.law ≤
      ENNReal.ofReal (3 * (1 + d ^ 2 * sobConst d + d ^ 4 * sobConst d)) * B := by
  have hw0 : 0 < w := by linarith
  have hw2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (w ^ 2) := by
    rw [ENNReal.one_le_ofReal]
    exact one_le_pow₀ hw
  have h1 : lqNorm q (fun x => cellSup (f x) z ^ 2) V.law ≤
      ENNReal.ofReal (sobConst d) * (ENNReal.ofReal (w ^ 2) * B) := by
    rw [ofReal_sobConst]
    refine lqNorm_cellSup_sq_le hq hf hm (fun I y => ?_) z
    refine (hB I.1 (by have := I.1.2; omega) I.2 y).trans (mul_le_mul_left ?_ B)
    split
    · exact le_rfl
    · exact hw2
  have h2 : ∀ i, lqNorm q (fun x => cellSup (fun y => fderiv ℝ (f x) y (Pi.single i 1)) z ^ 2)
      V.law ≤ ENNReal.ofReal (sobConst d) * B := by
    intro i
    rw [ofReal_sobConst]
    refine lqNorm_cellSup_sq_le hq (fun x => contDiff_partial (hf x) i)
      (fun y => measurable_partial hf hm y i) (fun I y => ?_) z
    have e : (fun x => ENNReal.ofReal (vecNormSq (coordDeriv 1 I.2
        (fun y => fderiv ℝ (f x) y (Pi.single i 1)) y))) =
        fun x => ENNReal.ofReal (vecNormSq (coordDeriv 1
          (Fin.snoc I.2 i : Fin (I.1 + 1) → Fin d) (f x) y)) := by
      funext x
      rw [coordDeriv_partial (hf x)]
    rw [e]
    refine (hB (I.1 + 1) (by have := I.1.2; omega) _ y).trans_eq ?_
    rw [ite_eq_right (Nat.succ_ne_zero _), one_mul]
  have h3 : ENNReal.ofReal (w ^ 2)⁻¹ * lqNorm q (fun x => cellSup (f x) z ^ 2) V.law ≤
      ENNReal.ofReal (sobConst d) * B := by
    refine (mul_le_mul_right h1 _).trans_eq ?_
    have e : ENNReal.ofReal (w ^ 2)⁻¹ * ENNReal.ofReal (w ^ 2) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
    calc _ = ENNReal.ofReal (sobConst d) *
          (ENNReal.ofReal (w ^ 2)⁻¹ * ENNReal.ofReal (w ^ 2)) * B := by ring
      _ = _ := by rw [e, mul_one]
  have h := lqNorm_resLip_le (c := 1) (Θ := 1) hq hw0 (sobConst_nonneg d) hD hf hm z hDB h3 h2
  refine h.trans_eq ?_
  have hs := sobConst_nonneg d
  rw [mul_one, one_pow, mul_one, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]

/-- The constant of `lqNorm_stripG_le`. -/
noncomputable def gConst (d : ℕ) : ℝ := 6 * (1 + d ^ 2 * sobConst d + d ^ 4 * sobConst d)

theorem gConst_nonneg (d : ℕ) : 0 ≤ gConst d := by
  have := sobConst_nonneg d
  unfold gConst
  positivity

theorem lqNorm_stripG_le [SFinite V.law] {q w : ℝ} (hq : 1 ≤ q) (hw : 1 ≤ w) {B : ℝ≥0∞}
    {f g : Sample d S → Vec d → Vec d} (hf : ∀ x, ContDiff ℝ ∞ (f x))
    (hfm : ∀ y, Measurable fun x => f x y) (hg : ∀ x, ContDiff ℝ ∞ (g x))
    (hgm : ∀ y, Measurable fun x => g x y) (hfB : HasDerivMoments V q w B f)
    (hgB : HasDerivMoments V q w B g) {D : Sample d S → ℝ} (hD : Measurable D)
    (hDB : ENNReal.ofReal ((w ^ 2 * w ^ 2)⁻¹) *
      lqNorm q (fun x => ENNReal.ofReal (D x ^ 2)) V.law ≤ B) (z : Fin d → ℤ) :
    lqNorm q (fun x => stripG w (D x) (f x) (g x) z) V.law ≤ ENNReal.ofReal (gConst d) * B := by
  have hq0 : 0 < q := by linarith
  have h0 : ENNReal.ofReal ((w ^ 2 * w ^ 2)⁻¹) *
      lqNorm q (fun _ : Sample d S => ENNReal.ofReal ((0 : ℝ) ^ 2)) V.law ≤ B := by
    have e : lqNorm q (fun _ : Sample d S => ENNReal.ofReal ((0 : ℝ) ^ 2)) V.law = 0 := by
      simp [lqNorm, ENNReal.zero_rpow_of_pos hq0, hq0]
    rw [e, mul_zero]
    exact zero_le
  have h1 := lqNorm_resLip_of_moments hq hw hf hfm hfB hD hDB z
  have h2 := lqNorm_resLip_of_moments hq hw hg hgm hgB measurable_const h0 z
  refine (lqNorm_add_le' hq ((measurable_resLip hf hfm hD w z).pow_const 2).ennreal_ofReal
    ((measurable_resLip hg hgm measurable_const w z).pow_const 2).ennreal_ofReal).trans ?_
  refine (add_le_add h1 h2).trans_eq ?_
  have hs := sobConst_nonneg d
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  unfold gConst
  ring

/-! ## Derivatives of means -/

/-- A derivative of a mean is a combination of means with the normalized derivatives of the
kernel. -/
theorem coordDeriv_eq_sum_kernels (hd : 1 ≤ d) {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d}
    (hL : L.PosDef) {g : Vec d → Vec d} (hg : LocallyIntegrable g) (M : Mat d) {k : ℕ}
    (J : Fin k → Fin d) (y : Vec d) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    coordDeriv M J (kernelMean χ L g) y =
      ∑ l : Fin k → Fin d, ((∏ i, (L⁻¹ * M) (l i) (J i)) * Λ) •
        kernelMean (fun v => Λ⁻¹ * coordDeriv 1 l χ v) L g y := by
  rw [DiffCost.coordDeriv_kernelMean_eq_sum KernelDerivative.proof hd hχ hL hg]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : kernelMean (fun v => Λ⁻¹ * coordDeriv 1 l χ v) L g y =
      Λ⁻¹ • kernelMean (coordDeriv 1 l χ) L g y := by
    simp only [kernelMean]
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [smul_smul]
    ring_nf
  rw [e, smul_smul, mul_assoc, mul_inv_cancel₀ hΛ, mul_one]

theorem abs_coeff_le {k : ℕ} (A : Mat d) {a Λ : ℝ} (ha : opNorm A ≤ a) (hΛ : 0 ≤ Λ)
    (l J : Fin k → Fin d) : |(∏ i, A (l i) (J i)) * Λ| ≤ a ^ k * Λ := by
  rw [abs_mul, abs_of_nonneg hΛ, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_right ?_ hΛ
  refine (Finset.prod_le_prod₀ (g := fun _ => a) (fun _ _ => abs_nonneg _) fun i _ =>
    (LocalMin.abs_entry_le_opNorm A _ _).trans ha).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem vecNormSq_sum_smul_le {ι : Type*} (t : Finset ι) (c : ι → ℝ) (v : ι → Vec d) {a : ℝ}
    (ha : ∀ i ∈ t, |c i| ≤ a) :
    vecNormSq (∑ i ∈ t, c i • v i) ≤ t.card * a ^ 2 * ∑ i ∈ t, vecNormSq (v i) := by
  have h1 : ∀ j : Fin d, (∑ i ∈ t, c i • v i) j * (∑ i ∈ t, c i • v i) j ≤
      t.card * ∑ i ∈ t, a ^ 2 * (v i j * v i j) := by
    intro j
    rw [Finset.sum_apply, ← sq]
    refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i hi => ?_) (Nat.cast_nonneg _))
    rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← sq]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha i hi) 2
  simp only [vecNormSq, vecDot]
  refine (Finset.sum_le_sum fun j _ => h1 j).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

/-- A nonnegative symmetric form of a combination. -/
theorem form_sum_smul_le {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsym : ∀ u v, B u v = B v u) (hpos : ∀ v, 0 ≤ B v v)
    (t : Finset ι) (c : ι → ℝ) (v : ι → E) {a : ℝ} (ha : ∀ i ∈ t, |c i| ≤ a) :
    B (∑ i ∈ t, c i • v i) (∑ i ∈ t, c i • v i) ≤ t.card * a ^ 2 * ∑ i ∈ t, B (v i) (v i) := by
  have h1 : ∀ u w : E, 2 * B u w ≤ B u u + B w w := by
    intro u w
    have h := hpos (u - w)
    simp only [map_sub, LinearMap.sub_apply] at h
    rw [hsym w u] at h
    linarith
  have h2 : B (∑ i ∈ t, c i • v i) (∑ i ∈ t, c i • v i) ≤
      t.card * ∑ i ∈ t, B (c i • v i) (c i • v i) := by
    have e : B (∑ i ∈ t, c i • v i) (∑ i ∈ t, c i • v i) =
        ∑ i ∈ t, ∑ j ∈ t, B (c i • v i) (c j • v j) := by
      rw [map_sum B, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => map_sum _ _ _
    have h3 : 2 * ∑ i ∈ t, ∑ j ∈ t, B (c i • v i) (c j • v j) ≤
        2 * (t.card * ∑ i ∈ t, B (c i • v i) (c i • v i)) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum (g := fun i => ∑ j ∈ t,
        (B (c i • v i) (c i • v i) + B (c j • v j) (c j • v j))) fun i _ => ?_).trans_eq ?_
      · rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => h1 _ _
      · simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
    rw [e]
    linarith
  refine h2.trans ?_
  rw [mul_assoc, Finset.mul_sum t _ (a ^ 2)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (Nat.cast_nonneg _)
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
  refine mul_le_mul_of_nonneg_right ?_ (hpos _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (ha i hi) 2

/-! ## The support of the mean kernel -/

theorem support_meanKernel {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef) (z : Vec d)
    (hz : meanKernel χ L z ≠ 0) : √(vecNormSq ((1 : Mat d)⁻¹ *ᵥ z)) ≤ opNorm L := by
  have h1 : χ (L⁻¹ *ᵥ z) ≠ 0 := right_ne_zero_of_mul hz
  obtain ⟨w, hw, e⟩ := hχ.support (subset_tsupport _ h1)
  rw [zero_add, one_mulVec] at e
  have hu : IsUnit L.det := isUnit_iff_ne_zero.2 hL.det_pos.ne'
  have ez : z = L *ᵥ w := by
    rw [← e, mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]
  have h2 : CompactK2.eLen w ≤ 1 := by
    have h3 : CompactK2.eLen w ^ 2 ≤ 1 := by
      rw [← CompactK2.vecNormSq_eq_eLen_sq]
      exact hw.le
    nlinarith [CompactK2.eLen_nonneg w]
  rw [inv_one, one_mulVec, CompactK2.vecNormSq_eq_eLen_sq,
    Real.sqrt_sq (CompactK2.eLen_nonneg _), ez]
  exact (eLen_mulVec_le L w).trans (mul_le_of_le_one_right (opNorm_nonneg _) h2)

/-! ## Second moments of the last fields -/

/-- The three bounds of `LastFields` give the second moments of the two fields. -/
theorem lintegral_fields_le {W : Level d n S} {K κ A : ℝ} (hK : 1 < K) (hW : 0 < W.U)
    (hL : DiffCost.LevelBounds K κ W) {f j : Sample d S → Vec d}
    (hf : Measurable f) (hj : Measurable j) (hA : 0 ≤ A)
    (h1 : meanNormSq V (fun x => W.A *ᵥ f x) ≤ ENNReal.ofReal A)
    (h2 : meanNormSq V (fun x => W.A⁻¹ *ᵥ (j x - W.Km *ᵥ f x)) ≤ ENNReal.ofReal (A / W.U)) :
    ∫⁻ x, ENNReal.ofReal (vecNormSq (f x)) ∂V.law ≤ ENNReal.ofReal ((2 * K) ^ κ * A) ∧
      ∫⁻ x, ENNReal.ofReal (vecNormSq (j x)) ∂V.law ≤
        ENNReal.ofReal (4 * (2 * K) ^ κ * A) := by
  have h2K : 0 < 2 * K := by linarith
  set c : ℝ := (2 * K) ^ κ with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos h2K _
  have hm1 : Measurable fun x => ENNReal.ofReal (vecNormSq (W.A *ᵥ f x)) := by
    have h : Continuous fun v : Vec d => vecNormSq (W.A *ᵥ v) := by
      unfold vecNormSq vecDot
      fun_prop
    exact (h.measurable.comp hf).ennreal_ofReal
  have hm2 : Measurable fun x =>
      ENNReal.ofReal (vecNormSq (W.A⁻¹ *ᵥ (j x - W.Km *ᵥ f x))) := by
    have h : Continuous fun v : Vec d × Vec d =>
        vecNormSq (W.A⁻¹ *ᵥ (v.2 - W.Km *ᵥ v.1)) := by
      unfold vecNormSq vecDot
      fun_prop
    exact (h.measurable.comp (hf.prodMk hj)).ennreal_ofReal
  have hlow : ∀ v : Vec d, vecNormSq v ≤ c * vecNormSq (W.A *ᵥ v) := by
    intro v
    have h := hL.low v
    rwa [Real.rpow_neg h2K.le, inv_mul_le_iff₀ hc0] at h
  constructor
  · refine (lintegral_mono (g := fun x => ENNReal.ofReal c *
      ENNReal.ofReal (vecNormSq (W.A *ᵥ f x))) fun x => ?_).trans ?_
    · dsimp only
      rw [← ENNReal.ofReal_mul hc0.le]
      exact ENNReal.ofReal_le_ofReal (hlow _)
    rw [lintegral_const_mul _ hm1, ENNReal.ofReal_mul hc0.le]
    exact mul_le_mul_right h1 _
  · have hpt : ∀ x, vecNormSq (j x) ≤
        2 * c * W.U * vecNormSq (W.A⁻¹ *ᵥ (j x - W.Km *ᵥ f x)) +
          2 * c * vecNormSq (W.A *ᵥ f x) := by
      intro x
      set u := j x - W.Km *ᵥ f x with hu
      have e : j x = u + W.Km *ᵥ f x := by rw [hu]; abel
      have h3 : vecNormSq (u + W.Km *ᵥ f x) ≤
          2 * vecNormSq u + 2 * vecNormSq (W.Km *ᵥ f x) := by
        simp only [vecNormSq, vecDot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        nlinarith only [sq_nonneg (u i - (W.Km *ᵥ f x) i)]
      have h4 : vecNormSq u ≤ c * W.U * vecNormSq (W.A⁻¹ *ᵥ u) := by
        have h := hL.up (W.A⁻¹ *ᵥ u)
        rwa [mulVec_mulVec, Matrix.mul_nonsing_inv _ hL.isUnit_det, one_mulVec] at h
      have h5 := hL.drift (f x)
      rw [e]
      refine h3.trans ?_
      nlinarith only [h4, h5]
    have hc1 : 0 ≤ 2 * c * W.U := by positivity
    have hc2 : 0 ≤ 2 * c := by positivity
    refine (lintegral_mono (g := fun x => ENNReal.ofReal (2 * c * W.U) *
        ENNReal.ofReal (vecNormSq (W.A⁻¹ *ᵥ (j x - W.Km *ᵥ f x))) +
      ENNReal.ofReal (2 * c) * ENNReal.ofReal (vecNormSq (W.A *ᵥ f x))) fun x => ?_).trans ?_
    · dsimp only
      rw [← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc2, ← ENNReal.ofReal_add
        (mul_nonneg hc1 (vecNormSq_nonneg _)) (mul_nonneg hc2 (vecNormSq_nonneg _))]
      exact ENNReal.ofReal_le_ofReal (hpt x)
    rw [lintegral_add_left (hm2.const_mul _), lintegral_const_mul _ hm2,
      lintegral_const_mul _ hm1]
    refine (add_le_add (mul_le_mul_right h2 _) (mul_le_mul_right h1 _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc2, ← ENNReal.ofReal_add
      (mul_nonneg hc1 (div_nonneg hA hW.le)) (mul_nonneg hc2 hA)]
    congr 1
    field_simp
    ring

end HDHC.X7
