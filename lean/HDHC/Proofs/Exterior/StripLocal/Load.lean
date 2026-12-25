module

public import HDHC.Proofs.Compact.LastLoad
public import HDHC.Proofs.Compact.MeanFields
public import HDHC.Proofs.Compact.RadiusCovering.Norms
public import HDHC.Proofs.Exterior.FaceLoads.Form
public import HDHC.Proofs.Exterior.FaceLoads.Ramp
public import HDHC.Proofs.Exterior.StripLocal.Moments

/-!
# The flat load of a strip

Helper of `StripLocal.Stmt`. The load is `b'(x) = -ξ(x) (PF, PJ)(x)`. The derivatives of `ξ` in the
coordinates of a lower level, and the price of a derivative of `b'` by the prices of the means of
the two fields with other kernels, or by the norms of their derivatives.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X7

open TrialLoad HDHC.MeanPotential

variable {d n : ℕ}

/-! ## The multiplier -/

/-- The constant of the derivatives of `ξ` in the coordinates of a matrix `|L| ≤ w`. -/
noncomputable def stripBound (d h : ℕ) (M : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (h + 1), (d : ℝ) ^ i * |M i| * (1 + √d) ^ i

theorem stripBound_nonneg (d h : ℕ) (M : ℕ → ℝ) : 0 ≤ stripBound d h M :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem norm_iteratedFDeriv_strip_le {z₀ : Fin d → ℤ} {L : ℕ} {w : ℝ} {M : ℕ → ℝ} {ξ : Vec d → ℝ}
    (hξ : IsStrip z₀ L w M ξ) (hw : 0 < w) (A : Mat d) (hA : opNorm A ≤ w) (y : Vec d) {h i : ℕ}
    (hi : i ≤ h) : ‖iteratedFDeriv ℝ i (fun v => ξ (y + A *ᵥ v)) 0‖ ≤ stripBound d h M := by
  set g : Vec d → ℝ := fun v => ξ (y + w • v) with hg
  set T : Vec d →L[ℝ] Vec d := w⁻¹ • LinearMap.toContinuousLinearMap (Matrix.mulVecLin A) with hT
  have hgs : ContDiff ℝ ∞ g :=
    hξ.contDiff.comp (contDiff_const.add (contDiff_const_smul w))
  have e : (fun v => ξ (y + A *ᵥ v)) = g ∘ T := by
    funext v
    have h1 : w • T v = A *ᵥ v := by
      change w • (w⁻¹ • (A *ᵥ v)) = A *ᵥ v
      rw [smul_inv_smul₀ hw.ne']
    simp only [Function.comp_apply, hg, h1]
  have hTn : ‖T‖ ≤ 1 + √d := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h1 : ‖A *ᵥ v‖ ≤ w * (√d * ‖v‖) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      have h2 : CompactK2.eLen v ≤ √d * ‖v‖ := by
        have h3 : CompactK2.eLen v ^ 2 ≤ (√d * ‖v‖) ^ 2 := by
          rw [← CompactK2.vecNormSq_eq_eLen_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          refine HDHC.vecNormSq_le_of_abs_le fun i => ?_
          exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm v i)
        exact (sq_le_sq₀ (CompactK2.eLen_nonneg _) (by positivity)).1 h3
      rw [Real.norm_eq_abs]
      exact (CompactK2.abs_apply_le_eLen _ _).trans ((eLen_mulVec_le A v).trans
        (mul_le_mul hA h2 (CompactK2.eLen_nonneg _) hw.le))
    change ‖w⁻¹ • (A *ᵥ v)‖ ≤ _
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hw.le]
    refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hw.le)).trans ?_
    rw [inv_mul_cancel_left₀ hw.ne']
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hgn : ‖iteratedFDeriv ℝ i g 0‖ ≤ (d : ℝ) ^ i * |M i| := by
    refine (CompactK5.norm_multilinear_le_sum _).trans ?_
    have h1 : ∀ J : Fin i → Fin d,
        ‖iteratedFDeriv ℝ i g 0 (fun l => Pi.single (J l) 1)‖ ≤ |M i| := by
      intro J
      have h2 : coordDeriv (w • 1) J ξ y = iteratedFDeriv ℝ i g 0 (fun l => Pi.single (J l) 1) := by
        unfold coordDeriv
        have h3 : (fun v => ξ (y + (w • (1 : Mat d)) *ᵥ v)) = g := by
          funext v
          rw [smul_mulVec, one_mulVec]
        rw [h3]
      rw [← h2, Real.norm_eq_abs]
      exact (hξ.deriv_le i J y).trans (le_abs_self _)
    refine (Finset.sum_le_sum fun J _ => h1 J).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
  have h1 : ‖iteratedFDeriv ℝ i (g ∘ T) 0‖ ≤ (d : ℝ) ^ i * |M i| * (1 + √d) ^ i := by
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right T hgs 0 (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_zero]
    exact mul_le_mul hgn (pow_le_pow_left₀ (norm_nonneg _) hTn i) (by positivity) (by positivity)
  rw [e]
  exact h1.trans (Finset.single_le_sum
    (f := fun i => (d : ℝ) ^ i * |M i| * (1 + √d) ^ i) (fun _ _ => by positivity)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))

/-! ## Derivatives of the load -/

theorem coordDeriv_clm_comp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : E →L[ℝ] G) {f : Vec d → E} (hf : ContDiff ℝ ∞ f)
    (A : Mat d) {k : ℕ} (J : Fin k → Fin d) (y : Vec d) :
    coordDeriv A J (fun v => T (f v)) y = T (coordDeriv A J f y) := by
  have h : ContDiff ℝ ∞ fun w => f (y + A *ᵥ w) :=
    hf.comp (contDiff_const.add
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).contDiff)
  unfold coordDeriv
  change iteratedFDeriv ℝ k (T ∘ fun w => f (y + A *ᵥ w)) 0 _ = _
  rw [T.iteratedFDeriv_comp_left h.contDiffAt (by exact_mod_cast le_top)]
  rfl

theorem coordDeriv_prod {f g : Vec d → Vec d} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (A : Mat d) {k : ℕ} (J : Fin k → Fin d) (y : Vec d) :
    coordDeriv A J (fun v => (f v, g v)) y = (coordDeriv A J f y, coordDeriv A J g y) := by
  refine Prod.ext ?_ ?_
  · exact (coordDeriv_clm_comp (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)) (hf.prodMk hg)
      A J y).symm
  · exact (coordDeriv_clm_comp (ContinuousLinearMap.snd ℝ (Vec d) (Vec d)) (hf.prodMk hg)
      A J y).symm

/-! ## The price of a derivative of the load -/

variable {S : Type} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ} {F : Level d n S}

omit [MeasurableSpace S] in
theorem form_eq_levelForm (v : BlockVec d) : F.form v = X3.levelForm F.T F.Km F.U v v := rfl

theorem form_nonneg' (hF : IsLevel V c F) (v : BlockVec d) :
    0 ≤ X3.levelForm F.T F.Km F.U v v := Level.form_nonneg hF v

/-- Leibniz's rule for `-ξ (f, g)` in the form of the level. -/
theorem form_load_le (hF : IsLevel V c F) {h k : ℕ} (hk : k ≤ h) {z₀ : Fin d → ℤ} {L : ℕ} {w : ℝ}
    {M : ℕ → ℝ} {ξ : Vec d → ℝ} (hξ : IsStrip z₀ L w M ξ) (hw : 0 < w) (A : Mat d)
    (hA : opNorm A ≤ w) {f g : Vec d → Vec d} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (J : Fin k → Fin d) (y : Vec d) :
    F.form (coordDeriv A J (fun v => (-1 : ℝ) • (ξ v • (f v, g v))) y) ≤
      (2 ^ h * stripBound d h M) ^ 2 * (X3.lists d h).card *
        ∑ p ∈ X3.lists d h, F.form (coordDeriv A p.2 f y, coordDeriv A p.2 g y) := by
  have e : (fun v => (-1 : ℝ) • (ξ v • (f v, g v))) = fun v => (-ξ v) • (f v, g v) := by
    funext v
    rw [smul_smul, neg_one_mul]
  have h1 := X3.form_coordDeriv_smul_le (X3.levelForm F.T F.Km F.U)
    (X3.levelForm_symm hF.isMeanMatrix.posDef F.Km F.U) (form_nonneg' hF) (h := h) (k := k) hk
    (ζ := fun v => -ξ v) hξ.contDiff.neg (f := fun v => (f v, g v))
    ((hf.prodMk hg).of_le (by exact_mod_cast le_top)) A J y (Cζ := stripBound d h M)
    (fun i hi => by
      have e1 : (fun w => -ξ (y + A *ᵥ w)) = -(fun w => ξ (y + A *ᵥ w)) := rfl
      rw [e1, iteratedFDeriv_neg_apply, norm_neg]
      exact norm_iteratedFDeriv_strip_le hξ hw A hA y hi)
  rw [e, form_eq_levelForm]
  refine h1.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coordDeriv_prod hf hg]
  rfl

/-- The constant of `lintegral_form_load_le`. -/
noncomputable def loadConst (d h : ℕ) (M : ℕ → ℝ) (Λ : ℝ) : ℝ :=
  (2 ^ h * stripBound d h M) ^ 2 * (X3.lists d h).card ^ 2 * ((d : ℝ) ^ h) ^ 2 * Λ ^ 2

theorem loadConst_nonneg (d h : ℕ) (M : ℕ → ℝ) (Λ : ℝ) : 0 ≤ loadConst d h M Λ := by
  unfold loadConst
  positivity

/-- The mean price of a derivative of the load, by the mean prices of the means of the two fields
with the normalized derivatives of the kernel. -/
theorem lintegral_form_load_le (hF : IsLevel V c F) (hd : 1 ≤ d) {χ : Vec d → ℝ} (hχ : IsBump χ)
    {L : Mat d} (hL : L.PosDef) {h k : ℕ} (hk : k ≤ h) {z₀ : Fin d → ℤ} {l : ℕ} {w : ℝ}
    {M : ℕ → ℝ} {ξ : Vec d → ℝ} (hξ : IsStrip z₀ l w M ξ) (hw : 0 < w) (A : Mat d)
    (hA : opNorm A ≤ w) {a Λ : ℝ} (ha : 1 ≤ a) (haL : opNorm (L⁻¹ * A) ≤ a) (hΛ : 0 < Λ)
    {f g : Sample d S → Vec d → Vec d} (hf : ∀ x, LocallyIntegrable (f x))
    (hg : ∀ x, LocallyIntegrable (g x)) (hfm : Measurable (Function.uncurry f))
    (hgm : Measurable (Function.uncurry g)) (J : Fin k → Fin d) (y : Vec d) {Y : ℝ}
    (h3 : ∀ i ≤ h, ∀ l' : Fin i → Fin d,
      let ψ := fun v => Λ⁻¹ * coordDeriv 1 l' χ v
      ∫⁻ x, ENNReal.ofReal (F.form (kernelMean ψ L (f x) y, kernelMean ψ L (g x) y)) ∂V.law ≤
        ENNReal.ofReal Y) :
    ∫⁻ x, ENNReal.ofReal (F.form (coordDeriv A J
        (fun v => (-1 : ℝ) • (ξ v • (kernelMean χ L (f x) v, kernelMean χ L (g x) v))) y)) ∂V.law ≤
      ENNReal.ofReal (loadConst d h M Λ * a ^ (2 * h) * Y) := by
  set ψ : (i : ℕ) → (Fin i → Fin d) → Vec d → ℝ :=
    fun i l' v => Λ⁻¹ * coordDeriv 1 l' χ v with hψ
  set φ : (p : Σ i : ℕ, Fin i → Fin d) → (Fin p.1 → Fin d) → Sample d S → ℝ :=
    fun p l' x => F.form (kernelMean (ψ p.1 l') L (f x) y, kernelMean (ψ p.1 l') L (g x) y) with hφ
  set K₁ : ℝ := (2 ^ h * stripBound d h M) ^ 2 * (X3.lists d h).card * (d : ℝ) ^ h *
    (a ^ h * Λ) ^ 2 with hK₁
  have hK0 : 0 ≤ K₁ := by positivity
  have hφ0 : ∀ p l' x, 0 ≤ φ p l' x := fun p l' x => Level.form_nonneg hF _
  have hψm : ∀ i (l' : Fin i → Fin d), Measurable (ψ i l') := fun i l' =>
    ((contDiff_coordDeriv 1 l' hχ.contDiff).continuous.const_mul _).measurable
  have hφm : ∀ p l', Measurable (φ p l') := by
    intro p l'
    have h1 := (measurable_kernelMean (hψm p.1 l') L hfm).of_uncurry_right (y := y)
    have h2 := (measurable_kernelMean (hψm p.1 l') L hgm).of_uncurry_right (y := y)
    have hc : Continuous fun v : Vec d × Vec d => F.form v := by
      unfold Level.form meanForm
      exact ((continuous_fst.dotProduct (continuous_const.matrix_mulVec continuous_fst)).add
        (Continuous.dotProduct (continuous_snd.sub (continuous_const.matrix_mulVec continuous_fst))
          (continuous_const.matrix_mulVec (continuous_snd.sub
            (continuous_const.matrix_mulVec continuous_fst))))).div_const _
    exact hc.measurable.comp (h1.prodMk h2)
  have hpt : ∀ x, F.form (coordDeriv A J
      (fun v => (-1 : ℝ) • (ξ v • (kernelMean χ L (f x) v, kernelMean χ L (g x) v))) y) ≤
      K₁ * ∑ p ∈ X3.lists d h, ∑ l' : Fin p.1 → Fin d, φ p l' x := by
    intro x
    have hFs : ContDiff ℝ ∞ (kernelMean χ L (f x)) := contDiff_kernelMean hχ hL (hf x)
    have hGs : ContDiff ℝ ∞ (kernelMean χ L (g x)) := contDiff_kernelMean hχ hL (hg x)
    refine (form_load_le hF hk hξ hw A hA hFs hGs J y).trans ?_
    have hp : ∀ p ∈ X3.lists d h, F.form (coordDeriv A p.2 (kernelMean χ L (f x)) y,
        coordDeriv A p.2 (kernelMean χ L (g x)) y) ≤
        (d : ℝ) ^ h * (a ^ h * Λ) ^ 2 * ∑ l' : Fin p.1 → Fin d, φ p l' x := by
      intro p hp
      have hph : p.1 ≤ h := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_sigma.1 hp).1)
      have e : (coordDeriv A p.2 (kernelMean χ L (f x)) y,
          coordDeriv A p.2 (kernelMean χ L (g x)) y) =
          ∑ l' : Fin p.1 → Fin d, ((∏ i, (L⁻¹ * A) (l' i) (p.2 i)) * Λ) •
            (kernelMean (ψ p.1 l') L (f x) y, kernelMean (ψ p.1 l') L (g x) y) := by
        rw [coordDeriv_eq_sum_kernels hd hχ hL (hf x) A p.2 y hΛ.ne',
          coordDeriv_eq_sum_kernels hd hχ hL (hg x) A p.2 y hΛ.ne']
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]
          rfl
        · rw [Prod.snd_sum]
          rfl
      rw [e, form_eq_levelForm]
      have h1 := form_sum_smul_le (X3.levelForm F.T F.Km F.U)
        (X3.levelForm_symm hF.isMeanMatrix.posDef F.Km F.U) (form_nonneg' hF) Finset.univ
        (fun l' : Fin p.1 → Fin d => (∏ i, (L⁻¹ * A) (l' i) (p.2 i)) * Λ)
        (fun l' => (kernelMean (ψ p.1 l') L (f x) y, kernelMean (ψ p.1 l') L (g x) y))
        (a := a ^ h * Λ) (fun l' _ => (abs_coeff_le _ haL hΛ.le l' p.2).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hph) hΛ.le))
      refine h1.trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        (Finset.sum_nonneg fun l' _ => hφ0 p l' x)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      exact pow_le_pow_right₀ (by exact_mod_cast hd) hph
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hp) (by positivity)).trans_eq ?_
    rw [← Finset.mul_sum, hK₁]
    ring
  have hint : ∀ x, ENNReal.ofReal (K₁ * ∑ p ∈ X3.lists d h, ∑ l' : Fin p.1 → Fin d, φ p l' x) =
      ENNReal.ofReal K₁ * ∑ p ∈ X3.lists d h, ∑ l' : Fin p.1 → Fin d,
        ENNReal.ofReal (φ p l' x) := by
    intro x
    rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_sum_of_nonneg fun p _ =>
      Finset.sum_nonneg fun l' _ => hφ0 p l' x]
    congr 1
    exact Finset.sum_congr rfl fun p _ => ENNReal.ofReal_sum_of_nonneg fun l' _ => hφ0 p l' x
  have hm1 : ∀ p l', Measurable fun x => ENNReal.ofReal (φ p l' x) := fun p l' =>
    (hφm p l').ennreal_ofReal
  have hm2 : ∀ p : Σ i : ℕ, Fin i → Fin d, Measurable fun x =>
      ∑ l' : Fin p.1 → Fin d, ENNReal.ofReal (φ p l' x) := fun p =>
    Finset.measurable_fun_sum _ fun l' _ => hm1 p l'
  refine (lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (hpt x)).trans_eq (hint x)).trans ?_
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun p _ => hm2 p),
    lintegral_finsetSum _ fun p _ => hm2 p]
  have h4 : ∀ p ∈ X3.lists d h, ∫⁻ x, ∑ l' : Fin p.1 → Fin d, ENNReal.ofReal (φ p l' x) ∂V.law ≤
      ENNReal.ofReal ((d : ℝ) ^ h * Y) := by
    intro p hp
    have hph : p.1 ≤ h := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_sigma.1 hp).1)
    rw [lintegral_finsetSum _ fun l' _ => hm1 p l']
    refine (Finset.sum_le_sum fun l' _ => h3 p.1 hph l').trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg d),
      ENNReal.ofReal_natCast, Nat.cast_pow]
    exact mul_le_mul_left (pow_le_pow_right₀ (by exact_mod_cast hd) hph) _
  refine (mul_le_mul_right (Finset.sum_le_sum h4) _).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hK0]
  congr 1
  rw [hK₁, loadConst, pow_mul']
  ring

/-- The `L^q` norm of the price of a derivative of the load, by those of the derivatives of the two
fields, when the form of the level is at most `cf` times the square of the norm. -/
theorem lqNorm_form_load_le (hF : IsLevel V c F) (hd : 1 ≤ d) {q : ℝ} (hq : 1 ≤ q) {h k : ℕ}
    (hk : k ≤ h)
    {z₀ : Fin d → ℤ} {l : ℕ} {w : ℝ} {M : ℕ → ℝ} {ξ : Vec d → ℝ} (hξ : IsStrip z₀ l w M ξ)
    (hw : 0 < w) (A : Mat d) (hA : opNorm A ≤ w) {cf : ℝ} (hcf : 0 ≤ cf)
    (hform : ∀ v : BlockVec d, F.form v ≤ cf * (vecNormSq v.1 + vecNormSq v.2))
    {f g : Sample d S → Vec d → Vec d} (hf : ∀ x, ContDiff ℝ ∞ (f x))
    (hg : ∀ x, ContDiff ℝ ∞ (g x)) (hfm : ∀ y, Measurable fun x => f x y)
    (hgm : ∀ y, Measurable fun x => g x y) (J : Fin k → Fin d) (y : Vec d) {B : ℝ≥0∞}
    (hfB : ∀ i ≤ h, ∀ p : Fin i → Fin d,
      lqNorm q (fun x => ENNReal.ofReal (vecNormSq (coordDeriv A p (f x) y))) V.law ≤ B)
    (hgB : ∀ i ≤ h, ∀ p : Fin i → Fin d,
      lqNorm q (fun x => ENNReal.ofReal (vecNormSq (coordDeriv A p (g x) y))) V.law ≤ B) :
    lqNorm q (fun x => ENNReal.ofReal (F.form (coordDeriv A J
        (fun v => (-1 : ℝ) • (ξ v • (f x v, g x v))) y))) V.law ≤
      ENNReal.ofReal (2 * loadConst d h M 1 * cf) * B := by
  have hq0 : 0 < q := by linarith
  set K₁ : ℝ := (2 ^ h * stripBound d h M) ^ 2 * (X3.lists d h).card * cf with hK₁
  have hK0 : 0 ≤ K₁ := by positivity
  set X : (p : Σ i : ℕ, Fin i → Fin d) → Sample d S → ℝ≥0∞ := fun p x =>
    ENNReal.ofReal (vecNormSq (coordDeriv A p.2 (f x) y)) +
      ENNReal.ofReal (vecNormSq (coordDeriv A p.2 (g x) y)) with hX
  have hmd : ∀ {u : Sample d S → Vec d → Vec d}, (∀ x, ContDiff ℝ ∞ (u x)) →
      (∀ y, Measurable fun x => u x y) → ∀ p : Σ i : ℕ, Fin i → Fin d,
      Measurable fun x => ENNReal.ofReal (vecNormSq (coordDeriv A p.2 (u x) y)) := by
    intro u hu hum p
    have h1 : Continuous fun v : Vec d => vecNormSq v := by
      unfold vecNormSq vecDot
      fun_prop
    exact (h1.measurable.comp (measurable_coordDeriv A hu hum p.2 y)).ennreal_ofReal
  have hXm : ∀ p, Measurable (X p) := fun p => (hmd hf hfm p).add (hmd hg hgm p)
  have hpt : ∀ x, ENNReal.ofReal (F.form (coordDeriv A J
      (fun v => (-1 : ℝ) • (ξ v • (f x v, g x v))) y)) ≤
      ENNReal.ofReal K₁ * ∑ p ∈ X3.lists d h, X p x := by
    intro x
    have h1 : F.form (coordDeriv A J (fun v => (-1 : ℝ) • (ξ v • (f x v, g x v))) y) ≤
        K₁ * ∑ p ∈ X3.lists d h, (vecNormSq (coordDeriv A p.2 (f x) y) +
          vecNormSq (coordDeriv A p.2 (g x) y)) := by
      refine (form_load_le hF hk hξ hw A hA (hf x) (hg x) J y).trans ?_
      rw [hK₁, mul_assoc ((2 ^ h * stripBound d h M) ^ 2 * ((X3.lists d h).card : ℝ)) cf,
        Finset.mul_sum (X3.lists d h) _ cf]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hform _) (by positivity)
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_sum_of_nonneg fun p _ =>
      add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)]
    congr 1
    exact Finset.sum_congr rfl fun p _ =>
      ENNReal.ofReal_add (vecNormSq_nonneg _) (vecNormSq_nonneg _)
  refine (CompactK2.lqNorm_mono_ae hq0.le (.of_forall hpt)).trans ?_
  rw [CompactK2.lqNorm_const_mul hq0 ENNReal.ofReal_ne_top]
  have h2 : lqNorm q (fun x => ∑ p ∈ X3.lists d h, X p x) V.law ≤
      (X3.lists d h).card * (2 * B) := by
    refine (CompactK2.lqNorm_sum_le hq _ fun p _ => (hXm p).aemeasurable).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 * B) fun p hp => ?_).trans_eq (by rw [nsmul_eq_mul])
    have hph : p.1 ≤ h := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_sigma.1 hp).1)
    rw [two_mul]
    exact (lqNorm_add_le' hq (hmd hf hfm p) (hmd hg hgm p)).trans
      (add_le_add (hfB _ hph _) (hgB _ hph _))
  refine (mul_le_mul_right h2 _).trans ?_
  have h3 : K₁ * (X3.lists d h).card * 2 ≤ 2 * loadConst d h M 1 * cf := by
    have h4 : (1 : ℝ) ≤ ((d : ℝ) ^ h) ^ 2 := one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hd))
    have h5 : 0 ≤ (2 ^ h * stripBound d h M) ^ 2 * ((X3.lists d h).card : ℝ) ^ 2 * cf :=
      mul_nonneg (by positivity) hcf
    have e1 : K₁ * (X3.lists d h).card * 2 =
        2 * ((2 ^ h * stripBound d h M) ^ 2 * ((X3.lists d h).card : ℝ) ^ 2 * cf) := by
      rw [hK₁]
      ring
    have e2 : 2 * loadConst d h M 1 * cf =
        2 * ((2 ^ h * stripBound d h M) ^ 2 * ((X3.lists d h).card : ℝ) ^ 2 * cf) *
          ((d : ℝ) ^ h) ^ 2 := by
      rw [loadConst]
      ring
    rw [e1, e2]
    exact le_mul_of_one_le_right (by positivity) h4
  have e : ENNReal.ofReal K₁ * (((X3.lists d h).card : ℝ≥0∞) * (2 * B)) =
      ENNReal.ofReal (K₁ * (X3.lists d h).card * 2) * B := by
    have h6 : 0 ≤ K₁ * ((X3.lists d h).card : ℝ) := mul_nonneg hK0 (Nat.cast_nonneg _)
    rw [ENNReal.ofReal_mul h6, ENNReal.ofReal_mul hK0, ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat]
    ring
  exact e.trans_le (mul_le_mul_left (ENNReal.ofReal_le_ofReal h3) B)

end HDHC.X7
