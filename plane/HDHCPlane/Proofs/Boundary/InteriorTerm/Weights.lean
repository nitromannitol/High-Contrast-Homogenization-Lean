import HDHCPlane.Statements.Kernel.AverageMeasurable
import HDHCPlane.Statements.Kernel.HeatPotential
import HDHCPlane.Statements.Iteration.Decay
import HDHCPlane.Proofs.Kernel.HeatPotential
import HDHCPlane.Proofs.Kernel.ApproxIdentity
import HDHCPlane.Proofs.Kernel.GaussKernel
import HDHCPlane.Proofs.Boundary.BoundaryTerms.Cell

/-!
# The random weights of the interior term and their moments

`Y = ∫ g_{14 s²}(n - z) (|V_r(z)| + |W_r(z)|) dz`, `r² = s²/2`, with `𝔼 Y² ≤ C Λ^m s^{-6/5}` and `𝔼
Y⁴ ≤ C Λ^m`.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace HDHC.Plane.P12

variable {c : Consts} {M : ℝ≥0∞ → ℝ} {Λ r s : ℝ} {P : Measure (CoeffSpace 2)} {D : HomData}
  {a : CoeffSpace 2} {z : Vec 2} {n : Vec 2}

/-- The sum of the absolute values of the entries of `V_r(z)` and `W_r(z)`, zero off `Ω₀`. -/
noncomputable def devSum (D : HomData) (r : ℝ) (z : Vec 2) (a : CoeffSpace 2) : ℝ :=
  ∑ j, ∑ i, (|D.Ω.indicator (fun a => D.V r z a j i) a| +
    |D.Ω.indicator (fun a => D.W r z a j i) a|)

/-- `Y = ∫ g_{14 s²}(n - z) (|V_{s/√2}(z)| + |W_{s/√2}(z)|) dz`. -/
noncomputable def cellY (D : HomData) (s : ℝ) (n : Vec 2) (a : CoeffSpace 2) : ℝ :=
  ∫ z, gauss D.q (14 * s ^ 2) (n - z) * devSum D (√(s ^ 2 / 2)) z a

theorem devSum_nonneg (D : HomData) (r : ℝ) (z : Vec 2) (a : CoeffSpace 2) :
    0 ≤ devSum D r z a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem cellY_nonneg (hq : IsShape D.q Λ) (hs : 0 < s) (n : Vec 2) (a : CoeffSpace 2) :
    0 ≤ cellY D s n a :=
  integral_nonneg fun _ => mul_nonneg (P7.gauss_nonneg hq (by positivity) _)
    (devSum_nonneg _ _ _ _)

theorem measurable_devSum (hA : AverageMeasurable.Stmt) (hc : c.IsValid)
    (hD : IsHomLaw c M Λ P D) (hr : 0 < r) :
    Measurable fun p : Vec 2 × CoeffSpace 2 => devSum D r p.1 p.2 := by
  have h := (hA c M Λ P D hc hD).1 r hr
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ => ?_
  exact (continuous_abs.measurable.comp (h j i).1).add
    (continuous_abs.measurable.comp (h j i).2)

theorem measurable_cellY (hA : AverageMeasurable.Stmt) (hc : c.IsValid)
    (hD : IsHomLaw c M Λ P D) (hs : 0 < s) (n : Vec 2) : Measurable (cellY D s n) := by
  have hr : 0 < √(s ^ 2 / 2) := Real.sqrt_pos.2 (by positivity)
  have h1 := measurable_devSum hA hc hD hr
  have h3 : Measurable fun p : CoeffSpace 2 × Vec 2 => devSum D (√(s ^ 2 / 2)) p.2 p.1 := by
    exact Measurable.comp (g := fun p : Vec 2 × CoeffSpace 2 => devSum D (√(s ^ 2 / 2)) p.1 p.2)
      (f := fun p : CoeffSpace 2 × Vec 2 => (p.2, p.1)) h1 (measurable_snd.prodMk measurable_fst)
  have h4 : Measurable fun p : CoeffSpace 2 × Vec 2 => gauss D.q (14 * s ^ 2) (n - p.2) :=
    Measurable.comp (g := gauss D.q (14 * s ^ 2)) (f := fun p : CoeffSpace 2 × Vec 2 => n - p.2)
      (P7.continuous_gauss D.q _).measurable (measurable_const.sub measurable_snd)
  have h5 := (h4.mul h3).stronglyMeasurable
  exact (h5.integral_prod_right' (ν := (volume : Measure (Vec 2)))).measurable

theorem rot_mul_zero (A : Mat 2) (i : Fin 2) : (rot * A) 0 i = -A 1 i := by
  simp [rot, Matrix.mul_apply, Fin.sum_univ_two]

theorem rot_mul_one (A : Mat 2) (i : Fin 2) : (rot * A) 1 i = A 0 i := by
  simp [rot, Matrix.mul_apply, Fin.sum_univ_two]

/-- The entries of `V_r`, `W_r` convolved with a Gaussian converge absolutely on `Ω₀`. -/
theorem integrable_gauss_devSum (hq : IsShape D.q Λ) (gφ : HasGrowth D.q (D.phi a))
    (gσ : HasGrowth D.q (D.sig a)) (ha : a ∈ D.Ω) (hr : 0 < r) {τ : ℝ} (hτ : 0 < τ)
    (n : Vec 2) : Integrable fun z => gauss D.q τ (n - z) * devSum D r z a := by
  have hτ' : 0 < √τ := Real.sqrt_pos.2 hτ
  have e2 : √τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have key : ∀ f : Potential, HasGrowth D.q f → ∀ j i : Fin 2,
      Integrable fun z => gauss D.q τ (n - z) * |heatGrad D.q r f z j i| := by
    intro f hf j i
    have h := ((HeatPotential.proof Λ D.q f hq hf i).2.2.2.2.2.1 r √τ hr hτ' n j).1
    rw [e2] at h
    refine h.norm.congr (ae_of_all _ fun z => ?_)
    dsimp only
    rw [norm_mul, Real.norm_of_nonneg (P7.gauss_nonneg hq hτ _), Real.norm_eq_abs]
  have hW : ∀ j i : Fin 2,
      Integrable fun z => gauss D.q τ (n - z) * |D.W r z a j i| := by
    intro j i
    fin_cases j
    · refine (key _ gσ 1 i).congr (ae_of_all _ fun z => ?_)
      simp only [HomData.W, Fin.zero_eta, rot_mul_zero, abs_neg]
    · refine (key _ gσ 0 i).congr (ae_of_all _ fun z => ?_)
      simp only [HomData.W, Fin.mk_one, rot_mul_one]
  have e : (fun z => gauss D.q τ (n - z) * devSum D r z a) = fun z => ∑ j, ∑ i,
      (gauss D.q τ (n - z) * |D.V r z a j i| + gauss D.q τ (n - z) * |D.W r z a j i|) := by
    funext z
    simp only [devSum, indicator_of_mem ha, Finset.mul_sum, mul_add]
  rw [e]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
    (key _ gφ j i).add (hW j i)

/-- `∇(φ_p * g_{r²}) = V_r p`. -/
theorem grad_heat_valAt (hq : IsShape D.q Λ) {f : Potential} (hf : HasGrowth D.q f)
    (hr : 0 < r) (p z : Vec 2) (j : Fin 2) :
    grad (heat D.q (r ^ 2) (f.valAt p)) z j = ∑ i, p i * heatGrad D.q r f z j i := by
  have e : heat D.q (r ^ 2) (f.valAt p) = fun x => ∑ i, p i * heat D.q (r ^ 2) (f.val i) x :=
    funext fun x => P7.heat_valAt hq hf (pow_pos hr 2) p x
  have d : ∀ i, DifferentiableAt ℝ (heat D.q (r ^ 2) (f.val i)) z := fun i =>
    (P7.hasFDerivAt_heat hq (P7.moderate_of_hasGrowth hq hf i) (pow_pos hr 2) z).differentiableAt
  have h := HasFDerivAt.fun_sum (u := Finset.univ)
    fun i _ => ((d i).hasFDerivAt.const_mul (p i))
  rw [e]
  change fderiv ℝ (fun x => ∑ i, p i * heat D.q (r ^ 2) (f.val i) x) z (Pi.single j 1) = _
  rw [h.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (HeatPotential.proof Λ D.q f hq hf i).2.2.2.1 r hr z j]
  rfl

theorem abs_grad_heat_le_devSum (hq : IsShape D.q Λ) (gφ : HasGrowth D.q (D.phi a))
    (gσ : HasGrowth D.q (D.sig a)) (ha : a ∈ D.Ω) (hr : 0 < r) {p : Vec 2} (hp : vecLen p = 1)
    (z : Vec 2) (j : Fin 2) :
    |grad (heat D.q (r ^ 2) ((D.phi a).valAt p)) z j| ≤ devSum D r z a ∧
      |grad (heat D.q (r ^ 2) ((D.sig a).valAt p)) z j| ≤ devSum D r z a := by
  have hp1 : ∀ i, |p i| ≤ 1 := fun i => (abs_apply_le_vecLen p i).trans_eq hp
  have key : ∀ (f : Potential), HasGrowth D.q f →
      |grad (heat D.q (r ^ 2) (f.valAt p)) z j| ≤ ∑ i, |heatGrad D.q r f z j i| := by
    intro f hf
    rw [grad_heat_valAt hq hf hr]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hp1 i)
  have row : ∀ k : Fin 2, ∑ i, (|D.V r z a k i| + |D.W r z a k i|) ≤ devSum D r z a := by
    intro k
    simp only [devSum, indicator_of_mem ha]
    exact Finset.single_le_sum (f := fun j => ∑ i, (|D.V r z a j i| + |D.W r z a j i|))
      (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ k)
  constructor
  · refine (key _ gφ).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (row j))
    exact le_add_of_nonneg_right (abs_nonneg _)
  · have hW : ∀ i, |heatGrad D.q r (D.sig a) z j i| = |D.W r z a (1 - j) i| := by
      intro i
      fin_cases j
      · simp only [HomData.W, Fin.zero_eta, sub_zero, rot_mul_one]
      · simp only [HomData.W, Fin.mk_one, sub_self, rot_mul_zero, abs_neg]
    refine (key _ gσ).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (row (1 - j)))
    rw [hW]
    exact le_add_of_nonneg_left (abs_nonneg _)

/-- `S² ≤ 32 (|V|² + |W|²)` and `S⁴ ≤ 2048 (|V|⁴ + |W|⁴)`. -/
theorem devSum_pow_le (D : HomData) (r : ℝ) (z : Vec 2) (a : CoeffSpace 2) :
    devSum D r z a ^ 2 ≤ 32 * (opNorm (D.V r z a) ^ 2 + opNorm (D.W r z a) ^ 2) ∧
      devSum D r z a ^ 4 ≤ 2048 * (opNorm (D.V r z a) ^ 4 + opNorm (D.W r z a) ^ 4) := by
  set v := opNorm (D.V r z a) with hv
  set w := opNorm (D.W r z a) with hw
  have hv0 : 0 ≤ v := norm_nonneg _
  have hw0 : 0 ≤ w := norm_nonneg _
  have hle : devSum D r z a ≤ 4 * (v + w) := by
    have h : ∀ j i : Fin 2, |D.Ω.indicator (fun a => D.V r z a j i) a| +
        |D.Ω.indicator (fun a => D.W r z a j i) a| ≤ v + w := by
      intro j i
      by_cases ha : a ∈ D.Ω
      · rw [indicator_of_mem ha, indicator_of_mem ha]
        exact add_le_add (abs_apply_le_opNorm _ _ _) (abs_apply_le_opNorm _ _ _)
      · rw [indicator_of_notMem ha, indicator_of_notMem ha, abs_zero, add_zero]
        exact add_nonneg hv0 hw0
    simp only [devSum, Fin.sum_univ_two]
    have := add_le_add (add_le_add (h 0 0) (h 0 1)) (add_le_add (h 1 0) (h 1 1))
    linarith
  have h0 := devSum_nonneg D r z a
  have h2 : devSum D r z a ^ 2 ≤ 32 * (v ^ 2 + w ^ 2) := by
    refine (pow_le_pow_left₀ h0 hle 2).trans ?_
    have := sq_nonneg (v - w)
    nlinarith
  refine ⟨h2, ?_⟩
  have h4 := pow_le_pow_left₀ (sq_nonneg _) h2 2
  rw [← pow_mul] at h4
  refine h4.trans ?_
  have := sq_nonneg (v ^ 2 - w ^ 2)
  have e1 : (v ^ 2) ^ 2 = v ^ 4 := by ring
  have e2 : (w ^ 2) ^ 2 = w ^ 4 := by ring
  nlinarith

/-- Jensen for the Gaussian probability measure. -/
theorem ofReal_integral_gauss_mul_pow_le {q : Mat 2} {τ : ℝ} (hq : IsShape q Λ) (hτ : 0 < τ)
    (n : Vec 2) {f : Vec 2 → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) {k : ℕ} (hk : k ≠ 0) :
    ENNReal.ofReal (∫ z, gauss q τ (n - z) * f z) ^ k ≤
      ∫⁻ z, ENNReal.ofReal (gauss q τ (n - z)) * ENNReal.ofReal (f z) ^ k := by
  have hgm : Measurable fun z => ENNReal.ofReal (gauss q τ (n - z)) :=
    ((P7.continuous_gauss q τ).measurable.comp
      (measurable_const.sub measurable_id)).ennreal_ofReal
  set μ := volume.withDensity fun z => ENNReal.ofReal (gauss q τ (n - z)) with hμ
  have hμ1 : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((P7.integrable_gauss hq hτ).comp_sub_left n)
        (ae_of_all _ fun z => P7.gauss_nonneg hq hτ _),
      integral_sub_left_eq_self (gauss q τ) volume n, P7.integral_gauss hq hτ, ENNReal.ofReal_one]
  have hF : Measurable fun z => ENNReal.ofReal (f z) := hf.ennreal_ofReal
  have h1 : ENNReal.ofReal (∫ z, gauss q τ (n - z) * f z) ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂μ := by
    rw [hμ, lintegral_withDensity_eq_lintegral_mul _ hgm hF]
    refine (Real.enorm_of_nonneg (integral_nonneg fun z =>
      mul_nonneg (P7.gauss_nonneg hq hτ _) (hf0 z))).symm.le.trans ?_
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z => ?_)
    rw [Real.enorm_of_nonneg (mul_nonneg (P7.gauss_nonneg hq hτ _) (hf0 z)),
      ENNReal.ofReal_mul (P7.gauss_nonneg hq hτ _)]
    rfl
  have hk' : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
  have h2 : eLpNorm (fun z => f z) 1 μ ≤ eLpNorm (fun z => f z) (k : ℝ≥0∞) μ :=
    eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk)
  have e1 : eLpNorm (fun z => f z) 1 μ = ∫⁻ z, ENNReal.ofReal (f z) ∂μ := by
    rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
    exact lintegral_congr fun z => Real.enorm_of_nonneg (hf0 z)
  have e2 : eLpNorm (fun z => f z) (k : ℝ≥0∞) μ ^ k = ∫⁻ z, ENNReal.ofReal (f z) ^ k ∂μ := by
    have := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := fun z => f z) (p := (k : NNReal))
      (by exact_mod_cast hk) hf.aestronglyMeasurable
    simp only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] at this
    rw [this]
    exact lintegral_congr fun z => by rw [Real.enorm_of_nonneg (hf0 z)]
  rw [e1] at h2
  have h3 := pow_le_pow_left' (h1.trans h2) k
  rw [e2, hμ, lintegral_withDensity_eq_lintegral_mul _ hgm (hF.pow_const k)] at h3
  exact h3

/-- A moment bound for `S(z, ·)` at every `z` passes to `Y`. -/
theorem lintegral_cellY_pow_le [SFinite P] (hA : AverageMeasurable.Stmt) (hc : c.IsValid)
    (hD : IsHomLaw c M Λ P D) (hq : IsShape D.q Λ) (hs : 0 < s) (n : Vec 2) {k : ℕ}
    (hk : k ≠ 0) {B : ℝ≥0∞}
    (hB : ∀ z, ∫⁻ a, ENNReal.ofReal (devSum D (√(s ^ 2 / 2)) z a) ^ k ∂P ≤ B) :
    ∫⁻ a, ENNReal.ofReal (cellY D s n a) ^ k ∂P ≤ B := by
  have hτ : 0 < 14 * s ^ 2 := by positivity
  have hr : 0 < √(s ^ 2 / 2) := Real.sqrt_pos.2 (by positivity)
  have mS := measurable_devSum hA hc hD hr
  have hgm : Measurable fun z => ENNReal.ofReal (gauss D.q (14 * s ^ 2) (n - z)) :=
    ((P7.continuous_gauss D.q _).measurable.comp
      (measurable_const.sub measurable_id)).ennreal_ofReal
  set F : CoeffSpace 2 → Vec 2 → ℝ≥0∞ := fun a z =>
    ENNReal.ofReal (gauss D.q (14 * s ^ 2) (n - z)) *
      ENNReal.ofReal (devSum D (√(s ^ 2 / 2)) z a) ^ k with hF
  have hFm : Measurable (Function.uncurry F) :=
    (hgm.comp measurable_snd).mul (((mS.comp measurable_swap).ennreal_ofReal).pow_const k)
  calc ∫⁻ a, ENNReal.ofReal (cellY D s n a) ^ k ∂P
      ≤ ∫⁻ a, ∫⁻ z, F a z ∂volume ∂P := lintegral_mono fun a =>
        ofReal_integral_gauss_mul_pow_le hq hτ n
          (mS.comp (measurable_id.prodMk measurable_const))
          (fun z => devSum_nonneg _ _ _ _) hk
    _ = ∫⁻ z, ∫⁻ a, F a z ∂P := lintegral_lintegral_swap hFm.aemeasurable
    _ ≤ ∫⁻ z, ENNReal.ofReal (gauss D.q (14 * s ^ 2) (n - z)) * B := by
        refine lintegral_mono fun z => ?_
        rw [hF]
        dsimp only
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (hB z) _
    _ = B := by
        rw [lintegral_mul_const _ hgm,
          ← ofReal_integral_eq_lintegral_ofReal ((P7.integrable_gauss hq hτ).comp_sub_left n)
            (ae_of_all _ fun z => P7.gauss_nonneg hq hτ _),
          integral_sub_left_eq_self (gauss D.q (14 * s ^ 2)) volume n, P7.integral_gauss hq hτ,
          ENNReal.ofReal_one, one_mul]

end HDHC.Plane.P12
