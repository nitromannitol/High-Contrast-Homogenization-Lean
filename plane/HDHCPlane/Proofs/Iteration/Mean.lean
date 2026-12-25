import HDHCPlane.Statements.Iteration.Mean
import HDHCPlane.Proofs.Iteration.Mean.Samples
import HDHCPlane.Proofs.Kernel.PeriodicKernel

/-!
# Lemma `l:mean`: the mean of `D_r`

Target `Mean.Stmt`. The function `m_t(y) = 𝔼 D_{√t}(y)` is periodic and `m_{t+t'} = g_{t'} * m_t`;
so its integral over `C_0` does not depend on `t` and vanishes, and the periodized kernel at time
`1` contracts `sup |m_t|` by `1 - c₀`.

The inputs `Growth.Stmt`, `AverageStationary.Stmt` and `AverageMeasurable.Stmt` are hypotheses;
`PeriodicKernel.Stmt` and `HeatPotential.Stmt` are proved.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace HDHC.Plane

namespace P11

variable {P : Measure (CoeffSpace 2)} {D : HomData} {Λ α M' : ℝ}

theorem isShape_q (F : Facts P D Λ) : IsShape D.q Λ := F.matrix.isShape

/-- `m_t(y) = 𝔼 D_{√t}(y)`, entry `(j, i)`. -/
noncomputable def meanD (D : HomData) (P : Measure (CoeffSpace 2)) (j i : Fin 2) (t : ℝ)
    (y : Vec 2) : ℝ :=
  ∫ a, Dm D √t y j i a ∂P

theorem abs_integral_Dm_le (F : Facts P D Λ) (hM' : 0 ≤ M') (hR : HasRate D P 2 α M') {r : ℝ}
    (hr : 1 ≤ r) (y : Vec 2) (j i : Fin 2) :
    |∫ a, Dm D r y j i a ∂P| ≤ 3 * Λ * M' * r ^ (-α) := by
  have := F.prob
  obtain ⟨h1, h2⟩ := memLp_Dm F hM' hR hr y j i
  have hB : 0 ≤ 3 * Λ * M' * r ^ (-α) := by
    have := F.matrix.one_le
    have := Real.rpow_nonneg (zero_le_one.trans hr) (-α)
    positivity
  have h := sq_integral_mul_le (ν := P) (c := fun _ => 1) (f := Dm D r y j i)
    (fun _ => zero_le_one) (integrable_const 1) h1.aestronglyMeasurable
    (by simpa only [one_mul] using h1.integrable_sq)
  simp only [one_mul, integral_const, probReal_univ, one_smul] at h
  exact abs_le_of_sq_le_sq (h.trans h2) hB

theorem meanD_periodic (F : Facts P D Λ) (j i : Fin 2) {t : ℝ} (ht : 0 < t) :
    IsPeriodic (meanD D P j i t) := by
  intro n y
  have hr : 0 < √t := Real.sqrt_pos.2 ht
  unfold meanD
  rw [← integral_translate F n (measurable_section (measurable_Dm F hr j i) y)]
  exact integral_congr_ae (Eventually.of_forall fun a => Dm_translate F hr y n j i a)

theorem measurable_meanD (F : Facts P D Λ) (j i : Fin 2) {t : ℝ} (ht : 0 < t) :
    Measurable (meanD D P j i t) := by
  have := F.prob
  exact ((measurable_Dm F (Real.sqrt_pos.2 ht) j i).stronglyMeasurable.integral_prod_right'
    (ν := P)).measurable

theorem norm_meanD_le (F : Facts P D Λ) (hα : 0 ≤ α) (hM' : 0 ≤ M') (hR : HasRate D P 2 α M')
    (j i : Fin 2) {t : ℝ} (ht : 1 ≤ t) (y : Vec 2) : ‖meanD D P j i t y‖ ≤ 3 * Λ * M' := by
  have hr : 1 ≤ √t := Real.one_le_sqrt.2 ht
  refine (abs_integral_Dm_le F hM' hR hr y j i).trans ?_
  have := F.matrix.one_le
  exact mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hr (neg_nonpos.2 hα))

/-- `m_{t+t'} = g_{t'} * m_t`. -/
theorem meanD_add (F : Facts P D Λ) (hM' : 0 ≤ M') (hR : HasRate D P 2 α M') (j i : Fin 2)
    {t t' : ℝ} (ht : 1 ≤ t) (ht' : 0 < t') (y : Vec 2) :
    meanD D P j i (t + t') y = ∫ z, gauss D.q t' (y - z) * meanD D P j i t z := by
  have := F.prob
  have ht0 : 0 < t := one_pos.trans_le ht
  have hr : 1 ≤ √t := Real.one_le_sqrt.2 ht
  have hr0 : 0 < √t := one_pos.trans_le hr
  have hr' : 0 < √t' := Real.sqrt_pos.2 ht'
  have e1 : √(√t ^ 2 + √t' ^ 2) = √(t + t') := by
    rw [Real.sq_sqrt ht0.le, Real.sq_sqrt ht'.le]
  have e2 : √t' ^ 2 = t' := Real.sq_sqrt ht'.le
  have hg : Integrable fun z => gauss D.q t' (y - z) :=
    (P7.integrable_gauss (isShape_q F) ht').comp_sub_left y
  have hg0 (z : Vec 2) : 0 ≤ gauss D.q t' (y - z) := P7.gauss_nonneg (isShape_q F) ht' _
  have hm : Measurable fun p : Vec 2 × CoeffSpace 2 =>
      gauss D.q t' (y - p.1) * Dm D √t p.1 j i p.2 :=
    ((P7.continuous_gauss D.q t').measurable.comp (measurable_const.sub measurable_fst)).mul
      (measurable_Dm F hr0 j i)
  set B := 3 * Λ * M' * √t ^ (-α) with hB
  have habs (z : Vec 2) : ∫ a, ‖Dm D √t z j i a‖ ∂P ≤ 1 + B ^ 2 := by
    obtain ⟨h1, h2⟩ := memLp_Dm F hM' hR hr z j i
    have h3 : Integrable (fun a => 1 + Dm D √t z j i a ^ 2) P :=
      (integrable_const 1).add h1.integrable_sq
    refine (integral_mono (h1.integrable one_le_two).norm h3 fun a => ?_).trans ?_
    · rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by nlinarith [sq_nonneg (Dm D √t z j i a + 1)],
        by nlinarith [sq_nonneg (Dm D √t z j i a - 1)]⟩
    · rw [integral_add (integrable_const 1) h1.integrable_sq, integral_const, probReal_univ,
        one_smul]
      linarith
  have hprod : Integrable (fun p : Vec 2 × CoeffSpace 2 =>
      gauss D.q t' (y - p.1) * Dm D √t p.1 j i p.2) (volume.prod P) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun z =>
        ((memLp_Dm F hM' hR hr z j i).1.integrable one_le_two).const_mul
        (gauss D.q t' (y - z)), ?_⟩
    refine (hg.mul_const (1 + B ^ 2)).mono'
      (hm.stronglyMeasurable.norm.integral_prod_right' (ν := P)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have e : ∫ a, ‖gauss D.q t' (y - z) * Dm D √t z j i a‖ ∂P =
        gauss D.q t' (y - z) * ∫ a, ‖Dm D √t z j i a‖ ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      dsimp only
      rw [norm_mul, Real.norm_of_nonneg (hg0 z)]
    rw [e]
    exact mul_le_mul_of_nonneg_left (habs z) (hg0 z)
  have h1 : meanD D P j i (t + t') y =
      ∫ a, (∫ z, gauss D.q t' (y - z) * Dm D √t z j i a) ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    have := (Dm_semigroup F hr0 hr' y j i a).2
    rwa [e1, e2] at this
  rw [h1, ← integral_integral_swap (f := fun z a => gauss D.q t' (y - z) * Dm D √t z j i a) hprod]
  exact integral_congr_ae (Eventually.of_forall fun z => integral_const_mul _ _)

/-- The integral of `m_t` over `C_0` does not depend on `t`. -/
theorem setIntegral_meanD_add (F : Facts P D Λ) (hα : 0 ≤ α) (hM' : 0 ≤ M')
    (hR : HasRate D P 2 α M') (j i : Fin 2) {t t' : ℝ} (ht : 1 ≤ t) (ht' : 0 < t') :
    ∫ y in cell, meanD D P j i (t + t') y = ∫ y in cell, meanD D P j i t y := by
  have ht0 : 0 < t := one_pos.trans_le ht
  set m := meanD D P j i t with hm
  have hmm : Measurable m := measurable_meanD F j i ht0
  have hmB (z : Vec 2) : ‖m z‖ ≤ 3 * Λ * M' := norm_meanD_le F hα hM' hR j i ht z
  have hg : Integrable (gauss D.q t') := P7.integrable_gauss (isShape_q F) ht'
  have h1 (y : Vec 2) : meanD D P j i (t + t') y = ∫ w, gauss D.q t' w * m (y - w) := by
    rw [meanD_add F hM' hR j i ht ht' y, ← hm,
      ← integral_sub_left_eq_self (fun w => gauss D.q t' w * m (y - w)) volume y]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [sub_sub_cancel]
  have hi : Integrable (fun p : Vec 2 × Vec 2 => gauss D.q t' p.2 * m (p.1 - p.2))
      ((volume.restrict cell).prod volume) := by
    have h := (integrable_const (μ := volume.restrict cell) (1 : ℝ)).mul_prod hg
    simp only [one_mul] at h
    exact h.mul_bdd (hmm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p => hmB _)
  simp only [h1]
  rw [integral_integral_swap (f := fun y w => gauss D.q t' w * m (y - w)) hi]
  have h2 (w : Vec 2) : ∫ y in cell, gauss D.q t' w * m (y - w) =
      gauss D.q t' w * ∫ y in cell, m y := by
    rw [integral_const_mul]
    congr 1
    rw [← setIntegral_cell_translate hmm hmB (meanD_periodic F j i ht0) (-w)]
    simp only [neg_add_eq_sub]
  simp only [h2]
  rw [integral_mul_const, P7.integral_gauss (isShape_q F) ht', one_mul]

/-- The integral of `m_t` over `C_0` vanishes. -/
theorem setIntegral_meanD (F : Facts P D Λ) (hα : 0 < α) (hM' : 0 ≤ M')
    (hR : HasRate D P 2 α M') (j i : Fin 2) {t : ℝ} (ht : 1 ≤ t) :
    ∫ y in cell, meanD D P j i t y = 0 := by
  have hlim : Tendsto (fun n : ℕ => 3 * Λ * M' * √(t + n) ^ (-α)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => √(t + n)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    have h2 := ((tendsto_rpow_neg_atTop hα).comp h1).const_mul (3 * Λ * M')
    rwa [mul_zero] at h2
  have hle : ∀ᶠ n : ℕ in atTop,
      ‖∫ y in cell, meanD D P j i t y‖ ≤ 3 * Λ * M' * √(t + n) ^ (-α) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [← setIntegral_meanD_add F hα.le hM' hR j i ht hn']
    have htn : 1 ≤ √(t + n) := Real.one_le_sqrt.2 (by linarith)
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cell)
      (f := meanD D P j i (t + n)) (C := 3 * Λ * M' * √(t + n) ^ (-α))
      (by rw [volume_cell]; exact ENNReal.one_lt_top)
      (fun y _ => abs_integral_Dm_le F hM' hR htn y j i)
    simpa [measureReal_def, volume_cell] using h
  exact norm_le_zero_iff.1 (ge_of_tendsto hlim hle)

/-- One unit of time contracts `sup |m_t|` by `1 - c₀`. -/
theorem abs_meanD_contract (F : Facts P D Λ) (hα : 0 < α) (hM' : 0 ≤ M')
    (hR : HasRate D P 2 α M') (j i : Fin 2) {c₀ : ℝ}
    (hc₀ : ∀ x, c₀ ≤ ∑' n : Fin 2 → ℤ, gauss D.q 1 (x + intVec n)) {t S : ℝ} (ht : 1 ≤ t)
    (hS : ∀ z, |meanD D P j i t z| ≤ S) (y : Vec 2) :
    |meanD D P j i (t + 1) y| ≤ (1 - c₀) * S := by
  have ht0 : 0 < t := one_pos.trans_le ht
  set m := meanD D P j i t with hm
  have hmm : Measurable m := measurable_meanD F j i ht0
  have hg : Integrable (gauss D.q 1) := P7.integrable_gauss (isShape_q F) one_pos
  have hg0 (x : Vec 2) : 0 ≤ gauss D.q 1 x := P7.gauss_nonneg (isShape_q F) one_pos x
  set G : Vec 2 → ℝ := fun x => ∑' n : Fin 2 → ℤ, gauss D.q 1 (x + intVec n) with hG
  have h1 : meanD D P j i (t + 1) y = ∫ z in cell, G (y - z) * m z := by
    rw [meanD_add F hM' hR j i ht one_pos y, ← hm]
    exact integral_fold hg hg0 hmm (fun z => hS z) (meanD_periodic F j i ht0) y
  have h2 : ∫ z in cell, G (y - z) = 1 := by
    have h := integral_fold (F := fun _ => 1) hg hg0 measurable_const (B := 1)
      (fun _ => by simp) (fun _ _ => rfl) y
    simp only [mul_one] at h
    rw [← h, integral_sub_left_eq_self (gauss D.q 1) volume y,
      P7.integral_gauss (isShape_q F) one_pos]
  have hGi : IntegrableOn (fun z => G (y - z)) cell :=
    Integrable.of_integral_ne_zero (by rw [h2]; exact one_ne_zero)
  have hmi : IntegrableOn m cell :=
    Integrable.of_bound hmm.aestronglyMeasurable S (Eventually.of_forall hS)
  have hGm : IntegrableOn (fun z => G (y - z) * m z) cell :=
    Integrable.mul_bdd hGi hmm.aestronglyMeasurable (Eventually.of_forall hS)
  have h3 : meanD D P j i (t + 1) y = ∫ z in cell, (G (y - z) - c₀) * m z := by
    simp only [sub_mul]
    rw [integral_sub hGm (hmi.const_mul c₀), integral_const_mul, hm,
      setIntegral_meanD F hα hM' hR j i ht, mul_zero, sub_zero, ← hm, h1]
  have hGc : IntegrableOn (fun z => G (y - z) - c₀) cell := hGi.sub (integrable_const c₀)
  rw [h3, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hGc.mul_const S)
    (Eventually.of_forall fun z => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.2 (hc₀ _))]
    exact mul_le_mul_of_nonneg_left (hS z) (sub_nonneg.2 (hc₀ _))
  · rw [integral_mul_const, integral_sub hGi (integrable_const c₀), h2, integral_const,
      probReal_univ, one_smul]

theorem pow_one_sub_mul_le {c₀ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < 1) (n : ℕ) {x : ℝ}
    (hx : x ≤ n + 2) : (1 - c₀) ^ n * x ≤ 2 / c₀ := by
  have hq : 0 ≤ (1 - c₀) ^ n := pow_nonneg (by linarith) n
  have hb : 1 + n * c₀ ≤ (1 + c₀) ^ n := one_add_mul_le_pow (by linarith) n
  have h2 : (1 - c₀) ^ n * (1 + n * c₀) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hb hq).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h3 : x ≤ 2 / c₀ * (1 + n * c₀) := by
    have e : 2 / c₀ * (1 + n * c₀) = 2 / c₀ + 2 * n := by field_simp
    have : 2 ≤ 2 / c₀ := by
      rw [le_div_iff₀ h0]
      linarith
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  refine (mul_le_mul_of_nonneg_left h3 hq).trans ?_
  have := mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_two h0.le)
  linarith

end P11

open P11 in
/-- S24, `l:mean`, from `Growth.Stmt`, `AverageStationary.Stmt` and `AverageMeasurable.Stmt`. -/
theorem Mean.proof_of (hG : Growth.Stmt) (hS : AverageStationary.Stmt)
    (hM : AverageMeasurable.Stmt) : Mean.Stmt := by
  intro c hc M
  obtain ⟨c₀, C₀, h0, h1, hper⟩ := PeriodicKernel.proof
  refine ⟨max 1 (6 / c₀), le_max_left _ _, fun Λ P D h α M' hα _ hM' hR r y j i hr => ?_⟩
  have F := facts hG hS hM hc h
  have := F.prob
  have hM0 : 0 ≤ M' := zero_le_one.trans hM'
  have hr0 : 0 < r := one_pos.trans_le hr
  have hΛ := F.matrix.one_le
  have hae := Dm_ae F r y j i
  refine ⟨((memLp_Dm F hM0 hR hr y j i).1.integrable one_le_two).congr hae, ?_⟩
  rw [← integral_congr_ae hae]
  have hsq : 1 ≤ r ^ 2 := one_le_pow₀ hr
  set n := ⌊r ^ 2 - 1⌋₊ with hn
  have hn1 : (n : ℝ) ≤ r ^ 2 - 1 := Nat.floor_le (by linarith)
  have hn2 : r ^ 2 - 1 < n + 1 := Nat.lt_floor_add_one _
  have hit (k : ℕ) : ∀ z, |meanD D P j i (r ^ 2 - n + k) z| ≤ (1 - c₀) ^ k * (3 * Λ * M') := by
    induction k with
    | zero =>
      intro z
      rw [pow_zero, one_mul, Nat.cast_zero, add_zero]
      exact norm_meanD_le F hα.le hM0 hR j i (by linarith) z
    | succ k ih =>
      intro z
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [Nat.cast_succ, ← add_assoc]
      refine (abs_meanD_contract F hα hM0 hR j i
        (fun x => (hper Λ D.q (isShape_q F) 1 le_rfl x).2.1) (by linarith) ih z).trans
        (le_of_eq ?_)
      ring
  have h2 := hit n y
  rw [sub_add_cancel] at h2
  have e : meanD D P j i (r ^ 2) y = ∫ a, Dm D r y j i a ∂P := by
    unfold meanD
    rw [Real.sqrt_sq hr0.le]
  rw [e] at h2
  refine h2.trans ?_
  have h3 := pow_one_sub_mul_le h0 h1 n (x := r ^ 2) (by linarith)
  have h4 : (1 - c₀) ^ n ≤ 2 / c₀ * (r ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h3
  calc (1 - c₀) ^ n * (3 * Λ * M') ≤ 2 / c₀ * (r ^ 2)⁻¹ * (3 * Λ * M') :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = 6 / c₀ * Λ * M' * (r ^ 2)⁻¹ := by ring
    _ ≤ max 1 (6 / c₀) * Λ * M' * (r ^ 2)⁻¹ := by
        gcongr
        exact le_max_right _ _

end HDHC.Plane
