module

public import HDHC.Defs.Walk.Variance
public import HDHC.Proofs.Compact.StartSet.Samplewise
public import HDHC.Proofs.Walk.LossMoments.Weights

/-!
# The hypothesis (6.5) for isotropic data: the integrals over the samples

Proof of `StartSet.Stmt`, node C6b. In place of the split into a likely and an unlikely event of the
paper, the weights are removed by Cauchy-Schwarz over all samples.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.K7

/-- Cauchy-Schwarz without measurability of the second factor. -/
theorem lintegral_mul_le_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ᵐ x ∂μ, f x ≠ 0 ∧ f x ≠ ⊤) {A B : ℝ≥0∞}
    (hA : ∫⁻ x, f x ^ (2 : ℝ) ∂μ ≤ A) (hB : lqNorm 2 g μ ≤ B) :
    ∫⁻ x, f x * g x ∂μ ≤ A ^ (1 / 2 : ℝ) * B := by
  obtain ⟨φ, hφ, hle, heq⟩ := exists_measurable_le_lintegral_eq μ fun x => f x * g x
  have hψ : Measurable fun x => φ x / f x := hφ.div hf
  have h1 : ∫⁻ x, φ x ∂μ = ∫⁻ x, (f * fun x => φ x / f x) x ∂μ := by
    refine lintegral_congr_ae (hf1.mono fun x hx => ?_)
    rw [Pi.mul_apply, ENNReal.mul_div_cancel hx.1 hx.2]
  have h2 : ∀ᵐ x ∂μ, φ x / f x ≤ g x := hf1.mono fun x hx => by
    refine ENNReal.div_le_of_le_mul ?_
    rw [mul_comm]; exact hle x
  rw [heq, h1]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.aemeasurable
    hψ.aemeasurable).trans (mul_le_mul' (ENNReal.rpow_le_rpow hA (by norm_num)) (le_trans ?_ hB))
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae (h2.mono fun x hx => ?_)) (by norm_num)
  exact ENNReal.rpow_le_rpow hx (by norm_num)

/-- The sum of the lower integrals is at most the lower integral of the sum. -/
theorem sum_lintegral_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst}
  {K U t : ℝ} {a c : (Fin d → ℤ) → Vec d}

/-- The samplewise properties that are used. -/
theorem ae_field (hE : E.IsEnvironment s K U) {c₁ : ℝ} (hc : s.c ≤ c₁) (hc₁ : 0 ≤ c₁) :
    ∀ᵐ x ∂E.law, IsNetworkField U c₁ E.rateBound (E.field x) (E.weights x) ∧
      ∀ y, contactArea d n ≤ E.mass x y := by
  filter_upwards [hE.isNetworkField, hE.isSpeedMass] with x h1 h2
  exact ⟨isNetworkField_mono h1 hc hc₁, h2.area_le⟩

/-- The mass term of one cell, summed over the terminals. -/
theorem sum_facePlace_ofReal (ht : 0 ≤ t) (x : Sample d S) (hm : ∀ y, contactArea d n ≤ E.mass x y)
    (w : Contact d n → ℝ) (z : Fin d → ℤ) :
    ∑ f : FacePlace d n, ENNReal.ofReal (t⁻¹ * E.mass x (z, f) * w (z, f) ^ 2) =
      ENNReal.ofReal (t⁻¹ * faceSum z fun y => E.mass x y * w y ^ 2) := by
  rw [faceSum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun f _ => ?_]
  · exact Finset.sum_congr rfl fun f _ => by simp only [mul_assoc]
  · exact mul_nonneg (inv_nonneg.2 ht)
      (mul_nonneg ((contactArea_pos d n).le.trans (hm _)) (sq_nonneg _))

/-- A partial sum of the local costs is at most the total cost. -/
theorem ofReal_sum_cost_le (x : Sample d S) (hA : ∀ z, IsNetwork (E.field x z))
    (hm : ∀ y, contactArea d n ≤ E.mass x y) (hU : 0 ≤ U) (ht : 0 < t)
    (Y : Finset (Fin d → ℤ)) :
    ENNReal.ofReal (∑ z ∈ Y,
      (Observation.flux a c).cost E.rateBound U t (E.field x) (E.mass x) z) ≤
      E.totalCost U t (Observation.flux a c) x := by
  rw [ENNReal.ofReal_sum_of_nonneg fun z _ => ?_]
  · exact ENNReal.sum_le_tsum Y
  · exact cost_nonneg hA hU ht (fun y => (contactArea_pos d n).le.trans (hm y)) z

/-- The mass terms of any set of cells are at most the total cost. -/
theorem sum_lintegral_le_totalCost (hE : E.IsEnvironment s K U) (hU : 0 ≤ U) (ht : 0 < t)
    (Z : Finset (Fin d → ℤ)) :
    ∑ z ∈ Z, ∫⁻ x, ∑ f : FacePlace d n, ENNReal.ofReal (t⁻¹ * E.mass x (z, f) *
        E.adjoint U t (Observation.flux a c) x (z, f) ^ 2) ∂E.law ≤
      ∫⁻ x, E.totalCost U t (Observation.flux a c) x ∂E.law := by
  refine (sum_lintegral_le _ _).trans (lintegral_mono_ae
    ((ae_field hE (le_max_left s.c 1) (zero_le_one.trans (le_max_right _ _))).mono fun x hx => ?_))
  have hnet : ∀ z, IsNetwork (E.field x z) := fun z => (hx.1.regular z).isNetwork
  have h2 : ∀ z, ∑ f : FacePlace d n, ENNReal.ofReal (t⁻¹ * E.mass x (z, f) *
        E.adjoint U t (Observation.flux a c) x (z, f) ^ 2) ≤
      ENNReal.ofReal ((Observation.flux a c).cost E.rateBound U t (E.field x) (E.mass x) z) := by
    intro z
    rw [sum_facePlace_ofReal ht.le x hx.2]
    exact ENNReal.ofReal_le_ofReal (faceSum_le_cost hnet hU _ rfl z)
  refine (Finset.sum_le_sum fun z _ => h2 z).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun z _ =>
    cost_nonneg hnet hU ht (fun y => (contactArea_pos d n).le.trans (hx.2 y)) z]
  exact ofReal_sum_cost_le x hnet hx.2 hU ht Z

/-- The source of an observation with data in a box has finite support. -/
theorem finite_source_flux (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ)
    {lo hi : Fin d → ℤ} (h : (Observation.flux a c).SupportedIn (Set.Icc lo hi)) :
    ((Observation.flux a c).source U A m).support.Finite := by
  refine (((Set.finite_Icc lo hi).prod (Set.finite_univ (α := Terminal d n))).image
    fun p => glue p.1 p.2).subset fun y hy => ?_
  change glueSum _ y ≠ 0 at hy
  rw [W3.glueSum_eq] at hy
  have h1 : ∀ (z' : Fin d → ℤ) (β : Terminal d n),
      ((A z')ᵀ *ᵥ cellFlatVolt (a z') +
        (√U)⁻¹ • flatCurrent (c z') : Terminal d n → ℝ) β ≠ 0 → z' ∈ Set.Icc lo hi := by
    intro z' β h2
    by_contra h3
    obtain ⟨h4, h5⟩ := h z' h3
    have h6 : cellFlatVolt (n := n) (0 : Vec d) = 0 := by
      funext x; simp [cellFlatVolt, vecDot]
    have h7 : flatCurrent (n := n) (0 : Vec d) = 0 := by
      funext x; simp [flatCurrent, vecDot]
    rw [h4, h5, h6, h7, mulVec_zero, smul_zero, add_zero] at h2
    exact h2 rfl
  by_cases h2 : ((A y.1)ᵀ *ᵥ cellFlatVolt (a y.1) +
      (√U)⁻¹ • flatCurrent (c y.1) : Terminal d n → ℝ) (W3.posTerm y) = 0
  · rw [h2, zero_add] at hy
    exact ⟨(W3.nextCell y, W3.negTerm y), ⟨h1 _ _ hy, Set.mem_univ _⟩, W3.glue_negTerm y⟩
  · exact ⟨(y.1, W3.posTerm y), ⟨h1 _ _ h2, Set.mem_univ _⟩, W3.glue_posTerm y⟩

/-- The mass term of a cell that is far from the data. -/
theorem lintegral_far_le (hd : 1 ≤ d) (hE : E.IsEnvironment s K U) (hK : 1 ≤ K)
    {c₁ cI : ℝ} {k₀ : ℕ} (hc : s.c ≤ c₁) (hc₁ : 0 ≤ c₁)
    (hcontr : ∀ (n : ℕ) (U κ₀ t D₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ)
      (m : Contact d n → ℝ), IsNetworkField U c₁ κ₀ A H → (∀ x, contactArea d n ≤ m x) →
      U ≤ t → 1 ≤ D₀ → ∀ (lo hi : Fin d → ℤ) (k : ℕ), D₀ * √t + k₀ ≤ k →
      let B₁ := Finset.Icc (fun i => lo i - (k : ℤ)) fun i => hi i + k
      let T : (Fin d → ℤ) → (Contact d n → ℝ) → ℝ := fun z w =>
        cellE A z w + t⁻¹ * ∑ a, m (glue z a) * cellVolt w z a ^ 2
      ∀ h : ℝ, (∀ z ∈ B₁, H z ≤ h) →
      ∀ A' ∈ ({A, fun z => (A z)ᵀ} : Set ((Fin d → ℤ) → CellMap d n)), ∀ w : Contact d n → ℝ,
        (∀ z ∈ B₁, ∀ a, (globalNet A').op w (glue z a) + t⁻¹ * m (glue z a) * w (glue z a) = 0) →
        ∑ z ∈ Finset.Icc lo hi, T z w ≤ cI * h ^ cI * D₀⁻¹ * ∑ z ∈ B₁, T z w)
    (hcI : 1 ≤ cI) (ht : 0 < t) (hUt : U ≤ t) {D₀ : ℝ} (hD : 1 ≤ D₀) {k J : ℕ} (hJ : 1 ≤ J)
    (hk : D₀ * √t + k₀ ≤ k) (z : Fin d → ℤ)
    (hdata : ∀ z' ∈ latticeBox (J * k + 1) z, a z' = 0 ∧ c z' = 0)
    {lo hi : Fin d → ℤ} (hsupp : (Observation.flux a c).SupportedIn (Set.Icc lo hi))
    {L C2 : ℝ} (hL : ((latticeBox (J * k) z).card : ℝ) ≤ L) (hL1 : 1 ≤ L)
    (h2 : lqNorm 2 (E.totalCost U t (Observation.flux a c)) E.law ≤ ENNReal.ofReal C2) :
    ∫⁻ x, ∑ f : FacePlace d n, ENNReal.ofReal (t⁻¹ * E.mass x (z, f) *
        E.adjoint U t (Observation.flux a c) x (z, f) ^ 2) ∂E.law ≤
      ENNReal.ofReal ((d + 1) * cI ^ J * (D₀⁻¹) ^ J *
        (L * (2 * K) ^ max (s.cH (cI * J * 2)) 0) * C2) := by
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  set e : ℝ := cI * J with he
  have he1 : 1 ≤ e := one_le_mul_of_one_le_of_one_le hcI (by exact_mod_cast hJ)
  set Y : Sample d S → ℝ≥0∞ := fun x =>
    (latticeBox (J * k) z).sup fun z' => ENNReal.ofReal (E.weights x z') ^ e with hY
  set q : ℝ := (d + 1) * cI ^ J * (D₀⁻¹) ^ J with hq
  have hq0 : 0 ≤ q := by
    have : 0 ≤ D₀⁻¹ := inv_nonneg.2 (by linarith)
    have : 0 ≤ cI := by linarith
    positivity
  have hmem : z ∈ latticeBox (J * k) z :=
    mem_latticeBox_iff.2 fun i => by rw [sub_self, abs_zero]; positivity
  have hae := ae_field hE hc hc₁
  have hbound : ∀ᵐ x ∂E.law, ∑ f : FacePlace d n, ENNReal.ofReal (t⁻¹ * E.mass x (z, f) *
        E.adjoint U t (Observation.flux a c) x (z, f) ^ 2) ≤
      ENNReal.ofReal q * (Y x * E.totalCost U t (Observation.flux a c) x) := by
    refine hae.mono fun x hx => ?_
    have hne : (latticeBox (J * k) z).Nonempty := ⟨z, hmem⟩
    obtain ⟨zm, hzm, hzm'⟩ := Finset.exists_mem_eq_sup' hne (E.weights x)
    have hmax : ∀ z' ∈ latticeBox (J * k) z, E.weights x z' ≤ E.weights x zm := fun z' hz' =>
      hzm' ▸ Finset.le_sup' (E.weights x) hz'
    set h := E.weights x zm with hh
    have hh1 : 1 ≤ h := hx.1.one_le_H zm
    have h1 := faceSum_le_of_far (t := t) (a := a) (cc := c) hd hcontr (by linarith) hx.1 hx.2
      hUt hD hk z hmax hdata (finite_source_flux (E.field x) (E.mass x) hsupp)
    rw [sum_facePlace_ofReal ht.le x hx.2]
    have h3 : (cI * h ^ cI * D₀⁻¹) ^ J = cI ^ J * h ^ e * (D₀⁻¹) ^ J := by
      rw [mul_pow, mul_pow, he, Real.rpow_mul (by linarith), Real.rpow_natCast]
    have h4 : ENNReal.ofReal (h ^ e) ≤ Y x := by
      rw [← ENNReal.ofReal_rpow_of_pos (by linarith : 0 < h)]
      exact Finset.le_sup (f := fun z' => ENNReal.ofReal (E.weights x z') ^ e) hzm
    have h5 := ofReal_sum_cost_le (t := t) (a := a) (c := c) x
      (fun z => (hx.1.regular z).isNetwork) hx.2
      (by linarith [hx.1.one_le_U] : 0 ≤ U) ht (latticeBox (J * k + 1) z)
    set Cs := ∑ z' ∈ latticeBox (J * k + 1) z,
      (Observation.flux a c).cost E.rateBound U t (E.field x) (E.mass x) z' with hCs
    have h6 : t⁻¹ * faceSum z (fun y => E.mass x y *
          E.adjoint U t (Observation.flux a c) x y ^ 2) ≤ q * (h ^ e * Cs) := by
      refine h1.trans_eq ?_
      rw [h3, hq]; ring
    refine (ENNReal.ofReal_le_ofReal h6).trans ?_
    rw [ENNReal.ofReal_mul hq0, ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]
    exact mul_le_mul' le_rfl (mul_le_mul' h4 h5)
  have hYm : Measurable Y := WalkW7.measurable_sup_weights hE _ _
  have hY1 : ∀ᵐ x ∂E.law, Y x ≠ 0 ∧ Y x ≠ ⊤ := by
    refine hae.mono fun x hx => ⟨?_, ?_⟩
    · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (E.weights x z) ^ e :=
        ENNReal.one_le_rpow (ENNReal.one_le_ofReal.2 (hx.1.one_le_H z)) (by linarith)
      have h2 : ENNReal.ofReal (E.weights x z) ^ e ≤ Y x :=
        Finset.le_sup (f := fun z' => ENNReal.ofReal (E.weights x z') ^ e) hmem
      exact (zero_lt_one.trans_le (h1.trans h2)).ne'
    · refine ((Finset.sup_lt_iff (show (⊥ : ℝ≥0∞) < ⊤ from ENNReal.zero_lt_top)).2
        fun z' _ => ?_).ne
      exact ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  have hY2 := WalkW7.lintegral_sup_weights_rpow_le hE hK (latticeBox (J * k) z) (a := e)
    (r := 2) he1 one_le_two
  have h3 := lintegral_mul_le_sq hYm hY1 hY2 h2
  refine (lintegral_mono_ae hbound).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl h3).trans ?_
  set M := max (s.cH (e * 2)) 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have h6 : 0 ≤ L * (2 * K) ^ M := mul_nonneg (by linarith) (Real.rpow_nonneg h2K0.le _)
  have h4 : ENNReal.ofReal ((latticeBox (J * k) z).card * (2 * K) ^ M) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (L * (2 * K) ^ M) := by
    have h5 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (L * (2 * K) ^ M) :=
      ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le hL1 (Real.one_le_rpow h2K1 hM0))
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg h2K0.le _))) (by norm_num)).trans ?_
    exact (ENNReal.rpow_le_rpow_of_exponent_le h5 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
      (ENNReal.rpow_one _)
  refine (mul_le_mul' le_rfl (mul_le_mul' h4 le_rfl)).trans_eq ?_
  rw [← ENNReal.ofReal_mul h6, ← ENNReal.ofReal_mul hq0, hq]
  congr 1; ring

end HDHC.K7
