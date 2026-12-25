module

public import HDHC.Defs.SanityLinear
public import HDHC.Defs.ThreeStart.Basic
public import HDHC.Defs.ThreeStart.Fields
public import HDHC.Proofs.Walk.EnvironmentTranspose
public import HDHC.Proofs.ThreeStart.IsotropicSamples.Bounds
public import HDHC.Proofs.Compact.CellSamples.Environment
public import HDHC.Proofs.Compact.TailFour.Long
public import HDHC.Proofs.Compact.SampleVarianceSplit

/-!
# The fields of the pair and the two samples

Used for `FieldMeans.Stmt` and `LongTail.Stmt`.

A mean of the two fields of `X_U` is, up to the error of (7.7), the sum of the cell samples of the
two solutions. The weight of a far cell is brought to the cell `C_0` by a shift of the sample.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.T5

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}
  {T Km : Mat d}

/-! ## The two orientations -/

theorem isMeanMatrix_transpose (hM : E.IsMeanMatrix U T Km) :
    E.transpose.IsMeanMatrix U T (-Km) := by
  have htt : E.transpose.transpose = E := by
    obtain ⟨law, map, weight, mass, rate⟩ := E
    simp [WalkEnv.transpose, transpose_transpose]
  refine ⟨hM.posDef, ?_, ?_, ?_, ?_⟩
  · rw [transpose_neg, hM.skew]
  · intro p u hu
    change ∫ x, cellMoment (E.transpose.physCurrent U u x 0) ∂E.law = _
    rw [hM.current_transpose p u hu, ← sub_eq_add_neg]
  · intro p u hu
    rw [htt] at hu ⊢
    change ∫ x, cellMoment (E.physCurrent U u x 0) ∂E.law = _
    rw [hM.current p u hu, sub_neg_eq_add]
  · intro E' hE' p u hu
    refine hM.energy E' ?_ p u hu
    rw [htt] at hE'
    rcases hE' with h | h
    · exact Or.inr h
    · exact Or.inl h

/-- The two half slopes share the form `𝒢_U`: `p₊ · T p₊ + p₋ · T p₋ = G_U / 2`. -/
theorem splitSlope_energy (hT : T.PosDef) (p q : Vec d) :
    splitSlope T Km p q 1 ⬝ᵥ T *ᵥ splitSlope T Km p q 1 +
      splitSlope T Km p q (-1) ⬝ᵥ T *ᵥ splitSlope T Km p q (-1) = meanForm T Km p q / 2 := by
  have hTs : Tᵀ = T := by
    have h := hT.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  set r : Vec d := q - Km *ᵥ p with hr
  set t : Vec d := T⁻¹ *ᵥ r with ht
  have hTt : T *ᵥ t = r := by
    rw [ht, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hT.isUnit), one_mulVec]
  have hrt : r ⬝ᵥ T⁻¹ *ᵥ r = t ⬝ᵥ T *ᵥ t := by
    rw [← ht, hTt, dotProduct_comm]
  have hsym : t ⬝ᵥ T *ᵥ p = p ⬝ᵥ T *ᵥ t := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hTs, dotProduct_comm]
  rw [meanForm, ← hr, hrt]
  simp only [splitSlope, ← hr, ← ht, one_smul, neg_one_smul, mulVec_smul, mulVec_add, mulVec_neg,
    smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, neg_dotProduct,
    dotProduct_neg, smul_eq_mul, hsym]
  ring

theorem form_nonneg (hT : T.PosDef) (p : Vec d) : 0 ≤ p ⬝ᵥ T *ᵥ p := by
  have h := hT.posSemidef.dotProduct_mulVec_nonneg p
  simpa using h

theorem meanForm_nonneg (hT : T.PosDef) (p q : Vec d) : 0 ≤ meanForm T Km p q :=
  add_nonneg (form_nonneg hT _) (by
    have h := hT.inv.posSemidef.dotProduct_mulVec_nonneg (q - Km *ᵥ p)
    simpa using h)

/-- Both solutions of `X_U` have at most the energy `𝒢_U = G_U / √U`. -/
theorem meanEnergy_le (hU : 1 ≤ U) (hM : E.IsMeanMatrix U T Km) {b : BlockVec d}
    {u₁ u₂ : Sample d S → Contact d n → ℝ} (hu : E.IsMinPair U T Km b u₁ u₂) :
    E.meanEnergy u₁ ≤ ENNReal.ofReal (meanForm T Km b.1 b.2 / √U) ∧
      E.transpose.meanEnergy u₂ ≤ ENNReal.ofReal (meanForm T Km b.1 b.2 / √U) := by
  have hsU : (0 : ℝ) < √U := Real.sqrt_pos.2 (by linarith)
  have hsum := splitSlope_energy (Km := Km) hM.posDef b.1 b.2
  have h0 := meanForm_nonneg (Km := Km) hM.posDef b.1 b.2
  have h1 := form_nonneg hM.posDef (splitSlope T Km b.1 b.2 1)
  have h2 := form_nonneg hM.posDef (splitSlope T Km b.1 b.2 (-1))
  have key : ∀ (e : ℝ≥0∞) (x : ℝ), x ≤ meanForm T Km b.1 b.2 →
      ENNReal.ofReal x = ENNReal.ofReal (√U) * e →
      e ≤ ENNReal.ofReal (meanForm T Km b.1 b.2 / √U) := by
    intro e x hx he
    have h : ENNReal.ofReal (√U) * e ≤
        ENNReal.ofReal (√U) * ENNReal.ofReal (meanForm T Km b.1 b.2 / √U) := by
      rw [← he, ← ENNReal.ofReal_mul hsU.le, mul_div_cancel₀ _ hsU.ne']
      exact ENNReal.ofReal_le_ofReal hx
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hsU).ne' ENNReal.ofReal_ne_top).1 h
  exact ⟨key _ _ (by linarith) (hM.energy E (Or.inl rfl) _ _ hu.forward),
    key _ _ (by linarith) (hM.energy E.transpose (Or.inr rfl) _ _ hu.adjoint)⟩

/-! ## The kernel on the cells -/

/-- The weight of the cell `z` in the sum that replaces the mean at `y`, (7.7). -/
@[expose] noncomputable def cellKernel (χ : Vec d → ℝ) (L : Mat d) (y : Vec d) :
    (Fin d → ℤ) → ℝ := fun z => L.det⁻¹ * χ (L⁻¹ *ᵥ (y - intVec z))

theorem exists_finset_cellKernel {χ : Vec d → ℝ} (hχ : IsKernel 2 χ) {L : Mat d} (hL : L.PosDef)
    (hr : HasRadiusGE L 1) (y : Vec d) :
    ∃ Z : Finset (Fin d → ℤ), ∀ z ∉ Z, cellKernel χ L y z = 0 := by
  obtain ⟨Z, -, hZ⟩ := K7.exists_ellipsoid_cells L y
  refine ⟨Z, fun z hz => ?_⟩
  by_contra h
  obtain ⟨w, hw, hzw⟩ := (K7.ellipsoidWeight_bounds hχ hL hr y ∅ (cellKernel χ L y)
    fun _ => rfl).1 z h
  exact hz (hZ z w hw hzw)

/-! ## The pointwise splitting -/

private theorem normSq_add_le (a b : Vec d) :
    vecNormSq (a + b) ≤ 2 * (vecNormSq a + vecNormSq b) := by
  unfold vecNormSq vecDot
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.add_apply]
  nlinarith [sq_nonneg (a i - b i)]

private theorem normSq_sub_le (a b : Vec d) :
    vecNormSq (a - b) ≤ 2 * (vecNormSq a + vecNormSq b) := by
  have h := normSq_add_le a (-b)
  rw [← sub_eq_add_neg] at h
  have e : vecNormSq (-b) = vecNormSq b := by simp [vecNormSq, vecDot]
  rwa [e] at h

private theorem cellMoment_sub (h k : Terminal d n → ℝ) :
    cellMoment (h - k) = cellMoment h - cellMoment k := by
  funext i
  simp only [cellMoment, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- The distance of the means of the two fields to the sums of the cell samples. -/
@[expose] noncomputable def sampleError (E : WalkEnv d n S) (U : ℝ) (ρ : Vec d → ℝ)
    (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (χ : Vec d → ℝ) (L : Mat d)
    (y : Vec d) (x : Sample d S) : ℝ≥0∞ :=
  ENNReal.ofReal (vecNormSq (kernelMean χ L (gradField b.1 (u₁ x + u₂ x)) y -
      ∑' z, cellKernel χ L y z • (cellSlope (cellVolt (u₁ x + u₂ x) z) - b.1))) +
    ENNReal.ofReal (vecNormSq (kernelMean χ L
        (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) y -
      ∑' z, cellKernel χ L y z • (cellMoment (E.pairCurrent U u₁ u₂ x z) - b.2)))

theorem fieldSq_le (hM : E.IsMeanMatrix U T Km) (ρ : Vec d → ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (χ : Vec d → ℝ) (L : Mat d) (y : Vec d)
    (hfin : ∃ Z : Finset (Fin d → ℤ), ∀ z ∉ Z, cellKernel χ L y z = 0) (x : Sample d S) :
    ENNReal.ofReal (E.fieldSq U ρ b u₁ u₂ χ L y x) ≤
      2 * sampleError E U ρ b u₁ u₂ χ L y x +
        4 * (ENNReal.ofReal (E.momentError U (T + Km) (splitSlope T Km b.1 b.2 1) u₁
              (cellKernel χ L y) x) +
          ENNReal.ofReal (E.transpose.momentError U (T + -Km) (splitSlope T Km b.1 b.2 (-1)) u₂
              (cellKernel χ L y) x)) := by
  obtain ⟨Z, hZ⟩ := hfin
  set p₁ := splitSlope T Km b.1 b.2 1 with hp₁
  set p₂ := splitSlope T Km b.1 b.2 (-1) with hp₂
  set ψ := cellKernel χ L y with hψ
  have hsum : ∀ f : (Fin d → ℤ) → Vec d, ∑' z, ψ z • f z = ∑ z ∈ Z, ψ z • f z := fun f =>
    tsum_eq_sum fun z hz => by rw [hZ z hz, zero_smul]
  have hb₁ : b.1 = p₁ + p₂ := by
    rw [hp₁, hp₂]
    unfold splitSlope
    module
  have hb₂ : b.2 = (T + Km) *ᵥ p₁ - (T + -Km) *ᵥ p₂ := by
    set r : Vec d := b.2 - Km *ᵥ b.1 with hr
    have hTt : T *ᵥ (T⁻¹ *ᵥ r) = r := by
      rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hM.posDef.isUnit),
        one_mulVec]
    have h1 : p₁ - p₂ = T⁻¹ *ᵥ r := by
      rw [hp₁, hp₂]
      unfold splitSlope
      rw [← hr]
      module
    have h2 : (T + Km) *ᵥ p₁ - (T + -Km) *ᵥ p₂ = T *ᵥ (p₁ - p₂) + Km *ᵥ (p₁ + p₂) := by
      simp only [add_mulVec, neg_mulVec, mulVec_sub, mulVec_add]
      abel
    rw [h2, h1, hTt, ← hb₁, hr, sub_add_cancel]
  set X₁ : Vec d := ∑' z, ψ z • (cellSlope (cellVolt (u₁ x) z) - p₁) with hX₁
  set X₂ : Vec d := ∑' z, ψ z • (cellSlope (cellVolt (u₂ x) z) - p₂) with hX₂
  set Y₁ : Vec d := ∑' z, ψ z • (cellMoment (E.physCurrent U u₁ x z) - (T + Km) *ᵥ p₁) with hY₁
  set Y₂ : Vec d := ∑' z, ψ z • (cellMoment (E.transpose.physCurrent U u₂ x z) -
    (T + -Km) *ᵥ p₂) with hY₂
  have hS₁ : ∑' z, ψ z • (cellSlope (cellVolt (u₁ x + u₂ x) z) - b.1) = X₁ + X₂ := by
    rw [hX₁, hX₂, hsum, hsum, hsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h : cellSlope (cellVolt (u₁ x + u₂ x) z) =
        cellSlope (cellVolt (u₁ x) z) + cellSlope (cellVolt (u₂ x) z) := by
      funext i
      simp only [cellSlope, cellVolt, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [h, hb₁]
    module
  have hS₂ : ∑' z, ψ z • (cellMoment (E.pairCurrent U u₁ u₂ x z) - b.2) = Y₁ - Y₂ := by
    rw [hY₁, hY₂, hsum, hsum, hsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h : cellMoment (E.pairCurrent U u₁ u₂ x z) =
        cellMoment (E.physCurrent U u₁ x z) - cellMoment (E.transpose.physCurrent U u₂ x z) :=
      cellMoment_sub _ _
    rw [h, hb₂]
    module
  set F : Vec d := kernelMean χ L (gradField b.1 (u₁ x + u₂ x)) y with hF
  set J : Vec d := kernelMean χ L (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) y with hJ
  have hfield : E.fieldSq U ρ b u₁ u₂ χ L y x = vecNormSq F + vecNormSq J := rfl
  have hFle : vecNormSq F ≤
      2 * vecNormSq (F - (X₁ + X₂)) + 4 * (vecNormSq X₁ + vecNormSq X₂) := by
    have h1 := normSq_add_le (F - (X₁ + X₂)) (X₁ + X₂)
    rw [sub_add_cancel] at h1
    linarith [normSq_add_le X₁ X₂]
  have hJle : vecNormSq J ≤
      2 * vecNormSq (J - (Y₁ - Y₂)) + 4 * (vecNormSq Y₁ + vecNormSq Y₂) := by
    have h1 := normSq_add_le (J - (Y₁ - Y₂)) (Y₁ - Y₂)
    rw [sub_add_cancel] at h1
    linarith [normSq_sub_le Y₁ Y₂]
  have h₁ : E.momentError U (T + Km) p₁ u₁ ψ x = vecNormSq X₁ + vecNormSq Y₁ := rfl
  have h₂ : E.transpose.momentError U (T + -Km) p₂ u₂ ψ x = vecNormSq X₂ + vecNormSq Y₂ := rfl
  have herr : sampleError E U ρ b u₁ u₂ χ L y x =
      ENNReal.ofReal (vecNormSq (F - (X₁ + X₂))) +
        ENNReal.ofReal (vecNormSq (J - (Y₁ - Y₂))) := by
    rw [sampleError, ← hψ, hS₁, hS₂]
  have n0 : ∀ v : Vec d, 0 ≤ vecNormSq v := fun v => vecNormSq_nonneg v
  rw [herr, hfield, h₁, h₂, ← ENNReal.ofReal_add (n0 _) (n0 _),
    ← ENNReal.ofReal_add (add_nonneg (n0 _) (n0 _)) (add_nonneg (n0 _) (n0 _)),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add
      (mul_nonneg zero_le_two (add_nonneg (n0 _) (n0 _)))
      (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (n0 _) (n0 _))
        (add_nonneg (n0 _) (n0 _))))]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ## Measurability -/

private theorem measurable_normSq {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Vec d}
    (h : ∀ i, Measurable fun x => X x i) : Measurable fun x => vecNormSq (X x) := by
  unfold vecNormSq vecDot
  exact Finset.measurable_sum _ fun i _ => (h i).mul (h i)

theorem measurable_momentError {D₀ : Mat d} {p : Vec d} {u : Sample d S → Contact d n → ℝ}
    (hu : E.IsSolution U p u) {θ : (Fin d → ℤ) → ℝ}
    (hθ : ∃ Z : Finset (Fin d → ℤ), ∀ z ∉ Z, θ z = 0) :
    Measurable fun x => E.momentError U D₀ p u θ x := by
  obtain ⟨Z, hZ⟩ := hθ
  have hsum : ∀ f : (Fin d → ℤ) → Vec d, ∑' z, θ z • f z = ∑ z ∈ Z, θ z • f z := fun f =>
    tsum_eq_sum fun z hz => by rw [hZ z hz, zero_smul]
  unfold WalkEnv.momentError
  simp only [hsum]
  refine (measurable_normSq fun i => ?_).add (measurable_normSq fun i => ?_)
  · simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cellSlope, cellVolt]
    refine Finset.measurable_sum _ fun z _ => Measurable.const_mul ?_ _
    exact (Finset.measurable_sum _ fun a _ => (hu.measurable_volt _).const_mul _).sub_const _
  · simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cellMoment]
    refine Finset.measurable_sum _ fun z _ => Measurable.const_mul ?_ _
    exact (Finset.measurable_sum _ fun a _ =>
      (hu.measurable_current _ _).const_mul _).sub_const _

/-! ## The shift of the sample -/

private theorem cellSlope_congr_diff {v w : Terminal d n → ℝ}
    (h : ∀ a a', v a - v a' = w a - w a') : cellSlope v = cellSlope w := by
  rcases isEmpty_or_nonempty (Terminal d n) with he | ⟨⟨a₀⟩⟩
  · rw [Subsingleton.elim v w]
  · have e : v = fun a => w a + (v a₀ - w a₀) := by
      funext a
      linarith [h a a₀]
    rw [e, IsotropicT1.cellSlope_add_const]

/-- The averages of the shifted sample are the averages with the shifted weights. -/
theorem ae_momentError_shift {D₀ : Mat d} {p : Vec d} {u : Sample d S → Contact d n → ℝ}
    (hu : E.IsSolution U p u) (ψ : (Fin d → ℤ) → ℝ) (z₀ : Fin d → ℤ) :
    ∀ᵐ x ∂E.law, E.momentError U D₀ p u (fun w => ψ (w + z₀)) (shiftSample z₀ x) =
      E.momentError U D₀ p u ψ x := by
  filter_upwards [hu.volt_diff z₀, hu.current_stationary z₀] with x hv hc
  have hglue : ∀ (w : Fin d → ℤ) (a : Terminal d n),
      shiftContact z₀ (glue w a) = glue (w + z₀) a := by
    intro w a
    refine Prod.ext ?_ rfl
    change (if a.positive then w else w - Pi.single a.dir 1) + z₀ =
      if a.positive then w + z₀ else w + z₀ - Pi.single a.dir 1
    split_ifs <;> abel
  have hslope : ∀ w : Fin d → ℤ, cellSlope (cellVolt (u (shiftSample z₀ x)) w) =
      cellSlope (cellVolt (u x) (w + z₀)) := fun w =>
    cellSlope_congr_diff fun a a' => by
      simp only [cellVolt]
      rw [hv (glue w a) (glue w a'), hglue, hglue]
  have hcur : ∀ w : Fin d → ℤ, E.physCurrent U u (shiftSample z₀ x) w =
      E.physCurrent U u x (w + z₀) := fun w => funext fun a => hc w a
  have hsum : ∀ f : (Fin d → ℤ) → Vec d, ∑' w, ψ (w + z₀) • f (w + z₀) = ∑' v, ψ v • f v :=
    fun f => (Equiv.addRight z₀).tsum_eq fun v => ψ v • f v
  unfold WalkEnv.momentError
  simp only [hslope, hcur]
  rw [hsum fun v => cellSlope (cellVolt (u x) v) - p,
    hsum fun v => cellMoment (E.physCurrent U u x v) - D₀ *ᵥ p]

/-- The weight of the far cell `z₀` is brought to the cell `C_0`. -/
theorem lintegral_momentError_shift {S : Type} [MeasurableSpace S] {E : WalkEnv 3 n S}
    (hE : E.IsEnvironment s K U) {D₀ : Mat 3} {p : Vec 3} {u : Sample 3 S → Contact 3 n → ℝ}
    (hu : E.IsSolution U p u) (ψ : (Fin 3 → ℤ) → ℝ) (z₀ : Fin 3 → ℤ) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ x, ENNReal.ofReal (E.weights x z₀ ^ a * E.momentError U D₀ p u ψ x) ∂E.law =
      ∫⁻ x, E.nearWeight 0 x ^ a *
        ENNReal.ofReal (E.momentError U D₀ p u (fun w => ψ (w + z₀)) x) ∂E.law := by
  let e : Sample 3 S ≃ᵐ Sample 3 S :=
    { toFun := shiftSample z₀
      invFun := shiftSample (-z₀)
      left_inv := fun x => funext fun w => by simp [shiftSample]
      right_inv := fun x => funext fun w => by simp [shiftSample]
      measurable_toFun := Measurable.of_eval fun _ => measurable_pi_apply _
      measurable_invFun := Measurable.of_eval fun _ => measurable_pi_apply _ }
  have hmp : MeasurePreserving (shiftSample z₀) E.law E.law :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _, hE.stationary z₀⟩
  rw [← hmp.lintegral_comp_emb e.measurableEmbedding
    (fun x => E.nearWeight 0 x ^ a *
      ENNReal.ofReal (E.momentError U D₀ p u (fun w => ψ (w + z₀)) x))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_momentError_shift (D₀ := D₀) hu ψ z₀, hE.isNetworkField] with x hx hn
  have hw : 0 ≤ E.weights x z₀ := zero_le_one.trans (hn.one_le_H z₀)
  rw [hx, IsotropicT1.nearWeight_zero, IsotropicT1.weights_shift,
    ENNReal.ofReal_rpow_of_nonneg hw ha, ← ENNReal.ofReal_mul (Real.rpow_nonneg hw _)]

/-! ## The second moment of the fields -/

/-- The weighted second moment of a mean of the two fields is at most twice that of the error of
(7.7) and four times those of the samples of the two solutions, with the weight at `C_0`. -/
theorem fieldMean_le {S : Type} [MeasurableSpace S] {E : WalkEnv 3 n S}
    (hE : E.IsEnvironment s K U) {T Km : Mat 3} (hM : E.IsMeanMatrix U T Km) {b : BlockVec 3}
    {u₁ u₂ : Sample 3 S → Contact 3 n → ℝ} (hu : E.IsMinPair U T Km b u₁ u₂)
    (ρ : Vec 3 → ℝ) (χ : Vec 3 → ℝ) (L : Mat 3) (y : Vec 3)
    (hfin : ∃ Z : Finset (Fin 3 → ℤ), ∀ z ∉ Z, cellKernel χ L y z = 0) (z₀ : Fin 3 → ℤ)
    {a : ℝ} (ha : 0 ≤ a) :
    E.fieldMean U ρ b u₁ u₂ χ L a y z₀ ≤
      2 * ∫⁻ x, ENNReal.ofReal (E.weight (x z₀) ^ a) * sampleError E U ρ b u₁ u₂ χ L y x ∂E.law +
        4 * ((∫⁻ x, E.nearWeight 0 x ^ a * ENNReal.ofReal (E.momentError U (T + Km)
              (splitSlope T Km b.1 b.2 1) u₁ (fun w => cellKernel χ L y (w + z₀)) x) ∂E.law) +
          ∫⁻ x, E.transpose.nearWeight 0 x ^ a * ENNReal.ofReal (E.transpose.momentError U
              (T + -Km) (splitSlope T Km b.1 b.2 (-1)) u₂
              (fun w => cellKernel χ L y (w + z₀)) x) ∂E.transpose.law) := by
  have hEt := (EnvironmentTranspose.proof 3 n s S E K U hE).1
  set p₁ := splitSlope T Km b.1 b.2 1 with hp₁
  set p₂ := splitSlope T Km b.1 b.2 (-1) with hp₂
  set ψ := cellKernel χ L y with hψ
  rw [← lintegral_momentError_shift (D₀ := T + Km) hE hu.forward ψ z₀ ha,
    ← lintegral_momentError_shift (D₀ := T + -Km) hEt hu.adjoint ψ z₀ ha]
  have hw : Measurable fun x : Sample 3 S => E.weight (x z₀) ^ a :=
    (hE.measurable_weight.comp (measurable_pi_apply z₀)).pow_const a
  set M₁ : Sample 3 S → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (E.weights x z₀ ^ a * E.momentError U (T + Km) p₁ u₁ ψ x) with hM₁
  set M₂ : Sample 3 S → ℝ≥0∞ := fun x => ENNReal.ofReal
    (E.transpose.weights x z₀ ^ a * E.transpose.momentError U (T + -Km) p₂ u₂ ψ x) with hM₂
  have hm₁ : Measurable M₁ := (hw.mul (measurable_momentError hu.forward hfin)).ennreal_ofReal
  have hm₂ : Measurable M₂ := (hw.mul (measurable_momentError hu.adjoint hfin)).ennreal_ofReal
  change E.fieldMean U ρ b u₁ u₂ χ L a y z₀ ≤ _ + 4 * ((∫⁻ x, M₁ x ∂E.law) + ∫⁻ x, M₂ x ∂E.law)
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h4 : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [← lintegral_add_left hm₁, ← lintegral_const_mul' _ _ h2,
    ← lintegral_const_mul' _ _ h4,
    ← lintegral_add_right _ ((show Measurable fun x => M₁ x + M₂ x from hm₁.add hm₂).const_mul 4)]
  refine lintegral_mono_ae ?_
  filter_upwards [hE.isNetworkField] with x hn
  have hw0 : 0 ≤ E.weights x z₀ ^ a := Real.rpow_nonneg (zero_le_one.trans (hn.one_le_H z₀)) _
  have h := mul_le_mul_right (fieldSq_le hM ρ b u₁ u₂ χ L y hfin x)
    (ENNReal.ofReal (E.weights x z₀ ^ a))
  rw [← ENNReal.ofReal_mul hw0] at h
  refine h.trans_eq ?_
  have e₁ : M₁ x = ENNReal.ofReal (E.weights x z₀ ^ a) *
      ENNReal.ofReal (E.momentError U (T + Km) p₁ u₁ ψ x) := ENNReal.ofReal_mul hw0
  have e₂ : M₂ x = ENNReal.ofReal (E.weights x z₀ ^ a) *
      ENNReal.ofReal (E.transpose.momentError U (T + -Km) p₂ u₂ ψ x) := ENNReal.ofReal_mul hw0
  rw [e₁, e₂, show E.weight (x z₀) = E.weights x z₀ from rfl]
  ring

end HDHC.T5
