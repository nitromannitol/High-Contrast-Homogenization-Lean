module

public import HDHC.Statements.Exterior.BlockProjection
public import HDHC.Proofs.Walk.RecordCondIndep
public import HDHC.Proofs.Exterior.BlockCount.Means
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Projection on one block with others given

Target `BlockProjection.Stmt`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.X10

section CS

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem ofReal_sq_eq (x : ℝ) : ENNReal.ofReal (x ^ 2) = ‖x‖ₑ ^ (2 : ℝ) := by
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg x), ← Real.enorm_eq_ofReal_abs,
    ← ENNReal.rpow_natCast]
  norm_num

/-- Cauchy-Schwarz for the numbers `∫⁻ ofReal f²`. -/
theorem cs {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ENNReal.ofReal (∫ x, f x * g x ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.enorm hg.enorm
  simp only [ofReal_sq_eq]
  refine le_trans ?_ h
  calc ENNReal.ofReal (∫ x, f x * g x ∂μ) ≤ ‖∫ x, f x * g x ∂μ‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ x, ‖f x * g x‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ = _ := by simp only [enorm_mul, Pi.mul_apply]

theorem imul {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ := hf.integrable_mul hg

/-- Pythagoras. -/
theorem lintegral_sum_sq {κ : Type*} (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ j ∈ s, MemLp (f j) 2 μ)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ x, f i x * f j x ∂μ = 0) :
    ∫⁻ x, ENNReal.ofReal ((∑ j ∈ s, f j x) ^ 2) ∂μ =
      ∑ j ∈ s, ∫⁻ x, ENNReal.ofReal (f j x ^ 2) ∂μ := by
  have h1 : ∀ j ∈ s, ∫⁻ x, ENNReal.ofReal (f j x ^ 2) ∂μ = ENNReal.ofReal (∫ x, f j x ^ 2 ∂μ) :=
    fun j hj => (ofReal_integral_eq_lintegral_ofReal (hf j hj).integrable_sq
      (Filter.Eventually.of_forall fun x => sq_nonneg _)).symm
  have hs : MemLp (fun x => ∑ j ∈ s, f j x) 2 μ := memLp_finsetSum s hf
  rw [Finset.sum_congr rfl h1, ← ENNReal.ofReal_sum_of_nonneg
      fun j _ => integral_nonneg fun x => sq_nonneg _,
    ← ofReal_integral_eq_lintegral_ofReal hs.integrable_sq
      (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  congr 1
  simp only [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj =>
    imul (hf i hi) (hf j hj)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j hj => imul (hf i hi) (hf j hj)]
  exact Finset.sum_eq_single_of_mem i hi fun j hj hne => ho i hi j hj hne.symm

end CS

variable {I J Ξ : Type} [Countable I] [Fintype J] [DecidableEq J] [MeasurableSpace Ξ]
  {S : I → Type} [∀ i, MeasurableSpace (S i)]
  {b : I → J} {ν : Measure Ξ} [IsProbabilityMeasure ν] {Q : Measure (∀ i, S i)}
  [IsProbabilityMeasure Q]

omit [Countable I] in
/-- `L¹` contraction. -/
theorem integral_abs_blockMean_le
    (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q) (D : Finset J)
    {f : (∀ i, S i) → ℝ} (hfm : Measurable f) (hf : MemLp f 2 Q) :
    ∫ x, |blockMean b Q D f x| ∂Q ≤ ∫ x, |f x| ∂Q := by
  have h := integral_mul_blockMean hb D (u := fun _ => 1) (G := fun x => |f x|) (fun _ _ => rfl)
    (by simpa using (hf.integrable one_le_two).abs)
  simp only [one_mul] at h
  rw [h]
  refine integral_mono (((memLp_blockMean hb D hfm hf).integrable one_le_two).abs)
    ((memLp_blockMean hb D (continuous_abs.measurable.comp hfm) hf.abs).integrable one_le_two)
    fun x => ?_
  exact abs_integral_le_integral_abs

omit [Fintype J] [DecidableEq J] in
/-- The σ-field of the record and the blocks in `D`. -/
theorem recPair_le (P : Procedure Ξ S) (D : Finset J) :
    Measurable (fun p : Ξ × (∀ i, S i) =>
      (P.recordMap p, restrictTo (S := S) (b ⁻¹' (D : Set J)) p.2)) :=
  (RecordW1.measurable_recordMap P).prodMk
    ((RecordW1.measurable_restrictTo _).comp measurable_snd)

/-- The explicit version of `𝔼[f | 𝓡, X_D]`. -/
@[expose] noncomputable def expl (b : I → J) (η : Kernel (Record Ξ S) (∀ i, S i)) (D : Finset J)
    (f : (∀ i, S i) → ℝ) (q : Record Ξ S × (∀ i, S i)) : ℝ := blockMean b (η q.1) D f q.2

omit [Countable I] [Fintype J] in
theorem measurable_expl (η : Kernel (Record Ξ S) (∀ i, S i)) [IsMarkovKernel η] (D : Finset J)
    {f : (∀ i, S i) → ℝ} (hf : Measurable f) : Measurable (expl b η D f) := by
  have h : StronglyMeasurable fun r : (Record Ξ S × (∀ i, S i)) × (∀ i, S i) =>
      f (mergeBlocks b D r.1.2 r.2) :=
    (hf.comp ((measurable_merge b D).comp
      (measurable_fst.snd.prodMk measurable_snd))).stronglyMeasurable
  have := h.integral_kernel_prod_right' (κ := η.comap Prod.fst measurable_fst)
  exact this.measurable

omit [Fintype J] [Countable I] in
/-- It is a function of the record and `X_D`. -/
theorem aesm_expl (P : Procedure Ξ S) (η : Kernel (Record Ξ S) (∀ i, S i)) [IsMarkovKernel η]
    [Nonempty (∀ i, S i)]
    (D : Finset J) {f : (∀ i, S i) → ℝ} (hf : Measurable f) :
    StronglyMeasurable[MeasurableSpace.comap
      (fun p => (P.recordMap p, restrictTo (S := S) (b ⁻¹' (D : Set J)) p.2)) inferInstance]
      fun p : Ξ × (∀ i, S i) => expl b η D f (P.recordMap p, p.2) := by
  obtain ⟨x₀⟩ : Nonempty (∀ i, S i) := inferInstance
  let gl : (∀ i : (b ⁻¹' (D : Set J) : Set I), S i) → ∀ i, S i := fun r i =>
    if h : b i ∈ D then r ⟨i, h⟩ else x₀ i
  have hgl : Measurable gl := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : b i ∈ D
    · simp only [gl, h, dite_true]
      exact measurable_pi_apply _
    · simp only [gl, h, dite_false]
      exact measurable_const
  have hm : Measurable fun q : Record Ξ S × (∀ i : (b ⁻¹' (D : Set J) : Set I), S i) =>
      expl b η D f (q.1, gl q.2) :=
    (measurable_expl η D hf).comp (measurable_fst.prodMk (hgl.comp measurable_snd))
  have e : (fun p : Ξ × (∀ i, S i) => expl b η D f (P.recordMap p, p.2)) =
      (fun q : Record Ξ S × (∀ i : (b ⁻¹' (D : Set J) : Set I), S i) =>
        expl b η D f (q.1, gl q.2)) ∘
        fun p => (P.recordMap p, restrictTo (S := S) (b ⁻¹' (D : Set J)) p.2) := by
    funext p
    simp only [expl, blockMean, Function.comp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have : mergeBlocks b D p.2 y =
        mergeBlocks b D (gl (restrictTo (S := S) (b ⁻¹' (D : Set J)) p.2)) y := by
      funext i
      by_cases h : b i ∈ D <;> simp [mergeBlocks, gl, h, restrictTo]
    simp only [this]
  rw [e]
  exact (hm.comp (comap_measurable _)).stronglyMeasurable

section Kernel

variable {P : Procedure Ξ S} {η : Kernel (Record Ξ S) (∀ i, S i)} [IsMarkovKernel η]

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure Q] [IsMarkovKernel η] in
/-- The law of the record and the array. -/
theorem integral_law (hlaw : (((ν.prod Q).map P.recordMap) ⊗ₘ η) =
      (ν.prod Q).map (fun p => (P.recordMap p, p.2)))
    {f : Record Ξ S × (∀ i, S i) → ℝ} (hf : Measurable f) :
    ∫ p, f (P.recordMap p, p.2) ∂ν.prod Q = ∫ q, f q ∂(((ν.prod Q).map P.recordMap) ⊗ₘ η) := by
  rw [hlaw, integral_map ((RecordW1.measurable_recordMap P).prodMk measurable_snd).aemeasurable
    hf.aestronglyMeasurable]

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure Q] [IsMarkovKernel η] in
theorem integrable_law (hlaw : (((ν.prod Q).map P.recordMap) ⊗ₘ η) =
      (ν.prod Q).map (fun p => (P.recordMap p, p.2)))
    {f : Record Ξ S × (∀ i, S i) → ℝ} (hf : Measurable f) :
    Integrable (fun p => f (P.recordMap p, p.2)) (ν.prod Q) ↔
      Integrable f (((ν.prod Q).map P.recordMap) ⊗ₘ η) := by
  rw [hlaw, integrable_map_measure hf.aestronglyMeasurable
    ((RecordW1.measurable_recordMap P).prodMk measurable_snd).aemeasurable]
  rfl

/-- A square integrable function of the array is square integrable for almost every conditional
law. -/
theorem memLp_kernel (hlaw : (((ν.prod Q).map P.recordMap) ⊗ₘ η) =
      (ν.prod Q).map (fun p => (P.recordMap p, p.2)))
    {f : (∀ i, S i) → ℝ} (hfm : Measurable f) (hf : MemLp f 2 Q) :
    ∀ᵐ w ∂(ν.prod Q).map P.recordMap, MemLp f 2 (η w) := by
  have h1 : Integrable (fun p : Ξ × (∀ i, S i) => f p.2 ^ 2) (ν.prod Q) :=
    hf.integrable_sq.comp_snd ν
  have h2 := (integrable_law hlaw (f := fun q => f q.2 ^ 2)
    ((hfm.comp measurable_snd).pow_const 2)).1 h1
  filter_upwards [((Measure.integrable_compProd_iff h2.aestronglyMeasurable).1 h2).1] with w hw
  exact (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).2 hw

/-- `recordPart` is the explicit function. -/
theorem recordPart_ae (hlaw : (((ν.prod Q).map P.recordMap) ⊗ₘ η) =
      (ν.prod Q).map (fun p => (P.recordMap p, p.2)))
    (hind : ∀ᵐ w ∂(ν.prod Q).map P.recordMap,
      iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) (η w))
    (D : Finset J) {f : (∀ i, S i) → ℝ} (hfm : Measurable f) (hf : MemLp f 2 Q) :
    (fun p : Ξ × (∀ i, S i) => expl b η D f (P.recordMap p, p.2)) =ᵐ[ν.prod Q]
      (ν.prod Q)[fun p => f p.2 | MeasurableSpace.comap
        (fun p => (P.recordMap p, restrictTo (S := S) (b ⁻¹' (D : Set J)) p.2)) inferInstance] := by
  have hW := RecordW1.measurable_recordMap P
  have : Nonempty (∀ i, S i) := nonempty_of_isProbabilityMeasure Q
  have : IsProbabilityMeasure ((ν.prod Q).map P.recordMap) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have hem := measurable_expl (b := b) η D hfm
  have hfi : Integrable (fun p : Ξ × (∀ i, S i) => f p.2) (ν.prod Q) :=
    (hf.integrable one_le_two).comp_snd ν
  have hfi' := (integrable_law hlaw (f := fun q => f q.2) (hfm.comp measurable_snd)).1 hfi
  have hgi' : Integrable (expl b η D f) (((ν.prod Q).map P.recordMap) ⊗ₘ η) := by
    refine (Measure.integrable_compProd_iff hem.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hind, memLp_kernel hlaw hfm hf] with w h1 h2
      exact (memLp_blockMean h1 D hfm h2).integrable one_le_two
    · refine ((Measure.integrable_compProd_iff hfi'.aestronglyMeasurable).1 hfi').2.mono'
        (hem.norm.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable ?_
      filter_upwards [hind, memLp_kernel hlaw hfm hf] with w h1 h2
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact integral_abs_blockMean_le h1 D hfm h2
  have hgi := (integrable_law hlaw hem).2 hgi'
  refine ae_eq_condExp_of_forall_setIntegral_eq (recPair_le P D).comap_le hfi
    (fun s _ _ => hgi.integrableOn) ?_ (aesm_expl P η D hfm).aestronglyMeasurable
  rintro s ⟨T, hT, rfl⟩ -
  have hr : Measurable fun q : Record Ξ S × (∀ i, S i) =>
      (q.1, restrictTo (S := S) (b ⁻¹' (D : Set J)) q.2) :=
    measurable_fst.prodMk ((RecordW1.measurable_restrictTo _).comp measurable_snd)
  let T' : Set (Record Ξ S × (∀ i, S i)) :=
    (fun q => (q.1, restrictTo (S := S) (b ⁻¹' (D : Set J)) q.2)) ⁻¹' T
  have hT' : MeasurableSet T' := hr hT
  let u : Record Ξ S × (∀ i, S i) → ℝ := T'.indicator 1
  have hu : Measurable u := measurable_one.indicator hT'
  have h1 : ∀ g : Record Ξ S × (∀ i, S i) → ℝ, Measurable g →
      ∫ p in (fun p : Ξ × (∀ i, S i) =>
        (P.recordMap p, restrictTo (S := S) (b ⁻¹' (D : Set J)) p.2)) ⁻¹' T,
        g (P.recordMap p, p.2) ∂ν.prod Q =
      ∫ q, u q * g q ∂(((ν.prod Q).map P.recordMap) ⊗ₘ η) := by
    intro g hg
    rw [← integral_law hlaw (f := fun q => u q * g q) (hu.mul hg),
      ← integral_indicator (recPair_le P D hT)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : (P.recordMap p, restrictTo (S := S) (b ⁻¹' (D : Set J)) p.2) ∈ T <;>
      simp [u, T', hp, Set.indicator]
  have hub : ∀ q, ‖u q‖ ≤ 1 := fun q => by
    by_cases hq : q ∈ T' <;> simp [u, hq]
  have hui : ∀ g : Record Ξ S × (∀ i, S i) → ℝ,
      Integrable g (((ν.prod Q).map P.recordMap) ⊗ₘ η) →
      Integrable (fun q => u q * g q) (((ν.prod Q).map P.recordMap) ⊗ₘ η) := fun g hg =>
    hg.bdd_mul hu.aestronglyMeasurable (Filter.Eventually.of_forall hub)
  refine (h1 _ hem).trans (Eq.trans ?_ (h1 (fun q => f q.2) (hfm.comp measurable_snd)).symm)
  rw [Measure.integral_compProd (hui _ hgi'), Measure.integral_compProd (hui _ hfi')]
  refine integral_congr_ae ?_
  filter_upwards [hind, ((Measure.integrable_compProd_iff
    (hui _ hfi').aestronglyMeasurable).1 (hui _ hfi')).1] with w h1 h2
  refine (integral_mul_blockMean h1 D (u := fun x => u (w, x)) (G := f) (fun x y => ?_) h2).symm
  have : restrictTo (S := S) (b ⁻¹' (D : Set J)) (mergeBlocks b D x y) =
      restrictTo (S := S) (b ⁻¹' (D : Set J)) x := by
    funext i
    have hi : b i ∈ D := i.2
    simp [restrictTo, mergeBlocks, hi]
  have h3 : (w, mergeBlocks b D x y) ∈ T' ↔ (w, x) ∈ T' := by
    simp only [T', Set.mem_preimage, this]
  by_cases h4 : (w, x) ∈ T'
  · simp [u, h4, h3.2 h4]
  · simp [u, h4, mt h3.1 h4]

omit [Countable I] [Fintype J] [∀ i, MeasurableSpace (S i)] in
theorem blockMean_of_invariant [∀ i, MeasurableSpace (S i)] {R : Measure (∀ i, S i)}
    [IsProbabilityMeasure R] (D : Finset J)
    {f : (∀ i, S i) → ℝ} (h : ∀ x y, f (mergeBlocks b D x y) = f x) :
    blockMean b R D f = f := by
  funext x
  simp [blockMean, h]

omit [Countable I] [Fintype J] [IsProbabilityMeasure Q] in
theorem blockPart_merge (D : Finset J) (G : (∀ i, S i) → ℝ) (j : J) (x y : ∀ i, S i) :
    blockPart b Q D G j (mergeBlocks b (insert j D) x y) = blockPart b Q D G j x := by
  simp only [blockPart, blockMean_merge (Finset.Subset.refl _),
    blockMean_merge (Finset.subset_insert j D)]

omit [Countable I] [Fintype J] in
theorem measurable_blockPart (D : Finset J) {G : (∀ i, S i) → ℝ} (hG : Measurable G) (j : J) :
    Measurable (blockPart b Q D G j) :=
  (measurable_blockMean _ hG).sub (measurable_blockMean _ hG)

omit [Countable I] in
theorem memLp_recordPart (P : Procedure Ξ S)
    (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q)
    (D : Finset J) {G : (∀ i, S i) → ℝ} (hGm : Measurable G) (hG : MemLp G 2 Q) (j : J) :
    MemLp (recordPart b Q ν P D G j) 2 (ν.prod Q) :=
  ((memLp_blockPart hb D hGm hG j).comp_snd ν).condExp one_le_two

/-- The `g_j` are orthogonal. -/
theorem integral_recordPart_mul
    (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q)
    (hlaw : (((ν.prod Q).map P.recordMap) ⊗ₘ η) =
      (ν.prod Q).map (fun p => (P.recordMap p, p.2)))
    (hind : ∀ᵐ w ∂(ν.prod Q).map P.recordMap,
      iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) (η w))
    (D : Finset J) {G : (∀ i, S i) → ℝ} (hGm : Measurable G) (hG : MemLp G 2 Q) {i j : J}
    (hi : i ∉ D) (hij : i ≠ j) :
    ∫ p, recordPart b Q ν P D G i p * recordPart b Q ν P D G j p ∂ν.prod Q = 0 := by
  have hW := RecordW1.measurable_recordMap P
  have : Nonempty (∀ i, S i) := nonempty_of_isProbabilityMeasure Q
  have : IsProbabilityMeasure ((ν.prod Q).map P.recordMap) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have fm := fun k => measurable_blockPart (b := b) (Q := Q) D hGm k
  have fl := fun k => memLp_blockPart hb D hGm hG k
  have em := fun k => measurable_expl (b := b) η D (fm k)
  have ae := fun k => recordPart_ae hlaw hind D (fm k) (fl k)
  have hgg : Integrable (fun p : Ξ × (∀ i, S i) =>
      expl b η D (blockPart b Q D G i) (P.recordMap p, p.2) *
        expl b η D (blockPart b Q D G j) (P.recordMap p, p.2)) (ν.prod Q) := by
    refine ((memLp_recordPart P hb D hGm hG i).integrable_mul
      (memLp_recordPart P hb D hGm hG j)).congr ?_
    filter_upwards [ae i, ae j] with p h1 h2
    rw [h1, h2]; rfl
  have hff : Integrable (fun p : Ξ × (∀ i, S i) => blockPart b Q D G i p.2 *
      blockPart b Q D G j p.2) (ν.prod Q) := ((fl i).integrable_mul (fl j)).comp_snd ν
  have i1 : insert i D ∩ insert j D = D := by
    ext k; simp only [Finset.mem_inter, Finset.mem_insert]
    refine ⟨?_, fun h => ⟨.inr h, .inr h⟩⟩
    rintro ⟨rfl | h, h' | h'⟩
    · exact absurd h' hij
    all_goals assumption
  calc _ = ∫ p, expl b η D (blockPart b Q D G i) (P.recordMap p, p.2) *
        expl b η D (blockPart b Q D G j) (P.recordMap p, p.2) ∂ν.prod Q := by
        refine integral_congr_ae ?_
        filter_upwards [ae i, ae j] with p h1 h2
        rw [h1, h2]; rfl
    _ = ∫ p, blockPart b Q D G i p.2 * blockPart b Q D G j p.2 ∂ν.prod Q := by
        have g1 := (integrable_law hlaw ((em i).mul (em j))).1 hgg
        have m2 : Measurable fun q : Record Ξ S × (∀ i, S i) =>
          blockPart b Q D G i q.2 * blockPart b Q D G j q.2 :=
            ((fm i).comp measurable_snd).mul ((fm j).comp measurable_snd)
        have g2 := (integrable_law hlaw m2).1 hff
        refine (integral_law hlaw ((em i).mul (em j))).trans
          (Eq.trans ?_ (integral_law hlaw m2).symm)
        rw [Measure.integral_compProd g1, Measure.integral_compProd g2]
        refine integral_congr_ae ?_
        filter_upwards [hind, memLp_kernel hlaw (fm i) (fl i),
          memLp_kernel hlaw (fm j) (fl j)] with w h1 h2 h3
        have h := integral_blockMean_mul h1 (insert i D) (insert j D) (fm i) (fm j) h2 h3
        rw [i1, blockMean_of_invariant (R := η w) _ (blockPart_merge D G i),
          blockMean_of_invariant (R := η w) _ (blockPart_merge D G j)] at h
        exact h.symm
    _ = ∫ x, blockPart b Q D G i x * blockPart b Q D G j x ∂Q := by
        rw [integral_fun_snd (μ := ν) (fun x => blockPart b Q D G i x * blockPart b Q D G j x)]
        simp
    _ = 0 := integral_blockPart_mul hb D hGm hG hGm hG hi hij

end Kernel

omit [Countable I] in
/-- `𝔼 f_j G = 𝔼 f_j²`. -/
theorem integral_blockPart_mul_self
    (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q)
    (D : Finset J) {G : (∀ i, S i) → ℝ} (hGm : Measurable G) (hG : MemLp G 2 Q) (j : J) :
    ∫ x, blockPart b Q D G j x * G x ∂Q = ∫ x, blockPart b Q D G j x ^ 2 ∂Q := by
  have m := fun A => memLp_blockMean hb A hGm hG
  have h : ∀ A : Finset J, ∫ x, blockMean b Q A G x * G x ∂Q = en b Q G A := fun A =>
    integral_mul_blockMean hb A (blockMean_merge (Finset.Subset.refl A) G)
      (imul (m A) hG)
  rw [integral_blockPart_sq hb D hGm hG, ← h, ← h, ← integral_sub (imul (m _) hG)
    (imul (m _) hG)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => sub_mul _ _ _)

end HDHC.X10

namespace HDHC

open X10

/-- Proof of `BlockProjection.Stmt`. -/
theorem BlockProjection.proof : BlockProjection.Stmt := by
  intro I J Ξ _ _ _ _ _ S _ _ near b ν _ Q _ hbl P hstop G hGm hG Y hY hYL D
  have hb := hbl.independent
  have hW := RecordW1.measurable_recordMap P
  obtain ⟨⟨η, hη, hlaw, hind⟩, -⟩ := RecordCondIndep.proof I J Ξ S b ν Q hb P hstop hW
  have fl := fun k => memLp_blockPart hb D hGm hG k
  have gl := fun k => memLp_recordPart (ν := ν) P hb D hGm hG k
  have hP : blockSum b Q D G =
      ∫⁻ x, ENNReal.ofReal ((∑ j ∈ Dᶜ, blockPart b Q D G j x) ^ 2) ∂Q :=
    (lintegral_sum_sq _ (fun j _ => fl j) fun i hi j _ hij =>
      integral_blockPart_mul hb D hGm hG hGm hG (Finset.mem_compl.1 hi) hij).symm
  have hB : recordSum b Q ν P D G =
      ∫⁻ p, ENNReal.ofReal ((∑ j ∈ Dᶜ, recordPart b Q ν P D G j p) ^ 2) ∂ν.prod Q :=
    (lintegral_sum_sq _ (fun j _ => gl j) fun i hi j _ hij =>
      integral_recordPart_mul hb hlaw hind D hGm hG (Finset.mem_compl.1 hi) hij).symm
  have hF : MemLp (fun x => ∑ j ∈ Dᶜ, blockPart b Q D G j x) 2 Q :=
    memLp_finsetSum _ fun j _ => fl j
  have hg : MemLp (fun p => ∑ j ∈ Dᶜ, recordPart b Q ν P D G j p) 2 (ν.prod Q) :=
    memLp_finsetSum _ fun j _ => gl j
  have hYm : Measurable fun p => Y (P.recordMap p) := hY.comp hW
  have hF' : MemLp (fun p : Ξ × (∀ i, S i) => ∑ j ∈ Dᶜ, blockPart b Q D G j p.2) 2 (ν.prod Q) :=
    hF.comp_snd ν
  have hFY := imul hF' hYL
  -- the pairing with `G`
  have h1 : blockSum b Q D G =
      ENNReal.ofReal (∫ x, (∑ j ∈ Dᶜ, blockPart b Q D G j x) * G x ∂Q) := by
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun j _ => imul (fl j) hG,
      Finset.sum_congr rfl fun j _ => integral_blockPart_mul_self hb D hGm hG j,
      ENNReal.ofReal_sum_of_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _]
    exact Finset.sum_congr rfl fun j _ => (ofReal_integral_eq_lintegral_ofReal
      (fl j).integrable_sq (Filter.Eventually.of_forall fun x => sq_nonneg _)).symm
  -- the pairing with `Y`
  have h2 : ∫ p : Ξ × (∀ i, S i), (∑ j ∈ Dᶜ, blockPart b Q D G j p.2) * Y (P.recordMap p)
        ∂ν.prod Q =
      ∫ p, (∑ j ∈ Dᶜ, recordPart b Q ν P D G j p) * Y (P.recordMap p) ∂ν.prod Q := by
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun j _ => imul ((fl j).comp_snd ν) hYL,
      integral_finsetSum _ fun j _ => imul (gl j) hYL]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hle := (recPair_le (b := b) P D).comap_le
    have hYs : StronglyMeasurable[MeasurableSpace.comap
        (fun p => (P.recordMap p, restrictTo (S := S) (b ⁻¹' (D : Set J)) p.2)) inferInstance]
        fun p => Y (P.recordMap p) :=
      ((hY.comp measurable_fst).comp (comap_measurable _)).stronglyMeasurable
    have hpull := condExp_mul_of_aestronglyMeasurable_right (μ := ν.prod Q)
      hYs.aestronglyMeasurable (((fl j).comp_snd ν).integrable_mul hYL)
      (((fl j).comp_snd ν).integrable one_le_two)
    rw [← integral_condExp hle]
    exact integral_congr_ae hpull
  have h3 : ∫ p : Ξ × (∀ i, S i), (∑ j ∈ Dᶜ, blockPart b Q D G j p.2) * Y (P.recordMap p)
        ∂ν.prod Q =
      ∫ x, (∑ j ∈ Dᶜ, blockPart b Q D G j x) * ∫ ξ, Y (P.record ξ x) ∂ν ∂Q := by
    refine (integral_prod_symm _ hFY).trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact integral_const_mul (∑ j ∈ Dᶜ, blockPart b Q D G j x) fun ξ => Y (P.record ξ x)
  have h4 : Integrable (fun x => (∑ j ∈ Dᶜ, blockPart b Q D G j x) *
      ∫ ξ, Y (P.record ξ x) ∂ν) Q := by
    refine hFY.integral_prod_right.congr (Filter.Eventually.of_forall fun x => ?_)
    exact integral_const_mul (∑ j ∈ Dᶜ, blockPart b Q D G j x) fun ξ => Y (P.record ξ x)
  have hEY : AEStronglyMeasurable (fun x => G x - ∫ ξ, Y (P.record ξ x) ∂ν) Q :=
    hGm.aestronglyMeasurable.sub
      (hYm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
  have h5 : ∫ x, (∑ j ∈ Dᶜ, blockPart b Q D G j x) * G x ∂Q =
      ∫ p, (∑ j ∈ Dᶜ, recordPart b Q ν P D G j p) * Y (P.recordMap p) ∂ν.prod Q +
        ∫ x, (∑ j ∈ Dᶜ, blockPart b Q D G j x) * (G x - ∫ ξ, Y (P.record ξ x) ∂ν) ∂Q := by
    simp only [mul_sub]
    rw [integral_sub (imul hF hG) h4, ← h2, h3]
    ring
  refine (h1.trans (congrArg _ h5)).trans_le (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_))
  · rw [hB]; exact cs hg.aestronglyMeasurable hYm.aestronglyMeasurable
  · rw [hP]; exact cs hF.aestronglyMeasurable hEY

end HDHC
