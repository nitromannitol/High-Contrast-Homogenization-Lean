module

public import HDHC.Statements.Exterior.BlockRedraw
public import HDHC.Proofs.Walk.RedrawBlocks
public import HDHC.Proofs.Exterior.BlockProjection
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# The redraw of one block

Target `BlockRedraw.Stmt`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace HDHC.X10

/-- Cauchy-Schwarz for sums in `[0, ∞]`. -/
theorem cs_tsum {κ : Type*} (x y : κ → ℝ≥0∞) :
    ∑' i, x i ^ (1 / 2 : ℝ) * y i ^ (1 / 2 : ℝ) ≤
      (∑' i, x i) ^ (1 / 2 : ℝ) * (∑' i, y i) ^ (1 / 2 : ℝ) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have h := ENNReal.inner_le_Lp_mul_Lq s (fun i => x i ^ (1 / 2 : ℝ)) (fun i => y i ^ (1 / 2 : ℝ))
    Real.HolderConjugate.two_two
  simp only [← ENNReal.rpow_mul] at h
  norm_num at h
  norm_num
  exact h.trans (mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum s) (by norm_num))
    (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum s) (by norm_num)))

theorem sqrt_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := by
  rw [← ENNReal.rpow_mul]; norm_num

variable {I J Ξ : Type} [Countable I] [Fintype J] [DecidableEq J] [MeasurableSpace Ξ]
  {S : I → Type} [∀ i, MeasurableSpace (S i)]
  {b : I → J} {ν : Measure Ξ} [IsProbabilityMeasure ν] {Q : Measure (∀ i, S i)}
  [IsProbabilityMeasure Q] {P : Procedure Ξ S}

omit [Countable I] in
/-- `Σ_j ‖f_j‖² ≤ ‖G‖²`. -/
theorem blockSum_le (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q)
    (D : Finset J) {G : (∀ i, S i) → ℝ} (hGm : Measurable G) (hG : MemLp G 2 Q) :
    blockSum b Q D G ≤ ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂Q := by
  have fl := fun k => memLp_blockPart hb D hGm hG k
  have hF : MemLp (fun x => ∑ j ∈ Dᶜ, blockPart b Q D G j x) 2 Q :=
    memLp_finsetSum _ fun j _ => fl j
  have hP : ∫⁻ x, ENNReal.ofReal ((∑ j ∈ Dᶜ, blockPart b Q D G j x) ^ 2) ∂Q = blockSum b Q D G :=
    lintegral_sum_sq _ (fun j _ => fl j) fun i hi j _ hij =>
      integral_blockPart_mul hb D hGm hG hGm hG (Finset.mem_compl.1 hi) hij
  have h1 : blockSum b Q D G =
      ENNReal.ofReal (∫ x, (∑ j ∈ Dᶜ, blockPart b Q D G j x) * G x ∂Q) := by
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun j _ => imul (fl j) hG,
      Finset.sum_congr rfl fun j _ => integral_blockPart_mul_self hb D hGm hG j,
      ENNReal.ofReal_sum_of_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _]
    exact Finset.sum_congr rfl fun j _ => (ofReal_integral_eq_lintegral_ofReal
      (fl j).integrable_sq (Filter.Eventually.of_forall fun x => sq_nonneg _)).symm
  have h2 := cs hF.aestronglyMeasurable hG.aestronglyMeasurable
  rw [← h1, hP] at h2
  have hfin : blockSum b Q D G ≠ ∞ := by rw [h1]; exact ENNReal.ofReal_ne_top
  rcases eq_or_ne (blockSum b Q D G) 0 with h0 | h0
  · rw [h0]; exact zero_le
  have h3 : blockSum b Q D G ^ (1 / 2 : ℝ) ≤
      (∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂Q) ^ (1 / 2 : ℝ) := by
    have hs0 : blockSum b Q D G ^ (1 / 2 : ℝ) ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, h0]
    have hst : blockSum b Q D G ^ (1 / 2 : ℝ) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin
    refine (ENNReal.mul_le_mul_iff_right hs0 hst).1 (le_trans (le_of_eq ?_) h2)
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  exact (ENNReal.rpow_le_rpow_iff (by norm_num)).1 h3

/-- `Z`: the block `j` and the blocks in `D` are kept, the others are fresh. -/
@[expose] def zz (b : I → J) (D : Finset J) (j : J)
    (r : ((Ξ × ∀ i, S i) × ∀ i, S i) × ∀ i, S i) : ∀ i, S i :=
  mergeBlocks b (insert j D) r.1.1.2 r.2

/-- `Z̃`: the blocks in `D` are kept, `j` is redrawn, the others are fresh. -/
@[expose] def zt (b : I → J) (D : Finset J) (j : J)
    (r : ((Ξ × ∀ i, S i) × ∀ i, S i) × ∀ i, S i) : ∀ i, S i :=
  mergeBlocks b (insert j D) (mergeBlocks b D r.1.1.2 r.1.2) r.2

/-- The record and `X_D`. -/
@[expose] noncomputable def rd (b : I → J) (P : Procedure Ξ S) (D : Finset J) (p : Ξ × ∀ i, S i) :
    Record Ξ S × (∀ i : (b ⁻¹' (D : Set J) : Set I), S i) :=
  (P.recordMap p, restrictTo (S := S) (b ⁻¹' (D : Set J)) p.2)

omit [Fintype J] [DecidableEq J] in
theorem measurable_rd (P : Procedure Ξ S) (D : Finset J) : Measurable (rd b P D) :=
  recPair_le P D

omit [Countable I] [Fintype J] in
theorem measurable_zz (D : Finset J) (j : J) :
    Measurable (zz (Ξ := Ξ) (S := S) b D j) :=
  (measurable_merge b _).comp (measurable_fst.fst.snd.prodMk measurable_snd)

omit [Countable I] [Fintype J] in
theorem measurable_zt (D : Finset J) (j : J) :
    Measurable (zt (Ξ := Ξ) (S := S) b D j) :=
  (measurable_merge b _).comp (((measurable_merge b D).comp
    (measurable_fst.fst.snd.prodMk measurable_fst.snd)).prodMk measurable_snd)

section Laws

variable {κ : Kernel (Ξ × ∀ i, S i) (∀ i, S i)} [IsMarkovKernel κ]

omit [Countable I] in
/-- The law of `(p, y)`. -/
theorem mp_keep : MeasurePreserving
    (fun r : ((Ξ × ∀ i, S i) × ∀ i, S i) × ∀ i, S i => (r.1.1, r.2))
    (((ν.prod Q) ⊗ₘ κ).prod Q) ((ν.prod Q).prod Q) := by
  have h1 : MeasurePreserving (Prod.fst : (Ξ × ∀ i, S i) × (∀ i, S i) → _)
      ((ν.prod Q) ⊗ₘ κ) (ν.prod Q) := ⟨measurable_fst, Measure.fst_compProd _ _⟩
  exact h1.prod (MeasurePreserving.id Q)

omit [IsMarkovKernel κ] in
/-- Given the record and `X_D`, the array `Z̃` has the law of `X` given `X_D`. -/
theorem law_zt (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q) {j : J}
    (hlaw : (((ν.prod Q) ⊗ₘ κ).map fun r =>
            ((P.recordMap r.1, restrictTo (S := S) (b ⁻¹' {j})ᶜ r.1.2),
              restrictTo (S := S) (b ⁻¹' {j}) r.2)) =
          ((ν.prod Q).map fun p => (P.recordMap p, restrictTo (S := S) (b ⁻¹' {j})ᶜ p.2)).prod
            (Q.map (restrictTo (S := S) (b ⁻¹' {j}))))
    {D : Finset J} (hj : j ∉ D) :
    (((ν.prod Q) ⊗ₘ κ).prod Q).map (fun r => (rd b P D r.1.1, zt b D j r)) =
      ((ν.prod Q).prod Q).map (fun q => (rd b P D q.1, mergeBlocks b D q.1.2 q.2)) := by
  have hW := RecordW1.measurable_recordMap P
  have hoff := RecordW1.measurable_restrictTo (S := S) (b ⁻¹' {j})ᶜ
  have hon := RecordW1.measurable_restrictTo (S := S) (b ⁻¹' {j})
  let off := ∀ i : ((b ⁻¹' {j})ᶜ : Set I), S i
  let on := ∀ i : (b ⁻¹' {j} : Set I), S i
  have hDj : ∀ i, b i ∈ D → i ∈ ((b ⁻¹' {j})ᶜ : Set I) := fun i hi h => by
    have : b i = j := h
    exact hj (this ▸ hi)
  let g : ((Record Ξ S × off) × on) × (∀ i, S i) →
      (Record Ξ S × (∀ i : (b ⁻¹' (D : Set J) : Set I), S i)) × (∀ i, S i) := fun t =>
    ((t.1.1.1, fun i => t.1.1.2 ⟨i, hDj i i.2⟩), fun i =>
      if h : b i = j then t.1.2 ⟨i, h⟩ else if b i ∈ D then t.1.1.2 ⟨i, h⟩ else t.2 i)
  have hg : Measurable g := by
    refine Measurable.prodMk (Measurable.prodMk measurable_fst.fst.fst
      (measurable_pi_iff.2 fun i => ?_)) (measurable_pi_iff.2 fun i => ?_)
    · exact (measurable_pi_apply _).comp measurable_fst.fst.snd
    · by_cases h : b i = j
      · simp only [h, dite_true]
        exact (measurable_pi_apply _).comp measurable_fst.snd
      · by_cases h' : b i ∈ D
        · simp only [h, h', dite_false, ite_true]
          exact (measurable_pi_apply _).comp measurable_fst.fst.snd
        · simp only [h, h', dite_false, ite_false]
          exact (measurable_pi_apply _).comp measurable_snd
  let A : (Ξ × ∀ i, S i) × (∀ i, S i) → (Record Ξ S × off) × on := fun r =>
    ((P.recordMap r.1, restrictTo (b ⁻¹' {j})ᶜ r.1.2), restrictTo (b ⁻¹' {j}) r.2)
  have hA : Measurable A := Measurable.prodMk
    ((hW.comp measurable_fst).prodMk (hoff.comp measurable_fst.snd)) (hon.comp measurable_snd)
  have hA2 : ((ν.prod Q) ⊗ₘ κ).map A = ((ν.prod Q).prod Q).map A := by
    refine hlaw.trans ?_
    exact Measure.map_prod_map (ν.prod Q) Q (f := fun p => (P.recordMap p,
      restrictTo (S := S) (b ⁻¹' {j})ᶜ p.2)) (hW.prodMk (hoff.comp measurable_snd)) hon
  have e1 : (fun r : ((Ξ × ∀ i, S i) × ∀ i, S i) × ∀ i, S i => (rd b P D r.1.1, zt b D j r)) =
      g ∘ Prod.map A id := by
    funext r
    refine Prod.ext rfl ?_
    funext i
    by_cases h : b i = j
    · have : b i ∉ D := h ▸ hj
      simp [zt, g, A, mergeBlocks, h, restrictTo, hj]
    · by_cases h' : b i ∈ D <;> simp [zt, g, A, mergeBlocks, h, h', restrictTo]
  have e2 : g ∘ Prod.map A id = fun r : ((Ξ × ∀ i, S i) × ∀ i, S i) × ∀ i, S i =>
      (rd b P D r.1.1, mergeBlocks b D r.1.1.2 (mergeBlocks b (insert j D) r.1.2 r.2)) := by
    funext r
    refine Prod.ext rfl ?_
    funext i
    by_cases h : b i = j
    · have : b i ∉ D := h ▸ hj
      simp [g, A, mergeBlocks, h, restrictTo, hj]
    · by_cases h' : b i ∈ D <;> simp [g, A, mergeBlocks, h, h', restrictTo]
  have hT : Measurable fun q : (Ξ × ∀ i, S i) × ∀ i, S i =>
      (rd b P D q.1, mergeBlocks b D q.1.2 q.2) :=
    ((measurable_rd P D).comp measurable_fst).prodMk
      ((measurable_merge b D).comp (measurable_fst.snd.prodMk measurable_snd))
  have hAid : Measurable (Prod.map A (id : (∀ i, S i) → _)) := hA.prodMap measurable_id
  have mp2 : MeasurePreserving (fun r : ((Ξ × ∀ i, S i) × ∀ i, S i) × ∀ i, S i =>
      (r.1.1, mergeBlocks b (insert j D) r.1.2 r.2)) (((ν.prod Q).prod Q).prod Q)
      ((ν.prod Q).prod Q) :=
    ((MeasurePreserving.id (ν.prod Q)).prod (mp_merge b Q hb (insert j D))).comp
      (measurePreserving_prodAssoc (ν.prod Q) Q Q)
  rw [e1, ← Measure.map_map hg hAid, ← Measure.map_prod_map _ _ hA measurable_id, hA2,
    Measure.map_prod_map _ _ hA measurable_id, Measure.map_map hg hAid, e2]
  refine Eq.trans ?_ (congrArg (Measure.map _) mp2.map_eq)
  rw [Measure.map_map hT mp2.measurable]
  rfl

end Laws

omit [Countable I] in
theorem mp_snd : MeasurePreserving (Prod.snd : Ξ × (∀ i, S i) → _) (ν.prod Q) Q :=
  ⟨measurable_snd, by simp⟩

/-- Jensen's inequality for `g_j`, with a weight that is a function of the record and `X_D`. -/
theorem jensen {η : Kernel (Record Ξ S) (∀ i, S i)} [IsMarkovKernel η]
    (hlaw : (((ν.prod Q).map P.recordMap) ⊗ₘ η) =
      (ν.prod Q).map (fun p => (P.recordMap p, p.2)))
    (hind : ∀ᵐ w ∂(ν.prod Q).map P.recordMap,
      iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) (η w))
    (D : Finset J) {f : (∀ i, S i) → ℝ} (hfm : Measurable f) (hf : MemLp f 2 Q)
    {v : Record Ξ S × (∀ i, S i) → ℝ≥0∞} (hv : Measurable v)
    (hvD : ∀ w x y, v (w, mergeBlocks b D x y) = v (w, x)) :
    ∫⁻ p, v (P.recordMap p, p.2) * ENNReal.ofReal
      (((ν.prod Q)[fun p => f p.2 | MeasurableSpace.comap
        (fun p => (P.recordMap p, restrictTo (S := S) (b ⁻¹' (D : Set J)) p.2))
          inferInstance]) p ^ 2) ∂ν.prod Q ≤
      ∫⁻ p, v (P.recordMap p, p.2) * ENNReal.ofReal (f p.2 ^ 2) ∂ν.prod Q := by
  have hW := RecordW1.measurable_recordMap P
  have : IsProbabilityMeasure ((ν.prod Q).map P.recordMap) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have hem := measurable_expl (b := b) η D hfm
  have hl : ∀ F : Record Ξ S × (∀ i, S i) → ℝ≥0∞, Measurable F →
      ∫⁻ p, F (P.recordMap p, p.2) ∂ν.prod Q =
        ∫⁻ w, ∫⁻ x, F (w, x) ∂η w ∂(ν.prod Q).map P.recordMap := fun F hF => by
    rw [← Measure.lintegral_compProd hF, hlaw, lintegral_map hF (hW.prodMk measurable_snd)]
  have h1 : ∫⁻ p, v (P.recordMap p, p.2) * ENNReal.ofReal
      (((ν.prod Q)[fun p => f p.2 | MeasurableSpace.comap
        (fun p => (P.recordMap p, restrictTo (S := S) (b ⁻¹' (D : Set J)) p.2))
          inferInstance]) p ^ 2) ∂ν.prod Q =
      ∫⁻ p, v (P.recordMap p, p.2) *
        ENNReal.ofReal (expl b η D f (P.recordMap p, p.2) ^ 2) ∂ν.prod Q := by
    refine lintegral_congr_ae ?_
    filter_upwards [recordPart_ae hlaw hind D hfm hf] with p hp
    rw [← hp]
  rw [h1, hl (fun q => v q * ENNReal.ofReal (expl b η D f q ^ 2))
      (hv.mul (hem.pow_const 2).ennreal_ofReal),
    hl (fun q => v q * ENNReal.ofReal (f q.2 ^ 2))
      (hv.mul ((hfm.comp measurable_snd).pow_const 2).ennreal_ofReal)]
  refine lintegral_mono_ae ?_
  filter_upwards [hind] with w hw
  have hvw : Measurable fun x => v (w, x) := hv.comp measurable_prodMk_left
  have hF : Measurable fun x => v (w, x) * ENNReal.ofReal (f x ^ 2) :=
    hvw.mul (hfm.pow_const 2).ennreal_ofReal
  have hFp := lintegral_prod (μ := η w) (ν := η w)
    (fun p => (fun x => v (w, x) * ENNReal.ofReal (f x ^ 2)) (mergeBlocks b D p.1 p.2))
    (hF.comp (measurable_merge b D)).aemeasurable
  rw [← (mp_merge b (η w) hw D).lintegral_comp hF, hFp]
  refine lintegral_mono fun x => ?_
  simp only [hvD]
  have hm : Measurable fun y => f (mergeBlocks b D x y) :=
    hfm.comp ((measurable_merge b D).comp measurable_prodMk_left)
  rw [lintegral_const_mul _ (hm.pow_const 2).ennreal_ofReal]
  gcongr
  have h := cs (μ := η w) hm.aestronglyMeasurable (aestronglyMeasurable_const (b := (1 : ℝ)))
  have h' := cs (μ := η w) (f := fun y => -f (mergeBlocks b D x y))
    hm.neg.aestronglyMeasurable (aestronglyMeasurable_const (b := (1 : ℝ)))
  simp only [mul_one, one_pow, ENNReal.ofReal_one, lintegral_one, measure_univ, ENNReal.one_rpow,
    neg_sq, integral_neg] at h h'
  have h3 : ENNReal.ofReal |∫ y, f (mergeBlocks b D x y) ∂η w| ≤
      (∫⁻ y, ENNReal.ofReal (f (mergeBlocks b D x y) ^ 2) ∂η w) ^ (1 / 2 : ℝ) := by
    rcases abs_choice (∫ y, f (mergeBlocks b D x y) ∂η w) with h4 | h4 <;> rw [h4] <;> assumption
  rw [ofReal_sq_eq, Real.enorm_eq_ofReal_abs]
  refine (ENNReal.rpow_le_rpow h3 (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_eq ?_)
  exact sqrt_sq _

/-- The index `i` is near a query of its own block. -/
@[expose] def nq (near : I → I → Prop) (b : I → J) (i : I) : Set (Record Ξ S) :=
  {w | ∃ i' ∈ w.queried, b i' = b i ∧ near i i'}

omit [Fintype J] [DecidableEq J] in
theorem measurableSet_nq (near : I → I → Prop) (i : I) :
    MeasurableSet (nq (Ξ := Ξ) (S := S) near b i) := by
  have : nq (Ξ := Ξ) (S := S) near b i =
      ⋃ i' : {i' // b i' = b i ∧ near i i'}, {w | (i' : I) ∈ w.queried} := by
    ext w
    simp only [nq, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨i', h1, h2⟩ => ⟨i', h2, h1⟩, fun ⟨i', h2, h1⟩ => ⟨i', h1, h2⟩⟩
  rw [this]
  exact MeasurableSet.iUnion fun i' => RecordW1.measurableSet_mem_queried _

omit [Fintype J] [DecidableEq J] in
/-- The integral over the seed. -/
theorem seed_bound {near : I → I → Prop} {i : I} {h : (∀ i, S i) → ℝ≥0∞} {ρ : ℝ≥0}
    (hρ : ∀ᵐ x ∂Q, ν {ξ | ∃ i' ∈ (P.record ξ x).queried, b i' = b i ∧ near i i'} ≤ ρ * h x)
    {A : (∀ i, S i) → ℝ≥0∞} (hA : Measurable A) :
    ∫⁻ p, (nq near b i).indicator 1 (P.recordMap p) * A p.2 ∂ν.prod Q ≤
      ρ * ∫⁻ x, h x * A x ∂Q := by
  have hW := RecordW1.measurable_recordMap P
  have hN : MeasurableSet (nq (Ξ := Ξ) (S := S) near b i) := measurableSet_nq near i
  have hm : Measurable fun p : Ξ × (∀ i, S i) =>
      (nq near b i).indicator (1 : Record Ξ S → ℝ≥0∞) (P.recordMap p) :=
    (measurable_one.indicator hN).comp hW
  refine (lintegral_prod_symm _ (hm.mul (hA.comp measurable_snd)).aemeasurable).trans_le ?_
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hρ] with x hx
  have hx1 : Measurable fun ξ => (nq near b i).indicator (1 : Record Ξ S → ℝ≥0∞)
      (P.recordMap (ξ, x)) := hm.comp measurable_prodMk_right
  refine (lintegral_mul_const (μ := ν) (A x) hx1).trans_le ?_
  rw [← mul_assoc]
  gcongr
  refine le_trans (le_of_eq ?_) hx
  have : (fun ξ => (nq near b i).indicator (1 : Record Ξ S → ℝ≥0∞) (P.recordMap (ξ, x))) =
      ((fun ξ => P.recordMap (ξ, x)) ⁻¹' nq near b i).indicator 1 := rfl
  have hS : MeasurableSet ((fun ξ => P.recordMap (ξ, x)) ⁻¹' nq near b i) :=
    (hW.comp measurable_prodMk_right) hN
  rw [this]
  exact lintegral_indicator_one hS

section Step

variable {κ : Kernel (Ξ × ∀ i, S i) (∀ i, S i)} [IsMarkovKernel κ]

omit [Countable I] in
theorem mp_zz (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q) (D : Finset J)
    (j : J) : MeasurePreserving (zz b D j) (((ν.prod Q) ⊗ₘ κ).prod Q) Q :=
  ((mp_merge b Q hb (insert j D)).comp ((mp_snd (ν := ν)).prod (MeasurePreserving.id Q))).comp
    mp_keep

/-- `𝔼 g_j (H(Z) - H(Z̃)) = 𝔼 g_j f_j^H`. -/
theorem pairing (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q) {D : Finset J}
    {j : J}
    (hlz : (((ν.prod Q) ⊗ₘ κ).prod Q).map (fun r => (rd b P D r.1.1, zt b D j r)) =
      ((ν.prod Q).prod Q).map (fun q => (rd b P D q.1, mergeBlocks b D q.1.2 q.2)))
    {g : Record Ξ S × (∀ i : (b ⁻¹' (D : Set J) : Set I), S i) → ℝ} (hg : Measurable g)
    (hg2 : MemLp (fun p => g (rd b P D p)) 2 (ν.prod Q))
    {H : (∀ i, S i) → ℝ} (hHm : Measurable H) (hH : MemLp H 2 Q) :
    Integrable (fun r => g (rd b P D r.1.1) * (H (zz b D j r) - H (zt b D j r)))
      (((ν.prod Q) ⊗ₘ κ).prod Q) ∧
    ∫ r, g (rd b P D r.1.1) * (H (zz b D j r) - H (zt b D j r)) ∂((ν.prod Q) ⊗ₘ κ).prod Q =
      ∫ p, g (rd b P D p) * blockPart b Q D H j p.2 ∂ν.prod Q := by
  have hrd := measurable_rd (b := b) P D
  have mpk := mp_keep (ν := ν) (Q := Q) (κ := κ)
  have mpA : ∀ A : Finset J, MeasurePreserving (fun q : (Ξ × ∀ i, S i) × ∀ i, S i =>
      mergeBlocks b A q.1.2 q.2) ((ν.prod Q).prod Q) Q := fun A =>
    (mp_merge b Q hb A).comp ((mp_snd (ν := ν)).prod (MeasurePreserving.id Q))
  have hgf : MemLp (fun q : (Ξ × ∀ i, S i) × ∀ i, S i => g (rd b P D q.1)) 2
      ((ν.prod Q).prod Q) := hg2.comp_fst Q
  have hiA : ∀ A : Finset J, Integrable (fun q : (Ξ × ∀ i, S i) × ∀ i, S i =>
      g (rd b P D q.1) * H (mergeBlocks b A q.1.2 q.2)) ((ν.prod Q).prod Q) := fun A =>
    imul hgf (hH.comp_measurePreserving (mpA A))
  have hvA : ∀ A : Finset J, ∫ q : (Ξ × ∀ i, S i) × ∀ i, S i,
      g (rd b P D q.1) * H (mergeBlocks b A q.1.2 q.2) ∂(ν.prod Q).prod Q =
        ∫ p, g (rd b P D p) * blockMean b Q A H p.2 ∂ν.prod Q := fun A => by
    refine (integral_prod _ (hiA A)).trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    exact integral_const_mul (g (rd b P D p)) fun y => H (mergeBlocks b A p.2 y)
  -- the first array
  have i1 : Integrable (fun r => g (rd b P D r.1.1) * H (zz b D j r))
      (((ν.prod Q) ⊗ₘ κ).prod Q) := mpk.integrable_comp_of_integrable (hiA (insert j D))
  have v1 := mp_integral mpk (hiA (insert j D))
  -- the second array
  have hT1 : Measurable fun r : ((Ξ × ∀ i, S i) × ∀ i, S i) × ∀ i, S i =>
      (rd b P D r.1.1, zt b D j r) := (hrd.comp measurable_fst.fst).prodMk (measurable_zt D j)
  have hT2 : Measurable fun q : (Ξ × ∀ i, S i) × ∀ i, S i =>
      (rd b P D q.1, mergeBlocks b D q.1.2 q.2) :=
    (hrd.comp measurable_fst).prodMk ((mpA D).measurable)
  have hu : Measurable fun t : (Record Ξ S × (∀ i : (b ⁻¹' (D : Set J) : Set I), S i)) ×
      (∀ i, S i) => g t.1 * H t.2 := (hg.comp measurable_fst).mul (hHm.comp measurable_snd)
  have i2 : Integrable (fun r => g (rd b P D r.1.1) * H (zt b D j r))
      (((ν.prod Q) ⊗ₘ κ).prod Q) := by
    have h1 := (integrable_map_measure hu.aestronglyMeasurable hT2.aemeasurable).2 (hiA D)
    rw [← hlz] at h1
    exact (integrable_map_measure hu.aestronglyMeasurable hT1.aemeasurable).1 h1
  have v2 : ∫ r, g (rd b P D r.1.1) * H (zt b D j r) ∂((ν.prod Q) ⊗ₘ κ).prod Q =
      ∫ q : (Ξ × ∀ i, S i) × ∀ i, S i,
        g (rd b P D q.1) * H (mergeBlocks b D q.1.2 q.2) ∂(ν.prod Q).prod Q := by
    refine (integral_map hT1.aemeasurable hu.aestronglyMeasurable).symm.trans ?_
    rw [hlz]
    exact integral_map hT2.aemeasurable hu.aestronglyMeasurable
  simp only [mul_sub, blockPart]
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, v2, hvA D]
  refine (congrArg (· - _) (v1.trans (hvA (insert j D)))).trans ?_
  refine (integral_sub ?_ ?_).symm
  · exact imul hg2 ((memLp_blockMean hb _ hHm hH).comp_snd ν)
  · exact imul hg2 ((memLp_blockMean hb _ hHm hH).comp_snd ν)

/-- The first factor. -/
theorem first_factor (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q)
    (D : Finset J) {near : I → I → Prop} {i : I} {h a : (∀ i, S i) → ℝ≥0∞} {ρ : ℝ≥0}
    (hh : Measurable h) (ha : Measurable a)
    (hloc : ∀ x x', (∀ i', b i' = b i → x i' = x' i') → h x = h x')
    (hρ : ∀ᵐ x ∂Q, ν {ξ | ∃ i' ∈ (P.record ξ x).queried, b i' = b i ∧ near i i'} ≤ ρ * h x) :
    ∫⁻ r, (nq near b i).indicator 1 (P.recordMap r.1.1) * a (zz b D (b i) r)
        ∂((ν.prod Q) ⊗ₘ κ).prod Q ≤ ρ * ∫⁻ x, h x * a x ∂Q := by
  have hW := RecordW1.measurable_recordMap P
  have hN : MeasurableSet (nq (Ξ := Ξ) (S := S) near b i) := measurableSet_nq near i
  have hm : Measurable fun p : Ξ × (∀ i, S i) =>
      (nq near b i).indicator (1 : Record Ξ S → ℝ≥0∞) (P.recordMap p) :=
    (measurable_one.indicator hN).comp hW
  have hma : Measurable fun q : (∀ i, S i) × (∀ i, S i) =>
      a (mergeBlocks b (insert (b i) D) q.1 q.2) := ha.comp (measurable_merge b _)
  have hF : Measurable fun q : (Ξ × ∀ i, S i) × ∀ i, S i =>
      (nq near b i).indicator (1 : Record Ξ S → ℝ≥0∞) (P.recordMap q.1) *
        a (mergeBlocks b (insert (b i) D) q.1.2 q.2) :=
    (hm.comp measurable_fst).mul (hma.comp (measurable_fst.snd.prodMk measurable_snd))
  refine le_trans (le_of_eq ((mp_keep (ν := ν) (Q := Q) (κ := κ)).lintegral_comp hF)) ?_
  rw [lintegral_prod _ hF.aemeasurable]
  have e : ∀ p : Ξ × (∀ i, S i), ∫⁻ y, (nq near b i).indicator (1 : Record Ξ S → ℝ≥0∞)
      (P.recordMap p) * a (mergeBlocks b (insert (b i) D) p.2 y) ∂Q =
      (nq near b i).indicator (1 : Record Ξ S → ℝ≥0∞) (P.recordMap p) *
        ∫⁻ y, a (mergeBlocks b (insert (b i) D) p.2 y) ∂Q := fun p =>
    lintegral_const_mul _ (hma.comp measurable_prodMk_left)
  simp only [e]
  refine (seed_bound hρ hma.lintegral_prod_right').trans (le_of_eq ?_)
  congr 1
  refine Eq.trans ?_ ((mp_merge b Q hb (insert (b i) D)).lintegral_comp (hh.mul ha))
  refine Eq.trans ?_ (lintegral_prod _
    ((hh.mul ha).comp (measurable_merge b (insert (b i) D))).aemeasurable).symm
  refine lintegral_congr fun x => ?_
  refine (lintegral_const_mul (h x) (hma.comp (measurable_prodMk_left (x := x)))).symm.trans ?_
  refine lintegral_congr fun y => ?_
  have : h (mergeBlocks b (insert (b i) D) x y) = h x :=
    hloc _ _ fun i' hi' => by simp [mergeBlocks, hi']
  simp only [Function.comp, Pi.mul_apply, this]

omit [IsMarkovKernel κ] in
/-- The second factor. -/
theorem second_factor {η : Kernel (Record Ξ S) (∀ i, S i)} [IsMarkovKernel η]
    (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q)
    (hη : (((ν.prod Q).map P.recordMap) ⊗ₘ η) =
      (ν.prod Q).map (fun p => (P.recordMap p, p.2)))
    (hind : ∀ᵐ w ∂(ν.prod Q).map P.recordMap,
      iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) (η w))
    {D : Finset J} {near : I → I → Prop} {i : I} {h β : (∀ i, S i) → ℝ≥0∞} {ρ : ℝ≥0}
    (hβ : Measurable β)
    (hρ : ∀ᵐ x ∂Q, ν {ξ | ∃ i' ∈ (P.record ξ x).queried, b i' = b i ∧ near i i'} ≤ ρ * h x)
    (hlz : (((ν.prod Q) ⊗ₘ κ).prod Q).map (fun r => (rd b P D r.1.1, zt b D (b i) r)) =
      ((ν.prod Q).prod Q).map (fun q => (rd b P D q.1, mergeBlocks b D q.1.2 q.2)))
    {g : Record Ξ S × (∀ i : (b ⁻¹' (D : Set J) : Set I), S i) → ℝ} (hg : Measurable g)
    {G : (∀ i, S i) → ℝ} (hGm : Measurable G) (hG : MemLp G 2 Q)
    (hgG : recordPart b Q ν P D G (b i) = fun p => g (rd b P D p)) :
    ∫⁻ r, (nq near b i).indicator 1 (P.recordMap r.1.1) *
        (ENNReal.ofReal (g (rd b P D r.1.1) ^ 2) * β (zt b D (b i) r))
        ∂((ν.prod Q) ⊗ₘ κ).prod Q ≤
      ρ * ∫⁻ x, h x * ENNReal.ofReal (blockPart b Q D G (b i) x ^ 2) *
        ∫⁻ x', β (mergeBlocks b D x x') ∂Q ∂Q := by
  have hrd := measurable_rd (b := b) P D
  have hN : MeasurableSet (nq (Ξ := Ξ) (S := S) near b i) := measurableSet_nq near i
  have hmβ : Measurable fun q : (∀ i, S i) × (∀ i, S i) => β (mergeBlocks b D q.1 q.2) :=
    hβ.comp (measurable_merge b _)
  have hβm := hmβ.lintegral_prod_right' (ν := Q)
  have hT1 : Measurable fun r : ((Ξ × ∀ i, S i) × ∀ i, S i) × ∀ i, S i =>
      (rd b P D r.1.1, zt b D (b i) r) :=
    (hrd.comp measurable_fst.fst).prodMk (measurable_zt D _)
  have hT2 : Measurable fun q : (Ξ × ∀ i, S i) × ∀ i, S i =>
      (rd b P D q.1, mergeBlocks b D q.1.2 q.2) :=
    (hrd.comp measurable_fst).prodMk
      ((measurable_merge b D).comp (measurable_fst.snd.prodMk measurable_snd))
  have hu : Measurable fun t : (Record Ξ S × (∀ i : (b ⁻¹' (D : Set J) : Set I), S i)) ×
      (∀ i, S i) => (nq near b i).indicator (1 : Record Ξ S → ℝ≥0∞) t.1.1 *
        (ENNReal.ofReal (g t.1 ^ 2) * β t.2) :=
    ((measurable_one.indicator hN).comp measurable_fst.fst).mul
      (((hg.comp measurable_fst).pow_const 2).ennreal_ofReal.mul (hβ.comp measurable_snd))
  have e1 : ∫⁻ r, (nq near b i).indicator 1 (P.recordMap r.1.1) *
        (ENNReal.ofReal (g (rd b P D r.1.1) ^ 2) * β (zt b D (b i) r))
        ∂((ν.prod Q) ⊗ₘ κ).prod Q =
      ∫⁻ q : (Ξ × ∀ i, S i) × ∀ i, S i, (nq near b i).indicator 1 (P.recordMap q.1) *
        (ENNReal.ofReal (g (rd b P D q.1) ^ 2) * β (mergeBlocks b D q.1.2 q.2))
        ∂(ν.prod Q).prod Q := by
    refine (lintegral_map hu hT1).symm.trans ?_
    rw [hlz]
    exact lintegral_map hu hT2
  let v : Record Ξ S × (∀ i, S i) → ℝ≥0∞ := fun q =>
    (nq near b i).indicator 1 q.1 * ∫⁻ x', β (mergeBlocks b D q.2 x') ∂Q
  have hv : Measurable v := ((measurable_one.indicator hN).comp measurable_fst).mul
    (hβm.comp measurable_snd)
  have e2 : ∫⁻ q : (Ξ × ∀ i, S i) × ∀ i, S i, (nq near b i).indicator 1 (P.recordMap q.1) *
        (ENNReal.ofReal (g (rd b P D q.1) ^ 2) * β (mergeBlocks b D q.1.2 q.2))
        ∂(ν.prod Q).prod Q =
      ∫⁻ p, v (P.recordMap p, p.2) * ENNReal.ofReal (recordPart b Q ν P D G (b i) p ^ 2)
        ∂ν.prod Q := by
    refine (lintegral_prod _ (hu.comp hT2).aemeasurable).trans ?_
    refine lintegral_congr fun p => ?_
    have hy : Measurable fun y => β (mergeBlocks b D p.2 y) := hmβ.comp measurable_prodMk_left
    refine (lintegral_const_mul ((nq near b i).indicator (1 : Record Ξ S → ℝ≥0∞) (P.recordMap p))
      (hy.const_mul (ENNReal.ofReal (g (rd b P D p) ^ 2)))).trans ?_
    rw [lintegral_const_mul _ hy]
    simp only [v, hgG]
    exact (mul_left_comm _ _ _).trans (mul_comm _ _)
  have hfm := measurable_blockPart (b := b) (Q := Q) D hGm (b i)
  rw [e1, e2]
  refine (jensen hη hind D hfm (memLp_blockPart hb D hGm hG (b i)) hv fun w x y => ?_).trans ?_
  · simp only [v, merge_left b (Finset.Subset.refl D)]
  have hs := seed_bound (ν := ν) (P := P) hρ (A := fun x =>
    ENNReal.ofReal (blockPart b Q D G (b i) x ^ 2) * ∫⁻ x', β (mergeBlocks b D x x') ∂Q)
    ((hfm.pow_const 2).ennreal_ofReal.mul hβm)
  refine le_trans (le_of_eq ?_) (hs.trans (le_of_eq ?_))
  · refine lintegral_congr fun p => ?_
    simp only [v]
    ring
  · simp only [mul_assoc]

omit [IsMarkovKernel κ] in
theorem mp_zt (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q) {D : Finset J}
    {j : J}
    (hlz : (((ν.prod Q) ⊗ₘ κ).prod Q).map (fun r => (rd b P D r.1.1, zt b D j r)) =
      ((ν.prod Q).prod Q).map (fun q => (rd b P D q.1, mergeBlocks b D q.1.2 q.2))) :
    MeasurePreserving (zt b D j) (((ν.prod Q) ⊗ₘ κ).prod Q) Q := by
  have hrd := measurable_rd (b := b) P D
  have hT1 : Measurable fun r : ((Ξ × ∀ i, S i) × ∀ i, S i) × ∀ i, S i =>
      (rd b P D r.1.1, zt b D j r) := (hrd.comp measurable_fst.fst).prodMk (measurable_zt D j)
  have mpA : MeasurePreserving (fun q : (Ξ × ∀ i, S i) × ∀ i, S i =>
      mergeBlocks b D q.1.2 q.2) ((ν.prod Q).prod Q) Q :=
    (mp_merge b Q hb D).comp ((mp_snd (ν := ν)).prod (MeasurePreserving.id Q))
  have hT2 : Measurable fun q : (Ξ × ∀ i, S i) × ∀ i, S i =>
      (rd b P D q.1, mergeBlocks b D q.1.2 q.2) :=
    (hrd.comp measurable_fst).prodMk mpA.measurable
  refine ⟨measurable_zt D j, ?_⟩
  have h := congrArg (Measure.map Prod.snd) hlz
  rw [Measure.map_map measurable_snd hT1, Measure.map_map measurable_snd hT2] at h
  exact h.trans mpA.map_eq

/-- The change, summed over the indices near a query. -/
theorem change_step [∀ i, StandardBorelSpace (S i)] {ι : Type} [Fintype ι]
    {η : Kernel (Record Ξ S) (∀ i, S i)} [IsMarkovKernel η]
    (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q)
    (hη : (((ν.prod Q).map P.recordMap) ⊗ₘ η) =
      (ν.prod Q).map (fun p => (P.recordMap p, p.2)))
    (hind : ∀ᵐ w ∂(ν.prod Q).map P.recordMap,
      iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) (η w))
    {near : I → I → Prop} (hnear : ∀ i', {i | near i i'}.Finite)
    {G F : (∀ i, S i) → ℝ} (hGm : Measurable G) (hG : MemLp G 2 Q)
    {h a β : I → (∀ i, S i) → ℝ≥0∞} {ρ L : ℝ≥0} {E : ι → Set I} {good : Set (∀ i, S i)}
    (hh : ∀ i, Measurable (h i)) (ha : ∀ i, Measurable (a i)) (hβ : ∀ i, Measurable (β i))
    (hloc : ∀ i x x', (∀ i', b i' = b i → x i' = x' i') → h i x = h i x')
    (hρ : ∀ i, ∀ᵐ x ∂Q,
      ν {ξ | ∃ i' ∈ (P.record ξ x).queried, b i' = b i ∧ near i i'} ≤ ρ * h i x)
    (hcov : ∀ᵐ p ∂ν.prod Q, ∀ i, ∀ i' ∈ (P.recordMap p).queried, b i' = b i → near i i' →
      ∃ e, i ∈ E e)
    (hgood : ∀ᵐ x ∂Q, x ∈ good)
    (hchange : ∀ x ∈ good, ∀ x' ∈ good, ∀ (j : J) (s : Finset I), (∀ i ∈ s, b i = j) →
      (∀ i ∉ s, x i = x' i) →
        ENNReal.ofReal |F x - F x'| ≤ L * ∑ i ∈ s, (a i x * β i x') ^ (1 / 2 : ℝ))
    {D : Finset J} {j : J}
    (hagree : ∀ p, ∀ᵐ x' ∂κ p, ∀ i,
      (b i = j → ∀ i' ∈ (P.recordMap p).queried, b i' = j → ¬ near i i') → x' i = p.2 i)
    (hlz : (((ν.prod Q) ⊗ₘ κ).prod Q).map (fun r => (rd b P D r.1.1, zt b D j r)) =
      ((ν.prod Q).prod Q).map (fun q => (rd b P D q.1, mergeBlocks b D q.1.2 q.2)))
    {g : Record Ξ S × (∀ i : (b ⁻¹' (D : Set J) : Set I), S i) → ℝ} (hg : Measurable g)
    (hgG : recordPart b Q ν P D G j = fun p => g (rd b P D p)) :
    ∫⁻ r, ‖g (rd b P D r.1.1)‖ₑ * ENNReal.ofReal |F (zz b D j r) - F (zt b D j r)|
        ∂((ν.prod Q) ⊗ₘ κ).prod Q ≤
      L * ∑ e, ∑' i, (E e ∩ {i | b i = j}).indicator (fun i =>
        (ρ * ∫⁻ x, h i x * a i x ∂Q) ^ (1 / 2 : ℝ) *
        (ρ * ∫⁻ x, h i x * ENNReal.ofReal (blockPart b Q D G (b i) x ^ 2) *
          ∫⁻ x', β i (mergeBlocks b D x x') ∂Q ∂Q) ^ (1 / 2 : ℝ)) i := by
  classical
  have hW := RecordW1.measurable_recordMap P
  have hrd := measurable_rd (b := b) P D
  have hmz := measurable_zz (Ξ := Ξ) (S := S) (b := b) D j
  have hmt := measurable_zt (Ξ := Ξ) (S := S) (b := b) D j
  have mp1 : MeasurePreserving (Prod.fst : (Ξ × ∀ i, S i) × (∀ i, S i) → _)
      ((ν.prod Q) ⊗ₘ κ) (ν.prod Q) := ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have mp2 : MeasurePreserving (Prod.fst : ((Ξ × ∀ i, S i) × (∀ i, S i)) × (∀ i, S i) → _)
      (((ν.prod Q) ⊗ₘ κ).prod Q) ((ν.prod Q) ⊗ₘ κ) := measurePreserving_fst
  have A1 : ∀ᵐ r ∂((ν.prod Q) ⊗ₘ κ).prod Q, zz b D j r ∈ good :=
    (mp_zz hb D j).quasiMeasurePreserving.ae hgood
  have A2 : ∀ᵐ r ∂((ν.prod Q) ⊗ₘ κ).prod Q, zt b D j r ∈ good :=
    (mp_zt hb hlz).quasiMeasurePreserving.ae hgood
  have hms : MeasurableSet {q : (Ξ × ∀ i, S i) × (∀ i, S i) | ∀ i,
      (b i = j → ∀ i' ∈ (P.recordMap q.1).queried, b i' = j → ¬ near i i') →
        q.2 i = q.1.2 i} := by
    have : {q : (Ξ × ∀ i, S i) × (∀ i, S i) | ∀ i,
      (b i = j → ∀ i' ∈ (P.recordMap q.1).queried, b i' = j → ¬ near i i') →
        q.2 i = q.1.2 i} = ⋂ i, ((if b i = j then
          {q | P.recordMap q.1 ∈ nq near b i} else ∅) ∪ {q | q.2 i = q.1.2 i}) := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
      refine forall_congr' fun i => ?_
      by_cases hi : b i = j
      · have e : (∀ i' ∈ (P.recordMap q.1).queried, b i' = j → ¬ near i i') ↔
            P.recordMap q.1 ∉ nq near b i :=
          ⟨fun H ⟨i', h2, h3, h4⟩ => H i' h2 (h3.trans hi) h4,
            fun H i' h2 h3 h4 => H ⟨i', h2, h3.trans hi.symm, h4⟩⟩
        simp only [hi, forall_const, ite_true, Set.mem_ofPred_eq, e]
        exact not_imp_not.symm.trans (by tauto)
      · simp [hi]
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.union ?_
      (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
        ((measurable_pi_apply i).comp measurable_fst.snd))
    split_ifs
    · exact (hW.comp measurable_fst) (measurableSet_nq near i)
    · exact MeasurableSet.empty
  have A3 := mp2.quasiMeasurePreserving.ae (Measure.ae_compProd_of_ae_ae hms
    (Filter.Eventually.of_forall hagree))
  have A4 := mp2.quasiMeasurePreserving.ae (mp1.quasiMeasurePreserving.ae hcov)
  -- the terms
  let t : I → ((Ξ × ∀ i, S i) × ∀ i, S i) × (∀ i, S i) → ℝ≥0∞ := fun i r =>
    (nq near b i).indicator 1 (P.recordMap r.1.1) *
      (a i (zz b D j r) * β i (zt b D j r)) ^ (1 / 2 : ℝ)
  have hindm : ∀ i, Measurable fun r : ((Ξ × ∀ i, S i) × ∀ i, S i) × (∀ i, S i) =>
      (nq near b i).indicator (1 : Record Ξ S → ℝ≥0∞) (P.recordMap r.1.1) := fun i =>
    (measurable_one.indicator (measurableSet_nq near i)).comp (hW.comp measurable_fst.fst)
  have htm : ∀ i, Measurable (t i) := fun i =>
    (hindm i).mul ((((ha i).comp hmz).mul ((hβ i).comp hmt)).pow_const _)
  have hgm : Measurable fun r : ((Ξ × ∀ i, S i) × ∀ i, S i) × (∀ i, S i) =>
      ‖g (rd b P D r.1.1)‖ₑ := (hg.comp (hrd.comp measurable_fst.fst)).enorm
  have hpt : ∀ᵐ r ∂((ν.prod Q) ⊗ₘ κ).prod Q,
      ENNReal.ofReal |F (zz b D j r) - F (zt b D j r)| ≤
        L * ∑ e, ∑' i, (E e ∩ {i | b i = j}).indicator (fun i => t i r) i := by
    filter_upwards [A1, A2, A3, A4] with r h1 h2 h3 h4
    have hfin : {i | b i = j ∧ P.recordMap r.1.1 ∈ nq near b i}.Finite := by
      refine ((Record.finite_queried (P.recordMap r.1.1)).biUnion
        fun i' _ => hnear i').subset ?_
      rintro i ⟨-, i', h5, -, h6⟩
      exact Set.mem_biUnion h5 h6
    have hs : ∀ i, i ∈ hfin.toFinset ↔ b i = j ∧ P.recordMap r.1.1 ∈ nq near b i := fun i =>
      hfin.mem_toFinset
    refine (hchange _ h1 _ h2 j hfin.toFinset (fun i hi => ((hs i).1 hi).1) ?_).trans ?_
    · intro i hi
      by_cases hij : b i = j
      · by_cases hjD : j ∈ D
        · simp [zz, zt, mergeBlocks, hij, hjD]
        have h5 := h3 i fun _ i' h6 h7 h8 => hi ((hs i).2 ⟨hij, i', h6, h7.trans hij.symm, h8⟩)
        simp [zz, zt, mergeBlocks, hij, hjD, h5]
      · by_cases hiD : b i ∈ D <;> simp [zz, zt, mergeBlocks, hij, hiD]
    · gcongr
      have h5 : ∀ i ∈ hfin.toFinset, (a i (zz b D j r) * β i (zt b D j r)) ^ (1 / 2 : ℝ) ≤
          ∑ e, (E e ∩ {i | b i = j}).indicator (fun i => t i r) i := by
        intro i hi
        obtain ⟨hij, i', h6, h7, h8⟩ := (hs i).1 hi
        obtain ⟨e, he⟩ := h4 i i' h6 h7 h8
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le)
          (Finset.mem_univ e))
        rw [Set.indicator_of_mem (show i ∈ E e ∩ {i | b i = j} from ⟨he, hij⟩)]
        have : P.recordMap r.1.1 ∈ nq near b i := ⟨i', h6, h7, h8⟩
        simp only [t, Set.indicator_of_mem this, Pi.one_apply, one_mul]
      refine (Finset.sum_le_sum h5).trans ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun e _ => ENNReal.sum_le_tsum _
  have hterm : ∀ i, b i = j → ∫⁻ r, ‖g (rd b P D r.1.1)‖ₑ * t i r ∂((ν.prod Q) ⊗ₘ κ).prod Q ≤
      (ρ * ∫⁻ x, h i x * a i x ∂Q) ^ (1 / 2 : ℝ) *
        (ρ * ∫⁻ x, h i x * ENNReal.ofReal (blockPart b Q D G (b i) x ^ 2) *
          ∫⁻ x', β i (mergeBlocks b D x x') ∂Q ∂Q) ^ (1 / 2 : ℝ) := by
    rintro i rfl
    have f1 := first_factor (κ := κ) hb D (hh i) (ha i) (hloc i) (hρ i)
    have f2 := second_factor hb hη hind (hβ i) (hρ i) hlz hg hGm hG hgG
    have m1 : Measurable fun r : ((Ξ × ∀ i, S i) × ∀ i, S i) × (∀ i, S i) =>
        (nq near b i).indicator (1 : Record Ξ S → ℝ≥0∞) (P.recordMap r.1.1) *
          a i (zz b D (b i) r) := (hindm i).mul ((ha i).comp hmz)
    have m2 : Measurable fun r : ((Ξ × ∀ i, S i) × ∀ i, S i) × (∀ i, S i) =>
        (nq near b i).indicator (1 : Record Ξ S → ℝ≥0∞) (P.recordMap r.1.1) *
          (ENNReal.ofReal (g (rd b P D r.1.1) ^ 2) * β i (zt b D (b i) r)) :=
      (hindm i).mul (((hg.comp (hrd.comp measurable_fst.fst)).pow_const 2).ennreal_ofReal.mul
        ((hβ i).comp hmt))
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (((ν.prod Q) ⊗ₘ κ).prod Q)
      Real.HolderConjugate.two_two (m1.pow_const (1 / 2 : ℝ)).aemeasurable
      (m2.pow_const (1 / 2 : ℝ)).aemeasurable
    simp only [sqrt_sq] at hH
    refine le_trans (le_of_eq ?_) (hH.trans (mul_le_mul' (ENNReal.rpow_le_rpow f1 (by norm_num))
      (ENNReal.rpow_le_rpow f2 (by norm_num))))
    refine lintegral_congr fun r => ?_
    simp only [t, Pi.mul_apply]
    by_cases hr : P.recordMap r.1.1 ∈ nq near b i
    · simp only [Set.indicator_of_mem hr, Pi.one_apply, one_mul]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ofReal_sq_eq,
        ← ENNReal.rpow_mul]
      norm_num
      ring
    · simp [Set.indicator_of_notMem hr]
  have htm' : ∀ e i, Measurable fun r => (E e ∩ {i | b i = j}).indicator (fun i => t i r) i := by
    intro e i
    by_cases hi : i ∈ E e ∩ {i | b i = j}
    · simp only [Set.indicator_of_mem hi]
      exact htm i
    · simp only [Set.indicator_of_notMem hi]
      exact measurable_const
  calc _ ≤ ∫⁻ r, ‖g (rd b P D r.1.1)‖ₑ *
        (L * ∑ e, ∑' i, (E e ∩ {i | b i = j}).indicator (fun i => t i r) i)
          ∂((ν.prod Q) ⊗ₘ κ).prod Q := by
        refine lintegral_mono_ae ?_
        filter_upwards [hpt] with r hr
        gcongr
    _ = L * ∑ e, ∑' i, ∫⁻ r, ‖g (rd b P D r.1.1)‖ₑ *
        (E e ∩ {i | b i = j}).indicator (fun i => t i r) i ∂((ν.prod Q) ⊗ₘ κ).prod Q := by
        have e1 : ∀ r : ((Ξ × ∀ i, S i) × ∀ i, S i) × (∀ i, S i), ‖g (rd b P D r.1.1)‖ₑ *
            (L * ∑ e, ∑' i, (E e ∩ {i | b i = j}).indicator (fun i => t i r) i) =
            L * ∑ e, ∑' i, ‖g (rd b P D r.1.1)‖ₑ *
              (E e ∩ {i | b i = j}).indicator (fun i => t i r) i := fun r => by
          rw [mul_left_comm, Finset.mul_sum]
          simp only [ENNReal.tsum_mul_left]
        have hgt : ∀ e i, Measurable fun r => ‖g (rd b P D r.1.1)‖ₑ *
            (E e ∩ {i | b i = j}).indicator (fun i => t i r) i := fun e i => hgm.mul (htm' e i)
        simp only [e1]
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_finsetSum _ fun e _ =>
          Measurable.tsum fun i => hgt e i]
        congr 1
        exact Finset.sum_congr rfl fun e _ =>
          lintegral_tsum fun i => (hgt e i).aemeasurable
    _ ≤ _ := by
        gcongr with e _ i
        by_cases hi : i ∈ E e ∩ {i | b i = j}
        · simp only [Set.indicator_of_mem hi]
          exact hterm i hi.2
        · simp [Set.indicator_of_notMem hi]

end Step

/-- `b ≤ t + √b √δ` gives `b ≤ 2 t + δ`. -/
theorem absorb {x t δ : ℝ≥0∞} (hx : x ≠ ∞)
    (h : x ≤ t + x ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) : x ≤ 2 * t + δ := by
  have hy := ENNReal.young_inequality (x ^ (1 / 2 : ℝ)) (δ ^ (1 / 2 : ℝ))
    Real.HolderConjugate.two_two
  rw [sqrt_sq, sqrt_sq, ← ENNReal.add_div] at hy
  have h2 : 2 * (x ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) ≤ x + δ := by
    refine (mul_le_mul_right hy 2).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_ofNat]
    exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have h3 : x + x ≤ x + (2 * t + δ) := by
    calc x + x = 2 * x := (two_mul x).symm
      _ ≤ 2 * (t + x ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) := by gcongr
      _ = 2 * t + 2 * (x ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) := mul_add _ _ _
      _ ≤ 2 * t + (x + δ) := by gcongr
      _ = _ := by ring
  exact (ENNReal.add_le_add_iff_left hx).1 h3

end HDHC.X10

namespace HDHC

open X10

/-- Proof of `BlockRedraw.Stmt`. -/
theorem BlockRedraw.proof : BlockRedraw.Stmt := by
  intro I J Ξ ι _ _ _ _ _ _ S _ _ near b ν _ Q _ hbl hnear P hstop G F hGm hG hFm hF h a β ρ L E
    good hh ha hβ hloc hρ hcov hgood hchange D
  classical
  have hb := hbl.independent
  have hW := RecordW1.measurable_recordMap P
  obtain ⟨⟨η, hηM, hη, hind⟩, -⟩ := RecordCondIndep.proof I J Ξ S b ν Q hb P hstop hW
  choose κ hκM hagree _ hlaw using RedrawBlocks.proof I J Ξ S b near ν Q hb
    (fun _ A B _ _ hAB => hbl.rangeDependent A B hAB) P hstop
  let Δ : (∀ i, S i) → ℝ := fun x => G x - F x
  have hΔm : Measurable Δ := hGm.sub hFm
  have hΔ : MemLp Δ 2 Q := hG.sub hF
  have hfac : ∀ j, ∃ g : Record Ξ S × (∀ i : (b ⁻¹' (D : Set J) : Set I), S i) → ℝ,
      Measurable g ∧ recordPart b Q ν P D G j = g ∘ rd b P D := fun j =>
    Measurable.exists_eq_measurable_comp (f := rd b P D)
      (stronglyMeasurable_condExp (m := MeasurableSpace.comap (rd b P D) inferInstance)).measurable
  choose g hg hgG using hfac
  have gl := fun k => memLp_recordPart (ν := ν) P hb D hGm hG k
  have fl := fun k => memLp_blockPart hb D hGm hG k
  have dl := fun k => memLp_blockPart hb D hΔm hΔ k
  set c : I → ℝ≥0∞ := fun i => (ρ * ∫⁻ x, h i x * a i x ∂Q) ^ (1 / 2 : ℝ) *
        (ρ * ∫⁻ x, h i x * ENNReal.ofReal (blockPart b Q D G (b i) x ^ 2) *
          ∫⁻ x', β i (mergeBlocks b D x x') ∂Q ∂Q) ^ (1 / 2 : ℝ) with hc
  have hj : ∀ j ∈ Dᶜ, ∫⁻ p, ENNReal.ofReal (recordPart b Q ν P D G j p ^ 2) ∂ν.prod Q ≤
      L * ∑ e, ∑' i, (E e ∩ {i | b i = j}).indicator c i +
        (∫⁻ p, ENNReal.ofReal (recordPart b Q ν P D G j p ^ 2) ∂ν.prod Q) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ENNReal.ofReal (blockPart b Q D Δ j x ^ 2) ∂Q) ^ (1 / 2 : ℝ) := by
    intro j hjD
    have := hκM j
    have hlz := law_zt hb (hlaw j) (Finset.mem_compl.1 hjD)
    have hg2 : MemLp (fun p => g j (rd b P D p)) 2 (ν.prod Q) := by
      have := gl j
      rwa [hgG j] at this
    have pF := pairing hb hlz (hg j) hg2 hFm hF
    have pΔ := pairing hb hlz (hg j) hg2 hΔm hΔ
    have pG := pairing hb hlz (hg j) hg2 hGm hG
    have hgG' : ∀ p, recordPart b Q ν P D G j p = g j (rd b P D p) := fun p =>
      congrFun (hgG j) p
    -- `𝔼 g_j² = 𝔼 g_j f_j`
    have e1 : ∫ p, recordPart b Q ν P D G j p ^ 2 ∂ν.prod Q =
        ∫ p, g j (rd b P D p) * blockPart b Q D G j p.2 ∂ν.prod Q := by
      have hle := (recPair_le (b := b) P D).comap_le
      have hpull := condExp_mul_of_aestronglyMeasurable_left (μ := ν.prod Q)
        (m := MeasurableSpace.comap (rd b P D) inferInstance)
        (f := fun p => g j (rd b P D p)) (g := fun p => blockPart b Q D G j p.2)
        (((hg j).comp (comap_measurable _)).stronglyMeasurable).aestronglyMeasurable
        (imul hg2 ((fl j).comp_snd ν)) (((fl j).comp_snd ν).integrable one_le_two)
      refine Eq.trans ?_ (integral_condExp hle)
      refine Eq.trans ?_ (integral_congr_ae hpull).symm
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      change _ = g j (rd b P D p) * recordPart b Q ν P D G j p
      simp only [hgG', sq]
    have e2 : ∫ p, recordPart b Q ν P D G j p ^ 2 ∂ν.prod Q =
        ∫ r, g j (rd b P D r.1.1) * (F (zz b D j r) - F (zt b D j r))
          ∂((ν.prod Q) ⊗ₘ κ j).prod Q +
        ∫ p, g j (rd b P D p) * blockPart b Q D Δ j p.2 ∂ν.prod Q := by
      rw [e1, ← pG.2, ← pΔ.2, ← integral_add pF.1 pΔ.1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      simp only [Δ]
      ring
    have e3 : ∫⁻ p, ENNReal.ofReal (recordPart b Q ν P D G j p ^ 2) ∂ν.prod Q =
        ENNReal.ofReal (∫ p, recordPart b Q ν P D G j p ^ 2 ∂ν.prod Q) :=
      (ofReal_integral_eq_lintegral_ofReal (gl j).integrable_sq
        (Filter.Eventually.of_forall fun x => sq_nonneg _)).symm
    refine (e3.trans (congrArg _ e2)).trans_le (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_))
    · refine le_trans ?_ (change_step hb hη hind hnear hGm hG hh ha hβ hloc hρ hcov hgood
        hchange (hagree j) hlz (hg j) (hgG j))
      calc _ ≤ ‖∫ r, g j (rd b P D r.1.1) * (F (zz b D j r) - F (zt b D j r))
            ∂((ν.prod Q) ⊗ₘ κ j).prod Q‖ₑ := by
            rw [Real.enorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (le_abs_self _)
        _ ≤ _ := enorm_integral_le_lintegral_enorm _
        _ = _ := by simp only [enorm_mul, Real.enorm_eq_ofReal_abs]
    · have h1 := cs hg2.aestronglyMeasurable ((dl j).comp_snd ν).aestronglyMeasurable
      have h2 : ∫⁻ p : Ξ × (∀ i, S i), ENNReal.ofReal (blockPart b Q D Δ j p.2 ^ 2) ∂ν.prod Q =
          ∫⁻ x, ENNReal.ofReal (blockPart b Q D Δ j x ^ 2) ∂Q :=
        (mp_snd (ν := ν)).lintegral_comp
          ((measurable_blockPart D hΔm j).pow_const 2).ennreal_ofReal
      rw [h2] at h1
      simpa only [hgG'] using h1
  have hBfin : recordSum b Q ν P D G ≠ ∞ := by
    refine ENNReal.sum_ne_top.2 fun j _ => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (gl j).integrable_sq
      (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hsum : recordSum b Q ν P D G ≤
      L * ρ * (∑ e, (∑' i : {i // i ∈ E e ∧ b i ∉ D}, ∫⁻ x, h i x * a i x ∂Q) ^ (1 / 2 : ℝ) *
            (∑' i : {i // i ∈ E e ∧ b i ∉ D}, ∫⁻ x, h i x *
              ENNReal.ofReal (blockPart b Q D G (b i) x ^ 2) *
                ∫⁻ x', β i (mergeBlocks b D x x') ∂Q ∂Q) ^ (1 / 2 : ℝ)) +
        recordSum b Q ν P D G ^ (1 / 2 : ℝ) *
          (∫⁻ x, ENNReal.ofReal ((G x - F x) ^ 2) ∂Q) ^ (1 / 2 : ℝ) := by
    refine (Finset.sum_le_sum hj).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [← Finset.mul_sum, mul_assoc, Finset.sum_comm]
      gcongr
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      have h1 : ∑ j ∈ Dᶜ, ∑' i, (E e ∩ {i | b i = j}).indicator c i =
          ∑' i : {i // i ∈ E e ∧ b i ∉ D}, c i := by
        rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Eq.trans ?_ (tsum_subtype {i | i ∈ E e ∧ b i ∉ D} c).symm
        refine tsum_congr fun i => ?_
        by_cases hi : i ∈ E e ∧ b i ∉ D
        · rw [Set.indicator_of_mem (show i ∈ {i | i ∈ E e ∧ b i ∉ D} from hi),
            Finset.sum_eq_single_of_mem (b i) (Finset.mem_compl.2 hi.2)]
          · exact Set.indicator_of_mem (show i ∈ E e ∩ {i' | b i' = b i} from ⟨hi.1, rfl⟩) c
          · intro j _ hne
            exact Set.indicator_of_notMem (fun h' => hne h'.2.symm) c
        · rw [Set.indicator_of_notMem (show i ∉ {i | i ∈ E e ∧ b i ∉ D} from hi)]
          refine Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (fun h' => hi ⟨h'.1, ?_⟩) c
          have h3 : b i = j := h'.2
          rw [h3]
          exact Finset.mem_compl.1 hj
      rw [h1]
      refine (cs_tsum _ _).trans (le_of_eq ?_)
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_mul_mul_comm,
        ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    · have h1 := cs_tsum (fun j : (Dᶜ : Finset J) =>
          ∫⁻ p, ENNReal.ofReal (recordPart b Q ν P D G j p ^ 2) ∂ν.prod Q)
        (fun j : (Dᶜ : Finset J) => ∫⁻ x, ENNReal.ofReal (blockPart b Q D Δ j x ^ 2) ∂Q)
      rw [tsum_fintype, tsum_fintype, tsum_fintype] at h1
      rw [← Finset.sum_coe_sort]
      refine h1.trans ?_
      rw [Finset.sum_coe_sort Dᶜ fun j =>
          ∫⁻ p, ENNReal.ofReal (recordPart b Q ν P D G j p ^ 2) ∂ν.prod Q,
        Finset.sum_coe_sort Dᶜ fun j => ∫⁻ x, ENNReal.ofReal (blockPart b Q D Δ j x ^ 2) ∂Q]
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (blockSum_le hb D hΔm hΔ) (by norm_num))
  refine (absorb hBfin hsum).trans (le_of_eq ?_)
  ring

end HDHC
