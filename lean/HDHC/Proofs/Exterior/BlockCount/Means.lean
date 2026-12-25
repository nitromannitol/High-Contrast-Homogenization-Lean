module

public import HDHC.Defs.Exterior.Blocks
public import HDHC.Proofs.Walk.RecordLocality
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Variance

/-!
# The block means are orthogonal projections

Common base of `BlockCount`, `BlockProjection` and `BlockRedraw`: the array `(X_D, X'_{Dᶜ})` has the
law of `X` when the blocks are independent, the means `𝔼[· | X_D]` are conditional expectations, and
the parts of different blocks are orthogonal.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.X10

variable {I J : Type} {S : I → Type} [∀ i, MeasurableSpace (S i)] [DecidableEq J]

omit [DecidableEq J] [∀ i, MeasurableSpace (S i)] in
theorem mp_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {T : α → β} (hT : MeasurePreserving T μ ν) {f : β → ℝ}
    (hf : Integrable f ν) : ∫ a, f (T a) ∂μ = ∫ y, f y ∂ν := by
  rw [← hT.map_eq] at hf ⊢
  exact (integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable).symm

theorem measurable_merge (b : I → J) (D : Finset J) :
    Measurable fun p : (∀ i, S i) × (∀ i, S i) => mergeBlocks b D p.1 p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : b i ∈ D
  · simp only [mergeBlocks, h, ite_true]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [mergeBlocks, h, ite_false]
    exact (measurable_pi_apply i).comp measurable_snd

omit [∀ i, MeasurableSpace (S i)] in
theorem merge_merge (b : I → J) (D D' : Finset J) (x y z : ∀ i, S i) :
    mergeBlocks b D' (mergeBlocks b D x y) z =
      mergeBlocks b (D ∩ D') x (mergeBlocks b D' y z) := by
  funext i
  by_cases h : b i ∈ D <;> by_cases h' : b i ∈ D' <;> simp [mergeBlocks, h, h']

omit [∀ i, MeasurableSpace (S i)] in
theorem merge_left (b : I → J) {D D' : Finset J} (h : D ⊆ D') (x y z : ∀ i, S i) :
    mergeBlocks b D (mergeBlocks b D' x y) z = mergeBlocks b D x z := by
  funext i
  by_cases h1 : b i ∈ D
  · simp [mergeBlocks, h1, h h1]
  · simp [mergeBlocks, h1]

variable [Fintype J] (b : I → J) (Q : Measure (∀ i, S i)) [IsProbabilityMeasure Q]

/-- `(X_D, X'_{Dᶜ})` has the law of `X`. -/
theorem mp_merge (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q) (D : Finset J) :
    MeasurePreserving (fun p : (∀ i, S i) × (∀ i, S i) => mergeBlocks b D p.1 p.2)
      (Q.prod Q) Q := by
  have hm : ∀ j, Measurable (restrictTo (S := S) (b ⁻¹' {j})) :=
    fun j => RecordW1.measurable_restrictTo _
  let A : (∀ i, S i) → ∀ j : D, ∀ i : (b ⁻¹' {(j : J)} : Set I), S i :=
    fun x j => restrictTo _ x
  let B : (∀ i, S i) → ∀ j : (Dᶜ : Finset J), ∀ i : (b ⁻¹' {(j : J)} : Set I), S i :=
    fun x j => restrictTo _ x
  have hA : Measurable A := measurable_pi_iff.2 fun j => hm j
  have hB : Measurable B := measurable_pi_iff.2 fun j => hm j
  have hAB : IndepFun A B Q := hb.indepFun_finset D Dᶜ disjoint_compl_right hm
  let g : (∀ j : D, ∀ i : (b ⁻¹' {(j : J)} : Set I), S i) ×
      (∀ j : (Dᶜ : Finset J), ∀ i : (b ⁻¹' {(j : J)} : Set I), S i) → ∀ i, S i := fun p i =>
    if h : b i ∈ D then p.1 ⟨b i, h⟩ ⟨i, rfl⟩ else p.2 ⟨b i, Finset.mem_compl.2 h⟩ ⟨i, rfl⟩
  have hg : Measurable g := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : b i ∈ D
    · simp only [g, h, dite_true]
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
    · simp only [g, h, dite_false]
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
  refine ⟨measurable_merge b D, ?_⟩
  have h1 : (fun p : (∀ i, S i) × (∀ i, S i) => mergeBlocks b D p.1 p.2) =
      g ∘ Prod.map A B := by
    funext p i
    by_cases h : b i ∈ D <;> simp [mergeBlocks, g, A, B, h, restrictTo]
  have h2 : g ∘ (fun x => (A x, B x)) = id := by
    funext x i
    by_cases h : b i ∈ D <;> simp [g, A, B, h, restrictTo]
  rw [h1, ← Measure.map_map hg (hA.prodMap hB), ← Measure.map_prod_map _ _ hA hB,
    ← (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).1 hAB,
    Measure.map_map hg (hA.prodMk hB), h2, Measure.map_id]

variable {b Q}

omit [Fintype J] in
theorem measurable_blockMean (D : Finset J) {G : (∀ i, S i) → ℝ} (hG : Measurable G) :
    Measurable (blockMean b Q D G) :=
  ((hG.comp (measurable_merge b D)).stronglyMeasurable.integral_prod_right').measurable

omit [Fintype J] [IsProbabilityMeasure Q] in
theorem blockMean_merge {D D' : Finset J} (h : D ⊆ D') (G : (∀ i, S i) → ℝ) (x y : ∀ i, S i) :
    blockMean b Q D G (mergeBlocks b D' x y) = blockMean b Q D G x := by
  simp only [blockMean, merge_left b h]

/-- The conditional expectation property: `𝔼 u G = 𝔼 u 𝔼[G | X_D]` if `u` is a function of
`X_D`. -/
theorem integral_mul_blockMean (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q)
    (D : Finset J) {u G : (∀ i, S i) → ℝ} (hu : ∀ x y, u (mergeBlocks b D x y) = u x)
    (huG : Integrable (fun x => u x * G x) Q) :
    ∫ x, u x * G x ∂Q = ∫ x, u x * blockMean b Q D G x ∂Q := by
  have hmp := mp_merge b Q hb D
  rw [← mp_integral hmp huG]
  refine (integral_prod _ (hmp.integrable_comp_of_integrable huG)).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp, hu, blockMean, integral_const_mul]

theorem memLp_blockMean (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q)
    (D : Finset J) {G : (∀ i, S i) → ℝ} (hGm : Measurable G) (hG : MemLp G 2 Q) :
    MemLp (blockMean b Q D G) 2 Q := by
  have hmp := mp_merge b Q hb D
  have h2 : MemLp (fun p : (∀ i, S i) × (∀ i, S i) => G (mergeBlocks b D p.1 p.2)) 2
      (Q.prod Q) := hG.comp_measurePreserving hmp
  have hsq : Integrable (fun p : (∀ i, S i) × (∀ i, S i) => G (mergeBlocks b D p.1 p.2) ^ 2)
      (Q.prod Q) := h2.integrable_sq
  refine (memLp_two_iff_integrable_sq (measurable_blockMean D hGm).aestronglyMeasurable).2 ?_
  refine hsq.integral_prod_left.mono'
    ((measurable_blockMean D hGm).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hsq.prod_right_ae, (h2.integrable one_le_two).prod_right_ae] with x hx hx1
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hmem : MemLp (fun y => G (mergeBlocks b D x y)) 2 Q :=
    (memLp_two_iff_integrable_sq hx1.aestronglyMeasurable).2 hx
  have := variance_nonneg (fun y => G (mergeBlocks b D x y)) Q
  rw [variance_eq_sub hmem] at this
  simp only [Pi.pow_apply] at this
  simpa [blockMean] using this

theorem blockMean_blockMean (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q)
    (D D' : Finset J) {G : (∀ i, S i) → ℝ} (hG : Integrable G Q) :
    blockMean b Q D (blockMean b Q D' G) =ᵐ[Q] blockMean b Q (D ∩ D') G := by
  have hmp := mp_merge b Q hb D'
  have h1 := (hmp.integrable_comp_of_integrable hG)
  have h0 := ((mp_merge b Q hb (D ∩ D')).integrable_comp_of_integrable hG).prod_right_ae
  filter_upwards [h0] with x hx
  have h2 : Integrable (fun p : (∀ i, S i) × (∀ i, S i) =>
      G (mergeBlocks b (D ∩ D') x (mergeBlocks b D' p.1 p.2))) (Q.prod Q) :=
    hmp.integrable_comp_of_integrable hx
  have h3 := integral_prod _ h2
  have h4 := mp_integral hmp hx
  simp only [blockMean, merge_merge]
  exact h3.symm.trans h4

/-- `𝔼 (M_A f)(M_B g) = 𝔼 (M_{A∩B} f)(M_{A∩B} g)`. All orthogonality relations follow. -/
theorem integral_blockMean_mul (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q)
    (A B : Finset J) {f g : (∀ i, S i) → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) :
    ∫ x, blockMean b Q A f x * blockMean b Q B g x ∂Q =
      ∫ x, blockMean b Q (A ∩ B) f x * blockMean b Q (A ∩ B) g x ∂Q := by
  have mA := memLp_blockMean hb A hfm hf
  have mB := memLp_blockMean hb B hgm hg
  have mC := memLp_blockMean hb (A ∩ B) hgm hg
  have e1 := integral_mul_blockMean hb A (G := blockMean b Q B g)
    (blockMean_merge (Q := Q) (b := b) (Finset.Subset.refl A) f) (mA.integrable_mul mB)
  have e2 : ∫ x, blockMean b Q A f x * blockMean b Q A (blockMean b Q B g) x ∂Q =
      ∫ x, blockMean b Q (A ∩ B) g x * blockMean b Q A f x ∂Q := by
    refine integral_congr_ae ?_
    filter_upwards [blockMean_blockMean hb A B (hg.integrable one_le_two)] with x hx
    rw [hx, mul_comm]
  have hi : A ∩ B ⊆ A := Finset.inter_subset_left
  have e3 := integral_mul_blockMean hb (A ∩ B) (G := blockMean b Q A f)
    (blockMean_merge (Q := Q) (b := b) (Finset.Subset.refl (A ∩ B)) g) (mC.integrable_mul mA)
  rw [e1, e2, e3]
  refine integral_congr_ae ?_
  filter_upwards [blockMean_blockMean hb (A ∩ B) A (hf.integrable one_le_two)] with x hx
  rw [hx, Finset.inter_eq_left.2 hi, mul_comm]

/-- `e(D) = 𝔼 𝔼[G | X_D]²`. -/
@[expose] noncomputable def en (b : I → J) (Q : Measure (∀ i, S i)) (G : (∀ i, S i) → ℝ)
    (D : Finset J) : ℝ :=
  ∫ x, blockMean b Q D G x * blockMean b Q D G x ∂Q

theorem memLp_blockPart (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q)
    (D : Finset J) {G : (∀ i, S i) → ℝ} (hGm : Measurable G) (hG : MemLp G 2 Q) (j : J) :
    MemLp (blockPart b Q D G j) 2 Q :=
  (memLp_blockMean hb (insert j D) hGm hG).sub (memLp_blockMean hb D hGm hG)

theorem integral_blockPart_sq (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q)
    (D : Finset J) {G : (∀ i, S i) → ℝ} (hGm : Measurable G) (hG : MemLp G 2 Q) (j : J) :
    ∫ x, blockPart b Q D G j x ^ 2 ∂Q = en b Q G (insert j D) - en b Q G D := by
  have m1 := memLp_blockMean hb (insert j D) hGm hG
  have m2 := memLp_blockMean hb D hGm hG
  have h := integral_blockMean_mul hb (insert j D) D hGm hGm hG hG
  rw [Finset.inter_eq_right.2 (Finset.subset_insert j D)] at h
  have e : ∀ x, blockPart b Q D G j x ^ 2 =
      blockMean b Q (insert j D) G x * blockMean b Q (insert j D) G x -
        2 * (blockMean b Q (insert j D) G x * blockMean b Q D G x) +
        blockMean b Q D G x * blockMean b Q D G x := fun x => by simp only [blockPart]; ring
  simp only [e]
  rw [integral_add, integral_sub, integral_const_mul, h, en, en]
  · ring
  · exact m1.integrable_mul m1
  · exact (m1.integrable_mul m2).const_mul 2
  · exact (m1.integrable_mul m1).sub ((m1.integrable_mul m2).const_mul 2)
  · exact m2.integrable_mul m2

theorem lintegral_blockPart_sq
    (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q)
    (D : Finset J) {G : (∀ i, S i) → ℝ} (hGm : Measurable G) (hG : MemLp G 2 Q) (j : J) :
    ∫⁻ x, ENNReal.ofReal (blockPart b Q D G j x ^ 2) ∂Q =
      ENNReal.ofReal (en b Q G (insert j D) - en b Q G D) := by
  rw [← integral_blockPart_sq hb D hGm hG j, ofReal_integral_eq_lintegral_ofReal
    (memLp_blockPart hb D hGm hG j).integrable_sq
    (Filter.Eventually.of_forall fun x => sq_nonneg _)]

omit [∀ i, MeasurableSpace (S i)] in
theorem merge_univ (x y : ∀ i, S i) : mergeBlocks b Finset.univ x y = x := by
  funext i; simp [mergeBlocks]

omit [∀ i, MeasurableSpace (S i)] [Fintype J] in
theorem merge_empty (x y : ∀ i, S i) : mergeBlocks b ∅ x y = y := by
  funext i; simp [mergeBlocks]

/-- The parts of two different blocks outside `D` are orthogonal. -/
theorem integral_blockPart_mul
    (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q)
    (D : Finset J) {G G' : (∀ i, S i) → ℝ} (hGm : Measurable G) (hG : MemLp G 2 Q)
    (hGm' : Measurable G') (hG' : MemLp G' 2 Q) {i j : J}
    (hi : i ∉ D) (hij : i ≠ j) :
    ∫ x, blockPart b Q D G i x * blockPart b Q D G' j x ∂Q = 0 := by
  have a1 := memLp_blockMean hb (insert i D) hGm hG
  have a2 := memLp_blockMean hb D hGm hG
  have b1 := memLp_blockMean hb (insert j D) hGm' hG'
  have b2 := memLp_blockMean hb D hGm' hG'
  have e : ∀ x, blockPart b Q D G i x * blockPart b Q D G' j x =
      (blockMean b Q (insert i D) G x * blockMean b Q (insert j D) G' x -
        blockMean b Q (insert i D) G x * blockMean b Q D G' x) -
      (blockMean b Q D G x * blockMean b Q (insert j D) G' x -
        blockMean b Q D G x * blockMean b Q D G' x) := fun x => by
    simp only [blockPart]; ring
  simp only [e]
  have i1 : insert i D ∩ insert j D = D := by
    ext k; simp only [Finset.mem_inter, Finset.mem_insert]
    refine ⟨?_, fun h => ⟨.inr h, .inr h⟩⟩
    rintro ⟨rfl | h, h' | h'⟩
    · exact absurd h' hij
    all_goals assumption
  rw [integral_sub, integral_sub, integral_sub, integral_blockMean_mul hb _ _ hGm hGm' hG hG',
    integral_blockMean_mul hb (insert i D) D hGm hGm' hG hG',
    integral_blockMean_mul hb D (insert j D) hGm hGm' hG hG', i1,
    Finset.inter_eq_right.2 (Finset.subset_insert i D),
    Finset.inter_eq_left.2 (Finset.subset_insert j D)]
  · ring
  · exact a2.integrable_mul b1
  · exact a2.integrable_mul b2
  · exact a1.integrable_mul b1
  · exact a1.integrable_mul b2
  · exact (a1.integrable_mul b1).sub (a1.integrable_mul b2)
  · exact (a2.integrable_mul b1).sub (a2.integrable_mul b2)

end HDHC.X10
