module

public import HDHC.Proofs.Compact.GeneralLoads.Cost
public import HDHC.Proofs.Cube.PriceForm
public import HDHC.Defs.Walk.Observation

/-!
# The price of a cell as a quadratic form on pairs

Helper of `SmoothLoads.Stmt` (node C2) and `LowerLevelLoads.Stmt` (node C3a): the price of the sum
of the flat pair and the correction, plus a mass term, as a quadratic form `𝒬` in the data and the
correction. For a map that is not an irreducible network the form is zero.
-/

@[expose] public section

open Matrix MeasureTheory

namespace HDHC.LoadK6

open HDHC.CubeQ1

variable {d n : ℕ}

/-- An irreducible network. -/
def IsGoodCell (Λ : CellMap d n) : Prop := IsNetwork Λ ∧ IsIrreducible Λ

private theorem dot_shifted {X : Type*} [Fintype X] [DecidableEq X] (Λ : Matrix X X ℝ)
    (g : X → ℝ) : g ⬝ᵥ (shifted Λ *ᵥ g) = energy Λ g + (∑ y, g y) ^ 2 := by
  rw [shifted_mulVec, dotProduct_add, PriceN2.energy_eq_dot_symPart, sq]
  simp [dotProduct, ← Finset.sum_mul]

private theorem isIrreducible_of_det {X : Type*} [Fintype X] [DecidableEq X] {Λ : Matrix X X ℝ}
    (hn : IsNetwork Λ) (h : (shifted Λ).det ≠ 0) : IsIrreducible Λ := by
  intro f hf x x'
  have hpsd : (shifted Λ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun g => ?_
    · change (shifted Λ)ᴴ = shifted Λ
      rw [conjTranspose_eq_transpose_of_trivial, shifted, transpose_add, PriceN2.symPart_transpose]
      rfl
    · rw [star_trivial, dot_shifted]
      exact add_nonneg (hn.energy_nonneg _) (sq_nonneg _)
  set c : ℝ := (Fintype.card X : ℝ)⁻¹ * ∑ y, f y with hc
  set g : X → ℝ := f - fun _ => c with hg
  have : Nonempty X := ⟨x⟩
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hg0 : ∑ y, g y = 0 := by
    simp only [hg, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hc, mul_inv_cancel_left₀ hcard, sub_self]
  have hsym : symPart Λ *ᵥ g = symPart Λ *ᵥ f := by
    rw [hg, mulVec_sub, PriceN2.symPart_mulVec_const hn, sub_zero]
  have hconst : ∑ y, (symPart Λ *ᵥ f) y = 0 := PriceN2.isZeroTotal_symPart_mulVec hn f
  have henergy : energy Λ g = 0 := by
    rw [PriceN2.energy_eq_dot_symPart, hsym, hg, sub_dotProduct,
      ← PriceN2.energy_eq_dot_symPart, hf, zero_sub, neg_eq_zero]
    simp only [dotProduct, ← Finset.mul_sum, hconst, mul_zero]
  have h0 : shifted Λ *ᵥ g = 0 := by
    refine hpsd.dotProduct_mulVec_zero_iff.1 ?_
    rw [star_trivial, dot_shifted, henergy, hg0]
    ring
  have h1 : g = 0 := by
    have h2 : Function.Injective (shifted Λ).mulVec := by
      rw [mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.2 h
    exact h2 (h0.trans (mulVec_zero _).symm)
  have h3 : ∀ y, f y = c := fun y => sub_eq_zero.1 (congrFun h1 y)
  rw [h3 x, h3 x']

theorem isGoodCell_iff (Λ : CellMap d n) :
    IsGoodCell Λ ↔ IsNetwork Λ ∧ (shifted Λ).det ≠ 0 :=
  ⟨fun h => ⟨h.1, (isUnit_det_shifted h.1 h.2).ne_zero⟩,
    fun h => ⟨h.1, isIrreducible_of_det h.1 h.2⟩⟩

theorem measurableSet_isGoodCell {α : Type*} [MeasurableSpace α] {Λ : α → CellMap d n}
    (hΛ : ∀ a b, Measurable fun x => Λ x a b) : MeasurableSet {x | IsGoodCell (Λ x)} := by
  have h1 : MeasurableSet {x | IsNetwork (Λ x)} := by
    have e : {x | IsNetwork (Λ x)} =
        (⋂ a, ⋂ b, ⋂ (_ : a ≠ b), {x | Λ x a b ≤ 0}) ∩ (⋂ a, {x | ∑ b, Λ x a b = 0}) ∩
          ⋂ b, {x | ∑ a, Λ x a b = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨h.offDiag_nonpos, h.row_sum⟩, h.col_sum⟩,
        fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [e]
    refine ((MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      MeasurableSet.iInter fun _ => measurableSet_le (hΛ a b) measurable_const).inter
      (MeasurableSet.iInter fun a => ?_)).inter (MeasurableSet.iInter fun b => ?_)
    · exact measurableSet_eq_fun (Finset.measurable_sum _ fun b _ => hΛ a b) measurable_const
    · exact measurableSet_eq_fun (Finset.measurable_sum _ fun a _ => hΛ a b) measurable_const
  have h2 : MeasurableSet {x | (shifted (Λ x)).det ≠ 0} := by
    have h3 : Measurable fun x => (shifted (Λ x)).det := by
      refine (continuous_id.matrix_det).measurable.comp (Measurable.of_eval_matrix _ fun i j => ?_)
      change Measurable fun x => symPart (Λ x) i j + 1
      simp only [symPart, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        smul_eq_mul]
      exact (((hΛ i j).add (hΛ j i)).const_mul _).add_const _
    exact (measurableSet_eq_fun h3 measurable_const).compl
  have e : {x | IsGoodCell (Λ x)} = {x | IsNetwork (Λ x)} ∩ {x | (shifted (Λ x)).det ≠ 0} := by
    ext x
    exact isGoodCell_iff _
  rw [e]
  exact h1.inter h2

/-- The voltage and the normalized current of the sum of data and correction. -/
noncomputable def sumLin (d n : ℕ) (U : ℝ) :
    PairSpace d n →ₗ[ℝ] (Terminal d n → ℝ) × (Terminal d n → ℝ) where
  toFun X := (X.1.1 + X.2.1, (√U)⁻¹ • (X.1.2 + X.2.2))
  map_add' X Y := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.snd_add]
      abel
    · simp only [Prod.snd_add, Prod.fst_add, ← smul_add]
      congr 1
      abel
  map_smul' c X := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add]
    · simp only [Prod.smul_snd, Prod.smul_fst, RingHom.id_apply, ← smul_add]
      exact smul_comm _ _ _

open Classical in
/-- The price of a cell plus the mass term `Σ_x μ_x y_x²`, as a quadratic form. -/
noncomputable def priceQ (U : ℝ) (Λ : CellMap d n) (μ : Terminal d n → ℝ) :
    QuadraticForm ℝ (PairSpace d n) :=
  if IsGoodCell Λ then
    (LinearMap.BilinMap.toQuadraticMap (priceForm Λ)).comp (sumLin d n U) +
      (QuadraticMap.weightedSumSquares ℝ μ).comp
        ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))
  else 0

private theorem priceQ_of_good {U : ℝ} {Λ : CellMap d n} {μ : Terminal d n → ℝ}
    (h : IsGoodCell Λ) (X : PairSpace d n) :
    priceQ U Λ μ X = priceForm Λ (sumLin d n U X) (sumLin d n U X) + ∑ a, μ a * X.2.1 a ^ 2 := by
  rw [priceQ, ite_eq_left h, _root_.add_apply, QuadraticMap.comp_apply, QuadraticMap.comp_apply,
    LinearMap.BilinMap.toQuadraticMap_apply, QuadraticMap.weightedSumSquares_apply]
  simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul, sq]

private theorem isZeroTotal_sum {U : ℝ} {X : PairSpace d n} (hX : X ∈ zeroPairs d n) :
    IsZeroTotal ((√U)⁻¹ • (X.1.2 + X.2.2)) := by
  have h1 : ∑ a, X.1.2 a = 0 := hX.1
  have h2 : ∑ a, X.2.2 a = 0 := hX.2
  simp [IsZeroTotal, ← Finset.mul_sum, Finset.sum_add_distrib, h1, h2]

theorem priceQ_apply {U : ℝ} {Λ : CellMap d n} {μ : Terminal d n → ℝ} (h : IsGoodCell Λ)
    {X : PairSpace d n} (hX : X ∈ zeroPairs d n) :
    priceQ U Λ μ X =
      unitPrice U Λ (X.1.1 + X.2.1) (X.1.2 + X.2.2) + ∑ a, μ a * X.2.1 a ^ 2 := by
  rw [priceQ_of_good h, unitPrice, price_eq_priceForm h.1 h.2 _ (isZeroTotal_sum hX)]
  rfl

theorem unitPrice_nonneg_of_good {U : ℝ} {Λ : CellMap d n} (h : IsGoodCell Λ)
    {v g : Terminal d n → ℝ} (hg : IsZeroTotal g) : 0 ≤ unitPrice U Λ v g := by
  have h1 : IsZeroTotal ((√U)⁻¹ • g) := by
    have h2 : ∑ a, g a = 0 := hg
    simp [IsZeroTotal, ← Finset.mul_sum, h2]
  rw [unitPrice, price_eq_priceForm h.1 h.2 _ h1]
  exact priceForm_self_nonneg h.1 h.2 _ h1

theorem priceQ_nonneg {U : ℝ} {Λ : CellMap d n} {μ : Terminal d n → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    {X : PairSpace d n} (hX : X ∈ zeroPairs d n) : 0 ≤ priceQ U Λ μ X := by
  by_cases h : IsGoodCell Λ
  · rw [priceQ_of_good h]
    exact add_nonneg (priceForm_self_nonneg h.1 h.2 _ (isZeroTotal_sum hX))
      (Finset.sum_nonneg fun a _ => mul_nonneg (hμ a) (sq_nonneg _))
  · rw [priceQ, ite_eq_right h]
    exact le_rfl

theorem measurable_priceQ {α : Type*} [MeasurableSpace α] {U : ℝ} {Λ : α → CellMap d n}
    {μ : α → Terminal d n → ℝ} (hΛ : ∀ a b, Measurable fun x => Λ x a b)
    (hμ : ∀ a, Measurable fun x => μ x a) (X : PairSpace d n) :
    Measurable fun x => priceQ U (Λ x) (μ x) X := by
  classical
  have e : (fun x => priceQ U (Λ x) (μ x) X) = fun x => if IsGoodCell (Λ x) then
      priceForm (Λ x) (sumLin d n U X) (sumLin d n U X) + ∑ a, μ x a * X.2.1 a ^ 2 else 0 := by
    funext x
    split
    · rename_i h
      exact priceQ_of_good h X
    · rename_i h
      rw [priceQ, ite_eq_right h]
      rfl
  rw [e]
  refine Measurable.ite (measurableSet_isGoodCell hΛ) ?_ measurable_const
  exact (measurable_priceForm hΛ (fun _ => measurable_const) (fun _ => measurable_const)
    (fun _ => measurable_const) (fun _ => measurable_const)).add
    (Finset.measurable_sum _ fun a _ => (hμ a).mul_const _)

end HDHC.LoadK6
