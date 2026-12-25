module

public import HDHC.Defs.Walk.Companion
public import HDHC.Proofs.Walk.ConstantMono

/-!
# Irreducible networks in measurable families, and the constant of a companion

Helpers of the target `PairEnvironment.Stmt` (setup of Part C).

For a network the irreducibility depends only on which entries vanish, so the set of the data for
which a measurable cell map is an irreducible network is measurable. The plate maps of the mass
have their own class constants, which are enlarged here to a common one.
-/

public section

open Matrix MeasureTheory

namespace HDHC.X9

variable {d n : ℕ}

/-- Two networks with the same vanishing entries are irreducible together. -/
private theorem isIrreducible_of_pattern {Λ Λ' : CellMap d n} (hn : IsNetwork Λ)
    (hn' : IsNetwork Λ') (h : ∀ a b, Λ a b = 0 ↔ Λ' a b = 0) (hi : IsIrreducible Λ) :
    IsIrreducible Λ' := by
  intro f hf x y
  have hnn : ∀ a b : Terminal d n, 0 ≤ -Λ' a b * ‖f a - f b‖ ^ 2 := by
    intro a b
    by_cases hab : a = b
    · simp [hab]
    · exact mul_nonneg (neg_nonneg.2 (hn'.offDiag_nonpos a b hab)) (sq_nonneg _)
  rw [hn'.energy_eq] at hf
  have h1 : ∑ a, ∑ b, -Λ' a b * ‖f a - f b‖ ^ 2 = 0 := by linarith only [hf]
  have h2 : ∀ a b : Terminal d n, -Λ' a b * ‖f a - f b‖ ^ 2 = 0 := fun a b =>
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn a b).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => hnn a b).1 h1 a
        (Finset.mem_univ _)) b (Finset.mem_univ _)
  refine hi f ?_ x y
  have h3 : ∀ a b : Terminal d n, -Λ a b * ‖f a - f b‖ ^ 2 = 0 := by
    intro a b
    rcases mul_eq_zero.1 (h2 a b) with h4 | h4
    · rw [(h a b).2 (neg_eq_zero.1 h4), neg_zero, zero_mul]
    · rw [h4, mul_zero]
  rw [hn.energy_eq]
  simp only [h3, Finset.sum_const_zero, mul_zero]

/-- The set of the data for which a measurable cell map is an irreducible network is measurable. -/
theorem measurableSet_irreducible {S : Type*} [MeasurableSpace S] {A : S → CellMap d n}
    (hA : ∀ a b, Measurable fun y => A y a b) :
    MeasurableSet {y | IsNetwork (A y) ∧ IsIrreducible (A y)} := by
  classical
  have hnet : MeasurableSet {y | IsNetwork (A y)} := by
    have h : {y | IsNetwork (A y)} = (⋂ x, ⋂ y, {s | x ≠ y → A s x y ≤ 0}) ∩
        (⋂ x, {s | ∑ y, A s x y = 0}) ∩ (⋂ y, {s | ∑ x, A s x y = 0}) := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨h.offDiag_nonpos, h.row_sum⟩, h.col_sum⟩,
        fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [h]
    refine ((MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => ?_).inter
      (MeasurableSet.iInter fun x => ?_)).inter (MeasurableSet.iInter fun y => ?_)
    · by_cases hxy : x = y
      · simp [hxy]
      · simp only [ne_eq, hxy, not_false_eq_true, forall_const]
        exact measurableSet_le (hA x y) measurable_const
    · exact measurableSet_eq_fun (Finset.measurable_sum _ fun y _ => hA x y) measurable_const
    · exact measurableSet_eq_fun (Finset.measurable_sum _ fun x _ => hA x y) measurable_const
  set P : Set (Terminal d n → Terminal d n → Bool) := {P | ∃ Λ : CellMap d n,
    IsNetwork Λ ∧ IsIrreducible Λ ∧ ∀ a b, P a b = true ↔ Λ a b = 0} with hP
  have hfib : ∀ Q : Terminal d n → Terminal d n → Bool,
      MeasurableSet {y | ∀ a b, Q a b = true ↔ A y a b = 0} := by
    intro Q
    have h : {y | ∀ a b, Q a b = true ↔ A y a b = 0} =
        ⋂ a, ⋂ b, {y | Q a b = true ↔ A y a b = 0} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [h]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
    cases Q a b
    · simp only [Bool.false_eq_true, false_iff]
      exact (measurableSet_eq_fun (hA a b) measurable_const).compl
    · simp only [true_iff]
      exact measurableSet_eq_fun (hA a b) measurable_const
  have h : {y | IsNetwork (A y) ∧ IsIrreducible (A y)} = {y | IsNetwork (A y)} ∩
      ⋃ Q ∈ P, {y | ∀ a b, Q a b = true ↔ A y a b = 0} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    refine and_congr_right fun hn => ⟨fun hi => ?_, fun ⟨Q, ⟨Λ, hΛ, hi, h1⟩, h2⟩ => ?_⟩
    · have hQ : ∀ a b, decide (A y a b = 0) = true ↔ A y a b = 0 := fun a b => by simp
      exact ⟨fun a b => decide (A y a b = 0), ⟨A y, hn, hi, hQ⟩, hQ⟩
    · exact isIrreducible_of_pattern hΛ hn (fun a b => (h1 a b).symm.trans (h2 a b)) hi
  rw [h]
  exact hnet.inter (MeasurableSet.biUnion P.to_countable fun Q _ => hfib Q)

/-- The constant of a companion may be enlarged. The map `A` need only be an irreducible network;
`IsCompanion.mono_const` asks for its regularity at the constant of the companion. -/
theorem companion_mono {U c c' H : ℝ} {A B : CellMap d n} (h : IsCompanion U c H A B)
    (hn : IsNetwork A) (hi : IsIrreducible A) (hc : 0 ≤ c) (hU : 0 ≤ U) (hH : 1 ≤ H)
    (hcc : c ≤ c') : IsCompanion U c' H A B := by
  have hM : c * H ^ c ≤ c' * H ^ c' := mul_rpow_self_mono hc hcc hH
  have hN : ∀ v : Terminal d n → ℝ, 0 ≤ localNormSq U A v := fun v =>
    add_nonneg (mul_nonneg hU (hn.energy_nonneg v)) (areaNormSq_nonneg v)
  have hcomm : ∀ B' : CellMap d n, HasCompanionComm U (c * H ^ c) A B' →
      HasCompanionComm U (c' * H ^ c') A B' := fun B' h' ℓ v w b hb hℓ => by
    refine (h' ℓ v w b hb hℓ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hb) (Real.sqrt_nonneg _)) ?_)
    positivity
  refine ⟨h.toIsPlateMap.mono hM, fun v k hk => ?_, fun ℓ v b s hb hℓ hs => ?_,
    hcomm _ h.comm, hcomm _ h.comm_transpose⟩
  · exact (h.price_le v k hk).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcc (Real.sqrt_nonneg _))
      (PriceN2.price_nonneg hn hi v hk))
  · exact (h.product ℓ v b s hb hℓ hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM (sq_nonneg _)) (hN v))

end HDHC.X9
