module

public import HDHC.Proofs.Walk.AreaOscillation
public import HDHC.Proofs.Walk.PairMass.Constants
public import HDHC.Statements.Walk.MassOscillation

/-!
# Oscillation in the mass norm

Target `MassOscillation.Stmt`.

`faceSum_mass_le` for each cell of `B`, with `y = u - b` and `k = 𝖠 u`: the pairing of the currents
with a voltage `w` below `χ y` is `⟨m F, w⟩`. The area terms are bounded by (5.6)-area on `B⁺`.

It uses `GlobalNetwork` and `PlateVoltage`, both from another packet.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

open WalkW5 in
theorem MassOscillation.proof_of (hG : GlobalNetwork.Stmt) (hP : PlateVoltage.Stmt) :
    MassOscillation.Stmt := by
  intro d hd
  refine ⟨2, fun D₀ N c₁ hc₁ => ?_⟩
  obtain ⟨ca, hca, harea⟩ := AreaOscillation.proof d (D₀ + 4) c₁ hd hc₁
  set Am : ℝ := massConst d N * (D₀ + 1) ^ d * (2 + ca) with hAm
  have hD1 : (1 : ℝ) ≤ (D₀ + 1) ^ d :=
    one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) D₀; linarith)
  have hAm1 : 1 ≤ Am := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_massConst d N) hD1) (by linarith)
  have hc1 : (1 : ℝ) ≤ (2 : ℕ) * Am * c₁ ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hAm1)
      (one_le_pow₀ hc₁)
  refine ⟨(2 : ℕ) * Am * c₁ ^ 2 + ca, by linarith, ?_⟩
  intro n U κ₀ A H hA D hD lo hi B hDl hB hsub Bp h hh u F heq
  obtain ⟨z₁, hz₁⟩ := hB
  set b := boxMean B u with hb
  set y : Contact d n → ℝ := fun x => u x - b with hy
  set T : (Fin d → ℤ) → ℝ := fun z => 2 * (U * cellE A z u) + areaNormSq (cellVolt y z) with hT
  set G : (Fin d → ℤ) → ℝ := fun z => faceSum z fun x => D.mass x * F x ^ 2 with hG'
  have hU : 1 ≤ U := hA.one_le_U
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hAn : ∀ z, IsNetwork (A z) := fun z => (hA.regular z).isNetwork
  have hE0 : ∀ z, 0 ≤ cellE A z u := fun z => (hAn z).energy_nonneg _
  have hm0 : ∀ x, 0 ≤ D.mass x := fun x => by
    have h1 := glueSum_nonneg (f := D.base) hD.base_nonneg x
    have h2 : 0 ≤ ∑' z, ∑ α, ((globalNet (D.map α z)).gamma (D.plate α z) x +
        (globalNet fun z' => (D.map α z z')ᵀ).gamma (D.plateT α z) x) :=
      tsum_nonneg fun z => Finset.sum_nonneg fun α _ =>
        add_nonneg (rate_gamma_nonneg _ _) (rate_gamma_nonneg _ _)
    have h3 := contactArea_pos d n
    rw [MassData.mass]
    linarith
  have hT0 : ∀ z, 0 ≤ T z := fun z =>
    add_nonneg (mul_nonneg zero_le_two (mul_nonneg hU0 (hE0 z))) (areaNormSq_nonneg _)
  have hG0 : ∀ z, 0 ≤ G z := fun z =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (hm0 _) (sq_nonneg _)
  have hself : ∀ z : Fin d → ℤ, z ∈ latticeBox 1 z := fun z => by
    refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
    · change z i - ((1 : ℕ) : ℤ) ≤ z i
      omega
    · change z i ≤ z i + ((1 : ℕ) : ℤ)
      omega
  have hN : ∀ z₀ ∈ B, latticeBox 1 z₀ ⊆ Bp := fun z₀ hz₀ =>
    latticeBox_subset_Icc (hsub hz₀) one_le_two
  have hN2 : ∀ z₀ ∈ B, latticeBox 2 z₀ ⊆ Bp := fun z₀ hz₀ =>
    latticeBox_subset_Icc (hsub hz₀) le_rfl
  have hh1 : 1 ≤ h := (hA.one_le_H z₁).trans (hh z₁ (hN z₁ hz₁ (hself z₁)))
  have hEy : ∀ z, energy (A z) (cellVolt y z) = cellE A z u := fun z => by
    have h1 : cellVolt y z = cellVolt u z + fun _ => -b := by
      funext a
      simp only [cellVolt, hy, Pi.add_apply, sub_eq_add_neg]
    rw [h1, cellE, PriceN2.energy_add, PriceN2.symPart_mulVec_const (hAn z), dotProduct_zero,
      PriceN2.energy_eq_dot_symPart (A z) fun _ => -b, PriceN2.symPart_mulVec_const (hAn z),
      dotProduct_zero, mul_zero, add_zero, add_zero]
  have hAy : ∀ z, A z *ᵥ cellVolt y z = A z *ᵥ cellVolt u z := fun z => by
    have h1 : cellVolt y z = cellVolt u z - fun _ => b := rfl
    rw [h1, mulVec_sub, PriceN2.mulVec_const_of_row_sum (hAn z).row_sum, sub_zero]
  set K := c₁ * h ^ c₁ with hK
  have hone : ∀ z₀ ∈ B, faceSum z₀ (fun x => D.mass x * y x ^ 2) ≤
      massConst d N * K ^ 2 * (∑ z ∈ Bp, T z + ∑ z ∈ Bp, G z) := by
    intro z₀ hz₀
    have hsubN := hN z₀ hz₀
    set X := cellContacts n (latticeBox 1 z₀) with hX
    set Φ := √(∑ x ∈ X, D.mass x * F x ^ 2) with hΦ
    have hfirst : ∀ x ∈ X, x.1 ∈ Bp := by
      intro x hx
      obtain ⟨z, hz, a, rfl⟩ := mem_cellContacts.1 hx
      refine hN2 z₀ hz₀ (Finset.mem_Icc.2 ?_)
      have h1 := Finset.mem_Icc.1 hz
      have h2 : ∀ i, z i - 1 ≤ (glue z a).1 i ∧ (glue z a).1 i ≤ z i := by
        intro i
        simp only [glue]
        split_ifs
        · omega
        · rw [Pi.sub_apply, Pi.single_apply]
          split_ifs <;> omega
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have : z₀ i - ((1 : ℕ) : ℤ) ≤ z i := h1.1 i
        have := (h2 i).1
        change z₀ i - ((2 : ℕ) : ℤ) ≤ (glue z a).1 i
        omega
      · have : z i ≤ z₀ i + ((1 : ℕ) : ℤ) := h1.2 i
        have := (h2 i).2
        change (glue z a).1 i ≤ z₀ i + ((2 : ℕ) : ℤ)
        omega
    have hΦ2 : Φ ^ 2 ≤ ∑ z ∈ Bp, G z := by
      rw [hΦ, Real.sq_sqrt (Finset.sum_nonneg fun x _ => mul_nonneg (hm0 x) (sq_nonneg _))]
      have h1 : X ⊆ (Bp ×ˢ Finset.univ : Finset (Contact d n)) := fun x hx =>
        Finset.mem_product.2 ⟨hfirst x hx, Finset.mem_univ _⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg h1
        fun x _ _ => mul_nonneg (hm0 x) (sq_nonneg _)).trans (le_of_eq ?_)
      rw [Finset.sum_product]
      rfl
    have h1 := faceSum_mass_le hG hP hd hc₁ hA hD (z₀ := z₀) (h := h) (y := y)
      (k := fun z => A z *ᵥ cellVolt u z) (T := T) (Φ := Φ)
      (fun z hz => hh z (hsubN hz))
      (fun z _ => PriceN2.sum_mulVec_of_col_sum (hAn z).col_sum _)
      (fun z _ => ?_) (fun z _ => ?_) fun w hw => ?_
    · refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add
        (Finset.sum_le_sum_of_subset_of_nonneg hsubN fun z _ _ => hT0 z) hΦ2)
        (mul_nonneg (zero_le_one.trans (one_le_massConst d N)) (sq_nonneg _)))
    · rw [localNormSq, hEy, hT]
      have := mul_nonneg hU0 (hE0 z)
      change U * cellE A z u + _ ≤ 2 * (U * cellE A z u) + _
      linarith
    · rw [← hAy, (((PriceValues.proof (Terminal d n) (A z) (hAn z)
        (hA.regular z).isIrreducible).1 (cellVolt y z)).1), hEy]
      have h1 : √U ≤ U := by
        rw [Real.sqrt_le_left hU0]
        nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg zero_le_two (hE0 z))
      have h3 := areaNormSq_nonneg (cellVolt y z)
      change √U * (2 * cellE A z u) ≤ 2 * (U * cellE A z u) + areaNormSq (cellVolt y z)
      linear_combination h2 + h3
    · have hop : ∑ z ∈ latticeBox 1 z₀, cellVolt w z ⬝ᵥ (A z *ᵥ cellVolt u z) =
          ∑ x ∈ X, w x * (D.mass x * F x) := by
        have h1 : ∀ z ∉ latticeBox 1 z₀, ∀ a,
            w (glue z a) * (A z *ᵥ cellVolt u z) a = 0 := fun z hz a => by
          rw [eq_zero_of_abs_le_cutoff hw hz, zero_mul]
        have h2 : ∑' x, w x * glueSum (fun z => A z *ᵥ cellVolt u z) x =
            ∑ z ∈ latticeBox 1 z₀, cellVolt w z ⬝ᵥ (A z *ᵥ cellVolt u z) :=
          tsum_mul_glueSum (φ := w) h1
        rw [← h2, tsum_eq_sum (s := X)]
        · refine Finset.sum_congr rfl fun x hx => ?_
          rw [← op_globalNet hG hd hAn, heq x (hfirst x hx)]
        · intro x hx
          have h3 : w x = 0 := by
            obtain ⟨a, ha⟩ := exists_glue_eq (fst_mem_contactCells x)
            rw [← ha]
            exact eq_zero_of_abs_le_cutoff hw (fun h4 => hx (ha ▸ glue_mem_cellContacts h4 a)) a
          rw [h3, zero_mul]
      rw [hop, mul_comm Φ]
      refine (sum_le_sqrt_mul_sqrt X (f := fun x => D.mass x * w x ^ 2)
        (g := fun x => D.mass x * F x ^ 2) (fun x _ => mul_nonneg (hm0 x) (sq_nonneg _))
        (fun x _ => mul_nonneg (hm0 x) (sq_nonneg _)) fun x _ => le_of_eq (by ring)).trans ?_
      refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_))
        (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_left (sq_le_sq.2 (hw x)) (hm0 x)
  -- the area terms
  have hsE : 0 ≤ ∑ z ∈ Bp, cellE A z u := Finset.sum_nonneg fun z _ => hE0 z
  have hsG : 0 ≤ ∑ z ∈ Bp, G z := Finset.sum_nonneg fun z _ => hG0 z
  have hsT : ∑ z ∈ Bp, T z + ∑ z ∈ Bp, G z ≤
      (2 + ca) * h ^ ca * (U * ∑ z ∈ Bp, cellE A z u + ∑ z ∈ Bp, G z) := by
    have h1 : ∑ z ∈ Bp, areaNormSq (cellVolt y z) ≤
        ca * h ^ ca * U * ∑ z ∈ Bp, cellE A z u := by
      refine harea n U κ₀ A H hA (fun i => lo i - 2) (fun i => hi i + 2) B (fun i => ?_)
        ⟨z₁, hz₁⟩ (fun z hz => hN2 z hz ?_) h hh u b (Or.inl hb)
      · have := hDl i
        push_cast
        omega
      · refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
        · change z i - ((2 : ℕ) : ℤ) ≤ z i
          omega
        · change z i ≤ z i + ((2 : ℕ) : ℤ)
          omega
    have h2 : ∑ z ∈ Bp, T z = 2 * (U * ∑ z ∈ Bp, cellE A z u) +
        ∑ z ∈ Bp, areaNormSq (cellVolt y z) := by
      rw [hT, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have h3 : 1 ≤ h ^ ca := Real.one_le_rpow hh1 (zero_le_one.trans hca)
    have h4 : 0 ≤ U * ∑ z ∈ Bp, cellE A z u := mul_nonneg hU0 hsE
    have h5 : U * ∑ z ∈ Bp, cellE A z u ≤ h ^ ca * (U * ∑ z ∈ Bp, cellE A z u) :=
      le_mul_of_one_le_left h4 h3
    have h6 : ∑ z ∈ Bp, G z ≤ h ^ ca * ∑ z ∈ Bp, G z := le_mul_of_one_le_left hsG h3
    have h7 : 0 ≤ ca * (h ^ ca * ∑ z ∈ Bp, G z) :=
      mul_nonneg (zero_le_one.trans hca) (mul_nonneg (zero_le_one.trans h3) hsG)
    have h8 : 0 ≤ h ^ ca * ∑ z ∈ Bp, G z := mul_nonneg (zero_le_one.trans h3) hsG
    rw [h2]
    linear_combination h1 + 2 * h5 + h6 + h7 + h8
  refine (Finset.sum_le_sum hone).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (B.card : ℝ) ≤ (D₀ + 1) ^ d := by
    exact_mod_cast (Finset.card_le_card hsub).trans (card_Icc_le hDl)
  set R := U * ∑ z ∈ Bp, cellE A z u + ∑ z ∈ Bp, G z with hR
  have hR0 : 0 ≤ R := add_nonneg (mul_nonneg hU0 hsE) hsG
  have hfac : (B.card : ℝ) * (massConst d N * K ^ 2) * ((2 + ca) * h ^ ca) ≤
      ((2 : ℕ) * Am * c₁ ^ 2 + ca) * h ^ ((2 : ℕ) * Am * c₁ ^ 2 + ca) := by
    have h1 : (B.card : ℝ) * (massConst d N * K ^ 2) * ((2 + ca) * h ^ ca) ≤
        Am * K ^ 2 * h ^ ca := by
      have h2 := mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (mul_nonneg (zero_le_one.trans (one_le_massConst d N)) (sq_nonneg K))
          (mul_nonneg (show (0 : ℝ) ≤ 2 + ca by linarith)
            (Real.rpow_nonneg (zero_le_one.trans hh1) ca)))
      rw [hAm]
      linear_combination h2
    refine h1.trans ?_
    rw [Real.rpow_add (zero_lt_one.trans_le hh1), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (zero_le_one.trans hh1) _)
    refine (mul_pow_rpow_le one_le_two hAm1 hc₁ hh1).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hca))
      (Real.rpow_nonneg (zero_le_one.trans hh1) _)
  have h1 := mul_le_mul_of_nonneg_left hsT (show 0 ≤ (B.card : ℝ) * (massConst d N * K ^ 2) from
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (zero_le_one.trans (one_le_massConst d N))
      (sq_nonneg _)))
  have h2 := mul_le_mul_of_nonneg_right hfac hR0
  linear_combination h1 + h2

end HDHC
