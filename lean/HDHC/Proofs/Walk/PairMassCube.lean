module

public import HDHC.Proofs.Walk.PairMass.Constants
public import HDHC.Proofs.Walk.PairMassCube.Rows
public import HDHC.Statements.Walk.PairMassCube

/-!
# The mass norm of a pair with zero exterior voltage

Target `PairMassCube.Stmt`.

Extend the voltage and the currents by zero and apply `faceSum_mass_le` at each cell of the cube.
The area norms of the voltage are bounded by rows of cells which start at a face where it vanishes.

It uses `GlobalNetwork` and `PlateVoltage`, both from another packet.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace WalkW5

variable {d n : ℕ}

private theorem mem_latticeBox_comm {k : ℕ} {z w : Fin d → ℤ} (h : w ∈ latticeBox k z) :
    z ∈ latticeBox k w := by
  have h' := Finset.mem_Icc.1 h
  refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
  · have : w i ≤ z i + (k : ℤ) := h'.2 i
    change w i - (k : ℤ) ≤ z i
    omega
  · have : z i - (k : ℤ) ≤ w i := h'.1 i
    change z i ≤ w i + (k : ℤ)
    omega

/-- A sum over the neighbors of the cells of `Q` of a function which vanishes outside `Q`. -/
private theorem sum_sum_latticeBox_le {Q : Finset (Fin d → ℤ)} {T : (Fin d → ℤ) → ℝ}
    (h0 : ∀ z, 0 ≤ T z) (hQ : ∀ z ∉ Q, T z = 0) :
    ∑ z₀ ∈ Q, ∑ z ∈ latticeBox 1 z₀, T z ≤ 3 ^ d * ∑ z ∈ Q, T z := by
  have h1 : ∀ z₀ ∈ Q, ∑ z ∈ latticeBox 1 z₀, T z =
      ∑ z ∈ Q, if z ∈ latticeBox 1 z₀ then T z else 0 := by
    intro z₀ _
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
    refine (Finset.sum_subset Finset.inter_subset_right fun z hz h => hQ z fun hzQ => h ?_).symm
    exact Finset.mem_inter.2 ⟨hzQ, hz⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (h0 z)
  have h2 : (Q.filter fun z₀ => z ∈ latticeBox 1 z₀) ⊆ latticeBox 1 z := fun z₀ hz₀ =>
    mem_latticeBox_comm (Finset.mem_filter.1 hz₀).2
  have h3 : (latticeBox 1 z).card = 3 ^ d := by
    rw [latticeBox, Pi.card_Icc]
    have h : ∀ i : Fin d, (Finset.Icc (z i - ((1 : ℕ) : ℤ)) (z i + ((1 : ℕ) : ℤ))).card = 3 :=
      fun i => by
        rw [Int.card_Icc]
        omega
    rw [Finset.prod_congr rfl fun i _ => h i]
    simp
  exact_mod_cast h3 ▸ Finset.card_le_card h2

end WalkW5

open WalkW5 in
theorem PairMassCube.proof_of (hG : GlobalNetwork.Stmt) (hP : PlateVoltage.Stmt) :
    PairMassCube.Stmt := by
  intro d hd
  refine ⟨1, fun N c₁ hc₁ => ?_⟩
  set Am : ℝ := massConst d N * 3 ^ d * (22 * d + 1) with hAm
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hAm1 : 1 ≤ Am := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_massConst d N) (one_le_pow₀ (by norm_num)))
    (by linarith)
  have hc1 : (1 : ℝ) ≤ (3 : ℕ) * Am * c₁ ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hAm1)
      (one_le_pow₀ hc₁)
  refine ⟨(3 : ℕ) * Am * c₁ ^ 3, hc1, ?_⟩
  intro n U κ₀ A H hA D hD lo s hs Q h hh y j hj hcanc hext
  have hmem : ∀ w : Fin d → ℤ, w ∈ Q ↔ ∀ i, lo i ≤ w i ∧ w i ≤ lo i + s - 1 := fun w => by
    rw [show Q = Finset.Icc lo (fun i => lo i + (s : ℤ) - 1) from rfl, Finset.mem_Icc]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  have hlo : lo ∈ Q := (hmem lo).2 fun i => ⟨le_rfl, by omega⟩
  have hself : ∀ z : Fin d → ℤ, z ∈ latticeBox 1 z := fun z => by
    refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
    · change z i - ((1 : ℕ) : ℤ) ≤ z i
      omega
    · change z i ≤ z i + ((1 : ℕ) : ℤ)
      omega
  have hh1 : 1 ≤ h := (hA.one_le_H lo).trans (hh lo hlo lo (hself lo))
  set y' : Contact d n → ℝ := fun x => if contactCells x ⊆ Q then y x else 0 with hy'
  set j' : (Fin d → ℤ) → Terminal d n → ℝ := fun z => if z ∈ Q then j z else 0 with hj'
  set T : (Fin d → ℤ) → ℝ := fun z =>
    U * unitPrice U (A z) (cellVolt y' z) (j' z) + areaNormSq (cellVolt y' z) with hT
  have hU : 1 ≤ U := hA.one_le_U
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hAn : ∀ z, IsNetwork (A z) := fun z => (hA.regular z).isNetwork
  have hj0 : ∀ z, IsZeroTotal (j' z) := fun z => by
    rw [hj']
    dsimp only
    split_ifs with hz
    · exact hj z hz
    · simp [IsZeroTotal]
  have hP0 : ∀ z (v : Terminal d n → ℝ), 0 ≤ unitPrice U (A z) v (j' z) := fun z v =>
    unitPrice_nonneg (hAn z) (hA.regular z).isIrreducible _ _ (hj0 z)
  have hT0 : ∀ z, 0 ≤ T z := fun z =>
    add_nonneg (mul_nonneg hU0 (hP0 z _)) (areaNormSq_nonneg _)
  -- the extension by zero agrees with `y` on the cells of the cube
  have hyQ : ∀ z ∈ Q, cellVolt y' z = cellVolt y z := by
    intro z hz
    funext a
    simp only [cellVolt, hy']
    split_ifs with h1
    · rfl
    · exact (hext _ ⟨z, mem_contactCells_glue z a, hz⟩ h1).symm
  have hy0 : ∀ z ∉ Q, cellVolt y' z = 0 := by
    intro z hz
    funext a
    simp only [cellVolt, hy', Pi.zero_apply]
    exact ite_eq_right fun h1 => hz (h1 (mem_contactCells_glue z a))
  have hTQ : ∀ z ∉ Q, T z = 0 := by
    intro z hz
    have h1 : j' z = 0 := ite_eq_right hz
    have h2 : unitPrice U (A z) 0 0 = 0 := by
      rw [unitPrice, smul_zero, price, mulVec_zero, sub_zero, PriceN2.energy_zero_vec,
        PriceN2.dualEnergy_zero (hAn z), add_zero]
    have h3 : areaNormSq (0 : Terminal d n → ℝ) = 0 := by simp [areaNormSq]
    rw [hT]
    dsimp only
    rw [hy0 z hz, h1, h2, h3, mul_zero, add_zero]
  set K := c₁ * h ^ c₁ with hK
  have hHK : ∀ z ∈ Q, c₁ * H z ^ c₁ ≤ K := fun z hz =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans (hA.one_le_H z))
      (hh z hz z (hself z)) (zero_le_one.trans hc₁)) (zero_le_one.trans hc₁)
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le hc₁
    (Real.one_le_rpow hh1 (zero_le_one.trans hc₁))
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hone : ∀ z₀ ∈ Q, faceSum z₀ (fun x => D.mass x * y' x ^ 2) ≤
      massConst d N * K ^ 2 * ∑ z ∈ latticeBox 1 z₀, T z := by
    intro z₀ hz₀
    have h1 := faceSum_mass_le hG hP hd hc₁ hA hD (z₀ := z₀) (h := h) (y := y')
      (k := fun z => (√U)⁻¹ • j' z) (T := T) (Φ := 0)
      (fun z hz => hh z₀ hz₀ z hz)
      (fun z _ => PriceN2.isZeroTotal_smul (hj0 z) _)
      (fun z _ => (pair_bounds hd hU (hA.one_le_H z) (hA.regular z) _ (hj0 z)).1)
      (fun z _ => (pair_bounds hd hU (hA.one_le_H z) (hA.regular z) _ (hj0 z)).2)
      fun w hw => ?_
    · rwa [zero_pow two_ne_zero, add_zero] at h1
    have h2 : ∑ z ∈ latticeBox 1 z₀, cellVolt w z ⬝ᵥ (√U)⁻¹ • j' z =
        (√U)⁻¹ * ∑' x, w x * glueSum j' x := by
      rw [tsum_mul_glueSum (T := latticeBox 1 z₀) (φ := w) fun z hz a => by
        rw [eq_zero_of_abs_le_cutoff hw hz, zero_mul], Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by rw [dotProduct_smul, smul_eq_mul]; rfl
    have h3 : ∑' x, w x * glueSum j' x = 0 := by
      refine (tsum_congr fun x => ?_).trans tsum_zero
      rcases eq_or_ne (w x) 0 with h0 | h0
      · rw [h0, zero_mul]
      have h4 : y' x ≠ 0 := fun h5 => by
        have h6 := hw x
        rw [h5, mul_zero, abs_zero] at h6
        exact h0 (abs_nonpos_iff.1 h6)
      have h7 : contactCells x ⊆ Q := by
        by_contra h8
        exact h4 (ite_eq_right h8)
      have h9 : glueSum j' x = glueSum j x := by
        refine tsum_congr fun z => Finset.sum_congr rfl fun a _ => ?_
        split_ifs with h10
        · have hz : z ∈ Q := h7 (h10 ▸ mem_contactCells_glue z a)
          rw [hj']
          dsimp only
          rw [ite_eq_left hz]
        · rfl
      rw [h9, hcanc x h7, mul_zero]
    rw [h2, h3, mul_zero, abs_zero, zero_mul]
  -- the area norms
  have hcells : ∑ z ∈ Q, areaNormSq (cellVolt y' z) ≤
      (22 * d * (s + 1) ^ 2) * (K * U * ∑ z ∈ Q, unitPrice U (A z) (cellVolt y' z) (j' z)) := by
    have h1 := sum_areaNormSq_le_of_face_zero (n := n) ⟨0, hd⟩ lo s y' (fun z hz hz0 t => ?_)
    · have h2 : ∑ z ∈ Q, areaNormSq (fun a => cellVolt y' z a - areaMean (cellVolt y' z)) ≤
          K * U * ∑ z ∈ Q, unitPrice U (A z) (cellVolt y' z) (j' z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z hz => ?_
        refine ((hA.regular z).bounds.mean _).trans ?_
        obtain ⟨c, _, hu⟩ := UnitPriceBounds.proof d c₁ hd
        have hE := (hu n U (H z) hU (hA.one_le_H z) (A z) (hA.regular z)).2.2.1
          (cellVolt y' z) (j' z) (hj0 z)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hHK z hz) hU0) hE
          ((hAn z).energy_nonneg _) (mul_nonneg hK0 hU0)
      have h3 : 2 + 20 * d * (s : ℝ) ^ 2 ≤ 22 * d * (s + 1) ^ 2 := by
        have h4 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
        have h5 : (0 : ℝ) ≤ d * (2 * (s : ℝ) ^ 2 + 44 * s) :=
          mul_nonneg (Nat.cast_nonneg _) (by positivity)
        linear_combination h5 + 22 * hd1
      exact h1.trans (mul_le_mul h3 h2 (Finset.sum_nonneg fun z _ => areaNormSq_nonneg _)
        (by positivity))
    · have h5 : ¬ contactCells (glue z (⟨⟨0, hd⟩, false, t⟩ : Terminal d n)) ⊆ Q := by
        intro h6
        have h7 : z - Pi.single (⟨0, hd⟩ : Fin d) 1 ∈ Q := h6 (by simp [glue, contactCells])
        have h8 := ((hmem _).1 h7 ⟨0, hd⟩).1
        rw [Pi.sub_apply, Pi.single_eq_same, hz0] at h8
        omega
      exact ite_eq_right h5
  have hTsum : ∑ z ∈ Q, T z ≤
      (22 * d + 1) * K * (s + 1) ^ 2 * U * ∑ z ∈ Q, unitPrice U (A z) (cellVolt y z) (j z) := by
    have h1 : ∑ z ∈ Q, unitPrice U (A z) (cellVolt y' z) (j' z) =
        ∑ z ∈ Q, unitPrice U (A z) (cellVolt y z) (j z) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [hyQ z hz, show j' z = j z from ite_eq_left hz]
    have h2 : ∑ z ∈ Q, T z = U * ∑ z ∈ Q, unitPrice U (A z) (cellVolt y' z) (j' z) +
        ∑ z ∈ Q, areaNormSq (cellVolt y' z) := by
      rw [hT, Finset.sum_add_distrib, Finset.mul_sum]
    rw [h1] at h2 hcells
    set Sq := ∑ z ∈ Q, unitPrice U (A z) (cellVolt y z) (j z) with hSq
    have hSq0 : 0 ≤ Sq := by
      rw [← h1]
      exact Finset.sum_nonneg fun z _ => hP0 z _
    have h3 : (1 : ℝ) ≤ K * (s + 1) ^ 2 := one_le_mul_of_one_le_of_one_le hK1
      (one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) s; linarith))
    have h4 := le_mul_of_one_le_left (mul_nonneg hU0 hSq0) h3
    rw [h2]
    linear_combination hcells + h4
  have hL : ∑ z ∈ Q, faceSum z (fun x => if contactCells x ⊆ Q then D.mass x * y x ^ 2 else 0) =
      ∑ z ∈ Q, faceSum z (fun x => D.mass x * y' x ^ 2) := by
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
    simp only [hy']
    split_ifs
    · rfl
    · ring
  rw [hL]
  refine (Finset.sum_le_sum hone).trans ?_
  rw [← Finset.mul_sum]
  set Sq := ∑ z ∈ Q, unitPrice U (A z) (cellVolt y z) (j z) with hSq
  have hSq0 : 0 ≤ Sq := Finset.sum_nonneg fun z hz =>
    unitPrice_nonneg (hAn z) (hA.regular z).isIrreducible _ _ (hj z hz)
  have h1 := (sum_sum_latticeBox_le hT0 hTQ).trans
    (mul_le_mul_of_nonneg_left hTsum (by positivity))
  refine (mul_le_mul_of_nonneg_left h1
    (mul_nonneg (zero_le_one.trans (one_le_massConst d N)) (sq_nonneg _))).trans ?_
  have h2 := mul_pow_rpow_le (m := 3) (by norm_num) hAm1 hc₁ hh1
  rw [← hK] at h2
  have h3 := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ ((s : ℝ) + 1) ^ 2 * U * Sq from
      mul_nonneg (mul_nonneg (sq_nonneg _) hU0) hSq0)
  rw [hAm] at h3 ⊢
  linear_combination h3

end HDHC
