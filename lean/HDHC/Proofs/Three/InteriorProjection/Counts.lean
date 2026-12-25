module

public import HDHC.Proofs.Three.InteriorProjection.Arithmetic
public import HDHC.Proofs.Three.InteriorProjection.Assembly

/-!
# The numbers of cells and of boxes

Helpers for `InteriorProjection.Stmt`: the near cells, the cells that their procedures may stop in,
the boxes of the grid that these may reach, and the logarithm of their number are polynomial in `T`.
-/

@[expose] public section

open Matrix

namespace HDHC.H7

open W8 CompactK2 CompactK10

variable {d : ℕ}

theorem cells_counts {A : Mat d} {r rt T ε w x0 a0 : ℝ} (h : Frame A r rt) (hT : 1 ≤ T)
    (hε : 0 < ε) (hrtT : rt ≤ T) (hw : 1 ≤ w) (hx0 : 0 ≤ x0) (ha0 : 0 ≤ a0)
    (hop : 2 * opNorm (r • A) ≤ 4 * w ^ x0 * T ^ a0) (x₀ : Vec d) (l r0 : ℕ)
    (ph : Fin d → ℤ) :
    let τ := T ^ ε
    let Rb := 4 * w ^ x0 * T ^ a0
    let N := cellsIn x₀ ((4 * τ * rt) • A)
    let Dc := cellsIn x₀ ((6 * τ * rt) • A)
    let Qb := Finset.Icc (cellBoxLo x₀ Rb) (cellBoxHi x₀ Rb)
    let Ab := nearBoxes l ph (Dc.biUnion fun z => latticeBox r0 z)
    let YN : ℝ := d * (ε + 1 + a0)
    let cA : ℝ := 36 ^ d * (2 * r0 + 1) ^ d * 3 ^ d + 1
    N ⊆ Dc ∧ (N.card : ℝ) ≤ (36 * w ^ x0) ^ d * T ^ YN ∧
      (Ab.card : ℝ) ≤ cA * w ^ ((d : ℝ) * x0) * T ^ YN ∧ (Qb.card : ℝ) ≤ (3 * Rb) ^ d ∧
      (Nat.clog 2 Ab.card : ℝ) + 2 ≤
        (4 + 2 * (cA * w ^ ((d : ℝ) * x0)) + 2 * YN / ε) * T ^ ε := by
  intro τ Rb N Dc Qb Ab YN cA
  have hT0 : 0 < T := by linarith
  have hw0 : 0 < w := by linarith
  have hτ : 1 ≤ τ := Real.one_le_rpow hT hε.le
  have hτ0 : 0 < τ := by linarith
  have hr1 := h.one_le
  have hrrt := h.le_rt
  have hrt1 : 1 ≤ rt := hr1.trans hrrt
  have hP1 : 1 ≤ w ^ x0 := Real.one_le_rpow hw hx0
  have hTa1 : 1 ≤ T ^ a0 := Real.one_le_rpow hT ha0
  have hR4 : 4 ≤ Rb := by
    change 4 ≤ 4 * w ^ x0 * T ^ a0
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hP1 hTa1)
  have hYN0 : 0 ≤ YN := by
    change 0 ≤ (d : ℝ) * (ε + 1 + a0)
    positivity
  have hcA1 : 1 ≤ cA := by
    have : (0 : ℝ) ≤ 36 ^ d * (2 * r0 + 1) ^ d * 3 ^ d := by positivity
    change 1 ≤ (36 : ℝ) ^ d * (2 * r0 + 1) ^ d * 3 ^ d + 1
    linarith
  have hNsub : N ⊆ Dc := by
    intro z hz
    have h4 : (0 : ℝ) < 4 * τ := by linarith
    have h6 : (0 : ℝ) < 6 * τ := by linarith
    change z ∈ cellsIn x₀ ((4 * τ * rt) • A) at hz
    change z ∈ cellsIn x₀ ((6 * τ * rt) • A)
    rw [mem_cellsIn, mul_smul, mem_ellipsoid_smul_iff h.det_rt_ne h4] at hz
    rw [mem_cellsIn, mul_smul, mem_ellipsoid_smul_iff h.det_rt_ne h6]
    linarith
  have hbig : ((36 * w ^ x0) ^ d * T ^ YN : ℝ) = (36 * w ^ x0 * T ^ (ε + 1 + a0)) ^ d := by
    rw [mul_pow _ (T ^ (ε + 1 + a0)), ← Real.rpow_mul_natCast hT0.le]
    change _ * T ^ ((d : ℝ) * (ε + 1 + a0)) = _
    rw [mul_comm (d : ℝ)]
  have hDcard : (Dc.card : ℝ) ≤ (36 * w ^ x0) ^ d * T ^ YN := by
    refine (card_cells_le h (by linarith : (1 : ℝ) ≤ 6 * τ) hR4 hop x₀).trans ?_
    rw [hbig]
    have h1 : 1 ≤ τ * rt * Rb :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hτ hrt1) (by linarith)
    have h2 : τ * rt * Rb ≤ 4 * w ^ x0 * T ^ (ε + 1 + a0) := by
      have h3 : τ * rt ≤ τ * T := mul_le_mul_of_nonneg_left hrtT hτ0.le
      refine (mul_le_mul_of_nonneg_right h3 (by linarith)).trans_eq ?_
      change T ^ ε * T * (4 * w ^ x0 * T ^ a0) = _
      rw [Real.rpow_add hT0, Real.rpow_add hT0, Real.rpow_one]
      ring
    have h4 : 6 * τ * rt * Rb = 6 * (τ * rt * Rb) := by ring
    refine pow_le_pow_left₀ (by rw [h4]; linarith) ?_ d
    linarith
  have hAcard : (Ab.card : ℝ) ≤ cA * w ^ ((d : ℝ) * x0) * T ^ YN := by
    have h1 : Ab.card ≤ Dc.card * (2 * r0 + 1) ^ d * 3 ^ d + 1 := by
      refine (card_nearBoxes_le _ _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) 1)
      exact Finset.card_biUnion_le_card_mul _ _ _ fun z _ => (card_latticeBox r0 z).le
    have h2 : (Ab.card : ℝ) ≤ Dc.card * (2 * r0 + 1) ^ d * 3 ^ d + 1 := by exact_mod_cast h1
    have h3 : w ^ ((d : ℝ) * x0) = (w ^ x0) ^ d := by
      rw [mul_comm (d : ℝ), Real.rpow_mul_natCast hw0.le]
    have h4 : 1 ≤ w ^ ((d : ℝ) * x0) * T ^ YN :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hw (by positivity))
        (Real.one_le_rpow hT hYN0)
    have h5 : (Dc.card : ℝ) * (2 * r0 + 1) ^ d * 3 ^ d ≤
        (36 ^ d * (2 * r0 + 1) ^ d * 3 ^ d) * (w ^ ((d : ℝ) * x0) * T ^ YN) := by
      have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDcard
        (by positivity : (0 : ℝ) ≤ (2 * r0 + 1) ^ d)) (by positivity : (0 : ℝ) ≤ 3 ^ d)
      refine h6.trans_eq ?_
      rw [h3, mul_pow]
      ring
    have h7 : cA * w ^ ((d : ℝ) * x0) * T ^ YN =
        (36 ^ d * (2 * r0 + 1) ^ d * 3 ^ d) * (w ^ ((d : ℝ) * x0) * T ^ YN) +
          w ^ ((d : ℝ) * x0) * T ^ YN := by
      have h8 : cA = 36 ^ d * (2 * r0 + 1) ^ d * 3 ^ d + 1 := rfl
      rw [h8]
      ring
    rw [h7]
    exact h2.trans (add_le_add h5 h4)
  refine ⟨hNsub, (Nat.cast_le.2 (Finset.card_le_card hNsub)).trans hDcard, hAcard, ?_, ?_⟩
  · exact (card_cellBox x₀ (by linarith)).trans
      (pow_le_pow_left₀ (by linarith) (by linarith) d)
  · refine clog_le ?_ hYN0 hT hε hAcard
    exact one_le_mul_of_one_le_of_one_le hcA1 (Real.one_le_rpow hw (by positivity))

end HDHC.H7
