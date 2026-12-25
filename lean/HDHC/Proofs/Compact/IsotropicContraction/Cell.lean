module

public import HDHC.Defs.Network.CellFacts
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Proofs.Network.ClassCellBounds.Bounds

/-!
# The contraction on isotropic boxes: the estimate on one cell

Proof of `IsotropicContraction.Stmt`, node C6a.
-/

public section

open Matrix

namespace HDHC.K7

variable {d n : ℕ}

/-- The pairing with the solution pair `(w, B w)`: the price bound of a Lipschitz voltage gives
`⟨ℓ, B w⟩² ≤ 2 M b² E(w)`. -/
theorem sq_dotProduct_mulVec_le {B : CellMap d n} (hB : IsNetwork B) (hi : IsIrreducible B)
    {M b : ℝ} (hM : 0 ≤ M) (ℓ w : Terminal d n → ℝ) (hℓ : price B ℓ 0 ≤ M * b ^ 2) :
    (ℓ ⬝ᵥ (B *ᵥ w)) ^ 2 ≤ 2 * M * b ^ 2 * energy B w := by
  have hz : IsZeroTotal (B *ᵥ w) := by
    change ∑ x, ∑ y, B x y * w y = 0
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun y _ => by rw [← Finset.sum_mul, hB.col_sum, zero_mul]
  have hdual := PriceDuality.proof (Terminal d n) B hB hi
  have h0 : IsZeroTotal (0 : Terminal d n → ℝ) := by simp [IsZeroTotal]
  have h1 := (hdual ℓ 0 h0).2.2.2 w (B *ᵥ w) hz
  have h2 : price B w (B *ᵥ w) ≤ 2 * energy B w := by
    have hS : B *ᵥ w - antiPart B *ᵥ w = symPart B *ᵥ w := by
      rw [← sub_mulVec]; congr 1; ext i j
      simp only [symPart, antiPart, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
        transpose_apply, smul_eq_mul]
      ring
    have h3 : dualEnergy B (symPart B *ᵥ w) ≤ energy B w := by
      refine ciSup_le fun f => ?_
      have h4 := hB.energy_nonneg (f - w)
      have e : energy B (f - w) = energy B f - 2 * ((symPart B *ᵥ w) ⬝ᵥ f) + energy B w := by
        have h5 : (symPart B *ᵥ w) ⬝ᵥ f = (f ⬝ᵥ (B *ᵥ w) + w ⬝ᵥ (B *ᵥ f)) / 2 := by
          have h6 : (Bᵀ *ᵥ w) ⬝ᵥ f = w ⬝ᵥ (B *ᵥ f) := by
            rw [mulVec_transpose, ← dotProduct_mulVec]
          rw [symPart, smul_mulVec, smul_dotProduct, add_mulVec, add_dotProduct, h6,
            dotProduct_comm (B *ᵥ w), smul_eq_mul]
          ring
        simp only [energy, pairing_eq_dotProduct] at h5 ⊢
        rw [h5, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
        ring
      linarith
    rw [price, hS]
    linarith
  have h7 : pairPairing ℓ 0 w (B *ᵥ w) = ℓ ⬝ᵥ (B *ᵥ w) := by
    rw [pairPairing, zero_dotProduct, add_zero]
  rw [h7] at h1
  have h8 : 0 ≤ energy B w := hB.energy_nonneg w
  have h9 : 0 ≤ price B w (B *ᵥ w) := (hdual w _ hz).1
  calc (ℓ ⬝ᵥ (B *ᵥ w)) ^ 2 ≤ price B ℓ 0 * price B w (B *ᵥ w) := h1
    _ ≤ (M * b ^ 2) * (2 * energy B w) := mul_le_mul hℓ h2 h9 (by positivity)
    _ = 2 * M * b ^ 2 * energy B w := by ring

/-- `⟨f, B g⟩ = S(f, g) + ½ (⟨f, B g⟩ - ⟨g, B f⟩)` and Cauchy-Schwarz for the symmetric part. -/
theorem sq_add_dotProduct_le {B : CellMap d n} (hB : IsNetwork B) (f g : Terminal d n → ℝ) :
    (f ⬝ᵥ (B *ᵥ g) + g ⬝ᵥ (B *ᵥ f)) ^ 2 ≤ 4 * energy B f * energy B g := by
  have h : ∀ t : ℝ, 0 ≤ energy B g * (t * t) + (f ⬝ᵥ (B *ᵥ g) + g ⬝ᵥ (B *ᵥ f)) * t +
      energy B f := fun t => by
    have h1 := hB.energy_nonneg (f + t • g)
    simp only [energy, pairing_eq_dotProduct] at h1 ⊢
    rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul] at h1
    simp only [smul_eq_mul] at h1
    nlinarith
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

/-- The estimate on one cell. `ℓ` is the cutoff on the terminals, `ℓ₀` its value at the center and
`w` the voltage. -/
theorem le_dotProduct_cutoff (hd : 1 ≤ d) {U c M b ℓ₀ : ℝ} {B : CellMap d n} (hB : IsNetwork B)
    (hi : IsIrreducible B) (hb : HasCellBounds U c M B) (hU : 1 ≤ U) (hc : 0 ≤ c) (hM : 1 ≤ M)
    (hb0 : 0 ≤ b) (ℓ w : Terminal d n → ℝ) (hℓ : HasLipBound ℓ b)
    (hℓ₀ : ∀ a, |ℓ a - ℓ₀| ≤ b * √d) :
    ℓ₀ * energy B w - (c * d + 4) * M ^ 2 * b * √U * energy B w
        - |areaMean w| * √(2 * M) * b * √(energy B w) ≤ (ℓ * w) ⬝ᵥ (B *ᵥ w) := by
  set β := areaMean w with hβ
  set w' : Terminal d n → ℝ := w - β • 1 with hw'
  set f : Terminal d n → ℝ := (ℓ - ℓ₀ • 1) * w' with hf
  have hE : energy B w' = energy B w := ClassN2.energy_sub_const hB w β
  have hE0 : 0 ≤ energy B w := hB.energy_nonneg w
  have hBw : B *ᵥ w' = B *ᵥ w := by
    have h1 : B *ᵥ (1 : Terminal d n → ℝ) = 0 := by
      funext x
      simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply]
      exact hB.row_sum x
    rw [hw', mulVec_sub, mulVec_smul, h1, smul_zero, sub_zero]
  have hone : (1 : Terminal d n → ℝ) ⬝ᵥ (B *ᵥ w) = 0 := by
    have : (1 : Terminal d n → ℝ) ᵥ* B = 0 := by
      funext y
      simp only [vecMul, dotProduct, Pi.one_apply, one_mul, Pi.zero_apply]
      exact hB.col_sum y
    rw [dotProduct_mulVec, this, zero_dotProduct]
  have hℓlip : HasLipBound (ℓ - ℓ₀ • 1) b := fun x y => by
    have e : (ℓ - ℓ₀ • 1) x - (ℓ - ℓ₀ • 1) y = ℓ x - ℓ y := by
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; ring
    rw [e]; exact hℓ x y
  -- split the pairing
  have hsplit : (ℓ * w) ⬝ᵥ (B *ᵥ w) =
      ℓ₀ * energy B w + f ⬝ᵥ (B *ᵥ w') + β * ((ℓ - ℓ₀ • 1) ⬝ᵥ (B *ᵥ w)) := by
    have e1 : ℓ * w = ℓ₀ • w' + f + β • (ℓ - ℓ₀ • 1) + (ℓ₀ * β) • 1 := by
      funext x
      simp only [hf, hw', Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply,
        smul_eq_mul]
      ring
    have e2 : w' ⬝ᵥ (B *ᵥ w) = energy B w := by
      rw [← hE, energy, pairing_eq_dotProduct, hBw]
    rw [e1, add_dotProduct, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, e2, hone, hBw]
    simp only [smul_eq_mul, mul_zero, add_zero]
  -- the antisymmetric part is a commutator
  have hcomm : f ⬝ᵥ (B *ᵥ w') - w' ⬝ᵥ (B *ᵥ f) = -(commutator B ℓ w' ⬝ᵥ w') := by
    have e1 : f = ℓ * w' - ℓ₀ • w' := by
      funext x
      simp only [hf, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      ring
    have e2 : (ℓ * (B *ᵥ w')) ⬝ᵥ w' = (ℓ * w') ⬝ᵥ (B *ᵥ w') :=
      Finset.sum_congr rfl fun i _ => by simp only [Pi.mul_apply]; ring
    have e3 : (commutator B ℓ w') ⬝ᵥ w' =
        w' ⬝ᵥ (B *ᵥ (ℓ * w')) - (ℓ * w') ⬝ᵥ (B *ᵥ w') := by
      rw [commutator, sub_dotProduct, e2, dotProduct_comm]
    have e4 : f ⬝ᵥ (B *ᵥ w') = (ℓ * w') ⬝ᵥ (B *ᵥ w') - ℓ₀ * (w' ⬝ᵥ (B *ᵥ w')) := by
      rw [e1, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    have e5 : w' ⬝ᵥ (B *ᵥ f) = w' ⬝ᵥ (B *ᵥ (ℓ * w')) - ℓ₀ * (w' ⬝ᵥ (B *ᵥ w')) := by
      rw [e1, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [e3, e4, e5]
    ring
  have hmean : areaNormSq w' ≤ M * U * energy B w := by
    have h1 := hb.mean w
    have e : (fun x => w x - areaMean w) = w' := by
      funext x
      simp [hw', hβ]
    rwa [e] at h1
  have hN0 : 0 ≤ areaNormSq w' := areaNormSq_nonneg _
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hsU : 0 ≤ √U := Real.sqrt_nonneg _
  have hsU2 : √U * √U = U := Real.mul_self_sqrt hU0
  have hMM : M ≤ M ^ 2 := by nlinarith
  -- the energy of `f`
  have hEf : energy B f ≤ (c * d + 2) * (M ^ 2 * b ^ 2 * U * energy B w) := by
    have h1 := hb.product (ℓ - ℓ₀ • 1) w' b (b * √d) hb0 hℓlip (fun a => by
      simpa using hℓ₀ a)
    rw [hE] at h1
    have h2 : (b * √d) ^ 2 = b ^ 2 * d := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    rw [h2, ← hf] at h1
    have h3 : M * b ^ 2 * (U * energy B w + areaNormSq w') ≤
        M * b ^ 2 * (U * energy B w + M * U * energy B w) := by gcongr
    have h4 : c * (b ^ 2 * d) * energy B w ≤ c * d * (M ^ 2 * b ^ 2 * U * energy B w) := by
      have h5 : (1 : ℝ) ≤ M ^ 2 * U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) hU
      have h6 : 0 ≤ c * d * (b ^ 2 * energy B w) := by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
        positivity
      nlinarith [mul_le_mul_of_nonneg_left h5 h6]
    have h7 : M * b ^ 2 * (U * energy B w + M * U * energy B w) ≤
        2 * (M ^ 2 * b ^ 2 * U * energy B w) := by
      have h8 : 0 ≤ b ^ 2 * U * energy B w := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hMM h8]
    linarith
  have hsym := sq_add_dotProduct_le hB f w'
  rw [hE] at hsym
  set K := c * d + 2 with hK
  have hK2 : 2 ≤ K := by
    have : (0 : ℝ) ≤ c * d := mul_nonneg hc (Nat.cast_nonneg _)
    linarith
  set P := M ^ 2 * b * √U * energy B w with hP
  have hP0 : 0 ≤ P := by positivity
  have hS : -(2 * K * P) ≤ f ⬝ᵥ (B *ᵥ w') + w' ⬝ᵥ (B *ᵥ f) := by
    have h1 : (f ⬝ᵥ (B *ᵥ w') + w' ⬝ᵥ (B *ᵥ f)) ^ 2 ≤ (2 * K * P) ^ 2 := by
      have h2 : 4 * energy B f * energy B w ≤ 4 * (K * (M ^ 2 * b ^ 2 * U * energy B w)) *
          energy B w := by gcongr
      have h3 : 4 * (K * (M ^ 2 * b ^ 2 * U * energy B w)) * energy B w =
          4 * K * (b * √U * energy B w) ^ 2 * M ^ 2 := by
        linear_combination (-4 * K * M ^ 2 * b ^ 2 * energy B w ^ 2) * hsU2
      have h4 : (2 * K * P) ^ 2 = 4 * K * (b * √U * energy B w) ^ 2 * M ^ 2 * (K * M ^ 2) := by
        rw [hP]; ring
      have h5 : 1 ≤ K * M ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hM)
      have h6 : 0 ≤ 4 * K * (b * √U * energy B w) ^ 2 * M ^ 2 := by
        have : 0 ≤ K := by linarith
        positivity
      nlinarith [mul_le_mul_of_nonneg_left h5 h6]
    exact (abs_le.1 (abs_le_of_sq_le_sq h1 (mul_nonneg (by linarith) hP0))).1
  have hC : commutator B ℓ w' ⬝ᵥ w' ≤ 3 * P := by
    have h1 := hb.comm ℓ w' w' b hb0 hℓ
    rw [hE] at h1
    have h2 : √(U * energy B w * energy B w) = √U * energy B w := by
      rw [mul_assoc, Real.sqrt_mul hU0, Real.sqrt_mul_self hE0]
    have h3 : √(areaNormSq w') * √(energy B w) ≤ M * √U * energy B w := by
      have h4 : √(areaNormSq w') ≤ M * √U * √(energy B w) := by
        refine (Real.sqrt_le_sqrt hmean).trans ?_
        rw [Real.sqrt_mul (mul_nonneg hM0 hU0), Real.sqrt_mul hM0]
        have : √M ≤ M := (Real.sqrt_le_left hM0).2 hMM
        gcongr
      refine (mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)).trans_eq ?_
      rw [mul_assoc, Real.mul_self_sqrt hE0]
    have h5 : M * b * (√U * energy B w + M * √U * energy B w + M * √U * energy B w) ≤
        3 * P := by
      have h6 : 0 ≤ b * √U * energy B w := by positivity
      rw [hP]
      nlinarith [mul_le_mul_of_nonneg_right hMM h6]
    refine (le_abs_self _).trans (h1.trans (le_trans ?_ h5))
    rw [h2]
    gcongr
  have hβ' : -(|β| * √(2 * M) * b * √(energy B w)) ≤ β * ((ℓ - ℓ₀ • 1) ⬝ᵥ (B *ᵥ w)) := by
    have h1 := sq_dotProduct_mulVec_le hB hi hM0 (ℓ - ℓ₀ • 1) w (hb.voltage _ b hb0 hℓlip)
    have h2 : |(ℓ - ℓ₀ • 1) ⬝ᵥ (B *ᵥ w)| ≤ √(2 * M) * b * √(energy B w) := by
      refine abs_le_of_sq_le_sq (h1.trans_eq ?_) (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hE0]
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg β)
    rw [← abs_mul] at h3
    have h4 := (abs_le.1 h3).1
    linarith [h4]
  have hK' : (c * d + 4) * M ^ 2 * b * √U * energy B w = (K + 2) * P := by rw [hP, hK]; ring
  rw [hsplit, hK']
  linarith [hS, hC, hβ', hcomm]

end HDHC.K7
