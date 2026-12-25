module

public import HDHC.Proofs.Three.EllipsoidChange.Sample
public import HDHC.Proofs.Walk.TransferBounds.Cell
public import HDHC.Proofs.Walk.ChangeEstimate.Terms
public import HDHC.Defs.Network.CellFacts
public import HDHC.Defs.Walk.Companion

/-!
# The bounds at one cell for the transfer of two voltages

Helpers for `TransferPair.Stmt`: Theorem `th:ac17`, step 6 (A)-(D) and step 7 (the energy).
Everything is for the terminals of one cell, after the identity (th:onecell). Either `χ = 1` at the
center and the multiplier `ℓ` vanishes, or the two maps agree.
-/

@[expose] public section

open Matrix

namespace HDHC.H12

variable {d n : ℕ}

theorem energy_add_four {A : CellMap d n} (hA : IsNetwork A) (a b c e : Terminal d n → ℝ) :
    energy A (a + b + c + e) ≤ 4 * (energy A a + energy A b + energy A c + energy A e) := by
  have h1 := Change.energy_add_le hA (a + b) (c + e)
  have h2 := Change.energy_add_le hA a b
  have h3 := Change.energy_add_le hA c e
  rw [← add_assoc] at h1
  linarith

theorem energy_add_const {A : CellMap d n} (hA : IsNetwork A) (f : Terminal d n → ℝ) (κ : ℝ) :
    energy A (fun a => f a + κ) = energy A f := by
  have h := Transfer.energy_sub_const hA f (-κ)
  simpa only [sub_neg_eq_add] using h

/-- The energy of the transferred voltage in one cell. -/
theorem energy_cell_le {U c₁ M η b : ℝ} {A₁ A₂ : CellMap d n} (hA : IsNetwork A₁)
    (hI : IsIrreducible A₁) (hb : HasCellBounds U c₁ M A₁) (hA₂ : IsNetwork A₂) (hc₁ : 0 ≤ c₁)
    (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hbU : b ^ 2 * U = η ^ 2) {χz κ ρ Q : ℝ}
    (hχ0 : 0 ≤ χz) (hχ1 : χz ≤ 1) {ℓ V F r : Terminal d n → ℝ} (hℓ : HasLipBound ℓ b)
    (hℓ1 : ∀ x, |ℓ x| ≤ 1) (hcase : (χz = 1 ∧ ℓ = 0) ∨ A₁ = A₂) (hF : energy A₁ F ≤ Q)
    (hρ : 0 ≤ ρ) (hr : HasLipBound r ρ) :
    energy A₁ (fun a => (1 - χz) * V a + ℓ a * (V a - areaMean V) + F a + r a + κ) ≤
      4 * (energy A₂ V + (c₁ + M * (1 + M) * η ^ 2) * energy A₂ V + Q + M * ρ ^ 2) := by
  have e : (fun a => (1 - χz) * V a + ℓ a * (V a - areaMean V) + F a + r a + κ) =
      fun a => ((1 - χz) • V + ℓ * (fun x => V x - areaMean V) + F + r) a + κ := rfl
  rw [e, energy_add_const hA]
  refine (energy_add_four hA _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have E0 : 0 ≤ energy A₂ V := hA₂.energy_nonneg V
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  refine add_le_add (add_le_add (add_le_add ?_ ?_) hF) ?_
  · have h1 : energy A₁ ((1 - χz) • V) = (1 - χz) ^ 2 * energy A₁ V := by
      simp only [energy, pairing_eq_dotProduct, mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]
      ring
    rw [h1]
    rcases hcase with ⟨h, -⟩ | rfl
    · rw [h]; simpa using E0
    · exact mul_le_of_le_one_left E0 (pow_le_one₀ (by linarith) (by linarith))
  · have hC0 : 0 ≤ (c₁ + M * (1 + M) * η ^ 2) * energy A₂ V :=
      mul_nonneg (add_nonneg hc₁ (mul_nonneg (mul_nonneg hM0 (by linarith)) (sq_nonneg _))) E0
    rcases hcase with ⟨-, h⟩ | rfl
    · rw [h, zero_mul]
      have h0 : energy A₁ (0 : Terminal d n → ℝ) = 0 := by
        simp [energy, pairing_eq_dotProduct]
      rw [h0]; exact hC0
    · have h1 := hb.product ℓ (fun x => V x - areaMean V) b 1 hb0 hℓ hℓ1
      rw [Transfer.energy_sub_const hA] at h1
      have h2 : areaNormSq (fun x => V x - areaMean V) ≤ M * U * energy A₁ V := hb.mean V
      refine h1.trans ?_
      have h3 : M * b ^ 2 * (U * energy A₁ V + areaNormSq fun x => V x - areaMean V) ≤
          M * b ^ 2 * (U * energy A₁ V + M * U * energy A₁ V) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM0 (sq_nonneg _))
      have h4 : M * b ^ 2 * (U * energy A₁ V + M * U * energy A₁ V) =
          M * (1 + M) * η ^ 2 * energy A₁ V := by rw [← hbU]; ring
      rw [one_pow, mul_one, add_mul]
      linarith
  · exact (Change.energy_le_price hA hI r).trans (hb.voltage r ρ hρ hr)

/-- The terms (A), (B), (C) of the cross term in one cell. -/
theorem abs_cross_cell_le {U c₁ M η b : ℝ} {A₁ A₂ : CellMap d n} (hA₁ : IsNetwork A₁)
    (hI₁ : IsIrreducible A₁) (hb₁ : HasCellBounds U c₁ M A₁) (hA₂ : IsNetwork A₂)
    (hI₂ : IsIrreducible A₂) (hb₂ : HasCellBounds U c₁ M A₂) (hM : 1 ≤ M) (hU : 0 ≤ U)
    (hb0 : 0 ≤ b) (hη : 0 ≤ η) (hbU : b * √U = η) {χz κu κw ρu ρw : ℝ}
    {ℓ V W Fu Fw ru rw' : Terminal d n → ℝ} (hℓ : HasLipBound ℓ b)
    (hcase : (χz = 1 ∧ ℓ = 0) ∨ A₁ = A₂) (hρu : 0 ≤ ρu) (hρw : 0 ≤ ρw)
    (hru : HasLipBound ru ρu) (hrw : HasLipBound rw' ρw) :
    |((A₁ *ᵥ fun a => (1 - χz) * V a + ℓ a * (V a - areaMean V) + Fu a + ru a + κu) ⬝ᵥ W -
        (A₂ *ᵥ V) ⬝ᵥ fun a => (1 - χz) * W a + ℓ a * (W a - areaMean W) + Fw a + rw' a + κw) -
      ((A₁ *ᵥ Fu) ⬝ᵥ W - (A₂ *ᵥ V) ⬝ᵥ Fw)| ≤
      3 * M ^ 2 * η * √(energy A₂ V * energy A₁ W) +
        ρu * √(2 * M * energy A₁ W) + ρw * √(2 * M * energy A₂ V) := by
  have E2 : 0 ≤ energy A₂ V := hA₂.energy_nonneg V
  have E1 : 0 ≤ energy A₁ W := hA₁.energy_nonneg W
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  set u' := fun x => V x - areaMean V with hu'
  set w' := fun x => W x - areaMean W with hw'
  -- (C)
  have hC : ∀ (A : CellMap d n) (hA : IsNetwork A), HasCellBounds U c₁ M A →
      ∀ (r : Terminal d n → ℝ) (ρ E : ℝ), 0 ≤ ρ → HasLipBound r ρ → price A r 0 ≤ M * ρ ^ 2 ∧
        √((M * ρ ^ 2) * (2 * E)) = ρ * √(2 * M * E) := by
    intro A _ hb r ρ E hρ hr
    refine ⟨hb.voltage r ρ hρ hr, ?_⟩
    rw [show M * ρ ^ 2 * (2 * E) = ρ ^ 2 * (2 * M * E) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hρ]
  have c1 : |(A₁ *ᵥ ru) ⬝ᵥ W| ≤ ρu * √(2 * M * energy A₁ W) := by
    obtain ⟨p, q⟩ := hC A₁ hA₁ hb₁ ru ρu (energy A₁ W) hρu hru
    exact (Transfer.abs_mulVec_left_le hA₁ hI₁ ru W p).trans q.le
  have c2 : |(A₂ *ᵥ V) ⬝ᵥ rw'| ≤ ρw * √(2 * M * energy A₂ V) := by
    obtain ⟨p, q⟩ := hC A₂ hA₂ hb₂ rw' ρw (energy A₂ V) hρw hrw
    exact (Transfer.abs_mulVec_right_le hA₂ hI₂ rw' V p).trans q.le
  -- the identity
  set B := (1 - χz) * ((A₁ *ᵥ V) ⬝ᵥ W - (A₂ *ᵥ V) ⬝ᵥ W) +
    ((A₁ *ᵥ (ℓ * u')) ⬝ᵥ W - (A₂ *ᵥ V) ⬝ᵥ (ℓ * w')) with hB
  have hid : ((A₁ *ᵥ fun a => (1 - χz) * V a + ℓ a * (V a - areaMean V) + Fu a + ru a + κu) ⬝ᵥ W -
        (A₂ *ᵥ V) ⬝ᵥ fun a => (1 - χz) * W a + ℓ a * (W a - areaMean W) + Fw a + rw' a + κw) -
      ((A₁ *ᵥ Fu) ⬝ᵥ W - (A₂ *ᵥ V) ⬝ᵥ Fw) =
      B + (A₁ *ᵥ ru) ⬝ᵥ W - (A₂ *ᵥ V) ⬝ᵥ rw' := by
    have e1 : (fun a => (1 - χz) * V a + ℓ a * (V a - areaMean V) + Fu a + ru a + κu) =
        fun a => ((1 - χz) • V + ℓ * u' + Fu + ru) a - (-κu) := by
      funext a
      simp only [hu', Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, sub_neg_eq_add]
    have e2 : (fun a => (1 - χz) * W a + ℓ a * (W a - areaMean W) + Fw a + rw' a + κw) =
        fun a => ((1 - χz) • W + ℓ * w' + Fw + rw') a - (-κw) := by
      funext a
      simp only [hw', Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, sub_neg_eq_add]
    rw [e1, e2, Transfer.mulVec_sub_const hA₁, Transfer.mulVec_dot_sub_const hA₂, hB]
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  -- (A), (B)
  have hBb : |B| ≤ 3 * M ^ 2 * η * √(energy A₂ V * energy A₁ W) := by
    have h0 : 0 ≤ 3 * M ^ 2 * η * √(energy A₂ V * energy A₁ W) :=
      mul_nonneg (mul_nonneg (by positivity) hη) (Real.sqrt_nonneg _)
    rcases hcase with ⟨h1, h2⟩ | h
    · have : B = 0 := by rw [hB, h1, h2]; simp
      rw [this, abs_zero]; exact h0
    · subst h
      have e : B = commutator A₁ ℓ u' ⬝ᵥ w' := by
        have c1 : (A₁ *ᵥ (ℓ * u')) ⬝ᵥ W = (A₁ *ᵥ (ℓ * u')) ⬝ᵥ w' :=
          (Transfer.mulVec_dot_sub_const hA₁ _ _ _).symm
        have c2 : (A₁ *ᵥ V) ⬝ᵥ (ℓ * w') = (ℓ * (A₁ *ᵥ u')) ⬝ᵥ w' := by
          rw [hu', Transfer.mulVec_sub_const hA₁]
          exact Finset.sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
        rw [hB, sub_self, mul_zero, zero_add, commutator, sub_dotProduct, c1, c2]
      rw [e]
      refine (hb₁.comm ℓ u' w' b hb0 hℓ).trans ?_
      have eu : energy A₁ u' = energy A₁ V := Transfer.energy_sub_const hA₁ V _
      have ew : energy A₁ w' = energy A₁ W := Transfer.energy_sub_const hA₁ W _
      rw [eu, ew]
      set X := √(energy A₁ V * energy A₁ W) with hX
      have hX0 : 0 ≤ X := Real.sqrt_nonneg _
      have hsM : √M ≤ M := (Real.sqrt_le_left hM0).2 (le_self_pow₀ hM two_ne_zero)
      have t1 : √(U * energy A₁ V * energy A₁ W) = √U * X := by
        rw [mul_assoc, Real.sqrt_mul hU]
      have t2 : √(areaNormSq u') * √(energy A₁ W) ≤ M * (√U * X) := by
        have h : √(areaNormSq u') ≤ √M * √U * √(energy A₁ V) := by
          rw [← Real.sqrt_mul hM0, ← Real.sqrt_mul (mul_nonneg hM0 hU)]
          exact Real.sqrt_le_sqrt (hb₁.mean V)
        refine (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans ?_
        rw [hX, Real.sqrt_mul E2]
        rw [show √M * √U * √(energy A₁ V) * √(energy A₁ W) =
          √M * (√U * (√(energy A₁ V) * √(energy A₁ W))) by ring]
        exact mul_le_mul_of_nonneg_right hsM (by positivity)
      have t3 : √(areaNormSq w') * √(energy A₁ V) ≤ M * (√U * X) := by
        have h : √(areaNormSq w') ≤ √M * √U * √(energy A₁ W) := by
          rw [← Real.sqrt_mul hM0, ← Real.sqrt_mul (mul_nonneg hM0 hU)]
          exact Real.sqrt_le_sqrt (hb₁.mean W)
        refine (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans ?_
        rw [hX, Real.sqrt_mul E2]
        rw [show √M * √U * √(energy A₁ W) * √(energy A₁ V) =
          √M * (√U * (√(energy A₁ V) * √(energy A₁ W))) by ring]
        exact mul_le_mul_of_nonneg_right hsM (by positivity)
      have t4 : √U * X ≤ M * (√U * X) := le_mul_of_one_le_left (by positivity) hM
      rw [t1]
      calc M * b * (√U * X + √(areaNormSq u') * √(energy A₁ W) +
            √(areaNormSq w') * √(energy A₁ V))
          ≤ M * b * (3 * (M * (√U * X))) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM0 hb0)
        _ = 3 * M ^ 2 * η * X := by rw [← hbU]; ring
  rw [hid]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hBb c1)) c2)

/-- The term (D) in one cell, before the two dual bounds. -/
theorem affine_cell_eq (U : ℝ) (A₁ A₂ : CellMap d n) (V W Fu Fw fu fw h h' : Terminal d n → ℝ) :
    (A₁ *ᵥ Fu) ⬝ᵥ W - (A₂ *ᵥ V) ⬝ᵥ Fw =
      ((A₁ᵀ *ᵥ W) ⬝ᵥ Fu + (√U)⁻¹ * ((-fu + h) ⬝ᵥ W)) -
        ((A₂ *ᵥ V) ⬝ᵥ Fw + (√U)⁻¹ * ((fw + h') ⬝ᵥ V)) +
        (√U)⁻¹ * (fu ⬝ᵥ W + fw ⬝ᵥ V) - (√U)⁻¹ * (h ⬝ᵥ W) + (√U)⁻¹ * (h' ⬝ᵥ V) := by
  have e : (A₁ᵀ *ᵥ W) ⬝ᵥ Fu = (A₁ *ᵥ Fu) ⬝ᵥ W := by
    rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
  rw [e]
  simp only [add_dotProduct, neg_dotProduct]
  ring

end HDHC.H12
