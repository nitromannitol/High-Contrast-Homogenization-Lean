module

public import HDHC.Proofs.Network.ClassCellBounds.Bounds
public import HDHC.Statements.Network.ClassCellBounds

/-!
# Products and commutators in the class

Target `ClassCellBounds.Stmt`. The constant is `c = 400 d`.

The bounds for `Λ / √U` are those of `ClassCellBounds/Bounds.lean` with `l = √U`, after a constant
is subtracted from the multiplier. The bounds for the transpose follow from them.
-/

@[expose] public section

open Matrix

namespace HDHC

namespace ClassN2

open PriceN2

variable {d n : ℕ} {l B : ℝ} {A : CellMap d n}

theorem hasCellBounds_of_isScaled (h : IsScaled l B A) :
    HasCellBounds (l ^ 2) (400 * d) (400 * d * B ^ 2) A := by
  have hl : 0 < l := zero_lt_one.trans_le h.one_le_scale
  have hB : 0 < B := zero_lt_one.trans_le h.one_le_const
  have hB1 := h.one_le_const
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast h.dim
  have hB2 : B ≤ B ^ 2 := le_self_pow₀ hB1 two_ne_zero
  have t₀ : Terminal d n := ⟨⟨0, h.dim⟩, true, fun _ => ⟨0, by positivity⟩⟩
  have hshift : ∀ (ℓ : Terminal d n → ℝ) (b c : ℝ),
      HasLipBound ℓ b → HasLipBound (ℓ - c • 1) b := by
    intro ℓ b c hℓ x y
    simpa using hℓ x y
  have hzero : ∀ ℓ : Terminal d n → ℝ, (ℓ - ℓ t₀ • 1) t₀ = 0 := fun ℓ => by simp
  refine ⟨fun v => ?_, fun ℓ b hb hℓ => ?_, fun ℓ v b s hb hℓ hs => ?_,
    fun ℓ v w b hb hℓ => ?_⟩
  · have h1 := h.regular.mean v
    rw [energy_smul] at h1
    refine h1.trans ?_
    have h2 : B ≤ 400 * d * B ^ 2 :=
      hB2.trans (le_mul_of_one_le_left (sq_nonneg B) (by linarith))
    have h3 := mul_le_mul_of_nonneg_right h2
      (mul_nonneg (sq_nonneg l) (h.isNetwork.energy_nonneg v))
    linear_combination h3
  · have h1 := price_lip_le h hb (hshift ℓ b (ℓ t₀) hℓ) (hzero ℓ)
    have h2 : price A (ℓ - ℓ t₀ • 1) 0 = price A ℓ 0 := by
      rw [← price_add_const h.isNetwork ℓ 0 (-ℓ t₀)]
      congr 1
      funext x
      simp [sub_eq_add_neg]
    rw [h2] at h1
    refine h1.trans ?_
    have h3 : (0 : ℝ) ≤ d * B ^ 2 * b ^ 2 := by positivity
    linear_combination 80 * h3
  · set ℓ' := ℓ - ℓ t₀ • 1 with hℓ'
    have h1 := energy_lip_mul_le h hb (hshift ℓ b (ℓ t₀) hℓ) (hzero ℓ) v
    rw [← hℓ'] at h1
    have hsplit : ℓ * v = ℓ' * v + ℓ t₀ • v := by
      rw [hℓ', sub_mul, smul_mul_assoc, one_mul, sub_add_cancel]
    have h2 : energy A (ℓ * v) ≤ 2 * energy A (ℓ' * v) + 2 * energy A (ℓ t₀ • v) := by
      have h3 := h.isNetwork.energy_nonneg (ℓ' * v - ℓ t₀ • v)
      rw [energy_sub] at h3
      rw [hsplit, energy_add]
      linarith
    have h4 : energy A (ℓ t₀ • v) ≤ s ^ 2 * energy A v := by
      rw [energy_smul_vec]
      refine mul_le_mul_of_nonneg_right ?_ (h.isNetwork.energy_nonneg v)
      have := pow_le_pow_left₀ (abs_nonneg _) (hs t₀) 2
      rwa [sq_abs] at this
    have h5 : (0 : ℝ) ≤ d * B ^ 2 * b ^ 2 * (l ^ 2 * energy A v + areaNormSq v) := by
      have := h.isNetwork.energy_nonneg v
      have := areaNormSq_nonneg v
      positivity
    have h6 : (0 : ℝ) ≤ (400 * d - 2) * (s ^ 2 * energy A v) :=
      mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (h.isNetwork.energy_nonneg v))
    linear_combination h2 + 2 * h1 + 2 * h4 + 238 * h5 + h6
  · have h1 := abs_comm_lip_le h hb (hshift ℓ b (ℓ t₀) hℓ) (hzero ℓ) v w
    rw [commutator_sub_const] at h1
    have hEv := h.isNetwork.energy_nonneg v
    have hEw := h.isNetwork.energy_nonneg w
    have h2 : √(l ^ 2 * energy A v * energy A w) = l * (√(energy A v) * √(energy A w)) := by
      rw [Real.sqrt_mul (mul_nonneg (sq_nonneg l) hEv), Real.sqrt_mul (sq_nonneg l),
        Real.sqrt_sq hl.le, mul_assoc]
    rw [h2]
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hb)
      (by positivity))
    have h3 : √(d : ℝ) ≤ d := by
      rw [Real.sqrt_le_left (by positivity)]
      exact le_self_pow₀ hdr two_ne_zero
    have h4 := mul_le_mul h3 hB2 hB.le (by positivity : (0 : ℝ) ≤ d)
    have h5 : (0 : ℝ) ≤ d * B ^ 2 := by positivity
    linear_combination 42 * h4 + 358 * h5

theorem hasCellBounds_transpose {U c M : ℝ} (h : HasCellBounds U c M A) :
    HasCellBounds U c M Aᵀ := by
  refine ⟨fun v => ?_, fun ℓ b hb hℓ => ?_, fun ℓ v b s hb hℓ hs => ?_,
    fun ℓ v w b hb hℓ => ?_⟩
  · rw [energy_transpose]
    exact h.mean v
  · rw [price_transpose, neg_zero]
    exact h.voltage ℓ b hb hℓ
  · rw [energy_transpose, energy_transpose]
    exact h.product ℓ v b s hb hℓ hs
  · have h1 : commutator Aᵀ ℓ v ⬝ᵥ w = -(commutator A ℓ w ⬝ᵥ v) := by
      rw [commutator_dot, commutator_dot, pairing_transpose, pairing_transpose, neg_sub]
    rw [h1, abs_neg, energy_transpose, energy_transpose]
    refine (h.comm ℓ w v b hb hℓ).trans_eq ?_
    rw [mul_right_comm U (energy A w)]
    ring

end ClassN2

open ClassN2 in
theorem ClassCellBounds.proof : ClassCellBounds.Stmt := by
  intro d hd
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨400 * d, by linarith, fun n U B hU hB Λ hΛ => ?_⟩
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hl : 0 < √U := Real.sqrt_pos.2 hU0
  have hnet := InClass.isNetwork hl hΛ
  have hirr := InClass.isIrreducible hΛ
  set A := (√U)⁻¹ • Λ with hA
  have hsq : √U ^ 2 = U := Real.sq_sqrt hU0.le
  have hP : √U ^ 2 • A = √U • Λ := by
    rw [hA, smul_smul, sq, mul_assoc, mul_inv_cancel₀ hl.ne', mul_one]
  have h : IsScaled (√U) B A :=
    { dim := hd
      one_le_scale := Real.one_le_sqrt.2 hU
      one_le_const := hB
      regular := by rw [hP]; exact hΛ
      isNetwork := hnet.smul (inv_nonneg.2 hl.le)
      isIrreducible := fun f hf => hirr f <| by
        rw [hA, energy_smul] at hf
        exact (mul_eq_zero.1 hf).resolve_left (inv_ne_zero hl.ne') }
  have h1 := hasCellBounds_of_isScaled h
  rw [hsq] at h1
  refine ⟨hnet, hirr, h1, ?_⟩
  have h2 : (√U)⁻¹ • Λᵀ = Aᵀ := by rw [hA, transpose_smul]
  rw [h2]
  exact hasCellBounds_transpose h1

end HDHC
