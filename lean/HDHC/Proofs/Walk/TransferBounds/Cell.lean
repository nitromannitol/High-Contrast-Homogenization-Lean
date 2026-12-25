module

public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Proofs.Network.PriceValues
public import HDHC.Defs.Walk.Observation
public import HDHC.Defs.Network.Facts

/-!
# The transfer bound on one cell

Helpers for node (6.9): the pairing of `𝖠ℓ` with a voltage, (`w:ellv`), and the estimate of
`⟨𝖠₁((1-χ)u + χP), v⟩ - ⟨𝖠₂u, (1-χ)v + χQ⟩` on the terminals of one cell.
-/

public section

open Matrix

namespace HDHC.Transfer

variable {d n : ℕ}

section Network

variable {X : Type*} [Fintype X] {Λ : Matrix X X ℝ}

theorem mulVec_sub_const (hΛ : IsNetwork Λ) (f : X → ℝ) (b : ℝ) :
    Λ *ᵥ (fun x => f x - b) = Λ *ᵥ f := by
  funext x
  simp only [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hΛ.row_sum,
    zero_mul, sub_zero]

theorem isZeroTotal_mulVec (hΛ : IsNetwork Λ) (f : X → ℝ) : IsZeroTotal (Λ *ᵥ f) := by
  unfold IsZeroTotal mulVec dotProduct
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hΛ.col_sum, zero_mul, Finset.sum_const_zero]

theorem mulVec_dot_sub_const (hΛ : IsNetwork Λ) (f g : X → ℝ) (b : ℝ) :
    (Λ *ᵥ f) ⬝ᵥ (fun x => g x - b) = (Λ *ᵥ f) ⬝ᵥ g := by
  have h : ∑ x, (Λ *ᵥ f) x = 0 := isZeroTotal_mulVec hΛ f
  simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h, zero_mul, sub_zero]

theorem energy_sub_const (hΛ : IsNetwork Λ) (f : X → ℝ) (b : ℝ) :
    energy Λ (fun x => f x - b) = energy Λ f := by
  simp only [energy, pairing_eq_dotProduct]
  rw [mulVec_sub_const hΛ, dotProduct_comm, mulVec_dot_sub_const hΛ, dotProduct_comm]

end Network

section Price

variable {X : Type} [Fintype X] {Λ : Matrix X X ℝ}

private theorem sq_dot_le (hn : IsNetwork Λ) (hi : IsIrreducible Λ) (ℓ v k : X → ℝ)
    (hk : IsZeroTotal k) (hp : price Λ v k = 2 * energy Λ v) :
    (ℓ ⬝ᵥ k) ^ 2 ≤ price Λ ℓ 0 * (2 * energy Λ v) := by
  have h0 : IsZeroTotal (0 : X → ℝ) := by simp [IsZeroTotal]
  have h := (PriceDuality.proof X Λ hn hi ℓ 0 h0).2.2.2 v k hk
  simpa only [pairPairing, zero_dotProduct, add_zero, hp] using h

/-- `|⟨𝖠ℓ, v⟩| ≤ (𝒬_𝖠(ℓ, 0) · 2 E(v))^{1/2}`. -/
theorem abs_mulVec_left_le (hn : IsNetwork Λ) (hi : IsIrreducible Λ) (ℓ v : X → ℝ) {P : ℝ}
    (hP : price Λ ℓ 0 ≤ P) : |(Λ *ᵥ ℓ) ⬝ᵥ v| ≤ √(P * (2 * energy Λ v)) := by
  refine Real.abs_le_sqrt ?_
  have hk : IsZeroTotal (-(Λᵀ *ᵥ v)) := by
    have h := isZeroTotal_mulVec hn.transpose v
    simpa [IsZeroTotal] using h
  have h := sq_dot_le hn hi ℓ v _ hk ((PriceValues.proof X Λ hn hi).1 v).2.1
  have e : ℓ ⬝ᵥ (-(Λᵀ *ᵥ v)) = -((Λ *ᵥ ℓ) ⬝ᵥ v) := by
    rw [dotProduct_neg, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
  rw [e, neg_sq] at h
  exact h.trans (mul_le_mul_of_nonneg_right hP
    (mul_nonneg zero_le_two (hn.energy_nonneg v)))

/-- `|⟨𝖠v, ℓ⟩| ≤ (𝒬_𝖠(ℓ, 0) · 2 E(v))^{1/2}`. -/
theorem abs_mulVec_right_le (hn : IsNetwork Λ) (hi : IsIrreducible Λ) (ℓ v : X → ℝ) {P : ℝ}
    (hP : price Λ ℓ 0 ≤ P) : |(Λ *ᵥ v) ⬝ᵥ ℓ| ≤ √(P * (2 * energy Λ v)) := by
  refine Real.abs_le_sqrt ?_
  have h := sq_dot_le hn hi ℓ v _ (isZeroTotal_mulVec hn v) ((PriceValues.proof X Λ hn hi).1 v).1
  rw [dotProduct_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right hP
    (mul_nonneg zero_le_two (hn.energy_nonneg v)))

end Price

/-- A cutoff times a function with `|p|`, `[p] ≤ e`. -/
theorem hasLipBound_mul {χ p : Terminal d n → ℝ} {b e : ℝ} (hχ1 : ∀ x, |χ x| ≤ 1)
    (hχ : HasLipBound χ b) (hp1 : ∀ x, |p x| ≤ e) (hp : HasLipBound p e) :
    HasLipBound (fun x => χ x * p x) ((1 + b) * e) := by
  intro x y
  have he : 0 ≤ e := (abs_nonneg _).trans (hp1 x)
  have h1 : χ x * p x - χ y * p y = χ x * (p x - p y) + (χ x - χ y) * p y := by ring
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  have h2 : |χ x * (p x - p y)| ≤ e * eucDist x.point y.point := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ1 x)).trans (hp x y)
  have h3 : |(χ x - χ y) * p y| ≤ b * eucDist x.point y.point * e := by
    rw [abs_mul]
    exact mul_le_mul (hχ x y) (hp1 y) (abs_nonneg _) ((abs_nonneg _).trans (hχ x y))
  exact (add_le_add h2 h3).trans_eq (by ring)

/-- The estimate of `D_C` on the terminals of one cell. Either `χ = 1`, or the two maps agree. -/
theorem abs_transferCell_le {A₁ A₂ : CellMap d n} (h₁ : IsNetwork A₁) (i₁ : IsIrreducible A₁)
    (h₂ : IsNetwork A₂) (i₂ : IsIrreducible A₂) {χ u v P Q : Terminal d n → ℝ}
    {U N b₀ K bu bv S₁ S₂ : ℝ} (hU : 0 ≤ U) (hN : 1 ≤ N) (hb₀ : 0 ≤ b₀) (hK : 1 ≤ K)
    (hS₁ : energy A₁ v ≤ S₁) (hS₂ : energy A₂ u ≤ S₂)
    (hv1 : ∀ ℓ b, 0 ≤ b → HasLipBound ℓ b → price A₁ ℓ 0 ≤ N * b ^ 2)
    (hv2 : ∀ ℓ b, 0 ≤ b → HasLipBound ℓ b → price A₂ ℓ 0 ≤ N * b ^ 2)
    (hcomm : ∀ ℓ v w b, 0 ≤ b → HasLipBound ℓ b → |commutator A₁ ℓ v ⬝ᵥ w| ≤
      N * b * (√(U * energy A₁ v * energy A₁ w) +
        √(areaNormSq v) * √(energy A₁ w) + √(areaNormSq w) * √(energy A₁ v)))
    (hχ1 : ∀ x, |χ x| ≤ 1) (hχ : HasLipBound χ b₀)
    (hP1 : ∀ x, |P x - bu| ≤ K * √(U * S₂))
    (hP : HasLipBound P (K * √(U * S₂)))
    (hQ1 : ∀ x, |Q x - bv| ≤ K * √(U * S₁))
    (hQ : HasLipBound Q (K * √(U * S₁)))
    (hu : √(areaNormSq fun x => u x - bu) ≤ K * √(U * S₂))
    (hv : √(areaNormSq fun x => v x - bv) ≤ K * √(U * S₁))
    (hcase : (∀ x, χ x = 1) ∨ A₁ = A₂) :
    |(A₁ *ᵥ fun x => (1 - χ x) * u x + χ x * P x) ⬝ᵥ v -
        (A₂ *ᵥ u) ⬝ᵥ fun x => (1 - χ x) * v x + χ x * Q x| ≤
      (4 + 7 * b₀) * (N * K) * √(U * S₂ * S₁) := by
  have hE1 : 0 ≤ energy A₁ v := h₁.energy_nonneg v
  have hE2 : 0 ≤ energy A₂ u := h₂.energy_nonneg u
  have hS10 : 0 ≤ S₁ := hE1.trans hS₁
  have hS20 : 0 ≤ S₂ := hE2.trans hS₂
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  set X := √(U * S₂ * S₁) with hX
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hX2 : √(U * S₂) * √S₁ = X := (Real.sqrt_mul (mul_nonneg hU hS20) _).symm
  have hX1 : √(U * S₁) * √S₂ = X := by
    rw [← Real.sqrt_mul (mul_nonneg hU hS10), hX]; congr 1; ring
  have hsN : √(2 * N) ≤ 2 * N :=
    (Real.sqrt_le_left (by positivity)).2 (le_self_pow₀ (by linarith) two_ne_zero)
  -- the two terms with `χ𝒫`
  have key : ∀ (A : CellMap d n), (∀ ℓ b, 0 ≤ b → HasLipBound ℓ b → price A ℓ 0 ≤ N * b ^ 2) →
      ∀ (p : Terminal d n → ℝ) (bp e E S : ℝ), 0 ≤ e → E ≤ S → (∀ x, |p x - bp| ≤ e) →
        HasLipBound p e → √((N * ((1 + b₀) * e) ^ 2) * (2 * E)) ≤
          (1 + b₀) * (2 * N) * (e * √S) ∧ price A (fun x => χ x * (p x - bp)) 0 ≤
            N * ((1 + b₀) * e) ^ 2 := by
    intro A hA p bp e E S he hES hp1 hp
    constructor
    · have h1 : (N * ((1 + b₀) * e) ^ 2) * (2 * E) = ((1 + b₀) * e) ^ 2 * ((2 * N) * E) := by ring
      rw [h1, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg (by linarith) he), Real.sqrt_mul (by positivity)]
      calc (1 + b₀) * e * (√(2 * N) * √E) ≤ (1 + b₀) * e * ((2 * N) * √S) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsN (Real.sqrt_le_sqrt hES)
              (Real.sqrt_nonneg _) (by positivity)) (mul_nonneg (by linarith) he)
        _ = (1 + b₀) * (2 * N) * (e * √S) := by ring
    · refine hA _ _ (mul_nonneg (by linarith) he) (hasLipBound_mul hχ1 hχ hp1 fun x y => ?_)
      rw [sub_sub_sub_cancel_right]
      exact hp x y
  have hT1 : |(A₁ *ᵥ fun x => χ x * (P x - bu)) ⬝ᵥ v| ≤ (1 + b₀) * (2 * N) * (K * X) := by
    obtain ⟨k1, k2⟩ := key A₁ hv1 P bu _ _ _ (mul_nonneg hK0 (Real.sqrt_nonneg _)) hS₁ hP1 hP
    refine ((abs_mulVec_left_le h₁ i₁ _ v k2).trans k1).trans_eq ?_
    rw [mul_assoc K, hX2]
  have hT2 : |(A₂ *ᵥ u) ⬝ᵥ fun x => χ x * (Q x - bv)| ≤ (1 + b₀) * (2 * N) * (K * X) := by
    obtain ⟨k1, k2⟩ := key A₂ hv2 Q bv _ _ _ (mul_nonneg hK0 (Real.sqrt_nonneg _)) hS₂ hQ1 hQ
    refine ((abs_mulVec_right_le h₂ i₂ _ u k2).trans k1).trans_eq ?_
    rw [mul_assoc K, hX1]
  -- the remainder
  set R := (A₁ *ᵥ fun x => u x - χ x * (u x - bu)) ⬝ᵥ v -
    (A₂ *ᵥ u) ⬝ᵥ (fun x => v x - χ x * (v x - bv)) with hR
  have hsplit : (A₁ *ᵥ fun x => (1 - χ x) * u x + χ x * P x) ⬝ᵥ v -
        (A₂ *ᵥ u) ⬝ᵥ (fun x => (1 - χ x) * v x + χ x * Q x) =
      (A₁ *ᵥ fun x => χ x * (P x - bu)) ⬝ᵥ v -
        (A₂ *ᵥ u) ⬝ᵥ (fun x => χ x * (Q x - bv)) + R := by
    have e1 : (fun x => (1 - χ x) * u x + χ x * P x) =
        (fun x => χ x * (P x - bu)) + fun x => u x - χ x * (u x - bu) := by
      funext x; simp only [Pi.add_apply]; ring
    have e2 : (fun x => (1 - χ x) * v x + χ x * Q x) =
        (fun x => χ x * (Q x - bv)) + fun x => v x - χ x * (v x - bv) := by
      funext x; simp only [Pi.add_apply]; ring
    rw [e1, e2, mulVec_add, add_dotProduct, dotProduct_add, hR]; ring
  have hRb : |R| ≤ N * b₀ * (3 * K * X) := by
    rcases hcase with h1 | rfl
    · have e1 : (fun x => u x - χ x * (u x - bu)) = fun _ => bu := by
        funext x; rw [h1]; ring
      have e2 : (fun x => v x - χ x * (v x - bv)) = fun _ => bv := by
        funext x; rw [h1]; ring
      have z1 : (A₁ *ᵥ fun _ : Terminal d n => bu) = 0 := by
        funext x
        simp only [mulVec, dotProduct, ← Finset.sum_mul, h₁.row_sum, zero_mul, Pi.zero_apply]
      have z2 : (A₂ *ᵥ u) ⬝ᵥ (fun _ => bv) = 0 := by
        have h : ∑ x, (A₂ *ᵥ u) x = 0 := isZeroTotal_mulVec h₂ u
        simp only [dotProduct, ← Finset.sum_mul, h, zero_mul]
      rw [hR, e1, e2, z1, z2, zero_dotProduct, sub_zero, abs_zero]
      positivity
    · set u' := fun x => u x - bu with hu'
      set v' := fun x => v x - bv with hv'
      have hc : R = -(commutator A₁ χ u' ⬝ᵥ v') := by
        have c1 : commutator A₁ χ u' ⬝ᵥ v' =
            (A₁ *ᵥ (χ * u')) ⬝ᵥ v - (A₁ *ᵥ u) ⬝ᵥ (χ * v') := by
          rw [commutator, sub_dotProduct, hv', mulVec_dot_sub_const h₁, ← hv', hu',
            mulVec_sub_const h₁]
          congr 1
          exact Finset.sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
        have e1 : (fun x => u x - χ x * (u x - bu)) = u - χ * u' := rfl
        have e2 : (fun x => v x - χ x * (v x - bv)) = v - χ * v' := rfl
        rw [hR, e1, e2, c1, mulVec_sub, sub_dotProduct, dotProduct_sub]
        ring
      rw [hc, abs_neg]
      refine (hcomm χ u' v' b₀ hb₀ hχ).trans ?_
      have eu : energy A₁ u' = energy A₁ u := energy_sub_const h₁ u bu
      have ev : energy A₁ v' = energy A₁ v := energy_sub_const h₁ v bv
      rw [eu, ev]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hN0 hb₀)
      have t1 : √(U * energy A₁ u * energy A₁ v) ≤ K * X := by
        refine le_trans (Real.sqrt_le_sqrt ?_) (le_mul_of_one_le_left hX0 hK)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hS₂ hU) hS₁ hE1 (mul_nonneg hU hS20)
      have t2 : √(areaNormSq u') * √(energy A₁ v) ≤ K * X := by
        rw [← hX2, ← mul_assoc]
        exact mul_le_mul hu (Real.sqrt_le_sqrt hS₁) (Real.sqrt_nonneg _)
          (mul_nonneg hK0 (Real.sqrt_nonneg _))
      have t3 : √(areaNormSq v') * √(energy A₁ u) ≤ K * X := by
        rw [← hX1, ← mul_assoc]
        exact mul_le_mul hv (Real.sqrt_le_sqrt hS₂) (Real.sqrt_nonneg _)
          (mul_nonneg hK0 (Real.sqrt_nonneg _))
      linarith
  rw [hsplit]
  have h4 := abs_add_le ((A₁ *ᵥ fun x => χ x * (P x - bu)) ⬝ᵥ v -
    (A₂ *ᵥ u) ⬝ᵥ (fun x => χ x * (Q x - bv))) R
  have h5 := abs_sub ((A₁ *ᵥ fun x => χ x * (P x - bu)) ⬝ᵥ v)
    ((A₂ *ᵥ u) ⬝ᵥ (fun x => χ x * (Q x - bv)))
  have h6 : 0 ≤ N * K * X := mul_nonneg (mul_nonneg hN0 hK0) hX0
  have h7 : 0 ≤ b₀ * (N * K * X) := mul_nonneg hb₀ h6
  linarith

end HDHC.Transfer
