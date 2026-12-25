module

public import HDHC.Proofs.Walk.TransferBounds

/-!
# The masses under the transfer across the gaps

Helpers for node E44. The two masses agree on the cells outside `O`, and the interpolation is
bounded by the local mass norm.
-/

public section

namespace HDHC.ExtG

variable {d n : ℕ}

/-- One term: `m₁ (𝒯u)² ≤ 2 m₂ u² + 2 m₁ M` if `P² ≤ M` and either `χ = 1` or `m₁ = m₂`. -/
private theorem mul_sq_le {m₁ m₂ χ u P M : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hχ0 : 0 ≤ χ)
    (hχ1 : χ ≤ 1) (hP : P ^ 2 ≤ M) (h : χ = 1 ∨ m₁ = m₂) :
    m₁ * ((1 - χ) * u + χ * P) ^ 2 ≤ 2 * (m₂ * u ^ 2) + 2 * (m₁ * M) := by
  have hM : m₁ * P ^ 2 ≤ m₁ * M := mul_le_mul_of_nonneg_left hP h₁
  have hP0 : 0 ≤ m₁ * P ^ 2 := mul_nonneg h₁ (sq_nonneg P)
  have hu0 : 0 ≤ m₂ * u ^ 2 := mul_nonneg h₂ (sq_nonneg u)
  rcases h with rfl | rfl
  · rw [sub_self, zero_mul, zero_add, one_mul]
    linarith only [hM, hP0, hu0]
  · have k1 : ((1 - χ) * u + χ * P) ^ 2 ≤ 2 * ((1 - χ) * u) ^ 2 + 2 * (χ * P) ^ 2 := by
      linarith only [sq_nonneg ((1 - χ) * u - χ * P)]
    have k2 : ((1 - χ) * u) ^ 2 ≤ u ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg u)
        (pow_le_one₀ (by linarith only [hχ1]) (by linarith only [hχ0]))
    have k3 : (χ * P) ^ 2 ≤ P ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg P) (pow_le_one₀ hχ0 hχ1)
    have k4 := mul_le_mul_of_nonneg_left
      (k1.trans (add_le_add (mul_le_mul_of_nonneg_left k2 zero_le_two)
        (mul_le_mul_of_nonneg_left k3 zero_le_two))) h₁
    linarith only [k4, hM]

/-- **The mass norm of the transferred voltage** on the faces of one cell. -/
theorem faceSum_transfer_sq_le (hd : 1 ≤ d) {O : Set (Fin d → ℤ)} {m₁ m₂ : Contact d n → ℝ}
    {z : Fin d → ℤ} (h₁ : ∀ x, contactArea d n ≤ m₁ x) (h₂ : ∀ x, contactArea d n ≤ m₂ x)
    (hm : z ∉ O → ∀ s, m₁ (z, s) = m₂ (z, s)) {N : ℝ} (hN₁ : faceSum z m₁ ≤ N)
    (u : Contact d n → ℝ) :
    faceSum z (fun x => m₁ x * transfer O u x ^ 2) ≤
      2 * (1 + N) * ∑ z' ∈ latticeBox 2 z, faceSum z' fun x => m₂ x * u x ^ 2 := by
  have p₁ : ∀ x, 0 ≤ m₁ x := fun x => (contactArea_pos d n).le.trans (h₁ x)
  have p₂ : ∀ x, 0 ≤ m₂ x := fun x => (contactArea_pos d n).le.trans (h₂ x)
  set M := ∑ z' ∈ latticeBox 2 z, faceSum z' fun x => m₂ x * u x ^ 2 with hM
  have hf0 : ∀ z', 0 ≤ faceSum z' fun x => m₂ x * u x ^ 2 := fun z' =>
    Finset.sum_nonneg fun s _ => mul_nonneg (p₂ _) (sq_nonneg _)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun z' _ => hf0 z'
  have hz : faceSum z (fun x => m₂ x * u x ^ 2) ≤ M :=
    Finset.single_le_sum (f := fun z' => faceSum z' fun x => m₂ x * u x ^ 2)
      (fun z' _ => hf0 z') (Interp.self_mem_latticeBox 2 z)
  have key : faceSum z (fun x => m₁ x * transfer O u x ^ 2) ≤
      2 * faceSum z (fun x => m₂ x * u x ^ 2) + 2 * (faceSum z m₁ * M) := by
    rw [faceSum, faceSum, faceSum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have hχ := Interp.cellCutoff_mem O (Contact.point (z, s))
    refine mul_sq_le (p₁ _) (p₂ _) hχ.1 hχ.2 ?_ ?_
    · have h := Interp.abs_interp_le_massNorm hd h₂ (v := u) (Transfer.face_point z s)
      rw [← hM] at h
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (Real.sq_sqrt hM0)
    · by_cases hO : z ∈ O
      · exact Or.inl (Interp.cellCutoff_eq_one (Transfer.face_point z s) hO)
      · exact Or.inr (hm hO s)
  have hNM := mul_le_mul_of_nonneg_right hN₁ hM0
  linarith only [key, hz, hNM]

end HDHC.ExtG
