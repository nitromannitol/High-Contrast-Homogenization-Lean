import HDHCPlane.Proofs.Iteration.Mean.Samples

/-!
# The algebra of one column

Used in the proof of Lemma `l:orth`: with `s̄` symmetric and (D2), `|s̄^{-1/2} D e|² = |s̄^{-1/2}
w|² + |s̄^{1/2} v|² - 2 v · w` gives `|v|² + |w|² ≤ Λ² |w - s̄ v|² + 2 Λ v · w`.
-/

namespace HDHC.Plane.P11

section

variable {Λ a b d : ℝ}

/-- Cauchy-Schwarz: `|s x|² ≤ Λ x · s x`. -/
theorem normSq_mul_le (hΛ : 0 < Λ)
    (hge : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ Λ * (a * x ^ 2 + 2 * b * x * y + d * y ^ 2))
    (hle : ∀ x y : ℝ, a * x ^ 2 + 2 * b * x * y + d * y ^ 2 ≤ Λ * (x ^ 2 + y ^ 2))
    (x y : ℝ) : (a * x + b * y) ^ 2 + (b * x + d * y) ^ 2 ≤
      Λ * (a * x ^ 2 + 2 * b * x * y + d * y ^ 2) := by
  have hpos (x y : ℝ) : 0 ≤ a * x ^ 2 + 2 * b * x * y + d * y ^ 2 :=
    nonneg_of_mul_nonneg_right (le_trans (by positivity) (hge x y)) hΛ
  obtain ⟨X, hX⟩ : ∃ X, X = a * x + b * y := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = b * x + d * y := ⟨_, rfl⟩
  rw [← hX, ← hY]
  have hq (t : ℝ) : 0 ≤ (a * X ^ 2 + 2 * b * X * Y + d * Y ^ 2) * (t * t) +
      (2 * (X ^ 2 + Y ^ 2)) * t + (a * x ^ 2 + 2 * b * x * y + d * y ^ 2) := by
    have e : (a * X ^ 2 + 2 * b * X * Y + d * Y ^ 2) * (t * t) + (2 * (X ^ 2 + Y ^ 2)) * t +
        (a * x ^ 2 + 2 * b * x * y + d * y ^ 2) =
        a * (x + t * X) ^ 2 + 2 * b * (x + t * X) * (y + t * Y) + d * (y + t * Y) ^ 2 := by
      rw [hX, hY]; ring
    rw [e]
    exact hpos _ _
  have hdis := discrim_le_zero hq
  rw [discrim] at hdis
  have hN0 : 0 ≤ X ^ 2 + Y ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_right (hle X Y) (hpos x y)
  have h2 : (X ^ 2 + Y ^ 2) * (X ^ 2 + Y ^ 2) ≤
      (Λ * (a * x ^ 2 + 2 * b * x * y + d * y ^ 2)) * (X ^ 2 + Y ^ 2) := by linarith
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hΛ.le (hpos x y)
  · exact le_of_mul_le_mul_right h2 h0

/-- `x · s x ≤ Λ |s x|²`. -/
theorem form_le_normSq (hΛ : 0 < Λ)
    (hge : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ Λ * (a * x ^ 2 + 2 * b * x * y + d * y ^ 2))
    (x y : ℝ) : a * x ^ 2 + 2 * b * x * y + d * y ^ 2 ≤
      Λ * ((a * x + b * y) ^ 2 + (b * x + d * y) ^ 2) := by
  have hpos : 0 ≤ a * x ^ 2 + 2 * b * x * y + d * y ^ 2 :=
    nonneg_of_mul_nonneg_right (le_trans (by positivity) (hge x y)) hΛ
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = a * x ^ 2 + 2 * b * x * y + d * y ^ 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (a * x + b * y) ^ 2 + (b * x + d * y) ^ 2 := ⟨_, rfl⟩
  have hgexy := hge x y
  rw [← hQ] at hpos hgexy ⊢
  rw [← hN]
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hcs : Q * Q ≤ (x ^ 2 + y ^ 2) * N := by
    have e : (x ^ 2 + y ^ 2) * N - Q * Q =
        (x * (b * x + d * y) - y * (a * x + b * y)) ^ 2 := by
      rw [hN, hQ]; ring
    linarith [sq_nonneg (x * (b * x + d * y) - y * (a * x + b * y))]
  have h2 : Q * Q ≤ (Λ * N) * Q := by
    have := mul_le_mul_of_nonneg_right hgexy hN0
    linarith
  rcases hpos.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hΛ.le hN0
  · exact le_of_mul_le_mul_right h2 h0

theorem form_ineq (hΛ : 0 < Λ)
    (hge : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ Λ * (a * x ^ 2 + 2 * b * x * y + d * y ^ 2))
    (hle : ∀ x y : ℝ, a * x ^ 2 + 2 * b * x * y + d * y ^ 2 ≤ Λ * (x ^ 2 + y ^ 2))
    (v₀ v₁ w₀ w₁ : ℝ) : v₀ ^ 2 + v₁ ^ 2 + (w₀ ^ 2 + w₁ ^ 2) ≤
      Λ ^ 2 * ((w₀ - (a * v₀ + b * v₁)) ^ 2 + (w₁ - (b * v₀ + d * v₁)) ^ 2) +
        2 * Λ * (v₀ * w₀ + v₁ * w₁) := by
  have hdet : a * d - b * b ≠ 0 := by
    intro h0
    have h1 := hge b (-a)
    have e : a * b ^ 2 + 2 * b * b * -a + d * (-a) ^ 2 = a * (a * d - b * b) := by ring
    rw [e, h0, mul_zero, mul_zero] at h1
    have ha0 : a = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by linarith [sq_nonneg b, neg_sq a]) (sq_nonneg a))
    have h2 := hge 1 0
    rw [ha0] at h2
    norm_num at h2
  obtain ⟨u₀, u₁, e0, e1⟩ : ∃ u₀ u₁ : ℝ, w₀ = a * u₀ + b * u₁ ∧ w₁ = b * u₀ + d * u₁ := by
    refine ⟨(d * w₀ - b * w₁) / (a * d - b * b), (a * w₁ - b * w₀) / (a * d - b * b), ?_, ?_⟩
    · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, eq_div_iff hdet]
      ring
    · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, eq_div_iff hdet]
      ring
  have hv := hge v₀ v₁
  have hw := normSq_mul_le hΛ hge hle u₀ u₁
  have hlow := mul_le_mul_of_nonneg_left (form_le_normSq hΛ hge (u₀ - v₀) (u₁ - v₁)) hΛ.le
  have hsum : a * v₀ ^ 2 + 2 * b * v₀ * v₁ + d * v₁ ^ 2 +
      (a * u₀ ^ 2 + 2 * b * u₀ * u₁ + d * u₁ ^ 2) =
      (a * (u₀ - v₀) ^ 2 + 2 * b * (u₀ - v₀) * (u₁ - v₁) + d * (u₁ - v₁) ^ 2) +
        2 * (v₀ * w₀ + v₁ * w₁) := by
    rw [e0, e1]; ring
  have h4 := congrArg (Λ * ·) hsum
  have eδ0 : w₀ - (a * v₀ + b * v₁) = a * (u₀ - v₀) + b * (u₁ - v₁) := by rw [e0]; ring
  have eδ1 : w₁ - (b * v₀ + d * v₁) = b * (u₀ - v₀) + d * (u₁ - v₁) := by rw [e1]; ring
  rw [← e0, ← e1] at hw
  rw [eδ0, eδ1]
  linarith

end

/-- `|v|² + |w|² ≤ Λ² |w - s v|² + 2 Λ v · w` for `Λ⁻¹ ≤ s ≤ Λ` symmetric. -/
theorem normSq_add_le_of_isHomMatrix {Λ : ℝ} {s : Mat 2} (h : IsHomMatrix Λ s) (v w : Vec 2) :
    vecNormSq v + vecNormSq w ≤
      Λ ^ 2 * vecNormSq (w - matVecMul s v) + 2 * Λ * vecDot v w := by
  have hΛ : 0 < Λ := one_pos.trans_le h.one_le
  have h01 : s 1 0 = s 0 1 := by simpa using congrFun (congrFun h.isSymm 0) 1
  have hq (x y : ℝ) : vecDot ![x, y] (matVecMul s ![x, y]) =
      s 0 0 * x ^ 2 + 2 * s 0 1 * x * y + s 1 1 * y ^ 2 := by
    simp [vecDot, matVecMul, Fin.sum_univ_two, h01]
    ring
  have hn (u : Vec 2) : vecNormSq u = u 0 ^ 2 + u 1 ^ 2 := P7.vecNormSq_two u
  have hge (x y : ℝ) : x ^ 2 + y ^ 2 ≤
      Λ * (s 0 0 * x ^ 2 + 2 * s 0 1 * x * y + s 1 1 * y ^ 2) := by
    have := mul_le_mul_of_nonneg_left (h.ge ![x, y]) hΛ.le
    rw [← mul_assoc, mul_inv_cancel₀ hΛ.ne', one_mul, hn, hq] at this
    simpa using this
  have hle (x y : ℝ) : s 0 0 * x ^ 2 + 2 * s 0 1 * x * y + s 1 1 * y ^ 2 ≤
      Λ * (x ^ 2 + y ^ 2) := by
    have := h.le ![x, y]
    rw [hn, hq] at this
    simpa using this
  have h0 : (w - matVecMul s v) 0 = w 0 - (s 0 0 * v 0 + s 0 1 * v 1) := by
    simp [matVecMul, Fin.sum_univ_two]
  have h1 : (w - matVecMul s v) 1 = w 1 - (s 0 1 * v 0 + s 1 1 * v 1) := by
    simp [matVecMul, Fin.sum_univ_two, h01]
  have hd : vecDot v w = v 0 * w 0 + v 1 * w 1 := by simp [vecDot, Fin.sum_univ_two]
  rw [hn v, hn w, hn (w - matVecMul s v), h0, h1, hd]
  exact form_ineq hΛ hge hle _ _ _ _

end HDHC.Plane.P11
