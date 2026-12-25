module

public import HDHC.Proofs.Compact.TrialPrice
public import HDHC.Proofs.Walk.UnitPriceBounds
public import HDHC.Proofs.Network.PriceValues

/-!
# Centered prices on one cell

Target `LocalPrices.Stmt`, node C11a.

The root of the price is subadditive on pairs whose currents have total zero, by (2.4). The second
bound is (5.1) and the fact that centering does not increase the norm of a current. For the last one
`price(f, h) ≤ 3 E(f) + 2 D(h - 𝖠 f)`; the current `ξh^c / √U - 𝖠(ξv)` is tested against a voltage
`φ`, which gives the pairing of `h / √U - 𝖠 v = S(y)` with `ξ (φ - φ̄)` and the commutator.
-/

public section

open Matrix

namespace HDHC

namespace K9

variable {X : Type} [Fintype X] {Λ : Matrix X X ℝ}

/-- The root of the price is subadditive. -/
theorem sqrt_price_add_le (hn : IsNetwork Λ) (hi : IsIrreducible Λ) (f₁ f₂ : X → ℝ)
    {h₁ h₂ : X → ℝ} (hh₁ : IsZeroTotal h₁) (hh₂ : IsZeroTotal h₂) :
    √(price Λ (f₁ + f₂) (h₁ + h₂)) ≤ √(price Λ f₁ h₁) + √(price Λ f₂ h₂) := by
  have hz := PriceN2.isZeroTotal_add hh₁ hh₂
  obtain ⟨v, k, hk, hle, he⟩ := (PriceDuality.proof X Λ hn hi (f₁ + f₂) _ hz).2.1.1
  have h0 := PriceN2.price_nonneg hn hi v hk
  have key : ∀ (f h : X → ℝ), IsZeroTotal h → |pairPairing f h v k| ≤ √(price Λ f h) := by
    intro f h hh
    refine Real.abs_le_sqrt ((PriceN2.sq_pairPairing_le hn hi f v hh hk).trans ?_)
    exact mul_le_of_le_one_right (PriceN2.price_nonneg hn hi f hh) hle
  have hadd : pairPairing (f₁ + f₂) (h₁ + h₂) v k =
      pairPairing f₁ h₁ v k + pairPairing f₂ h₂ v k := by
    simp only [pairPairing, add_dotProduct]
    ring
  rw [he, Real.sqrt_sq_eq_abs, hadd]
  exact (abs_add_le _ _).trans (add_le_add (key f₁ h₁ hh₁) (key f₂ h₂ hh₂))

theorem sqrt_price_sum_le (hn : IsNetwork Λ) (hi : IsIrreducible Λ) {ι : Type*} (s : Finset ι)
    (f : ι → X → ℝ) {h : ι → X → ℝ} (hh : ∀ i, IsZeroTotal (h i)) :
    √(price Λ (∑ i ∈ s, f i) (∑ i ∈ s, h i)) ≤ ∑ i ∈ s, √(price Λ (f i) (h i)) := by
  classical
  have hz : ∀ t : Finset ι, IsZeroTotal (∑ i ∈ t, h i) := fun t => by
    simp only [IsZeroTotal, Finset.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => hh i
  induction s using Finset.induction_on with
  | empty =>
    have h0 : price Λ 0 0 = 0 := by
      have h1 := PriceN2.price_smul_pair hn hi 0 (0 : X → ℝ) (h := 0) (by simp [IsZeroTotal])
      simpa using h1
    simp [h0]
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (sqrt_price_add_le hn hi _ _ (hh i) (hz s)).trans (add_le_add_right ih _)

/-- `price(f, g) ≤ 3 E(f) + 2 D` if `D` bounds the dual energy of `g - Λ f`. -/
theorem price_le_of_tests (hn : IsNetwork Λ) (hi : IsIrreducible Λ) (f : X → ℝ) {g : X → ℝ}
    (hg : IsZeroTotal g) {R : ℝ} (hR : ∀ φ : X → ℝ, |(g - Λ *ᵥ f) ⬝ᵥ φ| ≤ R * √(energy Λ φ)) :
    price Λ f g ≤ 3 * energy Λ f + 2 * R ^ 2 := by
  obtain ⟨t, ht⟩ := PriceN2.exists_price_solution hn hi f hg
  rw [PriceN2.price_eq_of_solution hn ht]
  have hk : symPart Λ *ᵥ (t - f) = g - Λ *ᵥ f := by
    rw [mulVec_sub, ht, PriceN2.mulVec_eq_parts Λ f]
    abel
  have hy : energy Λ (t - f) ≤ R ^ 2 := by
    have h1 := hR (t - f)
    have h2 : (g - Λ *ᵥ f) ⬝ᵥ (t - f) = energy Λ (t - f) := by
      rw [← hk, dotProduct_comm, ← PriceN2.energy_eq_dot_symPart]
    rw [h2, abs_of_nonneg (hn.energy_nonneg _)] at h1
    have h3 := hn.energy_nonneg (t - f)
    have h4 := Real.mul_self_sqrt h3
    nlinarith [sq_nonneg (R - √(energy Λ (t - f))), Real.sqrt_nonneg (energy Λ (t - f))]
  have h5 := WalkW5.energy_add_le_two hn (t - f) f
  rw [sub_add_cancel] at h5
  linarith

/-- Cauchy-Schwarz for the symmetric part. -/
theorem abs_symPart_dot_le (hn : IsNetwork Λ) (a b : X → ℝ) :
    |(symPart Λ *ᵥ a) ⬝ᵥ b| ≤ √(energy Λ a) * √(energy Λ b) := by
  have hq : ∀ x : ℝ, 0 ≤ energy Λ a * (x * x) + 2 * ((symPart Λ *ᵥ a) ⬝ᵥ b) * x +
      energy Λ b := by
    intro x
    have h1 := hn.energy_nonneg (b + x • a)
    rw [PriceN2.energy_add, PriceN2.energy_smul_vec, mulVec_smul, dotProduct_smul,
      smul_eq_mul] at h1
    rw [dotProduct_comm (symPart Λ *ᵥ a) b]
    linear_combination h1
  have h2 := discrim_le_zero hq
  rw [discrim] at h2
  rw [← Real.sqrt_mul (hn.energy_nonneg a)]
  exact Real.abs_le_sqrt (by nlinarith)

variable {d n : ℕ}

theorem currentNormSq_centerCurrent_le (hd : 1 ≤ d) (r : Terminal d n → ℝ) :
    currentNormSq (centerCurrent r) ≤ currentNormSq r := by
  have hω := contactArea_pos d n
  have hd0 : (0 : ℝ) < 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set S := ∑ b, r b with hS
  have key : currentNormSq (centerCurrent r) = currentNormSq r - S ^ 2 / (2 * d) := by
    have h1 : ∀ a, centerCurrent r a ^ 2 / contactArea d n =
        r a ^ 2 / contactArea d n - 2 * S / (2 * d) * r a +
          S ^ 2 / (2 * d) ^ 2 * contactArea d n := fun a => by
      rw [centerCurrent, ← hS]
      field_simp
      ring
    simp only [currentNormSq, Real.norm_eq_abs, sq_abs, h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_contactArea, ← hS]
    field_simp
    ring
  rw [key]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) hd0.le)

theorem hasLipBound_nonneg (hd : 1 ≤ d) {ξ : Terminal d n → ℝ} {s : ℝ} (h : ∀ a, |ξ a| ≤ s) :
    0 ≤ s :=
  (abs_nonneg _).trans (h ⟨⟨0, hd⟩, true, fun _ => ⟨0, by positivity⟩⟩)

/-- The pairing of `ξ h^c / √U - 𝖠 (ξ v)` with a voltage. -/
theorem abs_centered_test_le (hd : 1 ≤ d) {U M c₁ : ℝ} {A : CellMap d n} (hn : IsNetwork A)
    (hi : IsIrreducible A) (hb : HasCellBounds U c₁ M A) (hc₁ : 0 ≤ c₁) (hM : 0 ≤ M)
    (hU : 0 ≤ U) (ξ v h : Terminal d n → ℝ) {s b : ℝ} (hs : ∀ a, |ξ a| ≤ s) (hb0 : 0 ≤ b)
    (hξ : HasLipBound ξ b) (hh : IsZeroTotal h) (φ : Terminal d n → ℝ) :
    |((√U)⁻¹ • centerCurrent (ξ * h) - A *ᵥ (ξ * v)) ⬝ᵥ φ| ≤
      (√(2 * price A v ((√U)⁻¹ • h)) * √(c₁ * s ^ 2 + M * (1 + M) * b ^ 2 * U) +
        M * b * ((1 + √M) * √U * √(energy A v) + √(areaNormSq v))) * √(energy A φ) := by
  set k := (√U)⁻¹ • h with hk
  set ψ : Terminal d n → ℝ := fun x => φ x - areaMean φ with hψ
  have hkz : IsZeroTotal k := PriceN2.isZeroTotal_smul hh _
  have hE : ∀ w : Terminal d n → ℝ, 0 ≤ energy A w := fun w => hn.energy_nonneg w
  have hEψ : energy A ψ = energy A φ := by
    rw [hn.energy_eq, hn.energy_eq]
    simp only [hψ, sub_sub_sub_cancel_right]
  have hψa : areaNormSq ψ ≤ M * U * energy A φ := hb.mean φ
  obtain ⟨t, ht⟩ := PriceN2.exists_price_solution hn hi v hkz
  have hy : symPart A *ᵥ (t - v) = k - A *ᵥ v := by
    rw [mulVec_sub, ht, PriceN2.mulVec_eq_parts A v]
    abel
  have hQ := PriceN2.price_eq_of_solution hn ht
  have hEy : energy A (t - v) ≤ 2 * price A v k := by
    have h1 := WalkW5.energy_add_le_two hn t (-v)
    rw [← sub_eq_add_neg] at h1
    have h2 : energy A (-v) = energy A v := by
      rw [← neg_one_smul ℝ v, PriceN2.energy_smul_vec]; ring
    rw [h2] at h1
    rw [hQ]; linarith
  have hQv : energy A v ≤ price A v k := by
    rw [hQ]; exact le_add_of_nonneg_right (hE t)
  have htest : ((√U)⁻¹ • centerCurrent (ξ * h) - A *ᵥ (ξ * v)) ⬝ᵥ φ =
      (symPart A *ᵥ (t - v)) ⬝ᵥ (ξ * ψ) - commutator A ξ v ⬝ᵥ ψ := by
    have hc0 : IsZeroTotal (centerCurrent (ξ * h)) := isZeroTotal_centerCurrent hd _
    have hAz : ∀ w : Terminal d n → ℝ, ∑ x, (A *ᵥ w) x = 0 := fun w => by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, hn.col_sum]
    have hz : IsZeroTotal ((√U)⁻¹ • centerCurrent (ξ * h) - A *ᵥ (ξ * v)) := by
      simp only [IsZeroTotal, Pi.sub_apply, Finset.sum_sub_distrib]
      rw [show ∑ x, ((√U)⁻¹ • centerCurrent (ξ * h)) x = 0 from
        PriceN2.isZeroTotal_smul hc0 _, hAz, sub_zero]
    have h1 : ((√U)⁻¹ • centerCurrent (ξ * h) - A *ᵥ (ξ * v)) ⬝ᵥ φ =
        ((√U)⁻¹ • centerCurrent (ξ * h) - A *ᵥ (ξ * v)) ⬝ᵥ ψ := by
      have e : ψ = φ - fun _ => areaMean φ := rfl
      have e2 : ((√U)⁻¹ • centerCurrent (ξ * h) - A *ᵥ (ξ * v)) ⬝ᵥ (fun _ => areaMean φ) = 0 := by
        rw [dotProduct, ← Finset.sum_mul, hz, zero_mul]
      rw [e, dotProduct_sub, e2, sub_zero]
    have h2 : centerCurrent (ξ * h) ⬝ᵥ ψ = h ⬝ᵥ (ξ * ψ) := by
      set c := (∑ x, (ξ * h) x) / (2 * d) with hc
      have e : centerCurrent (ξ * h) = ξ * h - fun _ => contactArea d n * c := by
        funext a
        simp only [centerCurrent, hc, Pi.sub_apply, mul_div_assoc]
      have e2 : ∑ x, contactArea d n * ψ x = 0 := by
        have hd0 : (2 * (d : ℝ)) ≠ 0 := by
          have : (1 : ℝ) ≤ d := by exact_mod_cast hd
          positivity
        simp only [hψ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_contactArea]
        simp only [areaMean, smul_eq_mul]
        field_simp
        ring
      have e3 : (fun _ => contactArea d n * c) ⬝ᵥ ψ = 0 := by
        have : (fun _ => contactArea d n * c) ⬝ᵥ ψ = c * ∑ x, contactArea d n * ψ x := by
          rw [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
        rw [this, e2, mul_zero]
      rw [e, sub_dotProduct, e3, sub_zero]
      exact Finset.sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
    have h3 : A *ᵥ (ξ * v) = ξ * (A *ᵥ v) + commutator A ξ v := by
      rw [commutator]; abel
    have h4 : (ξ * (A *ᵥ v)) ⬝ᵥ ψ = (A *ᵥ v) ⬝ᵥ (ξ * ψ) :=
      Finset.sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
    rw [h1, hy, hk, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, h2, h3,
      add_dotProduct, h4]
    ring
  have hfirst : |(symPart A *ᵥ (t - v)) ⬝ᵥ (ξ * ψ)| ≤
      √(2 * price A v k) * √(c₁ * s ^ 2 + M * (1 + M) * b ^ 2 * U) * √(energy A φ) := by
    refine (abs_symPart_dot_le hn _ _).trans ?_
    rw [mul_assoc, ← Real.sqrt_mul (x := c₁ * s ^ 2 + M * (1 + M) * b ^ 2 * U) (by positivity)]
    refine mul_le_mul (Real.sqrt_le_sqrt hEy) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    refine (hb.product ξ ψ b s hb0 hξ hs).trans ?_
    rw [hEψ]
    have h1 : M * b ^ 2 * (U * energy A φ + areaNormSq ψ) ≤
        M * b ^ 2 * (U * energy A φ + M * U * energy A φ) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hψa _) (by positivity)
    linear_combination h1
  have hcomm : |commutator A ξ v ⬝ᵥ ψ| ≤
      M * b * ((1 + √M) * √U * √(energy A v) + √(areaNormSq v)) * √(energy A φ) := by
    refine (hb.comm ξ v ψ b hb0 hξ).trans ?_
    rw [hEψ, mul_assoc (M * b)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : √(areaNormSq ψ) ≤ √M * √U * √(energy A φ) := by
      refine (Real.sqrt_le_sqrt hψa).trans_eq ?_
      rw [Real.sqrt_mul (mul_nonneg hM hU), Real.sqrt_mul hM]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (energy A v))
    rw [Real.sqrt_mul (mul_nonneg hU (hE v)), Real.sqrt_mul hU]
    linear_combination h2
  rw [htest]
  refine (abs_sub _ _).trans ((add_le_add hfirst hcomm).trans_eq ?_)
  ring

/-! ### Arithmetic -/

theorem add_sq_le_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x ^ 2 + y ^ 2 ≤ (x + y) ^ 2 := by
  have h := mul_nonneg hx hy
  linear_combination 2 * h

theorem three_two_le {E S R : ℝ} (h : S ^ 2 = E) (hS : 0 ≤ S) (hR : 0 ≤ R) :
    3 * E + 2 * R ^ 2 ≤ (2 * S + 3 / 2 * R) ^ 2 := by
  have h1 := mul_nonneg hS hR
  have h2 := sq_nonneg S
  have h3 := sq_nonneg R
  rw [← h]
  linear_combination h2 + (1 / 4) * h3 + 6 * h1

theorem sqrt_weight_le {c₁ M s b U : ℝ} (hc₁ : 1 ≤ c₁) (hM : 1 ≤ M) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hU : 1 ≤ U) :
    √(c₁ * s ^ 2 + M * (1 + M) * b ^ 2 * U) ≤ c₁ * s + 3 / 2 * M * b * √U := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hc0 : 0 ≤ c₁ := zero_le_one.trans hc₁
  rw [Real.sqrt_le_left (by positivity)]
  refine le_trans (add_le_add ?_ ?_) (add_sq_le_sq (x := c₁ * s) (y := 3 / 2 * M * b * √U)
    (by positivity) (by positivity))
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hc₁ two_ne_zero) (sq_nonneg _)
  · rw [mul_pow, mul_pow, Real.sq_sqrt hU0]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hU0
    have h := le_mul_of_one_le_left hM0 hM
    have h2 := sq_nonneg M
    linear_combination h + (1 / 4) * h2

theorem total_le {c₁ M s b σ q a R S : ℝ} (hc₁ : 1 ≤ c₁) (hM : 1 ≤ M) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hσ : 0 ≤ σ) (hq : 0 ≤ q) (ha : 0 ≤ a) (hS : S ≤ c₁ * s * q + M * b * (σ * q + a))
    (hR : R ≤ 3 / 2 * q * (c₁ * s + 3 / 2 * M * b * σ) + M * b * (2 * M * σ * q + a)) :
    2 * S + 3 / 2 * R ≤ (6 * c₁ * s + 14 * M ^ 2 * σ * b) * q + 4 * M * b * a := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hc0 : 0 ≤ c₁ := zero_le_one.trans hc₁
  have h1 : M * (b * σ * q) ≤ M ^ 2 * (b * σ * q) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [sq]; exact le_mul_of_one_le_left hM0 hM
  have h2 : 0 ≤ c₁ * s * q := by positivity
  have h3 : 0 ≤ M ^ 2 * (b * σ * q) := by positivity
  have h4 : 0 ≤ M * b * a := by positivity
  linear_combination 2 * hS + (3 / 2) * hR + (43 / 8) * h1 + (7 / 4) * h2 + (45 / 8) * h3 +
    (1 / 2) * h4

/-- The bound of the centered price of `(ξ v, ξ h)`. -/
theorem sqrt_centeredPrice_mul_le (hd : 1 ≤ d) {U M c₁ : ℝ} {A : CellMap d n} (hn : IsNetwork A)
    (hi : IsIrreducible A) (hb : HasCellBounds U c₁ M A) (hc₁ : 1 ≤ c₁) (hM : 1 ≤ M)
    (hU : 1 ≤ U) (ξ v h : Terminal d n → ℝ) {s b : ℝ} (hs : ∀ a, |ξ a| ≤ s) (hb0 : 0 ≤ b)
    (hξ : HasLipBound ξ b) (hh : IsZeroTotal h) :
    √(centeredPrice U A (ξ * v) (ξ * h)) ≤
      (6 * c₁ * s + 14 * M ^ 2 * √U * b) * √(unitPrice U A v h) +
        4 * M * b * √(areaNormSq v) := by
  have hs0 : 0 ≤ s := hasLipBound_nonneg hd hs
  have hc0 : 0 ≤ c₁ := zero_le_one.trans hc₁
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hsU : 1 ≤ √U := Real.one_le_sqrt.2 hU
  set Q := price A v ((√U)⁻¹ • h) with hQd
  have hkz : IsZeroTotal ((√U)⁻¹ • h) := PriceN2.isZeroTotal_smul hh _
  have hQ0 : 0 ≤ Q := PriceN2.price_nonneg hn hi v hkz
  have hEv : energy A v ≤ Q := by
    obtain ⟨t, ht⟩ := PriceN2.exists_price_solution hn hi v hkz
    rw [hQd, PriceN2.price_eq_of_solution hn ht]
    exact le_add_of_nonneg_right (hn.energy_nonneg t)
  set q := √Q with hq
  set a := √(areaNormSq v) with ha
  set e := √(energy A v) with he
  set σ := √U with hσ
  have heq : e ≤ q := Real.sqrt_le_sqrt hEv
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  set R := √(2 * Q) * √(c₁ * s ^ 2 + M * (1 + M) * b ^ 2 * U) +
    M * b * ((1 + √M) * σ * e + a) with hR
  have hR0 : 0 ≤ R := by positivity
  have hRle : R ≤ 3 / 2 * q * (c₁ * s + 3 / 2 * M * b * σ) + M * b * (2 * M * σ * q + a) := by
    have h1 : √(2 * Q) ≤ 3 / 2 * q := by
      rw [Real.sqrt_mul zero_le_two]
      refine mul_le_mul_of_nonneg_right ?_ hq0
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsM : √M ≤ M := by
      rw [Real.sqrt_le_left hM0, sq]; exact le_mul_of_one_le_left hM0 hM
    have hroot := sqrt_weight_le hc₁ hM hs0 hb0 hU
    have h4 : (1 + √M) * σ * e ≤ 2 * M * σ * q :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) heq he0
        (by positivity)
    exact add_le_add (mul_le_mul h1 hroot (Real.sqrt_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add_left h4 a) (mul_nonneg hM0 hb0))
  have hsE : √(energy A (ξ * v)) ≤ c₁ * s * q + M * b * (σ * q + a) := by
    rw [Real.sqrt_le_left (by positivity)]
    refine (hb.product ξ v b s hb0 hξ hs).trans ?_
    have h1 : σ ^ 2 = U := Real.sq_sqrt hU0
    have h4 : q ^ 2 = Q := Real.sq_sqrt hQ0
    refine le_trans (add_le_add ?_ ?_) (add_sq_le_sq (x := c₁ * s * q)
      (y := M * b * (σ * q + a)) (by positivity) (by positivity))
    · rw [mul_pow, mul_pow, h4]
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (le_self_pow₀ hc₁ two_ne_zero) (sq_nonneg _)) hEv (hn.energy_nonneg v) (by positivity)
    · rw [mul_pow, mul_pow]
      refine mul_le_mul (mul_le_mul_of_nonneg_right
        (le_self_pow₀ hM two_ne_zero) (sq_nonneg _)) ?_
        (add_nonneg (mul_nonneg hU0 (hn.energy_nonneg v)) (areaNormSq_nonneg v)) (by positivity)
      have h3 : a ^ 2 = areaNormSq v := Real.sq_sqrt (areaNormSq_nonneg v)
      rw [← h3]
      refine le_trans (add_le_add_left ?_ _) (add_sq_le_sq (x := σ * q) (y := a)
        (by positivity) ha0)
      rw [mul_pow, h1, h4]
      exact mul_le_mul_of_nonneg_left hEv hU0
  have hcz : IsZeroTotal ((√U)⁻¹ • centerCurrent (ξ * h)) :=
    PriceN2.isZeroTotal_smul (isZeroTotal_centerCurrent hd _) _
  have hmain := price_le_of_tests hn hi (ξ * v) hcz (R := R) fun φ =>
    abs_centered_test_le hd hn hi hb hc0 hM0 hU0 ξ v h hs hb0 hξ hh φ
  have hfinal : √(centeredPrice U A (ξ * v) (ξ * h)) ≤
      2 * √(energy A (ξ * v)) + 3 / 2 * R := by
    rw [Real.sqrt_le_left (by positivity)]
    refine hmain.trans (three_two_le (Real.sq_sqrt (hn.energy_nonneg (ξ * v)))
      (Real.sqrt_nonneg _) hR0)
  exact hfinal.trans (total_le hc₁ hM hs0 hb0 (Real.sqrt_nonneg _) hq0 ha0 hsE hRle)

end K9

theorem LocalPrices.proof : LocalPrices.Stmt := by
  intro d c₁ hd hc₁
  obtain ⟨cu, hcu, hup⟩ := UnitPriceBounds.proof d c₁ hd
  have hsq : 1 ≤ c₁ ^ 2 := one_le_pow₀ hc₁
  refine ⟨max cu (14 * c₁ ^ 2), hcu.trans (le_max_left _ _), fun n U H hU hH A hA => ?_⟩
  set c := max cu (14 * c₁ ^ 2) with hc
  have hcu' : cu ≤ c := le_max_left _ _
  have hc14 : 14 * c₁ ^ 2 ≤ c := le_max_right _ _
  have hn := hA.isNetwork
  have hi := hA.isIrreducible
  have hH0 : (0 : ℝ) ≤ H := zero_le_one.trans hH
  refine ⟨fun ι _ ℓ r hr => ?_, fun ℓ r b hb hℓ => ?_, fun ξ v h s b hs hb hξ hh => ?_⟩
  · have hcz : ∀ i, IsZeroTotal ((√U)⁻¹ • centerCurrent (r i)) := fun i =>
      PriceN2.isZeroTotal_smul (isZeroTotal_centerCurrent hd _) _
    have hsum : ∑ i, centerCurrent (r i) = ∑ i, r i := by
      funext a
      have h0 : ∑ i, ∑ b, r i b = 0 := by
        rw [Finset.sum_comm]
        simpa [IsZeroTotal, Finset.sum_apply] using hr
      simp only [Finset.sum_apply, centerCurrent, Finset.sum_sub_distrib, ← Finset.sum_div,
        ← Finset.mul_sum, h0, mul_zero, zero_div, sub_zero]
    have h1 := K9.sqrt_price_sum_le hn hi Finset.univ ℓ hcz
    rw [← Finset.smul_sum, hsum] at h1
    exact h1
  · have h1 := (hup n U H hU hH A hA).2.2.2 ℓ (centerCurrent r) b hb hℓ
      (isZeroTotal_centerCurrent hd _)
    refine h1.trans (mul_le_mul ?_ (add_le_add_right
      (K9.currentNormSq_centerCurrent_le hd r) _) (add_nonneg (sq_nonneg _)
        (WalkW5.currentNormSq_nonneg _)) (mul_nonneg (zero_le_one.trans (hcu.trans hcu'))
          (Real.rpow_nonneg hH0 _)))
    exact mul_le_mul hcu' (Real.rpow_le_rpow_of_exponent_le hH hcu') (Real.rpow_nonneg hH0 _)
      (zero_le_one.trans (hcu.trans hcu'))
  · have hHc : 1 ≤ H ^ c₁ := Real.one_le_rpow hH (zero_le_one.trans hc₁)
    set M := c₁ * H ^ c₁ with hM
    have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hc₁ hHc
    have h1 := K9.sqrt_centeredPrice_mul_le hd hn hi hA.bounds hc₁ hM1 hU ξ v h hs hb hξ hh
    have hs0 : 0 ≤ s := K9.hasLipBound_nonneg hd hs
    have h2c : 2 * c₁ ≤ c := by nlinarith
    have hHc2 : H ^ (2 * c₁) ≤ H ^ c := Real.rpow_le_rpow_of_exponent_le hH h2c
    have hM2 : M ^ 2 = c₁ ^ 2 * H ^ (2 * c₁) := by
      rw [hM, mul_pow, mul_comm 2 c₁, Real.rpow_mul hH0, Real.rpow_two]
    have hA1 : 14 * M ^ 2 ≤ c * H ^ c := by
      rw [hM2, ← mul_assoc]
      exact mul_le_mul hc14 hHc2 (Real.rpow_nonneg hH0 _) (by positivity)
    have hA2 : 4 * M ≤ c * H ^ c := by
      refine le_trans ?_ hA1
      have : M ≤ M ^ 2 := by nlinarith
      linarith
    have hA3 : 6 * c₁ ≤ c := by nlinarith
    refine h1.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA2 hb) (Real.sqrt_nonneg _)))
    have h3 : 6 * c₁ * s ≤ c * s := mul_le_mul_of_nonneg_right hA3 hs0
    have h4 : 14 * M ^ 2 * √U * b ≤ c * H ^ c * √U * b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA1 (Real.sqrt_nonneg _)) hb
    nlinarith

end HDHC
