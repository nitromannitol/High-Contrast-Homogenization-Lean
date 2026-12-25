module

public import HDHC.Proofs.Exterior.FamilyMeasurable
public import HDHC.Proofs.Exterior.FieldDecay
public import HDHC.Proofs.Exterior.PlainCosts
public import HDHC.Statements.Exterior.ThinScales

/-!
# Sums and norms for the far sum

Sizes of differences of cells, the sum of a negative power of the distance over the cells outside a
ball, the `L^s` norm of a product and of a sum over a box, and two elementary inequalities.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtE

namespace FarSum

/-- Two centres of cells differ by at most the size of the difference of the cells. -/
theorem norm_intVec_sub_le (a b : Fin 4 → ℤ) : ‖intVec a - intVec b‖ ≤ latticeSize (a - b) := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun i => ?_
  have h : ((a - b) i).natAbs ≤ latticeSize (a - b) :=
    Finset.le_sup (f := fun i => ((a - b) i).natAbs) (Finset.mem_univ i)
  have h' : (((a - b) i).natAbs : ℝ) ≤ latticeSize (a - b) := by exact_mod_cast h
  rw [Real.norm_eq_abs]
  refine le_trans (le_of_eq ?_) h'
  simp [intVec, Nat.cast_natAbs]

theorem latticeSize_sub_le_of_mem {m : ℕ} {z z' : Fin 4 → ℤ} (h : z' ∈ latticeBox m z) :
    latticeSize (z - z') ≤ m := by
  refine Finset.sup_le fun i _ => ?_
  have := (W3.mem_latticeBox.1 h) i
  simp only [Pi.sub_apply]
  omega

theorem latticeSize_sub_floor_le (x₀ : Vec 4) (z : Fin 4 → ℤ) :
    (latticeSize (z - fun i => ⌊x₀ i⌋) : ℝ) ≤ ‖intVec z - x₀‖ + 1 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => ((z - fun i => ⌊x₀ i⌋) i).natAbs
  unfold latticeSize
  rw [hi, Nat.cast_natAbs, Int.cast_abs]
  have h1 := norm_le_pi_norm (intVec z - x₀) i
  rw [Pi.sub_apply, Real.norm_eq_abs] at h1
  have h4 : intVec z i = (z i : ℝ) := rfl
  rw [h4, abs_le] at h1
  have h2 := Int.floor_le (x₀ i)
  have h3 := Int.lt_floor_add_one (x₀ i)
  simp only [Pi.sub_apply, Int.cast_sub]
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

/-- The sum of a high negative power of the distance over the cells outside a ball. -/
theorem tsum_tail_le (x₀ : Vec 4) {r : ℝ} (hr : 1 ≤ r) (p : ℕ) :
    ∑' z : ↥({z : Fin 4 → ℤ | ‖intVec z - x₀‖ ≤ r}ᶜ),
        ENNReal.ofReal (((1 + ‖intVec z.1 - x₀‖) ^ (p + 8))⁻¹) ≤
      ENNReal.ofReal (256 * (r ^ p)⁻¹) * W8.latticeSum 4 := by
  set z₀ : Fin 4 → ℤ := fun i => ⌊x₀ i⌋ with hz₀
  set g : (Fin 4 → ℤ) → ℝ≥0∞ :=
    fun y => ENNReal.ofReal (((1 + (latticeSize y : ℝ)) ^ (2 * 4))⁻¹) with hg
  have h : ∀ z : ↥({z : Fin 4 → ℤ | ‖intVec z - x₀‖ ≤ r}ᶜ),
      ENNReal.ofReal (((1 + ‖intVec z.1 - x₀‖) ^ (p + 8))⁻¹) ≤
        ENNReal.ofReal (256 * (r ^ p)⁻¹) * g (z.1 - z₀) := by
    intro z
    have hz : r < ‖intVec z.1 - x₀‖ := lt_of_not_ge z.2
    have h1 := latticeSize_sub_floor_le x₀ z.1
    rw [← hz₀] at h1
    set N := ‖intVec z.1 - x₀‖ with hN
    set L : ℝ := (latticeSize (z.1 - z₀) : ℝ) with hL
    have hL0 : 0 ≤ L := Nat.cast_nonneg _
    have hr0 : 0 < r := by linarith
    have hN0 : 0 < 1 + N := by linarith
    rw [hg]
    dsimp only
    rw [← ENNReal.ofReal_mul (by positivity), ← hL]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : r ^ p ≤ (1 + N) ^ p := pow_le_pow_left₀ hr0.le (by linarith) _
    have h3 : (1 + L) ^ 8 ≤ 256 * (1 + N) ^ 8 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + L) (by linarith : 1 + L ≤ 2 * (1 + N)) 8
      rw [mul_pow] at this
      norm_num at this ⊢
      exact this
    have h4 : ((1 + N) ^ 8)⁻¹ ≤ 256 * ((1 + L) ^ (2 * 4))⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      simpa using h3
    rw [pow_add, mul_inv]
    refine (mul_le_mul (inv_anti₀ (pow_pos hr0 _) h2) h4 (by positivity)
      (by positivity)).trans_eq ?_
    ring
  refine (ENNReal.tsum_le_tsum h).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_right ?_ _
  refine le_trans ?_ (W8.tsum_inv_latticeSize_le 4)
  exact ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun z : ↥({z : Fin 4 → ℤ | ‖intVec z - x₀‖ ≤ r}ᶜ) => z.1 - z₀)
    (fun a b hab => Subtype.ext (sub_left_injective hab)) g

theorem lqNorm_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : ℝ} (hs : 0 < s)
    {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    lqNorm s (fun x => f x * g x) μ ≤ lqNorm (2 * s) f μ * lqNorm (2 * s) g μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) Real.HolderConjugate.two_two
    (hf.pow_const s) (hg.pow_const s)
  simp only [Pi.mul_apply] at h
  have e : ∀ h' : Ω → ℝ≥0∞, ∫⁻ x, (h' x ^ s) ^ (2 : ℝ) ∂μ = ∫⁻ x, h' x ^ (2 * s) ∂μ :=
    fun h' => lintegral_congr fun x => by rw [← ENNReal.rpow_mul, mul_comm]
  rw [e, e] at h
  have e1 : ∫⁻ x, (f x * g x) ^ s ∂μ = ∫⁻ x, f x ^ s * g x ^ s ∂μ :=
    lintegral_congr fun x => ENNReal.mul_rpow_of_nonneg _ _ hs.le
  have e2 : 1 / (2 : ℝ) * (1 / s) = 1 / (2 * s) := by field_simp
  unfold lqNorm
  rw [e1]
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / s), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, e2]

/-- The norm of a sum over a box. -/
theorem lqNorm_box_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ} (hp : 1 ≤ p)
    (m : ℕ) (z : Fin 4 → ℤ) {f : (Fin 4 → ℤ) → Ω → ℝ≥0∞} (hf : ∀ y, Measurable (f y)) {X : ℝ≥0∞}
    (h : ∀ y, lqNorm p (f y) μ ≤ X) :
    lqNorm p (fun x => ∑ y ∈ latticeBox m z, f y x) μ ≤ (((2 * m + 1) ^ 4 : ℕ) : ℝ≥0∞) * X := by
  refine (LocalMin.lqNorm_sum_le hp _ fun y _ => hf y).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ X fun y _ => h y).trans_eq ?_
  rw [W8.card_latticeBox, nsmul_eq_mul]

/-- A power of the maximum of the weights of a box is at most the sum of the powers. -/
theorem boxWeight_rpow_le {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S) (ρ : ℕ)
    (x : Sample 4 S) (h1 : ∀ z, 1 ≤ D.V.weight (x z)) {w w' : ℝ} (hw : 0 ≤ w) (hww : w ≤ w')
    (z : Fin 4 → ℤ) :
    D.boxWeight ρ x z ^ w ≤ ∑ y ∈ latticeBox ρ z, ENNReal.ofReal (D.V.weight (x y) ^ w') := by
  have hne : (latticeBox ρ z).Nonempty :=
    ⟨z, W3.mem_latticeBox.2 fun i => by omega⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_mem_eq_sup _ hne
    fun z' => ENNReal.ofReal (D.V.weight (x z'))
  have hb : D.boxWeight ρ x z = ENNReal.ofReal (D.V.weight (x y)) := by
    unfold ThinData.boxWeight
    rw [hmax, max_eq_right (ENNReal.one_le_ofReal.2 (h1 y))]
  rw [hb]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun y => ENNReal.ofReal (D.V.weight (x y) ^ w')) (fun _ _ => zero_le) hy)
  rw [ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans (h1 y)) hw]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (h1 y) hww)

theorem rpow_mul_inv_pow_le {y a : ℝ} (hy : 1 ≤ y) {a' p N : ℕ} (ha : a ≤ a')
    (hN : p + 8 + a' = N) : y ^ a * (y ^ N)⁻¹ ≤ (y ^ (p + 8))⁻¹ := by
  have hy0 : 0 < y := by linarith
  have h1 : y ^ a ≤ y ^ a' := by
    rw [← Real.rpow_natCast y a']
    exact Real.rpow_le_rpow_of_exponent_le hy ha
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
  rw [← hN, pow_add y (p + 8) a']
  field_simp

/-- A constant, a power of two and a power of `2K` are absorbed in one power of `2K`. -/
theorem absorb {κ U Kc M C e j : ℝ} {N : ℕ} (hκ : 2 ≤ κ) (hU : 1 ≤ U)
    (hC : max Kc 1 + N + M ≤ C) (he : e ≤ -j) :
    Kc * 2 ^ N * κ ^ M * U ^ e ≤ κ ^ C * U ^ (-j) := by
  have hκ0 : 0 < κ := by linarith
  have h1 : Kc ≤ κ ^ max Kc 1 := by
    have h := CompactK12.self_le_two_mul_rpow (K := κ / 2) (x := max Kc 1)
    rw [mul_div_cancel₀ κ two_ne_zero] at h
    rcases eq_or_lt_of_le hκ with h2 | h2
    · refine (le_max_left Kc 1).trans ?_
      have h3 := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) (le_max_right Kc 1)
      rw [← h2, show (2 : ℝ) = 1 + 1 by norm_num]
      linarith
    · exact (le_max_left _ _).trans (h (by linarith) (le_max_right _ _))
  have h2 : (2 : ℝ) ^ N ≤ κ ^ (N : ℝ) := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ zero_le_two hκ N
  have h3 : κ ^ max Kc 1 * κ ^ (N : ℝ) * κ ^ M ≤ κ ^ C := by
    rw [← Real.rpow_add hκ0, ← Real.rpow_add hκ0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hC
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hU he)
    (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hκ0.le _)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg hκ0.le _))
    (Real.rpow_nonneg hκ0.le _)).trans h3

end FarSum

end HDHC.ExtE
