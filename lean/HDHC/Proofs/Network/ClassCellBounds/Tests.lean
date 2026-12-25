module

public import HDHC.Defs.Network.Facts
public import HDHC.Proofs.Network.PriceAttained.Algebra
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Real.Sqrt

/-!
# The scalar tests of the class

Helpers for `ClassCellBounds.Stmt`.

The test (12) with one component, `δ = 0` and `G(x, a) = λ(x) a`, its polarized form, and an
extension of a Lipschitz function on the terminals to the cell.
-/

@[expose] public section

open Matrix

namespace HDHC.ClassN2

open PriceN2

noncomputable section

variable {d n : ℕ}

theorem eucDist_eq_dist (x y : Vec d) :
    eucDist x y = dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  rw [EuclideanSpace.dist_eq]
  simp [eucDist, vecNormSq, vecDot, Real.dist_eq, pow_two]

theorem areaMean_smul (c : ℝ) (f : Terminal d n → ℝ) : areaMean (c • f) = c * areaMean f := by
  simp only [areaMean, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The number `N(z) = E_P(z) + z̄²`. -/
def testNorm (P : CellMap d n) (z : Terminal d n → ℝ) : ℝ := energy P z + areaMean z ^ 2

section

variable {l B : ℝ} {P : CellMap d n}

theorem testNorm_nonneg (h : IsTestRegular l B P) (z : Terminal d n → ℝ) : 0 ≤ testNorm P z :=
  add_nonneg (h.isNetwork.energy_nonneg z) (sq_nonneg _)

/-- The test (12) with one component, `δ = 0` and `G(x, a) = λ(x) a`. -/
theorem abs_pairing_le_testNorm (h : IsTestRegular l B P) (lam : Vec d → ℝ)
    (h1 : ∀ x ∈ closedCell d, |lam x| ≤ 1)
    (h2 : ∀ x ∈ closedCell d, ∀ y ∈ closedCell d, |lam x - lam y| ≤ (B * l)⁻¹ * eucDist x y)
    (z : Terminal d n → ℝ) :
    |pairing P (fun x => lam x.point * z x) z| ≤ 4 * testNorm P z := by
  set Z : Terminal d n → Volt 1 := fun x => WithLp.toLp 2 fun _ => z x with hZ
  have hG : IsTestFunction (B * l)⁻¹ 1 0 fun x (a : Volt 1) => lam x • a := by
    refine ⟨⟨fun x a => lam x / 2 * ‖a‖ ^ 2, fun x _ a => ?_⟩, fun x hx a b => ?_,
      fun x hx y hy a => ?_⟩
    · rw [hasGradientAt_iff_hasFDerivAt]
      refine ((hasStrictFDerivAt_norm_sq a).hasFDerivAt.const_mul (lam x / 2)).congr_fderiv ?_
      ext b
      simp
      ring
    · rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (h1 x hx) (norm_nonneg _)
    · rw [← sub_smul, norm_smul, Real.norm_eq_abs, zero_add]
      exact mul_le_mul_of_nonneg_right (h2 x hx y hy) (norm_nonneg _)
  have h3 := h.test 1 Z 0 _ le_rfl hG
  have hE : energy P Z = energy P z := by
    rw [energy_eq_sum_components, Fin.sum_univ_one]
  have hM : ‖areaMean Z‖ ^ 2 = areaMean z ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, ← areaMean_component, Real.norm_eq_abs,
      sq_abs]
  have hP : pairing P (fun x => lam x.point • Z x) Z =
      pairing P (fun x => lam x.point * z x) z := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    congr 1
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    rfl
  rw [hP, hE, hM] at h3
  rw [testNorm]
  linarith

/-- The polarized form of the scalar test. -/
theorem abs_pairing_add_le (h : IsTestRegular l B P) (lam : Vec d → ℝ)
    (h1 : ∀ x ∈ closedCell d, |lam x| ≤ 1)
    (h2 : ∀ x ∈ closedCell d, ∀ y ∈ closedCell d, |lam x - lam y| ≤ (B * l)⁻¹ * eucDist x y)
    (v w : Terminal d n → ℝ) :
    |pairing P (fun x => lam x.point * v x) w + pairing P (fun x => lam x.point * w x) v| ≤
      8 * √(testNorm P v * testNorm P w) := by
  set T : (Terminal d n → ℝ) → ℝ := fun z => pairing P (fun x => lam x.point * z x) z with hT
  set X := pairing P (fun x => lam x.point * v x) w + pairing P (fun x => lam x.point * w x) v
    with hX
  have hpol : ∀ t : ℝ, T (v + t • w) - T (v - t • w) = 2 * t * X := by
    intro t
    have hm : ∀ z z' : Terminal d n → ℝ, (fun x => lam x.point * (z x + z' x)) =
        (fun x => lam x.point * z x) + fun x => lam x.point * z' x := fun z z' =>
      funext fun x => mul_add _ _ _
    have hm' : ∀ z z' : Terminal d n → ℝ, (fun x => lam x.point * (z x - z' x)) =
        (fun x => lam x.point * z x) - fun x => lam x.point * z' x := fun z z' =>
      funext fun x => mul_sub _ _ _
    have hs : (fun x => lam x.point * (t • w) x) = t • fun x => lam x.point * w x :=
      funext fun x => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    simp only [hT, hX, Pi.add_apply, Pi.sub_apply, hm, hm', hs, pairing_eq_dotProduct,
      mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, sub_dotProduct, dotProduct_add,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hN : ∀ t : ℝ, testNorm P (v + t • w) + testNorm P (v - t • w) =
      2 * testNorm P v + 2 * t ^ 2 * testNorm P w := by
    intro t
    have ha : areaMean (v + t • w) = areaMean v + t * areaMean w := by
      rw [← areaMean_smul]
      exact areaMean_add v (t • w)
    have hs : areaMean (v - t • w) = areaMean v - t * areaMean w := by
      rw [← areaMean_smul]
      exact areaMean_sub v (t • w)
    rw [testNorm, testNorm, testNorm, testNorm, ha, hs, energy_add, energy_sub, energy_smul_vec]
    ring
  have hq : ∀ t : ℝ, 0 ≤ 4 * testNorm P w * (t * t) + -X * t + 4 * testNorm P v := by
    intro t
    have e1 := (le_abs_self _).trans (abs_pairing_le_testNorm h lam h1 h2 (v + t • w))
    have e2 := (neg_le_abs _).trans (abs_pairing_le_testNorm h lam h1 h2 (v - t • w))
    have e3 := hpol t
    have e4 := hN t
    simp only [hT] at e3
    linarith
  have h3 := discrim_le_zero hq
  rw [discrim] at h3
  have h4 : X ^ 2 ≤ 8 ^ 2 * (testNorm P v * testNorm P w) := by linarith
  have h5 := Real.abs_le_sqrt h4
  rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at h5

end

/-- A function on the terminals with Lipschitz constant `b > 0` that vanishes at one terminal,
divided by `b`, has a 1-Lipschitz extension that is bounded by `√d` on the cell. -/
theorem exists_extension {ℓ : Terminal d n → ℝ} {b : ℝ} (hb : 0 < b) (hℓ : HasLipBound ℓ b)
    {t₀ : Terminal d n} (h0 : ℓ t₀ = 0) :
    ∃ g : Vec d → ℝ, (∀ t : Terminal d n, g t.point = ℓ t / b) ∧
      (∀ x y, |g x - g y| ≤ eucDist x y) ∧ ∀ x ∈ closedCell d, |g x| ≤ √(d : ℝ) := by
  have hne : (Finset.univ : Finset (Terminal d n)).Nonempty := ⟨t₀, Finset.mem_univ _⟩
  set g : Vec d → ℝ := fun x => Finset.univ.inf' hne fun t => ℓ t / b + eucDist x t.point with hg
  have hlip : ∀ s t : Terminal d n, |ℓ s / b - ℓ t / b| ≤ eucDist s.point t.point := by
    intro s t
    rw [← sub_div, abs_div, abs_of_pos hb, div_le_iff₀ hb, mul_comm]
    exact hℓ s t
  have htri : ∀ x y z : Vec d, eucDist x z ≤ eucDist x y + eucDist y z := fun x y z => by
    simp only [eucDist_eq_dist]
    exact dist_triangle _ _ _
  have hself : ∀ x : Vec d, eucDist x x = 0 := fun x => by rw [eucDist_eq_dist, dist_self]
  have hcomm : ∀ x y : Vec d, eucDist x y = eucDist y x := fun x y => by
    rw [eucDist_eq_dist, eucDist_eq_dist, dist_comm]
  have hone : ∀ x y, g x ≤ g y + eucDist x y := by
    intro x y
    rw [← sub_le_iff_le_add]
    refine Finset.le_inf' _ _ fun t _ => ?_
    rw [sub_le_iff_le_add]
    refine (Finset.inf'_le _ (Finset.mem_univ t)).trans ?_
    have := htri x y t.point
    linarith
  refine ⟨g, fun t => le_antisymm ?_ ?_, fun x y => ?_, fun x hx => ?_⟩
  · refine (Finset.inf'_le _ (Finset.mem_univ t)).trans ?_
    rw [hself, add_zero]
  · refine Finset.le_inf' _ _ fun s _ => ?_
    have := (le_abs_self _).trans (hlip t s)
    linarith
  · rw [abs_sub_le_iff]
    constructor
    · have := hone x y
      linarith
    · have := hone y x
      rw [hcomm y x] at this
      linarith
  · rw [abs_le]
    constructor
    · refine Finset.le_inf' _ _ fun t _ => ?_
      have h1 := (le_abs_self _).trans (hlip t₀ t)
      rw [h0, zero_div, zero_sub] at h1
      have h2 := eucDist_le_of_mem t₀.point_mem t.point_mem
      have h3 := eucDist_nonneg x t.point
      linarith
    · refine (Finset.inf'_le _ (Finset.mem_univ t₀)).trans ?_
      rw [h0, zero_div, zero_add]
      exact eucDist_le_of_mem hx t₀.point_mem

end

end HDHC.ClassN2
