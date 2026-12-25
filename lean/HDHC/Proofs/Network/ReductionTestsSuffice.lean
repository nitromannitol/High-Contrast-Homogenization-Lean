module

public import HDHC.Statements.Network.ReductionTestsSuffice
import HDHC.Proofs.Network.ReductionTestsSuffice.Constants

/-!
# Proof of `ReductionTestsSuffice.Stmt`

Target: `ReductionTestsSuffice.Stmt`, Step 1 of Proposition A.4.1. Three choices of the data in
(15): `z = G = 0` gives (10), `± G / 4` shifted by the mean gives (12), and `G = 0`, `δ = 0` gives
the comparison (14).
-/

public section

open Matrix

namespace HDHC

/-- The zero test function is admissible. -/
private theorem isTest_zero {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) :
    IsTestFunction (d := d) κ (1 / 4) δ (fun _ _ => (0 : V)) where
  isGradient := ⟨fun _ _ => 0, fun _ _ a => hasGradientAt_const a 0⟩
  lipschitz x _ a b := by
    rw [sub_self, norm_zero]
    positivity
  spatial x _ y _ a := by
    have := eucDist_nonneg x y
    rw [sub_self, norm_zero]
    positivity

/-- `c G(x, a + w)` with `|c| ≤ 1/4` is an admissible test function. -/
private theorem isTest_shift {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {κ δ c : ℝ} (hκ : 0 ≤ κ) (hc : |c| ≤ 1 / 4)
    {G : Vec d → V → V} (hG : IsTestFunction κ 1 δ G) (w : V) :
    IsTestFunction κ (1 / 4) ((δ + ‖w‖) / 4) (fun x a => c • G x (a + w)) where
  isGradient := by
    obtain ⟨Φ, hΦ⟩ := hG.isGradient
    refine ⟨fun x a => c • Φ x (a + w), fun x hx a => ?_⟩
    have h1 : HasFDerivAt (fun b => Φ x (b + w))
        (InnerProductSpace.toDual ℝ V (G x (a + w))) a :=
      (hasFDerivAt_comp_add_right w).2 (hΦ x hx (a + w)).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact h1.const_smul c
  lipschitz x hx a b := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have h := hG.lipschitz x hx (a + w) (b + w)
    rw [add_sub_add_right_eq_sub, one_mul] at h
    exact mul_le_mul hc h (norm_nonneg _) (by norm_num)
  spatial x hx y hy a := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have h := hG.spatial x hx y hy (a + w)
    have hd := eucDist_nonneg x y
    refine (mul_le_mul hc h (norm_nonneg _) (by norm_num)).trans ?_
    have h1 : 1 / 4 * (δ + ‖a + w‖) ≤ (δ + ‖w‖) / 4 + ‖a‖ := by
      have := norm_add_le a w
      have := norm_nonneg a
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hκ hd)
    linear_combination h2

private theorem load_eq {d n m : ℕ} (D : ReductionTest d n m) (T : CellMap d n) :
    D.load T = pairing T (fun x => D.f x + D.z x + D.G x.point (D.f x)) D.f := rfl

theorem ReductionTestsSuffice.proof : ReductionTestsSuffice.Stmt := by
  intro d n hd l t B₁ hl ht hB P T hP hT h
  have hκ : 0 ≤ (B₁ * l)⁻¹ := inv_nonneg.2 (mul_nonneg (by linarith) (by linarith))
  have hB0 : 0 < B₁ := by linarith
  have hb : 0 ≤ B₁⁻¹ := inv_nonneg.2 hB0.le
  obtain ⟨e⟩ := N1.exists_scalar_isometry
  have hmean : ∀ u : Terminal d n → ℝ, areaMean (fun x => e (u x - areaMean u)) = 0 := by
    intro u
    rw [N1.areaMean_isometry, areaMean_sub, areaMean_const hd, sub_self, map_zero]
  have hzero : areaMean (fun _ : Terminal d n => (0 : Volt 1)) = 0 := areaMean_const hd 0
  refine ⟨⟨hT, fun z => ?_, fun m z δ G hδ hG => ?_⟩, fun z f => ?_⟩
  · -- (10)
    obtain ⟨u, hu⟩ : ∃ u : Terminal d n → ℝ, ∀ x, u x = z x - areaMean z := ⟨_, fun _ => rfl⟩
    have h1 := h 1 ⟨fun _ => 0, fun x => e (z x - areaMean z), fun _ _ => 0, 0⟩
      ⟨hzero, hmean z, le_rfl, isTest_zero hκ le_rfl⟩
    simp only [load_eq, ReductionTest.bias, add_zero] at h1
    simp only [← hu] at h1 ⊢
    have h2 : energy P (fun _ : Terminal d n => (0 : Volt 1)) = 0 := by simp [energy, pairing]
    have h3 : pairing P (fun x => e (u x)) (fun _ : Terminal d n => (0 : Volt 1)) = 0 := by
      simp [pairing]
    have h4 : pairing T (fun x => e (u x)) (fun x => e (u x)) = energy T z := by
      rw [N1.pairing_isometry, funext hu, N1.pairing_sub_const_left hT,
        N1.pairing_sub_const_right hT]
      rfl
    rw [h2, h3, h4, N1.areaNormSq_isometry] at h1
    have h5 : B₁⁻¹ * areaNormSq u ≤ energy T z := by linear_combination h1
    rwa [inv_mul_le_iff₀ hB0] at h5
  · -- (12)
    obtain ⟨v, hv⟩ : ∃ v, v = areaMean z := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : Terminal d n → Volt m, ∀ x, u x = z x - v := ⟨_, fun _ => rfl⟩
    have humean : areaMean u = 0 := by
      rw [funext hu, areaMean_sub, areaMean_const hd, hv, sub_self]
    have hz0 : areaMean (fun _ : Terminal d n => (0 : Volt m)) = 0 := areaMean_const hd 0
    obtain ⟨X, hX⟩ : ∃ X, X = pairing T (fun x => G x.point (z x)) z := ⟨_, rfl⟩
    have key : ∀ c : ℝ, |c| ≤ 1 / 4 →
        0 ≤ energy T z + c * X + ((δ + ‖v‖) / 4) ^ 2 := by
      intro c hc
      have h1 := h m ⟨fun _ => 0, u, fun x a => c • G x (a + v), (δ + ‖v‖) / 4⟩
        ⟨hz0, humean, by positivity, isTest_shift hκ hc hG v⟩
      simp only [load_eq, ReductionTest.bias, add_zero] at h1
      have h2 : energy P (fun _ : Terminal d n => (0 : Volt m)) = 0 := by simp [energy, pairing]
      have h3 : pairing P u (fun _ : Terminal d n => (0 : Volt m)) = 0 := by simp [pairing]
      have h4 : pairing T (fun x => u x + c • G x.point (u x + v)) u = energy T z + c * X := by
        have e1 : ∀ x, u x + v = z x := fun x => by rw [hu, sub_add_cancel]
        simp only [e1]
        rw [N1.pairing_add_left, N1.pairing_smul_left, funext hu, N1.pairing_sub_const_left hT,
          N1.pairing_sub_const_right hT, N1.pairing_sub_const_right hT, hX]
        rfl
      rw [h2, h3, h4] at h1
      have h5 := mul_nonneg hb (areaNormSq_nonneg u)
      linear_combination h1 + h5
    have h1 := key (1 / 4) (by norm_num)
    have h2 := key (-(1 / 4)) (by norm_num)
    rw [← hX, ← hv, abs_le]
    have h3 := sq_nonneg (δ - ‖v‖)
    have h4 := sq_nonneg δ
    have h5 := sq_nonneg ‖v‖
    constructor
    · linear_combination 4 * h1 + h3 / 4 + 7 / 2 * h4 + 7 / 2 * h5
    · linear_combination 4 * h2 + h3 / 4 + 7 / 2 * h4 + 7 / 2 * h5
  · -- (14)
    have h1 := h 1 ⟨fun x => e (z x - areaMean z), fun x => e (f x - areaMean f), fun _ _ => 0, 0⟩
      ⟨hmean z, hmean f, le_rfl, isTest_zero hκ le_rfl⟩
    simp only [load_eq, ReductionTest.bias, add_zero] at h1
    have h2 : energy P (fun x => e (z x - areaMean z)) = energy P z := by
      rw [energy, N1.pairing_isometry, N1.pairing_sub_const_left hP,
        N1.pairing_sub_const_right hP]
      rfl
    have h3 : pairing P (fun x => e (f x - areaMean f)) (fun x => e (z x - areaMean z))
        = pairing P f z := by
      rw [N1.pairing_isometry, N1.pairing_sub_const_left hP, N1.pairing_sub_const_right hP]
    have h4 : pairing T (fun x => e (f x - areaMean f) + e (z x - areaMean z))
        (fun x => e (f x - areaMean f)) = energy T f + pairing T z f := by
      rw [N1.pairing_add_left, N1.pairing_isometry, N1.pairing_isometry,
        N1.pairing_sub_const_left hT, N1.pairing_sub_const_right hT,
        N1.pairing_sub_const_left hT, N1.pairing_sub_const_right hT]
      rfl
    rw [h2, h3, h4] at h1
    have h5 := mul_nonneg hb (areaNormSq_nonneg fun x => e (f x - areaMean f))
    linear_combination h1 + h5

end HDHC
