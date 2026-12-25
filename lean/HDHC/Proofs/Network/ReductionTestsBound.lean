module

public import HDHC.Statements.Network.ReductionTestsBound
import HDHC.Proofs.Network.ReductionTestsSuffice.Constants

/-!
# Proof of `ReductionTestsBound.Stmt`

Target: `ReductionTestsBound.Stmt`. The datum of the terminal `x` has `f` the centered indicator of
`x`, `z = -2 f`, `G = 0` and `δ = 0`.
-/

public section

open Matrix

namespace HDHC

/-- The datum of a terminal, built on a centered voltage `u` with one component. -/
private theorem isAdmissible_bound {d n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (u : Terminal d n → Volt 1) (hu : areaMean u = 0) :
    (⟨fun x => (-2 : ℝ) • u x, u, fun _ _ => 0, 0⟩ :
      ReductionTest d n 1).IsAdmissible κ where
  mean_z := by
    have h : areaMean (fun x => (-2 : ℝ) • u x) = (-2 : ℝ) • areaMean u := by
      simp only [areaMean, Finset.smul_sum, smul_comm (-2 : ℝ)]
    rw [h, hu, smul_zero]
  mean_f := hu
  nonneg := le_rfl
  isTest :=
    { isGradient := ⟨fun _ _ => 0, fun _ _ a => hasGradientAt_const a 0⟩
      lipschitz := fun x _ a b => by
        rw [sub_self, norm_zero]
        positivity
      spatial := fun x _ y _ a => by
        have := eucDist_nonneg x y
        rw [sub_self, norm_zero]
        positivity }

private theorem energy_indicator {X : Type*} [Fintype X] [DecidableEq X] (Λ : Matrix X X ℝ)
    (x : X) : energy Λ (Pi.single x (1 : ℝ) : X → ℝ) = Λ x x := by
  rw [energy, pairing_eq_dotProduct, mulVec_single_one, single_one_dotProduct]
  rfl

theorem ReductionTestsBound.proof : ReductionTestsBound.Stmt := by
  intro d n hd κ t b hκ ht hb P hP
  obtain ⟨e⟩ := N1.exists_scalar_isometry
  obtain ⟨c, hc⟩ : ∃ c : Terminal d n → Terminal d n → ℝ, ∀ x y,
      c x y = (Pi.single x (1 : ℝ) : Terminal d n → ℝ) y
        - areaMean (Pi.single x (1 : ℝ) : Terminal d n → ℝ) := ⟨_, fun _ _ => rfl⟩
  have hmean : ∀ x, areaMean (fun y => e (c x y)) = 0 := by
    intro x
    rw [N1.areaMean_isometry, funext (hc x), areaMean_sub, areaMean_const hd, sub_self, map_zero]
  refine ⟨fun x => ⟨fun y => (-2 : ℝ) • e (c x y), fun y => e (c x y), fun _ _ => 0, 0⟩,
    fun x => isAdmissible_bound hκ _ (hmean x), fun T hT h x => ?_⟩
  have henergy : ∀ Λ : CellMap d n, IsNetwork Λ →
      pairing Λ (fun y => e (c x y)) (fun y => e (c x y)) = Λ x x := by
    intro Λ hΛ
    rw [N1.pairing_isometry, funext (hc x), N1.pairing_sub_const_left hΛ,
      N1.pairing_sub_const_right hΛ]
    exact energy_indicator Λ x
  have hload : ReductionTest.load (⟨fun y => (-2 : ℝ) • e (c x y), fun y => e (c x y),
      fun _ _ => 0, 0⟩ : ReductionTest d n 1) T = -T x x := by
    have h1 : (fun y => e (c x y) + (-2 : ℝ) • e (c x y) + 0)
        = fun y => (-1 : ℝ) • e (c x y) := by
      funext y
      module
    change pairing T (fun y => e (c x y) + (-2 : ℝ) • e (c x y) + 0) (fun y => e (c x y)) = _
    rw [h1, N1.pairing_smul_left, henergy T hT, neg_one_mul]
  have hbias : ReductionTest.bias P t b (⟨fun y => (-2 : ℝ) • e (c x y), fun y => e (c x y),
      fun _ _ => 0, 0⟩ : ReductionTest d n 1) ≤ 128 * P x x := by
    have h1 : energy P (fun y => (-2 : ℝ) • e (c x y)) = 4 * P x x := by
      rw [energy, N1.pairing_smul_left, N1.pairing_smul_right, henergy P hP]
      ring
    have h2 : pairing P (fun y => e (c x y)) (fun y => (-2 : ℝ) • e (c x y)) = -2 * P x x := by
      rw [N1.pairing_smul_right, henergy P hP]
    have h3 : 0 ≤ P x x := by
      rw [← henergy P hP]
      exact hP.energy_nonneg _
    have h4 := mul_nonneg ht h3
    have h5 := mul_nonneg hb (areaNormSq_nonneg fun y => e (c x y))
    simp only [ReductionTest.bias, h1, h2]
    linear_combination 2 * h4 + h5
  have := h x
  rw [hload] at this
  linear_combination this + hbias

end HDHC
