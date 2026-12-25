module

public import HDHC.Statements.CellFour.NodeTestsBound
import HDHC.Proofs.Network.ReductionTestsSuffice.Constants

/-!
# Proof of `NodeTestsBound.Stmt`

The test of a vertex `q` has `f_c` the coordinate voltage of `q` minus its area mean over the
terminals, `f_h = 0`, `G = 0` and `δ = 0`; its voltage is `-2 f_c`. The load of a network `T` is
then `-T q q`, and the parent load of `T` is at most `128 T q q`.
-/

@[expose] public section

open Matrix

namespace HDHC

private theorem NodeTestsBound.energy_single {X : Type*} [Fintype X] [DecidableEq X]
    (Λ : Matrix X X ℝ) (x : X) :
    energy Λ (Pi.single x (1 : ℝ) : X → ℝ) = Λ x x := by
  rw [energy, pairing_eq_dotProduct, mulVec_single_one, single_one_dotProduct]
  rfl

/-- The test of a vertex, built on a voltage `u` with one component whose terminal values have area
mean zero. -/
private theorem NodeTestsBound.isAdmissible {d n b N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (k : ℕ)
    (u : RefinedVertex d n b N → Volt 1) (hu : areaMean (onTerminals u) = 0) :
    (⟨u, fun _ => 0, fun _ _ => 0, Fin.elim0, 0⟩ : NodeTest d n b N 1 0).IsAdmissible κ k where
  mean := hu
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
  eq_zero := fun _ _ => rfl
  isMultiplier := fun α => α.elim0

theorem NodeTestsBound.proof : NodeTestsBound.Stmt := by
  intro d n b N hd ι C₀ B t ti hB _ hti P Mm
  classical
  obtain ⟨e⟩ := N1.exists_scalar_isometry
  obtain ⟨c, hc⟩ : ∃ c : RefinedVertex d n b N → RefinedVertex d n b N → ℝ, ∀ q y,
      c q y = (Pi.single q (1 : ℝ) : RefinedVertex d n b N → ℝ) y
        - areaMean (onTerminals (Pi.single q (1 : ℝ) : RefinedVertex d n b N → ℝ)) :=
    ⟨_, fun _ _ => rfl⟩
  have hmean : ∀ q, areaMean (onTerminals fun y => e (c q y)) = 0 := by
    intro q
    have h1 : onTerminals (c q) = fun x => onTerminals
        (Pi.single q (1 : ℝ) : RefinedVertex d n b N → ℝ) x
        - areaMean (onTerminals (Pi.single q (1 : ℝ) : RefinedVertex d n b N → ℝ)) := by
      funext x
      exact hc q _
    change areaMean (fun x => e (onTerminals (c q) x)) = 0
    rw [N1.areaMean_isometry, h1, areaMean_sub, areaMean_const hd, sub_self, map_zero]
  -- the energy of the voltage of `q` is the diagonal entry
  have henergy : ∀ T : RefinedMap d n b N, IsNetwork T → ∀ q,
      pairing T (fun y => e (c q y)) (fun y => e (c q y)) = T q q := by
    intro T hT q
    rw [N1.pairing_isometry, funext (hc q), N1.pairing_sub_const_left hT,
      N1.pairing_sub_const_right hT]
    exact NodeTestsBound.energy_single T q
  have hdiag : ∀ T : RefinedMap d n b N, IsNetwork T → ∀ q, 0 ≤ T q q := by
    intro T hT q
    rw [← henergy T hT q]
    exact hT.energy_nonneg _
  obtain ⟨D, hD⟩ : ∃ D : RefinedVertex d n b N → NodeTest d n b N 1 0,
      ∀ q, D q = ⟨fun y => e (c q y), fun _ => 0, fun _ _ => 0, Fin.elim0, 0⟩ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : RefinedVertex d n b N → RefinedVertex d n b N → Volt 1,
      ∀ q y, w q y = (-2 : ℝ) • e (c q y) := ⟨_, fun _ _ => rfl⟩
  have hload : ∀ T : RefinedMap d n b N, IsNetwork T → ∀ q, (D q).load B (w q) T = -T q q := by
    intro T hT q
    have h1 : (fun y => e (c q y) + (-2 : ℝ) • e (c q y) + 0)
        = fun y => (-1 : ℝ) • e (c q y) := by
      funext y
      module
    have h2 : ∀ g : RefinedVertex d n b N → Volt 0, pairing T g (fun _ => 0) = 0 := by
      intro g
      simp [pairing]
    rw [hD, funext (hw q)]
    change pairing T (fun y => e (c q y) + (-2 : ℝ) • e (c q y) + 0) (fun y => e (c q y))
      + pairing T _ (fun _ => (0 : Volt 0)) = _
    rw [h1, h2, add_zero, N1.pairing_smul_left, henergy T hT, neg_one_mul]
  have hparent : ∀ T : RefinedMap d n b N, IsNetwork T → ∀ (s : ℝ) q,
      (D q).parentLoad s (w q) T = (128 - 2 * s) * T q q := by
    intro T hT s q
    have h1 : energy T (w q) = 4 * T q q := by
      rw [funext (hw q), energy, N1.pairing_smul_left, N1.pairing_smul_right, henergy T hT]
      ring
    have h2 : pairing T (D q).fc (w q) = -2 * T q q := by
      rw [hD, funext (hw q), N1.pairing_smul_right, henergy T hT]
    rw [NodeTest.parentLoad, h1, h2]
    ring
  have hdefect : ∀ q, (D q).defect B ≤ 0 := by
    intro q
    have h := mul_nonneg (inv_nonneg.2 hB) (areaNormSq_nonneg (onTerminals (D q).fc))
    have hδ : (D q).δ = 0 := by rw [hD]
    rw [NodeTest.defect, hδ]
    linear_combination h
  obtain ⟨β, hβ⟩ : ∃ β : RefinedVertex d n b N → ℝ,
      ∀ q, β q = parentBias C₀ t P Mm (D q) (w q) := ⟨_, fun _ => rfl⟩
  have hsum : ∀ q, 128 * |β q| ≤ ∑ q, 128 * |β q| := fun q =>
    Finset.single_le_sum (f := fun q => 128 * |β q|) (fun _ _ => by positivity)
      (Finset.mem_univ q)
  refine ⟨D, w, ∑ q, 128 * |β q|, fun q κ k hκ => ?_, fun q => ?_, fun T Tc hT hTc h1 h2 => ?_⟩
  · rw [hD]
    exact NodeTestsBound.isAdmissible hκ k _ (hmean q)
  · have h : onTerminals (w q) = fun x => (-2 : ℝ) • onTerminals (fun y => e (c q y)) x := by
      funext x
      exact hw q _
    have h' : areaMean (fun x => (-2 : ℝ) • onTerminals (fun y => e (c q y)) x)
        = (-2 : ℝ) • areaMean (onTerminals fun y => e (c q y)) := by
      simp only [areaMean, Finset.smul_sum, smul_comm (-2 : ℝ)]
    rw [h, h', hmean, smul_zero]
  have hTq : ∀ q, T q q ≤ |β q| := by
    intro q
    have h := h1 q
    rw [hload T hT, ← hβ] at h
    linear_combination h + hdefect q + le_abs_self (β q)
  refine ⟨fun q => ?_, fun i q => ?_⟩
  · have := hsum q
    have := abs_nonneg (β q)
    linarith [hTq q]
  · have h := h2 i q
    rw [hload (Tc i) (hTc i), hparent T hT] at h
    have h3 := mul_nonneg (hti i) (hdiag T hT q)
    have := hsum q
    linear_combination h + hdefect q + 2 * h3 + 128 * hTq q + this

end HDHC
