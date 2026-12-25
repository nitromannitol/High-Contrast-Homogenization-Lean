module

public import HDHC.Statements.Cell.RobinClass
public import HDHC.Statements.Cell.RobinMean
public import HDHC.Statements.Cell.NonlinearTest
public import HDHC.Proofs.Cell.PatchTests.Network

/-!
# `RobinClass`, `(4.1)_R`: the Robin map of a cell is in the class

Target `HDHC.RobinClass.Stmt`, from the statements `RobinMean`, `NonlinearTest`, `RobinNetwork`,
`CellContacts` as hypotheses.

Node `(4.1)_R`.
-/

public section

open Matrix

namespace HDHC

open PatchTestsAux

/-- `(4.1)_R` follows from `(3.3)`, `(3.10)_0`, R1 and D2.4. -/
theorem RobinClass.proof_of (hM : RobinMean.Stmt) (hT : NonlinearTest.Stmt)
    (hN : RobinNetwork.Stmt) (hC : CellContacts.Stmt) : RobinClass.Stmt := by
  intro d hd γ h0 h1
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c₁, hc₁, hM⟩ := hM d hd γ h0 h1
  obtain ⟨c₂, hc₂, hT⟩ := hT d hd γ h0 h1
  refine ⟨max c₁ c₂, hc₁.trans (le_max_left _ _), ?_⟩
  intro ρ H hρ hH z a hB n hn Λ hΛ B hBc
  obtain ⟨hNet, -⟩ := robin_isNetwork hN hC a z hΛ
  have hP : IsNetwork (ρ • Λ) := hNet.smul (by linarith)
  set c := max c₁ c₂
  have hc : 1 ≤ c := hc₁.trans (le_max_left _ _)
  have hHc : H ≤ H ^ c := by
    conv_lhs => rw [← Real.rpow_one H]
    exact Real.rpow_le_rpow_of_exponent_le hH hc
  have hB1 : c₁ * H ≤ B :=
    le_trans (mul_le_mul (le_max_left _ _) hHc (by linarith) (by linarith)) hBc
  have hB2 : c₂ * H ^ c₂ ≤ B :=
    le_trans (mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_le hH (le_max_right _ _)) (by positivity) (by linarith)) hBc
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hB1
  refine ⟨hP, fun v => (hM ρ H hρ hH z a hB n hn Λ hΛ v).trans
    (mul_le_mul_of_nonneg_right hB1 (hP.energy_nonneg v)), ?_⟩
  intro m v δ G hδ hG
  set E := energy (ρ • Λ) v with hE
  have hE0 : 0 ≤ E := hP.energy_nonneg v
  set w : Terminal d n → Volt m := fun x => v x - areaMean v with hw
  have hwE : energy (ρ • Λ) w = E := energy_sub_const hP v _
  have hw0 : areaMean w = 0 := by
    rw [hw, areaMean_sub v (fun _ => areaMean v), areaMean_const (by omega), sub_self]
  set M := √E + ‖areaMean v‖ + δ with hMdef
  have key := hT ρ H hρ hH z a hB n hn Λ hΛ m w M 1 (B * ρ)⁻¹ (fun x s => G x (s + areaMean v))
    hw0 (by rw [hwE]; have := norm_nonneg (areaMean v); linarith) zero_le_one (by positivity)
    { isGradient := by
        obtain ⟨Φ, hΦ⟩ := hG.isGradient
        refine ⟨fun x s => Φ x (s + areaMean v), fun x hx s => ?_⟩
        have h2 := (hΦ x hx (s + areaMean v)).hasFDerivAt
        have h3 := h2.comp s ((hasFDerivAt_id s).add_const (areaMean v))
        rw [ContinuousLinearMap.comp_id] at h3
        exact h3
      lipschitz := fun x hx s t => by
        have := hG.lipschitz x hx (s + areaMean v) (t + areaMean v)
        simpa using this
      spatial := fun x hx y hy s => by
        refine (hG.spatial x hx y hy (s + areaMean v)).trans ?_
        have h4 : δ + ‖s + areaMean v‖ ≤ M + ‖s‖ := by
          have := norm_add_le s (areaMean v)
          have := Real.sqrt_nonneg E
          linarith
        exact mul_le_mul_of_nonneg_left h4 (mul_nonneg (by positivity) (eucDist_nonneg _ _)) }
  rw [hwE] at key
  have e1 : pairing (ρ • Λ) (fun x => G x.point (w x + areaMean v)) w =
      pairing (ρ • Λ) (fun x => G x.point (v x)) v := by
    simp only [hw, sub_add_cancel]
    exact pairing_sub_const_right hP _ v _
  rw [e1] at key
  refine key.trans ?_
  have hsq : √E ≤ M := by have := norm_nonneg (areaMean v); linarith
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg E).trans hsq
  have h5 : c₂ * H ^ c₂ * ρ * (B * ρ)⁻¹ * M * √E ≤ M ^ 2 := by
    have h6 : c₂ * H ^ c₂ * ρ * (B * ρ)⁻¹ ≤ 1 := by
      rw [mul_assoc, mul_inv, show c₂ * H ^ c₂ * (ρ * (B⁻¹ * ρ⁻¹)) = c₂ * H ^ c₂ * B⁻¹ by
        field_simp]
      exact mul_inv_le_one_of_le₀ hB2 hBpos.le
    calc _ ≤ 1 * M * √E := by gcongr
      _ ≤ 1 * M * M := by gcongr
      _ = M ^ 2 := by ring
  have hss := Real.sq_sqrt hE0
  nlinarith [sq_nonneg (√E - ‖areaMean v‖), sq_nonneg (√E - δ), sq_nonneg (‖areaMean v‖ - δ)]

end HDHC
