module

public import HDHC.Statements.Walk.StationaryCancellation
public import HDHC.Proofs.Walk.StationaryCancellation.Pairs

/-!
# Stationary cancellation: proof

Target `HDHC.StationaryCancellation.Stmt`. It takes the statement of integration by parts
`StationaryParts` as a hypothesis.

The pairing of a stationary pair with a current field has the mean `p · 𝔼 j_{C_0}`: approximate the
voltage by `p · x + ψ_n` and integrate `ψ_n` by parts. For the uniqueness apply this to the
difference of the two solutions, which has slope zero: its energy has mean zero, so it is constant
on the cell `C_0`, hence on every cell by stationarity.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

open WalkW10 in
theorem StationaryCancellation.proof_of (hsp : StationaryParts.Stmt) :
    StationaryCancellation.Stmt := by
  intro d s hd n S _ _ E K U hK hU hE
  refine ⟨fun p p' u u' h h' hX hY => ?_, fun p u u' hu hu' => ?_⟩
  · obtain ⟨h1, h2⟩ := pairing_mean hsp hd hK hU hE hX hY
    exact ⟨integral_cellSlope hsp hd hK hU hE hX, h1, h2⟩
  have hZ := isStationaryPair_add hu (isStationaryPair_smul hu' (-1) (-1))
  set v : Sample d S → Contact d n → ℝ := u + (-1 : ℝ) • u' with hv
  obtain ⟨hint, hmean⟩ := pairing_mean hsp hd hK hU hE hZ hZ
  have h0 : p + (-1 : ℝ) • p = 0 := by rw [neg_one_smul, add_neg_cancel]
  have hsU : (0 : ℝ) < √U := Real.sqrt_pos.2 (by linarith)
  have hJ : ∀ x, pairPairing (cellVolt (v x) 0)
      ((E.physCurrent U u + (-1 : ℝ) • E.physCurrent U u') x 0) (cellVolt (v x) 0)
      ((E.physCurrent U u + (-1 : ℝ) • E.physCurrent U u') x 0) =
        2 * √U * energy (E.field x 0) (cellVolt (v x) 0) := by
    intro x
    have h1 : (E.physCurrent U u + (-1 : ℝ) • E.physCurrent U u') x 0 =
        √U • (E.field x 0 *ᵥ cellVolt (v x) 0) := by
      have h2 : cellVolt (v x) 0 = cellVolt (u x) 0 + (-1 : ℝ) • cellVolt (u' x) 0 := rfl
      rw [h2, mulVec_add, mulVec_smul, smul_add, smul_comm]
      rfl
    rw [h1, energy, pairing_eq_dotProduct, pairPairing,
      dotProduct_comm (√U • (E.field x 0 *ᵥ cellVolt (v x) 0)), dotProduct_smul, smul_eq_mul]
    ring
  simp only [hJ] at hint hmean
  have hzero : ∫ x, 2 * √U * energy (E.field x 0) (cellVolt (v x) 0) ∂E.law = 0 := by
    rw [hmean, h0]
    simp [vecDot]
  have hnn : 0 ≤ᵐ[E.law] fun x => 2 * √U * energy (E.field x 0) (cellVolt (v x) 0) := by
    filter_upwards [hE.isNetworkField] with x hx
    exact mul_nonneg (by positivity) ((hx.regular 0).isNetwork.energy_nonneg _)
  have h1 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 hzero
  have hconst : ∀ᵐ x ∂E.law, ∀ a b, v x (glue 0 a) = v x (glue 0 b) := by
    filter_upwards [h1, hE.isNetworkField] with x hx hN a b
    have h2 : energy (E.field x 0) (cellVolt (v x) 0) = 0 :=
      (mul_eq_zero.1 hx).resolve_left (by positivity)
    exact (hN.regular 0).isIrreducible _ h2 a b
  have hall : ∀ᵐ x ∂E.law, ∀ z a b, v x (glue z a) = v x (glue z b) := by
    rw [ae_all_iff]
    intro z
    filter_upwards [(measurePreserving_shiftSample hE z).quasiMeasurePreserving.ae hconst,
      hZ.volt_diff z] with x hx hd' a b
    have h2 := hd' (glue 0 a) (glue 0 b)
    rw [WalkW7.shiftContact_glue, WalkW7.shiftContact_glue, zero_add, hx a b, sub_self] at h2
    linarith
  filter_upwards [hall] with x hx y y'
  have h2 := const_of_cellVolt_const hd hx y y'
  simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
  linarith

end HDHC
