module

public import HDHC.Defs.Three.Tests
public import HDHC.Proofs.Three.EllipsoidExit.Geometry

/-!
# The size of the ellipsoid of a level

Helpers of `HDHC.EllipsoidExit.Stmt` and `HDHC.TripRegion.Stmt`: items 1 and 5 of C1a as bounds for
the radius `S_U`, the norm of `S_U A_U` and the eigenvalues of `A_U`.
-/

public section

open Matrix
open scoped ENNReal

namespace HDHC.H4

/-- `‖S_U A_U‖ ≤ (2KU)^q` with `q` depending on `d`, the base and `(e, c, E)`. -/
theorem exists_opNorm_L_le {d : ℕ} {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ} {β e c E : ℝ}
    (hth : IsThreshold d 𝔟 E₀) (hsh : IsShape β e) (hc : 1 ≤ c) (hE : E₀ e c ≤ E) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (V : CellEnv d S) (K : ℝ), 1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S,
      IsLevel V c F → opNorm (F.L β e E K) ≤ (2 * K * F.U) ^ q := by
  obtain ⟨C, hC0, hC⟩ := hth.two_levels e c 0 hsh.quarter_le hsh.le_half hc
  have hE0 : 0 ≤ E := (hth.nonneg e c).trans hE
  refine ⟨C + E + 5, by positivity, fun n S _ _ V K hn hK hV F hF => ?_⟩
  have h := (hC β E hsh hE n S V K hn hK hV F F hF rfl).2.2.2.2.2
  have hU := hF.one_le
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  refine h.trans ?_
  rw [Real.mul_rpow (by linarith : (0 : ℝ) ≤ 2 * K) (by linarith : (0 : ℝ) ≤ F.U)]
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K (by linarith))
    (Real.rpow_le_rpow_of_exponent_le hU ?_) (by positivity) (by positivity)
  have := hsh.le_four
  linarith

/-- `S_U ≥ 1` and `T_* = U S_U² ≥ U`. -/
theorem one_le_radius {d n : ℕ} {S : Type} [MeasurableSpace S] {F : Level d n S} {β e E K : ℝ}
    (hsh : IsShape β e) (hU : 1 ≤ F.U) (h : F.U ^ β ≤ F.radius β e E K) :
    1 ≤ F.radius β e E K ∧ F.U ≤ F.U * F.radius β e E K ^ 2 := by
  have hβ : 0 ≤ β := by
    have := hsh.half_lt
    linarith
  have h1 : 1 ≤ F.radius β e E K := (Real.one_le_rpow hU hβ).trans h
  exact ⟨h1, le_mul_of_one_le_right (by linarith) (one_le_pow₀ h1)⟩

/-- `2 ≤ 2KU ≤ T = (2KU)^M`. -/
theorem two_le_timeBound {K U M : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hM : 1 ≤ M) :
    2 ≤ 2 * K * U ∧ 2 * K * U ≤ (2 * K * U) ^ M := by
  have h1 : 2 ≤ 2 * K * U := by
    have : 1 ≤ K * U := one_le_mul_of_one_le_of_one_le hK.le hU
    linarith
  exact ⟨h1, Real.self_le_rpow_of_one_le (by linarith) hM⟩

end HDHC.H4
