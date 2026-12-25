module

public import HDHC.Statements.Three.ComparisonLevel
public import HDHC.Statements.Walk.LimitVoltage
import HDHC.Defs.SanityLinear
import HDHC.Proofs.Three.Compact
import HDHC.Proofs.Three.ComparisonLevel.LowerBound

/-!
# The comparison level of the hitting bound

Target `ComparisonLevel.Stmt`. The level is the one of largest `U` in the chain whose radius is at
most `√U`. That `S_1` is small needs (6.22) from below, whose solutions come from
`LimitVoltage.Stmt`.
-/

public section

open Matrix MeasureTheory

namespace HDHC

/-- AC20a from the limit voltage. -/
theorem ComparisonLevel.proof_of (hlim : LimitVoltage.Stmt) : ComparisonLevel.Stmt := by
  classical
  intro d 𝔟 E₀ β N c E hd h2000 hE hβ hN hc hEE
  have hP1 : (1 : ℝ) ≤ 𝔟.compare := le_trans (by norm_num) h2000
  obtain ⟨C₀, hC₀, hlow⟩ := ThreeRatio.exists_le_opNorm_M hlim d 𝔟 c hd hP1 hc
  obtain ⟨C₂, hC₂, htwo⟩ := hE.two_levels (1 / 2) c 1 (by norm_num) le_rfl hc
  have hE0 : 0 ≤ E := (hE.nonneg _ _).trans hEE
  refine ⟨2 * E + C₀ + C₂ + 1, by positivity, fun n S _ _ V K hn hK hV G hG hR hU => ?_⟩
  have hx1 : 1 < 2 * K := by linarith
  have hx0 : 0 < 2 * K := by linarith
  have hh := hβ.half_lt
  have hβ0 : 0 < β := by linarith
  set u := (G 0).U with hu'
  have hu : 1 < u := lt_of_lt_of_le (Real.one_lt_rpow hx1 (by positivity)) hU
  have hu0 : 0 < u := by linarith
  have hN0 : N ≠ 0 := by
    rintro rfl
    norm_num at hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  -- the first index of the chain (the largest level) with radius at most `√u`
  let P : ℕ → Prop := fun j => j ≤ N ∧ (G j).radius β (1 / 2) E K ≤ √u
  have hP : ∃ j, P j := by
    refine ⟨N, le_rfl, ?_⟩
    have h1 : (G N).U = 1 := by rw [(hG N le_rfl).1, div_self hNr.ne']; simp
    have h2 := hlow n S V K hK hV (G N) (hG N le_rfl).2
    have h3 : opNorm (G N).M ^ (-(1 / 2) : ℝ) ≤ (2 * K) ^ (C₀ / 2) := by
      calc opNorm (G N).M ^ (-(1 / 2) : ℝ) ≤ ((2 * K) ^ (-C₀)) ^ (-(1 / 2) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by norm_num)
        _ = _ := by rw [← Real.rpow_mul hx0.le]; congr 1; ring
    calc (G N).radius β (1 / 2) E K = (2 * K) ^ E * opNorm (G N).M ^ (-(1 / 2) : ℝ) := by
          rw [Level.radius, h1]; simp
      _ ≤ (2 * K) ^ E * (2 * K) ^ (C₀ / 2) := by gcongr
      _ = ((2 * K) ^ (2 * E + C₀)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_mul hx0.le]; congr 1; ring
      _ ≤ u ^ (1 / 2 : ℝ) := by
          gcongr
          exact (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)).trans hU
      _ = √u := (Real.sqrt_eq_rpow u).symm
  obtain ⟨hj1, hj2⟩ := Nat.find_spec hP
  set j := Nat.find hP with hj
  have h0 : ¬ P 0 := by
    rintro ⟨-, h⟩
    have h1 := (hE.one_level β (1 / 2) c E hβ hc hEE n S V K hn hK hV (G 0)
      (hG 0 (Nat.zero_le _)).2).1
    have h2 : √u < u ^ β := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_lt_rpow_of_exponent_lt hu hh
    linarith
  have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => h0 (h ▸ Nat.find_spec hP)
  have hlt : √u < (G (j - 1)).radius β (1 / 2) E K := by
    have h1 := Nat.find_min hP (Nat.sub_lt hj0 one_pos : j - 1 < j)
    by_contra h
    exact h1 ⟨by omega, not_lt.1 h⟩
  have hL := (hG j hj1).2
  have hL' := (hG (j - 1) (by omega)).2
  have hred : IsReduction V 𝔟.compare (G j) (G (j - 1)) := by
    have h := hR (j - 1) (by omega)
    rwa [Nat.sub_add_cancel hj0] at h
  have t1 := (htwo β E hβ hEE n S V K hn hK hV (G (j - 1)) (G j) hL' ⟨G j, hL, hred, rfl⟩).1
  have hs0 : 0 < (G (j - 1)).radius β (1 / 2) E K := lt_of_le_of_lt (Real.sqrt_nonneg _) hlt
  have e1 : (G j).U / (G (j - 1)).U = u ^ (-(1 / N) : ℝ) := by
    rw [(hG j hj1).1, (hG (j - 1) (by omega)).1, ← Real.rpow_sub hu0]
    congr 1
    rw [Nat.cast_sub hj0]; push_cast; field_simp; ring
  rw [e1, le_div_iff₀ hs0, ← Real.rpow_mul hu0.le] at t1
  have hb4 := hβ.le_four
  refine ⟨j, hj0, hj1, ?_, hj2, ?_⟩
  · have hρ : (1 / N : ℝ) * (β + 1 / 2) ≤ threeRho β := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hNr]
      linarith
    refine le_trans ?_ t1
    calc (2 * K) ^ (-(2 * E + C₀ + C₂ + 1)) * u ^ (1 / 2 - threeRho β)
        ≤ (2 * K) ^ (-C₂) * u ^ (-(1 / N) * (β + 1 / 2) + 1 / 2) := by
          gcongr
          · exact hx1.le
          · linarith
          · exact hu.le
          · linarith
      _ = (2 * K) ^ (-C₂) * u ^ (-(1 / N) * (β + 1 / 2)) * √u := by
          rw [Real.rpow_add hu0, Real.sqrt_eq_rpow]; ring
      _ ≤ _ := by gcongr
  · have h1 := (hE.one_level β (1 / 2) c E hβ hc hEE n S V K hn hK hV (G j) hL).1.trans hj2
    have hz := hL.one_le
    calc (G j).U = ((G j).U ^ β) ^ (1 / β) := by
          rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hβ0.ne', Real.rpow_one]
      _ ≤ (√u) ^ (1 / β) := by gcongr
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu0.le]; congr 1; field_simp

end HDHC
