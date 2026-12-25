module

public import HDHC.Defs.Three.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The exponents of the two ratios

Helper of the target `ComparisonRatios.Stmt`: the inequality for `H_l / V_S` between real numbers.
Here `x = 2K`, `u = U`, `z = Z`, `mu`, `mz` are the norms of the two matrices and `D0`, `D` the
determinants of their roots.
-/

public section

namespace HDHC.ThreeRatio

theorem threeGap_eq_mul {β : ℝ} (h : 1 / 2 < β) :
    threeGap β = (β - 1 / 2) * (1 - 1 / (2 * β)) := by
  have : β ≠ 0 := by linarith
  rw [threeGap]; field_simp

theorem threeRho_pos' {β : ℝ} (h : 1 / 2 < β) : 0 < threeRho β := by
  have h1 : 0 < β := by linarith
  have h2 : 0 < β - 1 / 2 := by linarith
  unfold threeRho threeGap
  positivity

theorem threeRho_lt {β : ℝ} (h : 1 / 2 < β) : threeRho β < β - 1 / 2 := by
  have h1 : 0 < β := by linarith
  have h2 : 0 < β - 1 / 2 := by linarith
  rw [threeRho, threeGap_eq_mul h]
  have : 1 / (2 * β) > 0 := by positivity
  nlinarith

variable {x u z mz β ρ E C₁ : ℝ}

/-- `√m_Z` from the lower bound of `S_Z`. -/
private theorem sqrt_le_of_radius {s : ℝ} (hx : 0 < x) (hu : 0 < u) (hmz : 0 < mz)
    (hs : s = x ^ E * z ^ (β + 1 / 2) * mz ^ (-(1 / 2) : ℝ))
    (h1 : x ^ (-C₁) * u ^ (1 / 2 - ρ) ≤ s) :
    √mz ≤ x ^ (E + C₁) * z ^ (β + 1 / 2) * u ^ (ρ - 1 / 2) := by
  have eA : s * √mz = x ^ E * z ^ (β + 1 / 2) := by
    rw [hs, mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hmz]; norm_num
  have h2 : x ^ (-C₁) * u ^ (1 / 2 - ρ) * √mz ≤ x ^ E * z ^ (β + 1 / 2) := by
    rw [← eA]; gcongr
  have a1 : x ^ C₁ * x ^ (-C₁) = 1 := by rw [← Real.rpow_add hx]; simp
  have a2 : u ^ (ρ - 1 / 2) * u ^ (1 / 2 - ρ) = 1 := by rw [← Real.rpow_add hu]; simp
  calc √mz = (x ^ C₁ * x ^ (-C₁)) * (u ^ (ρ - 1 / 2) * u ^ (1 / 2 - ρ)) * √mz := by
        rw [a1, a2]; ring
    _ = (x ^ C₁ * u ^ (ρ - 1 / 2)) * (x ^ (-C₁) * u ^ (1 / 2 - ρ) * √mz) := by ring
    _ ≤ (x ^ C₁ * u ^ (ρ - 1 / 2)) * (x ^ E * z ^ (β + 1 / 2)) := by gcongr
    _ = _ := by rw [Real.rpow_add hx]; ring

/-- `H_l / V_S ≤ (2K)^C U^{2ρ + 2κ - c_β}`. -/
theorem ratio_core {s r D D0 mu t l κ C' : ℝ} (hx : 2 < x) (hu : 1 ≤ u) (hz : 1 ≤ z)
    (hmz : 0 < mz) (hmu : 0 < mu) (hD0 : 0 < D0) (hD1 : 0 < D) (hβ : 1 / 2 < β) (hρ : 0 < ρ)
    (hκ : 0 < κ) (hρβ : ρ < β - 1 / 2)
    (hr : r = x ^ E * u ^ (β + 1 / 2) * mu ^ (-(1 / 2) : ℝ))
    (hs : s = x ^ E * z ^ (β + 1 / 2) * mz ^ (-(1 / 2) : ℝ))
    (hD : D / D0 ≤ x ^ C' * √(mz / mu))
    (h1 : x ^ (-C₁) * u ^ (1 / 2 - ρ) ≤ s) (h3 : z ≤ u ^ (1 / (2 * β))) (hrU : u ^ β ≤ r)
    (hl1 : u ^ (1 / 2 + ρ) ≤ l) (hl2 : l ≤ 2 * u ^ (1 / 2 + ρ))
    (ht1 : u * r ^ 2 * u ^ (2 * κ) ≤ t) (ht2 : t ≤ 2 * (u * r ^ 2 * u ^ (2 * κ))) :
    x ^ C₁ * D * (l ^ 3 + t * l / z) / (r ^ 3 * D0) ≤
      x ^ (C' + 2 * C₁ + 5) * u ^ (2 * ρ + 2 * κ - (β - 1 / 2) * (1 - 1 / (2 * β))) := by
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < u := by linarith
  have hz0 : 0 < z := by linarith
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hu0 _) hrU
  have hl0 : 0 < l := lt_of_lt_of_le (Real.rpow_pos_of_pos hu0 _) hl1
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht1
  have hβ0 : 0 < β := by linarith
  have eB : r * √mu = x ^ E * u ^ (β + 1 / 2) := by
    rw [hr, mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hmu]; norm_num
  have sA := sqrt_le_of_radius (ρ := ρ) hx0 hu0 hmz hs h1
  have sC : D / (r * D0) ≤ x ^ (C' + C₁) * z ^ (β + 1 / 2) * u ^ (ρ - β - 1) := by
    have hmus : 0 < √mu := Real.sqrt_pos.2 hmu
    calc D / (r * D0) = D / D0 / r := by field_simp
      _ ≤ x ^ C' * √(mz / mu) / r := by gcongr
      _ = x ^ C' * √mz / (r * √mu) := by rw [Real.sqrt_div hmz.le]; field_simp
      _ ≤ x ^ C' * (x ^ (E + C₁) * z ^ (β + 1 / 2) * u ^ (ρ - 1 / 2)) / (r * √mu) := by gcongr
      _ = _ := by
          have a1 : x ^ (E + C₁) = x ^ E * x ^ C₁ := Real.rpow_add hx0 _ _
          have a2 : u ^ (ρ - 1 / 2) = u ^ (ρ - β - 1) * u ^ (β + 1 / 2) := by
            rw [← Real.rpow_add hu0]; congr 1; ring
          have : x ^ E ≠ 0 := by positivity
          have : u ^ (β + 1 / 2) ≠ 0 := by positivity
          rw [eB, a1, a2, Real.rpow_add hx0 C' C₁]
          field_simp
  have sl : z * l ^ 2 ≤ 4 * t := by
    have b1 : l ^ 2 ≤ 4 * u ^ (1 + 2 * ρ) := by
      have : (u ^ (1 / 2 + ρ)) ^ 2 = u ^ (1 + 2 * ρ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; congr 1; push_cast; ring
      calc l ^ 2 ≤ (2 * u ^ (1 / 2 + ρ)) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, this]; norm_num
    have b2 : (u ^ β) ^ 2 = u ^ (2 * β) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; congr 1; push_cast; ring
    have b3 : u ^ (1 / (2 * β) + (1 + 2 * ρ)) ≤ u ^ (1 + 2 * β) := by
      have : 1 / (2 * β) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)
    calc z * l ^ 2 ≤ u ^ (1 / (2 * β)) * (4 * u ^ (1 + 2 * ρ)) := by gcongr
      _ = 4 * u ^ (1 / (2 * β) + (1 + 2 * ρ)) := by
          rw [Real.rpow_add hu0 (1 / (2 * β))]; ring
      _ ≤ 4 * u ^ (1 + 2 * β) := by linarith
      _ = 4 * (u * (u ^ β) ^ 2 * 1) := by rw [Real.rpow_add hu0, Real.rpow_one, b2]; ring
      _ ≤ 4 * (u * r ^ 2 * u ^ (2 * κ)) := by
          gcongr
          exact Real.one_le_rpow hu (by positivity)
      _ ≤ 4 * t := by gcongr
  have sD : l ^ 3 + t * l / z ≤ 20 * r ^ 2 * u ^ (3 / 2 + ρ + 2 * κ) / z := by
    have b1 : l ^ 3 ≤ 4 * (t * l / z) := by
      rw [← mul_div_assoc, le_div_iff₀ hz0]
      nlinarith
    have b2 : t * l ≤ 4 * r ^ 2 * u ^ (3 / 2 + ρ + 2 * κ) := by
      calc t * l ≤ 2 * (u * r ^ 2 * u ^ (2 * κ)) * (2 * u ^ (1 / 2 + ρ)) := by gcongr
        _ = 4 * r ^ 2 * (u ^ (1 : ℝ) * u ^ (2 * κ) * u ^ (1 / 2 + ρ)) := by
            rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]; congr 2; ring
    calc l ^ 3 + t * l / z ≤ 5 * (t * l / z) := by linarith
      _ ≤ 5 * (4 * r ^ 2 * u ^ (3 / 2 + ρ + 2 * κ) / z) := by gcongr
      _ = _ := by ring
  have c20 : (20 : ℝ) ≤ x ^ (5 : ℝ) := by
    calc (20 : ℝ) ≤ 2 ^ (5 : ℝ) := by norm_num
      _ ≤ x ^ (5 : ℝ) := by gcongr
  have hz' : z ^ (β - 1 / 2) ≤ (u ^ (1 / (2 * β))) ^ (β - 1 / 2) :=
    Real.rpow_le_rpow hz0.le h3 (by linarith)
  calc x ^ C₁ * D * (l ^ 3 + t * l / z) / (r ^ 3 * D0)
      = x ^ C₁ * (D / (r * D0)) * ((l ^ 3 + t * l / z) / r ^ 2) := by field_simp
    _ ≤ x ^ C₁ * (x ^ (C' + C₁) * z ^ (β + 1 / 2) * u ^ (ρ - β - 1)) *
        ((20 * r ^ 2 * u ^ (3 / 2 + ρ + 2 * κ) / z) / r ^ 2) := by gcongr
    _ = 20 * x ^ (C' + 2 * C₁) * z ^ (β - 1 / 2) * u ^ (2 * ρ + 2 * κ + 1 / 2 - β) := by
        have a1 : x ^ (C' + 2 * C₁) = x ^ C₁ * x ^ (C' + C₁) := by
          rw [← Real.rpow_add hx0]; congr 1; ring
        have a2 : z ^ (β + 1 / 2) = z ^ (β - 1 / 2) * z := by
          conv_rhs => rw [← Real.rpow_one z, ← Real.rpow_mul hz0.le, one_mul]
          rw [← Real.rpow_add hz0]; congr 1; ring
        have a3 : u ^ (2 * ρ + 2 * κ + 1 / 2 - β) =
            u ^ (ρ - β - 1) * u ^ (3 / 2 + ρ + 2 * κ) := by
          rw [← Real.rpow_add hu0]; congr 1; ring
        rw [a1, a2, a3]
        field_simp
    _ ≤ x ^ (5 : ℝ) * x ^ (C' + 2 * C₁) * (u ^ (1 / (2 * β))) ^ (β - 1 / 2) *
        u ^ (2 * ρ + 2 * κ + 1 / 2 - β) := by gcongr
    _ = _ := by
        rw [← Real.rpow_mul hu0.le, ← Real.rpow_add hx0, mul_assoc, ← Real.rpow_add hu0]
        congr 2
        · ring
        · field_simp
          ring

end HDHC.ThreeRatio
