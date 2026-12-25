module

public import HDHC.Proofs.Cell.PatchPairing.Geometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The arithmetic of the estimate of one layer

For `LayerFlux.Stmt`: the powers of the side `s` of a cube, and the bounds for the sums over one
generation.
-/

@[expose] public section

namespace HDHC.CellC.LayerFlux

/-- The generation of the nodes, of side `s`: `G` is the energy of the gradients, `S1` and `S2` are
the two sums of (3.16) and `P = s^{1-γ}`. -/
theorem first_bound {L s E ρ Hc H q P M rE cS G S1 S2 : ℝ} (hL : 0 ≤ L) (hs : 0 ≤ s)
    (hE : 0 ≤ E) (hρ : 0 ≤ ρ) (hHc : 0 ≤ Hc) (hH : 0 ≤ H) (hq : 0 ≤ q) (hP : 0 ≤ P)
    (hM : 0 ≤ M) (hrE : 0 ≤ rE) (hcS : 1 ≤ cS) (hG : G ≤ E / ρ)
    (h1 : s * S1 ≤ cS * H * P * M * rE) (h2 : S2 ≤ H * P * M * rE) :
    2 * L * s * G + Hc * q * (s * S1 + S2) ≤
      (cS + 2) * (L * s * E / ρ + Hc * H * q * P * M * rE) := by
  have e3 := mul_le_mul_of_nonneg_left hG (show 0 ≤ 2 * L * s by positivity)
  have e4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg hHc hq)
  refine (add_le_add e3 e4).trans ?_
  have h5 : 0 ≤ L * s * E / ρ := by positivity
  have h6 : 0 ≤ Hc * H * q * P * M * rE := by positivity
  have e : 2 * L * s * (E / ρ) + Hc * q * (cS * H * P * M * rE + H * P * M * rE) =
      2 * (L * s * E / ρ) + (cS + 1) * (Hc * H * q * P * M * rE) := by ring
  rw [e]
  linear_combination mul_nonneg (zero_le_one.trans hcS) h5 + h6

/-- From one generation to the next: `s` is the side of the smaller cubes, `h` the side of the
nodes, `t = (3/5)^{i+1}`, `Q = s^{1-γ/2}` and `P = h^{1-γ}`. -/
theorem step_bound {L h E ρ Hc H q P M rE cS A rd G S1 S2 s t Q : ℝ} (hL : 0 ≤ L)
    (hh : 0 ≤ h) (hE : 0 ≤ E) (hρ : 0 ≤ ρ) (hHc : 0 ≤ Hc) (hH : 0 ≤ H) (hq : 0 ≤ q)
    (hP : 0 ≤ P) (hM : 0 ≤ M) (hrE : 0 ≤ rE) (hrd : 0 ≤ rd) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hcS : 1 ≤ cS) (hA4 : 4 ≤ A) (hA6 : 6 * rd * (cS + 1) ≤ A) (hG : G ≤ E / ρ)
    (h1 : s * S1 ≤ cS * H * (Q * M * rE)) (h2 : s * S2 ≤ H * (Q * M * rE))
    (hsh : s ≤ h * t) (hQP : Q ≤ P * t) :
    4 * L * s * G + Hc * (6 * rd * q * (s * S1 + s * S2)) ≤
      A * (L * h * E / ρ + Hc * H * q * P * M * rE) * t := by
  have p1 : 4 * L * s * G ≤ A * (L * h * E / ρ) * t := by
    refine (mul_le_mul_of_nonneg_left hG (show 0 ≤ 4 * L * s by positivity)).trans ?_
    have h3 := mul_le_mul_of_nonneg_left hsh (show 0 ≤ 4 * L * (E / ρ) by positivity)
    have h4 := mul_le_mul_of_nonneg_right hA4 (show 0 ≤ L * h * E / ρ * t by positivity)
    linear_combination h3 + h4
  have p2 : Hc * (6 * rd * q * (s * S1 + s * S2)) ≤
      A * (Hc * H * q * P * M * rE) * t := by
    have hc1 : 0 ≤ cS + 1 := by linarith
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2)
      (show 0 ≤ Hc * (6 * rd * q) by positivity)
    have h4 := mul_le_mul_of_nonneg_left hQP
      (show 0 ≤ Hc * (6 * rd * q) * (cS + 1) * H * M * rE by positivity)
    have h5 := mul_le_mul_of_nonneg_right hA6
      (show 0 ≤ Hc * H * q * P * M * rE * t by positivity)
    linear_combination h3 + h4 + h5
  linear_combination p1 + p2

/-- The powers of the side of the cubes of the generation of the nodes. -/
theorem first_pow {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (k : ℕ) :
    mesh k * mesh k ^ (-(γ / 2)) ≤ mesh k ^ (1 - γ) := by
  have hs := C6.mesh_pos k
  rw [← Real.rpow_one_add' hs.le (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_ge hs (C6.mesh_le_one k) (by linarith)

/-- The powers of the side of the smaller cubes. -/
theorem step_pow {γ : ℝ} (_h0 : 0 ≤ γ) (h1 : γ < 1) (l : ℕ) :
    mesh l * mesh l ^ (-(γ / 2)) = mesh l ^ (1 - γ / 2) ∧
      mesh l * mesh l ^ (1 - γ) ≤ mesh l ^ (1 - γ / 2) := by
  have hs := C6.mesh_pos l
  refine ⟨by rw [sub_eq_add_neg, Real.rpow_one_add' hs.le (by linarith)], ?_⟩
  rw [← Real.rpow_one_add' hs.le (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_ge hs (C6.mesh_le_one l) (by linarith)

theorem step_geometric {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (k i : ℕ) :
    mesh (k + i + 1) ≤ mesh k * (3 / 5) ^ (i + 1) ∧
      mesh (k + i + 1) ^ (1 - γ / 2) ≤ mesh k ^ (1 - γ) * (3 / 5) ^ (i + 1) := by
  have hh := C6.mesh_pos k
  have hfac : mesh (k + i + 1) = mesh k * (1 / 3) ^ (i + 1) := by
    rw [show k + i + 1 = k + (i + 1) by ring, C6.mesh_eq_pow, C6.mesh_eq_pow, pow_add, one_div]
  have ht : ((1 : ℝ) / 3) ^ (i + 1) ≤ (3 / 5) ^ (i + 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have ht2 : (((1 : ℝ) / 3) ^ (i + 1)) ^ ((1 : ℝ) / 2) ≤ (3 / 5) ^ (i + 1) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity), ← pow_mul,
      mul_comm (i + 1) 2, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine ⟨hfac ▸ mul_le_mul_of_nonneg_left ht hh.le, ?_⟩
  rw [hfac, Real.mul_rpow hh.le (by positivity)]
  refine mul_le_mul ?_ (le_trans ?_ ht2) (by positivity) (by positivity)
  · exact Real.rpow_le_rpow_of_exponent_ge hh (C6.mesh_le_one k) (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) (by linarith)

theorem sum_geometric (N : ℕ) : ∑ i ∈ Finset.range N, ((3 : ℝ) / 5) ^ (i + 1) ≤ 3 / 2 := by
  have h : ∑ i ∈ Finset.range N, ((3 : ℝ) / 5) ^ (i + 1) = 3 / 2 * (1 - (3 / 5) ^ N) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have : (0 : ℝ) ≤ (3 / 5) ^ N := by positivity
  linarith

end HDHC.CellC.LayerFlux
