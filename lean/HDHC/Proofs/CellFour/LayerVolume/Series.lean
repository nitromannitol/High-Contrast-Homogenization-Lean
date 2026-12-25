module

public import HDHC.Defs.Network.Facts
public import HDHC.Proofs.Cell.PatchPairing.Geometry
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The geometric series over the sides of the cubes

The bounds of the levels, weighted by the side over the width of the layer, sum to the bound of the
first level.
-/

@[expose] public section

namespace HDHC

namespace CellC.LayerVolume

theorem sum_mesh_rpow_le {p : ℝ} (hp : 1 / 2 ≤ p) (k K : ℕ) :
    ∑ n ∈ Finset.range K, mesh (k + n) ^ p ≤ 3 * mesh k ^ p := by
  set q : ℝ := (3 : ℝ)⁻¹ ^ p with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q ≤ 2 / 3 := by
    refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp).trans ?_
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hgeo : ∑ n ∈ Finset.range K, q ^ n ≤ 3 := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [geom_sum_succ]
      have := mul_le_mul hq1 ih (Finset.sum_nonneg fun _ _ => pow_nonneg hq0 _) (by norm_num)
      linarith
  have e : ∀ n, mesh (k + n) ^ p = mesh k ^ p * q ^ n := by
    intro n
    have h1 : mesh (k + n) = mesh k * (3 : ℝ)⁻¹ ^ n := by
      rw [C6.mesh_eq_pow, C6.mesh_eq_pow, pow_add]
    rw [h1, Real.mul_rpow (mesh_pos k).le (by positivity), hq,
      Real.rpow_pow_comm (by norm_num)]
  simp only [e]
  rw [← Finset.mul_sum, mul_comm 3]
  exact mul_le_mul_of_nonneg_left hgeo (Real.rpow_nonneg (mesh_pos k).le _)

/-- The first level and the weighted finer levels, from the bound of one level. -/
theorem series_le {γ cw Le A M E t : ℝ} (hγ1 : γ < 1) (hcw : 0 ≤ cw)
    (hLe : 0 ≤ Le) (hA : 0 ≤ A) (hM : 0 ≤ M) (hE : 0 ≤ E) (hEM : √E ≤ M) (i p : ℕ)
    (ht : √t ≤ 2 * √(mesh i)) (S : ℕ → ℝ)
    (hS : ∀ k, S k ≤ Le + A * (mesh k ^ (-(γ / 2)) * √t * M * √E + mesh k ^ (1 - γ) * E))
    (K : ℕ) :
    S (i + p) + ∑ n ∈ Finset.range K, cw * mesh (i + p + n) / mesh i * S (i + p + n + 1) ≤
      (1 + 3 * cw) * Le + (2 * 3 ^ p + 1 + 21 * cw) * A * (mesh i ^ ((1 - γ) / 2) * (M * √E)) := by
  set r := mesh i with hr_def
  set s := mesh (i + p) with hs_def
  set R := r ^ ((1 - γ) / 2) with hR
  set N := M * √E with hN
  have hr : 0 < r := mesh_pos i
  have hr1 : r ≤ 1 := C6.mesh_le_one i
  have hs : 0 < s := mesh_pos _
  have hsr : s ≤ r := C6.mesh_le_mesh (Nat.le_add_right i p)
  have hR0 : 0 ≤ R := Real.rpow_nonneg hr.le _
  have hN0 : 0 ≤ N := mul_nonneg hM (Real.sqrt_nonneg _)
  have hEN : E ≤ N := by
    have := mul_le_mul_of_nonneg_right hEM (Real.sqrt_nonneg E)
    rwa [Real.mul_self_sqrt hE] at this
  have hrR : r ^ (1 - γ) ≤ R :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have hsqrt : √r = r ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow r
  -- the first level
  have h0 : S (i + p) ≤ Le + A * ((2 * 3 ^ p + 1) * (R * N)) := by
    refine (hS _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hA))
    have hD : (1 : ℝ) ≤ 3 ^ p := one_le_pow₀ (by norm_num)
    have e : s = r / 3 ^ p := by
      rw [hs_def, hr_def, C6.mesh_eq_pow, C6.mesh_eq_pow, pow_add, inv_pow (3 : ℝ) p,
        div_eq_mul_inv]
    have h1 : s ^ (-(γ / 2)) ≤ r ^ (-(γ / 2)) * 3 ^ p := by
      rw [e, Real.div_rpow hr.le (by positivity), Real.rpow_neg (by positivity : (0 : ℝ) ≤ 3 ^ p),
        div_inv_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _)
      exact (Real.rpow_le_rpow_of_exponent_le hD (by linarith : γ / 2 ≤ 1)).trans_eq
        (Real.rpow_one _)
    have h2 : r ^ (-(γ / 2)) * √r = R := by
      rw [hsqrt, ← Real.rpow_add hr, hR]
      ring_nf
    have h3 : s ^ (-(γ / 2)) * √t ≤ 2 * 3 ^ p * R := by
      refine (mul_le_mul h1 ht (Real.sqrt_nonneg _) (mul_nonneg (Real.rpow_nonneg hr.le _)
        (by positivity))).trans_eq ?_
      rw [← h2]
      ring
    have h4 : s ^ (1 - γ) * E ≤ R * N :=
      mul_le_mul ((Real.rpow_le_rpow hs.le hsr (by linarith)).trans hrR) hEN hE hR0
    have h5 := mul_le_mul_of_nonneg_right h3 hN0
    have e2 : s ^ (-(γ / 2)) * √t * M * √E = s ^ (-(γ / 2)) * √t * N := by rw [hN]; ring
    rw [e2]
    linear_combination h5 + h4
  -- one finer level
  have hterm : ∀ n, cw * mesh (i + p + n) / r * S (i + p + n + 1) ≤
      cw * Le / r * mesh (i + p + n) ^ (1 : ℝ) +
        cw * A * (3 * √t * N / r) * mesh (i + p + n) ^ (1 - γ / 2) +
        cw * A * (E / r) * mesh (i + p + n) ^ (2 - γ) := by
    intro n
    set u := mesh (i + p + n) with hu_def
    have hu : 0 < u := mesh_pos _
    have hnext : mesh (i + p + n + 1) = u / 3 := C6.mesh_succ _
    have h1 : mesh (i + p + n + 1) ^ (-(γ / 2)) ≤ 3 * u ^ (-(γ / 2)) := by
      rw [hnext, Real.div_rpow hu.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
        div_inv_eq_mul, mul_comm 3]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu.le _)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (by linarith : γ / 2 ≤ 1)).trans_eq (Real.rpow_one _)
    have h2 : mesh (i + p + n + 1) ^ (1 - γ) ≤ u ^ (1 - γ) := by
      rw [hnext]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have h3 : S (i + p + n + 1) ≤
        Le + A * (3 * u ^ (-(γ / 2)) * √t * M * √E + u ^ (1 - γ) * E) := by
      refine (hS _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hA))
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)) hM) (Real.sqrt_nonneg _)
      · exact mul_le_mul_of_nonneg_right h2 hE
    refine (mul_le_mul_of_nonneg_left h3 (div_nonneg (mul_nonneg hcw hu.le) hr.le)).trans_eq ?_
    have e1 : u ^ (1 - γ / 2) = u * u ^ (-(γ / 2)) := by
      rw [sub_eq_add_neg, Real.rpow_add hu, Real.rpow_one]
    have e2 : u ^ (2 - γ) = u * u ^ (1 - γ) := by
      rw [show 2 - γ = 1 + (1 - γ) by ring, Real.rpow_add hu, Real.rpow_one]
    rw [e1, e2, Real.rpow_one, hN]
    ring
  have htail : ∑ n ∈ Finset.range K, cw * mesh (i + p + n) / r * S (i + p + n + 1) ≤
      3 * cw * Le + cw * A * (21 * (R * N)) := by
    refine (Finset.sum_le_sum fun n _ => hterm n).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have g1 : ∑ n ∈ Finset.range K, mesh (i + p + n) ^ (1 : ℝ) ≤ 3 * r :=
      (sum_mesh_rpow_le (by norm_num) _ _).trans (by rw [Real.rpow_one]; gcongr)
    have g2 : ∑ n ∈ Finset.range K, mesh (i + p + n) ^ (1 - γ / 2) ≤ 3 * r ^ (1 - γ / 2) :=
      (sum_mesh_rpow_le (by linarith) _ _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hs.le hsr (by linarith)) (by norm_num))
    have g3 : ∑ n ∈ Finset.range K, mesh (i + p + n) ^ (2 - γ) ≤ 3 * r ^ (2 - γ) :=
      (sum_mesh_rpow_le (by linarith) _ _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hs.le hsr (by linarith)) (by norm_num))
    have b1 : cw * Le / r * (3 * r) = 3 * cw * Le := by field_simp
    have e2 : r ^ (1 - γ / 2) * √r = r * R := by
      rw [hsqrt, ← Real.rpow_add hr, hR]
      conv_rhs => rw [show r * r ^ ((1 - γ) / 2) = r ^ (1 : ℝ) * r ^ ((1 - γ) / 2) by
        rw [Real.rpow_one]]
      rw [← Real.rpow_add hr]
      ring_nf
    have b2 : 3 * √t * N / r * (3 * r ^ (1 - γ / 2)) ≤ 18 * (R * N) := by
      have h := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hr.le (1 - γ / 2))
      rw [div_mul_eq_mul_div, div_le_iff₀ hr]
      have h' := mul_le_mul_of_nonneg_right h (mul_nonneg hN0 (by norm_num : (0 : ℝ) ≤ 9))
      linear_combination h' + 18 * N * e2
    have b3 : E / r * (3 * r ^ (2 - γ)) ≤ 3 * (R * N) := by
      have e3 : r ^ (2 - γ) = r * r ^ (1 - γ) := by
        rw [show 2 - γ = 1 + (1 - γ) by ring, Real.rpow_add hr, Real.rpow_one]
      have e4 : E / r * (3 * r ^ (2 - γ)) = 3 * (r ^ (1 - γ) * E) := by
        rw [e3]
        field_simp
      rw [e4]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hrR hEN hE hR0) (by norm_num)
    have t1 := mul_le_mul_of_nonneg_left g1 (div_nonneg (mul_nonneg hcw hLe) hr.le)
    have t2 := mul_le_mul_of_nonneg_left g2 (mul_nonneg (mul_nonneg hcw hA)
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Real.sqrt_nonneg t)) hN0)
        hr.le))
    have t3 := mul_le_mul_of_nonneg_left g3 (mul_nonneg (mul_nonneg hcw hA)
      (div_nonneg hE hr.le))
    have u2 := mul_le_mul_of_nonneg_left b2 (mul_nonneg hcw hA)
    have u3 := mul_le_mul_of_nonneg_left b3 (mul_nonneg hcw hA)
    linear_combination t1 + t2 + t3 + u2 + u3 + b1
  refine (add_le_add h0 htail).trans_eq ?_
  ring

end CellC.LayerVolume

end HDHC
