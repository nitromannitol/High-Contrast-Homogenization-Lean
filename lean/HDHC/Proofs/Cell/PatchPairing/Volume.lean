module

public import HDHC.Proofs.Cell.PatchPairing.Averages

/-!
# The volume term of (3.5): the constants

The estimate of `∫ V ∇ψ · m` at the end of Step 3 of the proof of (3.5), with `𝗄² = ρ H`.
-/

public section

open MeasureTheory Set

namespace HDHC.C6

variable {d : ℕ} {z : Fin d → ℤ} {k N : ℕ} {O : Box d}

theorem volume_algebra {γ κ ρ H r c1 N' Nu ZU ZU' Cv D E : ℝ} (hγ1 : γ < 1)
    (hκ : 0 ≤ κ) (hρ : 1 ≤ ρ) (hH : 1 ≤ H) (hr0 : 0 < r) (hr1 : r ≤ 1) (hc1 : 1 ≤ c1)
    (hN : 1 ≤ N') (hNu : 0 ≤ Nu) (hZU : 0 ≤ ZU) (hCv : 0 ≤ Cv) (hE : E ≤ ZU')
    (hD : D ≤ 5 * N' * (r * Nu + c1 * ρ * H * r ^ (2 - γ) * ZU)) :
    Cv * κ * √(ρ * H) * r ^ (-(γ / 2)) * r⁻¹ * √D * √E ≤
      Cv * κ * √(5 * N' * c1) * H * r ^ (-((1 + γ) / 2)) *
        (√ρ * (√Nu * √ZU') + ρ * (√ZU * √ZU')) := by
  have hρ0 : 0 ≤ ρ := le_trans zero_le_one hρ
  have hH0 : 0 ≤ H := le_trans zero_le_one hH
  set ζ : ℝ := (1 + γ) / 2 with hζ
  have hsD : √D ≤ √(5 * N' * c1) * (√r * √Nu + √(ρ * H) * r ^ (1 - γ / 2) * √ZU) := by
    refine (Real.sqrt_le_sqrt hD).trans ?_
    have hrg : 0 ≤ r ^ (2 - γ) := Real.rpow_nonneg hr0.le _
    have hsq : (r ^ (1 - γ / 2)) ^ 2 = r ^ (2 - γ) := by
      rw [← Real.rpow_mul_natCast hr0.le]; congr 1; push_cast; ring
    have h2 : 5 * N' * (r * Nu + c1 * ρ * H * r ^ (2 - γ) * ZU) ≤
        5 * N' * c1 * (r * Nu + ρ * H * r ^ (2 - γ) * ZU) := by
      have h3 : r * Nu ≤ c1 * (r * Nu) := le_mul_of_one_le_left (mul_nonneg hr0.le hNu) hc1
      have h4 : c1 * ρ * H * r ^ (2 - γ) * ZU = c1 * (ρ * H * r ^ (2 - γ) * ZU) := by ring
      rw [h4, mul_assoc (5 * N') c1, mul_add c1]
      exact mul_le_mul_of_nonneg_left (add_le_add h3 le_rfl) (by linarith)
    refine (Real.sqrt_le_sqrt h2).trans ?_
    rw [Real.sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    have e1 : (√r * √Nu + √(ρ * H) * r ^ (1 - γ / 2) * √ZU) ^ 2 =
        r * Nu + ρ * H * r ^ (2 - γ) * ZU +
          2 * (√r * √Nu * (√(ρ * H) * r ^ (1 - γ / 2) * √ZU)) := by
      rw [add_sq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hr0.le, Real.sq_sqrt hNu,
        Real.sq_sqrt (mul_nonneg hρ0 hH0), Real.sq_sqrt hZU, hsq]
      ring
    rw [e1]
    have := Real.rpow_nonneg hr0.le (1 - γ / 2)
    exact le_add_of_nonneg_right (by positivity)
  have hr2 := Real.rpow_nonneg hr0.le (-(γ / 2))
  have hpref : 0 ≤ Cv * κ * √(ρ * H) * r ^ (-(γ / 2)) * r⁻¹ := by
    have := inv_nonneg.2 hr0.le
    positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hsD hpref) (Real.sqrt_le_sqrt hE)
    (Real.sqrt_nonneg _) (mul_nonneg hpref (by positivity))).trans ?_
  have p1 : r ^ (-(γ / 2)) * r⁻¹ * √r = r ^ (-ζ) := by
    rw [← Real.rpow_neg_one, Real.sqrt_eq_rpow, ← Real.rpow_add hr0, ← Real.rpow_add hr0, hζ]
    congr 1; ring
  have p2 : r ^ (-(γ / 2)) * r⁻¹ * r ^ (1 - γ / 2) = r ^ (-γ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
    congr 1; ring
  have p3 : r ^ (-γ) ≤ r ^ (-ζ) := by
    refine Real.rpow_le_rpow_of_exponent_ge hr0 hr1 ?_
    rw [hζ]; linarith
  have p4 : √(ρ * H) ≤ √ρ * H := by
    rw [Real.sqrt_mul hρ0]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact (Real.sqrt_le_iff).2 ⟨hH0, by rw [sq]; exact le_mul_of_one_le_left hH0 hH⟩
  have p5 : √(ρ * H) * √(ρ * H) = ρ * H := Real.mul_self_sqrt (mul_nonneg hρ0 hH0)
  set K : ℝ := Cv * κ * √(5 * N' * c1) with hK
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hCv hκ) (Real.sqrt_nonneg _)
  have e2 : Cv * κ * √(ρ * H) * r ^ (-(γ / 2)) * r⁻¹ *
        (√(5 * N' * c1) * (√r * √Nu + √(ρ * H) * r ^ (1 - γ / 2) * √ZU)) * √ZU' =
      K * (√(ρ * H) * (r ^ (-(γ / 2)) * r⁻¹ * √r) * (√Nu * √ZU') +
        (√(ρ * H) * √(ρ * H)) * (r ^ (-(γ / 2)) * r⁻¹ * r ^ (1 - γ / 2)) *
          (√ZU * √ZU')) := by
    rw [hK]; ring
  rw [e2, p1, p2, p5]
  have hrz0 := Real.rpow_nonneg hr0.le (-ζ)
  have q1 : √(ρ * H) * r ^ (-ζ) * (√Nu * √ZU') ≤ H * r ^ (-ζ) * (√ρ * (√Nu * √ZU')) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p4 hrz0)
      (by positivity)).trans_eq ?_
    ring
  have q2 : ρ * H * r ^ (-γ) * (√ZU * √ZU') ≤ H * r ^ (-ζ) * (ρ * (√ZU * √ZU')) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p3 (mul_nonneg hρ0 hH0))
      (by positivity)).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_left (add_le_add q1 q2) hK0).trans_eq ?_
  ring

/-- The estimate of the volume term, from the Poincaré inequality and (3.1) on the cubes. -/
theorem abs_volume_term_le [NeZero d] (h : IsCellUnion (unitCell z) (mesh k) N O) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {κ : ℝ} (hκ : 0 ≤ κ) {χ : Vec d → ℝ} (hχ : IsCutoff z κ k χ)
    {V : Vec d → ℝ} (hV : MemLp V 2 (volume.restrict O.toSet)) {M : Fin d → Vec d → ℝ}
    (hM : ∀ i, MemLp (M i) 2 (volume.restrict O.toSet)) {eX eY : Vec d → ℝ}
    (heX : IntegrableOn eX O.toSet) (heX0 : ∀ᵐ x ∂volume.restrict O.toSet, 0 ≤ eX x)
    (heY : IntegrableOn eY O.toSet) (heY0 : ∀ᵐ x ∂volume.restrict O.toSet, 0 ≤ eY x)
    {ρ H c1 N' Nu ZU ZU' : ℝ} (hρ : 1 ≤ ρ) (hH : 1 ≤ H) (hc1 : 1 ≤ c1) (hN : 1 ≤ N')
    (hNu : 0 ≤ Nu) (hZU : 0 ≤ ZU)
    (hpoin : ∀ l, k ≤ l → ∀ m ∈ inside z O l,
      ∫ x in (sub z l m).toSet, (V x - cubeAvg z l m V) ^ 2 ≤
        c1 * ρ * H * mesh l ^ (2 - γ) * ∫ x in (sub z l m).toSet, eX x)
    (hpair : ∀ l, k ≤ l → ∀ m ∈ inside z O l,
      ∑ i, (∫ x in (sub z l m).toSet, M i x) ^ 2 ≤
        ρ * H * mesh l ^ (-γ) * mesh l ^ d * ∫ x in (sub z l m).toSet, eY x)
    (hE : ∫ x in O.toSet, eY x ≤ ZU')
    (hD : c1 * ρ * H * mesh k ^ (2 - γ) * (∫ x in O.toSet, eX x) + ∫ x in O.toSet, V x ^ 2 ≤
      5 * N' * (mesh k * Nu + c1 * ρ * H * mesh k ^ (2 - γ) * ZU)) :
    |∑ i, ∫ x in O.toSet, vgrad V χ i x * M i x| ≤
      volumeConst d γ * κ * √(5 * N' * c1) * H * mesh k ^ (-((1 + γ) / 2)) *
        (√ρ * (√Nu * √ZU') + ρ * (√ZU * √ZU')) := by
  have hρ0 : 0 ≤ ρ := le_trans zero_le_one hρ
  have hH0 : 0 ≤ H := le_trans zero_le_one hH
  have hc10 : 0 ≤ c1 := le_trans zero_le_one hc1
  have h1 := abs_volume_le (P := c1 * ρ * H) (Q := ρ * H) h hγ0 hγ1 hκ hχ hV hM
    (mul_nonneg (mul_nonneg hc10 hρ0) hH0) (mul_nonneg hρ0 hH0) heX heX0 heY heY0 hpoin hpair
  exact h1.trans (volume_algebra hγ1 hκ hρ hH (mesh_pos k) (mesh_le_one k) hc1 hN hNu hZU
    (volumeConst_nonneg d hγ1) hE hD)

end HDHC.C6
