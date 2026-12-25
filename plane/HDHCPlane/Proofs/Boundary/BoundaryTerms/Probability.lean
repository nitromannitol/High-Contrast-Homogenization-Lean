import HDHCPlane.Proofs.Boundary.BoundaryTerms.Moments
import HDHC.Defs.SanityField

/-!
# The second moment of the boundary variable

`𝔼 ∑_{n ∈ S} H_n² 𝒳(n)⁴ ≤ C Λ^m |S|`, by stationarity and (D3).
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane.P12

variable {c : Consts} {M : ℝ≥0∞ → ℝ} {Λ : ℝ} {P : Measure (CoeffSpace 2)} {D : HomData}

/-- `∑_{n ∈ S} (H_n 𝒳(n)²)²`. -/
noncomputable def boundaryWeight (D : HomData) (S : Finset (Fin 2 → ℤ)) (a : CoeffSpace 2) : ℝ :=
  ∑ n ∈ S, (D.H (translateCoeff n a) * D.X (translateCoeff n a) ^ 2) ^ 2

theorem cellWeight_nonneg (D : HomData) (S : Finset (Fin 2 → ℤ)) (a : CoeffSpace 2) :
    0 ≤ boundaryWeight D S a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem measurable_boundaryWeight (hD : IsHomLaw c M Λ P D) (S : Finset (Fin 2 → ℤ)) :
    Measurable (boundaryWeight D S) :=
  Finset.measurable_sum _ fun n _ =>
    ((hD.measurable_H.comp (measurable_translateCoeff n)).mul
      ((hD.measurable_X.comp (measurable_translateCoeff n)).pow_const 2)).pow_const 2

/-- `𝔼 H² 𝒳⁴ ≤ C Λ^{4m}`. -/
theorem lintegral_H_X_le (hD : IsHomLaw c M Λ P D) (hΛ : 0 ≤ Λ) :
    ∫⁻ a, ENNReal.ofReal |D.H a| ^ 2 * ENNReal.ofReal |D.X a| ^ 4 ∂P ≤
      ENNReal.ofReal (max (M 4) 0 ^ 2 * (max (M 8) 0 * Λ ^ c.m) ^ 4) := by
  have hHa : Measurable fun a => |D.H a| := continuous_abs.measurable.comp hD.measurable_H
  have hXa : Measurable fun a => |D.X a| := continuous_abs.measurable.comp hD.measurable_X
  set MH := max (M 4) 0 with hMH
  set MX := max (M 8) 0 with hMX
  have hMH0 : 0 ≤ MH := le_max_right _ _
  have hMX0 : 0 ≤ MX := le_max_right _ _
  have hH : ∫⁻ a, ENNReal.ofReal |D.H a| ^ 4 ∂P ≤ ENNReal.ofReal MH ^ 4 := by
    refine lintegral_pow_le hHa (fun _ => abs_nonneg _) (by norm_num) ?_
    have := hD.moment_H 4 (by norm_num) (by simp)
    simp only [← Real.norm_eq_abs, eLpNorm_norm _ hD.measurable_H.aestronglyMeasurable]
    exact_mod_cast this
  have hX : ∫⁻ a, ENNReal.ofReal |D.X a| ^ 8 ∂P ≤ ENNReal.ofReal (MX * Λ ^ c.m) ^ 8 := by
    have h1 : ∫⁻ a, ENNReal.ofReal |D.X a| ^ 8 ∂P ≤
        ENNReal.ofReal (max (M 8 * Λ ^ c.m) 0) ^ 8 := by
      refine lintegral_pow_le hXa (fun _ => abs_nonneg _) (by norm_num) ?_
      have := hD.moment_X 8 (by norm_num) (by simp)
      simp only [← Real.norm_eq_abs, eLpNorm_norm _ hD.measurable_X.aestronglyMeasurable]
      exact_mod_cast this
    refine h1.trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (max_le ?_ ?_)) 8)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hΛ _)
    · exact mul_nonneg hMX0 (pow_nonneg hΛ _)
  refine (lintegral_mul_le_sqrt (hHa.ennreal_ofReal.pow_const 2).aemeasurable
    (hXa.ennreal_ofReal.pow_const 4).aemeasurable).trans ?_
  simp only [← pow_mul]
  have h2 := ENNReal.rpow_le_rpow hH (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h4 := ENNReal.rpow_le_rpow hX (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [show ENNReal.ofReal MH ^ 4 = ENNReal.ofReal MH ^ (2 * 2) from rfl,
    rpow_half_pow_two_mul] at h2
  rw [show ENNReal.ofReal (MX * Λ ^ c.m) ^ 8 = ENNReal.ofReal (MX * Λ ^ c.m) ^ (2 * 4)
    from rfl, rpow_half_pow_two_mul] at h4
  refine (mul_le_mul' h2 h4).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_pow hMH0, ← ENNReal.ofReal_pow (mul_nonneg hMX0 (pow_nonneg hΛ _)),
    ← ENNReal.ofReal_mul (sq_nonneg _)]

theorem lintegral_boundaryWeight_le (hD : IsHomLaw c M Λ P D) (hΛ : 0 ≤ Λ)
    (S : Finset (Fin 2 → ℤ)) :
    ∫⁻ a, ENNReal.ofReal (boundaryWeight D S a) ∂P ≤
      ENNReal.ofReal (S.card * (max (M 4) 0 ^ 2 * (max (M 8) 0 * Λ ^ c.m) ^ 4)) := by
  have hHa : Measurable fun a => |D.H a| := continuous_abs.measurable.comp hD.measurable_H
  have hXa : Measurable fun a => |D.X a| := continuous_abs.measurable.comp hD.measurable_X
  set f : CoeffSpace 2 → ℝ≥0∞ := fun a =>
    ENNReal.ofReal |D.H a| ^ 2 * ENNReal.ofReal |D.X a| ^ 4 with hf
  have hfm : Measurable f :=
    (hHa.ennreal_ofReal.pow_const 2).mul (hXa.ennreal_ofReal.pow_const 4)
  have hWf : ∀ a, ENNReal.ofReal (boundaryWeight D S a) = ∑ n ∈ S, f (translateCoeff n a) := by
    intro a
    rw [boundaryWeight, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hf]
    dsimp only
    rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), sq_abs,
      show |D.X (translateCoeff n a)| ^ 4 = (D.X (translateCoeff n a) ^ 2) ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs], mul_pow]
  simp only [hWf]
  have hm : ∀ n ∈ S, Measurable fun a => f (translateCoeff n a) := fun n _ =>
    hfm.comp (measurable_translateCoeff n)
  rw [lintegral_finsetSum _ hm, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun n _ => ?_
  have hmp : MeasurePreserving (translateCoeff (d := 2) n) P P :=
    ⟨measurable_translateCoeff n, hD.isStationary n⟩
  rw [hmp.lintegral_comp hfm]
  exact lintegral_H_X_le hD hΛ

/-- The second moment of `2 k √2 (∑_{n ∈ S} H_n² 𝒳(n)⁴)^{1/2} / L`, with `|S| ≤ 8 L`. -/
theorem lintegral_boundaryVariable_le (hD : IsHomLaw c M Λ P D) (hΛ : 0 ≤ Λ)
    (S : Finset (Fin 2 → ℤ)) {L : ℕ} (hL : 0 < L) (hS : S.card ≤ 8 * L) (k : ℝ) :
    ∫⁻ a, ENNReal.ofReal ((2 * (k * √2 * √(boundaryWeight D S a) / L)) ^ 2) ∂P ≤
      ENNReal.ofReal (64 * k ^ 2 * (max (M 4) 0 ^ 2 * (max (M 8) 0 * Λ ^ c.m) ^ 4) / L) := by
  set V := max (M 4) 0 ^ 2 * (max (M 8) 0 * Λ ^ c.m) ^ 4 with hV
  have hV0 : 0 ≤ V := mul_nonneg (sq_nonneg _)
    (pow_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg hΛ _)) _)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hsq : ∀ a, (2 * (k * √2 * √(boundaryWeight D S a) / L)) ^ 2 =
      8 * k ^ 2 / L ^ 2 * boundaryWeight D S a := by
    intro a
    rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (cellWeight_nonneg _ _ _),
      Real.sq_sqrt zero_le_two]
    ring
  have hc0 : 0 ≤ 8 * k ^ 2 / (L : ℝ) ^ 2 := by positivity
  simp only [hsq, ENNReal.ofReal_mul hc0]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (lintegral_boundaryWeight_le hD hΛ S) _).trans ?_
  rw [← ENNReal.ofReal_mul hc0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hS' : (S.card : ℝ) ≤ 8 * L := by exact_mod_cast hS
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS' hV0) hc0).trans
    (le_of_eq ?_)
  field_simp
  ring

end HDHC.Plane.P12
