module

public import HDHC.Defs.Compact.Minimum

/-!
# Tests of the carrier of the closed proposition

The two scaling identities of the length `S_U`, the zero correction, and the monotonicity of the
minimum in the support factor. -/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

variable {d n : ℕ} {S : Type*}

/-- C1a.6, first part: `S_U^{(β - Δ, E)} = U^{-Δ} S_U^{(β, E)}`. -/
theorem Level.radius_sub (F : Level d n S) (hU : 0 < F.U) (β Δ e E K : ℝ) :
    F.radius (β - Δ) e E K = F.U ^ (-Δ) * F.radius β e E K := by
  have h : β - Δ + e = -Δ + (β + e) := by ring
  simp only [Level.radius, h, Real.rpow_add hU (-Δ) (β + e)]
  ring

/-- C1a.6, second part: `S_U^{(β, E')} = (2K)^{E' - E} S_U^{(β, E)}`. -/
theorem Level.radius_add (F : Level d n S) {K : ℝ} (hK : 0 < K) (β e E E' : ℝ) :
    F.radius β e E' K = (2 * K) ^ (E' - E) * F.radius β e E K := by
  have h : (2 * K) ^ E' = (2 * K) ^ (E' - E) * (2 * K) ^ E := by
    rw [← Real.rpow_add (by positivity), sub_add_cancel]
  simp only [Level.radius, h]
  ring

/-- Zero is a correction supported in every set of cells. -/
theorem IsCorrection.zero (Z : Set (Fin d → ℤ)) :
    IsCorrection Z (0 : Contact d n → ℝ) 0 where
  isCurrentField := ⟨fun z => by simp [IsZeroTotal], fun x => by simp [glueSum]⟩
  current_eq_zero := fun _ _ => rfl
  volt_eq_zero := fun _ _ => by ext; simp [cellVolt]

/-- Corrections may be extended to a larger set of cells. -/
theorem IsCorrection.mono {Z Z' : Set (Fin d → ℤ)} (h : Z ⊆ Z') {y : Contact d n → ℝ}
    {k : (Fin d → ℤ) → Terminal d n → ℝ} (hy : IsCorrection Z y k) : IsCorrection Z' y k where
  isCurrentField := hy.isCurrentField
  current_eq_zero := fun z hz => hy.current_eq_zero z fun h' => hz (h h')
  volt_eq_zero := fun z hz => hy.volt_eq_zero z fun h' => hz (h h')

/-- Concentric ellipsoids are nested. -/
theorem ellipsoid_smul_subset (x₀ : Vec d) (A : Mat d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ellipsoid x₀ (s • A) ⊆ ellipsoid x₀ (t • A) := by
  rintro x ⟨w, hw, rfl⟩
  rcases (hs.trans hst).eq_or_lt with ht | ht
  · exact ⟨w, hw, by rw [show s = t by linarith]⟩
  · have hr : s / t ≤ 1 := (div_le_one ht).2 hst
    have hr0 : 0 ≤ s / t := by positivity
    have hq : vecNormSq ((s / t) • w) = (s / t) ^ 2 * vecNormSq w := by
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hw0 : 0 ≤ vecNormSq w := by
      simp only [vecNormSq, vecDot]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    refine ⟨(s / t) • w, ?_, ?_⟩
    · rw [hq]
      nlinarith [mul_le_of_le_one_left hw0 (pow_le_one₀ (n := 2) hr0 hr)]
    · rw [mulVec_smul, smul_mulVec, smul_mulVec, smul_smul, div_mul_cancel₀ s ht.ne']

/-- D7: the minimum is nonincreasing in the support factor. -/
theorem localMin_anti (F : Level d n S) (x : Sample d S) {r Γ Γ' : ℝ} (hr : 0 ≤ r) (hΓ : 0 ≤ Γ)
    (h : Γ ≤ Γ') (x₀ : Vec d) (θ : Vec d → ℝ) (b : BlockVec d) :
    localMin F x r x₀ θ b Γ' ≤ localMin F x r x₀ θ b Γ := by
  have hs := ellipsoid_smul_subset x₀ F.A (mul_nonneg hΓ hr) (mul_le_mul_of_nonneg_right h hr)
  have hc : cellsMeeting (ellipsoid x₀ ((Γ * r) • F.A)) ⊆
      cellsMeeting (ellipsoid x₀ ((Γ' * r) • F.A)) := fun z ⟨y, hy, hz⟩ => ⟨y, hy, hs hz⟩
  unfold localMin
  gcongr with y k
  exact iInf_mono' fun hy => ⟨hy.mono hc, le_rfl⟩

end HDHC
