module

public import HDHC.Proofs.Compact.ResidualVoltage.Cutoff
public import HDHC.Statements.Compact.ResidualVoltage

/-!
# The residual voltage

Target `ResidualVoltage.Stmt`, node C11c.

The gradient of the Taylor error of `θ̄` is `∇θ̄ - ∇θ(z)`; the gradient of the bracket of (C:res) is
`∇θ̄ (PΦ - PΦ(z)) + (θ̄ - θ(z)) ∇PΦ + θ(z) (∇PΦ - ∇PΦ(z))`. A cell is convex.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

namespace K9

variable {d n m : ℕ}

/-- The linear form `y ↦ v · y`. -/
noncomputable def dotL (v : Vec d) : Vec d →L[ℝ] ℝ := ∑ i, v i • ContinuousLinearMap.proj i

theorem dotL_apply (v y : Vec d) : dotL v y = vecDot v y := by
  simp [dotL, vecDot]

theorem dotL_single (v : Vec d) (i : Fin d) : dotL v (Pi.single i 1) = v i := by
  rw [dotL_apply]
  simp [vecDot, Pi.single_apply]

theorem contDiff_meanPot {X : CutData d n m} (hX : X.IsAdmissible) : ContDiff ℝ ∞ X.meanPot :=
  contDiff_mean hX.bump_χ (hX.posDef _).det_pos.ne'
    (continuous_potential _ _).locallyIntegrable

/-- The Lipschitz bound of the Taylor error of `θ̄` on a cell. -/
theorem abs_taylorError_sub_le {X : CutData d n m} (hρ : IsBump X.ρ) {w Θ : ℝ} (hw : 0 < w)
    (hΘ : 0 ≤ Θ) (hθ : IsSmoothAt w Θ X.θ) (z : Fin d → ℤ) (a b : Terminal d n) :
    |X.taylorError z a - X.taylorError z b| ≤
      3 / 2 * d ^ 2 * (Θ / w ^ 2) * eucDist a.point b.point := by
  set g : Vec d → ℝ := fun y => X.θbar (intVec z + y) - X.θ (intVec z) -
    dotL (vecGrad X.θ (intVec z)) y with hg
  have hbar : Differentiable ℝ X.θbar := differentiable_bar hθ hρ hw hΘ
  have hder : ∀ y, HasFDerivAt g (fderiv ℝ X.θbar (intVec z + y) -
      dotL (vecGrad X.θ (intVec z))) y := fun y => by
    have h1 : HasFDerivAt (fun y => X.θbar (intVec z + y)) (fderiv ℝ X.θbar (intVec z + y)) y :=
      (hasFDerivAt_comp_add_left (intVec z)).2 (hbar (intVec z + y)).hasFDerivAt
    exact (h1.sub_const _).sub (dotL _).hasFDerivAt
  have h0 : 0 ≤ 3 / 2 * d * (Θ / w ^ 2) := by
    have := div_nonneg hΘ (sq_nonneg w)
    positivity
  have h := abs_sub_le_of_partial (f := g) convex_closedCell
    (fun y _ => (hder y).differentiableAt) h0 (fun y hy i => by
      rw [(hder y).fderiv, _root_.sub_apply, dotL_single]
      exact abs_partial_bar_sub_le hθ hρ hw hΘ (intVec z) hy i)
    a.point_mem b.point_mem
  have e : ∀ c : Terminal d n, X.taylorError z c = g c.point := fun c => by
    simp only [CutData.taylorError, hg, dotL_apply]
  rw [e, e]
  refine h.trans ((mul_le_mul_of_nonneg_left (norm_le_eucDist _ _)
    (mul_nonneg d.cast_nonneg h0)).trans_eq (by ring))

end K9

open K9 in
theorem ResidualVoltage.proof : ResidualVoltage.Stmt := by
  intro d hd
  refine ⟨2 * d ^ 2, by positivity, fun n m X hX w Θ z hw hΘ hθ => ⟨fun c₀ a b => ?_,
    fun s₁ s₂ hs₁ hs₂ hs₂0 a b => ?_⟩⟩
  · have h := abs_taylorError_sub_le hX.bump_ρ hw hΘ hθ z a b
    have h0 : 0 ≤ Θ / w ^ 2 * eucDist a.point b.point :=
      mul_nonneg (div_nonneg hΘ (sq_nonneg _)) (eucDist_nonneg _ _)
    simp only [CutData.residualConst]
    rw [← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
    have h1 : 0 ≤ (d : ℝ) ^ 2 * (Θ / w ^ 2 * eucDist a.point b.point) *
        |X.Φ (intVec z) - c₀| := mul_nonneg (mul_nonneg (sq_nonneg _) h0) (abs_nonneg _)
    have e : 2 * (d : ℝ) ^ 2 * Θ * |X.Φ (intVec z) - c₀| / w ^ 2 * eucDist a.point b.point =
        2 * ((d : ℝ) ^ 2 * (Θ / w ^ 2 * eucDist a.point b.point) *
          |X.Φ (intVec z) - c₀|) := by ring
    rw [e]
    linear_combination (1 / 2) * h1
  · set P : Vec d → ℝ := X.meanPot with hP
    have hPs : ContDiff ℝ ∞ P := contDiff_meanPot hX
    have hPd : Differentiable ℝ P := hPs.differentiable (by simp)
    have hbar : Differentiable ℝ X.θbar := differentiable_bar hθ hX.bump_ρ hw hΘ
    have hs10 : 0 ≤ s₁ := (Real.sqrt_nonneg _).trans (hs₁ 0 zero_mem_closedCell)
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    set v : Vec d := vecGrad P (intVec z) with hv
    set β : Vec d → ℝ := fun y => X.θbar (intVec z + y) * (P (intVec z + y) - P (intVec z)) -
      X.θ (intVec z) * dotL v y with hβ
    have hder : ∀ y, HasFDerivAt β (X.θbar (intVec z + y) • fderiv ℝ P (intVec z + y) +
        (P (intVec z + y) - P (intVec z)) • fderiv ℝ X.θbar (intVec z + y) -
        X.θ (intVec z) • dotL v) y := fun y => by
      have h1 : HasFDerivAt (fun y => X.θbar (intVec z + y))
          (fderiv ℝ X.θbar (intVec z + y)) y :=
        (hasFDerivAt_comp_add_left (intVec z)).2 (hbar (intVec z + y)).hasFDerivAt
      have h2 : HasFDerivAt (fun y => P (intVec z + y)) (fderiv ℝ P (intVec z + y)) y :=
        (hasFDerivAt_comp_add_left (intVec z)).2 (hPd (intVec z + y)).hasFDerivAt
      exact (h1.mul (h2.sub_const _)).sub ((dotL v).hasFDerivAt.const_mul _)
    have hgrad : ∀ y ∈ closedCell d, ∀ i,
        |fderiv ℝ P (intVec z + y) (Pi.single i 1)| ≤ s₁ := fun y hy i =>
      (abs_le_sqrt_vecNormSq (vecGrad P (intVec z + y)) i).trans (hs₁ y hy)
    have hosc : ∀ y ∈ closedCell d, |P (intVec z + y) - P (intVec z)| ≤ d * s₁ * (1 / 2) := by
      intro y hy
      have hc : Convex ℝ ((fun u => intVec z + u) '' closedCell d) := by
        simpa using convex_closedCell.translate (intVec z)
      have h := abs_sub_le_of_partial (f := P) hc (fun x _ => hPd x) hs10
        (by
          rintro x ⟨u, hu, rfl⟩ i
          exact hgrad u hu i)
        (a := intVec z + y) (b := intVec z) ⟨y, hy, rfl⟩ ⟨0, zero_mem_closedCell, by simp⟩
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg d.cast_nonneg hs10))
      rw [add_sub_cancel_left]
      exact norm_le_half_of_mem hy
    set M : ℝ := 2 * d * Θ * (s₁ / w + s₂) with hM
    have hM0 : 0 ≤ M := by
      have := div_nonneg hs10 hw.le
      positivity
    have hbound : ∀ y ∈ closedCell d, ∀ i, |fderiv ℝ β y (Pi.single i 1)| ≤ M := by
      intro y hy i
      have e : fderiv ℝ β y (Pi.single i 1) =
          (P (intVec z + y) - P (intVec z)) * fderiv ℝ X.θbar (intVec z + y) (Pi.single i 1) +
          (X.θbar (intVec z + y) - X.θ (intVec z)) *
            fderiv ℝ P (intVec z + y) (Pi.single i 1) +
          X.θ (intVec z) * (fderiv ℝ P (intVec z + y) (Pi.single i 1) - v i) := by
        rw [(hder y).fderiv]
        simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, dotL_single]
        ring
      have h1 : |(P (intVec z + y) - P (intVec z)) *
          fderiv ℝ X.θbar (intVec z + y) (Pi.single i 1)| ≤ d * s₁ * (1 / 2) * (Θ / w) := by
        rw [abs_mul]
        exact mul_le_mul (hosc y hy) (abs_partial_bar_le hθ hX.bump_ρ hw hΘ _ _)
          (abs_nonneg _) (by positivity)
      have h2 : |(X.θbar (intVec z + y) - X.θ (intVec z)) *
          fderiv ℝ P (intVec z + y) (Pi.single i 1)| ≤ 3 / 2 * d * (Θ / w) * s₁ := by
        rw [abs_mul]
        refine mul_le_mul (abs_bar_sub_le hθ hX.bump_ρ hw hΘ (intVec z) hy) (hgrad y hy i)
          (abs_nonneg _) ?_
        have := div_nonneg hΘ hw.le
        positivity
      have h3 : |X.θ (intVec z) * (fderiv ℝ P (intVec z + y) (Pi.single i 1) - v i)| ≤
          Θ * (s₂ * (d / 2)) := by
        rw [abs_mul]
        refine mul_le_mul (abs_le_of_isSmoothAt hθ _) ?_ (abs_nonneg _) hΘ
        have h4 := hs₂ y hy 0 zero_mem_closedCell
        rw [add_zero] at h4
        have h5 : |fderiv ℝ P (intVec z + y) (Pi.single i 1) - v i| ≤
            eucDist (vecGrad P (intVec z + y)) v :=
          (norm_le_pi_norm (vecGrad P (intVec z + y) - v) i).trans (norm_le_eucDist _ _)
        refine h5.trans (h4.trans (mul_le_mul_of_nonneg_left ?_ hs₂0))
        have h6 : eucDist y 0 ≤ √(d : ℝ) * (1 / 2) := by
          rw [eucDist, sub_zero, Real.sqrt_le_left (by positivity), mul_pow,
            Real.sq_sqrt d.cast_nonneg]
          calc vecNormSq y ≤ ∑ _i : Fin d, (1 / 2 : ℝ) ^ 2 := by
                simp only [vecNormSq, vecDot]
                refine Finset.sum_le_sum fun j _ => ?_
                have := hy j
                rw [abs_le] at this
                nlinarith
            _ = d * (1 / 2) ^ 2 := by simp
        have h7 : √(d : ℝ) ≤ d := by
          rw [Real.sqrt_le_left d.cast_nonneg]; nlinarith
        refine h6.trans ?_
        linarith
      rw [e]
      refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add h1 h2) h3).trans ?_)
      have h4 : 0 ≤ (d : ℝ) * Θ * s₂ := by positivity
      have e2 : d * s₁ * (1 / 2) * (Θ / w) + 3 / 2 * d * (Θ / w) * s₁ + Θ * (s₂ * (d / 2)) =
          2 * d * Θ * (s₁ / w) + d * Θ * s₂ / 2 := by ring
      rw [e2, hM]
      linear_combination (3 / 2) * h4
    have hβL := abs_sub_le_of_partial (f := β) convex_closedCell
      (fun y _ => (hder y).differentiableAt) hM0 hbound a.point_mem b.point_mem
    have hT := abs_taylorError_sub_le hX.bump_ρ hw hΘ hθ z a b
    have e : ∀ c : Terminal d n, X.residualMean z c =
        (X.Φ (intVec z) - P (intVec z)) * X.taylorError z c - β c.point := fun c => by
      simp only [CutData.residualMean, hβ, dotL_apply, ← hP, hv]
    set q := |X.Φ (intVec z) - P (intVec z)| with hq
    have hq0 : 0 ≤ q := abs_nonneg _
    have hδ : 0 ≤ eucDist a.point b.point := eucDist_nonneg _ _
    have h1 : |X.residualMean z a - X.residualMean z b| ≤
        q * (3 / 2 * d ^ 2 * (Θ / w ^ 2) * eucDist a.point b.point) +
          d * M * eucDist a.point b.point := by
      have e2 : X.residualMean z a - X.residualMean z b =
          (X.Φ (intVec z) - P (intVec z)) * (X.taylorError z a - X.taylorError z b) -
            (β a.point - β b.point) := by
        rw [e, e]; ring
      rw [e2]
      refine (abs_sub _ _).trans (add_le_add ?_ (hβL.trans (mul_le_mul_of_nonneg_left
        (norm_le_eucDist _ _) (mul_nonneg d.cast_nonneg hM0))))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hT hq0
    refine h1.trans ?_
    have h2 : 0 ≤ (d : ℝ) ^ 2 * (Θ / w ^ 2) * q * eucDist a.point b.point := by
      have := div_nonneg hΘ (sq_nonneg w)
      positivity
    have e2 : 2 * (d : ℝ) ^ 2 * Θ * (q / w ^ 2 + s₁ / w + s₂) * eucDist a.point b.point =
        2 * ((d : ℝ) ^ 2 * (Θ / w ^ 2) * q * eucDist a.point b.point) +
          d * M * eucDist a.point b.point := by
      rw [hM]; ring
    rw [e2]
    linear_combination (1 / 2) * h2

end HDHC
