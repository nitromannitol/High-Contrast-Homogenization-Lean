module

public import HDHC.Defs.Compact.Cutoff
public import HDHC.Defs.Compact.Decay
public import HDHC.Defs.SanityLinear
public import HDHC.Proofs.ThreeStart.Levels
public import HDHC.Statements.Walk.MeanComparison

/-!
# A cutoff of an ellipsoid on the isotropic scale
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

variable {d : ℕ}

theorem coordDeriv_eq {L : Mat d} {k : ℕ} (j : Fin k → Fin d) {f : Vec d → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : Vec d) :
    coordDeriv L j f x = iteratedFDeriv ℝ k f x fun i => L *ᵥ Pi.single (j i) 1 := by
  let g : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (Matrix.toLin' L)
  have h1 : (fun w : Vec d => f (x + L *ᵥ w)) = (fun y => f (x + y)) ∘ g := rfl
  have hf' : ContDiff ℝ ∞ fun y => f (x + y) := hf.comp (contDiff_const.add contDiff_id)
  rw [coordDeriv, h1, g.iteratedFDeriv_comp_right hf' 0 (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_left]
  simp [g]

/-- A cutoff in the coordinates of `r A` is smooth on the isotropic scale `r`, with a constant that
depends on the entries of `A⁻¹`. -/
theorem IsCutoff.isSmoothAt {A : Mat d} {r B : ℝ} {x₀ : Vec d} {m : ℕ} {θ : Vec d → ℝ}
    (hA : IsUnit A.det) (hB : ∀ i j, |A⁻¹ i j| ≤ B) (hB0 : 0 ≤ B) (hm : 2 ≤ m)
    (hθ : IsCutoff (r • A) x₀ m θ) : IsSmoothAt r ((1 + d * B) ^ 2) θ where
  contDiff := hθ.contDiff
  deriv_le k hk j x := by
    have hvec : ∀ i, (r • (1 : Mat d)) *ᵥ Pi.single i 1 =
        ∑ l, A⁻¹ l i • ((r • A) *ᵥ Pi.single l (1 : ℝ)) := fun i => by
      have h1 : ∑ l, A⁻¹ l i • ((r • A) *ᵥ Pi.single l (1 : ℝ)) =
          (r • A) *ᵥ (A⁻¹ *ᵥ Pi.single i 1) := by
        have : A⁻¹ *ᵥ Pi.single i (1 : ℝ) = ∑ l, A⁻¹ l i • Pi.single l (1 : ℝ) := by
          funext a
          simp [Finset.sum_apply, Pi.single_apply, mulVec_single]
        rw [this, mulVec_sum]
        simp only [mulVec_smul]
      rw [h1, mulVec_mulVec, smul_mul, Matrix.mul_nonsing_inv _ hA]
    rw [coordDeriv_eq j hθ.contDiff]
    simp only [hvec]
    rw [ContinuousMultilinearMap.map_sum]
    have hterm : ∀ l : Fin k → Fin d, |iteratedFDeriv ℝ k θ x fun i =>
        A⁻¹ (l i) (j i) • ((r • A) *ᵥ Pi.single (l i) (1 : ℝ))| ≤ B ^ k := fun l => by
      rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, abs_mul,
        ← coordDeriv_eq l hθ.contDiff, Finset.abs_prod]
      have h1 : ∏ i, |A⁻¹ (l i) (j i)| ≤ ∏ _i : Fin k, B := by
        gcongr with i
        exact hB _ _
      calc _ ≤ (∏ _i : Fin k, B) * 1 := mul_le_mul h1
            (hθ.deriv_le k (hk.trans hm) l x) (abs_nonneg _) (Finset.prod_nonneg fun _ _ => hB0)
        _ = B ^ k := by simp
    calc _ ≤ ∑ l : Fin k → Fin d, B ^ k :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => hterm l)
      _ = (d * B) ^ k := by simp [mul_pow]
      _ ≤ (1 + d * B) ^ k := by gcongr; linarith
      _ ≤ (1 + d * B) ^ 2 := pow_le_pow_right₀ (by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) hk

/-- `‖A_U⁻¹‖ ≤ (2K)^C`, from (6.22). -/
theorem exists_abs_inv_le (hcomp : MeanComparison.Stmt) (hd : 1 ≤ d) (s : WalkConst) (C₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (𝔟 : CompactBase) (c : ℝ) (n : ℕ) (S : Type) [MeasurableSpace S]
      [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ), 1 < K → ∀ (F : Level d n S)
      (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ a δ₁ : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw →
      F.A.PosDef ∧ ∀ i j, |F.A⁻¹ i j| ≤ (2 * K) ^ C := by
  obtain ⟨c', hcomp⟩ := hcomp d s C₀ hd
  refine ⟨|c'|, abs_nonneg _, fun 𝔟 c n S _ _ V K hK F m κ₀ T₀ a δ₁ cw hm hD => ?_⟩
  have hF := hm.level
  have hU0 : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have hsol : (F.walkEnv V m κ₀).HasSolutions K F.U C₀ := fun E' hE' p => by
    obtain ⟨u, hu⟩ := hD E' hE' p
    exact ⟨u, hu.isSolution, hu.slope_le⟩
  have hM : F.M.PosDef := hF.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 hU0)
  have hAA : F.A * F.A = F.M := psdSqrt_mul_self hM.posSemidef
  have hA : F.A.PosDef := (psdSqrt_posSemidef F.M).posDef_iff_isUnit.2
    (isUnit_of_mul_isUnit_left (hAA ▸ hM.isUnit))
  refine ⟨hA, fun i j => ?_⟩
  obtain ⟨-, h1, -⟩ := hcomp n S (F.walkEnv V m κ₀) K F.U hK.le hF.one_le hm.environment hsol
    F.T F.Km (Level.isMeanMatrix_walkEnv hF.isMeanMatrix m κ₀)
  set v : Vec d := F.A⁻¹ *ᵥ Pi.single j 1 with hv
  have hAv : F.A *ᵥ v = Pi.single j 1 := by
    rw [hv, mulVec_mulVec, Matrix.mul_nonsing_inv _ hA.det_pos.ne'.isUnit, one_mulVec]
  have h2 : √F.U * v ⬝ᵥ F.T *ᵥ v = 1 := by
    have e1 : √F.U * v ⬝ᵥ F.T *ᵥ v = v ⬝ᵥ F.M *ᵥ v := by
      rw [Level.M, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hT : F.Aᵀ = F.A := psdSqrt_transpose F.M
    rw [e1, ← hAA, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hT, hAv]
    simp
  have h3 := (h1 v).1
  rw [h2, Real.rpow_neg (by linarith), inv_mul_le_iff₀ (by positivity), mul_one] at h3
  have h4 : F.A⁻¹ i j = v i := by simp [hv, mulVec_single]
  have h5 : v i ^ 2 ≤ vecNormSq v := by
    have := Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ i)
    rw [sq]; exact this
  have h6 : (2 * K) ^ c' ≤ (2 * K) ^ |c'| := Real.rpow_le_rpow_of_exponent_le h2K (le_abs_self _)
  have h7 : 1 ≤ (2 * K) ^ |c'| := Real.one_le_rpow h2K (abs_nonneg _)
  rw [h4]
  exact abs_le_of_sq_le_sq (by nlinarith) (by positivity)

end HDHC
