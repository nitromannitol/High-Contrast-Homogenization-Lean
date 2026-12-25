module

public import HDHC.Proofs.Compact.LocalMinimum.Region
public import HDHC.Proofs.Walk.StationaryCancellation.Flat
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Derivatives in two linear coordinates, and the area of the voltage against the mass

Helpers for `PreliminaryMoments.Stmt`, of use wherever a cutoff at one radius is a load at a lower
level: `∂_{LM}^α θ` is bounded by `(d ‖M‖)^{|α|}` times the derivatives `∂_L^β θ`; and `Σ_C
‖y‖²_{ω,C} ≤ 2 Σ_z ∫_{P_z} y² dm` for a mass `m ≥ ω`.
-/

@[expose] public section

open Matrix
open scoped ENNReal ContDiff Topology

namespace HDHC.LocalMin

variable {d n : ℕ}

theorem opNorm_smul_eq (t : ℝ) (A : Mat d) : opNorm (t • A) = |t| * opNorm A := by
  rw [opNorm, opNorm, map_smul, norm_smul, Real.norm_eq_abs]

theorem opNorm_nonneg' (A : Mat d) : 0 ≤ opNorm A := norm_nonneg _

theorem sqrt_vecNormSq_mulVec_le (A : Mat d) (w : Vec d) :
    √(vecNormSq (A *ᵥ w)) ≤ opNorm A * √(vecNormSq w) := by
  simp only [sqrt_vecNormSq, opNorm]
  rw [← Matrix.toEuclideanCLM_toLp]
  exact ContinuousLinearMap.le_opNorm _ _

theorem abs_entry_le_opNorm (A : Mat d) (i j : Fin d) : |A i j| ≤ opNorm A := by
  have h1 := (abs_apply_le_sqrt_vecNormSq (A *ᵥ Pi.single j 1) i).trans
    (sqrt_vecNormSq_mulVec_le A _)
  have h2 : vecNormSq (Pi.single j 1 : Vec d) = 1 := by
    simp [vecNormSq, vecDot, Pi.single_apply]
  rw [h2, Real.sqrt_one, mul_one, mulVec_single_one] at h1
  exact h1

/-- A function that vanishes near `x` has no derivatives at `x`. -/
theorem coordDeriv_eq_zero_of_notMem_tsupport {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (L : Mat d) {k : ℕ} (j : Fin k → Fin d) {f : Vec d → W} {x : Vec d}
    (hx : x ∉ tsupport f) : coordDeriv L j f x = 0 := by
  have hc : Continuous fun w : Vec d => x + L *ᵥ w := by fun_prop
  have h0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  have h1 : (fun w : Vec d => f (x + L *ᵥ w)) =ᶠ[𝓝 0] fun _ => (0 : W) := by
    have h2 : Filter.Tendsto (fun w : Vec d => x + L *ᵥ w) (𝓝 0) (𝓝 x) := by
      have := hc.tendsto 0
      rwa [mulVec_zero, add_zero] at this
    exact h2.eventually h0
  rw [coordDeriv, (h1.iteratedFDeriv ℝ k).eq_of_nhds]
  simp

/-- The derivatives in the coordinates `L M` through those in the coordinates `L`. -/
theorem abs_coordDeriv_mul_le (L M : Mat d) {θ : Vec d → ℝ} (hθ : ContDiff ℝ ∞ θ) {k : ℕ}
    (j : Fin k → Fin d) (x : Vec d) {m : ℝ} (hM : ∀ a b, |M a b| ≤ m)
    (hder : ∀ r : Fin k → Fin d, |coordDeriv L r θ x| ≤ 1) :
    |coordDeriv (L * M) j θ x| ≤ (d * m) ^ k := by
  set g : Vec d → ℝ := fun w => θ (x + L *ᵥ w) with hg
  have hgc : ContDiff ℝ ∞ g := by
    refine hθ.comp (contDiff_const.add ?_)
    exact (LinearMap.toContinuousLinearMap (mulVecLin L)).contDiff
  set T : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (mulVecLin M) with hT
  have h1 : (fun w : Vec d => θ (x + (L * M) *ᵥ w)) = g ∘ T := by
    funext w
    simp only [hg, hT, Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
      mulVecLin_apply, mulVec_mulVec]
  have h2 : (fun i : Fin k => T (Pi.single (j i) 1)) =
      fun i => ∑ a, M a (j i) • (Pi.single a 1 : Vec d) := by
    funext i b
    simp only [hT, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, mulVec_single_one,
      Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, col_apply]
  have h3 : coordDeriv (L * M) j θ x =
      ∑ r : Fin k → Fin d, (∏ i, M (r i) (j i)) * coordDeriv L r θ x := by
    rw [coordDeriv, h1, T.iteratedFDeriv_comp_right hgc 0 (by exact_mod_cast le_top),
      ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, h2,
      ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  rw [h3]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h4 : ∀ r : Fin k → Fin d, |(∏ i, M (r i) (j i)) * coordDeriv L r θ x| ≤ m ^ k := by
    intro r
    rw [abs_mul, Finset.abs_prod]
    have h5 : ∏ i, |M (r i) (j i)| ≤ m ^ k := by
      refine (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hM _ _).trans_eq ?_
      simp
    refine (mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => abs_nonneg _) (hder r)).trans h5
  refine (Finset.sum_le_sum fun r _ => h4 r).trans_eq ?_
  simp [mul_pow]

/-- A load `θ b` with a constant `b` has the derivatives of `θ` times `b`. -/
theorem coordDeriv_smul_const (L : Mat d) {θ : Vec d → ℝ} (hθ : ContDiff ℝ ∞ θ) {k : ℕ}
    (j : Fin k → Fin d) (b : BlockVec d) (x : Vec d) :
    coordDeriv L j (fun y => θ y • b) x = coordDeriv L j θ x • b := by
  have hgc : ContDiff ℝ ∞ fun w : Vec d => θ (x + L *ᵥ w) := by
    refine hθ.comp (contDiff_const.add ?_)
    exact (LinearMap.toContinuousLinearMap (mulVecLin L)).contDiff
  set T : ℝ →L[ℝ] BlockVec d := (1 : ℝ →L[ℝ] ℝ).smulRight b with hT
  have h1 : (fun w : Vec d => θ (x + L *ᵥ w) • b) = T ∘ fun w : Vec d => θ (x + L *ᵥ w) := by
    funext w
    simp [hT]
  rw [coordDeriv, coordDeriv, h1,
    T.iteratedFDeriv_comp_left hgc.contDiffAt (by exact_mod_cast le_top)]
  simp [hT]

/-- A sum over the cells of a quantity of the two cells of each face is twice the sum over the
positive faces. -/
theorem tsum_two_cells (g : (Fin d → ℤ) → FacePlace d n → ℝ≥0∞) :
    ∑' z, ∑ i : Fin d, ∑ s : ({k : Fin d // k ≠ i} → Fin (3 ^ n)),
        (g z ⟨i, s⟩ + g (z - Pi.single i 1) ⟨i, s⟩) =
      2 * ∑' z, ∑ p : FacePlace d n, g z p := by
  have h4 : ∑' z, ∑ p : FacePlace d n, g z p =
      ∑ i : Fin d, ∑ s : ({k : Fin d // k ≠ i} → Fin (3 ^ n)), ∑' z, g z ⟨i, s⟩ := by
    rw [Summable.tsum_finsetSum fun p _ => ENNReal.summable, Fintype.sum_sigma]
  rw [h4, Summable.tsum_finsetSum fun i _ => ENNReal.summable, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Summable.tsum_finsetSum fun s _ => ENNReal.summable, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h5 : ∑' z : Fin d → ℤ, g (z - (Pi.single i 1 : Fin d → ℤ)) ⟨i, s⟩ = ∑' z, g z ⟨i, s⟩ :=
    (Equiv.subRight (Pi.single i 1 : Fin d → ℤ)).tsum_eq fun z => g z ⟨i, s⟩
  rw [ENNReal.tsum_add, h5, two_mul]

theorem areaNormSq_cellVolt (y : Contact d n → ℝ) (z : Fin d → ℤ) :
    areaNormSq (cellVolt y z) =
      ∑ i : Fin d, ∑ s : ({k : Fin d // k ≠ i} → Fin (3 ^ n)),
        (contactArea d n * y (z, ⟨i, s⟩) ^ 2 +
          contactArea d n * y (z - Pi.single i 1, ⟨i, s⟩) ^ 2) := by
  rw [areaNormSq, WalkW10.sum_terminal_faces]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  have e1 : cellVolt y z ⟨i, true, s⟩ = y (z, ⟨i, s⟩) := rfl
  have e2 : cellVolt y z ⟨i, false, s⟩ = y (z - Pi.single i 1, ⟨i, s⟩) := rfl
  rw [e1, e2, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- `Σ_C ‖y‖²_{ω,C} ≤ 2 Σ_z ∫_{P_z} y² dm`: each terminal lies in two cells. -/
theorem tsum_areaNormSq_le (y m : Contact d n → ℝ) (hm : ∀ x, contactArea d n ≤ m x) :
    ∑' z, ENNReal.ofReal (areaNormSq (cellVolt y z)) ≤
      2 * ∑' z, ENNReal.ofReal (faceSum z fun x => m x * y x ^ 2) := by
  have hω := contactArea_pos d n
  have hnn : ∀ t : ℝ, 0 ≤ contactArea d n * t ^ 2 := fun t => mul_nonneg hω.le (sq_nonneg _)
  have h1 : ∀ z, ENNReal.ofReal (areaNormSq (cellVolt y z)) =
      ∑ i : Fin d, ∑ s : ({k : Fin d // k ≠ i} → Fin (3 ^ n)),
        (ENNReal.ofReal (contactArea d n * y (z, ⟨i, s⟩) ^ 2) +
          ENNReal.ofReal (contactArea d n * y (z - Pi.single i 1, ⟨i, s⟩) ^ 2)) := by
    intro z
    rw [areaNormSq_cellVolt, ENNReal.ofReal_sum_of_nonneg fun i _ =>
      Finset.sum_nonneg fun s _ => add_nonneg (hnn _) (hnn _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun s _ => add_nonneg (hnn _) (hnn _)]
    exact Finset.sum_congr rfl fun s _ => ENNReal.ofReal_add (hnn _) (hnn _)
  rw [tsum_congr h1,
    tsum_two_cells fun z p => ENNReal.ofReal (contactArea d n * y (z, p) ^ 2)]
  refine mul_le_mul_right (ENNReal.tsum_le_tsum fun z => ?_) 2
  rw [faceSum, ENNReal.ofReal_sum_of_nonneg fun p _ =>
    mul_nonneg (hω.le.trans (hm _)) (sq_nonneg _)]
  exact Finset.sum_le_sum fun p _ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (hm _) (sq_nonneg _))

end HDHC.LocalMin
