import HDHC.Bridge.Descendants
import HDHCPlane.Proofs.Cube.GoodSymmetry
import HDHCPlane.Proofs.Cube.PairBound
import Homogenization.Besov.Duality.ProjectionLimit
import Homogenization.Besov.Localization
import Homogenization.Geometry.Translation

/-!
# The multiscale decomposition on a cube

Shared helpers of `DualCube.Stmt`, `PoincareCube.Stmt`, `ProductCube.Stmt` and `DualEllipse.Stmt`:
the descendants of a cube of side `3^i` as translates of the triadic cubes of `CoarseGraining`;
averages over them; the bound for `⨍_Q ψ F` by the oscillations of `ψ` and the averages of `F`; and
the bound for the averages of a solution on the descendants of a good cube (`l:pair`).
-/

open MeasureTheory Homogenization

namespace HDHC.Plane.P3

noncomputable section

/-- The `L²` norm of a real function as a square root. -/
theorem toReal_eLpNorm_two {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : (eLpNorm f 2 μ).toReal = √(∫ x, f x ^ 2 ∂μ) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofReal
    (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _),
    Real.sqrt_eq_rpow]
  simp [one_div]

/-! ## The descendants -/

/-- The triadic cube `R` of the library, shifted by `c`. -/
def cubeAt (c : Vec 2) (R : TriadicCube 2) : Cube 2 :=
  ⟨c + (Cube.ofLib R).center, (Cube.ofLib R).side⟩

theorem cubeAt_side (c : Vec 2) (R : TriadicCube 2) : (cubeAt c R).side = (3 : ℝ) ^ R.scale := rfl

theorem cubeAt_side_pos (c : Vec 2) (R : TriadicCube 2) : 0 < (cubeAt c R).side :=
  zpow_pos three_pos _

theorem cubeAt_originCube (Q : Cube 2) (i : ℤ) (hi : Q.side = (3 : ℝ) ^ i) :
    cubeAt Q.center (originCube 2 i) = Q := by
  ext j
  · simp [cubeAt, Cube.ofLib, originCube]
  · exact hi.symm

theorem cubeAt_toSet (c : Vec 2) (R : TriadicCube 2) :
    (cubeAt c R).toSet = translateSet c (openCubeSet R) := by
  ext x
  rw [mem_translateSet_iff_sub_mem, ← Cube.toSet_ofLib]
  refine forall_congr' fun j => ?_
  simp only [cubeAt, Pi.add_apply, Pi.sub_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem isTriadicDescendant_cubeAt (c : Vec 2) (R₀ : TriadicCube 2) :
    ∀ (n : ℕ), ∀ R ∈ descendantsAtDepth R₀ n,
      IsTriadicDescendant (cubeAt c R₀) (cubeAt c R) := by
  intro n
  induction n with
  | zero =>
    intro R hR
    rw [descendantsAtDepth_zero, Finset.mem_singleton] at hR
    rw [hR]
    exact .refl
  | succ n ih =>
    intro R hR
    obtain ⟨S, hS, hRS⟩ := mem_descendantsAtDepth_succ_iff.1 hR
    obtain ⟨e, rfl⟩ := mem_childCubes_iff.1 hRS
    have h : cubeAt c ⟨S.scale - 1, fun j => 3 * S.index j + (e j : ℤ) - 1⟩ =
        (cubeAt c S).third e := by
      have h0 := Cube.third_ofLib S e
      unfold cubeAt
      rw [← h0]
      ext j
      · simp only [Cube.third, Pi.add_apply]
        ring
      · rfl
    rw [h]
    exact (ih S hS).third e

theorem cubeAt_side_desc (c : Vec 2) {R₀ R : TriadicCube 2} {n : ℕ}
    (hR : R ∈ descendantsAtDepth R₀ n) :
    (cubeAt c R).side = (cubeAt c R₀).side / 3 ^ n := by
  rw [cubeAt_side, cubeAt_side, scale_eq_sub_of_mem_descendantsAtDepth hR,
    zpow_sub₀ (three_ne_zero' ℝ), zpow_natCast]

theorem cubeAt_subset (c : Vec 2) {R₀ R : TriadicCube 2} {n : ℕ}
    (hR : R ∈ descendantsAtDepth R₀ n) : (cubeAt c R).toSet ⊆ (cubeAt c R₀).toSet := by
  intro x hx
  rw [cubeAt_toSet, mem_translateSet_iff_sub_mem] at hx ⊢
  exact openCubeSet_subset_of_mem_descendantsAtDepth hR hx

theorem cubeAt_disjoint (c : Vec 2) (R₀ : TriadicCube 2) (n : ℕ) :
    (descendantsAtDepth R₀ n : Set (TriadicCube 2)).PairwiseDisjoint
      fun R => (cubeAt c R).toSet := by
  intro R hR S hS hRS
  have h := pairwiseDisjoint_descendantsAtDepth R₀ n hR hS hRS
  rw [Function.onFun, Set.disjoint_left] at h ⊢
  intro x hx hx'
  rw [cubeAt_toSet, mem_translateSet_iff_sub_mem] at hx hx'
  exact h (openCubeSet_subset_cubeSet R hx) (openCubeSet_subset_cubeSet S hx')

theorem volume_cubeAt_toReal (c : Vec 2) (R : TriadicCube 2) :
    (volume (cubeAt c R).toSet).toReal = (cubeAt c R).side ^ 2 := by
  rw [Cube.volume_toSet, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (cubeAt_side_pos c R).le]

/-! ## Averages -/

theorem volume_real_cube (R : TriadicCube 2) : volume.real (cubeSet R) = cubeVolume R := by
  rw [measureReal_def, volume_cubeSet_toReal]

theorem volumeAverage_cubeAt (c : Vec 2) (R : TriadicCube 2) (g : Vec 2 → ℝ) :
    volumeAverage (cubeAt c R).toSet g = cubeAverage R fun x => g (x + c) := by
  have hv : (volume (cubeAt c R).toSet).toReal = cubeVolume R := volume_cubeAt_toReal c R
  have hi : ∫ x in (cubeAt c R).toSet, g x = ∫ x in cubeSet R, g (x + c) := by
    rw [cubeAt_toSet, ← setIntegral_comp_addRight_translateSet]
    exact setIntegral_congr_set (cubeSet_ae_eq_openCubeSet R).symm
  rw [volumeAverage, cubeAverage, hv, hi]

theorem memLp_comp_add (c : Vec 2) (R : TriadicCube 2) {F : Vec 2 → ℝ}
    (hF : MemLp F 2 (volume.restrict (cubeAt c R).toSet)) :
    MemLp (fun x => F (x + c)) 2 (volume.restrict (cubeSet R)) := by
  rw [cubeAt_toSet] at hF
  rw [Measure.restrict_congr_set (cubeSet_ae_eq_openCubeSet R)]
  exact hF.comp_measurePreserving (measurePreserving_addRight_restrict_translateSet c _)

theorem isFiniteMeasure_cubeSet (R : TriadicCube 2) :
    IsFiniteMeasure (volume.restrict (cubeSet R)) :=
  isFiniteMeasure_restrict.2 (isBounded_cubeSet R).measure_lt_top.ne

theorem volumeAverage_eq_descendantsAverage (c : Vec 2) (R₀ : TriadicCube 2) (n : ℕ)
    {g : Vec 2 → ℝ} (hg : IntegrableOn g (cubeAt c R₀).toSet) :
    volumeAverage (cubeAt c R₀).toSet g =
      descendantsAverage R₀ n fun R => volumeAverage (cubeAt c R).toSet g := by
  have h : IntegrableOn (fun x => g (x + c)) (cubeSet R₀) := by
    rw [cubeAt_toSet] at hg
    unfold IntegrableOn at hg ⊢
    rw [Measure.restrict_congr_set (cubeSet_ae_eq_openCubeSet R₀)]
    exact (measurePreserving_addRight_restrict_translateSet c _).integrable_comp_of_integrable hg
  simp only [volumeAverage_cubeAt]
  exact cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn R₀ n _ h

/-! ## Inequalities for the averages over descendants -/

theorem descendantsAverage_depth_zero (Q : TriadicCube 2) (F : TriadicCube 2 → ℝ) :
    descendantsAverage Q 0 F = F Q := by
  simp [descendantsAverage, descendantsAtDepth_zero]

theorem abs_descendantsAverage_mul_le (Q : TriadicCube 2) (n : ℕ) (x y : TriadicCube 2 → ℝ) :
    |descendantsAverage Q n fun R => x R * y R| ≤
      √(descendantsAverage Q n fun R => x R ^ 2) *
        √(descendantsAverage Q n fun R => y R ^ 2) := by
  unfold descendantsAverage
  set D := descendantsAtDepth Q n
  have hc : 0 ≤ ((D.card : ℝ))⁻¹ := by positivity
  have h := Finset.sum_mul_sq_le_sq_mul_sq D x y
  rw [Real.sqrt_mul hc, Real.sqrt_mul hc, mul_mul_mul_comm, Real.mul_self_sqrt hc, abs_mul,
    abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.abs_le_sqrt h

/-- Minkowski's inequality for the averages over descendants. -/
theorem sqrt_descendantsAverage_add_sq_le (Q : TriadicCube 2) (n : ℕ)
    (x y : TriadicCube 2 → ℝ) :
    √(descendantsAverage Q n fun R => (x R + y R) ^ 2) ≤
      √(descendantsAverage Q n fun R => x R ^ 2) +
        √(descendantsAverage Q n fun R => y R ^ 2) := by
  have h0 : ∀ z : TriadicCube 2 → ℝ, 0 ≤ descendantsAverage Q n fun R => z R ^ 2 :=
    fun z => descendantsAverage_nonneg Q n _ fun _ _ => sq_nonneg _
  have h1 : (descendantsAverage Q n fun R => (x R + y R) ^ 2) =
      (descendantsAverage Q n fun R => x R ^ 2) +
        2 * (descendantsAverage Q n fun R => x R * y R) +
        descendantsAverage Q n fun R => y R ^ 2 := by
    unfold descendantsAverage
    simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  have h2 := (le_abs_self _).trans (abs_descendantsAverage_mul_le Q n x y)
  rw [Real.sqrt_le_left (by positivity), h1, add_sq, Real.sq_sqrt (h0 x), Real.sq_sqrt (h0 y)]
  linarith

theorem sq_cubeAverage_le (R : TriadicCube 2) {f : Vec 2 → ℝ}
    (hf : MemLp f 2 (volume.restrict (cubeSet R))) :
    cubeAverage R f ^ 2 ≤ cubeAverage R fun x => f x ^ 2 := by
  have := isFiniteMeasure_cubeSet R
  have hV : 0 < cubeVolume R := pow_pos (zpow_pos three_pos _) _
  set m := cubeAverage R f with hm
  have h1 : ∫ x in cubeSet R, f x = cubeVolume R * m := by
    rw [hm, cubeAverage, mul_inv_cancel_left₀ hV.ne']
  have h2 : ∫ x in cubeSet R, (f x - m) ^ 2 =
      (∫ x in cubeSet R, f x ^ 2) - cubeVolume R * m ^ 2 := by
    have e : (fun x => (f x - m) ^ 2) = fun x => f x ^ 2 - (2 * m) * f x + m ^ 2 := by
      funext x
      ring
    have hv : volume.real (cubeSet R) = cubeVolume R := volume_real_cube R
    have hi1 : Integrable (fun x => f x ^ 2) (volume.restrict (cubeSet R)) := hf.integrable_sq
    have hi2 : Integrable (fun x => (2 * m) * f x) (volume.restrict (cubeSet R)) :=
      (hf.integrable one_le_two).const_mul _
    have hi3 : Integrable (fun _ : Vec 2 => m ^ 2) (volume.restrict (cubeSet R)) :=
      integrable_const _
    rw [e, integral_add (f := fun x => f x ^ 2 - (2 * m) * f x) (hi1.sub hi2) hi3,
      integral_sub hi1 hi2, integral_const_mul, h1, setIntegral_const, hv, smul_eq_mul]
    ring
  have h3 : 0 ≤ ∫ x in cubeSet R, (f x - m) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [h2] at h3
  rw [cubeAverage, le_inv_mul_iff₀ hV]
  linarith

/-- The mean is the closest constant in `L²`. -/
theorem cubeAverage_sq_sub_mean_le (R : TriadicCube 2) {f : Vec 2 → ℝ}
    (hf : MemLp f 2 (volume.restrict (cubeSet R))) (k : ℝ) :
    (cubeAverage R fun x => (f x - cubeAverage R f) ^ 2) ≤
      cubeAverage R fun x => (f x - k) ^ 2 := by
  have := isFiniteMeasure_cubeSet R
  have hV : 0 < cubeVolume R := pow_pos (zpow_pos three_pos _) _
  set m := cubeAverage R f with hm
  have h1 : ∫ x in cubeSet R, (f x - m) = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrable_const _), setIntegral_const,
      volume_real_cube, smul_eq_mul, hm, cubeAverage, mul_inv_cancel_left₀ hV.ne', sub_self]
  have h2 : ∫ x in cubeSet R, (f x - k) ^ 2 =
      (∫ x in cubeSet R, (f x - m) ^ 2) + cubeVolume R * (m - k) ^ 2 := by
    have e : (fun x => (f x - k) ^ 2) =
        fun x => (f x - m) ^ 2 + (2 * (m - k)) * (f x - m) + (m - k) ^ 2 := by
      funext x
      ring
    have hfm : MemLp (fun x => f x - m) 2 (volume.restrict (cubeSet R)) :=
      hf.sub (memLp_const _)
    have hi1 : Integrable (fun x => (f x - m) ^ 2) (volume.restrict (cubeSet R)) :=
      hfm.integrable_sq
    have hi2 : Integrable (fun x => (2 * (m - k)) * (f x - m))
        (volume.restrict (cubeSet R)) := (hfm.integrable one_le_two).const_mul _
    have hi3 : Integrable (fun _ : Vec 2 => (m - k) ^ 2) (volume.restrict (cubeSet R)) :=
      integrable_const _
    rw [e, integral_add (f := fun x => (f x - m) ^ 2 + (2 * (m - k)) * (f x - m))
      (hi1.add hi2) hi3, integral_add hi1 hi2, integral_const_mul, h1, setIntegral_const,
      volume_real_cube, smul_eq_mul]
    ring
  unfold cubeAverage
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hV.le)
  rw [h2]
  exact le_add_of_nonneg_right (mul_nonneg hV.le (sq_nonneg _))

theorem sq_volumeAverage_le (Q : Cube 2) (hQ : 0 < Q.side) {f : Vec 2 → ℝ}
    (hf : MemLp f 2 (volume.restrict Q.toSet)) :
    volumeAverage Q.toSet f ^ 2 ≤ volumeAverage Q.toSet fun x => f x ^ 2 := by
  have : IsFiniteMeasure (volume.restrict Q.toSet) :=
    isFiniteMeasure_restrict.2 Q.volume_ne_top
  have hV : 0 < volume.real Q.toSet := Q.volume_toReal_pos hQ
  set m := volumeAverage Q.toSet f with hm
  have h1 : ∫ x in Q.toSet, f x = volume.real Q.toSet * m :=
    (mul_inv_cancel_left₀ hV.ne' _).symm
  have h0 : 0 ≤ ∫ x in Q.toSet, (f x - m) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have e : (fun x => (f x - m) ^ 2) = fun x => f x ^ 2 - (2 * m) * f x + m ^ 2 := by
    funext x
    ring
  have j1 : Integrable (fun x => f x ^ 2) (volume.restrict Q.toSet) := hf.integrable_sq
  have j2 : Integrable (fun x => (2 * m) * f x) (volume.restrict Q.toSet) :=
    (hf.integrable one_le_two).const_mul _
  have j3 : Integrable (fun x => f x ^ 2 - (2 * m) * f x) (volume.restrict Q.toSet) := j1.sub j2
  rw [e, integral_add j3 (integrable_const _), integral_sub j1 j2, integral_const_mul, h1,
    setIntegral_const, smul_eq_mul] at h0
  change m ^ 2 ≤ (volume.real Q.toSet)⁻¹ * ∫ x in Q.toSet, f x ^ 2
  rw [le_inv_mul_iff₀ hV]
  linear_combination h0

/-! ## The telescopic sum -/

section Telescope

variable (R₀ : TriadicCube 2) {ψ F : Vec 2 → ℝ}

private theorem memLp_cubeSet_desc {f : Vec 2 → ℝ} (hf : MemLp f 2 (volume.restrict (cubeSet R₀)))
    {n : ℕ} {R : TriadicCube 2} (hR : R ∈ descendantsAtDepth R₀ n) :
    MemLp f 2 (volume.restrict (cubeSet R)) :=
  hf.mono_measure (Measure.restrict_mono (cubeSet_subset_of_mem_descendantsAtDepth hR) le_rfl)

private theorem memLp_normalized {f : Vec 2 → ℝ}
    (hf : MemLp f 2 (volume.restrict (cubeSet R₀))) : MemLp f 2 (normalizedCubeMeasure R₀) := by
  unfold normalizedCubeMeasure cubeMeasure
  exact hf.smul_measure ENNReal.ofReal_ne_top

/-- `⨍ ψ F` is the limit of the averages over the descendants of `ψ_R F_R`. -/
private theorem tendsto_descendantsAverage
    (hψ : MemLp ψ 2 (volume.restrict (cubeSet R₀)))
    (hF : MemLp F 2 (volume.restrict (cubeSet R₀))) :
    Filter.Tendsto
      (fun n => descendantsAverage R₀ (n + 1) fun R => cubeAverage R ψ * cubeAverage R F)
      Filter.atTop (nhds (cubeAverage R₀ fun x => ψ x * F x)) := by
  have h2 : cubeBesovConjExponent 2 = 2 := by
    have : (2 : ENNReal).HolderConjugate 2 := inferInstance
    unfold cubeBesovConjExponent
    exact ENNReal.HolderConjugate.conjExponent_eq
  have h := tendsto_cubeBesovPairing_projection_left_of_memLp R₀ 2 ψ F
    (memLp_normalized R₀ hψ) (by rw [h2]; exact memLp_normalized R₀ hF) one_le_two
    (by simp) (by rw [h2]; simp)
  refine h.congr fun n => ?_
  have hint : IntegrableOn (fun x => cubeProjection R₀ (n + 1) ψ x * F x) (cubeSet R₀) := by
    have hp : MemLp (cubeProjection R₀ (n + 1) ψ) 2 (volume.restrict (cubeSet R₀)) := by
      have hp' := cubeProjection_memLp R₀ (n + 1) 2 ψ
      unfold normalizedCubeMeasure cubeMeasure at hp'
      have hV : 0 < cubeVolume R₀ := pow_pos (zpow_pos three_pos _) _
      have h0 : ENNReal.ofReal (cubeVolume R₀)⁻¹ ≠ 0 :=
        (ENNReal.ofReal_pos.2 (inv_pos.2 hV)).ne'
      have := hp'.smul_measure (c := (ENNReal.ofReal (cubeVolume R₀)⁻¹)⁻¹)
        (ENNReal.inv_ne_top.2 h0)
      rwa [smul_smul, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_smul] at this
    exact hp.integrable_mul hF
  unfold cubeBesovPairing
  rw [cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn R₀ (n + 1) _ hint]
  unfold descendantsAverage
  refine congrArg _ (Finset.sum_congr rfl fun R hR => ?_)
  have e : ∫ x in cubeSet R, cubeProjection R₀ (n + 1) ψ x * F x =
      ∫ x in cubeSet R, cubeAverage R ψ * F x :=
    setIntegral_congr_fun (measurableSet_cubeSet R) fun x hx => by
      rw [cubeProjection_eq_cubeAverage_of_mem_descendantsAtDepth ψ hR hx]
  unfold cubeAverage at e ⊢
  rw [e, integral_const_mul]
  ring

/-- One step of the telescopic sum: the increment is paired with the oscillation of `ψ`. -/
private theorem abs_step_le (hψ : MemLp ψ 2 (volume.restrict (cubeSet R₀)))
    (hF : MemLp F 2 (volume.restrict (cubeSet R₀))) (n : ℕ) :
    |(descendantsAverage R₀ (n + 1) fun R => cubeAverage R ψ * cubeAverage R F) -
        descendantsAverage R₀ n fun R => cubeAverage R ψ * cubeAverage R F| ≤
      √(descendantsAverage R₀ n fun P =>
          cubeAverage P fun x => (ψ x - cubeAverage P ψ) ^ 2) *
        √(descendantsAverage R₀ (n + 1) fun R => cubeAverage R F ^ 2) := by
  set X : TriadicCube 2 → ℝ := fun P =>
    descendantsAverage P 1 fun R => (cubeAverage R ψ - cubeAverage P ψ) ^ 2 with hX
  set Y : TriadicCube 2 → ℝ := fun P => descendantsAverage P 1 fun R => cubeAverage R F ^ 2 with hY
  have hX0 : ∀ P, 0 ≤ X P := fun P =>
    descendantsAverage_nonneg P 1 _ fun _ _ => sq_nonneg _
  have hY0 : ∀ P, 0 ≤ Y P := fun P =>
    descendantsAverage_nonneg P 1 _ fun _ _ => sq_nonneg _
  have hstep : (descendantsAverage R₀ (n + 1) fun R => cubeAverage R ψ * cubeAverage R F) -
      (descendantsAverage R₀ n fun R => cubeAverage R ψ * cubeAverage R F) =
      descendantsAverage R₀ n fun P => descendantsAverage P 1 fun R =>
        (cubeAverage R ψ - cubeAverage P ψ) * cubeAverage R F := by
    rw [descendantsAverage_succ_eq_descendantsAverage_descendantsAverage]
    unfold descendantsAverage
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun P hP => ?_)
    have hFP : cubeAverage P F =
        descendantsAverage P 1 fun R => cubeAverage R F := by
      have := isFiniteMeasure_cubeSet P
      exact cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn P 1 F
        ((memLp_cubeSet_desc R₀ hF hP).integrable one_le_two)
    rw [hFP]
    unfold descendantsAverage
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have h1 : |descendantsAverage R₀ n fun P => descendantsAverage P 1 fun R =>
        (cubeAverage R ψ - cubeAverage P ψ) * cubeAverage R F| ≤
      descendantsAverage R₀ n fun P => √(X P) * √(Y P) := by
    have habs : ∀ z : TriadicCube 2 → ℝ, |descendantsAverage R₀ n z| ≤
        descendantsAverage R₀ n fun P => |z P| := by
      intro z
      unfold descendantsAverage
      rw [abs_mul, abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ ((descendantsAtDepth R₀ n).card : ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    exact (habs _).trans (descendantsAverage_le_descendantsAverage R₀ n fun P _ =>
      abs_descendantsAverage_mul_le P 1 _ _)
  have h2 : (descendantsAverage R₀ n fun P => √(X P) * √(Y P)) ≤
      √(descendantsAverage R₀ n X) * √(descendantsAverage R₀ n Y) := by
    refine (le_abs_self _).trans ((abs_descendantsAverage_mul_le R₀ n _ _).trans
      (le_of_eq ?_))
    simp only [Real.sq_sqrt (hX0 _), Real.sq_sqrt (hY0 _)]
  have h3 : descendantsAverage R₀ n Y =
      descendantsAverage R₀ (n + 1) fun R => cubeAverage R F ^ 2 :=
    (descendantsAverage_succ_eq_descendantsAverage_descendantsAverage R₀ n _).symm
  have h4 : descendantsAverage R₀ n X ≤ descendantsAverage R₀ n fun P =>
      cubeAverage P fun x => (ψ x - cubeAverage P ψ) ^ 2 := by
    refine descendantsAverage_le_descendantsAverage R₀ n fun P hP => ?_
    have := isFiniteMeasure_cubeSet P
    have hψP := memLp_cubeSet_desc R₀ hψ hP
    have hsub : MemLp (fun x => ψ x - cubeAverage P ψ) 2 (volume.restrict (cubeSet P)) :=
      hψP.sub (memLp_const _)
    rw [cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn P 1 _ hsub.integrable_sq]
    refine descendantsAverage_le_descendantsAverage P 1 fun R hR => ?_
    have := isFiniteMeasure_cubeSet R
    have hψR := memLp_cubeSet_desc P hψP hR
    have e : cubeAverage R (fun x => ψ x - cubeAverage P ψ) =
        cubeAverage R ψ - cubeAverage P ψ := by
      have hV : 0 < cubeVolume R := pow_pos (zpow_pos three_pos _) _
      unfold cubeAverage
      rw [integral_sub (hψR.integrable one_le_two) (integrable_const _), setIntegral_const,
        volume_real_cube, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hV.ne']
    rw [← e]
    exact sq_cubeAverage_le R (hψR.sub (memLp_const _))
  rw [hstep]
  refine h1.trans (h2.trans ?_)
  rw [h3]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h4) (Real.sqrt_nonneg _)

private theorem abs_cubeAverage_mul_le (hψ : MemLp ψ 2 (volume.restrict (cubeSet R₀)))
    (hF : MemLp F 2 (volume.restrict (cubeSet R₀))) {t : ℕ → ℝ} (ht : Summable t)
    (h : ∀ n, √(descendantsAverage R₀ n fun P =>
          cubeAverage P fun x => (ψ x - cubeAverage P ψ) ^ 2) *
        √(descendantsAverage R₀ (n + 1) fun R => cubeAverage R F ^ 2) ≤ t n) :
    |cubeAverage R₀ fun x => ψ x * F x| ≤
      |cubeAverage R₀ ψ * cubeAverage R₀ F| + ∑' n, t n := by
  set s : ℕ → ℝ := fun n =>
    descendantsAverage R₀ n fun R => cubeAverage R ψ * cubeAverage R F with hs
  have ht0 : ∀ n, 0 ≤ t n := fun n =>
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (h n)
  have hs0 : s 0 = cubeAverage R₀ ψ * cubeAverage R₀ F := descendantsAverage_depth_zero R₀ _
  have hstep : ∀ n, |s n| ≤ |s 0| + ∑ k ∈ Finset.range n, t k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := (abs_step_le R₀ hψ hF n).trans (h n)
      have h2 := abs_sub_abs_le_abs_sub (s (n + 1)) (s n)
      rw [Finset.sum_range_succ]
      linarith
  rw [← hs0]
  refine le_of_tendsto (tendsto_descendantsAverage R₀ hψ hF).abs
    (Filter.Eventually.of_forall fun n => (hstep (n + 1)).trans ?_)
  exact add_le_add_right (ht.sum_le_tsum _ fun k _ => ht0 k) _

end Telescope

/-- The multiscale bound for `⨍_Q ψ F`, `Q` a cube of side `3^i`. -/
theorem abs_volumeAverage_mul_le (c : Vec 2) (R₀ : TriadicCube 2) {ψ F : Vec 2 → ℝ}
    (hψ : MemLp ψ 2 (volume.restrict (cubeAt c R₀).toSet))
    (hF : MemLp F 2 (volume.restrict (cubeAt c R₀).toSet)) {t : ℕ → ℝ} (ht : Summable t)
    (h : ∀ n, √(descendantsAverage R₀ n fun P => volumeAverage (cubeAt c P).toSet
          fun x => (ψ x - volumeAverage (cubeAt c P).toSet ψ) ^ 2) *
        √(descendantsAverage R₀ (n + 1) fun R => volumeAverage (cubeAt c R).toSet F ^ 2) ≤
          t n) :
    |volumeAverage (cubeAt c R₀).toSet fun x => ψ x * F x| ≤
      |volumeAverage (cubeAt c R₀).toSet ψ * volumeAverage (cubeAt c R₀).toSet F| +
        ∑' n, t n := by
  simp only [volumeAverage_cubeAt] at h ⊢
  exact abs_cubeAverage_mul_le R₀ (memLp_comp_add c R₀ hψ) (memLp_comp_add c R₀ hF) ht h

/-! ## Solutions on the descendants of a good cube -/

/-- The restriction of an `H¹` function to an open subset. -/
def restrictH1 {U V : Set (Vec 2)} (u : H1Function U) (hV : IsOpen V) (hVU : V ⊆ U) :
    H1Function V := H1Function.ofLib (u.toLib.restrict hV hVU)

@[simp] theorem restrictH1_toFun {U V : Set (Vec 2)} (u : H1Function U) (hV : IsOpen V)
    (hVU : V ⊆ U) : (restrictH1 u hV hVU).toFun = u.toFun := rfl

@[simp] theorem restrictH1_grad {U V : Set (Vec 2)} (u : H1Function U) (hV : IsOpen V)
    (hVU : V ⊆ U) : (restrictH1 u hV hVU).grad = u.grad := rfl

theorem isWeakSol_mono {A : CoeffField 2} {U V : Set (Vec 2)} {g : Vec 2 → Vec 2}
    (h : IsWeakSol A U g) (hVU : V ⊆ U) : IsWeakSol A V g := by
  intro φ hφ
  have h0 : ∀ W : Set (Vec 2), tsupport φ ⊆ W →
      ∫ x in W, vecDot (matVecMul (A x) (g x)) (grad φ x) =
        ∫ x, vecDot (matVecMul (A x) (g x)) (grad φ x) := by
    intro W hW
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have : grad φ x = 0 := by
      funext i
      have hx' : x ∉ tsupport φ := fun h' => hx (hW h')
      simp [grad, fderiv_of_notMem_tsupport ℝ hx']
    simp [this, vecDot]
  rw [h0 V hφ.tsupport_subset, ← h0 U (hφ.tsupport_subset.trans hVU)]
  exact h φ ⟨hφ.contDiff, hφ.hasCompactSupport, hφ.tsupport_subset.trans hVU⟩

/-- On a subset of a cube, the flux of a square integrable field is square integrable, and its
energy is integrable and nonnegative. -/
theorem energy_of_subset_cube (a : CoeffSpace 2) (Q : Cube 2) (hQ : 0 < Q.side)
    {U : Set (Vec 2)} (hU : MeasurableSet U) (hUQ : U ⊆ Q.toSet) {g : Vec 2 → Vec 2}
    (hg : MemLp g 2 (volume.restrict U)) :
    MemLp (fun x => matVecMul (a.field x) (g x)) 2 (volume.restrict U) ∧
      Integrable (fun x => pairEnergy (a.field x) (solPair a.field g x)) (volume.restrict U) ∧
      ∀ᵐ x ∂volume.restrict U, 0 ≤ pairEnergy (a.field x) (solPair a.field g x) := by
  obtain ⟨A, hA⟩ := a.exists_coeffOn Q hQ
  have hg' : MemLp (U.indicator g) 2 (volume.restrict (Q.domain hQ).carrier) :=
    ((memLp_indicator_iff_restrict hU).2 hg).restrict _
  have hres : (volume.restrict Q.toSet).restrict U = volume.restrict U := by
    rw [Measure.restrict_restrict hU, Set.inter_eq_left.2 hUQ]
  have hell : ∀ᵐ x ∂volume.restrict U, IsEllipticMatrix A.lam A.Lam (a.field x) := by
    have h : ∀ᵐ x ∂volume.restrict Q.toSet, IsEllipticMatrix A.lam A.Lam (a.field x) := by
      rw [← hA]
      exact A.aeElliptic
    rw [← hres]
    exact ae_restrict_of_ae h
  have h1 : MemLp (fun x => matVecMul (a.field x) (g x)) 2 (volume.restrict U) := by
    have h := (P2.memLp_flux_coeffOn A hg').restrict U
    change MemLp _ 2 ((volume.restrict Q.toSet).restrict U) at h
    rw [hres, hA] at h
    refine h.ae_eq ?_
    filter_upwards [ae_restrict_mem hU] with x hx
    rw [Set.indicator_of_mem hx]
  have h2 : Integrable (fun x => vecDot (g x) (matVecMul (symmPart (a.field x)) (g x)))
      (volume.restrict U) := by
    have h := (P2.integrable_symmEnergy A (B := a.field) (by rw [hA]) hg').restrict (s := U)
    change Integrable _ ((volume.restrict Q.toSet).restrict U) at h
    rw [hres] at h
    refine h.congr ?_
    filter_upwards [ae_restrict_mem hU] with x hx
    rw [Set.indicator_of_mem hx]
  refine ⟨h1, (h2.const_mul 2).congr ?_, ?_⟩
  · filter_upwards [hell] with x hx
    exact (P2.pairEnergy_self_flux hx _).symm
  · filter_upwards [hell] with x hx
    rw [solPair, P2.pairEnergy_self_flux hx]
    exact mul_nonneg zero_le_two (P2.vecDot_symmPart_nonneg hx _)

theorem pairNorm_sq {A : CoeffField 2} {U : Set (Vec 2)} {Z : Vec 2 → BlockVec 2}
    (h : ∀ᵐ x ∂volume.restrict U, 0 ≤ pairEnergy (A x) (Z x)) :
    pairNorm A U Z ^ 2 = volumeAverage U fun x => pairEnergy (A x) (Z x) :=
  Real.sq_sqrt (mul_nonneg (by positivity) (integral_nonneg_of_ae h))

/-- `l:pair` on the descendants of depth `n` of a good cube, averaged: the averages of the
gradient and of the flux of a solution have mean square at most `Λ 3^{nγ} ⟨Z⟩²`. -/
theorem descendantsAverage_solution_le {γ Λ : ℝ} {c : Vec 2}
    {R₀ : TriadicCube 2} {a : CoeffSpace 2} (hgood : IsGood γ Λ (cubeAt c R₀) a)
    (w : H1Function (cubeAt c R₀).toSet) (hw : IsWeakSol a.field (cubeAt c R₀).toSet w.grad)
    (n : ℕ) :
    (descendantsAverage R₀ n fun R =>
        vecNormSq (fun k => volumeAverage (cubeAt c R).toSet fun x => w.grad x k) +
          vecNormSq (fun k => volumeAverage (cubeAt c R).toSet fun x =>
            matVecMul (a.field x) (w.grad x) k)) ≤
      Λ * ((3 : ℝ) ^ γ) ^ n *
        pairNorm a.field (cubeAt c R₀).toSet (solPair a.field w.grad) ^ 2 := by
  have hQ := cubeAt_side_pos c R₀
  obtain ⟨_, hint, hnn⟩ := energy_of_subset_cube a _ hQ (cubeAt c R₀).measurableSet
    subset_rfl w.memLp_grad
  rw [pairNorm_sq hnn, volumeAverage_eq_descendantsAverage c R₀ n hint,
    ← descendantsAverage_mul_left]
  refine descendantsAverage_le_descendantsAverage R₀ n fun R hR => ?_
  have hsub := cubeAt_subset c hR
  have hd := isTriadicDescendant_cubeAt c R₀ n R hR
  have hR0 := cubeAt_side_pos c R
  have hratio : ((cubeAt c R₀).side / (cubeAt c R).side) ^ γ = ((3 : ℝ) ^ γ) ^ n := by
    rw [cubeAt_side_desc c hR, div_div_cancel₀ hQ.ne', ← Real.rpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_mul three_pos.le, ← Real.rpow_mul three_pos.le,
      mul_comm]
  have h := PairBound.proof (cubeAt c R) hR0 a (Λ * ((3 : ℝ) ^ γ) ^ n)
    (fun b => by rw [← hratio]; exact hgood.bound _ hd b)
    (restrictH1 w (cubeAt c R).isOpen hsub) (isWeakSol_mono hw hsub)
  obtain ⟨_, _, hnnR⟩ := energy_of_subset_cube a _ hR0 (cubeAt c R).measurableSet
    subset_rfl (restrictH1 w (cubeAt c R).isOpen hsub).memLp_grad
  rw [pairNorm_sq hnnR] at h
  exact h

/-- The same for the component `b · Z_w`. -/
theorem sqrt_descendantsAverage_component_le {γ Λ : ℝ} {c : Vec 2}
    {R₀ : TriadicCube 2} {a : CoeffSpace 2} (hgood : IsGood γ Λ (cubeAt c R₀) a)
    (w : H1Function (cubeAt c R₀).toSet) (hw : IsWeakSol a.field (cubeAt c R₀).toSet w.grad)
    (b : BlockVec 2) (n : ℕ) :
    √(descendantsAverage R₀ n fun R => volumeAverage (cubeAt c R).toSet
        (fun x => blockVecDot b (solPair a.field w.grad x)) ^ 2) ≤
      pairLen b * √Λ * √((3 : ℝ) ^ γ) ^ n *
        pairNorm a.field (cubeAt c R₀).toSet (solPair a.field w.grad) := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans hgood.one_le
  have hP : 0 ≤ pairNorm a.field (cubeAt c R₀).toSet (solPair a.field w.grad) :=
    Real.sqrt_nonneg _
  have hb : 0 ≤ vecNormSq b.1 + vecNormSq b.2 :=
    add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
  have h3 : (0 : ℝ) ≤ 3 ^ γ := Real.rpow_nonneg three_pos.le _
  have h : (descendantsAverage R₀ n fun R => volumeAverage (cubeAt c R).toSet
        (fun x => blockVecDot b (solPair a.field w.grad x)) ^ 2) ≤
      (vecNormSq b.1 + vecNormSq b.2) * (Λ * ((3 : ℝ) ^ γ) ^ n *
        pairNorm a.field (cubeAt c R₀).toSet (solPair a.field w.grad) ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (descendantsAverage_solution_le hgood w hw n) hb)
    rw [← descendantsAverage_mul_left]
    refine descendantsAverage_le_descendantsAverage R₀ n fun R hR => ?_
    have hsub := cubeAt_subset c hR
    have hg : MemLp w.grad 2 (volume.restrict (cubeAt c R).toSet) :=
      (restrictH1 w (cubeAt c R).isOpen hsub).memLp_grad
    have hj := (energy_of_subset_cube a _ (cubeAt_side_pos c R) (cubeAt c R).measurableSet
      subset_rfl hg).1
    have : IsFiniteMeasure (volume.restrict (cubeAt c R).toSet) :=
      isFiniteMeasure_restrict.2 (cubeAt c R).volume_ne_top
    set G : Vec 2 := fun k => volumeAverage (cubeAt c R).toSet fun x => w.grad x k with hG
    set J : Vec 2 := fun k => volumeAverage (cubeAt c R).toSet fun x =>
      matVecMul (a.field x) (w.grad x) k with hJ
    have havg : volumeAverage (cubeAt c R).toSet
        (fun x => blockVecDot b (solPair a.field w.grad x)) = vecDot b.1 G + vecDot b.2 J := by
      have h1 : ∀ k, Integrable (fun x => w.grad x k)
          (volume.restrict (cubeAt c R).toSet) := fun k => (hg.eval k).integrable one_le_two
      have h2 : ∀ k, Integrable (fun x => matVecMul (a.field x) (w.grad x) k)
          (volume.restrict (cubeAt c R).toSet) := fun k => (hj.eval k).integrable one_le_two
      simp only [hG, hJ, volumeAverage, blockVecDot, solPair, vecDot, Fin.sum_univ_two]
      have i1 : Integrable (fun x => b.1 0 * w.grad x 0 + b.1 1 * w.grad x 1)
          (volume.restrict (cubeAt c R).toSet) := ((h1 0).const_mul _).add ((h1 1).const_mul _)
      have i2 : Integrable (fun x => b.2 0 * matVecMul (a.field x) (w.grad x) 0 +
          b.2 1 * matVecMul (a.field x) (w.grad x) 1) (volume.restrict (cubeAt c R).toSet) :=
        ((h2 0).const_mul _).add ((h2 1).const_mul _)
      rw [integral_add i1 i2, integral_add ((h1 0).const_mul _) ((h1 1).const_mul _),
        integral_add ((h2 0).const_mul _) ((h2 1).const_mul _)]
      simp only [integral_const_mul]
      ring
    rw [havg]
    simp only [vecNormSq, vecDot, Fin.sum_univ_two]
    nlinarith [sq_nonneg (b.1 0 * G 1 - b.1 1 * G 0), sq_nonneg (b.1 0 * J 0 - b.2 0 * G 0),
      sq_nonneg (b.1 0 * J 1 - b.2 1 * G 0), sq_nonneg (b.1 1 * J 0 - b.2 0 * G 1),
      sq_nonneg (b.1 1 * J 1 - b.2 1 * G 1), sq_nonneg (b.2 0 * J 1 - b.2 1 * J 0)]
  refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
  rw [Real.sqrt_mul hb, Real.sqrt_mul (mul_nonneg hΛ (pow_nonneg h3 _)), Real.sqrt_mul hΛ,
    Real.sqrt_sq hP, pairLen]
  have hpow : √(((3 : ℝ) ^ γ) ^ n) = √((3 : ℝ) ^ γ) ^ n := by
    rw [Real.sqrt_eq_iff_eq_sq (pow_nonneg h3 _) (pow_nonneg (Real.sqrt_nonneg _) _),
      ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt h3]
  rw [hpow]
  ring

end

end HDHC.Plane.P3
