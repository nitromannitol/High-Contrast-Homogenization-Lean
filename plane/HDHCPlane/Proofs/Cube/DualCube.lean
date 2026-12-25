import HDHCPlane.Proofs.Cube.DualCube.Multiscale
import HDHCPlane.Statements.Cube.DualCube
import Homogenization.Sobolev.MatchedPair.ScaledPoincare

/-!
# Lemma `l:dualcube`, proof

Proof of `HDHC.Plane.DualCube.Stmt`, from the multiscale decomposition (`DualCube/Multiscale.lean`,
which contains `l:pair` on the descendants) and the Poincaré inequality on cubes of `CoarseGraining`
(`Homogenization/Sobolev/MatchedPair/ScaledPoincare.lean:164`).
-/

open MeasureTheory Homogenization

namespace HDHC.Plane

theorem P3.cube_toSet_eq_axisCube (Q : Cube 2) :
    Q.toSet = axisCube (fun i => Q.center i - Q.side / 2) Q.side := by
  ext x
  simp only [Cube.toSet, axisCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const,
    Set.mem_Ioo]
  refine forall_congr' fun i => and_congr_right' ?_
  constructor <;> intro h <;> linarith

private theorem sqrt_setIntegral_axisCube_le (z : Vec 2) {L : ℝ} (hL : 0 < L)
    [IsFiniteMeasure (volumeMeasureOn (axisCube z L))]
    (v : Homogenization.H1Function (axisCube z L)) :
    √(∫ x in axisCube z L, (v.toFun x - volumeAverage (axisCube z L) v.toFun) ^ 2) ≤
      unitMeanZeroPoincareConst 2 * L *
        ∑ i : Fin 2, √(∫ x in axisCube z L, v.grad x i ^ 2) := by
  have h := scaled_meanZero_poincare z hL v
  have hv : MemLp v.subAverage.toFun 2 (volume.restrict (axisCube z L)) := v.subAverage.memL2
  have hg : ∀ i, MemLp (fun x => v.grad x i) 2 (volume.restrict (axisCube z L)) :=
    fun i => v.gradMemL2 i
  change (eLpNorm v.subAverage.toFun 2 (volume.restrict (axisCube z L))).toReal ≤
    unitMeanZeroPoincareConst 2 * L * ∑ i : Fin 2,
      (eLpNorm (fun x => v.grad x i) 2 (volume.restrict (axisCube z L))).toReal at h
  simp only [P3.toReal_eLpNorm_two hv, fun i => P3.toReal_eLpNorm_two (hg i)] at h
  have hsub : v.subAverage.toFun =
      fun x => v.toFun x - volumeAverage (axisCube z L) v.toFun :=
    funext fun x => H1Function.subAverage_apply v x
  rwa [hsub] at h

/-- Poincaré's inequality on a cube of any side and center. -/
theorem P3.cube_poincare (Q : Cube 2) (hQ : 0 < Q.side) (u : H1Function Q.toSet) :
    (volumeAverage Q.toSet fun x => (u.toFun x - volumeAverage Q.toSet u.toFun) ^ 2) ≤
      2 * (unitMeanZeroPoincareConst 2 * Q.side) ^ 2 *
        volumeAverage Q.toSet fun x => vecNormSq (u.grad x) := by
  have e := P3.cube_toSet_eq_axisCube Q
  set z : Vec 2 := fun i => Q.center i - Q.side / 2
  have hmain : √(∫ x in Q.toSet, (u.toFun x - volumeAverage Q.toSet u.toFun) ^ 2) ≤
      unitMeanZeroPoincareConst 2 * Q.side *
        ∑ i : Fin 2, √(∫ x in Q.toSet, u.grad x i ^ 2) := by
    have hfin : IsFiniteMeasure (volumeMeasureOn (axisCube z Q.side)) := by
      change IsFiniteMeasure (volume.restrict (axisCube z Q.side))
      rw [← e]
      exact isFiniteMeasure_restrict.2 Q.volume_ne_top
    have h := sqrt_setIntegral_axisCube_le z hQ
      (u.toLib.restrict (isOpen_axisCube z Q.side) e.ge)
    change √(∫ x in axisCube z Q.side,
        (u.toFun x - volumeAverage (axisCube z Q.side) u.toFun) ^ 2) ≤
      unitMeanZeroPoincareConst 2 * Q.side *
        ∑ i : Fin 2, √(∫ x in axisCube z Q.side, u.grad x i ^ 2) at h
    rwa [← e] at h
  set X := ∫ x in Q.toSet, (u.toFun x - volumeAverage Q.toSet u.toFun) ^ 2
  set Y : Fin 2 → ℝ := fun i => ∫ x in Q.toSet, u.grad x i ^ 2 with hY
  have hX : 0 ≤ X := integral_nonneg fun _ => sq_nonneg _
  have hY0 : ∀ i, 0 ≤ Y i := fun i => integral_nonneg fun _ => sq_nonneg _
  have hsum : ∫ x in Q.toSet, vecNormSq (u.grad x) = Y 0 + Y 1 := by
    have h : ∀ i, Integrable (fun x => u.grad x i ^ 2) (volume.restrict Q.toSet) :=
      fun i => (u.gradMemL2 i).integrable_sq
    rw [hY]
    change _ = (∫ x in Q.toSet, u.grad x 0 ^ 2) + ∫ x in Q.toSet, u.grad x 1 ^ 2
    rw [← integral_add (h 0) (h 1)]
    simp only [vecNormSq, vecDot, Fin.sum_univ_two, sq]
  have hsq : X ≤ 2 * (unitMeanZeroPoincareConst 2 * Q.side) ^ 2 * (Y 0 + Y 1) := by
    have hC : 0 ≤ unitMeanZeroPoincareConst 2 * Q.side :=
      mul_nonneg (unitMeanZeroPoincareConst_nonneg 2) hQ.le
    rw [Fin.sum_univ_two] at hmain
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hmain 2
    rw [Real.sq_sqrt hX, mul_pow] at h
    have h2 : (√(Y 0) + √(Y 1)) ^ 2 ≤ 2 * (Y 0 + Y 1) := by
      have h3 := add_sq_le (a := √(Y 0)) (b := √(Y 1))
      rwa [Real.sq_sqrt (hY0 0), Real.sq_sqrt (hY0 1)] at h3
    refine h.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans (le_of_eq ?_))
    ring
  unfold volumeAverage
  rw [hsum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-- The oscillations on the descendants of depth `n`. -/
theorem P3.sqrt_descendantsAverage_osc_le (c : Vec 2) (R₀ : TriadicCube 2)
    (u : H1Function (P3.cubeAt c R₀).toSet) (n : ℕ) :
    √(descendantsAverage R₀ n fun P => volumeAverage (P3.cubeAt c P).toSet
        fun x => (u.toFun x - volumeAverage (P3.cubeAt c P).toSet u.toFun) ^ 2) ≤
      2 * unitMeanZeroPoincareConst 2 * (P3.cubeAt c R₀).side * (1 / 3 : ℝ) ^ n *
        l2NormVec (P3.cubeAt c R₀).toSet u.grad := by
  set h := (P3.cubeAt c R₀).side with hh
  have hh0 : 0 < h := P3.cubeAt_side_pos c R₀
  set Cd := unitMeanZeroPoincareConst 2 with hCd
  have hCd0 : 0 ≤ Cd := unitMeanZeroPoincareConst_nonneg 2
  have hint : IntegrableOn (fun x => vecNormSq (u.grad x)) (P3.cubeAt c R₀).toSet := by
    have h := fun i => (u.gradMemL2 i).integrable_sq
    have e : (fun x => vecNormSq (u.grad x)) = fun x => u.grad x 0 ^ 2 + u.grad x 1 ^ 2 := by
      funext x
      simp only [vecNormSq, vecDot, Fin.sum_univ_two, sq]
    rw [e]
    exact (h 0).add (h 1)
  set G := volumeAverage (P3.cubeAt c R₀).toSet fun x => vecNormSq (u.grad x) with hG
  have hG0 : 0 ≤ G :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => vecNormSq_nonneg _)
  have hle : (descendantsAverage R₀ n fun P => volumeAverage (P3.cubeAt c P).toSet
        fun x => (u.toFun x - volumeAverage (P3.cubeAt c P).toSet u.toFun) ^ 2) ≤
      2 * (Cd * (h / 3 ^ n)) ^ 2 * G := by
    rw [hG, P3.volumeAverage_eq_descendantsAverage c R₀ n hint, ← descendantsAverage_mul_left]
    refine descendantsAverage_le_descendantsAverage R₀ n fun P hP => ?_
    have hs := P3.cube_poincare (P3.cubeAt c P) (P3.cubeAt_side_pos c P)
      (P3.restrictH1 u (P3.cubeAt c P).isOpen (P3.cubeAt_subset c hP))
    rw [P3.cubeAt_side_desc c hP] at hs
    exact hs
  have hN : l2NormVec (P3.cubeAt c R₀).toSet u.grad = √G := rfl
  rw [hN, Real.sqrt_le_left (by positivity)]
  refine hle.trans ?_
  rw [mul_pow (2 * Cd * h * (1 / 3 : ℝ) ^ n), Real.sq_sqrt hG0]
  refine mul_le_mul_of_nonneg_right ?_ hG0
  have e : (2 * Cd * h * (1 / 3 : ℝ) ^ n) ^ 2 = 4 * (Cd * (h / 3 ^ n)) ^ 2 := by
    rw [div_pow, one_pow]
    ring
  rw [e]
  nlinarith [sq_nonneg (Cd * (h / 3 ^ n))]

theorem DualCube.proof : DualCube.Stmt := by
  intro γ hγ0 hγ1
  set Cd := unitMeanZeroPoincareConst 2 with hCd
  have hCd0 : 0 ≤ Cd := unitMeanZeroPoincareConst_nonneg 2
  refine ⟨1 + 9 * Cd, by linarith, ?_⟩
  intro Λ Q a hgood
  obtain ⟨i, hi⟩ := hgood.side_eq
  obtain ⟨c, R₀, rfl⟩ : ∃ c R₀, Q = P3.cubeAt c R₀ :=
    ⟨Q.center, originCube 2 i, (P3.cubeAt_originCube Q i hi).symm⟩
  intro w hw ψ b
  set h := (P3.cubeAt c R₀).side with hh
  have hh0 : 0 < h := P3.cubeAt_side_pos c R₀
  set G := l2NormVec (P3.cubeAt c R₀).toSet ψ.grad with hG
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  set Z := pairNorm a.field (P3.cubeAt c R₀).toSet (solPair a.field w.grad) with hZ
  have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
  set F : Vec 2 → ℝ := fun x => blockVecDot b (solPair a.field w.grad x) with hF
  have hFmem : MemLp F 2 (volume.restrict (P3.cubeAt c R₀).toSet) := by
    have hj := (P3.energy_of_subset_cube a _ hh0 (P3.cubeAt c R₀).measurableSet subset_rfl
      w.memLp_grad).1
    have e : F = fun x => (b.1 0 * w.grad x 0 + b.1 1 * w.grad x 1) +
        (b.2 0 * matVecMul (a.field x) (w.grad x) 0 +
          b.2 1 * matVecMul (a.field x) (w.grad x) 1) := by
      funext x
      simp only [hF, blockVecDot, solPair, vecDot, Fin.sum_univ_two]
    rw [e]
    exact (((w.gradMemL2 0).const_mul _).add ((w.gradMemL2 1).const_mul _)).add
      (((hj.eval 0).const_mul _).add ((hj.eval 1).const_mul _))
  set r := √((3 : ℝ) ^ γ) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 7 / 4 := by
    have h3 : (3 : ℝ) ^ γ ≤ 3 := by
      calc (3 : ℝ) ^ γ ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1.le
        _ = 3 := Real.rpow_one _
    rw [hr, Real.sqrt_le_left (by norm_num)]
    linarith
  set B := pairLen b * √Λ * Z with hB
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hZ0
  have hFn : ∀ n, √(descendantsAverage R₀ n fun R =>
        volumeAverage (P3.cubeAt c R).toSet F ^ 2) ≤ r ^ n * B := by
    intro n
    refine (P3.sqrt_descendantsAverage_component_le hgood w hw b n).trans (le_of_eq ?_)
    rw [hB, hr, hZ]
    ring
  set K := 2 * Cd * h * G * B with hK
  have hK0 : 0 ≤ K := by positivity
  have hr3 : r / 3 < 1 := by linarith
  have hsum : Summable fun n : ℕ => K * r * (r / 3) ^ n :=
    (summable_geometric_of_lt_one (by positivity) hr3).mul_left _
  have hmain := P3.abs_volumeAverage_mul_le c R₀ ψ.memL2 hFmem hsum fun n => by
    refine (mul_le_mul (P3.sqrt_descendantsAverage_osc_le c R₀ ψ n) (hFn (n + 1))
      (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [hK, ← hh, ← hG, ← hCd, pow_succ, div_pow, div_pow, one_pow]
    ring
  have htsum : ∑' n : ℕ, K * r * (r / 3) ^ n ≤ K * (21 / 5) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr3, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  have h0 : |volumeAverage (P3.cubeAt c R₀).toSet F| ≤ B := by
    have h := hFn 0
    rwa [P3.descendantsAverage_depth_zero, Real.sqrt_sq_eq_abs, pow_zero, one_mul] at h
  change |volumeAverage (P3.cubeAt c R₀).toSet fun x => ψ.toFun x * F x| ≤ _
  refine hmain.trans ?_
  rw [abs_mul]
  set m := |volumeAverage (P3.cubeAt c R₀).toSet ψ.toFun| with hm
  have hm0 : 0 ≤ m := abs_nonneg _
  have h1 : m * |volumeAverage (P3.cubeAt c R₀).toSet F| + ∑' n : ℕ, K * r * (r / 3) ^ n ≤
      B * (m + 9 * Cd * (h * G)) := by
    have h2 := mul_le_mul_of_nonneg_left h0 hm0
    have h3 : K * (21 / 5) ≤ B * (9 * Cd * (h * G)) := by
      have h4 : 0 ≤ B * (Cd * (h * G)) := by positivity
      rw [hK]
      linarith [show 2 * Cd * h * G * B * (21 / 5) = 42 / 5 * (B * (Cd * (h * G))) by ring,
        show B * (9 * Cd * (h * G)) = 9 * (B * (Cd * (h * G))) by ring]
    linarith [show B * (m + 9 * Cd * (h * G)) = m * B + B * (9 * Cd * (h * G)) by ring]
  refine h1.trans ?_
  have h5 : m + 9 * Cd * (h * G) ≤ (1 + 9 * Cd) * (m + h * G) := by
    have h6 : 0 ≤ 9 * Cd * m + h * G := by positivity
    linarith [show (1 + 9 * Cd) * (m + h * G) =
      m + 9 * Cd * (h * G) + (9 * Cd * m + h * G) by ring]
  refine (mul_le_mul_of_nonneg_left h5 hB0).trans (le_of_eq ?_)
  rw [hB]
  ring

end HDHC.Plane
