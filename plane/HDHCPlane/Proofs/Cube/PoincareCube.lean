import HDHCPlane.Proofs.Cube.DualCube.Multiscale
import HDHCPlane.Statements.Cube.PoincareCube
import Homogenization.Book.Ch03.Theorems.CoarseCaccioppoliRHS.ZeroTraceValue

/-!
# Lemma `l:poinc`, proof

Proof of `HDHC.Plane.PoincareCube.Stmt`: the multiscale Poincaré inequality of `CoarseGraining`
(`Homogenization/Book/Ch03/Theorems/CoarseCaccioppoliRHS/ZeroTraceValue.lean:144`) with the exponent
`s = (1 + γ) / 2`, and `l:pair` on the descendants (`DualCube/Multiscale.lean`).
-/

open MeasureTheory Homogenization

namespace HDHC.Plane

/-- The averages of the gradient of `f` on a subcube are bounded by those of `∇w` and `𝐚 ∇w`. -/
private theorem vecNormSq_average_le {a : CoeffSpace 2} {U : Set (Vec 2)} {f g : Vec 2 → Vec 2}
    (h : f =ᵐ[volume.restrict U] g ∨
      (fun x => matVecMul rot (f x)) =ᵐ[volume.restrict U]
        fun x => matVecMul (a.field x) (g x)) :
    vecNormSq (fun k => volumeAverage U fun x => f x k) ≤
      vecNormSq (fun k => volumeAverage U fun x => g x k) +
        vecNormSq (fun k => volumeAverage U fun x => matVecMul (a.field x) (g x) k) := by
  rcases h with h | h
  · have e : (fun k => volumeAverage U fun x => f x k) =
        fun k => volumeAverage U fun x => g x k := by
      funext k
      refine volumeAverage_congr_ae ?_
      filter_upwards [h] with x hx
      rw [hx]
    rw [e]
    exact le_add_of_nonneg_right (vecNormSq_nonneg _)
  · have hrot : ∀ v : Vec 2, matVecMul rot v 0 = -v 1 ∧ matVecMul rot v 1 = v 0 := by
      intro v
      simp [matVecMul, rot]
    have h0 : (volumeAverage U fun x => matVecMul (a.field x) (g x) 0) =
        -volumeAverage U fun x => f x 1 := by
      unfold volumeAverage
      rw [← mul_neg, ← integral_neg]
      refine congrArg _ (integral_congr_ae ?_)
      filter_upwards [h] with x hx
      rw [← hx, (hrot _).1]
    have h1 : (volumeAverage U fun x => matVecMul (a.field x) (g x) 1) =
        volumeAverage U fun x => f x 0 := by
      refine volumeAverage_congr_ae ?_
      filter_upwards [h] with x hx
      rw [← hx, (hrot _).2]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (vecNormSq_nonneg _))
    simp only [vecNormSq, vecDot, Fin.sum_univ_two, h0, h1]
    ring

theorem PoincareCube.proof : PoincareCube.Stmt := by
  intro γ hγ0 hγ1
  set t := (1 + γ) / 4 with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  have ht1 : t < 1 / 2 := by rw [ht]; linarith
  set K : ℝ := Book.Ch01.Legacy.fullVectorPoincareConstant (originCube 2 0) *
      (3 : ℝ) ^ (((2 : ℕ) : ℝ) + 1) *
    (((2 : ℕ) : ℝ) * √((1 - Real.rpow 3 (-2 * ((1 / 2 : ℝ) - t)))⁻¹)) with hK
  have hK0 : 0 ≤ K := by
    have := Book.Ch01.Legacy.fullVectorPoincareConstant_nonneg (originCube 2 0)
    positivity
  refine ⟨max 1 (2 * K), le_max_left _ _, ?_⟩
  intro Λ Q a hgood
  obtain ⟨i, hi⟩ := hgood.side_eq
  obtain ⟨c, R₀, rfl⟩ : ∃ c R₀, Q = P3.cubeAt c R₀ :=
    ⟨Q.center, originCube 2 i, (P3.cubeAt_originCube Q i hi).symm⟩
  intro w hw f hf
  have hΛ : 0 ≤ Λ := zero_le_one.trans hgood.one_le
  set h := (P3.cubeAt c R₀).side with hh
  have hh0 : 0 < h := P3.cubeAt_side_pos c R₀
  set Z := pairNorm a.field (P3.cubeAt c R₀).toSet (solPair a.field w.grad) with hZ
  have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
  have hsub : openCubeSet R₀ ⊆ translateSet (-c) (P3.cubeAt c R₀).toSet := by
    intro x hx
    rw [mem_translateSet_iff_sub_mem, sub_neg_eq_add, P3.cubeAt_toSet,
      mem_translateSet_iff_sub_mem, add_sub_cancel_right]
    exact hx
  set u : Homogenization.H1Function (openCubeSet R₀) :=
    (f.toLib.translate (-c)).restrict (isOpen_openCubeSet R₀) hsub with hu
  have huf : u.toFun = fun x => f.toFun (x + c) := by
    funext x
    change f.toFun (x - -c) = _
    rw [sub_neg_eq_add]
  have hug : u.grad = fun x => f.grad (x + c) := by
    funext x
    change f.grad (x - -c) = _
    rw [sub_neg_eq_add]
  have hmain :=
    Book.Ch03.cubeBesovScaleWeight_one_mul_cubeLpNorm_fluctuation_le_grad_negativeBesovTwo
      R₀ u ht0 ht1
  have hconst : Book.Ch01.Legacy.fullVectorPoincareConstant R₀ =
      Book.Ch01.Legacy.fullVectorPoincareConstant (originCube 2 0) := by
    change fullVectorPoincareCubeConstant R₀ = fullVectorPoincareCubeConstant (originCube 2 0)
    rw [fullVectorPoincareCubeConstant_eq_dimensionConstant,
      fullVectorPoincareCubeConstant_eq_dimensionConstant]
  rw [hconst, ← hK] at hmain
  -- the left side is the oscillation
  have hV : 0 < cubeVolume R₀ := pow_pos (zpow_pos three_pos _) _
  have hfmem : MemLp (fun x => f.toFun (x + c)) 2 (volume.restrict (cubeSet R₀)) :=
    P3.memLp_comp_add c R₀ f.memL2
  have hlhs : cubeBesovScaleWeight 1 R₀ * cubeLpNorm R₀ 2 (cubeFluctuation R₀ fun x => u x) =
      h⁻¹ * oscNorm (P3.cubeAt c R₀).toSet f.toFun := by
    have hw1 : cubeBesovScaleWeight 1 R₀ = h⁻¹ := by
      rw [cubeBesovScaleWeight, Real.rpow_neg_one]
      rfl
    have := P3.isFiniteMeasure_cubeSet R₀
    set g : Vec 2 → ℝ := fun x => f.toFun (x + c) - cubeAverage R₀ (fun y => f.toFun (y + c))
      with hg
    have hfl : (cubeFluctuation R₀ fun x => u x) = g := by
      change (fun x => u.toFun x - cubeAverage R₀ u.toFun) = g
      rw [huf]
    have hgmem : MemLp g 2 (normalizedCubeMeasure R₀) := by
      unfold normalizedCubeMeasure cubeMeasure
      exact (hfmem.sub (memLp_const _)).smul_measure ENNReal.ofReal_ne_top
    have hnorm : cubeLpNorm R₀ 2 g = √(cubeAverage R₀ fun x => g x ^ 2) := by
      rw [cubeLpNorm, P3.toReal_eLpNorm_two hgmem,
        cubeAverage_eq_integral_normalizedCubeMeasure]
    rw [hw1, hfl, hnorm]
    congr 1
    rw [oscNorm, l2Norm, P3.volumeAverage_cubeAt, P3.volumeAverage_cubeAt]
  -- the right side is bounded by the energy
  have hsemi : cubeBesovNegativeVectorSeminormTwo R₀ (2 * t) (fun x => u.grad x) ≤
      2 * (√Λ * Z) := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨N, rfl⟩
    have hbound : 0 ≤ 2 * (√Λ * Z) := by positivity
    unfold cubeBesovNegativeVectorPartialSeminormTwo
    rw [Real.sqrt_le_left hbound]
    have hdepth : ∀ j : ℕ,
        cubeBesovNegativeVectorDepthSeminorm R₀ (2 * t) (fun x => u.grad x) j ^ 2 ≤
          Λ * Z ^ 2 * (1 / 3 : ℝ) ^ j := by
      intro j
      have havg : cubeBesovNegativeVectorDepthAverage R₀ (fun x => u.grad x) j ≤
          Λ * ((3 : ℝ) ^ γ) ^ j * Z ^ 2 := by
        refine le_trans ?_ (P3.descendantsAverage_solution_le hgood w hw j)
        refine descendantsAverage_le_descendantsAverage R₀ j fun R hR => ?_
        have hsubR := P3.cubeAt_subset c hR
        have e : cubeAverageVec R (fun x => u.grad x) =
            fun k => volumeAverage (P3.cubeAt c R).toSet fun x => f.grad x k := by
          funext k
          rw [P3.volumeAverage_cubeAt]
          change cubeAverage R (fun x => u.grad x k) = _
          rw [hug]
        rw [e]
        exact vecNormSq_average_le (hf.imp (ae_restrict_of_ae_restrict_of_subset hsubR)
          (ae_restrict_of_ae_restrict_of_subset hsubR))
      have h0 : 0 ≤ cubeBesovNegativeVectorDepthAverage R₀ (fun x => u.grad x) j :=
        cubeBesovNegativeVectorDepthAverage_nonneg _ _ _
      have hw2 : Real.rpow 3 (-(2 * t) * (j : ℝ)) ^ 2 * ((3 : ℝ) ^ γ) ^ j = (1 / 3 : ℝ) ^ j := by
        change ((3 : ℝ) ^ (-(2 * t) * (j : ℝ))) ^ 2 * ((3 : ℝ) ^ γ) ^ j = (1 / 3 : ℝ) ^ j
        rw [← Real.rpow_natCast ((3 : ℝ) ^ (-(2 * t) * (j : ℝ))) 2,
          ← Real.rpow_mul three_pos.le, ← Real.rpow_natCast ((3 : ℝ) ^ γ) j,
          ← Real.rpow_mul three_pos.le, ← Real.rpow_add three_pos, one_div, inv_pow,
          ← Real.rpow_natCast (3 : ℝ) j, ← Real.rpow_neg three_pos.le]
        congr 1
        rw [ht]
        push_cast
        ring
      unfold cubeBesovNegativeVectorDepthSeminorm
      rw [mul_pow, Real.sq_sqrt h0, ← hw2]
      refine (mul_le_mul_of_nonneg_left havg (sq_nonneg _)).trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum fun j _ => hdepth j).trans ?_
    rw [← Finset.mul_sum]
    have hgeom : ∑ j ∈ Finset.range (N + 1), (1 / 3 : ℝ) ^ j ≤ 4 := by
      refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
        (fun _ _ => by positivity)).trans ?_
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    refine (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt hΛ]
    ring
  have hfin := hmain.trans (mul_le_mul_of_nonneg_left hsemi hK0)
  rw [hlhs, inv_mul_le_iff₀ hh0] at hfin
  refine hfin.trans ?_
  have h1 : 2 * K ≤ max 1 (2 * K) := le_max_right _ _
  have h2 : 0 ≤ h * (√Λ * Z) := by positivity
  calc h * (K * (2 * (√Λ * Z))) = 2 * K * (h * (√Λ * Z)) := by ring
    _ ≤ max 1 (2 * K) * (h * (√Λ * Z)) := mul_le_mul_of_nonneg_right h1 h2
    _ = max 1 (2 * K) * √Λ * h * Z := by ring

end HDHC.Plane
