module

public import HDHC.Proofs.LowerBound.TestFunction
public import HDHC.Proofs.LowerBound.Voltage

/-!
# The current direction

Target: `HDHC.LowerBound.Stmt`. for a competing current of mean `m e_2` the energy is at
least `m + 3 (m - h)² / (64 h L)`, by testing the divergence equation of `v = j - b e_2` with `F =
zeta(x_1) (1 - 4 (x_2 + L/2))_+`. The Cauchy-Schwarz step is the pointwise inequality `|v|²_{a⁻¹} ≥
2 l v · ∇F - l² |∇F|²_a` with the optimal number `l`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace HDHC.LowerBound

variable {d : ℕ}

/-- Young's inequality with a weight. -/
theorem two_mul_le_inv_mul_sq {w : ℝ} (hw : 0 < w) (l v g : ℝ) :
    2 * l * (v * g) - l ^ 2 * (w * g ^ 2) ≤ w⁻¹ * v ^ 2 := by
  have h : 0 ≤ w⁻¹ * (v - l * (w * g)) ^ 2 :=
    mul_nonneg (inv_nonneg.2 hw.le) (sq_nonneg _)
  have e : w⁻¹ * (v - l * (w * g)) ^ 2 =
      w⁻¹ * v ^ 2 - (2 * l * (v * g) - l ^ 2 * (w * g ^ 2)) := by
    field_simp
    ring
  linarith

/-- The energy of the current `m e_k + F` against the gradient `g`, at one point. -/
theorem le_sum_inv_weight {w g F : Fin d → ℝ} (hw : ∀ j, 0 < w j) (k : Fin d) (m l : ℝ) :
    2 * l * (∑ j, F j * g j) + 2 * l * ((m - w k) * g k) - l ^ 2 * (∑ j, w j * g j ^ 2) +
        2 * F k + (2 * m - w k) ≤
      ∑ j, (w j)⁻¹ * ((Pi.single k m : Vec d) j + F j) ^ 2 := by
  have hpt : ∀ j, 2 * l * (F j * g j) - l ^ 2 * (w j * g j ^ 2) +
      (if j = k then 2 * l * ((m - w k) * g k) + 2 * F k + (2 * m - w k) else 0) ≤
      (w j)⁻¹ * ((Pi.single k m : Vec d) j + F j) ^ 2 := by
    intro j
    by_cases hj : j = k
    · subst hj
      rw [ite_eq_left rfl, Pi.single_eq_same]
      have h := two_mul_le_inv_mul_sq (hw j) l (m + F j - w j) (g j)
      have e : (w j)⁻¹ * (m + F j) ^ 2 =
          (w j)⁻¹ * (m + F j - w j) ^ 2 + (2 * (m + F j - w j) + w j) := by
        have := (hw j).ne'
        field_simp
        ring
      rw [e]
      linarith
    · rw [ite_eq_right hj, add_zero, Pi.single_eq_of_ne hj, zero_add]
      exact two_mul_le_inv_mul_sq (hw j) l (F j) (g j)
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ => hpt j)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_ite_eq' Finset.univ k, ite_eq_left (Finset.mem_univ k)]
  ring

/-! ## The two integrals of the test function -/

/-- `∫ (m - b) ∂_2 F = -(m - h) L^{d-1}`. -/
theorem integral_testH1_pairing (h m : ℝ) {i k : Fin d} (hik : i ≠ k) {L : ℕ} (hL : 0 < L) :
    ∫ x in (centeredCube d L).toSet, (m - layerEntry h (x i)) *
      (testH1 (centeredCube d L) (-((L : ℝ) / 2)) i k).grad x k =
        -((m - h) * ((L : ℝ) ^ d / L)) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have e : ∀ x : Vec d, (m - layerEntry h (x i)) *
      (testH1 (centeredCube d L) (-((L : ℝ) / 2)) i k).grad x k =
        (m - h) * (tent (x i) * deriv (ramp (-((L : ℝ) / 2))) (x k)) := by
    intro x
    rw [testH1_grad_second _ _ hik, ← mul_assoc, sub_layerEntry_mul_tent, mul_assoc]
  simp only [e]
  rw [integral_const_mul, integral_cube_mul hik hLr tent (deriv (ramp (-((L : ℝ) / 2)))),
    integral_tent, integral_deriv_ramp hL]
  field_simp

/-- `∫ |∇F|²_a = (64/3) h L^{d-1}`. -/
theorem integral_testH1_energy (h : ℝ) {i k : Fin d} (hik : i ≠ k) {L : ℕ} (hL : 0 < L) :
    ∫ x in (centeredCube d L).toSet, ∑ j, layerWeight h i k x j *
      (testH1 (centeredCube d L) (-((L : ℝ) / 2)) i k).grad x j ^ 2 =
        64 / 3 * h * ((L : ℝ) ^ d / L) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set c : ℝ := -((L : ℝ) / 2) with hc
  set φ : H1Function (centeredCube d L).toSet := testH1 (centeredCube d L) c i k with hφ
  have g1 : ∀ x, φ.grad x i = deriv tent (x i) * ramp c (x k) := fun x =>
    testH1_grad_first _ _ hik x
  have g2 : ∀ x, φ.grad x k = tent (x i) * deriv (ramp c) (x k) := fun x =>
    testH1_grad_second _ _ hik x
  have g3 : ∀ x j, j ≠ i ∧ j ≠ k → φ.grad x j = 0 := fun x j hj =>
    testH1_grad_other _ _ hj.1 hj.2 x
  clear_value φ
  have e : ∀ x : Vec d, ∑ j, layerWeight h i k x j * φ.grad x j ^ 2 =
      h * φ.grad x i ^ 2 + h * φ.grad x k ^ 2 := by
    intro x
    rw [Fintype.sum_eq_add i k hik fun j hj => by rw [g3 x j hj, zero_pow two_ne_zero, mul_zero]]
    have wi : layerWeight h i k x i = h := ite_eq_right hik
    have wk : layerWeight h i k x k = layerEntry h (x i) := ite_eq_left rfl
    rw [wi, wk, g2, mul_pow, ← mul_assoc, layerEntry_mul_tent_sq, mul_assoc]
  have s : ∀ j, Integrable (fun x : Vec d => h * φ.grad x j ^ 2)
      (volume.restrict (centeredCube d L).toSet) := fun j =>
    (φ.gradMemL2 j).integrable_sq.const_mul h
  have v1 : ∫ x in (centeredCube d L).toSet, φ.grad x i ^ 2 =
      (L * 128) * (1 / 12) * (L : ℝ) ^ d / (L : ℝ) ^ 2 := by
    simp only [g1, mul_pow]
    rw [integral_cube_mul hik hLr (fun t => deriv tent t ^ 2) (fun t => ramp c t ^ 2),
      integral_deriv_tent_sq, hc, integral_ramp_sq hL]
  have v2 : ∫ x in (centeredCube d L).toSet, φ.grad x k ^ 2 =
      (L * (8 / 3)) * 4 * (L : ℝ) ^ d / (L : ℝ) ^ 2 := by
    simp only [g2, mul_pow]
    rw [integral_cube_mul hik hLr (fun t => tent t ^ 2) (fun t => deriv (ramp c) t ^ 2),
      integral_tent_sq, hc, integral_deriv_ramp_sq hL]
  simp only [e]
  rw [integral_add (s i) (s k), integral_const_mul, integral_const_mul, v1, v2]
  field_simp
  ring

/-! ## The lower bound -/

/-- The energy of a competitor of mean `m e_k` against a test function `φ ∈ H¹(Q)` and a number
`l`, on a cube on which `b` has mean `m`. -/
theorem le_integral_energy {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (i k : Fin d) (Q : Cube d)
    {m V : ℝ} (hvol : (volume Q.toSet).toReal = V)
    (hmean : ∫ x in Q.toSet, layerEntry h (x i) = V * m) (l : ℝ) (φ : H1Function Q.toSet)
    (u : H10Function Q.toSet) {F : Vec d → Vec d}
    (hF : IsSolenoidalZeroNormalTrace Q.toSet F) :
    2 * l * (∫ x in Q.toSet, (m - layerEntry h (x i)) * φ.grad x k) -
      l ^ 2 * (∫ x in Q.toSet, ∑ j, layerWeight h i k x j * φ.grad x j ^ 2) + m * V ≤
    ∫ x in Q.toSet, pairEnergy (layerField h i k x) (0 + u.grad x, Pi.single k m + F x) := by
  have : IsFiniteMeasure (volume.restrict Q.toSet) := ⟨by simpa using Q.volume_ne_top.lt_top⟩
  have hbm : AEStronglyMeasurable (fun x : Vec d => layerEntry h (x i))
      (volume.restrict Q.toSet) :=
    ((measurable_layerEntry h).comp (measurable_pi_apply i)).aestronglyMeasurable
  have hb : ∀ x : Vec d, ‖layerEntry h (x i)‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (h0.le.trans (le_layerEntry h1 _))]
    exact layerEntry_le_one h1 _
  have hw : ∀ (x : Vec d) j, 0 < layerWeight h i k x j := fun x j =>
    h0.trans_le (le_layerWeight h1 i k x j)
  have hF2 : ∀ j, MemLp (fun x => F x j) 2 (volume.restrict Q.toSet) := memLp_pi_iff.1 hF.memL2
  have t1 : Integrable (fun x => ∑ j, F x j * φ.grad x j) (volume.restrict Q.toSet) :=
    integrable_finsetSum _ fun j _ => (hF2 j).integrable_mul (φ.gradMemL2 j)
  have t2 : Integrable (fun x => (m - layerEntry h (x i)) * φ.grad x k)
      (volume.restrict Q.toSet) := by
    refine ((φ.gradMemL2 k).integrable (by norm_num)).bdd_mul (c := ‖m‖ + 1)
      (aestronglyMeasurable_const.sub hbm) (Eventually.of_forall fun x => ?_)
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hb x))
  have t3 : Integrable (fun x => ∑ j, layerWeight h i k x j * φ.grad x j ^ 2)
      (volume.restrict Q.toSet) := by
    refine integrable_finsetSum _ fun j _ => ?_
    refine integrable_weight_mul_sq (measurable_layerWeight h i k j) (C := 1) (fun x => ?_)
      (φ.gradMemL2 j)
    rw [Real.norm_of_nonneg (hw x j).le]
    exact layerWeight_le_one h1 i k x j
  have t4 : Integrable (fun x => F x k) (volume.restrict Q.toSet) :=
    (hF2 k).integrable (by norm_num)
  have hbi : Integrable (fun x : Vec d => layerEntry h (x i)) (volume.restrict Q.toSet) :=
    Integrable.of_bound hbm 1 (Eventually.of_forall hb)
  have t5 : Integrable (fun x : Vec d => 2 * m - layerEntry h (x i)) (volume.restrict Q.toSet) :=
    (integrable_const _).sub hbi
  -- the three integrals that do not depend on `φ`
  have v1 : ∫ x in Q.toSet, ∑ j, F x j * φ.grad x j = 0 := hF.orthogonal φ
  have v4 : ∫ x in Q.toSet, F x k = 0 := by
    have e : ∀ x, vecDot (F x) (Pi.single k 1) = F x k := fun x => by
      rw [vecDot_eq_dotProduct, dotProduct_single_one]
    simpa only [e] using hF.integral_dot (Pi.single k 1)
  have v5 : ∫ x in Q.toSet, (2 * m - layerEntry h (x i)) = m * V := by
    rw [integral_sub (integrable_const _) hbi, hmean, integral_const,
      measureReal_restrict_apply_univ, measureReal_def, hvol, smul_eq_mul]
    ring
  have hE : Integrable (fun x => pairEnergy (layerField h i k x)
      (0 + u.grad x, Pi.single k m + F x)) (volume.restrict Q.toSet) :=
    integrable_competitor_energy h0 h1 i k Q (0, Pi.single k m) u hF
  have s1 : Integrable (fun x => 2 * l * (∑ j, F x j * φ.grad x j)) (volume.restrict Q.toSet) :=
    t1.const_mul _
  have s2 : Integrable (fun x => 2 * l * ((m - layerEntry h (x i)) * φ.grad x k))
      (volume.restrict Q.toSet) := t2.const_mul _
  have s3 : Integrable (fun x => l ^ 2 * (∑ j, layerWeight h i k x j * φ.grad x j ^ 2))
      (volume.restrict Q.toSet) := t3.const_mul _
  have s4 : Integrable (fun x => 2 * F x k) (volume.restrict Q.toSet) := t4.const_mul _
  have hlow : ∫ x in Q.toSet, (2 * l * (∑ j, F x j * φ.grad x j) +
      2 * l * ((m - layerEntry h (x i)) * φ.grad x k) -
      l ^ 2 * (∑ j, layerWeight h i k x j * φ.grad x j ^ 2) + 2 * F x k +
      (2 * m - layerEntry h (x i))) =
        2 * l * (∫ x in Q.toSet, (m - layerEntry h (x i)) * φ.grad x k) -
          l ^ 2 * (∫ x in Q.toSet, ∑ j, layerWeight h i k x j * φ.grad x j ^ 2) + m * V := by
    rw [integral_add ?_ t5, integral_add ?_ s4, integral_sub ?_ s3, integral_add s1 s2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, v1, v4, v5]
    · ring
    · exact s1.add s2
    · exact (s1.add s2).sub s3
    · exact ((s1.add s2).sub s3).add s4
  rw [← hlow]
  refine integral_mono ((((s1.add s2).sub s3).add s4).add t5) hE fun x => ?_
  dsimp only
  rw [pairEnergy_layerField h0 h1]
  have h2 : 0 ≤ ∑ j, layerWeight h i k x j * (0 + u.grad x) j ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw x j).le (sq_nonneg _)
  have h3 := le_sum_inv_weight (g := φ.grad x) (F := F x) (hw x) k m l
  have wk : layerWeight h i k x k = layerEntry h (x i) := ite_eq_left rfl
  rw [wk] at h3
  exact h3.trans (le_add_of_nonneg_left h2)

/-- `A(Q_L)[(0, m e_k)] ≥ m + 3 (m - h)² / (64 h L)` with `m = (1 + h) / 2`. -/
theorem le_responseForm_current {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) {i k : Fin d} (hik : i ≠ k)
    {L : ℕ} (hL : 0 < L) :
    (1 + h) / 2 + 3 * ((1 + h) / 2 - h) ^ 2 / (64 * h * L) ≤
      responseForm (centeredCube d L).toSet (layerCoeff h0 h1 i k).field
        (0, Pi.single k ((1 + h) / 2)) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hQ : 0 < (centeredCube d L).side := hLr
  have hV := (centeredCube d L).volume_toReal_pos hQ
  have hvol : (volume (centeredCube d L).toSet).toReal = (L : ℝ) ^ d := by
    rw [(centeredCube d L).volume_toSet, ENNReal.toReal_pow, ENNReal.toReal_ofReal hQ.le]
    rfl
  obtain ⟨u, F, hF, hval⟩ := exists_layerMinimizer h0 h1 i k (centeredCube d L) hQ
    (0, Pi.single k ((1 + h) / 2))
  rw [hval, le_inv_mul_iff₀ hV, hvol]
  have key := le_integral_energy h0 h1 i k (centeredCube d L) hvol
    (integral_layerEntry_cube h hik hL) (-(3 * ((1 + h) / 2 - h) / (64 * h)))
    (testH1 (centeredCube d L) (-((L : ℝ) / 2)) i k) u hF
  rw [integral_testH1_pairing h _ hik hL, integral_testH1_energy h hik hL] at key
  refine le_trans (le_of_eq ?_) key
  have := h0.ne'
  have := hLr.ne'
  field_simp
  ring

end HDHC.LowerBound
