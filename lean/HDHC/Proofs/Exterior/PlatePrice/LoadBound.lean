module

public import HDHC.Proofs.Compact.LowerLevelMeans.Patches
public import HDHC.Proofs.Compact.CoordDeriv
public import HDHC.Proofs.Compact.PointwiseLoads
public import HDHC.Proofs.Compact.ShapeAxioms.Forms
public import HDHC.Proofs.Exterior.PlatePrice.Cutoff
public import HDHC.Proofs.Exterior.PlatePrice.LevelZ

/-!
# The load of a box and the sum of its patch integrals

For the lemma on the price of the plates: the load `b = (∇ξ, K ∇ξ)` of the cutoff of a box, its
form, and the sum of its integrals over the patches of a lower level.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.ExtE

variable {e : Fin 4 → Vec 4} {R : Fin 4 → ℝ} {y : Vec 4} {Km : Mat 4}

/-- The load `(∇ξ, K ∇ξ)` of the cutoff `ξ` of a box. -/
noncomputable def boxLoad (e : Fin 4 → Vec 4) (R : Fin 4 → ℝ) (y : Vec 4) (Km : Mat 4) :
    Vec 4 → BlockVec 4 := fun x =>
  (GridHit.vgrad (boxCut e R y) x, Km *ᵥ GridHit.vgrad (boxCut e R y) x)

theorem contDiff_boxLoad : ContDiff ℝ ∞ (boxLoad e R y Km) :=
  contDiff_vgrad_boxCut.prodMk
    ((LinearMap.toContinuousLinearMap (mulVecLin Km)).contDiff.comp contDiff_vgrad_boxCut)

theorem tsupport_boxLoad_subset :
    tsupport (boxLoad e R y Km) ⊆ tsupport (GridHit.vgrad (boxCut e R y)) := by
  refine closure_mono fun x hx h => hx ?_
  simp [boxLoad, h]

theorem isLoadField_boxLoad (hR : ∀ i, 0 < R i)
    (he : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0) (h : ℕ) :
    IsLoadField h (boxLoad e R y Km) := by
  refine ⟨contDiff_boxLoad.of_le (mod_cast le_top), ?_⟩
  exact HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_vgrad_boxCut hR he)
    ((subset_tsupport _).trans tsupport_boxLoad_subset)

/-- The derivatives of the load are the pairs of the derivatives of the gradient. -/
theorem coordDeriv_boxLoad (L : Mat 4) {k : ℕ} (j : Fin k → Fin 4) (x : Vec 4) :
    coordDeriv L j (boxLoad e R y Km) x =
      (coordDeriv L j (GridHit.vgrad (boxCut e R y)) x,
        Km *ᵥ coordDeriv L j (GridHit.vgrad (boxCut e R y)) x) :=
  coordDeriv_clm L j contDiff_vgrad_boxCut ((ContinuousLinearMap.id ℝ (Vec 4)).prod
    (LinearMap.toContinuousLinearMap (mulVecLin Km))) x

/-- On the pairs `(p, K p)` the form is `|A p|² / U`. -/
theorem form_pair_eq {n : ℕ} {S : Type*} (G : Level 4 n S) (hM : G.M.PosSemidef) (hU : 0 < G.U)
    (p : Vec 4) : G.form (p, G.Km *ᵥ p) = vecNormSq (G.A *ᵥ p) / G.U := by
  have h1 : vecNormSq (G.A *ᵥ p) = √G.U * (p ⬝ᵥ (G.T *ᵥ p)) := by
    rw [Level.A, CompactK1.vecNormSq_psdSqrt hM, Level.M, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  have h2 : G.form (p, G.Km *ᵥ p) = (p ⬝ᵥ (G.T *ᵥ p)) / √G.U := by
    simp [Level.form, meanForm]
  have h3 : 0 < √G.U := Real.sqrt_pos.2 hU
  rw [h1, h2, div_eq_div_iff h3.ne' hU.ne']
  linear_combination (-(p ⬝ᵥ (G.T *ᵥ p))) * Real.mul_self_sqrt hU.le

/-- The image of a vector, from its coefficients in an orthonormal frame. -/
theorem vecNormSq_mulVec_le (he : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0)
    (A : Mat 4) (p : Vec 4) :
    vecNormSq (A *ᵥ p) ≤ 4 * ∑ i, vecDot (e i) p ^ 2 * vecNormSq (A *ᵥ e i) := by
  have h1 : A *ᵥ p = ∑ i, vecDot (e i) p • (A *ᵥ e i) := by
    conv_lhs => rw [← sum_coeff_smul he p]
    rw [mulVec_sum]
    exact Finset.sum_congr rfl fun i _ => mulVec_smul _ _ _
  have h2 : ∀ k, (A *ᵥ p) k ^ 2 ≤ 4 * ∑ i, (vecDot (e i) p * (A *ᵥ e i) k) ^ 2 := by
    intro k
    rw [h1, Finset.sum_apply]
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i => (vecDot (e i) p • (A *ᵥ e i)) k)
    simpa using this
  calc vecNormSq (A *ᵥ p) = ∑ k, (A *ᵥ p) k ^ 2 := by simp [vecNormSq, vecDot, sq]
    _ ≤ ∑ k, 4 * ∑ i, (vecDot (e i) p * (A *ᵥ e i) k) ^ 2 := Finset.sum_le_sum fun k _ => h2 k
    _ = 4 * ∑ i, vecDot (e i) p ^ 2 * vecNormSq (A *ᵥ e i) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold vecNormSq vecDot
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring

/-- The volume of a box in an orthonormal frame. -/
theorem volume_frameBox_le (he : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0)
    (y : Vec 4) {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) :
    volume {x : Vec 4 | ∀ i, |vecDot (e i) (x - y)| ≤ w i} ≤ ENNReal.ofReal (∏ i, 2 * w i) := by
  set E : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of e with hE
  have hEE : E * Eᵀ = 1 := by
    ext i j
    rw [Matrix.one_apply, ← he i j]
    rfl
  have habs : |E.det| = 1 := by
    have h := congrArg Matrix.det hEE
    rw [det_mul, det_transpose, det_one] at h
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs, sq, h])
  have hdet : LinearMap.det (Matrix.toLin' E) ≠ 0 := by
    rw [LinearMap.det_toLin']
    intro h
    rw [h, abs_zero] at habs
    exact zero_ne_one habs
  set P : Set (Vec 4) := Set.Icc (fun i => (E *ᵥ y) i - w i) (fun i => (E *ᵥ y) i + w i) with hP
  have hsub : {x : Vec 4 | ∀ i, |vecDot (e i) (x - y)| ≤ w i} ⊆ Matrix.toLin' E ⁻¹' P := by
    intro x hx
    have hco : ∀ i, (Matrix.toLin' E x) i - (E *ᵥ y) i = vecDot (e i) (x - y) := by
      intro i
      rw [Matrix.toLin'_apply, ← Pi.sub_apply, ← mulVec_sub]
      rfl
    refine ⟨fun i => ?_, fun i => ?_⟩ <;>
    · have := abs_le.1 (hx i)
      rw [← hco i] at this
      dsimp only
      linarith only [this.1, this.2]
  refine (measure_mono hsub).trans_eq ?_
  rw [Measure.addHaar_preimage_linearMap volume hdet, LinearMap.det_toLin', abs_inv, habs,
    inv_one, ENNReal.ofReal_one, one_mul, hP, Real.volume_Icc_pi,
    ENNReal.ofReal_prod_of_nonneg fun i _ => by linarith [hw i]]
  exact Finset.prod_congr rfl fun i _ => by
    congr 1
    ring

/-- The sum of the patch integrals of the load of a box, over any finite set of patches. -/
theorem sum_patchIntegral_boxLoad_le (h : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) (G : Level 4 n S) (e : Fin 4 → Vec 4) (R : Fin 4 → ℝ) (y : Vec 4)
      (L : Mat 4) (a : Fin 4 → ℝ),
      (∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0) → (∀ i, 0 < R i) →
      (∀ i j, |vecDot (e i) (L *ᵥ Pi.single j 1)| ≤ R i) → L.PosDef → G.M.PosSemidef → 0 < G.U →
      (∀ i, vecNormSq (G.A *ᵥ e i) ≤ a i) → ∀ K : Finset (Fin 4 → ℤ),
      ∑ k ∈ K, patchIntegral G.form L h (boxLoad e R y G.Km) k ≤
        ENNReal.ofReal (C * ((∑ i, a i / R i ^ 2) / G.U) * ∏ i, R i) := by
  obtain ⟨M, hM0, hM⟩ := exists_boxCut_load_bounds
  set Mb : ℝ := ∑ k ∈ Finset.range (h + 1), M k with hMb
  have hMb0 : 0 ≤ Mb := Finset.sum_nonneg fun k _ => hM0 k
  set N : ℕ := (∑ i ∈ Finset.range (h + 1), 4 ^ i) * (16 * 4 + 1) ^ 4 with hN
  refine ⟨N * (4 * Mb ^ 2) * 14 ^ 4, by positivity, ?_⟩
  intro n S G e R y L a he hR hL hLpd hMpsd hU ha K
  set b := boxLoad e R y G.Km with hb
  set T : Set (Vec 4) := {x | ∀ i, |vecDot (e i) (x - y)| ≤ 7 * R i} with hT
  have hTm : MeasurableSet T := by
    have : IsClosed T := by
      rw [hT, Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
      unfold vecDot
      fun_prop
    exact this.measurableSet
  have ha0 : ∀ i, 0 ≤ a i := fun i =>
    le_trans (by unfold vecNormSq vecDot; exact Finset.sum_nonneg fun k _ => mul_self_nonneg _)
      (ha i)
  set sA : ℝ := ∑ i, a i / R i ^ 2 with hsA
  have hs0 : 0 ≤ sA := Finset.sum_nonneg fun i _ => div_nonneg (ha0 i) (sq_nonneg _)
  set B : ℝ := 4 * Mb ^ 2 * (sA / G.U) with hB
  have hB0 : 0 ≤ B := mul_nonneg (by positivity) (div_nonneg hs0 hU.le)
  have hform : ∀ i ≤ h, ∀ (j : Fin i → Fin 4) x, G.form (coordDeriv L j b x) ≤ B := by
    intro k hk j x
    rw [hb, coordDeriv_boxLoad, form_pair_eq G hMpsd hU]
    set p := coordDeriv L j (GridHit.vgrad (boxCut e R y)) x with hp
    have hMk : M k ≤ Mb :=
      Finset.single_le_sum (fun i _ => hM0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    have h1 : ∀ i, vecDot (e i) p ^ 2 * vecNormSq (G.A *ᵥ e i) ≤ Mb ^ 2 * (a i / R i ^ 2) := by
      intro i
      have h2 : |vecDot (e i) p| ≤ Mb / R i :=
        (hM e R y L he hR hL k j x i).trans (div_le_div_of_nonneg_right hMk (hR i).le)
      have h3 : vecDot (e i) p ^ 2 ≤ (Mb / R i) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      refine (mul_le_mul h3 (ha i) (by
        unfold vecNormSq vecDot; exact Finset.sum_nonneg fun k _ => mul_self_nonneg _)
        (sq_nonneg _)).trans_eq ?_
      rw [div_pow]
      ring
    have h4 : vecNormSq (G.A *ᵥ p) ≤ 4 * Mb ^ 2 * sA := by
      refine (vecNormSq_mulVec_le he G.A p).trans ?_
      rw [hsA, mul_assoc, Finset.mul_sum (a := Mb ^ 2)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h1 i) (by norm_num)
    rw [hB, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h4 hU.le
  have hzero : ∀ i ≤ h, ∀ (j : Fin i → Fin 4), ∀ x ∉ T, G.form (coordDeriv L j b x) ≤ 0 := by
    intro k _ j x hx
    have hx' : x ∉ tsupport b := fun hc =>
      hx (tsupport_vgrad_boxCut hR (tsupport_boxLoad_subset hc)).1
    rw [TrialLoad.coordDeriv_eq_zero_of_notMem L j contDiff_boxLoad hx']
    simp [Level.form, meanForm]
  refine (CompactK12.sum_patchIntegral_le (d := 4) (by norm_num) hLpd K G.form h b hTm B hform
    hzero).trans ?_
  have hvol : volume T ≤ ENNReal.ofReal (14 ^ 4 * ∏ i, R i) := by
    refine (volume_frameBox_le he y (w := fun i => 7 * R i)
      fun i => mul_nonneg (by norm_num) (hR i).le).trans_eq ?_
    congr 1
    rw [Fin.prod_univ_four, Fin.prod_univ_four]
    ring
  have hNc : (∑ i ∈ Finset.range (h + 1), ((4 : ℕ) : ℝ≥0∞) ^ i) * (((16 * 4 + 1) ^ 4 : ℕ) : ℝ≥0∞)
      = (N : ℝ≥0∞) := by
    rw [hN]
    push_cast
    ring
  rw [hNc]
  refine (mul_le_mul_right (mul_le_mul_right hvol _) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hB0, ← ENNReal.ofReal_natCast N,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  rw [hB]
  ring

end HDHC.ExtE
