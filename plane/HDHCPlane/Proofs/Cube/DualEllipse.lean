import HDHCPlane.Proofs.Cube.DualCube
import HDHCPlane.Proofs.Cube.EllipseFacts
import HDHCPlane.Statements.Cube.DualEllipse

/-!
# Lemma `l:disc`, proof

Proof of `HDHC.Plane.DualEllipse.Stmt`: `l:dualcube` on the descendants of side `h ∈ [r/24, r/8)` of
the good cube which meet `E_r(y)`.
-/

open MeasureTheory Homogenization Matrix

namespace HDHC.Plane

/-- Integrals over disjoint subsets of `E` add up to at most the integral over `E`. -/
private theorem sum_setIntegral_le {ι : Type*} (S : Finset ι) (R : ι → Set (Vec 2))
    (hR : ∀ i ∈ S, MeasurableSet (R i)) (hd : (S : Set ι).PairwiseDisjoint R) {E : Set (Vec 2)}
    (hsub : ∀ i ∈ S, R i ⊆ E) {f : Vec 2 → ℝ} (hf : IntegrableOn f E)
    (hf0 : ∀ᵐ x ∂volume.restrict E, 0 ≤ f x) :
    ∑ i ∈ S, ∫ x in R i, f x ≤ ∫ x in E, f x := by
  rw [← integral_biUnion_finset S hR hd fun i hi => hf.mono_set (hsub i hi)]
  exact setIntegral_mono_set hf hf0 (LE.le.eventuallySubset (Set.iUnion₂_subset hsub))

/-- A point of a cube of side `h` which meets `E_r(y)`, `√2 h < r`, lies in `E_{2r}(y)`. -/
private theorem mem_ellipse_two_mul {q : Mat 2} {Λ r : ℝ} (hq : IsShape q Λ) (hr : 0 < r)
    {y x x₀ : Vec 2} (hx₀ : x₀ ∈ ellipse q y r) {h : ℝ} (hh : h ≤ r / 2)
    (hd : ∀ i, |x i - x₀ i| ≤ h) : x ∈ ellipse q y (2 * r) := by
  rw [P3.mem_ellipse_iff q y x (by positivity)]
  rw [P3.mem_ellipse_iff q y x₀ hr.le] at hx₀
  have h1 : ‖WithLp.toLp 2 (q⁻¹ *ᵥ (x - x₀))‖ ≤ r := by
    refine (P3.norm_inv_mulVec_le hq _).trans ?_
    have h2 : ∀ i, (x - x₀) i * (x - x₀) i ≤ h * h := fun i => by
      rw [Pi.sub_apply, ← abs_mul_abs_self]
      exact mul_self_le_mul_self (abs_nonneg _) (hd i)
    have h3 : ‖WithLp.toLp 2 (x - x₀)‖ ^ 2 ≤ r ^ 2 := by
      rw [norm_toLp_sq, vecNormSq, vecDot, Fin.sum_univ_two]
      have h4 : 0 ≤ h := (abs_nonneg _).trans (hd 0)
      nlinarith [h2 0, h2 1, mul_le_mul hh hh h4 (by positivity : (0 : ℝ) ≤ r / 2)]
    exact le_of_sq_le_sq h3 hr.le
  have e : q⁻¹ *ᵥ (x - y) = q⁻¹ *ᵥ (x - x₀) + q⁻¹ *ᵥ (x₀ - y) := by
    rw [← mulVec_add, sub_add_sub_cancel]
  rw [e, WithLp.toLp_add]
  refine (norm_add_le _ _).trans_lt ?_
  linarith

private theorem volume_ellipse_le {q : Mat 2} {Λ r : ℝ} (hq : IsShape q Λ) (hΛ : 0 ≤ Λ)
    (hr : 0 ≤ r) (y : Vec 2) : volume.real (ellipse q y r) ≤ (2 * Λ * r) ^ 2 := by
  have hsub : ellipse q y r ⊆
      Set.univ.pi fun i => Set.Icc (y i - Λ * r) (y i + Λ * r) := by
    intro x hx i _
    have h := abs_le.1 (P3.abs_sub_le_of_mem_ellipse hq hΛ hr hx i)
    constructor <;> linarith [h.1, h.2]
  have hfin : volume (Set.univ.pi fun i => Set.Icc (y i - Λ * r) (y i + Λ * r)) ≠ ⊤ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne
  refine (measureReal_mono hsub hfin).trans (le_of_eq ?_)
  have h0 : (0 : ℝ) ≤ 2 * Λ * r := by positivity
  have e : ∀ i : Fin 2, y i + Λ * r - (y i - Λ * r) = 2 * Λ * r := fun i => by ring
  rw [measureReal_def, volume_pi_pi]
  simp only [Real.volume_Icc, e, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal h0]

theorem DualEllipse.proof : DualEllipse.Stmt := by
  intro γ hγ0 hγ1
  obtain ⟨CD, hCD1, hCD⟩ := DualCube.proof γ hγ0 hγ1
  refine ⟨max 1 (96 * CD), le_max_left _ _, ?_⟩
  intro Λ q a y r hΛ1 hq hadm w hw ψ b hψ0
  obtain ⟨hr1, Q, hgood, hEQ, hT1, hT2⟩ := hadm
  have hr : 0 < r := one_pos.trans_le hr1
  have hΛ : 0 < Λ := one_pos.trans_le hΛ1
  obtain ⟨i, hi⟩ := hgood.side_eq
  obtain ⟨c, R₀, rfl⟩ : ∃ c R₀, Q = P3.cubeAt c R₀ :=
    ⟨Q.center, originCube 2 i, (P3.cubeAt_originCube Q i hi).symm⟩
  set T := (P3.cubeAt c R₀).side with hT
  have hT0 : 0 < T := P3.cubeAt_side_pos c R₀
  -- the depth of the small cubes
  have h8 : 1 ≤ 8 * T / r := by
    rw [one_le_div hr]
    nlinarith
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near h8 (by norm_num : (1 : ℝ) < 3)
  set n := m + 1 with hn
  set h := T / 3 ^ n with hh
  have hh0 : 0 < h := by positivity
  have h3n : (3 : ℝ) ^ n ≤ 24 * T / r := by
    rw [hn, pow_succ]
    refine (mul_le_mul_of_nonneg_right hm1 (by norm_num)).trans (le_of_eq ?_)
    ring
  have hhr : h ≤ r / 8 := by
    rw [hh, div_le_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hr).1 hm2
    linarith [show r / 8 * 3 ^ n = 3 ^ n * r / 8 by ring]
  have h3nΛ : (3 : ℝ) ^ n ≤ 576 * Λ := by
    refine h3n.trans ?_
    rw [div_le_iff₀ hr]
    nlinarith
  revert w hw hEQ
  generalize hE : ellipse q y (2 * r) = E
  intro w hw hEQ
  have hEm : MeasurableSet E := hE ▸ P1.measurableSet_ellipse q y (2 * r)
  have hErm : MeasurableSet (ellipse q y r) := P1.measurableSet_ellipse q y r
  have hErE : ellipse q y r ⊆ E := by
    intro x hx
    rw [← hE]
    change gaugeSq q (x - y) < (2 * r) ^ 2
    refine lt_of_lt_of_le hx (pow_le_pow_left₀ hr.le (by linarith) 2)
  have hEfin : volume E ≠ ⊤ := by
    rw [← hE]
    exact ((P3.isBounded_ellipse_of_isUnit
      (P3.isUnit_det_of_isShape hq) y (2 * r)).measure_lt_top).ne
  have hEpos : 0 < volume.real E := by
    refine ENNReal.toReal_pos ?_ hEfin
    rw [← hE]
    refine ((P1.isOpen_ellipse q y (2 * r)).measure_pos volume ⟨y, ?_⟩).ne'
    change gaugeSq q (y - y) < (2 * r) ^ 2
    rw [sub_self]
    simpa [gaugeSq, vecNormSq, vecDot, matVecMul] using pow_pos (by positivity : 0 < 2 * r) 2
  have hwg : MemLp w.grad 2 (volume.restrict E) := w.memLp_grad
  obtain ⟨hflux, hen, hen0⟩ := P3.energy_of_subset_cube a _ hT0 hEm hEQ hwg
  set F : Vec 2 → ℝ := fun x => blockVecDot b (solPair a.field w.grad x) with hF
  have hFmem : MemLp F 2 (volume.restrict E) := by
    have e : F = fun x => (b.1 0 * w.grad x 0 + b.1 1 * w.grad x 1) +
        (b.2 0 * matVecMul (a.field x) (w.grad x) 0 +
          b.2 1 * matVecMul (a.field x) (w.grad x) 1) := by
      funext x
      simp only [hF, blockVecDot, solPair, vecDot, Fin.sum_univ_two]
    rw [e]
    exact (((w.gradMemL2 0).const_mul _).add ((w.gradMemL2 1).const_mul _)).add
      (((hflux.eval 0).const_mul _).add ((hflux.eval 1).const_mul _))
  have hψ2 : MemLp ψ.toFun 2 volume := by
    have h := ψ.memL2
    rwa [Measure.restrict_univ] at h
  have hψg : ∀ j, MemLp (fun x => ψ.grad x j) 2 volume := fun j => by
    have h := ψ.gradMemL2 j
    rwa [Measure.restrict_univ] at h
  have hψsq : Integrable (fun x => ψ.toFun x ^ 2) volume := hψ2.integrable_sq
  have hψgsq : Integrable (fun x => vecNormSq (ψ.grad x)) volume := by
    have e : (fun x => vecNormSq (ψ.grad x)) = fun x => ψ.grad x 0 ^ 2 + ψ.grad x 1 ^ 2 := by
      funext x
      simp only [vecNormSq, vecDot, Fin.sum_univ_two, sq]
    rw [e]
    exact (hψg 0).integrable_sq.add (hψg 1).integrable_sq
  -- the integral as a sum over the small cubes which meet `E_r(y)`
  classical
  set D := descendantsAtDepth R₀ n with hD
  set S := D.filter fun R => ((P3.cubeAt c R).toSet ∩ ellipse q y r).Nonempty with hS
  set G : Vec 2 → ℝ := (ellipse q y r).indicator fun x => ψ.toFun x * F x with hG
  have hGint : Integrable G volume := by
    rw [hG, integrable_indicator_iff hErm]
    have hI : IntegrableOn (fun x => ψ.toFun x * F x) E := (hψ2.restrict E).integrable_mul hFmem
    exact hI.mono_set hErE
  have hside : ∀ R ∈ D, (P3.cubeAt c R).side = h := fun R hR => P3.cubeAt_side_desc c hR
  have hvol : ∀ R ∈ D, volume.real (P3.cubeAt c R).toSet = h ^ 2 := fun R hR => by
    rw [measureReal_def, P3.volume_cubeAt_toReal, hside R hR]
  have hSsub : ∀ R ∈ S, (P3.cubeAt c R).toSet ⊆ E := by
    intro R hR x hx
    obtain ⟨hRD, x₀, hx₀R, hx₀E⟩ := Finset.mem_filter.1 hR
    rw [← hE]
    refine mem_ellipse_two_mul hq hr hx₀E (by linarith : h ≤ r / 2) fun j => ?_
    obtain ⟨h1, h2⟩ := hx j
    obtain ⟨h3, h4⟩ := hx₀R j
    rw [hside R hRD] at h1 h2 h3 h4
    rw [abs_le]
    constructor <;> linarith
  have hsum : ∫ x in ellipse q y r, ψ.toFun x * F x =
      h ^ 2 * ∑ R ∈ S, volumeAverage (P3.cubeAt c R).toSet fun x => ψ.toFun x * F x := by
    have h1 : volumeAverage (P3.cubeAt c R₀).toSet G =
        (T ^ 2)⁻¹ * ∫ x in ellipse q y r, ψ.toFun x * F x := by
      have h2 : (volume (P3.cubeAt c R₀).toSet).toReal = T ^ 2 := P3.volume_cubeAt_toReal c R₀
      rw [volumeAverage, h2, hG, setIntegral_indicator hErm,
        Set.inter_eq_right.2 (hErE.trans hEQ)]
    have h2 : volumeAverage (P3.cubeAt c R₀).toSet G =
        ((9 : ℝ) ^ n)⁻¹ * ∑ R ∈ S,
          volumeAverage (P3.cubeAt c R).toSet fun x => ψ.toFun x * F x := by
      rw [P3.volumeAverage_eq_descendantsAverage c R₀ n hGint.integrableOn]
      unfold descendantsAverage
      have hcard : (D.card : ℝ) = 9 ^ n := by
        rw [hD, descendantsAtDepth_card]
        norm_num
      rw [← hD]
      change (D.card : ℝ)⁻¹ * ∑ R ∈ D, volumeAverage (P3.cubeAt c R).toSet G = _
      rw [hcard, hS, Finset.sum_filter]
      refine congrArg _ (Finset.sum_congr rfl fun R hR => ?_)
      split_ifs with hne
      · refine volumeAverage_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ ellipse q y r
        · rw [hG, Set.indicator_of_mem hx]
        · rw [hG, Set.indicator_of_notMem hx]
          change 0 = ψ.toFun x * F x
          rw [hψ0 x hx, zero_mul]
      · unfold volumeAverage
        rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
        intro x hx
        rw [hG, Set.indicator_of_notMem]
        exact fun hxE => hne ⟨x, hx, hxE⟩
    have hT2' : T ^ 2 = h ^ 2 * 9 ^ n := by
      have e : (9 : ℝ) ^ n = (3 ^ n) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [e, hh]
      field_simp
    rw [h1] at h2
    have h3 := congrArg (fun z => T ^ 2 * z) h2
    simp only [mul_inv_cancel_left₀ (pow_ne_zero 2 hT0.ne')] at h3
    rw [h3, hT2']
    field_simp
  -- the bound on each small cube
  set P : TriadicCube 2 → ℝ := fun R =>
    √(volumeAverage (P3.cubeAt c R).toSet fun x => ψ.toFun x ^ 2) with hP
  set P' : TriadicCube 2 → ℝ := fun R => l2NormVec (P3.cubeAt c R).toSet ψ.grad with hP'
  set Z : TriadicCube 2 → ℝ := fun R =>
    pairNorm a.field (P3.cubeAt c R).toSet (solPair a.field w.grad) with hZ
  set K := CD * (24 * Λ) * pairLen b with hK
  have hlen : 0 ≤ pairLen b := Real.sqrt_nonneg _
  have hK0 : 0 ≤ K := by positivity
  have hbound : ∀ R ∈ S, |volumeAverage (P3.cubeAt c R).toSet fun x => ψ.toFun x * F x| ≤
      K * (P R * Z R + h * (P' R * Z R)) := by
    intro R hR
    have hRD := (Finset.mem_filter.1 hR).1
    have hsubE := hSsub R hR
    have hR0 := P3.cubeAt_side_pos c R
    set Λ' := Λ * (T / (P3.cubeAt c R).side) ^ γ with hΛ'
    have hRgood : IsGood γ Λ' (P3.cubeAt c R) a :=
      hgood.descendant hγ0 (P3.isTriadicDescendant_cubeAt c R₀ n R hRD)
    have hΛ'le : √Λ' ≤ 24 * Λ := by
      have h1 : (T / (P3.cubeAt c R).side) ^ γ ≤ 576 * Λ := by
        have e : T / (P3.cubeAt c R).side = 3 ^ n := by
          rw [hside R hRD, hh, div_div_cancel₀ hT0.ne']
        rw [e]
        refine le_trans ?_ h3nΛ
        calc ((3 : ℝ) ^ n) ^ γ ≤ (3 ^ n) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hγ1.le
          _ = 3 ^ n := Real.rpow_one _
      rw [Real.sqrt_le_left (by positivity), hΛ']
      refine (mul_le_mul_of_nonneg_left h1 hΛ.le).trans (le_of_eq ?_)
      ring
    have h1 := hCD Λ' (P3.cubeAt c R) a hRgood
      (P3.restrictH1 w (P3.cubeAt c R).isOpen hsubE) (P3.isWeakSol_mono hw hsubE)
      (P3.restrictH1 ψ (P3.cubeAt c R).isOpen (Set.subset_univ _)) b
    simp only [P3.restrictH1_grad, P3.restrictH1_toFun, hside R hRD] at h1
    refine h1.trans ?_
    have hmean : |volumeAverage (P3.cubeAt c R).toSet ψ.toFun| ≤ P R :=
      Real.abs_le_sqrt (P3.sq_volumeAverage_le _ hR0 (hψ2.restrict _))
    have hP'0 : 0 ≤ P' R := Real.sqrt_nonneg _
    have hZ0 : 0 ≤ Z R := Real.sqrt_nonneg _
    have h2 : CD * √Λ' * pairLen b ≤ K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ'le (by linarith)) hlen
    refine (mul_le_mul_of_nonneg_right (mul_le_mul h2 (add_le_add_left hmean _)
      (add_nonneg (abs_nonneg _) (mul_nonneg hh0.le hP'0)) hK0) hZ0).trans (le_of_eq ?_)
    ring
  -- the sums of squares
  have hsq0 : ∀ (R : TriadicCube 2) (f : Vec 2 → ℝ), (∀ x, 0 ≤ f x) →
      0 ≤ volumeAverage (P3.cubeAt c R).toSet f := fun R f hf =>
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg hf)
  have hint : ∀ R ∈ S, ∀ f : Vec 2 → ℝ,
      h ^ 2 * volumeAverage (P3.cubeAt c R).toSet f = ∫ x in (P3.cubeAt c R).toSet, f x := by
    intro R hR f
    have hRD := (Finset.mem_filter.1 hR).1
    have e : (volume (P3.cubeAt c R).toSet).toReal = h ^ 2 := hvol R hRD
    rw [volumeAverage, e, mul_inv_cancel_left₀ (pow_ne_zero 2 hh0.ne')]
  have hdisj : (S : Set (TriadicCube 2)).PairwiseDisjoint fun R => (P3.cubeAt c R).toSet :=
    (P3.cubeAt_disjoint c R₀ n).subset (Finset.coe_subset.2 (Finset.filter_subset _ _))
  have hSm : ∀ R ∈ S, MeasurableSet (P3.cubeAt c R).toSet := fun R _ =>
    (P3.cubeAt c R).measurableSet
  have hsumP : ∑ R ∈ S, (h * P R) ^ 2 ≤ intNorm Set.univ ψ.toFun ^ 2 := by
    have e : ∀ R ∈ S, (h * P R) ^ 2 = ∫ x in (P3.cubeAt c R).toSet, ψ.toFun x ^ 2 := by
      intro R hR
      rw [mul_pow, hP]
      dsimp only
      rw [Real.sq_sqrt (hsq0 R _ fun _ => sq_nonneg _), hint R hR]
    rw [Finset.sum_congr rfl e, intNorm, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    exact sum_setIntegral_le S _ hSm hdisj (fun _ _ => Set.subset_univ _) hψsq.integrableOn
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hsumP' : ∑ R ∈ S, (h * P' R) ^ 2 ≤ intNormVec Set.univ ψ.grad ^ 2 := by
    have e : ∀ R ∈ S, (h * P' R) ^ 2 = ∫ x in (P3.cubeAt c R).toSet, vecNormSq (ψ.grad x) := by
      intro R hR
      rw [mul_pow, hP']
      dsimp only
      rw [l2NormVec, Real.sq_sqrt (hsq0 R _ fun _ => vecNormSq_nonneg _), hint R hR]
    rw [Finset.sum_congr rfl e, intNormVec,
      Real.sq_sqrt (integral_nonneg fun _ => vecNormSq_nonneg _)]
    exact sum_setIntegral_le S _ hSm hdisj (fun _ _ => Set.subset_univ _) hψgsq.integrableOn
      (Filter.Eventually.of_forall fun _ => vecNormSq_nonneg _)
  set ZE := pairNorm a.field E (solPair a.field w.grad) with hZE
  have hZE0 : 0 ≤ ZE := Real.sqrt_nonneg _
  have hsumZ : ∑ R ∈ S, (h * Z R) ^ 2 ≤ (4 * Λ * r * ZE) ^ 2 := by
    have e : ∀ R ∈ S, (h * Z R) ^ 2 =
        ∫ x in (P3.cubeAt c R).toSet, pairEnergy (a.field x) (solPair a.field w.grad x) := by
      intro R hR
      rw [mul_pow, hZ]
      dsimp only
      rw [P3.pairNorm_sq (ae_restrict_of_ae_restrict_of_subset (hSsub R hR) hen0), hint R hR]
    rw [Finset.sum_congr rfl e]
    refine (sum_setIntegral_le S _ hSm hdisj hSsub hen hen0).trans ?_
    have h1 : ∫ x in E, pairEnergy (a.field x) (solPair a.field w.grad x) =
        volume.real E * ZE ^ 2 := by
      rw [hZE, P3.pairNorm_sq hen0]
      exact (mul_inv_cancel_left₀ hEpos.ne' _).symm
    have h2 : volume.real E ≤ (4 * Λ * r) ^ 2 := by
      rw [← hE]
      refine (volume_ellipse_le hq hΛ.le (by positivity) y).trans (le_of_eq ?_)
      ring
    rw [h1, mul_pow]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  -- Cauchy-Schwarz
  have hcs : ∀ (X : TriadicCube 2 → ℝ) (M : ℝ), 0 ≤ M → (∑ R ∈ S, (h * X R) ^ 2) ≤ M ^ 2 →
      h ^ 2 * ∑ R ∈ S, X R * Z R ≤ M * (4 * Λ * r * ZE) := by
    intro X M hM hX
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt S (fun R => h * X R) (fun R => h * Z R)
    have e : h ^ 2 * ∑ R ∈ S, X R * Z R = ∑ R ∈ S, h * X R * (h * Z R) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun R _ => by ring
    rw [e]
    refine h1.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) hM)
    · rw [Real.sqrt_le_left hM]
      exact hX
    · rw [Real.sqrt_le_left (by positivity)]
      exact hsumZ
  set N0 := intNorm Set.univ ψ.toFun with hN0
  set N1 := intNormVec Set.univ ψ.grad with hN1
  have hN00 : 0 ≤ N0 := Real.sqrt_nonneg _
  have hN10 : 0 ≤ N1 := Real.sqrt_nonneg _
  have h1 := hcs P N0 hN00 hsumP
  have h2 := hcs P' N1 hN10 hsumP'
  change |∫ x in ellipse q y r, ψ.toFun x * F x| ≤ _
  rw [hsum, abs_mul, abs_of_nonneg (sq_nonneg h)]
  have h3 : h ^ 2 * |∑ R ∈ S, volumeAverage (P3.cubeAt c R).toSet fun x => ψ.toFun x * F x| ≤
      K * (h ^ 2 * (∑ R ∈ S, P R * Z R) + h * (h ^ 2 * ∑ R ∈ S, P' R * Z R)) := by
    have h4 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hbound)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h4
    refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg h)).trans (le_of_eq ?_)
    ring
  refine h3.trans ?_
  have h5 : h * (h ^ 2 * ∑ R ∈ S, P' R * Z R) ≤ r * (N1 * (4 * Λ * r * ZE)) := by
    refine mul_le_mul (by linarith) h2 ?_ hr.le
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun R _ =>
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h5) hK0).trans ?_
  have h6 : 96 * CD ≤ max 1 (96 * CD) := le_max_right _ _
  have h7 : 0 ≤ Λ ^ 2 * r * pairLen b * (N0 + r * N1) * ZE := by positivity
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right h6 h7) (le_of_eq ?_))
  · rw [hK]
    ring
  · ring

end HDHC.Plane
