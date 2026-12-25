module

public import HDHC.Proofs.Exterior.PlatePrice.Sizes

/-!
# The norms of the two bounds of the energy

For small `U` the rough bound by the weights, for large `U` the patch variables of the load and the
weights in the error of the grid.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtE

variable {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S} {q : ThinConst}

/-- The norms of the rough bound, for small `U`. -/
theorem lqNorm_rough_le (hS : IsThinSetting q D) (B : Finset (Fin 4 → ℤ))
    (hcard : (B.card : ℝ) ≤ 18 ^ 4 * D.F.U ^ (9 / 4 : ℝ)) {C' C1 r δ : ℝ} (hC' : 1 ≤ C')
    (hsmall : D.F.U ^ Exterior.kap ≤ (2 * D.K) ^ C1) (hr : 1 ≤ r) (hδ : 0 < δ) :
    lqNorm r (fun x => ENNReal.ofReal (2 * C') *
        ∑ z ∈ B, ENNReal.ofReal (D.V.weight (x z)) ^ C') D.V.law ≤
      lossFactor D.K D.F.U ((⌈2 * C' * 18 ^ 4⌉₊ : ℝ) + C1 / Exterior.kap * (9 / 4) +
          max (q.s.cH (C' * r)) 0) δ *
        ENNReal.ofReal (D.F.U ^ (9 / 20 + 6 * Exterior.kap)) := by
  have hU : 1 ≤ D.F.U := hS.level.massLevel.level.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU
  have hK := hS.one_lt
  have h2 : 2 ≤ 2 * D.K := by linarith
  have h0 : 0 < 2 * D.K := by linarith
  have hkap : 0 < Exterior.kap := by norm_num [Exterior.kap]
  have hexp : 0 ≤ 9 / 20 + 6 * Exterior.kap := by linarith
  have hC'0 : 0 ≤ C' := zero_le_one.trans hC'
  refine (lqNorm_const_mul_weights_le hS B hcard (by positivity) hC' hr).trans ?_
  unfold lossFactor
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hUs : D.F.U ^ (9 / 4 : ℝ) ≤ (2 * D.K) ^ (C1 / Exterior.kap * (9 / 4)) := by
    have h3 : D.F.U ≤ (2 * D.K) ^ (C1 / Exterior.kap) := by
      have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hU0.le _) hsmall (inv_nonneg.2 hkap.le)
      rwa [Real.rpow_rpow_inv hU0.le hkap.ne', ← Real.rpow_mul h0.le, ← div_eq_mul_inv] at h4
    rw [Real.rpow_mul h0.le]
    exact Real.rpow_le_rpow hU0.le h3 (by norm_num)
  calc 2 * C' * (18 ^ 4 * D.F.U ^ (9 / 4 : ℝ)) * (2 * D.K) ^ max (q.s.cH (C' * r)) 0
      = (2 * C' * 18 ^ 4) * D.F.U ^ (9 / 4 : ℝ) * (2 * D.K) ^ max (q.s.cH (C' * r)) 0 := by ring
    _ ≤ (2 * D.K) ^ (⌈2 * C' * 18 ^ 4⌉₊ : ℝ) * (2 * D.K) ^ (C1 / Exterior.kap * (9 / 4)) *
          (2 * D.K) ^ max (q.s.cH (C' * r)) 0 := by
        gcongr
        exact le_pow_ceil h2 _
    _ = (2 * D.K) ^ ((⌈2 * C' * 18 ^ 4⌉₊ : ℝ) + C1 / Exterior.kap * (9 / 4) +
          max (q.s.cH (C' * r)) 0) := by
        rw [Real.rpow_add h0, Real.rpow_add h0]
    _ ≤ _ := by
        exact (le_mul_of_one_le_right (Real.rpow_nonneg h0.le _)
          (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hU hδ.le)
            (Real.one_le_rpow hU hexp))).trans_eq (mul_assoc _ _ _).symm

/-- The norms of the bound by the patch variables and the error of the grid, for large `U`. -/
theorem lqNorm_trial_le (hS : IsThinSetting q D) (B : Finset (Fin 4 → ℤ))
    (hcard : (B.card : ℝ) ≤ 18 ^ 4 * D.F.U ^ (9 / 4 : ℝ)) {prof : ℝ → ℝ → ℝ}
    {Z : (Fin 4 → ℤ) → Sample 4 S → ℝ≥0∞} (hZ : IsTameFamily D.V.law prof D.K D.F.U Z)
    (Kp : Finset (Fin 4 → ℤ)) {P : (Fin 4 → ℤ) → ℝ≥0∞} {C Cp Cd cu r δ : ℝ} (hC : 0 ≤ C)
    (hCp : 0 ≤ Cp) (hcu : 1 ≤ cu)
    (hP : ∑ k ∈ Kp, P k ≤
      ENNReal.ofReal (Cp * (4 * (2 * D.K) ^ C * D.F.U ^ (6 * Exterior.kap + 9 / 20))))
    (hr : 1 ≤ r) (hδ : 0 < δ) :
    lqNorm r (fun x => 4 * ∑ k ∈ Kp, P k * Z k x +
        ENNReal.ofReal (4 * cu * ((Cd / (D.F.U ^ (9 / 20 : ℝ)) ^ 2) ^ 2 +
          8 * (12 * ((2 * D.K) ^ C * D.F.U ^ Exterior.kap) *
            (Cd / (D.F.U ^ (9 / 20 : ℝ)) ^ 2)) ^ 2)) *
          ∑ z ∈ B, ENNReal.ofReal (D.V.weight (x z)) ^ cu) D.V.law ≤
      lossFactor D.K D.F.U (max ((⌈16 * Cp⌉₊ : ℝ) + C + prof r δ)
          ((⌈4 * cu * (1153 * Cd ^ 2) * 18 ^ 4⌉₊ : ℝ) + 2 * C + max (q.s.cH (cu * r)) 0) + 1) δ *
        ENNReal.ofReal (D.F.U ^ (9 / 20 + 6 * Exterior.kap)) := by
  have hU : 1 ≤ D.F.U := hS.level.massLevel.level.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU
  have hK := hS.one_lt
  have h2 : 2 ≤ 2 * D.K := by linarith
  have h1 : 1 ≤ 2 * D.K := by linarith
  have h0 : 0 < 2 * D.K := by linarith
  have hV := hS.level.massLevel.cellEnv
  have hcu0 : 0 ≤ cu := zero_le_one.trans hcu
  set δ' : ℝ := (Cd / (D.F.U ^ (9 / 20 : ℝ)) ^ 2) ^ 2 +
    8 * (12 * ((2 * D.K) ^ C * D.F.U ^ Exterior.kap) * (Cd / (D.F.U ^ (9 / 20 : ℝ)) ^ 2)) ^ 2
    with hδ'
  have hδ0 : 0 ≤ 4 * cu * δ' := mul_nonneg (by linarith) (by positivity)
  have hZm : ∀ k ∈ Kp, AEMeasurable (fun x => P k * Z k x) D.V.law := fun k _ =>
    ((hZ.measurable k).const_mul _).aemeasurable
  have hwm : AEMeasurable (fun x => ENNReal.ofReal (4 * cu * δ') *
      ∑ z ∈ B, ENNReal.ofReal (D.V.weight (x z)) ^ cu) D.V.law :=
    ((Finset.measurable_fun_sum _ fun z _ => (hV.measurable_weight.comp
      (measurable_pi_apply z)).ennreal_ofReal.pow_const _).const_mul _).aemeasurable
  set X : ℝ := D.F.U ^ δ * D.F.U ^ (9 / 20 + 6 * Exterior.kap) with hXdef
  have hX0 : 0 ≤ X := by positivity
  set p1 : ℝ := (⌈16 * Cp⌉₊ : ℝ) + C + prof r δ with hp1
  set p2 : ℝ := (⌈4 * cu * (1153 * Cd ^ 2) * 18 ^ 4⌉₊ : ℝ) + 2 * C + max (q.s.cH (cu * r)) 0
    with hp2
  have hload : lqNorm r (fun x => 4 * ∑ k ∈ Kp, P k * Z k x) D.V.law ≤
      ENNReal.ofReal ((2 * D.K) ^ p1 * X) := by
    rw [lqNorm_const_mul (zero_lt_one.trans_le hr) (by norm_num)]
    refine (mul_le_mul_right (lqNorm_patch_sum_le hZ Kp hP ENNReal.ofReal_ne_top hr hδ)
      _).trans ?_
    unfold lossFactor
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : D.F.U ^ (6 * Exterior.kap + 9 / 20) = D.F.U ^ (9 / 20 + 6 * Exterior.kap) := by
      rw [add_comm]
    rw [e, hp1, Real.rpow_add h0, Real.rpow_add h0, hXdef]
    refine le_trans (le_of_eq (show _ = (16 * Cp) * ((2 * D.K) ^ C *
      (2 * D.K) ^ prof r δ * (D.F.U ^ δ * D.F.U ^ (9 / 20 + 6 * Exterior.kap))) by ring)) ?_
    refine (mul_le_mul_of_nonneg_right (le_pow_ceil h2 (16 * Cp)) (by positivity)).trans_eq ?_
    ring
  have herr : lqNorm r (fun x => ENNReal.ofReal (4 * cu * δ') *
      ∑ z ∈ B, ENNReal.ofReal (D.V.weight (x z)) ^ cu) D.V.law ≤
      ENNReal.ofReal ((2 * D.K) ^ p2 * X) := by
    refine (lqNorm_const_mul_weights_le hS B hcard hδ0 hcu hr).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hs : 4 * cu * δ' * (18 ^ 4 * D.F.U ^ (9 / 4 : ℝ)) ≤
        (4 * cu * (1153 * Cd ^ 2) * 18 ^ 4) * (2 * D.K) ^ (2 * C) *
          D.F.U ^ (9 / 20 + 6 * Exterior.kap) :=
      error_scalar_le hU h1 hC hcu0
    have hUX : D.F.U ^ (9 / 20 + 6 * Exterior.kap) ≤ X :=
      le_mul_of_one_le_left (Real.rpow_nonneg hU0.le _) (Real.one_le_rpow hU hδ.le)
    refine (mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg h0.le _)).trans ?_
    rw [hp2, Real.rpow_add h0, Real.rpow_add h0]
    refine le_trans (le_of_eq (show _ = (4 * cu * (1153 * Cd ^ 2) * 18 ^ 4) *
      ((2 * D.K) ^ (2 * C) * (2 * D.K) ^ max (q.s.cH (cu * r)) 0) *
        D.F.U ^ (9 / 20 + 6 * Exterior.kap) by ring)) ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (le_pow_ceil h2 _) (by positivity)) hUX
      (Real.rpow_nonneg hU0.le _) (by positivity)).trans_eq ?_
    ring
  refine (lqNorm_add_le hr ((Finset.aemeasurable_fun_sum Kp hZm).const_mul _) hwm).trans
    ((add_le_add hload herr).trans ?_)
  unfold lossFactor
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (2 * D.K) ^ p1 + (2 * D.K) ^ p2 ≤ (2 * D.K) ^ (max p1 p2 + 1) := by
    rw [Real.rpow_add h0 (max p1 p2) 1, Real.rpow_one]
    have h4 := Real.rpow_le_rpow_of_exponent_le h1 (le_max_left p1 p2)
    have h5 := Real.rpow_le_rpow_of_exponent_le h1 (le_max_right p1 p2)
    nlinarith [Real.rpow_nonneg h0.le (max p1 p2)]
  rw [← add_mul, mul_assoc, ← hXdef]
  exact mul_le_mul_of_nonneg_right h3 hX0

end HDHC.ExtE
