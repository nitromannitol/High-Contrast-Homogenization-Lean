module

public import HDHC.Proofs.Compact.GeneralLoads.Cost
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The modes are cutoffs up to the factor `C (1 + |n|)^{m₀}`

Helper of `SmoothLoads.Stmt` (node C2) and `LowerLevelLoads.Stmt` (node C3a).
-/

public section

open Matrix MeasureTheory
open scoped ContDiff

namespace HDHC.LoadK6

variable {d : ℕ}

private noncomputable def phaseL (m : Fin d → ℤ) : Vec d →L[ℝ] ℝ :=
  ∑ i, (Real.pi * m i) • ContinuousLinearMap.proj i

private theorem phaseL_apply (m : Fin d → ℤ) (ξ : Vec d) : phaseL m ξ = phase m ξ := by
  simp only [phaseL, phase, vecDot, intVec, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem norm_phaseL_le (m : Fin d → ℤ) : ‖phaseL m‖ ≤ Real.pi * d * freqSize m := by
  have h0 : 0 ≤ freqSize m := (freqSize_pos m).le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
  have h1 : ∀ i, ‖(Real.pi * m i) * ξ i‖ ≤ Real.pi * freqSize m * ‖ξ‖ := by
    intro i
    rw [norm_mul, norm_mul, Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le) (norm_le_pi_norm ξ i)
      (norm_nonneg _) (by positivity)
    have h2 := natAbs_le_latticeSize m i
    have h3 : ‖((m i : ℤ) : ℝ)‖ = ((m i).natAbs : ℝ) := by
      rw [Real.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
    rw [h3, freqSize]
    have h4 : (((m i).natAbs : ℕ) : ℝ) ≤ (latticeSize m : ℝ) := by exact_mod_cast h2
    linarith
  have h5 : phaseL m ξ = ∑ i, (Real.pi * m i) * ξ i := by
    simp only [phaseL, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
  rw [h5]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem norm_iteratedFDeriv_trig_le (i : Bool) (m : Fin d → ℤ) (a : ℕ) (ξ : Vec d) :
    ‖iteratedFDeriv ℝ a (trig i m) ξ‖ ≤ (Real.pi * d * freqSize m) ^ a := by
  have key : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → (∀ y, ‖iteratedFDeriv ℝ a g y‖ ≤ 1) →
      ‖iteratedFDeriv ℝ a (g ∘ phaseL m) ξ‖ ≤ (Real.pi * d * freqSize m) ^ a := by
    intro g hg hb
    rw [(phaseL m).iteratedFDeriv_comp_right hg ξ (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_mul (hb _) (pow_le_pow_left₀ (norm_nonneg _) (norm_phaseL_le m) a)
      (pow_nonneg (norm_nonneg _) _) zero_le_one).trans_eq (one_mul _)
  cases i
  · have e : trig false m = Real.sin ∘ phaseL m := by
      funext η
      simp [trig, phaseL_apply]
    rw [e]
    refine key _ Real.contDiff_sin fun y => ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_sin_le_one a y
  · have e : trig true m = Real.cos ∘ phaseL m := by
      funext η
      simp [trig, phaseL_apply]
    rw [e]
    refine key _ Real.contDiff_cos fun y => ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_cos_le_one a y

private theorem isCompact_plateauBall :
    IsCompact {ξ : Vec d | vecNormSq ξ ≤ 13 / 64} := by
  refine (isCompact_closedBall (0 : Vec d) 1).of_isClosed_subset
    (isClosed_le contDiff_vecNormSq.continuous continuous_const) fun ξ hξ => ?_
  have h1 := sq_norm_le_vecNormSq ξ
  have h2 : vecNormSq ξ ≤ 13 / 64 := hξ
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg ξ]

private theorem exists_plateau_deriv_bound (a : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ : Vec d, ‖iteratedFDeriv ℝ a loadPlateau ξ‖ ≤ B := by
  have h1 : HasCompactSupport (loadPlateau (d := d)) :=
    isCompact_plateauBall.of_isClosed_subset (isClosed_tsupport _) tsupport_loadPlateau_subset
  obtain ⟨B, hB⟩ := (h1.iteratedFDeriv (𝕜 := ℝ) a).exists_bound_of_continuous
    (contDiff_loadPlateau.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  exact ⟨max B 0, le_max_right _ _, fun ξ => (hB ξ).trans (le_max_left _ _)⟩

/-- The mode `ζ trig`, divided by `C (1 + |n|)^{m₀}`, is a cutoff in the coordinates of the
patch. -/
theorem exists_modeCutoff (d m₀ : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : Mat d), L.PosDef →
    ∀ (k m : Fin d → ℤ) (i : Bool), IsCutoff L (patchCenter L k) m₀
      (fun v => patchMode loadPlateau L k m i v / (C * freqSize m ^ m₀)) := by
  choose B hB0 hB using fun a => exists_plateau_deriv_bound (d := d) a
  set D : ℕ → ℝ := fun a => ∑ b ∈ Finset.range (a + 1),
    (a.choose b : ℝ) * B b * (Real.pi * d) ^ (a - b) with hD
  have hD0 : ∀ a, 0 ≤ D a := fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB0 _)) (by positivity)
  set C : ℝ := 1 + ∑ a ∈ Finset.range (m₀ + 1), D a with hC
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hD0 a)
  refine ⟨C, hC1, fun L hL k m i => ?_⟩
  set g : Vec d → ℝ := fun ξ => loadPlateau ξ * trig i m ξ with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_loadPlateau.mul (contDiff_trig i m)
  have hf : 1 ≤ freqSize m := one_le_freqSize m
  set N : ℝ := C * freqSize m ^ m₀ with hN
  have hN0 : 0 < N := mul_pos (lt_of_lt_of_le one_pos hC1) (pow_pos (freqSize_pos m) _)
  have hgb : ∀ a ≤ m₀, ∀ ξ, ‖iteratedFDeriv ℝ a g ξ‖ ≤ N := by
    intro a ha ξ
    have h1 := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (a : ℕ∞ω))
      (contDiff_loadPlateau.of_le (by exact_mod_cast le_top))
      ((contDiff_trig i m).of_le (by exact_mod_cast le_top)) ξ (n := a) le_rfl
    refine h1.trans ?_
    have h2 : ∀ b ∈ Finset.range (a + 1),
        (a.choose b : ℝ) * ‖iteratedFDeriv ℝ b loadPlateau ξ‖ *
          ‖iteratedFDeriv ℝ (a - b) (trig i m) ξ‖ ≤
        (a.choose b : ℝ) * B b * (Real.pi * d) ^ (a - b) * freqSize m ^ m₀ := by
      intro b _
      have h3 := norm_iteratedFDeriv_trig_le i m (a - b) ξ
      rw [mul_pow] at h3
      have h4 : freqSize m ^ (a - b) ≤ freqSize m ^ m₀ :=
        pow_le_pow_right₀ hf (le_trans (Nat.sub_le _ _) ha)
      rw [mul_assoc _ ((Real.pi * d) ^ (a - b))]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hB b ξ) (Nat.cast_nonneg _))
        (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (hB0 _))
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans hf) _)
    have h5 : D a ≤ ∑ a ∈ Finset.range (m₀ + 1), D a :=
      Finset.single_le_sum (fun a _ => hD0 a) (Finset.mem_range.2 (Nat.lt_succ_of_le ha))
    change D a ≤ C
    rw [hC]
    linarith
  set θ : Vec d → ℝ := fun v => patchMode loadPlateau L k m i v / N with hθ
  have hθg : ∀ v, θ v = N⁻¹ * g (patchCoord L k v) := fun v => by
    rw [hθ, inv_mul_eq_div]
    rfl
  have hθc : ContDiff ℝ ∞ θ := by
    set P := LinearMap.toContinuousLinearMap (Matrix.mulVecLin L⁻¹)
    have : θ = fun v => N⁻¹ * g (P (v - patchCenter L k)) := funext hθg
    rw [this]
    exact contDiff_const.mul (hgs.comp (P.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hsupp : Function.support θ ⊆
      (fun ξ => patchCenter L k + L *ᵥ ξ) '' {ξ | vecNormSq ξ ≤ 13 / 64} := by
    intro v hv
    refine ⟨patchCoord L k v, ?_, add_mulVec_patchCoord hL k v⟩
    refine le_of_lt (vecNormSq_lt_of_loadPlateau_ne_zero fun h => hv ?_)
    rw [hθg]
    simp [hg, h]
  have hK : IsCompact
      ((fun ξ => patchCenter L k + L *ᵥ ξ) '' {ξ : Vec d | vecNormSq ξ ≤ 13 / 64}) :=
    isCompact_plateauBall.image
      (continuous_const.add (continuous_const.matrix_mulVec continuous_id))
  refine ⟨hθc, HasCompactSupport.of_support_subset_isCompact hK hsupp, ?_, fun a ha j x => ?_⟩
  · refine (closure_minimal hsupp hK.isClosed).trans ?_
    rintro v ⟨ξ, hξ, rfl⟩
    refine (mem_ellipsoid_iff hL k _).2 ?_
    rw [patchCoord_add_mulVec hL]
    exact lt_of_le_of_lt hξ (by norm_num)
  · have h1 : (fun w => θ (x + L *ᵥ w)) = N⁻¹ • fun w => g (patchCoord L k x + w) := by
      funext w
      rw [hθg, Pi.smul_apply, smul_eq_mul]
      congr 2
      rw [show x + L *ᵥ w = patchCenter L k + L *ᵥ (patchCoord L k x + w) by
        rw [mulVec_add, ← add_assoc, add_mulVec_patchCoord hL], patchCoord_add_mulVec hL]
    have h2 : ContDiff ℝ a fun w => g (patchCoord L k x + w) :=
      (hgs.of_le (by exact_mod_cast le_top)).comp (contDiff_const.add contDiff_id)
    unfold coordDeriv
    rw [h1, iteratedFDeriv_const_smul_apply h2.contDiffAt, iteratedFDeriv_comp_add_left, add_zero,
      _root_.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hN0,
      inv_mul_le_one₀ hN0, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have h3 : ∏ t : Fin a, ‖(Pi.single (j t) 1 : Vec d)‖ = 1 :=
      Finset.prod_eq_one fun t _ => by rw [Pi.norm_single, norm_one]
    rw [h3, mul_one]
    exact hgb a ha _

end HDHC.LoadK6
