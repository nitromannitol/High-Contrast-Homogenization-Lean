module

public import HDHC.Proofs.Three.TripVolume.Cells
public import HDHC.Statements.Walk.UnitPriceBounds
import HDHC.Proofs.Closing.Walk
import HDHC.Proofs.Compact.EarlierDecay.Matrices
import HDHC.Proofs.ThreeStart.Levels
import HDHC.Proofs.ThreeStart.LinearVariance.Samplewise
import HDHC.Proofs.Walk.AffineEnvironment.Moments
import HDHC.Proofs.Walk.Displacement.Transport
import HDHC.Proofs.Walk.IterationLimit.Solution
import HDHC.Proofs.Walk.StationaryCancellation.Flat
import HDHC.Proofs.Walk.TransferBounds.Cell

/-!
# Bounds for the moments of the tests

Helpers of the target `TestMoments.Stmt`: the mean matrices of a level from both sides and the bound
of a load of price at most one, (6.22); the dual bound of the functional on one cell; the moments of
the energy of a cell and of its weight.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H3

variable {d n : ℕ}

/-! ## The mean matrices and the loads -/

/-- (6.22): `M_U` from both sides, and the size of a load `b` with `𝒢_U(b) ≤ 1`. -/
theorem exists_level_bounds (d : ℕ) (𝔟 : CompactBase) (s : WalkConst) (c : ℝ) (hd : 3 ≤ d) :
    ∃ cM : ℝ, 0 ≤ cM ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (V : CellEnv d S) (K : ℝ), 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ)
      (κ₀ : ℝ), IsMassLevel 𝔟 s K c V F m κ₀ →
      (∀ a : Vec d, (2 * K) ^ (-cM) * vecNormSq a ≤ a ⬝ᵥ (F.M *ᵥ a)) ∧
      (∀ a : Vec d, a ⬝ᵥ (F.M *ᵥ a) ≤ (2 * K) ^ cM * F.U * vecNormSq a) ∧
      ∀ (side : Bool) (b : BlockVec d), F.sideForm side b ≤ 1 →
        vecNormSq b.1 + vecNormSq b.2 ≤ (2 * K) ^ cM * F.U := by
  obtain ⟨c₀, hsol⟩ := StartSolutions.proof d s hd
  obtain ⟨cm, hcm⟩ := MeanComparison.proof d s c₀ (by omega)
  refine ⟨max cm 0, le_max_right _ _, fun n S _ _ V K hK F m κ₀ hm => ?_⟩
  have hU : 1 ≤ F.U := hm.level.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  obtain ⟨h1, h2, -⟩ := hcm n S (F.walkEnv V m κ₀) K F.U hK.le hU hm.environment
    (hsol n S _ K F.U hK.le hU hm.environment hm.admissible) F.T F.Km
    (Level.isMeanMatrix_walkEnv hm.level.isMeanMatrix m κ₀)
  have hM : ∀ a : Vec d, a ⬝ᵥ (F.M *ᵥ a) = √F.U * a ⬝ᵥ F.T *ᵥ a :=
    fun a => by rw [Level.M, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hle : (2 * K) ^ cm ≤ (2 * K) ^ max cm 0 :=
    Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)
  have hge : (2 * K) ^ (-max cm 0) ≤ (2 * K) ^ (-cm) :=
    Real.rpow_le_rpow_of_exponent_le h2K (neg_le_neg (le_max_left _ _))
  have hn0 : ∀ a : Vec d, 0 ≤ vecNormSq a := fun a => by
    simp only [vecNormSq, vecDot]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
  refine ⟨fun a => ?_, fun a => ?_, fun side b hb => ?_⟩
  · rw [hM]
    exact (mul_le_mul_of_nonneg_right hge (hn0 a)).trans (h2 a).1
  · rw [hM]
    exact (h2 a).2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle hU0.le) (hn0 a))
  have key : ∀ p q : Vec d, meanForm F.T F.Km p q / √F.U ≤ 1 →
      vecNormSq p + vecNormSq q ≤ (2 * K) ^ max cm 0 * F.U := by
    intro p q h
    have h3 := (h1 p q).1.trans h
    rw [div_le_one hU0, Real.rpow_neg h2K0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos h2K0 _)]
      at h3
    exact h3.trans (mul_le_mul_of_nonneg_right hle hU0.le)
  cases side
  · exact key b.1 b.2 hb
  · have h := key b.1 (-b.2) hb
    have e : vecNormSq (-b.2) = vecNormSq b.2 := by
      simp only [vecNormSq, vecDot, Pi.neg_apply, neg_mul_neg]
    rwa [e] at h

/-- `det A_U` from below. -/
theorem det_A_ge {S : Type*} {F : Level d n S} (hd : 1 ≤ d) {l : ℝ} (hl : 0 ≤ l) (hM : F.M.PosDef)
    (h : ∀ a : Vec d, l * vecNormSq a ≤ a ⬝ᵥ (F.M *ᵥ a)) : l ^ d ≤ F.A.det ^ 2 := by
  have h1 := K13.opNorm_mul_pow_le_det hM.posSemidef hd hl h
  have h2 : l ≤ opNorm F.M := by
    set e : Vec d := Pi.single ⟨0, by omega⟩ 1 with he
    have hne : vecNormSq e = 1 := by
      rw [vecNormSq, vecDot_eq_dotProduct, he, single_one_dotProduct, Pi.single_eq_same]
    have h3 := (opNorm_le_iff hM.posSemidef (opNorm_nonneg _)).1 le_rfl e
    rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, hne, mul_one] at h3
    have h4 := h e
    rw [hne, mul_one] at h4
    exact h4.trans h3
  have h5 : l ^ d ≤ F.M.det := by
    refine le_trans ?_ h1
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hl _)
  refine h5.trans_eq ?_
  rw [Level.A, K13.det_psdSqrt hM.posSemidef, Real.sq_sqrt hM.det_pos.le]

/-! ## The functional on one cell -/

/-- The dual bound of one cell for the data `l = a · (x - z_C)`, `k = ω_x c · n_C(x)`. -/
theorem abs_cellTerm_le (hU : UnitPriceBounds.Stmt) (d : ℕ) (c₁ : ℝ) (hd : 1 ≤ d) :
    ∃ cU : ℝ, 1 ≤ cU ∧ ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ A : CellMap d n,
      IsRegularCellMap U c₁ H A → ∀ (a c : Vec d) (v : Terminal d n → ℝ),
      |(A *ᵥ v) ⬝ᵥ cellFlatVolt a + (√U)⁻¹ * (flatCurrent c ⬝ᵥ v)| ≤
        √(2 * energy A v * (cU * H ^ cU * (vecNormSq a + 2 * d * vecNormSq c))) := by
  obtain ⟨cU, hcU, h⟩ := hU d c₁ hd
  refine ⟨cU, hcU, fun n U H hU1 hH A hA a c v => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h n U H hU1 hH A hA
  have hsU : 0 < √U := Real.sqrt_pos.2 (by linarith)
  have hz1 : IsZeroTotal (√U • A *ᵥ v) := by
    have h5 := Transfer.isZeroTotal_mulVec hA.isNetwork v
    unfold IsZeroTotal at h5 ⊢
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h5, mul_zero]
  have hz2 : IsZeroTotal (flatCurrent c : Terminal d n → ℝ) := WalkW10.sum_flatCurrent c
  have h5 := h1 v (√U • A *ᵥ v) (cellFlatVolt a) (flatCurrent c) hz1 hz2
  have e : pairPairing v (√U • A *ᵥ v) (cellFlatVolt a) (flatCurrent c) / √U =
      (A *ᵥ v) ⬝ᵥ cellFlatVolt a + (√U)⁻¹ * (flatCurrent c ⬝ᵥ v) := by
    rw [pairPairing, smul_dotProduct, smul_eq_mul, dotProduct_comm v]
    field_simp
    ring
  have e' : |pairPairing v (√U • A *ᵥ v) (cellFlatVolt a) (flatCurrent c)| / √U =
      |(A *ᵥ v) ⬝ᵥ cellFlatVolt a + (√U)⁻¹ * (flatCurrent c ⬝ᵥ v)| := by
    rw [← e, abs_div, abs_of_pos hsU]
  rw [e', h2 v] at h5
  have h6 := h4 (cellFlatVolt a) (flatCurrent c) (√(vecNormSq a)) (Real.sqrt_nonneg _)
    (LinearVarianceT1.hasLipBound_cellFlatVolt a) hz2
  have hn0 : 0 ≤ vecNormSq a := LinearVarianceT1.vecNormSq_nonneg' a
  rw [Real.sq_sqrt hn0] at h6
  have h7 : unitPrice U A (cellFlatVolt a) (flatCurrent c) ≤
      cU * H ^ cU * (vecNormSq a + 2 * d * vecNormSq c) :=
    h6.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (LinearVarianceT1.currentNormSq_flatCurrent_le c))
      (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)))
  have h8 : 0 ≤ energy A v := by
    have h9 := h3 v _ hz1
    rw [h2 v] at h9
    linarith
  exact h5.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h7
    (mul_nonneg zero_le_two h8)))

/-! ## Moments -/

/-- Cauchy-Schwarz for the norm of `(X Y)^{1/2}`. -/
theorem lqNorm_sqrt_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ} (hq : 0 < q)
    {X Y : Ω → ℝ≥0∞} (hX : Measurable X) (hY : Measurable Y) :
    lqNorm q (fun x => (X x * Y x) ^ (1 / 2 : ℝ)) μ ≤
      (lqNorm q X μ * lqNorm q Y μ) ^ (1 / 2 : ℝ) := by
  have h2 : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h2 (f := fun x => X x ^ (q / 2))
    (g := fun x => Y x ^ (q / 2)) (hX.pow_const _).aemeasurable (hY.pow_const _).aemeasurable
  have e : ∀ Z : Ω → ℝ≥0∞, ∫⁻ x, (Z x ^ (q / 2)) ^ (2 : ℝ) ∂μ = ∫⁻ x, Z x ^ q ∂μ := fun Z =>
    lintegral_congr fun x => by rw [← ENNReal.rpow_mul, div_mul_cancel₀ q two_ne_zero]
  have e' : ∫⁻ x, ((X x * Y x) ^ (1 / 2 : ℝ)) ^ q ∂μ =
      ∫⁻ x, ((fun x => X x ^ (q / 2)) * fun x => Y x ^ (q / 2)) x ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [Pi.mul_apply, ← ENNReal.rpow_mul, one_div_mul_eq_div,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  rw [e X, e Y] at h
  unfold lqNorm
  rw [e']
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans_eq ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.rpow_mul,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / q), ← ENNReal.rpow_mul,
    mul_comm (1 / 2 : ℝ)]

variable {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

theorem measurable_cellE_volt (hE : E.IsEnvironment s K U) {p : Vec d} {t : ℝ}
    (hcorr : ∀ y, Measurable fun x => E.corr p t x y) (z : Fin d → ℤ) :
    Measurable fun x => cellE (E.field x) z (E.volt p t x) := by
  have hv : ∀ y, Measurable fun x => E.volt p t x y := fun y => by
    have e : (fun x => E.volt p t x y) = fun x => E.corr p t x y + vecDot p y.point :=
      funext fun x => by rw [WalkEnv.corr]; ring
    rw [e]
    exact (hcorr y).add_const _
  have hA : ∀ a b : Terminal d n, Measurable fun x => E.field x z a b := fun a b =>
    (hE.measurable_map a b).comp (measurable_pi_apply z)
  simp only [cellE, energy, pairing_eq_dotProduct, dotProduct, mulVec, cellVolt]
  exact Finset.measurable_sum _ fun a _ => (hv _).mul
    (Finset.measurable_sum _ fun b _ => (hA a b).mul (hv _))

/-- The norm of the energy of the cell `C_z` is that of `C_0`. -/
theorem lqNorm_cellE_eq (hE : E.IsEnvironment s K U) {p : Vec d} {t : ℝ}
    (hcorr : ∀ y, Measurable fun x => E.corr p t x y)
    (hdiff : HasStationaryDiff E.law (E.volt p t)) (z : Fin d → ℤ) (q : ℝ) :
    lqNorm q (fun x => ENNReal.ofReal (cellE (E.field x) z (E.volt p t x))) E.law =
      lqNorm q (fun x => ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t x))) E.law := by
  have hm : Measurable fun x =>
      ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t x)) ^ q :=
    (measurable_cellE_volt hE hcorr 0).ennreal_ofReal.pow_const q
  unfold lqNorm
  congr 1
  conv_rhs => rw [← WalkW7.lintegral_comp_shift hE z hm]
  refine lintegral_congr_ae ?_
  filter_upwards [hE.isNetworkField, hdiff z] with x hx hd
  have hA : IsNetwork (E.field x z) := (hx.regular z).isNetwork
  have e0 : E.field (shiftSample z x) 0 = E.field x z := by
    change E.map (x (0 + z)) = E.map (x z)
    rw [zero_add]
  set y₀ : Terminal d n → ℝ := cellVolt (E.volt p t (shiftSample z x)) 0 with hy₀
  have key : cellE (E.field (shiftSample z x)) 0 (E.volt p t (shiftSample z x)) =
      cellE (E.field x) z (E.volt p t x) := by
    rcases isEmpty_or_nonempty (Terminal d n) with h | ⟨⟨a₀⟩⟩
    · simp only [cellE, energy, pairing_eq_dotProduct, dotProduct, Finset.univ_eq_empty,
        Finset.sum_empty]
    have e : cellVolt (E.volt p t (shiftSample z x)) 0 = fun a =>
        cellVolt (E.volt p t x) z a -
          (cellVolt (E.volt p t x) z a₀ - cellVolt (E.volt p t (shiftSample z x)) 0 a₀) := by
      funext a
      have h := hd (glue 0 a) (glue 0 a₀)
      rw [W9.shiftContact_glue, W9.shiftContact_glue, zero_add] at h
      simp only [cellVolt]
      linarith
    unfold cellE
    rw [e0, e, Transfer.energy_sub_const hA]
  rw [key]

end HDHC.H3
