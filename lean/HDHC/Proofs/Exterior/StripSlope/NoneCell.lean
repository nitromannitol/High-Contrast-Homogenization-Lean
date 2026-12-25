module

public import HDHC.Proofs.Compact.ErrorSetting
public import HDHC.Proofs.Compact.FaceValues
public import HDHC.Proofs.Exterior.StripSlope.Cells
public import HDHC.Proofs.Exterior.StripSlope.Cutoff

/-!
# The first term of the chain on one cell

Helper of `StripSlope.Stmt`; the term `I - P_0`. The pair `(φ(z) ∇ξ(z) · x, face(σ ∇ξ))` on the cell
`z` vanishes far from the faces, and near them it is bounded by `|∇ξ|² ≤ C / w²` times the potential
at the center and the squared columns of `σ` on the faces.

The lemmas that do not mention the multiplier, and the moments, are used also for the wide strips of
the dimension three, `Proofs/Three/WideStripSlope/`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X7.Slope

variable {d n m : ℕ} {S : Type} [MeasurableSpace S]

/-- The term `I - P_0` drifts with the whole flux. -/
theorem driftField_first (χ : Vec d → ℝ) (F J : Vec d → Vec d) :
    driftField χ none 0 F J = J := by
  unfold driftField optMean
  funext y
  simp

theorem abs_sub_le_half_of_square (z : Fin d → ℤ) (a : Terminal d n) {t : Vec d}
    (ht : t ∈ closedCell d) (i : Fin d) :
    |(intVec z + squarePoint a t) i - z i| ≤ 1 / 2 := by
  have h := K9.squarePoint_mem a ht i
  have e : (intVec z + squarePoint a t) i - z i = squarePoint a t i := by
    simp [intVec]
  rwa [e]

/-- `|σ v|² ≤ |v|² Σ_j |σ e_j|²`. -/
theorem vecNormSq_mulVec_le (σ : Mat d) (v : Vec d) :
    vecNormSq (σ *ᵥ v) ≤ vecNormSq v * ∑ j, vecNormSq (σ *ᵥ Pi.single j 1) := by
  have h1 : ∀ i, (σ *ᵥ v) i * (σ *ᵥ v) i ≤ vecNormSq v * ∑ j, σ i j * σ i j := by
    intro i
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => σ i j) v
    simp only [pow_two] at h
    have e : (σ *ᵥ v) i = ∑ j, σ i j * v j := rfl
    have e' : vecNormSq v = ∑ j, v j * v j := by unfold vecNormSq vecDot; rfl
    rw [e, e', mul_comm (∑ j, v j * v j)]
    exact h
  have e2 : ∀ u : Vec d, vecNormSq u = ∑ i, u i * u i := fun u => by
    unfold vecNormSq vecDot; rfl
  rw [e2 (σ *ᵥ v)]
  simp only [e2 (σ *ᵥ Pi.single _ 1)]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_single_one]
  rfl

theorem vecNormSq_nonneg' (v : Vec d) : 0 ≤ vecNormSq v := by
  unfold vecNormSq vecDot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem abs_vecDot_le (u v : Vec d) : |vecDot u v| ≤ √(vecNormSq u) * √(vecNormSq v) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simp only [pow_two] at h
  rw [← Real.sqrt_mul (vecNormSq_nonneg' u)]
  refine Real.abs_le_sqrt ?_
  rw [pow_two]
  exact h

/-- The voltage of a term is Lipschitz with the constant `|φ_k(z)| |∇θ(z)|`. -/
theorem hasLipBound_cellFlatVolt (t : ℝ) (v : Vec d) :
    HasLipBound (d := d) (n := n) (fun a => t * cellFlatVolt v a) (|t| * √(vecNormSq v)) := by
  intro a a'
  have e : t * cellFlatVolt v a - t * cellFlatVolt v a' = t * vecDot v (a.point - a'.point) := by
    rw [← mul_sub]
    congr 1
    exact (dotProduct_sub v a.point a'.point).symm
  rw [e, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_vecDot_le _ _) (abs_nonneg _)

/-- `U⁻¹ Σ_j |σ(y) e_j|²`. -/
noncomputable def columnSq (U : ℝ) (σ : Vec d → Mat d) (y : Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (U⁻¹ * ∑ j, vecNormSq (σ y *ᵥ Pi.single j 1))

/-- The integral of `U⁻¹ |σ|²` over the faces of one cell. -/
noncomputable def faceSq (n : ℕ) (U : ℝ) (σ : Vec d → Mat d) (z : Fin d → ℤ) : ℝ≥0∞ :=
  ∑ a : Terminal d n, ENNReal.ofReal (contactArea d n) *
    ∫⁻ t in closedCell d, columnSq U σ (intVec z + squarePoint a t)

theorem continuous_mulVec_grad {σ : Vec d → Mat d} {ξ : Vec d → ℝ} (hξ : ContDiff ℝ ∞ ξ)
    (hσ : ∀ i j, ContDiff ℝ ∞ fun y => σ y i j) :
    Continuous fun y => σ y *ᵥ vecGrad ξ y := by
  have h1 : ContDiff ℝ ∞ (vecGrad ξ) := TrialLoad.contDiff_vecGrad_of_smooth hξ
  refine continuous_pi fun i => ?_
  simp only [mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ =>
    (hσ i j).continuous.mul ((continuous_apply j).comp h1.continuous)

/-- Outside the cells near the faces the pair of the first term vanishes. -/
theorem pair_far {z₀ z : Fin d → ℤ} {L : ℕ} {w : ℝ} {M : ℕ → ℝ} {ξ : Vec d → ℝ}
    (hξ : IsStrip z₀ L w M ξ) (hz : z ∈ cubeCells z₀ L)
    (hz' : z ∉ X6.nearCells z₀ L (4 * w + 1)) (φ : ℝ) (σ : Vec d → Mat d) :
    (fun a : Terminal d n => φ * cellFlatVolt (vecGrad ξ (intVec z)) a) = 0 ∧
      (fun a : Terminal d n => faceFlux (fun y => σ y *ᵥ vecGrad ξ y) z a) = 0 := by
  have h0 : vecGrad ξ (intVec z) = 0 :=
    vecGrad_eq_zero_far hξ hz hz' (fun i => by simp [intVec])
  constructor
  · funext a
    rw [h0]
    simp [cellFlatVolt, vecDot]
  · funext a
    have h3 : ∫ t in closedCell d,
        vecDot (σ (intVec z + squarePoint a t) *ᵥ vecGrad ξ (intVec z + squarePoint a t))
          a.normal = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      rw [vecGrad_eq_zero_far hξ hz hz' (abs_sub_le_half_of_square z a ht), mulVec_zero]
      simp [vecDot]
    rw [faceFlux, h3, mul_zero]
    rfl

/-- The squared norms of the pair of the first term on a cell. -/
theorem pair_near (hd : 1 ≤ d) {z₀ : Fin d → ℤ} {L : ℕ} {w : ℝ} {M : ℕ → ℝ} {ξ : Vec d → ℝ}
    (hξ : IsStrip z₀ L w M ξ) (hw : 0 < w) {U κ : ℝ} (hU : 0 < U) (hUw : U ≤ w ^ 2)
    (hκ : κ = ((d : ℝ) * (|M 1| * d)) ^ 2) (z : Fin d → ℤ) (φ : ℝ) {σ : Vec d → Mat d}
    (hσ : ∀ i j, ContDiff ℝ ∞ fun y => σ y i j) :
    ENNReal.ofReal ((|φ| * √(vecNormSq (vecGrad ξ (intVec z)))) ^ 2 +
        currentNormSq (fun a : Terminal d n => faceFlux (fun y => σ y *ᵥ vecGrad ξ y) z a)) ≤
      ENNReal.ofReal κ *
        (ENNReal.ofReal U⁻¹ * ENNReal.ofReal (φ ^ 2) + faceSq n U σ z) := by
  have hκ0 : 0 ≤ κ := hκ ▸ sq_nonneg _
  have hgrad : ∀ y, vecNormSq (vecGrad ξ y) ≤ κ / w ^ 2 := by
    intro y
    refine (vecNormSq_vecGrad_le hd hw hξ y).trans_eq ?_
    rw [hκ, ← div_pow]
    ring
  have hUw' : κ * U / w ^ 2 ≤ κ := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hUw hκ0
  have hbsq : ENNReal.ofReal ((|φ| * √(vecNormSq (vecGrad ξ (intVec z)))) ^ 2) ≤
      ENNReal.ofReal (κ * U / w ^ 2) * (ENNReal.ofReal U⁻¹ * ENNReal.ofReal (φ ^ 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow, sq_abs, Real.sq_sqrt (vecNormSq_nonneg' _)]
    refine (mul_le_mul_of_nonneg_left (hgrad (intVec z)) (sq_nonneg _)).trans_eq ?_
    field_simp
  have hcn : ENNReal.ofReal (currentNormSq
      (fun a : Terminal d n => faceFlux (fun y => σ y *ᵥ vecGrad ξ y) z a)) ≤
        ENNReal.ofReal (κ * U / w ^ 2) * faceSq n U σ z := by
    refine (TrialLoad.currentNormSq_faceFlux_le
      (continuous_mulVec_grad hξ.contDiff hσ) z).trans ?_
    rw [faceSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    rw [columnSq, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set y := intVec z + squarePoint a t
    refine (vecNormSq_mulVec_le _ _).trans ?_
    have h3 : 0 ≤ ∑ j, vecNormSq (σ y *ᵥ Pi.single j 1) :=
      Finset.sum_nonneg fun j _ => vecNormSq_nonneg' _
    refine (mul_le_mul_of_nonneg_right (hgrad y) h3).trans_eq ?_
    field_simp
  refine ENNReal.ofReal_add_le.trans ?_
  rw [mul_add]
  exact add_le_add (hbsq.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hUw') _))
    (hcn.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hUw') _))

/-- The price of the pair of the first term on one cell of the cube. -/
theorem price_first (hd : 1 ≤ d) {z₀ z : Fin d → ℤ} {L : ℕ} {w : ℝ} {M : ℕ → ℝ} {ξ : Vec d → ℝ}
    (hξ : IsStrip z₀ L w M ξ) (hw : 0 < w) {U κ H k : ℝ} (hU : 1 ≤ U) (hUw : U ≤ w ^ 2)
    (hκ : κ = ((d : ℝ) * (|M 1| * d)) ^ 2) (hH : 1 ≤ H) (hk : 0 ≤ k)
    (hz : z ∈ cubeCells z₀ L) (A : CellMap d n)
    (hprice : ∀ (ℓ r : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
      centeredPrice U A ℓ r ≤ k * H ^ k * (b ^ 2 + currentNormSq r))
    (φ : ℝ) {σ : Vec d → Mat d} (hσ : ∀ i j, ContDiff ℝ ∞ fun y => σ y i j) :
    ENNReal.ofReal (centeredPrice U A (fun a => φ * cellFlatVolt (vecGrad ξ (intVec z)) a)
        (fun a => faceFlux (fun y => σ y *ᵥ vecGrad ξ y) z a)) ≤
      if z ∈ X6.nearCells z₀ L (4 * w + 1) then ENNReal.ofReal (k * κ) *
        (ENNReal.ofReal (H ^ k) *
          (ENNReal.ofReal U⁻¹ * ENNReal.ofReal (φ ^ 2) + faceSq n U σ z)) else 0 := by
  have : NeZero d := ⟨by omega⟩
  split_ifs with hnear
  swap
  · obtain ⟨h1, h2⟩ := pair_far (n := n) hξ hz hnear φ σ
    rw [h1, h2, centeredPrice_zero, ENNReal.ofReal_zero]
  · have h1 := hprice (fun a => φ * cellFlatVolt (vecGrad ξ (intVec z)) a)
      (fun a => faceFlux (fun y => σ y *ᵥ vecGrad ξ y) z a)
      (|φ| * √(vecNormSq (vecGrad ξ (intVec z)))) (by positivity) (hasLipBound_cellFlatVolt _ _)
    have h2 := pair_near (n := n) hd hξ hw (by linarith) hUw hκ z φ hσ
    have hk0 : 0 ≤ k * H ^ k := mul_nonneg hk (Real.rpow_nonneg (by linarith) _)
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul hk0]
    refine (mul_le_mul_right h2 _).trans_eq ?_
    rw [ENNReal.ofReal_mul hk, ENNReal.ofReal_mul hk]
    ring

theorem measurable_columnSq {σ : Sample d S → Vec d → Mat d}
    (hσ : ∀ i j, Measurable fun p : Sample d S × Vec d => σ p.1 p.2 i j) (U : ℝ) :
    Measurable (Function.uncurry fun (y : Vec d) (x : Sample d S) => columnSq U (σ x) y) := by
  have hentry : ∀ (j : Fin d), Measurable fun p : Sample d S × Vec d =>
      vecNormSq (σ p.1 p.2 *ᵥ Pi.single j 1) := by
    intro j
    have e : (fun p : Sample d S × Vec d => vecNormSq (σ p.1 p.2 *ᵥ Pi.single j 1)) =
        fun p => ∑ i, σ p.1 p.2 i j * σ p.1 p.2 i j := by
      funext p
      rw [mulVec_single_one]
      unfold vecNormSq vecDot
      rfl
    rw [e]
    exact Finset.measurable_fun_sum _ fun i _ => (hσ i j).mul (hσ i j)
  have h : Measurable fun q : Vec d × Sample d S =>
      U⁻¹ * ∑ j, vecNormSq (σ q.2 q.1 *ᵥ Pi.single j 1) :=
    (Finset.measurable_fun_sum Finset.univ fun j _ =>
      (hentry j).comp measurable_swap).const_mul U⁻¹
  have e : (Function.uncurry fun (y : Vec d) (x : Sample d S) => columnSq U (σ x) y) =
      fun q => ENNReal.ofReal (U⁻¹ * ∑ j, vecNormSq (σ q.2 q.1 *ᵥ Pi.single j 1)) := by
    funext q
    simp only [Function.uncurry, columnSq]
  rw [e]
  exact h.ennreal_ofReal

theorem first_moments [StandardBorelSpace S] (hd : 1 ≤ d) (V : CellEnv d S)
    [IsProbabilityMeasure V.law] {K U CD Cm δ p : ℝ} (hK : 1 < K) (hU : 1 ≤ U)
    (hCD : 0 ≤ CD) (hCm : 0 ≤ Cm) (hp : 1 ≤ p)
    {σ : Sample d S → Vec d → Mat d} {φ : Sample d S → Vec d → ℝ}
    (hσm : ∀ i j, Measurable fun q : Sample d S × Vec d => σ q.1 q.2 i j)
    (hφm : ∀ y, Measurable fun x => φ x y)
    (hσ1 : ∀ (y : Vec d) (j : Fin d), meanNormSq V (fun x => σ x y *ᵥ Pi.single j 1) ≤
      lossFactor K U CD (δ / 2) * ENNReal.ofReal U)
    (hφ1 : ∀ y, ∫⁻ x, ENNReal.ofReal (φ x y ^ 2) ∂V.law ≤
      lossFactor K U CD (δ / 2) * ENNReal.ofReal U)
    (hσp : ∀ (y : Vec d) (j : Fin d),
      lqNorm p (fun x => ENNReal.ofReal (vecNormSq (σ x y *ᵥ Pi.single j 1))) V.law ≤
        ENNReal.ofReal ((2 * K * U) ^ Cm))
    (hφp : ∀ y, lqNorm p (fun x => ENNReal.ofReal (φ x y ^ 2)) V.law ≤
      ENNReal.ofReal ((2 * K * U) ^ Cm)) (z : Fin d → ℤ) :
    Measurable (fun x => ENNReal.ofReal U⁻¹ * ENNReal.ofReal (φ x (intVec z) ^ 2) +
        faceSq n U (σ x) z) ∧
      ∫⁻ x, (ENNReal.ofReal U⁻¹ * ENNReal.ofReal (φ x (intVec z) ^ 2) + faceSq n U (σ x) z)
          ∂V.law ≤ lossFactor K U (CD + Cm + 3 * d + 6) (δ / 2) ∧
      lqNorm p (fun x => ENNReal.ofReal U⁻¹ * ENNReal.ofReal (φ x (intVec z) ^ 2) +
          faceSq n U (σ x) z) V.law ≤
        ENNReal.ofReal ((2 * K * U) ^ (CD + Cm + 3 * d + 6)) := by
  have hU0 : 0 < U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hB : 2 ≤ 2 * K * U := by nlinarith
  have hB1 : 1 ≤ 2 * K * U := by linarith
  have hB0 : 0 < 2 * K * U := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdK : (d : ℝ) ≤ (2 * K) ^ (d : ℝ) := X6.le_two_mul_rpow hK.le hd0
  have hinvU : ENNReal.ofReal U⁻¹ ≤ 1 := by
    rw [ENNReal.ofReal_le_one]
    exact inv_le_one_of_one_le₀ hU
  have hcancel : ENNReal.ofReal U⁻¹ * ENNReal.ofReal U = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hU0.ne', ENNReal.ofReal_one]
  have hYm := measurable_columnSq hσm U
  have hYsum : ∀ y x, columnSq U (σ x) y = ∑ j : Fin d, ENNReal.ofReal U⁻¹ *
      ENNReal.ofReal (vecNormSq (σ x y *ᵥ Pi.single j 1)) := by
    intro y x
    rw [columnSq, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun j _ => vecNormSq_nonneg' _, Finset.mul_sum]
  have hmeas1 : ∀ (y : Vec d) (j : Fin d), Measurable fun x =>
      ENNReal.ofReal (vecNormSq (σ x y *ᵥ Pi.single j 1)) := by
    intro y j
    have e : (fun x => vecNormSq (σ x y *ᵥ Pi.single j 1)) =
        fun x => ∑ i, σ x y i j * σ x y i j := by
      funext x
      rw [mulVec_single_one]
      unfold vecNormSq vecDot
      rfl
    have h : ∀ i, Measurable fun x => σ x y i j := fun i =>
      (hσm i j).comp (measurable_id.prodMk measurable_const)
    exact (e ▸ Finset.measurable_fun_sum _ fun i _ => (h i).mul (h i)).ennreal_ofReal
  have hY1 : ∀ y, lqNorm 1 (fun x => columnSq U (σ x) y) V.law ≤
      lossFactor K U (CD + d) (δ / 2) := by
    intro y
    rw [TrialLoad.lqNorm_one, lintegral_congr (hYsum y), lintegral_finsetSum _ fun j _ =>
      (hmeas1 y j).const_mul _]
    have h1 : ∀ j : Fin d, ∫⁻ x, ENNReal.ofReal U⁻¹ *
        ENNReal.ofReal (vecNormSq (σ x y *ᵥ Pi.single j 1)) ∂V.law ≤
          lossFactor K U CD (δ / 2) := by
      intro j
      rw [lintegral_const_mul _ (hmeas1 y j)]
      refine (mul_le_mul_right (hσ1 y j) _).trans_eq ?_
      rw [mul_left_comm, hcancel, mul_one]
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm,
      ← ENNReal.ofReal_natCast, ← lossFactor_mul_rpow hK hU0.le]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hdK) _
  have hY2 : ∀ y, lqNorm p (fun x => columnSq U (σ x) y) V.law ≤
      ENNReal.ofReal ((2 * K * U) ^ (Cm + d)) := by
    intro y
    have h1 : ∀ j : Fin d, lqNorm p (fun x => ENNReal.ofReal U⁻¹ *
        ENNReal.ofReal (vecNormSq (σ x y *ᵥ Pi.single j 1))) V.law ≤
          ENNReal.ofReal ((2 * K * U) ^ Cm) := by
      intro j
      rw [CompactK2.lqNorm_const_mul (by linarith) ENNReal.ofReal_ne_top]
      refine (mul_le_mul' hinvU le_rfl).trans ?_
      rw [one_mul]
      exact hσp y j
    have h2 : lqNorm p (fun x => columnSq U (σ x) y) V.law ≤
        ∑ j : Fin d, lqNorm p (fun x => ENNReal.ofReal U⁻¹ *
          ENNReal.ofReal (vecNormSq (σ x y *ᵥ Pi.single j 1))) V.law := by
      rw [funext (hYsum y)]
      exact CompactK2.lqNorm_sum_le hp _ fun j _ => ((hmeas1 y j).const_mul _).aemeasurable
    refine h2.trans ((Finset.sum_le_sum fun j _ => h1 j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), add_comm Cm,
      Real.rpow_add hB0]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact hdK.trans (Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le hU) hd0)
  have hfaces := TrialLoad.isSmall_faces (n := n) (V := V) (K := K)
    (U := U) (C := CD + Cm + d) (δ := δ / 2) (p := p)
    (Y := fun y x => columnSq U (σ x) y) hK hU hp hYm
    (fun y => (hY1 y).trans (lossFactor_mono hK hU0.le (by linarith)))
    (fun y => (hY2 y).trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)))) z
  have hSm : Measurable fun x => faceSq n U (σ x) z := hfaces.measurable
  have hPm : Measurable fun x => ENNReal.ofReal U⁻¹ * ENNReal.ofReal (φ x (intVec z) ^ 2) :=
    (((hφm _).pow_const 2).ennreal_ofReal).const_mul _
  refine ⟨hPm.add hSm, ?_, ?_⟩
  · rw [lintegral_add_left hPm]
    have h1 : ∫⁻ x, ENNReal.ofReal U⁻¹ * ENNReal.ofReal (φ x (intVec z) ^ 2) ∂V.law ≤
        lossFactor K U CD (δ / 2) := by
      rw [lintegral_const_mul _ (((hφm _).pow_const 2).ennreal_ofReal)]
      refine (mul_le_mul_right (hφ1 _) _).trans_eq ?_
      rw [mul_left_comm, hcancel, mul_one]
    have h2 : lossFactor K U CD (δ / 2) ≤ lossFactor K U (CD + Cm + 3 * d + 1) (δ / 2) :=
      lossFactor_mono hK hU0.le (by linarith)
    have h3 : ∫⁻ x, faceSq n U (σ x) z ∂V.law ≤ lossFactor K U (CD + Cm + 3 * d + 1) (δ / 2) :=
      hfaces.mean.trans_eq (by congr 1; ring)
    refine (add_le_add (h1.trans h2) h3).trans ?_
    rw [← two_mul]
    have h4 := const_mul_lossFactor_le (C := CD + Cm + 3 * d + 1) (δ := δ / 2) hK hU0.le
      (κ := 2) one_le_two
    rw [ENNReal.ofReal_ofNat] at h4
    exact h4.trans (lossFactor_mono hK hU0.le (by linarith))
  · refine (ENNReal.lintegral_Lp_add_le hPm.aemeasurable hSm.aemeasurable hp).trans ?_
    change lqNorm p (fun x => ENNReal.ofReal U⁻¹ * ENNReal.ofReal (φ x (intVec z) ^ 2)) V.law +
      lqNorm p (fun x => faceSq n U (σ x) z) V.law ≤ _
    have h1 : lqNorm p (fun x => ENNReal.ofReal U⁻¹ * ENNReal.ofReal (φ x (intVec z) ^ 2))
        V.law ≤ ENNReal.ofReal ((2 * K * U) ^ (CD + Cm + 3 * d + 1)) := by
      rw [CompactK2.lqNorm_const_mul (by linarith) ENNReal.ofReal_ne_top]
      refine (mul_le_mul' hinvU le_rfl).trans ?_
      rw [one_mul]
      refine (hφp _).trans (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)))
    have h2 : lqNorm p (fun x => faceSq n U (σ x) z) V.law ≤
        ENNReal.ofReal ((2 * K * U) ^ (CD + Cm + 3 * d + 1)) :=
      hfaces.moment.trans_eq (by congr 2; ring)
    refine (add_le_add h1 h2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : CD + Cm + 3 * d + 6 = (CD + Cm + 3 * d + 1) + 5 := by ring
    rw [e, Real.rpow_add hB0 _ 5, mul_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h5 : (2 : ℝ) ^ (5 : ℝ) ≤ (2 * K * U) ^ (5 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hB (by norm_num)
    refine le_trans ?_ h5
    norm_num

end HDHC.X7.Slope
