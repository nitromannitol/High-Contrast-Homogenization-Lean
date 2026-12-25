module

public import HDHC.Proofs.Exterior.TrialLevels
public import HDHC.Proofs.Compact.PreliminaryMoments.Coordinates
public import HDHC.Proofs.Walk.Closing
public import HDHC.Statements.Compact.LevelDecay

/-!
# The matrices of a level

Helpers of `DifferenceCost.Stmt`, `DifferenceCostLong.Stmt` and `PotentialPrice.Stmt`: the
consequences of (6.22) for `A_U` and `K_U` with constants that are powers of `2K`, and the form
`𝒢_U` of (6.21) through `A_U`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.DiffCost

variable {d n : ℕ} {S : Type}

/-- The bounds of (6.22) for one level. -/
structure LevelBounds (K κ : ℝ) (F : Level d n S) : Prop where
  posDef : F.A.PosDef
  low : ∀ a : Vec d, (2 * K) ^ (-κ) * vecNormSq a ≤ vecNormSq (F.A *ᵥ a)
  up : ∀ a : Vec d, vecNormSq (F.A *ᵥ a) ≤ (2 * K) ^ κ * F.U * vecNormSq a
  drift : ∀ a : Vec d, vecNormSq (F.Km *ᵥ a) ≤ (2 * K) ^ κ * vecNormSq (F.A *ᵥ a)

/-- (6.22) for all levels of the class `c`; the mass comes from `LevelDecay`. -/
theorem exists_levelBounds (hdec : LevelDecay.Stmt) (d : ℕ) (𝔟 : CompactBase) (c : ℝ)
    (hd : 3 ≤ d) (hc : 1 ≤ c) : ∃ κ : ℝ, 0 ≤ κ ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
        LevelBounds K κ F := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨s, k, C₀, δ₁, cw, -, -, -, h⟩ := hdec d 𝔟 c (1 / 4) 5 hd hc (by norm_num)
    (lt_min (by norm_num) (by linarith)) (by rw [div_lt_iff₀ (by linarith)]; linarith)
  obtain ⟨c', hcomp⟩ := MeanComparison.proof d s C₀ (by omega)
  refine ⟨|c'|, abs_nonneg _, fun n S _ _ V K hn hK hV F hF => ?_⟩
  obtain ⟨m, κ₀, hm, hD⟩ := h n S V K hn hK hV F hF
  have hU0 : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have hsol : (F.walkEnv V m κ₀).HasSolutions K F.U C₀ := fun E' hE' p => by
    obtain ⟨u, hu⟩ := hD E' hE' p
    exact ⟨u, hu.isSolution, hu.slope_le⟩
  obtain ⟨-, h1, -⟩ := hcomp n S (F.walkEnv V m κ₀) K F.U hK.le hF.one_le hm.environment hsol
    F.T F.Km (Level.isMeanMatrix_walkEnv hF.isMeanMatrix m κ₀)
  have h6 : (2 * K) ^ c' ≤ (2 * K) ^ |c'| := Real.rpow_le_rpow_of_exponent_le h2K (le_abs_self _)
  have h7 : (2 * K) ^ (-|c'|) ≤ (2 * K) ^ (-c') :=
    Real.rpow_le_rpow_of_exponent_le h2K (neg_le_neg (le_abs_self _))
  refine ⟨hF.posDef_A, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · rw [hF.vecNormSq_A]
    exact (mul_le_mul_of_nonneg_right h7 (vecNormSq_nonneg a)).trans (h1 a).1
  · rw [hF.vecNormSq_A]
    exact (h1 a).2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h6 hU0.le) (vecNormSq_nonneg a))
  · rw [hF.vecNormSq_A]
    have h8 : 0 ≤ √F.U * a ⬝ᵥ F.T *ᵥ a := by
      rw [← hF.vecNormSq_A]; exact vecNormSq_nonneg _
    exact (h1 a).2.2.trans (mul_le_mul_of_nonneg_right h6 h8)

namespace LevelBounds

variable {K κ : ℝ} {F : Level d n S}

theorem isUnit_det (h : LevelBounds K κ F) : IsUnit F.A.det :=
  (Matrix.isUnit_iff_isUnit_det _).1 h.posDef.isUnit

theorem vecNormSq_inv_le (h : LevelBounds K κ F) (hK : 1 < K) (a : Vec d) :
    vecNormSq (F.A⁻¹ *ᵥ a) ≤ (2 * K) ^ κ * vecNormSq a := by
  have h1 := h.low (F.A⁻¹ *ᵥ a)
  rwa [mulVec_mulVec, Matrix.mul_nonsing_inv _ h.isUnit_det, one_mulVec,
    Real.rpow_neg (by linarith), inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)] at h1

theorem opNorm_le (h : LevelBounds K κ F) (hK : 1 < K) (hκ : 0 ≤ κ) (hU : 1 ≤ F.U) :
    opNorm F.A ≤ (2 * K) ^ κ * √F.U := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h1 : 1 ≤ (2 * K) ^ κ := Real.one_le_rpow h2K hκ
  refine opNorm_le_of_sq (by positivity) fun a => (h.up a).trans
    (mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg a))
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ h1 two_ne_zero) (by linarith)

theorem opNorm_inv_le (h : LevelBounds K κ F) (hK : 1 < K) (hκ : 0 ≤ κ) :
    opNorm F.A⁻¹ ≤ (2 * K) ^ κ := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h1 : 1 ≤ (2 * K) ^ κ := Real.one_le_rpow h2K hκ
  refine opNorm_le_of_sq (by positivity) fun a => (h.vecNormSq_inv_le hK a).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ h1 two_ne_zero) (vecNormSq_nonneg a))

theorem abs_inv_le (h : LevelBounds K κ F) (hK : 1 < K) (hκ : 0 ≤ κ) (i j : Fin d) :
    |F.A⁻¹ i j| ≤ (2 * K) ^ κ :=
  (LocalMin.abs_entry_le_opNorm _ i j).trans (h.opNorm_inv_le hK hκ)

/-- The length `S_U` is at most `(2K)^{E+κ} U^{β+e}`. -/
theorem radius_le (h : LevelBounds K κ F) (hd : 1 ≤ d) (hK : 1 < K) (hκ : 0 ≤ κ) (hU : 0 < F.U)
    (hM : F.M.PosSemidef) (hAA : F.A * F.A = F.M) {β e E : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    F.radius β e E K ≤ (2 * K) ^ (E + κ) * F.U ^ (β + e) := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h1 : (2 * K) ^ (-κ) ≤ opNorm F.M := by
    set v : Vec d := Pi.single ⟨0, hd⟩ 1 with hv
    have hne : vecNormSq v = 1 := by
      simp [vecNormSq, vecDot, hv, Pi.single_apply]
    have h2 := (opNorm_le_iff hM (opNorm_nonneg _)).1 le_rfl v
    rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, hne, mul_one] at h2
    have h3 := h.low v
    have h4 : vecNormSq (F.A *ᵥ v) = v ⬝ᵥ F.M *ᵥ v := by
      have hT : F.Aᵀ = F.A := psdSqrt_transpose F.M
      have h5 : vecNormSq (F.A *ᵥ v) = (F.A *ᵥ v) ⬝ᵥ (F.A *ᵥ v) := rfl
      rw [h5, dotProduct_mulVec, vecMul_mulVec, hT, hAA, ← dotProduct_mulVec]
    rw [hne, mul_one, h4] at h3
    exact h3.trans h2
  have h6 : opNorm F.M ^ (-e) ≤ (2 * K) ^ κ := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h2K0 _) h1
      (neg_nonpos.2 he0)).trans ?_
    rw [← Real.rpow_mul h2K0.le]
    refine Real.rpow_le_rpow_of_exponent_le h2K ?_
    rw [neg_mul_neg]
    exact mul_le_of_le_one_right hκ he1
  rw [Level.radius, Real.rpow_add h2K0]
  calc (2 * K) ^ E * F.U ^ (β + e) * opNorm F.M ^ (-e)
      ≤ (2 * K) ^ E * F.U ^ (β + e) * (2 * K) ^ κ :=
        mul_le_mul_of_nonneg_left h6
          (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU.le _))
    _ = _ := by ring

end LevelBounds

/-- `𝒢_U(p, q) = |A_U p|² / U + |A_U⁻¹ (q - K_U p)|²`, (6.21). -/
theorem form_eq [MeasurableSpace S] {V : CellEnv d S} {c : ℝ} {F : Level d n S}
    (hF : IsLevel V c F) (b : BlockVec d) :
    F.form b =
      vecNormSq (F.A *ᵥ b.1) / F.U + vecNormSq (F.A⁻¹ *ᵥ (b.2 - F.Km *ᵥ b.1)) := by
  have hU : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
  have hs : 0 < √F.U := Real.sqrt_pos.2 hU
  have hsq : √F.U * √F.U = F.U := Real.mul_self_sqrt hU.le
  set v : Vec d := b.2 - F.Km *ᵥ b.1 with hv
  have hT : F.T.PosDef := hF.isMeanMatrix.posDef
  have hdet : IsUnit F.T.det := (Matrix.isUnit_iff_isUnit_det _).1 hT.isUnit
  have hAA : F.A * F.A = F.M := psdSqrt_mul_self hF.posDef_M.posSemidef
  have hAi : (F.A⁻¹)ᵀ = F.A⁻¹ := by
    have h1 : F.Aᵀ = F.A := psdSqrt_transpose F.M
    rw [transpose_nonsing_inv, h1]
  have hMi : F.M⁻¹ = (√F.U)⁻¹ • F.T⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [Level.M, smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
      Matrix.mul_nonsing_inv _ hdet]
  have h2 : vecNormSq (F.A⁻¹ *ᵥ v) = (√F.U)⁻¹ * (v ⬝ᵥ F.T⁻¹ *ᵥ v) := by
    have h3 : vecNormSq (F.A⁻¹ *ᵥ v) = (F.A⁻¹ *ᵥ v) ⬝ᵥ (F.A⁻¹ *ᵥ v) := rfl
    rw [h3, dotProduct_mulVec, vecMul_mulVec, hAi, ← Matrix.mul_inv_rev, hAA, hMi,
      vecMul_smul, smul_dotProduct, ← dotProduct_mulVec, smul_eq_mul]
  rw [h2, hF.vecNormSq_A, Level.form, meanForm, ← hv]
  set X := b.1 ⬝ᵥ F.T *ᵥ b.1
  set Y := v ⬝ᵥ F.T⁻¹ *ᵥ v
  field_simp
  rw [Real.sq_sqrt hU.le]
  ring

/-- (6.22) for the load `(g, K_{Z'} g)` at two levels: `|A_Z⁻¹ (K_{Z'} - K_Z) g|² ≲
|A_{Z'} g|² / Z` for a reduction `Z` of `Z'`. -/
theorem exists_drift_sub_le (hdec : LevelDecay.Stmt) (d : ℕ) (𝔟 : CompactBase) (c : ℝ)
    (hd : 3 ≤ d) (hc : 1 ≤ c) (h𝔟 : 1 ≤ 𝔟.compare) :
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F G : Level d n S, IsLevel V c F → IsLevel V c G →
      IsReduction V 𝔟.compare G F → ∀ g : Vec d,
        vecNormSq (G.A⁻¹ *ᵥ ((F.Km - G.Km) *ᵥ g)) ≤
          𝔟.compare * vecNormSq (F.A *ᵥ g) / G.U := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨s, k, C₀, δ₁, cw, -, -, -, h⟩ := hdec d 𝔟 c (1 / 4) 5 hd hc (by norm_num)
    (lt_min (by norm_num) (by linarith)) (by rw [div_lt_iff₀ (by linarith)]; linarith)
  intro n S _ _ V K hn hK hV F G hF hG hr g
  have hmass : ∀ H : Level d n S, IsLevel V c H → ∃ m κ₀,
      (H.walkEnv V m κ₀).IsEnvironment s K H.U ∧ (H.walkEnv V m κ₀).HasSolutions K H.U C₀ := by
    intro H hH
    obtain ⟨m, κ₀, hm, hD⟩ := h n S V K hn hK hV H hH
    refine ⟨m, κ₀, hm.environment, fun E' hE' p => ?_⟩
    obtain ⟨u, hu⟩ := hD E' hE' p
    exact ⟨u, hu.isSolution, hu.slope_le⟩
  obtain ⟨m, κ₀, hE, hs⟩ := hmass F hF
  obtain ⟨m', κ₀', hE', hs'⟩ := hmass G hG
  have h1 := form_le_of_isReduction MeanComparison.proof (by omega) hK.le h𝔟 hF hG hr hE hs hE' hs'
    (g, F.Km *ᵥ g)
  rw [form_eq hF, form_eq hG] at h1
  simp only [sub_self, mulVec_zero] at h1
  have h0 : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
  rw [h0, add_zero] at h1
  have hFU : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
  have hGU : 0 < G.U := lt_of_lt_of_le one_pos hG.one_le
  have h2 : 0 ≤ vecNormSq (G.A *ᵥ g) / G.U := div_nonneg (vecNormSq_nonneg _) hGU.le
  rw [sub_mulVec]
  have e : 𝔟.compare * (F.U / G.U) * (vecNormSq (F.A *ᵥ g) / F.U) =
      𝔟.compare * vecNormSq (F.A *ᵥ g) / G.U := by
    field_simp
  rw [e] at h1
  linarith

end HDHC.DiffCost
