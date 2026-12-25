module

public import HDHC.Defs.Three.Trial
public import HDHC.Proofs.Compact.DifferenceCost.Levels
public import HDHC.Proofs.Exterior.Levels
public import HDHC.Proofs.Exterior.StripLocal.Means
public import HDHC.Proofs.Three.WideStripSlope.Levels

/-!
# The levels of a strip with `e = 1/2`

Helper of `WideStripLocal.Stmt`. A level is a reduction of itself
(`Proofs/Three/WideStripSlope/Levels.lean`), so `FaceLoads` can be used with `Z_max = U`; the levels
below `U` come from `HasChildren`. The length `S_U` of the last mean and the norms of `L_U = S_U
A_U`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.H13

open HDHC.H8 (isReduction_refl)
open HDHC.X7 (opNorm_mul_le' opNorm_smul' opNorm_zero' opNorm_one_le le_rpow_self)

variable {d n : ℕ}

/-! ## The levels of `FaceLoads` -/

variable {S : Type} [MeasurableSpace S] {V : CellEnv d S}

/-- The hypothesis of `FaceLoads` on the levels, for `Z_max = U`. -/
theorem exists_faceLevels {𝔟 : CompactBase} {c K : ℝ} {F : Level d n S} (hF : IsLevel V c F)
    (hr : IsReduction V 𝔟.compare F F) (hch : HasChildren 𝔟 (LevelClass.all d) c V K F) :
    ∃ G : ℝ → Level d n S,
      ∀ Z ∈ {Z | Z = F.U ∨ Z < F.U ∧ ∃ i : ℕ, Z = 2 ^ i},
        (G Z).U = Z ∧ IsLevel V c (G Z) ∧ IsReduction V 𝔟.compare (G Z) F := by
  classical
  have key : ∀ Z : ℝ, ∃ G : Level d n S, (Z = F.U ∨ Z < F.U ∧ (∃ i : ℕ, Z = 2 ^ i) →
      G.U = Z ∧ IsLevel V c G ∧ IsReduction V 𝔟.compare G F) := by
    intro Z
    by_cases h : Z = F.U
    · exact ⟨F, fun _ => ⟨h.symm, hF, hr⟩⟩
    · by_cases h' : Z < F.U ∧ ∃ i : ℕ, Z = 2 ^ i
      · obtain ⟨hlt, i, rfl⟩ := h'
        obtain ⟨G, h1, h2, h3, -⟩ := hch.2 i hlt
        exact ⟨G, fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨F, fun e => (e.elim h h').elim⟩
  choose G h using key
  exact ⟨G, fun Z hZ => h Z hZ⟩

/-! ## The length of the last mean -/

/-- What is used of the length `S_U` of the last mean `L_U = S_U A_U`. -/
structure TopLength (K κ β E : ℝ) (F : Level d n S) : Prop where
  one_le : 1 ≤ F.radius β (1 / 2) E K
  U_le_sq : F.U ≤ F.radius β (1 / 2) E K ^ 2
  le : F.radius β (1 / 2) E K ≤ (2 * K) ^ (E + κ) * F.U ^ (β + 1 / 2)
  posDef : (F.L β (1 / 2) E K).PosDef
  norm_le : opNorm (F.L β (1 / 2) E K) ≤
    F.radius β (1 / 2) E K * ((2 * K) ^ κ * √F.U)
  norm_inv_le : opNorm (F.L β (1 / 2) E K)⁻¹ ≤ (2 * K) ^ κ / F.radius β (1 / 2) E K

theorem topLength {K κ β E : ℝ} {F : Level d n S} {c : ℝ} (hF : IsLevel V c F) (hd1 : 1 ≤ d)
    (hK : 1 < K) (hκ0 : 0 ≤ κ) (hFb : DiffCost.LevelBounds K κ F) (hsh : IsShape β (1 / 2))
    (hSlow : F.U ^ β ≤ F.radius β (1 / 2) E K) : TopLength K κ β E F := by
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  obtain ⟨SF, hSF⟩ : ∃ SF, SF = F.radius β (1 / 2) E K := ⟨_, rfl⟩
  rw [← hSF] at hSlow
  have hbeta := hsh.half_lt
  have hSF1 : 1 ≤ SF := (Real.one_le_rpow hU1 (by linarith)).trans hSlow
  have hSF0 : 0 < SF := by linarith
  have hsq : F.U ≤ SF ^ 2 := by
    have h1 : F.U ^ (1 / 2 : ℝ) ≤ SF :=
      (Real.rpow_le_rpow_of_exponent_le hU1 hbeta.le).trans hSlow
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hU0.le _) h1 2
    rw [← Real.rpow_natCast (F.U ^ (1 / 2 : ℝ)), ← Real.rpow_mul hU0.le] at h2
    norm_num at h2
    exact h2
  have hle : SF ≤ (2 * K) ^ (E + κ) * F.U ^ (β + 1 / 2) := by
    rw [hSF]
    exact hFb.radius_le hd1 hK hκ0 hU0 hF.posDef_M.posSemidef
      (psdSqrt_mul_self hF.posDef_M.posSemidef) (by norm_num) (by norm_num)
  have hL : F.L β (1 / 2) E K = SF • F.A := by rw [hSF]; rfl
  have hpos : (F.L β (1 / 2) E K).PosDef := hL ▸ hFb.posDef.smul hSF0
  have hN : opNorm (F.L β (1 / 2) E K) ≤ SF * ((2 * K) ^ κ * √F.U) := by
    rw [hL, opNorm_smul' hSF0.le]
    exact mul_le_mul_of_nonneg_left (hFb.opNorm_le hK hκ0 hU1) hSF0.le
  have hinv : (F.L β (1 / 2) E K)⁻¹ = SF⁻¹ • F.A⁻¹ := by
    rw [hL]
    refine inv_eq_right_inv ?_
    rw [smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hSF0.ne', one_smul,
      Matrix.mul_nonsing_inv _ hFb.isUnit_det]
  have hI : opNorm (F.L β (1 / 2) E K)⁻¹ ≤ (2 * K) ^ κ / SF := by
    rw [hinv, opNorm_smul' (inv_nonneg.2 hSF0.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hFb.opNorm_inv_le hK hκ0) hSF0.le
  subst hSF
  exact ⟨hSF1, hsq, hle, hpos, hN, hI⟩

end HDHC.H13
