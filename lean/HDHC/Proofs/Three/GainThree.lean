module

public import HDHC.Statements.Three.GainOneLength
public import HDHC.Statements.Three.GainThree
public import HDHC.Statements.Walk.LimitVoltage
import HDHC.Defs.Compact.SanityCarrier
import HDHC.Defs.SanityLinear
import HDHC.Proofs.Compact.AssemblyLongGain
import HDHC.Proofs.Compact.FieldIdentities.Potential
import HDHC.Proofs.Compact.FieldRegularity
import HDHC.Proofs.Compact.KernelMean
import HDHC.Proofs.Compact.ShapeAxioms.Forms
import HDHC.Proofs.Three.Compact
import HDHC.Proofs.Three.DeterminantRatio.LevelComparison
import HDHC.Proofs.Three.GainThree.Kernel
import HDHC.Proofs.Three.GainThree.Matrices

/-!
# The gain in three dimensions

Target `GainThree.Stmt`. The gain at one length (`GainOneLength.Stmt`) is used at the constant `E' =
E + 2C`, with `C` of `IsThreshold.two_levels`; then the support of the kernel is preserved for all
`U ≥ 1`, and no case distinction is needed. The comparison of the matrices of the two levels is
(6.22), whose solutions come from `LimitVoltage.Stmt`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

open ThreeRatio ThreeGain

/-- The radii of a level and of its reduction `W`, at a constant `E' = E + 2C`: the norms of the
two changes of matrix. -/
private theorem change_norms {β η c E C₂ K : ℝ}
    {n : ℕ} {S : Type} [MeasurableSpace S] {V : CellEnv 3 S} {F W : Level 3 n S}
    (hβ : IsShape β (1 / 2)) (hK : 1 < K)
    (hF : IsLevel V c F) (hW : IsLevel V c W) (hη : 0 < η) (hWU : W.U = F.U ^ (1 - η))
    (two : (2 * K) ^ (-C₂) * (W.U / F.U) ^ (β + 1 / 2) ≤
          W.radius β (1 / 2) E K / F.radius β (1 / 2) E K ∧
        W.radius β (1 / 2) E K / F.radius β (1 / 2) E K ≤ (2 * K) ^ C₂ * (W.U / F.U) ^ β ∧
        opNorm (F.A⁻¹ * W.A) ≤ (2 * K) ^ C₂ ∧
        opNorm ((F.L β (1 / 2) E K)⁻¹ * W.L β (1 / 2) E K) ≤
          (2 * K) ^ C₂ * (W.radius β (1 / 2) E K / F.radius β (1 / 2) E K) ∧
        opNorm (W.A⁻¹ * F.A) ≤ (2 * K) ^ C₂ * √(F.U / W.U) ∧
        opNorm (F.L β (1 / 2) E K) ≤ (2 * K) ^ (C₂ + E) * F.U ^ (β + 1 / 2)) :
    0 < (W.L β (1 / 2) E K).det ∧ 0 < (F.L β (1 / 2) (E + 2 * C₂) K).det ∧
      opNorm ((F.L β (1 / 2) (E + 2 * C₂) K)⁻¹ * W.L β (1 / 2) E K) ≤ 1 ∧
      opNorm ((W.L β (1 / 2) E K)⁻¹ * F.L β (1 / 2) (E + 2 * C₂) K) ≤
        (2 * K) ^ (4 * C₂) * F.U ^ (η * (β + 1)) := by
  have hx0 : 0 < 2 * K := by linarith
  have hβ0 : 0 < β := by linarith [hβ.half_lt]
  have hU : 0 < F.U := zero_lt_one.trans_le hF.one_le
  have hU1 : 1 ≤ F.U := hF.one_le
  have hW0 : 0 < W.U := zero_lt_one.trans_le hW.one_le
  have hrad : ∀ (H : Level 3 n S), IsLevel V c H → ∀ E : ℝ, 0 < H.radius β (1 / 2) E K := by
    intro H hH E
    have h1 := opNorm_M_pos (by norm_num) hH
    have h2 : 0 < H.U := zero_lt_one.trans_le hH.one_le
    unfold Level.radius
    positivity
  set sF := F.radius β (1 / 2) E K with hsF
  set sW := W.radius β (1 / 2) E K with hsW
  have hsF0 : 0 < sF := hrad F hF E
  have hsW0 : 0 < sW := hrad W hW E
  set σ : ℝ := (2 * K) ^ (2 * C₂) with hσ
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos hx0 _
  have hL' : F.L β (1 / 2) (E + 2 * C₂) K = (σ * sF) • F.A := by
    rw [Level.L, F.radius_add (by linarith : 0 < K) β (1 / 2) E (E + 2 * C₂), add_sub_cancel_left]
  have hAF := Level.posDef_A hF
  have hAW := Level.posDef_A hW
  have hdetF : IsUnit F.A.det := hAF.det_pos.ne'.isUnit
  have hdetW : IsUnit W.A.det := hAW.det_pos.ne'.isUnit
  have hrho : W.U / F.U = F.U ^ (-η) := by
    rw [hWU, div_eq_iff hU.ne', show (1 : ℝ) - η = -η + 1 by ring, Real.rpow_add hU,
      Real.rpow_one]
  have hsqrt : √(F.U / W.U) = F.U ^ (η / 2) := by
    rw [show F.U / W.U = F.U ^ η by rw [← inv_div, hrho, Real.rpow_neg hU.le, inv_inv],
      Real.sqrt_eq_rpow, ← Real.rpow_mul hU.le]
    congr 1
    ring
  obtain ⟨h1, h2, -, h4, h5, -⟩ := two
  rw [hrho] at h1 h2
  rw [hsqrt] at h5
  refine ⟨(hAW.smul hsW0).det_pos, ?_, ?_, ?_⟩
  · rw [hL']
    exact (hAF.smul (mul_pos hσ0 hsF0)).det_pos
  · have hrew : (F.L β (1 / 2) (E + 2 * C₂) K)⁻¹ * W.L β (1 / 2) E K =
        σ⁻¹ • ((F.L β (1 / 2) E K)⁻¹ * W.L β (1 / 2) E K) := by
      have hinv : ∀ t : ℝ, t ≠ 0 → (t • F.A)⁻¹ = t⁻¹ • F.A⁻¹ := fun t ht => by
        refine inv_eq_right_inv ?_
        rw [smul_mul_smul_comm, mul_inv_cancel₀ ht, mul_nonsing_inv _ hdetF, one_smul]
      rw [hL', Level.L, Level.L, ← hsF, ← hsW, hinv _ (mul_pos hσ0 hsF0).ne',
        hinv _ hsF0.ne', smul_mul_smul_comm, smul_mul_smul_comm, smul_smul, mul_inv, mul_assoc]
    have hratio : sW / sF ≤ (2 * K) ^ C₂ :=
      h2.trans (mul_le_of_le_one_right (Real.rpow_nonneg hx0.le _)
        (Real.rpow_le_one (Real.rpow_nonneg hU.le _)
          (Real.rpow_le_one_of_one_le_of_nonpos hU1 (by linarith)) hβ0.le))
    have hle : opNorm ((F.L β (1 / 2) E K)⁻¹ * W.L β (1 / 2) E K) ≤ σ := by
      refine h4.trans ?_
      rw [hσ, show 2 * C₂ = C₂ + C₂ by ring, Real.rpow_add hx0]
      exact mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hx0.le _)
    rw [hrew, CompactK1.opNorm_smul_of_nonneg (inv_nonneg.2 hσ0.le), inv_mul_le_iff₀ hσ0, mul_one]
    exact hle
  · have hrew : (W.L β (1 / 2) E K)⁻¹ * F.L β (1 / 2) (E + 2 * C₂) K =
        (σ * (sF / sW)) • (W.A⁻¹ * F.A) := by
      have hinv : (sW • W.A)⁻¹ = sW⁻¹ • W.A⁻¹ := by
        refine inv_eq_right_inv ?_
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hsW0.ne', mul_nonsing_inv _ hdetW, one_smul]
      rw [hL', Level.L, ← hsW, hinv, smul_mul_smul_comm]
      congr 1
      field_simp
    have hratio : sF / sW ≤ (2 * K) ^ C₂ * F.U ^ (η * (β + 1 / 2)) := by
      have h6 : (F.U ^ (-η)) ^ (β + 1 / 2) = (F.U ^ (η * (β + 1 / 2)))⁻¹ := by
        rw [← Real.rpow_mul hU.le, ← Real.rpow_neg hU.le, neg_mul]
      rw [h6, Real.rpow_neg hx0.le, ← mul_inv] at h1
      have h7 := inv_anti₀ (inv_pos.2 (mul_pos (Real.rpow_pos_of_pos hx0 _)
        (Real.rpow_pos_of_pos hU _))) h1
      rwa [inv_inv, inv_div] at h7
    have hr0 : 0 ≤ σ * (sF / sW) := (mul_pos hσ0 (div_pos hsF0 hsW0)).le
    rw [hrew, CompactK1.opNorm_smul_of_nonneg hr0]
    calc σ * (sF / sW) * opNorm (W.A⁻¹ * F.A)
        ≤ σ * ((2 * K) ^ C₂ * F.U ^ (η * (β + 1 / 2))) * ((2 * K) ^ C₂ * F.U ^ (η / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hratio hσ0.le) h5 (opNorm_nonneg _)
            (mul_nonneg hσ0.le (mul_nonneg (Real.rpow_nonneg hx0.le _)
              (Real.rpow_nonneg hU.le _)))
      _ = (2 * K) ^ (4 * C₂) * F.U ^ (η * (β + 1)) := by
          rw [hσ, show 4 * C₂ = 2 * C₂ + C₂ + C₂ by ring, Real.rpow_add hx0, Real.rpow_add hx0,
            show η * (β + 1) = η * (β + 1 / 2) + η / 2 by ring, Real.rpow_add hU]
          ring

/-- The factor of the kernel is paid by `U^{κ/10⁴}`. -/
private theorem factor_bound {x u β η κ M lam b C₂ C₃ P : ℝ} {m₀ : ℕ} (hx : 2 ≤ x) (hu : 1 ≤ u)
    (hβ : 0 ≤ β) (hβ4 : β ≤ 4) (hη : 0 ≤ η) (hηκ : η * (10 ^ 5 * (m₀ + 14)) ≤ κ)
    (hC₂ : 0 ≤ C₂) (hP : 0 ≤ P) (hlam0 : 0 ≤ lam) (hlam : lam ≤ M * max 1 b ^ (m₀ + 8))
    (hb : b ≤ x ^ (4 * C₂) * u ^ (η * (β + 1))) :
    lam ^ 2 * (4 * P) * (x ^ C₃ * u ^ (1 - κ / 3)) ≤
      x ^ (C₃ + 8 * C₂ * (m₀ + 8) + ⌈4 * P * M ^ 2⌉₊) * u ^ (1 - κ / 5) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hu0 : 0 < u := by linarith
  set N : ℕ := ⌈4 * P * M ^ 2⌉₊ with hN
  have hPM : 4 * P * M ^ 2 ≤ x ^ (N : ℝ) := by
    rw [Real.rpow_natCast]
    refine (Nat.le_ceil _).trans ?_
    have h1 : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    exact h1.trans (pow_le_pow_left₀ zero_le_two hx _)
  set a : ℝ := x ^ (4 * C₂) * u ^ (η * (β + 1)) with ha
  have ha1 : 1 ≤ a := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hx1 (by positivity)) (Real.one_le_rpow hu (mul_nonneg hη (by linarith)))
  have hM0 : 0 ≤ M := by
    have : 0 < max 1 b ^ (m₀ + 8) := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
    exact nonneg_of_mul_nonneg_left (hlam0.trans hlam) this
  have hlam' : lam ≤ M * a ^ (m₀ + 8) := hlam.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le ha1 hb) _) hM0)
  have hpow : (a ^ (m₀ + 8)) ^ 2 =
      x ^ (8 * C₂ * (m₀ + 8)) * u ^ (2 * (η * (β + 1)) * (m₀ + 8)) := by
    rw [← pow_mul, ha, mul_pow, ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_mul_natCast hu0.le]
    congr 2 <;> push_cast <;> ring
  have hexp : 2 * (η * (β + 1)) * (m₀ + 8) + (1 - κ / 3) ≤ 1 - κ / 5 := by
    have hm : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
    have h1 : 2 * (η * (β + 1)) * (m₀ + 8) ≤ 10 * (η * (m₀ + 14)) := by
      have h2 : (β + 1) * (m₀ + 8) ≤ 5 * (m₀ + 14) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      have := mul_le_mul_of_nonneg_left h2 hη
      linear_combination 2 * this
    have h3 : 0 ≤ η * (m₀ + 14) := mul_nonneg hη (by linarith)
    linarith
  calc lam ^ 2 * (4 * P) * (x ^ C₃ * u ^ (1 - κ / 3))
      ≤ (M * a ^ (m₀ + 8)) ^ 2 * (4 * P) * (x ^ C₃ * u ^ (1 - κ / 3)) := by gcongr
    _ = (4 * P * M ^ 2) * (a ^ (m₀ + 8)) ^ 2 * (x ^ C₃ * u ^ (1 - κ / 3)) := by ring
    _ ≤ x ^ (N : ℝ) * (a ^ (m₀ + 8)) ^ 2 * (x ^ C₃ * u ^ (1 - κ / 3)) := by gcongr
    _ = x ^ (C₃ + 8 * C₂ * (m₀ + 8) + N) *
          u ^ (2 * (η * (β + 1)) * (m₀ + 8) + (1 - κ / 3)) := by
        rw [hpow, Real.rpow_add hx0 (C₃ + _), Real.rpow_add hx0 C₃,
          Real.rpow_add hu0 (2 * (η * (β + 1)) * (m₀ + 8))]
        ring
    _ ≤ x ^ (C₃ + 8 * C₂ * (m₀ + 8) + N) * u ^ (1 - κ / 5) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu hexp)
          (Real.rpow_nonneg hx0.le _)

/-- The two second moments at the level `W`, from those at the level `U`. -/
private theorem level_change {d n : ℕ} {S : Type*} [MeasurableSpace S] {V : CellEnv d S}
    {c P lam X Y : ℝ} {F W : Level d n S} (hF : IsLevel V c F) (hW : IsLevel V c W) (hP : 0 ≤ P)
    (hY : 0 ≤ Y)
    (hM : ∀ a : Vec d, a ⬝ᵥ (W.M *ᵥ a) ≤ P * (a ⬝ᵥ (F.M *ᵥ a)) ∧
      a ⬝ᵥ (F.M *ᵥ a) ≤ P * (F.U / W.U) * (a ⬝ᵥ (W.M *ᵥ a)))
    (hform : ∀ b : BlockVec d, W.form b ≤ P * (F.U / W.U) * F.form b)
    (v w : Sample d S → Vec d) (hv : Measurable v)
    (h1 : meanNormSq V (fun s => F.A *ᵥ v s) ≤ ENNReal.ofReal (F.U * Y))
    (h2 : meanNormSq V (fun s => F.A⁻¹ *ᵥ w s) ≤ ENNReal.ofReal Y)
    (hX : lam ^ 2 * (4 * P) * (F.U * Y) ≤ X) :
    meanNormSq V (fun s => W.A *ᵥ (lam • v s)) ≤ ENNReal.ofReal X ∧
      meanNormSq V (fun s => W.A⁻¹ *ᵥ (lam • (w s + (F.Km - W.Km) *ᵥ v s))) ≤
        ENNReal.ofReal (X / W.U) := by
  have hU : 0 < F.U := zero_lt_one.trans_le hF.one_le
  have hW0 : 0 < W.U := zero_lt_one.trans_le hW.one_le
  have hUW : 0 ≤ P * (F.U / W.U) := mul_nonneg hP (div_nonneg hU.le hW0.le)
  have hUY : 0 ≤ F.U * Y := mul_nonneg hU.le hY
  unfold meanNormSq at h1 h2 ⊢
  constructor
  · have hpt : ∀ s, ENNReal.ofReal (vecNormSq (W.A *ᵥ (lam • v s))) ≤
        ENNReal.ofReal (lam ^ 2 * P) * ENNReal.ofReal (vecNormSq (F.A *ᵥ v s)) := by
      intro s
      rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hP)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mulVec_smul, CompactK1.vecNormSq_smul, mul_assoc, vecNormSq_A hW, vecNormSq_A hF]
      exact mul_le_mul_of_nonneg_left (hM _).1 (sq_nonneg _)
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hP)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hX)
    have : 0 ≤ lam ^ 2 * P * (F.U * Y) := mul_nonneg (mul_nonneg (sq_nonneg _) hP) hUY
    linarith
  · set α : ℝ := lam ^ 2 * (2 * (P * (F.U / W.U))) with hα
    set γ : ℝ := lam ^ 2 * (2 * (P / W.U)) with hγ
    have hα0 : 0 ≤ α := mul_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hUW)
    have hγ0 : 0 ≤ γ := mul_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (div_nonneg hP hW0.le))
    have hpt : ∀ s,
        ENNReal.ofReal (vecNormSq (W.A⁻¹ *ᵥ (lam • (w s + (F.Km - W.Km) *ᵥ v s)))) ≤
          ENNReal.ofReal α * ENNReal.ofReal (vecNormSq (F.A⁻¹ *ᵥ w s)) +
            ENNReal.ofReal γ * ENNReal.ofReal (vecNormSq (F.A *ᵥ v s)) := by
      intro s
      rw [← ENNReal.ofReal_mul hα0, ← ENNReal.ofReal_mul hγ0,
        ← ENNReal.ofReal_add (mul_nonneg hα0 (vecNormSq_nonneg _))
          (mul_nonneg hγ0 (vecNormSq_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsum : ∀ a b : Vec d, vecNormSq (a + b) ≤ 2 * vecNormSq a + 2 * vecNormSq b := by
        intro a b
        simp only [vecNormSq, vecDot, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
        refine Finset.sum_le_sum fun i _ => ?_
        nlinarith [sq_nonneg (a i - b i)]
      have ha := vecNormSq_inv_A_le hF hW hUW (fun a => (hM a).2) (w s)
      have hb := vecNormSq_inv_A_skew_le hF hW hform (v s)
      rw [mulVec_smul, CompactK1.vecNormSq_smul, mulVec_add]
      refine (mul_le_mul_of_nonneg_left ((hsum _ _).trans (add_le_add
        (mul_le_mul_of_nonneg_left ha zero_le_two)
        (mul_le_mul_of_nonneg_left hb zero_le_two))) (sq_nonneg lam)).trans_eq ?_
      rw [hα, hγ]
      ring
    have hmeas : Measurable
        fun s => ENNReal.ofReal γ * ENNReal.ofReal (vecNormSq (F.A *ᵥ v s)) := by
      have h3 : Continuous fun a : Vec d => vecNormSq (F.A *ᵥ a) := by
        unfold vecNormSq vecDot
        have h4 : Continuous fun a : Vec d => F.A *ᵥ a :=
          (Matrix.mulVecLin F.A).continuous_of_finiteDimensional
        exact continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp h4).mul ((continuous_apply i).comp h4)
      exact ((h3.measurable.comp hv).ennreal_ofReal).const_mul _
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_right _ hmeas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (add_le_add (mul_le_mul_right h2 _) (mul_le_mul_right h1 _)).trans ?_
    rw [← ENNReal.ofReal_mul hα0, ← ENNReal.ofReal_mul hγ0,
      ← ENNReal.ofReal_add (mul_nonneg hα0 hY) (mul_nonneg hγ0 hUY)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : α * Y + γ * (F.U * Y) = lam ^ 2 * (4 * P) * (F.U * Y) / W.U := by
      rw [hα, hγ]
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right hX hW0.le

/-- AC20e from the gain at one length and the limit voltage. -/
theorem GainThree.proof_of (hgain : GainOneLength.Stmt) (hlim : LimitVoltage.Stmt) :
    GainThree.Stmt := by
  intro 𝔟 E₀ β η m₀ h2000 hE hβ hm hcpt hη hηle χ₀ ρ hχ₀ hρ c E hc hEE
  have hP1 : (1 : ℝ) ≤ 𝔟.compare := le_trans (by norm_num) h2000
  have hP0 : (0 : ℝ) ≤ 𝔟.compare := zero_le_one.trans hP1
  obtain ⟨C₂, hC₂, htwo⟩ := hE.two_levels (1 / 2) c 1 (by norm_num) le_rfl hc
  have hEE' : E₀ (1 / 2) c ≤ E + 2 * C₂ := by linarith
  obtain ⟨C₃, hC₃, hg⟩ := hgain 𝔟 E₀ β m₀ h2000 hE hβ hm hcpt ρ hρ c (E + 2 * C₂) hc hEE'
  obtain ⟨_, -, hcmp⟩ := exists_level_comparison hlim 3 𝔟 c le_rfl hP1 hc
  obtain ⟨M, -, hker⟩ := exists_kernel_change hχ₀ m₀
  refine ⟨C₃ + 8 * C₂ * (m₀ + 8) + ⌈4 * 𝔟.compare * M ^ 2⌉₊, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F W hF hW hred hWU b u₁ u₂ hb hmin k hk j x L
  have hx0 : 0 < 2 * K := by linarith
  have hU : 0 < F.U := zero_lt_one.trans_le hF.one_le
  have hκ := threeKappa_pos hβ.half_lt
  have two := htwo β E hβ hEE n S V K hn hK hV F W hF ⟨W, hW, hred, rfl⟩
  obtain ⟨hLdet, hL'det, hsupp, hsize⟩ :=
    change_norms hβ hK hF hW hη hWU two
  set L' := F.L β (1 / 2) (E + 2 * C₂) K with hL'
  obtain ⟨χ, lam, hχ, hlam0, hlam, hmean⟩ :=
    hker k (by omega) j L L' hLdet hL'det hsupp x
  have hχc : Continuous χ := hχ.contDiff.continuous
  have hχs : HasCompactSupport χ := hχ.hasCompactSupport
  -- the two means at the level `U`
  set v : Sample 3 S → Vec 3 := fun s => kernelMean χ L' (minGrad b u₁ u₂ s) x with hv
  set w : Sample 3 S → Vec 3 := fun s => kernelMean χ L'
    (fun y => minFlux F ρ b u₁ u₂ s y - F.Km *ᵥ minGrad b u₁ u₂ s y) x with hw
  obtain ⟨g1, g2⟩ := hg n S V K hn hK hV F hF b u₁ u₂ hb hmin χ hχ x
  have hvm : Measurable v := by
    have h1 : Measurable fun q : Sample 3 S × Vec 3 => minGrad b u₁ u₂ q.1 q.2 :=
      PairFields.measurable_gradField_param b.1 (v := fun s => u₁ s + u₂ s)
        fun y => (hmin.forward.measurable_volt y).add (hmin.adjoint.measurable_volt y)
    have hχm : Measurable fun q : Sample 3 S × Vec 3 => L'.det⁻¹ * χ (L'⁻¹ *ᵥ (x - q.2)) := by
      have hc2 : Continuous fun y : Vec 3 => L'⁻¹ *ᵥ (x - y) :=
        (Matrix.mulVecLin L'⁻¹).continuous_of_finiteDimensional.comp
          (continuous_const.sub continuous_id)
      exact (continuous_const.mul (hχc.comp hc2)).measurable.comp measurable_snd
    exact (StronglyMeasurable.integral_prod_right' (ν := volume)
      (hχm.smul h1).stronglyMeasurable).measurable
  -- the fields are locally integrable
  have hgrad : ∀ s, LocallyIntegrable (minGrad b u₁ u₂ s) := fun s =>
    FieldRegularity.locallyIntegrable_gradField _ _
  have hflux : ∀ s, Continuous (minFlux F ρ b u₁ u₂ s) := fun s =>
    (FieldFlux.contDiff_fluxField hρ b.2 _).continuous
  have hsub : ∀ (T : Mat 3) (s), LocallyIntegrable
      fun y => minFlux F ρ b u₁ u₂ s y - T *ᵥ minGrad b u₁ u₂ s y := by
    intro T s
    refine (hflux s).locallyIntegrable.sub fun z => ?_
    obtain ⟨t, ht, hi⟩ := hgrad s z
    exact ⟨t, ht, ContinuousLinearMap.integrable_comp
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin T)) hi⟩
  have hsplit : ∀ s, kernelMean χ L'
      (fun y => minFlux F ρ b u₁ u₂ s y - W.Km *ᵥ minGrad b u₁ u₂ s y) x =
        w s + (F.Km - W.Km) *ᵥ v s := by
    intro s
    set D : Vec 3 →L[ℝ] Vec 3 :=
      LinearMap.toContinuousLinearMap (Matrix.mulVecLin (F.Km - W.Km)) with hD
    have hDa : ∀ a, D a = (F.Km - W.Km) *ᵥ a := fun _ => rfl
    have i1 := integrable_smul_comp_sub_mulVec hχc hχs hL'det.ne' (hsub F.Km s) x
    have i2 := integrable_smul_comp_sub_mulVec hχc hχs hL'det.ne' (hgrad s) x
    rw [hw, hv, ← hDa]
    simp only [kernelMean_eq_integral_comp χ hL'det]
    rw [← D.integral_comp_comm i2, ← integral_add i1 (D.integrable_comp i2)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [hDa, sub_mulVec, mulVec_smul, smul_sub]
    abel
  -- the change of the kernel
  have e1 : ∀ s, coordDeriv L j (kernelMean χ₀ L (minGrad b u₁ u₂ s)) x = lam • v s :=
    fun s => hmean _ (hgrad s)
  have e2 : ∀ s, coordDeriv L j (kernelMean χ₀ L
      (fun y => minFlux F ρ b u₁ u₂ s y - W.Km *ᵥ minGrad b u₁ u₂ s y)) x =
        lam • (w s + (F.Km - W.Km) *ᵥ v s) := fun s => by
    rw [hmean _ (hsub W.Km s), hsplit]
  simp only [e1, e2]
  -- the level `W`
  obtain ⟨hM, hform⟩ := (hcmp n S V K hK hV F hF).2 W hW hred
  have hsplitU : F.U ^ (1 - threeKappa β / 3) = F.U * F.U ^ (-(threeKappa β / 3)) := by
    rw [sub_eq_add_neg, Real.rpow_add hU, Real.rpow_one]
  set Y : ℝ := (2 * K) ^ C₃ * F.U ^ (-(threeKappa β / 3)) with hY
  have hUY : (2 * K) ^ C₃ * F.U ^ (1 - threeKappa β / 3) = F.U * Y := by
    rw [hsplitU, hY]; ring
  refine level_change (P := 𝔟.compare) (Y := Y) hF hW hP0
    (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hU.le _)) hM hform v w hvm
    (hUY ▸ g1) g2 ?_
  rw [← hUY, show 1 - 2 * (threeKappa β / 10) = 1 - threeKappa β / 5 by ring]
  have hηκ : η * (10 ^ 5 * (m₀ + 14)) ≤ threeKappa β := by
    rwa [threeEta, le_div_iff₀ (by positivity)] at hηle
  exact factor_bound (by linarith) hF.one_le (by linarith [hβ.half_lt]) hβ.le_four hη.le hηκ hC₂
    hP0 hlam0 hlam hsize

end HDHC
