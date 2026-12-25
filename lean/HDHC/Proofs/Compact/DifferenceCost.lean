module

public import HDHC.Proofs.Compact.DifferenceCost.First
public import HDHC.Proofs.Compact.DifferenceCost.Means
public import HDHC.Proofs.Compact.DifferenceCost.Signed
public import HDHC.Statements.Compact.DifferenceCost

/-!
# Cost of a difference of means, first list (C20a)

Target: `DifferenceCost.Stmt`. The constant is `C₂₀ = β + e + 1/2`. The statement is proved from
`LevelDecay`, `FieldRegularity`, `FieldBounds`, `KernelDerivative`, `LowerLevelMeans` and
`MeanPotential`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.DiffCost

/-- The last step of every bound: the constants go into the loss factor. -/
theorem ofReal_le_loss_mul {K U δ a C X X' A : ℝ} (hK : 1 < K) (hU : 0 ≤ U)
    (hA : A ≤ (2 * K) ^ a) (ha : a ≤ C) (hX0 : 0 ≤ X) (hX : X ≤ X') :
    ENNReal.ofReal (A * (U ^ δ * X)) ≤ lossFactor K U C δ * ENNReal.ofReal X' := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h0 : (0 : ℝ) ≤ (2 * K) ^ C := Real.rpow_nonneg (by linarith) _
  have hUδ : 0 ≤ U ^ δ := Real.rpow_nonneg hU _
  rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg h0 hUδ)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc]
  exact mul_le_mul (hA.trans (Real.rpow_le_rpow_of_exponent_le h2K ha))
    (mul_le_mul_of_nonneg_left hX hUδ) (mul_nonneg hUδ hX0) h0

/-- The radii `R_i` of successive reductions are comparable to the last one. -/
theorem le_pow_mul_last {R : ℕ → ℝ} {Q : ℝ} {N : ℕ} (hQ : 1 ≤ Q) (hR : 0 ≤ R N)
    (h : ∀ i < N, R i ≤ Q * R (i + 1)) : ∀ i ≤ N, R i ≤ Q ^ N * R N := by
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  have h0 : ∀ k i, i + k = N → R i ≤ Q ^ k * R N := by
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [show i = N by omega, pow_zero, one_mul]
    | succ k ih =>
      intro i hi
      refine (h i (by omega)).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (i + 1) (by omega)) hQ0
  intro i hi
  refine (h0 (N - i) i (by omega)).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ (by omega)) hR

/-- The product of the growth of the radius and of the comparison of the two matrices costs
`U^{C₂₀/N}`. -/
theorem radius_up_of {R R' Q t o U β e : ℝ} {N : ℕ} (hQ : 0 ≤ Q) (hR : 0 ≤ R) (ht : 1 ≤ t)
    (hU : 0 ≤ U) (hβ : 0 ≤ β + e + 1 / 2) (htU : t ≤ U ^ (1 / (N : ℝ)))
    (h1 : R' ≤ Q * t ^ (β + e) * R) (ho0 : 0 ≤ o) (ho : o ≤ Q * √t) :
    R' * o ≤ Q ^ 2 * U ^ ((β + e + 1 / 2) / N) * R := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have htW : t ^ (β + e) * √t ≤ U ^ ((β + e + 1 / 2) / N) := by
    have h3 : t ^ (β + e) * √t = t ^ (β + e + 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0]
    rw [h3]
    refine (Real.rpow_le_rpow ht0.le htU hβ).trans_eq ?_
    rw [← Real.rpow_mul hU]
    congr 1
    ring
  calc R' * o ≤ (Q * t ^ (β + e) * R) * (Q * √t) :=
        mul_le_mul h1 ho ho0 (mul_nonneg (mul_nonneg hQ (Real.rpow_nonneg ht0.le _)) hR)
    _ = Q ^ 2 * (t ^ (β + e) * √t) * R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htW (sq_nonneg _)) hR

/-- The two facts of `two_levels` for consecutive levels, in the form used. -/
theorem radius_steps {R R' Q K C₂ U U' β : ℝ} (hK : 1 < K) (hQ : Q = (2 * K) ^ C₂)
    (hR' : 0 < R') (hU : 0 < U) (hU' : U ≤ U') (hβ : 0 ≤ β) {e : ℝ}
    (h1' : (2 * K) ^ (-C₂) * (U / U') ^ (β + e) ≤ R / R')
    (h2 : R / R' ≤ (2 * K) ^ C₂ * (U / U') ^ β) :
    R' ≤ Q * (U' / U) ^ (β + e) * R ∧ R ≤ Q * R' := by
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hQ0 : 0 < Q := hQ ▸ Real.rpow_pos_of_pos h2K0 _
  have hU'0 : 0 < U' := lt_of_lt_of_le hU hU'
  constructor
  · rw [Real.rpow_neg h2K0.le, le_div_iff₀ hR', ← hQ] at h1'
    have h5 : (U' / U) ^ (β + e) * (U / U') ^ (β + e) = 1 := by
      rw [← Real.mul_rpow (div_nonneg hU'0.le hU.le) (div_nonneg hU.le hU'0.le),
        show U' / U * (U / U') = 1 by field_simp, Real.one_rpow]
    have h6 := mul_le_mul_of_nonneg_left h1'
      (mul_nonneg hQ0.le (Real.rpow_nonneg (div_nonneg hU'0.le hU.le) (β + e)))
    refine le_trans (le_of_eq ?_) h6
    calc R' = (Q * Q⁻¹) * ((U' / U) ^ (β + e) * (U / U') ^ (β + e)) * R' := by
          rw [h5, mul_inv_cancel₀ hQ0.ne', one_mul, one_mul]
      _ = _ := by ring
  · rw [div_le_iff₀ hR', ← hQ] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hR'.le)
    exact mul_le_of_le_one_right hQ0.le
      (Real.rpow_le_one (div_nonneg hU.le hU'0.le) ((div_le_one hU'0).2 hU') hβ)

end HDHC.DiffCost

namespace HDHC

open HDHC.DiffCost

/-- C20a from `LevelDecay`, `FieldRegularity`, `FieldBounds`, `KernelDerivative`,
`LowerLevelMeans` and `MeanPotential`. -/
theorem DifferenceCost.proof_of (hdec : LevelDecay.Stmt) (hreg : FieldRegularity.Stmt)
    (hfb : FieldBounds.Stmt) (hker : KernelDerivative.Stmt) (hllm : LowerLevelMeans.Stmt)
    (hpot : MeanPotential.Stmt) : DifferenceCost.Stmt := by
  intro d β e m₀ hd hβ hm₀
  have he0 : 0 ≤ e := le_trans (by norm_num) hβ.quarter_le
  have he1 : e ≤ 1 := hβ.le_half.trans (by norm_num)
  have hβ0 : 0 < β := lt_trans (by norm_num) hβ.half_lt
  have hC₂₀ : 0 ≤ β + e + 1 / 2 := by linarith
  refine ⟨β + e + 1 / 2, hC₂₀, ?_⟩
  intro 𝔟 E₀ h𝔟 hE₀ hCB N₁ c E hN₁ hc hE ρ χ₀ hρ hχ δ hδ
  have h𝔟1 : (1 : ℝ) ≤ 𝔟.compare := le_trans (by norm_num) h𝔟
  have hE0 : 0 ≤ E := (hE₀.nonneg e c).trans hE
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  obtain ⟨κ, hκ, hlb⟩ := exists_levelBounds hdec d 𝔟 c hd hc
  obtain ⟨C₂, hC₂, htwo⟩ := hE₀.two_levels e c 1 hβ.quarter_le hβ.le_half hc
  have hM : 0 ≤ E + κ + β + e := by linarith
  have hmeans := fun N : ℕ => exists_means hllm hker d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hβ hm₀ hCB c E hc
    hE ρ χ₀ hρ hχ N (E + κ + β + e) δ hM hδ
  choose CL hCL0 hCL using hmeans
  obtain ⟨CF, hCF0, hfm⟩ := exists_fieldMoments hdec hfb hreg d 𝔟 c hd hc ρ hρ δ hδ
  have hfacts := exists_fieldFacts hdec hfb hreg d 𝔟 c hd hc ρ hρ
  have hdrift := exists_drift_sub_le hdec d 𝔟 c hd hc h𝔟1
  obtain ⟨L₀, hL₀⟩ : ∃ L : ℝ, L = ∑ N ∈ Finset.range (N₁ + 2), CL N := ⟨_, rfl⟩
  have hL₀0 : 0 ≤ L₀ := hL₀ ▸ Finset.sum_nonneg fun N _ => hCL0 N
  obtain ⟨h₀, hh₀⟩ : ∃ h : ℕ, h = m₀ + d + 2 := ⟨_, rfl⟩
  have hh₀1 : 1 ≤ h₀ := by omega
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = signedConst d h₀ 𝔟.compare := ⟨_, rfl⟩
  have hD4 : 4 ≤ D := by
    have h1 : (1 : ℝ) ≤ ((d : ℝ) ^ h₀) ^ 2 :=
      one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hd1))
    rw [hD, signedConst]
    nlinarith only [h1, mul_le_mul h1 h𝔟1 zero_le_one (zero_le_one.trans h1)]
  have hD1 : 1 ≤ D := le_trans (by norm_num) hD4
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (2 * (N₁ : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by
    have : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    rw [hP]; exact one_le_pow₀ (by linarith)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 4 * h₀ + 2 := ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a : ℝ, a = D + C₂ * ((m : ℝ) + (2 * N₁ : ℕ)) + L₀ + 2 * E + 4 * κ + CF :=
    ⟨_, rfl⟩
  have hC₂m : 0 ≤ C₂ * (m : ℝ) := mul_nonneg hC₂ (Nat.cast_nonneg _)
  have hC₂N : 0 ≤ C₂ * ((2 * N₁ : ℕ) : ℝ) := mul_nonneg hC₂ (Nat.cast_nonneg _)
  have ha₀' : a₀ = D + C₂ * (m : ℝ) + C₂ * ((2 * N₁ : ℕ) : ℝ) + L₀ + 2 * E + 4 * κ + CF := by
    rw [ha₀]; ring
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = P + a₀ := ⟨_, rfl⟩
  have ha₀0 : 0 ≤ a₀ := by
    rw [ha₀']; linarith only [hD1, hC₂m, hC₂N, hL₀0, hE0, hκ, hCF0]
  have hC0 : 0 ≤ C := by rw [hC]; linarith only [hP1, ha₀0]
  refine ⟨C, hC0, ?_⟩
  intro n S _ _ V K hn hK hV F G hF hG h1 hstep hlast b u₁ u₂ θ hb hu
  have := hV.isProbabilityMeasure
  intro Li K' X σ loss large y ν hν
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hFU : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
  have hFδ : 0 ≤ F.U ^ δ := Real.rpow_nonneg hFU.le _
  have hfld := hfacts n S V K hn hK hV F hF b u₁ u₂ hb hu
  have hmom := hfm n S V K hn hK hV F hF b u₁ u₂ hb hu
  -- the levels
  have hLB : ∀ i ≤ N₁, LevelBounds K κ (G i) := fun i hi =>
    hlb n S V K hn hK hV (G i) (hG i hi)
  have hU1 : ∀ i ≤ N₁, 1 ≤ (G i).U := fun i hi => (hG i hi).one_le
  have hR1 : ∀ i ≤ N₁, 1 ≤ (G i).radius β e E K := fun i hi =>
    (Real.one_le_rpow (hU1 i hi) hβ0.le).trans
      (hE₀.one_level β e c E hβ hc hE n S V K hn hK hV (G i) (hG i hi)).1
  have hR0 : ∀ i ≤ N₁, 0 < (G i).radius β e E K := fun i hi =>
    lt_of_lt_of_le one_pos (hR1 i hi)
  have hLpos : ∀ i ≤ N₁, ((G i).L β e E K).PosDef := fun i hi =>
    (hLB i hi).posDef.smul (hR0 i hi)
  -- the chain below `F`
  have hchain : ∀ k i, i + k = N₁ → IsChainBelow V 𝔟.compare c (k + 1) F (G i) := by
    have h0 : ∀ k i, i + k ≤ N₁ → IsChainBelow V 𝔟.compare c k (G (i + k)) (G i) := by
      intro k
      induction k with
      | zero => intro i _; rfl
      | succ k ih =>
        intro i hi
        exact ⟨G (i + k), hG _ (by omega), (hstep (i + k) (by omega)).1, ih i (by omega)⟩
    intro k i hik
    refine ⟨G N₁, hG _ le_rfl, hlast, ?_⟩
    have := h0 k i (by omega)
    rwa [hik] at this
  have hUF : ∀ i ≤ N₁, (G i).U ≤ F.U := by
    have h0 : ∀ k i, i + k = N₁ → (G i).U ≤ F.U := by
      intro k
      induction k with
      | zero =>
        intro i hi
        rw [show i = N₁ by omega]
        exact hlast.le
      | succ k ih =>
        intro i hi
        exact (hstep i (by omega)).1.le.trans (ih (i + 1) (by omega))
    intro i hi
    exact h0 (N₁ - i) i (by omega)
  have hRF : ∀ i ≤ N₁, (G i).radius β e E K ≤ (2 * K * F.U) ^ (E + κ + β + e) := by
    intro i hi
    have hMpos := (hG i hi).posDef_M.posSemidef
    refine ((hLB i hi).radius_le hd1 hK hκ (lt_of_lt_of_le one_pos (hU1 i hi)) hMpos
      (psdSqrt_mul_self hMpos) he0 he1).trans ?_
    rw [Real.mul_rpow h2K0.le hFU.le]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K (by linarith))
      ((Real.rpow_le_rpow (by linarith [hU1 i hi]) (hUF i hi) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hF.one_le (by linarith)))
      (Real.rpow_nonneg (by linarith [hU1 i hi]) _) (Real.rpow_nonneg h2K0.le _)
  -- the means at the levels
  obtain ⟨Lf, hLf⟩ : ∃ Lf : ℝ, Lf = (2 * K) ^ L₀ * F.U ^ δ := ⟨_, rfl⟩
  have hLf0 : 0 ≤ Lf := hLf ▸ mul_nonneg (Real.rpow_nonneg h2K0.le _) hFδ
  have hG_means : ∀ i ≤ N₁, ∀ k ≤ h₀, ∀ (l : Fin k → Fin d) (w : Vec d),
      ∫⁻ x, ENNReal.ofReal (vecNormSq ((G i).A *ᵥ kernelMean (coordDeriv 1 l χ₀)
          ((G i).radius β e E K • (G i).A) (minGrad b u₁ u₂ x) w)) ∂V.law ≤
        ENNReal.ofReal (Lf * F.U) ∧
      ∫⁻ x, ENNReal.ofReal (vecNormSq ((G i).A⁻¹ *ᵥ kernelMean (coordDeriv 1 l χ₀)
          ((G i).radius β e E K • (G i).A)
          (fun z => minFlux F ρ b u₁ u₂ x z - (G i).Km *ᵥ minGrad b u₁ u₂ x z) w)) ∂V.law ≤
        ENNReal.ofReal (Lf * (F.U / (G i).U)) := by
    intro i hi k hk l w
    have h3 := hCL (N₁ - i + 1) n S V K hn hK hV F (G i) hF (hG i hi)
      (hchain (N₁ - i) i (by omega)) b u₁ u₂ hb hu (hRF i hi) k (hh₀ ▸ hk) l w
    have h4 : (2 * K) ^ CL (N₁ - i + 1) * F.U ^ δ ≤ Lf := by
      rw [hLf, hL₀]
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K ?_) hFδ
      exact Finset.single_le_sum (f := CL) (fun N _ => hCL0 N)
        (Finset.mem_range.2 (by omega))
    have hUi : 0 < (G i).U := lt_of_lt_of_le one_pos (hU1 i hi)
    exact ⟨h3.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h4 hFU.le)),
      h3.2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right h4 (div_nonneg hFU.le hUi.le)))⟩
  -- two consecutive levels
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (2 * K) ^ C₂ := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := hQ ▸ Real.one_le_rpow h2K hC₂
  have hQ0 : 0 < Q := lt_of_lt_of_le one_pos hQ1
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = F.U ^ ((β + e + 1 / 2) / N₁) := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := hW ▸ Real.one_le_rpow hF.one_le (div_nonneg hC₂₀ (Nat.cast_nonneg _))
  have hlargeW : large = W ^ 2 * F.U := by
    have h3 : W ^ 2 = F.U ^ (2 * (β + e + 1 / 2) / N₁) := by
      rw [hW, ← Real.rpow_natCast, ← Real.rpow_mul hFU.le]
      congr 1
      push_cast
      ring
    rw [h3]
  have hstepData : ∀ i < N₁, StepData V F (G i) (G (i + 1)) χ₀ b u₁ u₂ ρ h₀
      ((G i).radius β e E K) ((G (i + 1)).radius β e E K) Q W Lf 𝔟.compare ∧
      (G i).radius β e E K ≤ Q * (G (i + 1)).radius β e E K := by
    intro i hi
    have hi0 : i ≤ N₁ := hi.le
    have hi1 : i + 1 ≤ N₁ := hi
    have hZ : 0 < (G i).U := lt_of_lt_of_le one_pos (hU1 i hi0)
    have hUle : (G i).U ≤ (G (i + 1)).U := (hstep i hi).1.le
    have h3 := htwo β E hβ hE n S V K hn hK hV (G (i + 1)) (G i) (hG _ hi1)
      ⟨G i, hG i hi0, (hstep i hi).1, rfl⟩
    have hrr : (G (i + 1)).radius β e E K ≤
          Q * ((G (i + 1)).U / (G i).U) ^ (β + e) * (G i).radius β e E K ∧
        (G i).radius β e E K ≤ Q * (G (i + 1)).radius β e E K := by
      exact radius_steps hK hQ (hR0 (i + 1) hi1) hZ hUle hβ0.le h3.1 h3.2.1
    have p3 : opNorm ((G (i + 1)).A⁻¹ * (G i).A) ≤ Q := hQ ▸ h3.2.2.1
    have p4 : opNorm ((G i).A⁻¹ * (G (i + 1)).A) ≤ Q * √((G (i + 1)).U / (G i).U) :=
      hQ ▸ h3.2.2.2.2.1
    refine ⟨?_, hrr.2⟩
    refine
      { R_pos := hR0 i hi0
        R'_pos := hR0 (i + 1) hi1
        one_le_Q := hQ1
        one_le_W := hW1
        Lf_nonneg := hLf0
        one_le_cb := h𝔟1
        posDef := (hLB i hi0).posDef
        posDef' := (hLB (i + 1) hi1).posDef
        skew := (hG i hi0).isMeanMatrix.skew
        U_pos := hZ
        U_le := hUle
        FU_pos := hFU
        radius_up := ?_
        radius_down := hrr.2
        op := p3
        op' := p4
        drift := hdrift n S V K hn hK hV (G (i + 1)) (G i) (hG _ hi1) (hG i hi0)
          (hstep i hi).1
        means := hG_means i hi0
        means' := hG_means (i + 1) hi1 }
    rw [hW]
    refine radius_up_of hQ0.le (hR0 i hi0).le ((one_le_div hZ).2 hUle) hFU.le hC₂₀ ?_ hrr.1
      (opNorm_nonneg _) p4
    exact (div_le_iff₀ hZ).2 (hstep i hi).2
  have hlarge0 : 0 ≤ large := hlargeW ▸ mul_nonneg (sq_nonneg _) hFU.le
  have hlargeU : F.U ≤ large := hlargeW ▸ le_mul_of_one_le_left hFU.le (one_le_pow₀ hW1)
  -- the powers of `2K`
  have hpow : ∀ (a : ℝ) (j : ℕ), ((2 * K) ^ a) ^ j = (2 * K) ^ (a * j) := fun a j => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le]
  have hDK : D ≤ (2 * K) ^ D := le_two_mul_rpow hK hD1
  have hAs : D * Q ^ m * (2 * K) ^ L₀ ≤ (2 * K) ^ (D + C₂ * (m : ℝ) + L₀) := by
    rw [hQ, hpow, Real.rpow_add h2K0, Real.rpow_add h2K0]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hDK (Real.rpow_nonneg h2K0.le _)) (Real.rpow_nonneg h2K0.le _)
  have hsigned : ∀ X : ℝ, D * Q ^ m * (Lf * X) = D * Q ^ m * (2 * K) ^ L₀ * (F.U ^ δ * X) := by
    intro X; rw [hLf]; ring
  have hab : D + C₂ * (m : ℝ) + L₀ ≤ C := by
    rw [hC, ha₀']; linarith only [hP1, hC₂N, hE0, hκ, hCF0]
  -- the signed terms
  have hterm : ∀ (i : Fin N₁) (ς : Bool), ∀ k ≤ h₀, ∀ (j : Fin k → Fin d),
      ∫⁻ x, ENNReal.ofReal
          (coordDeriv (Li i.castSucc) j ((X x).termPot (some (i, ς))) y ^ 2) ∂V.law ≤
        ENNReal.ofReal (D * Q ^ m * (Lf * (large * (G i).radius β e E K ^ 2))) ∧
      meanNormSq V (fun x => coordDeriv (Li i.castSucc) j
          (fun y' => ((G i).A⁻¹ * σ (some (i, ς)) x y' * (G i).A⁻¹) *ᵥ ν) y) ≤
        ENNReal.ofReal (D * Q ^ m * (Lf * (large / (G i).U * (G i).radius β e E K ^ 2))) := by
    intro i ς k hk j
    have hs := (hstepData i i.2).1
    rw [hD, hm, hlargeW]
    cases ς
    · exact signed_minus hpot hker hd2 hχ hfld hs hk j y ν hν
    · exact signed_plus hpot hker hd2 hχ hfld hs hh₀1 hk j y ν hν
  -- the term `I - P_1`
  have hA0 : ((G 0).L β e E K).PosDef := hLpos 0 (Nat.zero_le _)
  obtain ⟨B₀, hB₀⟩ : ∃ B : ℝ, B = (2 * K) ^ (E + 2 * κ) := ⟨_, rfl⟩
  have hB₀0 : 0 ≤ B₀ := hB₀ ▸ Real.rpow_nonneg h2K0.le _
  have hB0 : ∀ z, MeanPotential.meanKernel χ₀ ((G 0).L β e E K) z ≠ 0 →
      √(vecNormSq ((1 : Mat d)⁻¹ *ᵥ z)) ≤ B₀ := by
    refine sqrt_inv_le hχ hA0 ?_
    have hLB0 := hLB 0 (Nat.zero_le _)
    have hr := hR0 0 (Nat.zero_le _)
    rw [inv_one, one_mul, Level.L, LocalMin.opNorm_smul_eq, abs_of_pos hr]
    have hMpos := (hG 0 (Nat.zero_le _)).posDef_M.posSemidef
    have h3 := hLB0.radius_le (β := β) (e := e) (E := E) hd1 hK hκ
      (by rw [h1]; exact one_pos) hMpos (psdSqrt_mul_self hMpos) he0 he1
    rw [h1, Real.one_rpow, mul_one] at h3
    have h4 := hLB0.opNorm_le hK hκ (by rw [h1])
    rw [h1, Real.sqrt_one, mul_one] at h4
    refine (mul_le_mul h3 h4 (opNorm_nonneg _) (Real.rpow_nonneg h2K0.le _)).trans_eq ?_
    rw [hB₀, ← Real.rpow_add h2K0]
    congr 1
    ring
  obtain ⟨Mf, hMf⟩ : ∃ M : ℝ, M = (2 * K) ^ CF * F.U ^ δ * F.U := ⟨_, rfl⟩
  have hB2 : B₀ ^ 2 = (2 * K) ^ (2 * E + 4 * κ) := by
    rw [hB₀, hpow]
    congr 1
    push_cast
    ring
  have hfirst : B₀ ^ 2 * Mf = (2 * K) ^ (2 * E + 4 * κ + CF) * (F.U ^ δ * F.U) := by
    rw [hB2, hMf, Real.rpow_add h2K0 (2 * E + 4 * κ) CF]; ring
  have hpot0 : ∫⁻ x, ENNReal.ofReal ((X x).termPot none y ^ 2) ∂V.law ≤
      ENNReal.ofReal (B₀ ^ 2 * Mf) :=
    lintegral_sq_first_pot hpot hd2 hχ hfld hA0 hB₀0 hB0 (hMf ▸ hmom.1) y
  have ha1 : 2 * E + 4 * κ + CF ≤ C := by
    rw [hC, ha₀']; linarith only [hP1, hD1, hC₂m, hC₂N, hL₀0]
  have hσ0 : ∀ k ≤ 1, ∀ j : Fin k → Fin d,
      meanNormSq V (fun x => coordDeriv 1 j (fun y' => σ none x y' *ᵥ ν) y) ≤
        loss * ENNReal.ofReal F.U := by
    intro k hk j
    have h3 : meanNormSq V (fun x => coordDeriv 1 j (fun y' => σ none x y' *ᵥ ν) y) ≤
        ENNReal.ofReal ((2 * B₀) ^ 2 * Mf) :=
      lintegral_sq_first_skew hpot hd2 hχ hfld hA0 hB₀0 hB0 j (hMf ▸ hmom.2 k hk j) y ν hν
    have h4 : (2 * B₀) ^ 2 * Mf = 4 * (2 * K) ^ (2 * E + 4 * κ + CF) * (F.U ^ δ * F.U) := by
      rw [show (2 * B₀) ^ 2 * Mf = 4 * (B₀ ^ 2 * Mf) by ring, hfirst]; ring
    rw [h4] at h3
    refine h3.trans (ofReal_le_loss_mul hK hFU.le (a := D + (2 * E + 4 * κ + CF)) ?_ ?_
      hFU.le le_rfl)
    · rw [Real.rpow_add h2K0 D]
      exact mul_le_mul_of_nonneg_right (hD4.trans hDK) (Real.rpow_nonneg h2K0.le _)
    · rw [hC, ha₀']; linarith only [hP1, hC₂m, hC₂N, hL₀0]
  -- the sum of all the terms
  refine ⟨?_, ?_, hσ0, ?_⟩
  · intro i ς k hk j R
    have h3 := hterm i ς k (hh₀ ▸ hk) j
    have hZ : 0 < (G i).U := lt_of_lt_of_le one_pos (hU1 i i.2.le)
    constructor
    · rw [hsigned] at h3
      exact h3.1.trans (ofReal_le_loss_mul hK hFU.le hAs hab
        (mul_nonneg hlarge0 (sq_nonneg _)) le_rfl)
    · rw [hsigned, hsigned] at h3
      exact h3.2.trans (ofReal_le_loss_mul hK hFU.le hAs hab
        (mul_nonneg (div_nonneg hlarge0 hZ.le) (sq_nonneg _)) le_rfl)
  · rw [hfirst] at hpot0
    exact hpot0.trans (ofReal_le_loss_mul hK hFU.le le_rfl ha1 hFU.le le_rfl)
  · obtain ⟨RW, hRW⟩ : ∃ R : ℝ, R = (G N₁).radius β e E K := ⟨_, rfl⟩
    have hRW1 : 1 ≤ RW := hRW ▸ hR1 N₁ le_rfl
    have hRle : ∀ i ≤ N₁, (G i).radius β e E K ≤ Q ^ N₁ * RW := by
      rw [hRW]
      exact le_pow_mul_last (R := fun i => (G i).radius β e E K) hQ1 (hR0 N₁ le_rfl).le
        fun i hi => (hstepData i hi).2
    have hW0 : 0 ≤ large * RW ^ 2 := mul_nonneg hlarge0 (sq_nonneg _)
    have hW1' : F.U ≤ large * RW ^ 2 :=
      hlargeU.trans (le_mul_of_one_le_right hlarge0 (one_le_pow₀ hRW1))
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (2 * K) ^ a₀ * (F.U ^ δ * (large * RW ^ 2)) := ⟨_, rfl⟩
    have hsmall : ∀ o : Option (Fin N₁ × Bool),
        ∫⁻ x, ENNReal.ofReal ((X x).termPot o y ^ 2) ∂V.law ≤ ENNReal.ofReal Z := by
      rintro (_ | ⟨i, ς⟩)
      · refine hpot0.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [hfirst, hZ]
        refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K ?_)
          (mul_le_mul_of_nonneg_left hW1' hFδ) (mul_nonneg hFδ hFU.le)
          (Real.rpow_nonneg h2K0.le _)
        rw [ha₀']; linarith only [hD1, hC₂m, hC₂N, hL₀0]
      · have h3 := (hterm i ς 0 (Nat.zero_le _) (fun i => i.elim0)).1
        simp only [coordDeriv_zero] at h3
        refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
        have hr := hR0 i i.2.le
        have h5 : (G i).radius β e E K ^ 2 ≤ (2 * K) ^ (C₂ * ((2 * N₁ : ℕ) : ℝ)) * RW ^ 2 := by
          have h6 := pow_le_pow_left₀ hr.le (hRle i i.2.le) 2
          rwa [mul_pow, ← pow_mul, hQ, hpow, mul_comm N₁ 2] at h6
        have h7 : D * Q ^ m * (2 * K) ^ L₀ * (2 * K) ^ (C₂ * ((2 * N₁ : ℕ) : ℝ)) ≤
            (2 * K) ^ a₀ := by
          refine (mul_le_mul_of_nonneg_right hAs (Real.rpow_nonneg h2K0.le _)).trans ?_
          rw [← Real.rpow_add h2K0]
          refine Real.rpow_le_rpow_of_exponent_le h2K ?_
          rw [ha₀']; linarith only [hE0, hκ, hCF0]
        have h8 : 0 ≤ D * Q ^ m * (2 * K) ^ L₀ :=
          mul_nonneg (mul_nonneg (zero_le_one.trans hD1) (pow_nonneg hQ0.le _))
            (Real.rpow_nonneg h2K0.le _)
        rw [hsigned, hZ]
        calc D * Q ^ m * (2 * K) ^ L₀ * (F.U ^ δ * (large * (G i).radius β e E K ^ 2))
            ≤ D * Q ^ m * (2 * K) ^ L₀ * (F.U ^ δ * (large *
                ((2 * K) ^ (C₂ * ((2 * N₁ : ℕ) : ℝ)) * RW ^ 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h5 hlarge0) hFδ) h8
          _ = D * Q ^ m * (2 * K) ^ L₀ * (2 * K) ^ (C₂ * ((2 * N₁ : ℕ) : ℝ)) *
                (F.U ^ δ * (large * RW ^ 2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h7 (mul_nonneg hFδ hW0)
    have hsum := lintegral_sq_sub_kernelMean_le hpot hd2 hχ (V := V) (F := F) (ρ := ρ) (b := b)
      (u₁ := u₁) (u₂ := u₂) Li (fun i => hLpos i (Nat.lt_succ_iff.1 i.2)) K' hfld y (Z := Z)
      hsmall
    refine le_trans hsum ?_
    rw [← hP, hZ, ← hRW, ← mul_assoc]
    refine ofReal_le_loss_mul hK hFU.le (a := P + a₀) ?_ hC.ge hW0 le_rfl
    rw [Real.rpow_add h2K0]
    exact mul_le_mul_of_nonneg_right (le_two_mul_rpow hK hP1) (Real.rpow_nonneg h2K0.le _)

end HDHC
