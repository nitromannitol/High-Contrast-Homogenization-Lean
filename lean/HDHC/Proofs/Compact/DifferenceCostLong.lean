module

public import HDHC.Proofs.Compact.DifferenceCost.Means
public import HDHC.Proofs.Compact.DifferenceCost.Signed
public import HDHC.Proofs.Exterior.TrialParts
public import HDHC.Statements.Compact.DifferenceCostLong

/-!
# Cost of a difference of means, second list (C20b)

Target: `DifferenceCostLong.Stmt`. The proof is that of the signed terms of C20a with `Z = Z' = W`
and the radii `r`, `2r`; the drift difference vanishes. It uses `LevelDecay`, `FieldRegularity`,
`FieldBounds`, `KernelDerivative` and `MeanPotential`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

open HDHC.DiffCost

/-- C20b from `LevelDecay`, `FieldRegularity`, `FieldBounds`, `KernelDerivative` and
`MeanPotential`. -/
theorem DifferenceCostLong.proof_of (hdec : LevelDecay.Stmt) (hreg : FieldRegularity.Stmt)
    (hfb : FieldBounds.Stmt) (hker : KernelDerivative.Stmt) (hpot : MeanPotential.Stmt) :
    DifferenceCostLong.Stmt := by
  intro d 𝔟 m₀ c hd hc ρ χ₀ hρ hχ
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  obtain ⟨h₀, hh₀⟩ : ∃ h : ℕ, h = m₀ + d + 2 := ⟨_, rfl⟩
  have hh₀1 : 1 ≤ h₀ := by omega
  have hsupp : HasCompactSupport χ₀ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Vec d) 1) fun u hu => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_one_of_vecNormSq_lt
      (InBall.of_isBump hχ u (Function.mem_support.1 hu))
  obtain ⟨Λ, hΛ1, hΛ⟩ := (hker d χ₀ hd1 hχ.contDiff hsupp hχ.support).2 h₀ h₀
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ1
  have hfacts := exists_fieldFacts hdec hfb hreg d 𝔟 c hd hc ρ hρ
  have hD1 : 1 ≤ signedConst d h₀ 1 := by
    have h1 : (1 : ℝ) ≤ ((d : ℝ) ^ h₀) ^ 2 :=
      one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hd1))
    rw [signedConst]
    linarith only [h1]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = signedConst d h₀ 1 * 2 ^ (4 * h₀ + 2) * Λ ^ 2 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by
    rw [hC]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hD1 (one_le_pow₀ one_le_two)) (one_le_pow₀ hΛ1)
  refine ⟨C, zero_le_one.trans hC1, ?_⟩
  intro n S _ _ V K hn hK hV F W hF hW _ b u₁ u₂ hb hu θ r D hr _ hD hmeans
  have := hV.isProbabilityMeasure
  intro L K' X y ν ς hν k hk j T
  have hFU : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
  have hWU : 0 < W.U := lt_of_lt_of_le one_pos hW.one_le
  have hfld := hfacts n S V K hn hK hV F hF b u₁ u₂ hb hu
  have hA : W.A.PosDef := hW.posDef_A
  have hAu : IsUnit W.A.det := isUnit_iff_ne_zero.2 hA.det_pos.ne'
  have hone : opNorm (W.A⁻¹ * W.A) ≤ 1 := by
    rw [Matrix.nonsing_inv_mul _ hAu]
    exact opNorm_le_of_sq zero_le_one fun a => by rw [one_mulVec, one_pow, one_mul]
  obtain ⟨Lf, hLf⟩ : ∃ Lf : ℝ, Lf = Λ ^ 2 * D ^ 2 / r ^ 2 := ⟨_, rfl⟩
  have hLf0 : 0 ≤ Lf := by rw [hLf]; positivity
  -- the means of the derivative kernels
  have hG : ∀ r' ∈ ({r, 2 * r} : Set ℝ), ∀ k ≤ h₀, ∀ (l : Fin k → Fin d) (w : Vec d),
      ∫⁻ x, ENNReal.ofReal (vecNormSq (W.A *ᵥ kernelMean (coordDeriv 1 l χ₀) (r' • W.A)
          (minGrad b u₁ u₂ x) w)) ∂V.law ≤ ENNReal.ofReal (Lf * F.U) ∧
      ∫⁻ x, ENNReal.ofReal (vecNormSq (W.A⁻¹ *ᵥ kernelMean (coordDeriv 1 l χ₀) (r' • W.A)
          (fun z => minFlux F ρ b u₁ u₂ x z - W.Km *ᵥ minGrad b u₁ u₂ x z) w)) ∂V.law ≤
        ENNReal.ofReal (Lf * (F.U / W.U)) := by
    intro r' hr' k hk l w
    obtain ⟨χ, hχdef⟩ : ∃ χ : Vec d → ℝ, χ = fun x => Λ⁻¹ * coordDeriv 1 l χ₀ x := ⟨_, rfl⟩
    have hχk : IsKernel (m₀ + d + 2) χ := hh₀ ▸ hχdef ▸ hΛ k hk l
    have h := hmeans r' hr' χ hχk w
    have hr2 : 0 < r ^ 2 := pow_pos hr 2
    have key : ∀ (g : Sample d S → Vec d → Vec d) (M : Mat d) (R : ℝ), 0 ≤ R →
        ENNReal.ofReal (r ^ 2) * meanNormSq V (fun x => M *ᵥ kernelMean χ (r' • W.A) (g x) w) ≤
          ENNReal.ofReal (R * D ^ 2) →
        meanNormSq V (fun x => M *ᵥ kernelMean (coordDeriv 1 l χ₀) (r' • W.A) (g x) w) ≤
          ENNReal.ofReal (Lf * R) := by
      intro g M R hR h
      have e : ∀ x, M *ᵥ kernelMean (coordDeriv 1 l χ₀) (r' • W.A) (g x) w =
          Λ • (M *ᵥ kernelMean χ (r' • W.A) (g x) w) := fun x => by
        rw [kernelMean_scale (coordDeriv 1 l χ₀) hΛ0.ne', ← hχdef, mulVec_smul]
      rw [meanNormSq_le_of_smul V Λ e]
      have h1 : meanNormSq V (fun x => M *ᵥ kernelMean χ (r' • W.A) (g x) w) ≤
          ENNReal.ofReal (R * D ^ 2 / r ^ 2) := by
        rw [ENNReal.ofReal_div_of_pos hr2, ENNReal.le_div_iff_mul_le
          (Or.inl (ENNReal.ofReal_pos.2 hr2).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact h
      refine (mul_le_mul_right h1 _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), hLf]
      congr 1
      ring
    refine ⟨key _ _ F.U hFU.le h.1, key _ _ (F.U / W.U) (div_nonneg hFU.le hWU.le) h.2⟩
  have hstep : StepData V F W W χ₀ b u₁ u₂ ρ h₀ r (2 * r) 2 1 Lf 1 :=
    { R_pos := hr
      R'_pos := by positivity
      one_le_Q := one_le_two
      one_le_W := le_rfl
      Lf_nonneg := hLf0
      one_le_cb := le_rfl
      posDef := hA
      posDef' := hA
      skew := hW.isMeanMatrix.skew
      U_pos := hWU
      U_le := le_rfl
      FU_pos := hFU
      radius_up := by
        refine (mul_le_mul_of_nonneg_left hone (by positivity)).trans ?_
        linarith only [hr]
      radius_down := by linarith only [hr]
      op := hone.trans one_le_two
      op' := by
        rw [div_self hWU.ne', Real.sqrt_one, mul_one]
        exact hone.trans one_le_two
      drift := fun g => by
        have h0 : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
        rw [sub_self, zero_mulVec, mulVec_zero, h0, one_mul]
        exact div_nonneg (vecNormSq_nonneg _) hWU.le
      means := hG r (Set.mem_insert _ _)
      means' := hG (2 * r) (Set.mem_insert_of_mem _ rfl) }
  have hbound : ∀ X : ℝ, 0 ≤ X → signedConst d h₀ 1 * 2 ^ (4 * h₀ + 2) *
      (Lf * (X * r ^ 2)) ≤ (2 * K) ^ C * (X * D ^ 2) := by
    intro X hX
    have e : signedConst d h₀ 1 * 2 ^ (4 * h₀ + 2) * (Lf * (X * r ^ 2)) = C * (X * D ^ 2) := by
      rw [hC, hLf]
      have := hr.ne'
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_two_mul_rpow hK hC1) (mul_nonneg hX (sq_nonneg _))
  have hres : ∫⁻ x, ENNReal.ofReal
          (coordDeriv (r • W.A) j ((X x).termPot (some (0, ς))) y ^ 2) ∂V.law ≤
        ENNReal.ofReal (signedConst d h₀ 1 * 2 ^ (4 * h₀ + 2) *
          (Lf * (1 ^ 2 * F.U * r ^ 2))) ∧
      meanNormSq V (fun x => coordDeriv (r • W.A) j (fun y' => (W.A⁻¹ *
          skewPotential χ₀ T.outer (driftField χ₀ T.inner T.skew (X x).F (X x).J) y' *
          W.A⁻¹) *ᵥ ν) y) ≤
        ENNReal.ofReal (signedConst d h₀ 1 * 2 ^ (4 * h₀ + 2) *
          (Lf * (1 ^ 2 * F.U / W.U * r ^ 2))) := by
    cases ς
    · exact signed_minus hpot hker hd2 hχ hfld hstep (hh₀ ▸ hk) j y ν hν
    · exact signed_plus hpot hker hd2 hχ hfld hstep hh₀1 (hh₀ ▸ hk) j y ν hν
  rw [one_pow, one_mul] at hres
  exact ⟨hres.1.trans (ENNReal.ofReal_le_ofReal (hbound _ hFU.le)),
    hres.2.trans (ENNReal.ofReal_le_ofReal (hbound _ (div_nonneg hFU.le hWU.le)))⟩

end HDHC
