module

public import HDHC.Proofs.Compact.DifferenceCost.Core
public import HDHC.Proofs.Compact.DifferenceCost.Fields
public import HDHC.Proofs.Compact.PreliminaryMoments.Coordinates

/-!
# The signed terms of the two-sided list

Helpers of `DifferenceCost.Stmt` (C20a, the terms `i`, `ς`): the two differences of means between
the consecutive levels `Z` and `Z'`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.DiffCost

open HDHC.MeanPotential (meanKernel)

variable {d n : ℕ}

/-- A point where the kernel of `P_L` does not vanish is `L w` with `|w| < 1`. -/
theorem exists_eq_mulVec_of_meanKernel {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d}
    (hL : L.PosDef) {z : Vec d} (hz : meanKernel χ L z ≠ 0) :
    ∃ w : Vec d, √(vecNormSq w) ≤ 1 ∧ L *ᵥ w = z := by
  have hu : IsUnit L.det := isUnit_iff_ne_zero.2 hL.det_pos.ne'
  have h1 := InBall.of_isBump hχ _ (right_ne_zero_of_mul hz)
  refine ⟨L⁻¹ *ᵥ z, ?_, ?_⟩
  · rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1.le
  · rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]

/-- `|A⁻¹ z| ≤ ‖A⁻¹ L‖` on the support of the kernel of `P_L`. -/
theorem sqrt_inv_le {χ : Vec d → ℝ} (hχ : IsBump χ) {L A : Mat d} (hL : L.PosDef) {t : ℝ}
    (ht : opNorm (A⁻¹ * L) ≤ t) :
    ∀ z, meanKernel χ L z ≠ 0 → √(vecNormSq (A⁻¹ *ᵥ z)) ≤ t := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := exists_eq_mulVec_of_meanKernel hχ hL hz
  rw [mulVec_mulVec]
  refine (LocalMin.sqrt_vecNormSq_mulVec_le _ _).trans ?_
  have h0 : 0 ≤ opNorm (A⁻¹ * L) := opNorm_nonneg _
  exact (mul_le_of_le_one_right h0 hw).trans ht

/-- The entries of `(s A)⁻¹ (t B)` for `s, t > 0`. -/
theorem abs_smul_inv_mul_le {A B : Mat d} {s t q m : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hA : IsUnit A.det) (hq : t / s ≤ q) (hm : opNorm (A⁻¹ * B) ≤ m) (i j : Fin d) :
    |((s • A)⁻¹ * (t • B)) i j| ≤ q * m := by
  have e : (s • A)⁻¹ * (t • B) = (t / s) • (A⁻¹ * B) := by
    have h1 : (s • A)⁻¹ = s⁻¹ • A⁻¹ := by
      refine inv_eq_right_inv ?_
      rw [smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
        Matrix.mul_nonsing_inv _ hA]
    rw [h1, smul_mul, Matrix.mul_smul, smul_smul, inv_mul_eq_div]
  rw [e, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (div_nonneg ht hs.le)]
  have h0 : 0 ≤ t / s := div_nonneg ht hs.le
  exact mul_le_mul hq ((LocalMin.abs_entry_le_opNorm _ i j).trans hm) (abs_nonneg _)
    (h0.trans hq)

private theorem vecNormSq_add_le (a b : Vec d) :
    vecNormSq (a + b) ≤ 2 * vecNormSq a + 2 * vecNormSq b := by
  simp only [vecNormSq, vecDot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (a i - b i)]

/-- The data of two consecutive levels `Z`, `Z'` with the radii `R`, `R'`. -/
structure StepData {S : Type} [MeasurableSpace S] (V : CellEnv d S) (F Z Z' : Level d n S)
    (χ : Vec d → ℝ) (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (ρ : Vec d → ℝ)
    (h₀ : ℕ) (R R' Q W Lf cb : ℝ) : Prop where
  R_pos : 0 < R
  R'_pos : 0 < R'
  one_le_Q : 1 ≤ Q
  one_le_W : 1 ≤ W
  Lf_nonneg : 0 ≤ Lf
  one_le_cb : 1 ≤ cb
  posDef : Z.A.PosDef
  posDef' : Z'.A.PosDef
  skew : IsSkewMat Z.Km
  U_pos : 0 < Z.U
  U_le : Z.U ≤ Z'.U
  FU_pos : 0 < F.U
  radius_up : R' * opNorm (Z.A⁻¹ * Z'.A) ≤ Q ^ 2 * W * R
  radius_down : R ≤ Q * R'
  op : opNorm (Z'.A⁻¹ * Z.A) ≤ Q
  op' : opNorm (Z.A⁻¹ * Z'.A) ≤ Q * √(Z'.U / Z.U)
  drift : ∀ g : Vec d, vecNormSq (Z.A⁻¹ *ᵥ ((Z'.Km - Z.Km) *ᵥ g)) ≤
    cb * vecNormSq (Z'.A *ᵥ g) / Z.U
  means : ∀ k ≤ h₀, ∀ (l : Fin k → Fin d) (w : Vec d),
    ∫⁻ x, ENNReal.ofReal (vecNormSq (Z.A *ᵥ kernelMean (coordDeriv 1 l χ) (R • Z.A)
        (minGrad b u₁ u₂ x) w)) ∂V.law ≤ ENNReal.ofReal (Lf * F.U) ∧
    ∫⁻ x, ENNReal.ofReal (vecNormSq (Z.A⁻¹ *ᵥ kernelMean (coordDeriv 1 l χ) (R • Z.A)
        (fun z => minFlux F ρ b u₁ u₂ x z - Z.Km *ᵥ minGrad b u₁ u₂ x z) w)) ∂V.law ≤
      ENNReal.ofReal (Lf * (F.U / Z.U))
  means' : ∀ k ≤ h₀, ∀ (l : Fin k → Fin d) (w : Vec d),
    ∫⁻ x, ENNReal.ofReal (vecNormSq (Z'.A *ᵥ kernelMean (coordDeriv 1 l χ) (R' • Z'.A)
        (minGrad b u₁ u₂ x) w)) ∂V.law ≤ ENNReal.ofReal (Lf * F.U) ∧
    ∫⁻ x, ENNReal.ofReal (vecNormSq (Z'.A⁻¹ *ᵥ kernelMean (coordDeriv 1 l χ) (R' • Z'.A)
        (fun z => minFlux F ρ b u₁ u₂ x z - Z'.Km *ᵥ minGrad b u₁ u₂ x z) w)) ∂V.law ≤
      ENNReal.ofReal (Lf * (F.U / Z'.U))

/-- The constant of the signed terms. -/
def signedConst (d h₀ : ℕ) (cb : ℝ) : ℝ := 16 * ((d : ℝ) ^ h₀) ^ 2 * (1 + cb)

section

variable {S : Type} [MeasurableSpace S] {V : CellEnv d S} {F Z Z' : Level d n S}
  {χ : Vec d → ℝ} {b : BlockVec d} {u₁ u₂ : Sample d S → Contact d n → ℝ} {ρ : Vec d → ℝ}
  {h₀ : ℕ} {R R' Q W Lf cb : ℝ}

/-- The sign `+`: the inner mean is at the lower level `Z`. -/
theorem signed_plus (hpot : MeanPotential.Stmt) (hker : KernelDerivative.Stmt) (hd : 2 ≤ d)
    (hχ : IsBump χ) [IsProbabilityMeasure V.law] (hfld : FieldFacts V F ρ b u₁ u₂)
    (h : StepData V F Z Z' χ b u₁ u₂ ρ h₀ R R' Q W Lf cb) (hh₀ : 1 ≤ h₀)
    {k : ℕ} (hk : k ≤ h₀) (j : Fin k → Fin d) (y ν : Vec d) (hν : vecNormSq ν = 1) :
    ∫⁻ x, ENNReal.ofReal ((coordDeriv (R • Z.A) j (meanDiff χ (some (R • Z.A)) (R' • Z'.A)
        (potential b.1 (u₁ x + u₂ x))) y) ^ 2) ∂V.law ≤
      ENNReal.ofReal (signedConst d h₀ cb * Q ^ (4 * h₀ + 2) *
        (Lf * (W ^ 2 * F.U * R ^ 2))) ∧
    ∫⁻ x, ENNReal.ofReal (vecNormSq (coordDeriv (R • Z.A) j (fun y' =>
        (Z.A⁻¹ * skewPotential χ (R' • Z'.A) (driftField χ (some (R • Z.A)) Z.Km
          (vecGrad (potential b.1 (u₁ x + u₂ x))) (minFlux F ρ b u₁ u₂ x)) y' * Z.A⁻¹) *ᵥ ν)
        y)) ∂V.law ≤
      ENNReal.ofReal (signedConst d h₀ cb * Q ^ (4 * h₀ + 2) *
        (Lf * (W ^ 2 * F.U / Z.U * R ^ 2))) := by
  have hr := h.R_pos
  have hr' := h.R'_pos
  have hQ1 := h.one_le_Q
  have hQ0 : 0 < Q := lt_of_lt_of_le one_pos hQ1
  have hW0 : 0 ≤ W := zero_le_one.trans h.one_le_W
  have hLf := h.Lf_nonneg
  have hcb := h.one_le_cb
  have hFU := h.FU_pos
  have hZ := h.U_pos
  have hFm : Measurable (Function.uncurry
      fun x => vecGrad (potential b.1 (u₁ x + u₂ x))) := hfld.measurable_grad
  have hLZ : (R • Z.A).PosDef := h.posDef.smul hr
  have hLZ' : (R' • Z'.A).PosDef := h.posDef'.smul hr'
  have hm : ∀ a a' : Fin d, |((R • Z.A)⁻¹ * (R • Z.A)) a a'| ≤ 1 := by
    intro a a'
    have h3 : (R • Z.A)⁻¹ * (R • Z.A) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hLZ.det_pos.ne')
    rw [h3, Matrix.one_apply]
    split <;> simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Q ^ 2 * W * R := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]; exact mul_nonneg (mul_nonneg (sq_nonneg _) hW0) hr.le
  have hBb : ∀ z, meanKernel χ (R' • Z'.A) z ≠ 0 → √(vecNormSq (Z.A⁻¹ *ᵥ z)) ≤ B := by
    refine sqrt_inv_le hχ hLZ' ?_
    rw [Matrix.mul_smul, LocalMin.opNorm_smul_eq, abs_of_pos hr', hB]
    exact h.radius_up
  have hpot' := lintegral_sq_coordDeriv_meanDiff_le hpot hker hd hχ (Q := V.law)
    (Φ := fun x => potential b.1 (u₁ x + u₂ x)) hfld.lipschitz hFm
    (Li := R • Z.A) (Lo := R' • Z'.A) (A := Z.A) (M := R • Z.A) hLZ hLZ' h.posDef
    (B := B) (m := 1) hB0 hBb hm j y (N := ENNReal.ofReal (Lf * F.U))
    (fun l w => (h.means k hk l w).1)
  have hσ' := meanNormSq_coordDeriv_skew_le hpot hker hd hχ (Q := V.law)
    (Φ := fun x => potential b.1 (u₁ x + u₂ x)) hfld.lipschitz hFm
    (Li := R • Z.A) (Lo := R' • Z'.A) (A := Z.A) (M := R • Z.A) hLZ hLZ' h.posDef
    (B := B) (m := 1) hB0 hBb hm j y (J := fun x => minFlux F ρ b u₁ u₂ x) hfld.smooth
    hfld.measurable_flux hfld.divFree (K' := Z.Km) h.skew ν hν
    (N := ENNReal.ofReal (Lf * (F.U / Z.U))) (fun l w => (h.means k hk l w).2)
  have hdk : (d : ℝ) ^ k ≤ (d : ℝ) ^ h₀ :=
    pow_le_pow_right₀ (by exact_mod_cast le_trans one_le_two hd) hk
  have hnum : (2 * Q ^ 2 * (d : ℝ) ^ k) ^ 2 ≤ signedConst d h₀ cb * Q ^ (4 * h₀ + 2) := by
    have h5 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * Q ^ 2 * (d : ℝ) ^ k)
      (mul_le_mul_of_nonneg_left hdk (by positivity : (0 : ℝ) ≤ 2 * Q ^ 2)) 2
    refine h5.trans ?_
    have h6 : (2 * Q ^ 2 * (d : ℝ) ^ h₀) ^ 2 = 4 * ((d : ℝ) ^ h₀) ^ 2 * Q ^ 4 := by ring
    rw [h6]
    refine mul_le_mul ?_ (pow_le_pow_right₀ hQ1 (by omega)) (by positivity) ?_
    · have h8 : (0 : ℝ) ≤ ((d : ℝ) ^ h₀) ^ 2 := sq_nonneg _
      rw [signedConst]
      nlinarith only [h8, mul_nonneg h8 (zero_le_one.trans hcb)]
    · exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
  have hnum' : (Q ^ 2 * (d : ℝ) ^ k) ^ 2 ≤ signedConst d h₀ cb * Q ^ (4 * h₀ + 2) := by
    refine le_trans ?_ hnum
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) one_le_two)
      (by positivity)
  constructor
  · refine hpot'.trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (B * ((d : ℝ) * 1) ^ k) ^ 2 * (Lf * F.U) =
        (Q ^ 2 * (d : ℝ) ^ k) ^ 2 * (Lf * (W ^ 2 * F.U * R ^ 2)) := by
      rw [hB]; ring
    rw [h3]
    exact mul_le_mul_of_nonneg_right hnum'
      (mul_nonneg hLf (mul_nonneg (mul_nonneg (sq_nonneg _) hFU.le) (sq_nonneg _)))
  · refine hσ'.trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (2 * B * ((d : ℝ) * 1) ^ k) ^ 2 * (Lf * (F.U / Z.U)) =
        (2 * Q ^ 2 * (d : ℝ) ^ k) ^ 2 * (Lf * (W ^ 2 * F.U / Z.U * R ^ 2)) := by
      rw [hB]; ring
    rw [h3]
    exact mul_le_mul_of_nonneg_right hnum (mul_nonneg hLf (mul_nonneg
      (div_nonneg (mul_nonneg (sq_nonneg _) hFU.le) hZ.le) (sq_nonneg _)))

/-- `E |A⁻¹ P_{L'} (J - K_Z F)|² ≲ U / Z`: the drift of the upper level is the lower one plus
`(K_{Z'} - K_Z)`. -/
theorem lintegral_drift_le (hχ : IsBump χ) (hfld : FieldFacts V F ρ b u₁ u₂)
    (h : StepData V F Z Z' χ b u₁ u₂ ρ h₀ R R' Q W Lf cb)
    {k : ℕ} (hk : k ≤ h₀) (l : Fin k → Fin d) (w : Vec d) :
    ∫⁻ x, ENNReal.ofReal (vecNormSq (Z.A⁻¹ *ᵥ kernelMean (coordDeriv 1 l χ) (R' • Z'.A)
        (fun v => minFlux F ρ b u₁ u₂ x v - Z.Km *ᵥ
          vecGrad (potential b.1 (u₁ x + u₂ x)) v) w)) ∂V.law ≤
      ENNReal.ofReal ((2 * Q ^ 2 + 2 * cb) * (Lf * (F.U / Z.U))) := by
  have hr' := h.R'_pos
  have hQ1 := h.one_le_Q
  have hQ0 : 0 < Q := lt_of_lt_of_le one_pos hQ1
  have hLf := h.Lf_nonneg
  have hcb := h.one_le_cb
  have hFU := h.FU_pos
  have hZ := h.U_pos
  have hZ' : 0 < Z'.U := lt_of_lt_of_le hZ h.U_le
  have hgrad : ∀ x, vecGrad (potential b.1 (u₁ x + u₂ x)) = minGrad b u₁ u₂ x := fun _ => rfl
  have hAu' : IsUnit Z'.A.det := isUnit_iff_ne_zero.2 h.posDef'.det_pos.ne'
  have hLZ' : (R' • Z'.A).PosDef := h.posDef'.smul hr'
  obtain ⟨L', hL'⟩ : ∃ L' : Mat d, L' = R' • Z'.A := ⟨_, rfl⟩
  have hu' : IsUnit L'.det := isUnit_iff_ne_zero.2 (hL' ▸ hLZ').det_pos.ne'
  rw [← hL']
  have hm' := h.means' k hk l w
  rw [← hL'] at hm'
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Vec d → ℝ, ψ = coordDeriv 1 l χ := ⟨_, rfl⟩
  have hψc : Continuous ψ := hψ ▸ (contDiff_derivKernel hχ l).continuous
  have hψb : InBall ψ := hψ ▸ inBall_derivKernel hχ l
  rw [← hψ] at hm' ⊢
  obtain ⟨T1, hT1⟩ : ∃ T1 : Sample d S → Vec d, T1 = fun x => Z'.A⁻¹ *ᵥ kernelMean ψ L'
      (fun z => minFlux F ρ b u₁ u₂ x z - Z'.Km *ᵥ minGrad b u₁ u₂ x z) w := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T2 : Sample d S → Vec d, T2 = fun x => Z'.A *ᵥ kernelMean ψ L'
      (minGrad b u₁ u₂ x) w := ⟨_, rfl⟩
  have hpt : ∀ x, vecNormSq (Z.A⁻¹ *ᵥ kernelMean ψ L'
        (fun v => minFlux F ρ b u₁ u₂ x v - Z.Km *ᵥ
          vecGrad (potential b.1 (u₁ x + u₂ x)) v) w) ≤
      2 * (Q ^ 2 * (Z'.U / Z.U)) * vecNormSq (T1 x) + 2 * (cb / Z.U) * vecNormSq (T2 x) := by
    intro x
    have hFx : LocallyIntegrable (minGrad b u₁ u₂ x) :=
      MeanPotential.locallyIntegrable_vecGrad (hfld.lipschitz x)
    have hJx : LocallyIntegrable (minFlux F ρ b u₁ u₂ x) :=
      (hfld.smooth x).continuous.locallyIntegrable
    rw [hgrad]
    obtain ⟨PF, hPF⟩ : ∃ v : Vec d, v = kernelMean ψ L' (minGrad b u₁ u₂ x) w := ⟨_, rfl⟩
    obtain ⟨PJ, hPJ⟩ : ∃ v : Vec d, v = kernelMean ψ L' (minFlux F ρ b u₁ u₂ x) w := ⟨_, rfl⟩
    obtain ⟨v1, hv1⟩ : ∃ v : Vec d, v = PJ - Z'.Km *ᵥ PF := ⟨_, rfl⟩
    have e1 : kernelMean ψ L' (fun v => minFlux F ρ b u₁ u₂ x v -
        Z.Km *ᵥ minGrad b u₁ u₂ x v) w = v1 + (Z'.Km - Z.Km) *ᵥ PF := by
      rw [kernelMean_sub_mulVec hψc hψb hu' hFx hJx, ← hPF, ← hPJ, hv1, sub_mulVec]
      abel
    have e2 : T1 x = Z'.A⁻¹ *ᵥ v1 := by
      simp only [hT1]
      rw [kernelMean_sub_mulVec hψc hψb hu' hFx hJx, ← hPF, ← hPJ, hv1]
    have e3 : Z.A⁻¹ *ᵥ v1 = (Z.A⁻¹ * Z'.A) *ᵥ (T1 x) := by
      rw [e2, mulVec_mulVec, mul_assoc,
        Matrix.mul_nonsing_inv _ hAu', mul_one]
    have h3 : vecNormSq (Z.A⁻¹ *ᵥ v1) ≤ Q ^ 2 * (Z'.U / Z.U) * vecNormSq (T1 x) := by
      rw [e3]
      have h4 := (LocalMin.sqrt_vecNormSq_mulVec_le (Z.A⁻¹ * Z'.A)
        (T1 x)).trans (mul_le_mul_of_nonneg_right h.op' (Real.sqrt_nonneg _))
      have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
      rwa [Real.sq_sqrt (vecNormSq_nonneg _), mul_pow, mul_pow,
        Real.sq_sqrt (div_nonneg hZ'.le hZ.le), Real.sq_sqrt (vecNormSq_nonneg _)] at h5
    have h6 := h.drift PF
    have h7 : cb * vecNormSq (Z'.A *ᵥ PF) / Z.U = cb / Z.U * vecNormSq (T2 x) := by
      simp only [hT2, ← hPF]
      ring
    rw [h7] at h6
    rw [e1, mulVec_add]
    refine (vecNormSq_add_le _ _).trans ?_
    linarith only [h3, h6]
  have hm1 : Measurable fun x => ENNReal.ofReal (vecNormSq (T1 x)) := by
    have h3 : Measurable (Function.uncurry fun x z =>
        minFlux F ρ b u₁ u₂ x z - Z'.Km *ᵥ minGrad b u₁ u₂ x z) := by
      have h4 : Continuous fun v : Vec d => Z'.Km *ᵥ v :=
        (LinearMap.toContinuousLinearMap (mulVecLin Z'.Km)).continuous
      exact hfld.measurable_flux.sub (h4.measurable.comp hfld.measurable_grad)
    have h5 := (measurable_kernelMean_uncurry hψc L' h3).comp
      (measurable_id.prodMk measurable_const : Measurable fun x : Sample d S => (x, w))
    have h6 : Continuous fun v : Vec d => vecNormSq (Z'.A⁻¹ *ᵥ v) := by
      have h7 : Continuous fun v : Vec d => Z'.A⁻¹ *ᵥ v :=
        (LinearMap.toContinuousLinearMap (mulVecLin Z'.A⁻¹)).continuous
      unfold vecNormSq vecDot
      fun_prop
    rw [hT1]
    exact (h6.measurable.comp h5).ennreal_ofReal
  have ha : 0 ≤ 2 * (Q ^ 2 * (Z'.U / Z.U)) :=
    mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) (div_nonneg hZ'.le hZ.le))
  have hb' : 0 ≤ 2 * (cb / Z.U) := mul_nonneg zero_le_two (div_nonneg (by linarith) hZ.le)
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)).trans ?_
  have e4 : ∀ x, ENNReal.ofReal
      (2 * (Q ^ 2 * (Z'.U / Z.U)) * vecNormSq (T1 x) + 2 * (cb / Z.U) * vecNormSq (T2 x)) =
      ENNReal.ofReal (2 * (Q ^ 2 * (Z'.U / Z.U))) * ENNReal.ofReal (vecNormSq (T1 x)) +
        ENNReal.ofReal (2 * (cb / Z.U)) * ENNReal.ofReal (vecNormSq (T2 x)) := fun x => by
    rw [ENNReal.ofReal_add (mul_nonneg ha (vecNormSq_nonneg _))
      (mul_nonneg hb' (vecNormSq_nonneg _)), ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb']
  rw [lintegral_congr e4, lintegral_add_left (hm1.const_mul _),
    lintegral_const_mul _ hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h8 : ∫⁻ x, ENNReal.ofReal (vecNormSq (T1 x)) ∂V.law ≤
      ENNReal.ofReal (Lf * (F.U / Z'.U)) := by
    simp only [hT1]; exact hm'.2
  have h9 : ∫⁻ x, ENNReal.ofReal (vecNormSq (T2 x)) ∂V.law ≤ ENNReal.ofReal (Lf * F.U) := by
    simp only [hT2]; exact hm'.1
  refine (add_le_add (mul_le_mul_right h8 _) (mul_le_mul_right h9 _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb', ← ENNReal.ofReal_add
    (mul_nonneg ha (mul_nonneg hLf (div_nonneg hFU.le hZ'.le)))
    (mul_nonneg hb' (mul_nonneg hLf hFU.le))]
  congr 1
  have := hZ.ne'
  have := hZ'.ne'
  field_simp

/-- The sign `-`: the inner mean is at the upper level `Z'`. -/
theorem signed_minus (hpot : MeanPotential.Stmt) (hker : KernelDerivative.Stmt) (hd : 2 ≤ d)
    (hχ : IsBump χ) [IsProbabilityMeasure V.law] (hfld : FieldFacts V F ρ b u₁ u₂)
    (h : StepData V F Z Z' χ b u₁ u₂ ρ h₀ R R' Q W Lf cb) 
    {k : ℕ} (hk : k ≤ h₀) (j : Fin k → Fin d) (y ν : Vec d) (hν : vecNormSq ν = 1) :
    ∫⁻ x, ENNReal.ofReal ((coordDeriv (R • Z.A) j (meanDiff χ (some (R' • Z'.A)) (R • Z.A)
        (potential b.1 (u₁ x + u₂ x))) y) ^ 2) ∂V.law ≤
      ENNReal.ofReal (signedConst d h₀ cb * Q ^ (4 * h₀ + 2) *
        (Lf * (W ^ 2 * F.U * R ^ 2))) ∧
    ∫⁻ x, ENNReal.ofReal (vecNormSq (coordDeriv (R • Z.A) j (fun y' =>
        (Z.A⁻¹ * skewPotential χ (R • Z.A) (driftField χ (some (R' • Z'.A)) Z.Km
          (vecGrad (potential b.1 (u₁ x + u₂ x))) (minFlux F ρ b u₁ u₂ x)) y' * Z.A⁻¹) *ᵥ ν)
        y)) ∂V.law ≤
      ENNReal.ofReal (signedConst d h₀ cb * Q ^ (4 * h₀ + 2) *
        (Lf * (W ^ 2 * F.U / Z.U * R ^ 2))) := by
  have hr := h.R_pos
  have hr' := h.R'_pos
  have hQ1 := h.one_le_Q
  have hQ0 : 0 < Q := lt_of_lt_of_le one_pos hQ1
  have hW1 := h.one_le_W
  have hLf := h.Lf_nonneg
  have hcb := h.one_le_cb
  have hFU := h.FU_pos
  have hZ := h.U_pos
  have hAu : IsUnit Z.A.det := isUnit_iff_ne_zero.2 h.posDef.det_pos.ne'
  have hAu' : IsUnit Z'.A.det := isUnit_iff_ne_zero.2 h.posDef'.det_pos.ne'
  have hFm : Measurable (Function.uncurry
      fun x => vecGrad (potential b.1 (u₁ x + u₂ x))) := hfld.measurable_grad
  have hLZ : (R • Z.A).PosDef := h.posDef.smul hr
  have hLZ' : (R' • Z'.A).PosDef := h.posDef'.smul hr'
  have hm : ∀ a a' : Fin d, |((R' • Z'.A)⁻¹ * (R • Z.A)) a a'| ≤ Q * Q :=
    abs_smul_inv_mul_le hr' hr.le hAu' ((div_le_iff₀ hr').2 h.radius_down) h.op
  have hBpot : ∀ z, meanKernel χ (R • Z.A) z ≠ 0 → √(vecNormSq (Z'.A⁻¹ *ᵥ z)) ≤ R * Q := by
    refine sqrt_inv_le hχ hLZ ?_
    rw [Matrix.mul_smul, LocalMin.opNorm_smul_eq, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left h.op hr.le
  have hBσ : ∀ z, meanKernel χ (R • Z.A) z ≠ 0 → √(vecNormSq (Z.A⁻¹ *ᵥ z)) ≤ R := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := exists_eq_mulVec_of_meanKernel hχ hLZ hz
    have e : Z.A⁻¹ *ᵥ ((R • Z.A) *ᵥ w) = R • w := by
      rw [smul_mulVec, mulVec_smul, mulVec_mulVec, Matrix.nonsing_inv_mul _ hAu, one_mulVec]
    have e' : vecNormSq (R • w) = R ^ 2 * vecNormSq w := by
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, e', Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]
    exact mul_le_of_le_one_right hr.le hw
  have hpot' := lintegral_sq_coordDeriv_meanDiff_le hpot hker hd hχ (Q := V.law)
    (Φ := fun x => potential b.1 (u₁ x + u₂ x)) hfld.lipschitz hFm
    (Li := R' • Z'.A) (Lo := R • Z.A) (A := Z'.A) (M := R • Z.A) hLZ' hLZ h.posDef'
    (B := R * Q) (m := Q * Q) (mul_nonneg hr.le hQ0.le) hBpot hm j y
    (N := ENNReal.ofReal (Lf * F.U)) (fun l w => (h.means' k hk l w).1)
  have hσ' := meanNormSq_coordDeriv_skew_le hpot hker hd hχ (Q := V.law)
    (Φ := fun x => potential b.1 (u₁ x + u₂ x)) hfld.lipschitz hFm
    (Li := R' • Z'.A) (Lo := R • Z.A) (A := Z.A) (M := R • Z.A) hLZ' hLZ h.posDef
    (B := R) (m := Q * Q) hr.le hBσ hm j y (J := fun x => minFlux F ρ b u₁ u₂ x) hfld.smooth
    hfld.measurable_flux hfld.divFree (K' := Z.Km) h.skew ν hν
    (fun l w => lintegral_drift_le hχ hfld h hk l w)
  have hdk : (d : ℝ) ^ k ≤ (d : ℝ) ^ h₀ :=
    pow_le_pow_right₀ (by exact_mod_cast le_trans one_le_two hd) hk
  have hQQ : ((d : ℝ) * (Q * Q)) ^ k ≤ (d : ℝ) ^ h₀ * Q ^ (2 * h₀) := by
    rw [mul_pow, ← sq, ← pow_mul]
    exact mul_le_mul hdk (pow_le_pow_right₀ hQ1 (by omega)) (by positivity) (by positivity)
  have hW2 : F.U ≤ W ^ 2 * F.U := le_mul_of_one_le_left hFU.le (one_le_pow₀ hW1)
  have h8 : (0 : ℝ) ≤ ((d : ℝ) ^ h₀) ^ 2 := sq_nonneg _
  constructor
  · refine hpot'.trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (R * Q * ((d : ℝ) * (Q * Q)) ^ k) ^ 2 * (Lf * F.U) =
        (Q * ((d : ℝ) * (Q * Q)) ^ k) ^ 2 * (Lf * (F.U * R ^ 2)) := by ring
    rw [h3]
    have h4 : (Q * ((d : ℝ) * (Q * Q)) ^ k) ^ 2 ≤ signedConst d h₀ cb * Q ^ (4 * h₀ + 2) := by
      have h5 := pow_le_pow_left₀ (mul_nonneg hQ0.le (by positivity))
        (mul_le_mul_of_nonneg_left hQQ hQ0.le) 2
      refine h5.trans ?_
      have h6 : (Q * ((d : ℝ) ^ h₀ * Q ^ (2 * h₀))) ^ 2 =
          ((d : ℝ) ^ h₀) ^ 2 * Q ^ (4 * h₀ + 2) := by ring
      rw [h6]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hQ0.le _)
      rw [signedConst]
      nlinarith only [h8, mul_nonneg h8 (zero_le_one.trans hcb)]
    refine mul_le_mul h4 (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hW2 (sq_nonneg _)) hLf)
      (mul_nonneg hLf (mul_nonneg hFU.le (sq_nonneg _))) ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h8) (by linarith))
      (pow_nonneg hQ0.le _)
  · refine hσ'.trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (2 * R * ((d : ℝ) * (Q * Q)) ^ k) ^ 2 *
          ((2 * Q ^ 2 + 2 * cb) * (Lf * (F.U / Z.U))) =
        ((2 * ((d : ℝ) * (Q * Q)) ^ k) ^ 2 * (2 * Q ^ 2 + 2 * cb)) *
          (Lf * (F.U / Z.U * R ^ 2)) := by ring
    rw [h3]
    have h4 : (2 * ((d : ℝ) * (Q * Q)) ^ k) ^ 2 * (2 * Q ^ 2 + 2 * cb) ≤
        signedConst d h₀ cb * Q ^ (4 * h₀ + 2) := by
      have h5 : (2 * Q ^ 2 + 2 * cb) ≤ 2 * (1 + cb) * Q ^ 2 := by
        have h6 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ1
        nlinarith only [mul_le_mul_of_nonneg_left h6 (zero_le_one.trans hcb), h6]
      have h7 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * ((d : ℝ) * (Q * Q)) ^ k)
        (mul_le_mul_of_nonneg_left hQQ zero_le_two) 2
      have h9 : (2 * ((d : ℝ) ^ h₀ * Q ^ (2 * h₀))) ^ 2 * (2 * (1 + cb) * Q ^ 2) =
          8 * ((d : ℝ) ^ h₀) ^ 2 * (1 + cb) * Q ^ (4 * h₀ + 2) := by ring
      refine (mul_le_mul h7 h5 (by positivity) (sq_nonneg _)).trans ?_
      rw [h9]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hQ0.le _)
      have h10 : (0 : ℝ) ≤ ((d : ℝ) ^ h₀) ^ 2 * (1 + cb) := mul_nonneg h8 (by linarith)
      rw [signedConst]
      nlinarith only [h10]
    refine mul_le_mul h4 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hW2 hZ.le) (sq_nonneg _)) hLf)
      (mul_nonneg hLf (mul_nonneg (div_nonneg hFU.le hZ.le) (sq_nonneg _))) ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h8) (by linarith))
      (pow_nonneg hQ0.le _)

end

end HDHC.DiffCost
