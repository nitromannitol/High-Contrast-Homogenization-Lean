module

public import HDHC.Proofs.Compact.DifferenceCost.Core
public import HDHC.Proofs.Compact.DifferenceCost.Fields

/-!
# The term `I - P_0` and the telescoping of the list

Helpers of `DifferenceCost.Stmt` (C20a, the term `none` and the last clause).
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.DiffCost

open HDHC.MeanPotential (meanKernel)

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {F : Level d n S}
  {χ ρ : Vec d → ℝ} {b : BlockVec d} {u₁ u₂ : Sample d S → Contact d n → ℝ} {L₀ : Mat d}
  {B₀ M : ℝ}

/-- `E |(I - P_{L₀}) Φ (y)|² ≤ B₀² M`. -/
theorem lintegral_sq_first_pot (hpot : MeanPotential.Stmt) (hd : 2 ≤ d) (hχ : IsBump χ)
    [IsProbabilityMeasure V.law] (hfld : FieldFacts V F ρ b u₁ u₂) (hL : L₀.PosDef)
    (hB₀ : 0 ≤ B₀)
    (hB : ∀ z, meanKernel χ L₀ z ≠ 0 → √(vecNormSq ((1 : Mat d)⁻¹ *ᵥ z)) ≤ B₀)
    (hmom : ∀ᵐ w : Vec d, ∫⁻ x, ENNReal.ofReal (vecNormSq (minGrad b u₁ u₂ x w)) ∂V.law ≤
      ENNReal.ofReal M) (y : Vec d) :
    ∫⁻ x, ENNReal.ofReal (meanDiff χ none L₀ (potential b.1 (u₁ x + u₂ x)) y ^ 2) ∂V.law ≤
      ENNReal.ofReal (B₀ ^ 2 * M) := by
  have hgrad : ∀ x, vecGrad (potential b.1 (u₁ x + u₂ x)) = minGrad b u₁ u₂ x := fun _ => rfl
  obtain ⟨G, hG⟩ : ∃ G : Sample d S → Vec d → ℝ≥0∞, G = fun x w =>
      ENNReal.ofReal (B₀ * √(vecNormSq (minGrad b u₁ u₂ x w))) := ⟨_, rfl⟩
  have hGm : Measurable (Function.uncurry G) := by
    have h4 : Continuous fun v : Vec d => √(vecNormSq v) := by
      unfold vecNormSq vecDot; fun_prop
    rw [hG]
    exact (measurable_const.mul (h4.measurable.comp hfld.measurable_grad)).ennreal_ofReal
  have hpt : ∀ x, ENNReal.ofReal |meanDiff χ none L₀ (potential b.1 (u₁ x + u₂ x)) y| ≤
      1 * ∫⁻ z, ENNReal.ofReal (meanKernel χ L₀ z) *
        ∫⁻ s in Set.Icc (0 : ℝ) 1, G x (y - s • z) := by
    intro x
    rw [one_mul]
    refine (abs_meanDiff_le hpot hd hχ hL (A := 1) Matrix.PosDef.one
      (hfld.lipschitz x) hB y).trans_eq (lintegral_congr fun z => ?_)
    congr 1
    refine lintegral_congr fun s => ?_
    rw [one_mulVec, hgrad, hG]
  have hN : ∀ᵐ w : Vec d, ∫⁻ x, G x w ^ 2 ∂V.law ≤ ENNReal.ofReal (B₀ ^ 2 * M) := by
    filter_upwards [hmom] with w hw
    have e1 : ∀ x, G x w ^ 2 = ENNReal.ofReal (B₀ ^ 2) *
        ENNReal.ofReal (vecNormSq (minGrad b u₁ u₂ x w)) := fun x => by
      rw [hG]
      simp only
      rw [← ENNReal.ofReal_pow (mul_nonneg hB₀ (Real.sqrt_nonneg _)), mul_pow,
        Real.sq_sqrt (vecNormSq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_congr e1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_le_mul_right hw _
  have h := lintegral_sq_le_of_avg hχ hL (Q := V.law) hGm y
    (X := fun x => ENNReal.ofReal |meanDiff χ none L₀ (potential b.1 (u₁ x + u₂ x)) y|)
    ENNReal.one_ne_top (Filter.Eventually.of_forall hpt) hN
  rw [one_pow, one_mul] at h
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h
  rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- `E |∂^j σ_{∅} ν (y)|² ≤ (2 B₀)² M` for `|j| = k`, from the same bound of `∂^j J`. -/
theorem lintegral_sq_first_skew (hpot : MeanPotential.Stmt) (hd : 2 ≤ d) (hχ : IsBump χ)
    [IsProbabilityMeasure V.law] (hfld : FieldFacts V F ρ b u₁ u₂) (hL : L₀.PosDef)
    (hB₀ : 0 ≤ B₀)
    (hB : ∀ z, meanKernel χ L₀ z ≠ 0 → √(vecNormSq ((1 : Mat d)⁻¹ *ᵥ z)) ≤ B₀)
    {k : ℕ} (j : Fin k → Fin d)
    (hmom : ∀ w : Vec d, ∫⁻ x, ENNReal.ofReal
      (vecNormSq (coordDeriv 1 j (minFlux F ρ b u₁ u₂ x) w)) ∂V.law ≤ ENNReal.ofReal M)
    (y ν : Vec d) (hν : vecNormSq ν = 1) :
    ∫⁻ x, ENNReal.ofReal (vecNormSq (coordDeriv 1 j (fun y' =>
        skewPotential χ L₀ (driftField χ none 0 (vecGrad (potential b.1 (u₁ x + u₂ x)))
          (minFlux F ρ b u₁ u₂ x)) y' *ᵥ ν) y)) ∂V.law ≤
      ENNReal.ofReal ((2 * B₀) ^ 2 * M) := by
  obtain ⟨G, hG⟩ : ∃ G : Sample d S → Vec d → ℝ≥0∞, G = fun x w =>
      ENNReal.ofReal (B₀ * √(vecNormSq (coordDeriv 1 j (minFlux F ρ b u₁ u₂ x) w))) := ⟨_, rfl⟩
  have hGm : Measurable (Function.uncurry G) := by
    have h3 : Continuous fun v : Vec d => √(vecNormSq v) := by
      unfold vecNormSq vecDot; fun_prop
    have h4 : Measurable fun q : Sample d S × Vec d =>
        coordDeriv 1 j (minFlux F ρ b u₁ u₂ q.1) q.2 := by
      have h7 : ∀ v, Measurable fun x : Sample d S => minFlux F ρ b u₁ u₂ x v := fun v => by
        have h8 := hfld.measurable_flux.comp (measurable_id.prodMk measurable_const :
          Measurable fun x : Sample d S => (x, v))
        exact h8
      have h6 : ∀ w, Measurable fun x => coordDeriv 1 j (minFlux F ρ b u₁ u₂ x) w := fun w =>
        measurable_coordDeriv (E := Vec d) (f := fun x : Sample d S => minFlux F ρ b u₁ u₂ x)
          1 hfld.smooth h7 j w
      exact measurable_uncurry_sample
        (fun x => (contDiff_coordDeriv 1 j (hfld.smooth x)).continuous) h6
    rw [hG]
    exact (measurable_const.mul (h3.measurable.comp h4)).ennreal_ofReal
  have hpt : ∀ᵐ x ∂V.law, ENNReal.ofReal (√(vecNormSq (coordDeriv 1 j (fun y' =>
        skewPotential χ L₀ (driftField χ none 0 (vecGrad (potential b.1 (u₁ x + u₂ x)))
          (minFlux F ρ b u₁ u₂ x)) y' *ᵥ ν) y))) ≤
      2 * ∫⁻ z, ENNReal.ofReal (meanKernel χ L₀ z) *
        ∫⁻ s in Set.Icc (0 : ℝ) 1, G x (y - s • z) := by
    filter_upwards [hfld.divFree] with x hx
    have hJs := hfld.smooth x
    have e1 : (fun y' => skewPotential χ L₀ (driftField χ none 0
          (vecGrad (potential b.1 (u₁ x + u₂ x))) (minFlux F ρ b u₁ u₂ x)) y' *ᵥ ν) =
        fun y' => ((1 : Mat d)⁻¹ * skewPotential χ L₀ (minFlux F ρ b u₁ u₂ x) y' *
          (1 : Mat d)⁻¹) *ᵥ ν := by
      funext y'
      have e2 : driftField χ none 0 (vecGrad (potential b.1 (u₁ x + u₂ x)))
          (minFlux F ρ b u₁ u₂ x) = minFlux F ρ b u₁ u₂ x := by
        funext v
        simp only [driftField, optMean, zero_mulVec, sub_zero]
      rw [e2, inv_one, one_mul, mul_one]
    rw [e1, coordDeriv_skew_mulVec hχ hL 1 hJs 1 j y ν]
    refine (sqrt_skew_le hpot hd hχ hL (A := 1) Matrix.PosDef.one
      (contDiff_coordDeriv 1 j hJs) (hx.coordDeriv hJs 1 j) hB y ν hν).trans_eq ?_
    congr 1
    refine lintegral_congr fun z => ?_
    congr 1
    refine lintegral_congr fun s => ?_
    simp only [hG, inv_one, one_mulVec]
  have hN : ∀ w : Vec d, ∫⁻ x, G x w ^ 2 ∂V.law ≤ ENNReal.ofReal (B₀ ^ 2 * M) := by
    intro w
    have e1 : ∀ x, G x w ^ 2 = ENNReal.ofReal (B₀ ^ 2) *
        ENNReal.ofReal (vecNormSq (coordDeriv 1 j (minFlux F ρ b u₁ u₂ x) w)) := fun x => by
      rw [hG]
      simp only
      rw [← ENNReal.ofReal_pow (mul_nonneg hB₀ (Real.sqrt_nonneg _)), mul_pow,
        Real.sq_sqrt (vecNormSq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_congr e1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_le_mul_right (hmom w) _
  have h := lintegral_sq_le_of_avg hχ hL (Q := V.law) hGm y
    (X := fun x => ENNReal.ofReal (√(vecNormSq (coordDeriv 1 j (fun y' =>
      skewPotential χ L₀ (driftField χ none 0 (vecGrad (potential b.1 (u₁ x + u₂ x)))
        (minFlux F ρ b u₁ u₂ x)) y' *ᵥ ν) y))))
    (by simp) hpt (Filter.Eventually.of_forall hN)
  have e3 : (2 : ℝ≥0∞) ^ 2 * ENNReal.ofReal (B₀ ^ 2 * M) = ENNReal.ofReal ((2 * B₀) ^ 2 * M) := by
    have e4 : (2 : ℝ≥0∞) ^ 2 = ENNReal.ofReal (2 ^ 2) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
    rw [e4, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [e3] at h
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (vecNormSq_nonneg _)]

/-- The telescoping identity `I - P_N = (I - P_0) + Σ_i ((I - P_{i+1}) P_i - (I - P_i) P_{i+1})`
for the potential. -/
theorem sub_kernelMean_eq_sum (hpot : MeanPotential.Stmt) (hd : 2 ≤ d) (hχ : IsBump χ) {N : ℕ}
    (L : Fin (N + 1) → Mat d) (hL : ∀ i, (L i).PosDef) (K : Fin N → Bool → Mat d)
    {Φ : Vec d → ℝ} (hΦ : LocallyLipschitz Φ) (y : Vec d) :
    Φ y - kernelMean χ (L (Fin.last N)) Φ y =
      ∑ o : Option (Fin N × Bool), (chainTerm L K o).sign *
        meanDiff χ (chainTerm L K o).inner (chainTerm L K o).outer Φ y := by
  have h1 := (hpot d χ hd hχ).1
  have hi : LocallyIntegrable Φ := hΦ.continuous.locallyIntegrable
  have h2 : ∀ i : Fin N, ∑ ς : Bool, (chainTerm L K (some (i, ς))).sign *
      meanDiff χ (chainTerm L K (some (i, ς))).inner (chainTerm L K (some (i, ς))).outer Φ y =
      kernelMean χ (L i.castSucc) Φ y - kernelMean χ (L i.succ) Φ y := by
    intro i
    rw [h1 _ _ (hL i.castSucc) (hL i.succ) Φ hi y, Fintype.sum_bool]
    simp only [chainTerm, one_mul, neg_one_mul, sub_eq_add_neg]
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [h2]
  have h3 : ∑ i : Fin N, (kernelMean χ (L i.castSucc) Φ y - kernelMean χ (L i.succ) Φ y) =
      kernelMean χ (L 0) Φ y - kernelMean χ (L (Fin.last N)) Φ y := by
    have h4 : ∀ M : ℕ, ∀ f : Fin (M + 1) → ℝ,
        ∑ i : Fin M, (f i.castSucc - f i.succ) = f 0 - f (Fin.last M) := by
      intro M
      induction M with
      | zero => intro f; simp
      | succ M ih =>
        intro f
        rw [Fin.sum_univ_castSucc]
        have h5 := ih fun i => f i.castSucc
        simp only [Fin.castSucc_zero] at h5
        simp only [Fin.succ_castSucc, Fin.succ_last]
        rw [h5]
        ring
    exact h4 N fun i => kernelMean χ (L i) Φ y
  rw [h3]
  simp only [chainTerm, one_mul, meanDiff, optMean]
  ring

/-- The square of `(I - P_N) Φ` is at most `(2N+1)²` times the largest term of the list. -/
theorem lintegral_sq_sub_kernelMean_le (hpot : MeanPotential.Stmt) (hd : 2 ≤ d) (hχ : IsBump χ)
    {N : ℕ} (L : Fin (N + 1) → Mat d) (hL : ∀ i, (L i).PosDef) (K : Fin N → Bool → Mat d)
    (hfld : FieldFacts V F ρ b u₁ u₂) (y : Vec d) {Z : ℝ}
    (hZ : ∀ o : Option (Fin N × Bool), ∫⁻ x, ENNReal.ofReal
      (meanDiff χ (chainTerm L K o).inner (chainTerm L K o).outer
        (potential b.1 (u₁ x + u₂ x)) y ^ 2) ∂V.law ≤ ENNReal.ofReal Z) :
    ∫⁻ x, ENNReal.ofReal ((potential b.1 (u₁ x + u₂ x) y -
        kernelMean χ (L (Fin.last N)) (potential b.1 (u₁ x + u₂ x)) y) ^ 2) ∂V.law ≤
      ENNReal.ofReal ((2 * N + 1) ^ 2 * Z) := by
  have hΦm : Measurable (Function.uncurry
      fun (x : Sample d S) (w : Vec d) => potential b.1 (u₁ x + u₂ x) w) :=
    measurable_uncurry_sample (fun x => (hfld.lipschitz x).continuous) hfld.measurable_potential
  have hχc : Continuous χ := hχ.contDiff.continuous
  have hmean : ∀ (L' : Mat d) (g : Sample d S → Vec d → ℝ), Measurable (Function.uncurry g) →
      Measurable (Function.uncurry fun x => kernelMean χ L' (g x)) := fun L' g hg =>
    measurable_kernelMean_uncurry hχc L' hg
  have hopt : ∀ o : Option (Mat d), Measurable (Function.uncurry
      fun x : Sample d S => optMean χ o (potential b.1 (u₁ x + u₂ x))) := by
    rintro (_ | L')
    · exact hΦm
    · exact hmean L' _ hΦm
  have hterm : ∀ (o : Option (Mat d)) (L' : Mat d),
      Measurable fun x => meanDiff χ o L' (potential b.1 (u₁ x + u₂ x)) y := by
    intro o L'
    have e : Measurable fun x : Sample d S => (x, y) := measurable_id.prodMk measurable_const
    exact ((hopt o).comp e).sub ((hmean L' _ (hopt o)).comp e)
  obtain ⟨T, hT⟩ : ∃ T : Option (Fin N × Bool) → Sample d S → ℝ, T = fun o x =>
      meanDiff χ (chainTerm L K o).inner (chainTerm L K o).outer
        (potential b.1 (u₁ x + u₂ x)) y := ⟨_, rfl⟩
  have hTm : ∀ o, Measurable fun x => ENNReal.ofReal (T o x ^ 2) := fun o => by
    rw [hT]
    exact ((hterm _ _).pow_const 2).ennreal_ofReal
  have hsign : ∀ o : Option (Fin N × Bool), (chainTerm L K o).sign ^ 2 = 1 := by
    rintro (_ | ⟨i, ς⟩)
    · simp [chainTerm]
    · cases ς <;> simp [chainTerm]
  have hcard : (Fintype.card (Option (Fin N × Bool)) : ℝ) = 2 * N + 1 := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring
  have hpt : ∀ x, ENNReal.ofReal ((potential b.1 (u₁ x + u₂ x) y -
        kernelMean χ (L (Fin.last N)) (potential b.1 (u₁ x + u₂ x)) y) ^ 2) ≤
      ENNReal.ofReal (2 * N + 1) * ∑ o, ENNReal.ofReal (T o x ^ 2) := by
    intro x
    rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => sq_nonneg _,
      ← ENNReal.ofReal_mul (by positivity), ← hcard]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [sub_kernelMean_eq_sum hpot hd hχ L hL K (hfld.lipschitz x) y]
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    rw [Finset.card_univ]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [mul_pow, hsign, one_mul, hT]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun o _ => hTm o]
  have h1 : ∑ o, ∫⁻ x, ENNReal.ofReal (T o x ^ 2) ∂V.law ≤
      ENNReal.ofReal (2 * N + 1) * ENNReal.ofReal Z := by
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal Z) fun o _ => ?_).trans_eq ?_
    · rw [hT]; exact hZ o
    · rw [nsmul_eq_mul, Finset.card_univ, ← hcard, ENNReal.ofReal_natCast]
  refine (mul_le_mul_right h1 _).trans_eq ?_
  have h2 : (0 : ℝ) ≤ 2 * N + 1 := by positivity
  rw [← mul_assoc, ← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul (mul_nonneg h2 h2), ← sq]

end HDHC.DiffCost
