module

public import HDHC.Defs.Compact.Decay
public import HDHC.Proofs.Compact.FieldIdentities.Potential
public import HDHC.Proofs.Compact.FieldRegularity
public import HDHC.Proofs.Compact.KernelMean
public import HDHC.Proofs.Compact.Leibniz
public import HDHC.Proofs.Compact.TailFour.Estimates
public import HDHC.Proofs.Exterior.Costs
import HDHC.Proofs.Closing.Walk
import HDHC.Proofs.Compact.Closing
import HDHC.Proofs.Compact.MassLevel
import HDHC.Proofs.Walk.Closing

/-!
# Means of the two fields at the last lengths

Helpers of the targets `LastFields.Stmt`, `LastFieldsShort.Stmt`, `VolumeBoundHigh.Stmt` and
`VolumeBoundFour.Stmt`: the first dyadic time after a given one; (6.22) for a reduction; the
splitting of the bound C18.3 into the two fields and the price of the pair.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.X1

variable {d n : ℕ}

theorem isKernel_mono {χ : Vec d → ℝ} {m m' : ℕ} (h : m' ≤ m) (hχ : IsKernel m χ) :
    IsKernel m' χ :=
  ⟨hχ.contDiff, hχ.hasCompactSupport, hχ.support, fun k hk => hχ.deriv_le k (hk.trans h)⟩

/-- The first dyadic multiple of `T₀` that is at least `τ` is less than `2 τ`. -/
theorem exists_dyadicTime {T₀ τ : ℝ} (hT : 0 < T₀) (hTτ : T₀ ≤ τ) :
    ∃ j : ℕ, τ ≤ dyadicTime T₀ j ∧ dyadicTime T₀ j < 2 * τ := by
  have hex : ∃ j : ℕ, τ ≤ dyadicTime T₀ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (τ / T₀) (one_lt_two (α := ℝ))
    exact ⟨j, ((div_lt_iff₀ hT).1 hj).le⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have hτ : 0 < τ := hT.trans_le hTτ
  rcases h : Nat.find hex with _ | j
  · rw [dyadicTime, pow_zero, one_mul]
    linarith
  · have h1 := Nat.find_min hex (show j < Nat.find hex by omega)
    rw [dyadicTime] at h1 ⊢
    rw [pow_succ]
    linarith [not_le.1 h1]

/-- (6.22) for a reduction `Λ_W` of `Λ_U`: `𝒢_U ≤ κ 𝒢_W` and `M_U ≤ κ (U / W) M_W`. -/
theorem level_comparison (d : ℕ) (𝔟 : CompactBase) (c : ℝ) (hd : 3 ≤ d) (hc : 1 ≤ c)
    (hκ : 1 ≤ 𝔟.compare) : ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
    (V : CellEnv d S) (K : ℝ), 1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F W : Level d n S,
    IsLevel V c F → IsLevel V c W → IsReduction V 𝔟.compare W F →
    (∀ b : BlockVec d, F.form b ≤ 𝔟.compare * W.form b) ∧
      ∀ a : Vec d, a ⬝ᵥ (F.M *ᵥ a) ≤ 𝔟.compare * (F.U / W.U) * (a ⬝ᵥ (W.M *ᵥ a)) := by
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  obtain ⟨s, henv⟩ := isMassLevel_of LevelEnvironment.proof d 𝔟 c hd1 hc
  obtain ⟨c₀, hsol⟩ := StartSolutions.proof d s hd
  obtain ⟨c', hcomp⟩ := MeanComparison.proof d s c₀ hd1
  intro n S _ _ V K hn hK hV F W hF hW hr
  obtain ⟨m, κ₀, hm⟩ := henv n S V K hn hK hV F hF
  obtain ⟨m', κ₀', hm'⟩ := henv n S V K hn hK hV W hW
  have hS := hsol n S _ K F.U hK.le hF.one_le hm.environment hm.admissible
  have hS' := hsol n S _ K W.U hK.le hW.one_le hm'.environment hm'.admissible
  have h := ((hcomp n S (F.walkEnv V m κ₀) K F.U hK.le hF.one_le hm.environment hS F.T F.Km
    (Level.isMeanMatrix_walkEnv hF.isMeanMatrix m κ₀)).2.2 (W.walkEnv V m' κ₀') W.U 𝔟.compare
    hW.one_le hr.le hκ hm'.environment rfl hS' (by
      filter_upwards [unitPrice_le_of_isReduction hF hW hr, hr.price_le] with x hx hx' v k hk
      refine ⟨hx 0 v k hk, ?_⟩
      have h1 := (hx' 0 v k hk).1
      have hU := hF.one_le
      have hZ := hW.one_le
      have h2 : 0 < √F.U := Real.sqrt_pos.2 (by linarith)
      have h3 : 0 < √W.U := Real.sqrt_pos.2 (by linarith)
      change unitPrice W.U (W.field x 0) v k ≤
        𝔟.compare * (F.U / W.U) * unitPrice F.U (F.field x 0) v k
      rw [F.unitPrice_field, W.unitPrice_field]
      rw [Real.sqrt_div (by linarith)] at h1
      calc (√W.U)⁻¹ * price (W.net (x 0)) v k
          ≤ (√W.U)⁻¹ * (𝔟.compare * (√F.U / √W.U) * price (F.net (x 0)) v k) := by gcongr
        _ = 𝔟.compare * (√F.U ^ 2 / √W.U ^ 2) * ((√F.U)⁻¹ * price (F.net (x 0)) v k) := by
          field_simp
        _ = _ := by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)])
    W.T W.Km (Level.isMeanMatrix_walkEnv hW.isMeanMatrix m' κ₀'))
  refine ⟨fun b => (h.1 b.1 b.2).1, fun a => ?_⟩
  have e : ∀ G : Level d n S, a ⬝ᵥ (G.M *ᵥ a) = √G.U * a ⬝ᵥ G.T *ᵥ a := fun G => by
    rw [Level.M, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [e F, e W]
  exact (h.2 a).2

/-- The mean of `J - K F` is the mean of `J` minus `K` times the mean of `F`. -/
theorem kernelMean_flux_sub {S : Type*} (hd : 1 ≤ d) {ρ χ : Vec d → ℝ} (hρ : IsBump ρ)
    (hχ : Continuous χ) (hχs : HasCompactSupport χ) {L : Mat d} (hL : 0 < L.det)
    (F : Level d n S) (Km : Mat d) (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ)
    (x : Sample d S) (y : Vec d) :
    kernelMean χ L (fun y' => minFlux F ρ b u₁ u₂ x y' - Km *ᵥ minGrad b u₁ u₂ x y') y =
      kernelMean χ L (minFlux F ρ b u₁ u₂ x) y -
        Km *ᵥ kernelMean χ L (minGrad b u₁ u₂ x) y := by
  have hg : LocallyIntegrable (minGrad b u₁ u₂ x) :=
    ((FieldRegularity.proof d n ρ hd hρ).1 b.1 (u₁ x + u₂ x)).2
  have hj : LocallyIntegrable (minFlux F ρ b u₁ u₂ x) :=
    ((FieldRegularity.proof d n ρ hd hρ).2 b.2
      (pairCurrent F (u₁ x) (u₂ x) x)).1.continuous.locallyIntegrable
  have h1 := integrable_smul_comp_sub_mulVec hχ hχs hL.ne' hj y
  have h2 := integrable_smul_comp_sub_mulVec hχ hχs hL.ne' hg y
  set Φ : Vec d →L[ℝ] Vec d := (Matrix.mulVecLin Km).toContinuousLinearMap with hΦ
  have hΦa : ∀ v, Φ v = Km *ᵥ v := fun v => rfl
  simp only [kernelMean_eq_integral_comp χ hL, ← hΦa]
  rw [← Φ.integral_comp_comm h2, ← integral_sub h1 (Φ.integrable_comp h2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [smul_sub, map_smul]

/-- The square of a mean of the gradient field is measurable in the sample. -/
theorem measurable_sq_mean_grad {S : Type*} [MeasurableSpace S] (A : Mat d) {χ : Vec d → ℝ}
    (hχ : Continuous χ) (L : Mat d) (y a : Vec d) {u : Sample d S → Contact d n → ℝ}
    (hu : ∀ c, Measurable fun x => u x c) :
    Measurable fun x => vecNormSq (A *ᵥ kernelMean χ L (gradField a (u x)) y) := by
  have h1 : Measurable fun x => kernelMean χ L (gradField a (u x)) y :=
    K7.measurable_kernelMean_sample hχ L y (g := fun x => gradField a (u x))
      (PairFields.measurable_gradField_param a hu)
  have h2 : Continuous fun v : Vec d => vecNormSq (A *ᵥ v) :=
    K7.continuous_vecNormSq.comp (Matrix.mulVecLin A).continuous_of_finiteDimensional
  exact h2.measurable.comp h1

/-- From the bound C18.3 to the two fields and the price of the pair at the level `U`. -/
theorem split_bounds {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {c κ : ℝ}
    {F W : Level d n S} (hF : IsLevel V c F) (hW : IsLevel V c W) (hκ : 0 ≤ κ)
    (hform : ∀ b : BlockVec d, F.form b ≤ κ * W.form b) (f j : Sample d S → Vec d)
    (hf : Measurable fun x => vecNormSq (W.A *ᵥ f x)) {X : ℝ≥0∞}
    (h : ENNReal.ofReal F.U⁻¹ * meanNormSq V (fun x => W.A *ᵥ f x) +
      ENNReal.ofReal (W.U / F.U) *
        meanNormSq V (fun x => W.A⁻¹ *ᵥ (j x - W.Km *ᵥ f x)) ≤ X) :
    meanNormSq V (fun x => W.A *ᵥ f x) ≤ ENNReal.ofReal F.U * X ∧
      meanNormSq V (fun x => W.A⁻¹ *ᵥ (j x - W.Km *ᵥ f x)) ≤ ENNReal.ofReal (F.U / W.U) * X ∧
      ∫⁻ x, ENNReal.ofReal (F.form (f x, j x)) ∂V.law ≤
        ENNReal.ofReal (2 * κ * (F.U / W.U)) * X := by
  have hU : 0 < F.U := zero_lt_one.trans_le hF.one_le
  have hW0 : 0 < W.U := zero_lt_one.trans_le hW.one_le
  set a := meanNormSq V (fun x => W.A *ᵥ f x) with ha
  set b := meanNormSq V (fun x => W.A⁻¹ *ᵥ (j x - W.Km *ᵥ f x)) with hb
  have key : ∀ {s t : ℝ} {z : ℝ≥0∞}, 0 ≤ t → t * s = 1 → ENNReal.ofReal s * z ≤ X →
      z ≤ ENNReal.ofReal t * X := by
    intro s t z ht hts hz
    calc z = ENNReal.ofReal t * (ENNReal.ofReal s * z) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul ht, hts, ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul_right hz _
  have h1 : a ≤ ENNReal.ofReal F.U * X :=
    key hU.le (mul_inv_cancel₀ hU.ne') (le_self_add.trans h)
  have h2 : b ≤ ENNReal.ofReal (F.U / W.U) * X :=
    key (div_nonneg hU.le hW0.le) (by field_simp) (le_add_self.trans h)
  refine ⟨h1, h2, ?_⟩
  have hp : ∀ x, ENNReal.ofReal (F.form (f x, j x)) ≤ ENNReal.ofReal κ *
      (ENNReal.ofReal W.U⁻¹ * ENNReal.ofReal (vecNormSq (W.A *ᵥ f x)) +
        ENNReal.ofReal (vecNormSq (W.A⁻¹ *ᵥ (j x - W.Km *ᵥ f x)))) := by
    intro x
    have e := TrialLoad.form_eq_sq hW (f x, j x)
    have h0 := hform (f x, j x)
    rw [e] at h0
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hW0.le), ← ENNReal.ofReal_add
      (mul_nonneg (inv_nonneg.2 hW0.le) (vecNormSq_nonneg _)) (vecNormSq_nonneg _),
      ← ENNReal.ofReal_mul hκ]
    refine ENNReal.ofReal_le_ofReal (h0.trans_eq ?_)
    rw [div_eq_inv_mul]
  refine (lintegral_mono hp).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (hf.ennreal_ofReal.const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change ENNReal.ofReal κ * (ENNReal.ofReal W.U⁻¹ * a + b) ≤ _
  have h3 : ENNReal.ofReal W.U⁻¹ * a ≤ ENNReal.ofReal (F.U / W.U) * X := by
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hW0.le), inv_mul_eq_div]
  refine (mul_le_mul_right (add_le_add h3 h2) _).trans_eq ?_
  rw [← two_mul, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul hκ, ← ENNReal.ofReal_mul (mul_nonneg hκ zero_le_two), mul_comm κ 2]

end HDHC.X1
