module

public import HDHC.Proofs.Compact.AssemblyLongGain
public import HDHC.Proofs.Compact.AssemblyStep
public import HDHC.Proofs.Compact.CutoffScale
public import HDHC.Proofs.Compact.EllipsoidCells
public import HDHC.Proofs.Compact.FirstListExistence
public import HDHC.Proofs.Compact.TrialCost
public import HDHC.Proofs.Exterior.Levels
public import HDHC.Statements.Compact.FirstMomentSmaller
public import HDHC.Statements.Compact.LevelDecay
public import HDHC.Statements.Compact.LocalPriceMeans
public import HDHC.Statements.Compact.TrialErrors
public import HDHC.Statements.Compact.TrialLoads

/-!
# Assembly: the first moment at a smaller radius

The trial is the correction of C10 with closing (b) plus one random correction for each load that is
left. The expected prices of its terms are `LocalPriceMeans`, `TrialErrors` and `TrialLoads`.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.W3
open scoped ENNReal

namespace HDHC

/-! ## Constants and losses -/

theorem le_two_mul_rpow {K t : ℝ} (hK : 1 < K) (ht : 1 ≤ t) : t ≤ (2 * K) ^ t := by
  have h := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) ht
  calc t ≤ 1 + t * 1 := by linarith
    _ ≤ (1 + 1) ^ t := h
    _ ≤ (2 * K) ^ t := Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)

theorem lossFactor_mono {K T C C' δ : ℝ} (hK : 1 < K) (hT : 0 ≤ T) (h : C ≤ C') :
    lossFactor K T C δ ≤ lossFactor K T C' δ :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by linarith) h) (Real.rpow_nonneg hT δ))

theorem lossFactor_mul_rpow {K T C D δ : ℝ} (hK : 1 < K) (hT : 0 ≤ T) :
    lossFactor K T C δ * ENNReal.ofReal ((2 * K) ^ D) = lossFactor K T (C + D) δ := by
  have h : 0 ≤ (2 * K) ^ C := Real.rpow_nonneg (by linarith) _
  rw [lossFactor, lossFactor, ← ENNReal.ofReal_mul (mul_nonneg h (Real.rpow_nonneg hT δ)),
    Real.rpow_add (by linarith)]
  congr 1
  ring

theorem const_mul_lossFactor_le {K T C κ δ : ℝ} (hK : 1 < K) (hT : 0 ≤ T) (hκ : 1 ≤ κ) :
    ENNReal.ofReal κ * lossFactor K T C δ ≤ lossFactor K T (C + κ) δ := by
  rw [← lossFactor_mul_rpow hK hT, mul_comm]
  gcongr
  exact le_two_mul_rpow hK hκ

/-! ## Regular cells and the minimizing pair -/

theorem IsRegularCellMap.mono {d n : ℕ} {U c c' H : ℝ} {A : CellMap d n} (hU : 0 ≤ U) (hH : 1 ≤ H)
    (hc : c ≤ c') (hc' : 0 ≤ c') (h : IsRegularCellMap U c H A) : IsRegularCellMap U c' H A := by
  have hM : c * H ^ c ≤ c' * H ^ c' :=
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by linarith) _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH hc) hc')
  have hE : ∀ v : Terminal d n → ℝ, 0 ≤ energy A v := fun v => h.isNetwork.energy_nonneg v
  have hU' : ∀ v : Terminal d n → ℝ, 0 ≤ U * energy A v := fun v => mul_nonneg hU (hE v)
  refine ⟨h.isNetwork, h.isIrreducible, fun v => ?_, fun ℓ b hb hℓ => ?_,
    fun ℓ v b s hb hℓ hs => ?_, fun ℓ v w b hb hℓ => ?_⟩
  · refine (h.bounds.mean v).trans ?_
    rw [mul_assoc (c * H ^ c), mul_assoc (c' * H ^ c')]
    exact mul_le_mul_of_nonneg_right hM (hU' v)
  · exact (h.bounds.voltage ℓ b hb hℓ).trans (mul_le_mul_of_nonneg_right hM (sq_nonneg b))
  · refine (h.bounds.product ℓ v b s hb hℓ hs).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg s)) (hE v)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (sq_nonneg b))
        (add_nonneg (hU' v) (areaNormSq_nonneg v))
  · refine (h.bounds.comm ℓ v w b hb hℓ).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hb) (by positivity)

section
variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

theorem IsMinimizer.isCurrentField {F : Level d n S} {V : CellEnv d S} {b : BlockVec d}
    {u₁ u₂ : Sample d S → Contact d n → ℝ} (h : IsMinimizer V F b u₁ u₂) :
    ∀ᵐ x ∂V.law, IsCurrentField (pairCurrent F (u₁ x) (u₂ x) x) := by
  have h1 : ∀ᵐ x ∂V.law, IsCurrentField ((F.bareEnv V).physCurrent F.U u₁ x) :=
    h.forward.isCurrentField
  have h2 : ∀ᵐ x ∂V.law, IsCurrentField ((F.bareEnv V).transpose.physCurrent F.U u₂ x) :=
    h.adjoint.isCurrentField
  filter_upwards [h1, h2] with x h1 h2
  have e : pairCurrent F (u₁ x) (u₂ x) x = (F.bareEnv V).physCurrent F.U u₁ x -
      (F.bareEnv V).transpose.physCurrent F.U u₂ x := by
    funext z
    exact smul_sub _ _ _
  rw [e]
  refine ⟨fun z => PriceN2.isZeroTotal_sub (h1.1 z) (h2.1 z), fun y => ?_⟩
  have g1 := h1.2 y
  have g2 := h2.2 y
  rw [glueSum_eq] at g1 g2 ⊢
  simp only [Pi.sub_apply]
  linarith

theorem HasDecay.exists_isMinimizer {F : Level d n S} {V : CellEnv d S}
    {m : Sample d S → Contact d n → ℝ} {κ₀ K T₀ a C₀ δ₁ : ℝ} {cw : ℝ → ℝ → ℕ → ℝ → ℝ}
    (h : HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw) (b : BlockVec d) :
    ∃ u₁ u₂, IsMinimizer V F b u₁ u₂ := by
  obtain ⟨u₁, h1⟩ := h _ (Or.inl rfl) (splitSlope F.T F.Km b.1 b.2 1)
  obtain ⟨u₂, h2⟩ := h _ (Or.inr rfl) (splitSlope F.T F.Km b.1 b.2 (-1))
  exact ⟨u₁, u₂, h1.isSolution, h2.isSolution⟩

/-- Cells near the support of a cutoff have their center in a multiple of its ellipsoid. -/
theorem intVec_mem_of_supportCells {x₀ : Vec d} {L : Mat d} (hL : L.PosDef) (hr : HasRadiusGE L 1)
    {θ : Vec d → ℝ} (hθ : tsupport θ ⊆ ellipsoid x₀ L) (k : ℕ) {z : Fin d → ℤ}
    (hz : z ∈ supportCells k θ) : intVec z ∈ ellipsoid x₀ ((1 + (d : ℝ) * (k + 1)) • L) := by
  obtain ⟨z', ⟨y, hy, hp⟩, hk⟩ := hz
  have hp' : intVec z' + y ∈ ellipsoid x₀ ((1 : ℝ) • L) := by rw [one_smul]; exact hθ hp
  refine mem_ellipsoid_add hL hr one_pos (by positivity) hp' ?_
  refine (vecNormSq_le_of_abs_le (s := (k : ℝ) + 1) fun i => ?_).trans ?_
  · simp only [latticeBox, Finset.mem_Icc, Pi.le_def] at hk
    have h1 : ((z' i : ℤ) : ℝ) - k ≤ z i := by exact_mod_cast hk.1 i
    have h2 : ((z i : ℤ) : ℝ) ≤ z' i + k := by exact_mod_cast hk.2 i
    have h3 := abs_le.1 (hy i)
    simp only [Pi.sub_apply, Pi.add_apply, intVec, abs_le]
    constructor <;> linarith [h3.1, h3.2]
  · rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ d := by exact_mod_cast h
      rw [mul_pow]
      gcongr
      nlinarith

end

/-- The constant of `IsCutoff.isSmoothAt` as a power of `2K`. -/
theorem IsCutoff.isSmoothAt_rpow {d m : ℕ} {A : Mat d} {r K C : ℝ} {x₀ : Vec d} {θ : Vec d → ℝ}
    (hK : 1 < K) (hC : 0 ≤ C) (hA : IsUnit A.det) (hB : ∀ i j, |A⁻¹ i j| ≤ (2 * K) ^ C)
    (hm : 2 ≤ m) (hθ : IsCutoff (r • A) x₀ m θ) :
    IsSmoothAt r ((2 * K) ^ (2 * (1 + d + C))) θ := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h6 := hθ.isSmoothAt hA hB (Real.rpow_nonneg (by linarith) _) hm
  refine ⟨h6.contDiff, fun k hk i x => (h6.deriv_le k hk i x).trans ?_⟩
  have h7 : 1 + d * (2 * K) ^ C ≤ (2 * K) ^ (1 + d + C) := by
    have h8 : 1 ≤ (2 * K) ^ C := Real.one_le_rpow (by linarith) hC
    rw [Real.rpow_add (by linarith)]
    have h9 := le_two_mul_rpow (t := 1 + d) hK (by linarith)
    nlinarith
  calc (1 + d * (2 * K) ^ C) ^ 2 ≤ ((2 * K) ^ (1 + d + C)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h7 2
    _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        congr 1
        push_cast
        ring

/-- The sum of the expectations. There are at most `D ν` cells in `T`. -/
theorem lintegral_trial_le {Ω ι κ : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [Countable ι]
    [Fintype κ] {c D : ℝ} (hc : 1 ≤ c) (hD : 0 ≤ D) {ν ℓ : ℝ≥0∞} (hν0 : ν ≠ 0) (hνt : ν ≠ ∞)
    {p₁ p₂ p₃ p₄ : ι → Ω → ℝ≥0∞} {q : κ → Ω → ℝ≥0∞} {f : Ω → ℝ≥0∞}
    (m₁ : ∀ z, AEMeasurable (p₁ z) Q) (m₂ : ∀ z, AEMeasurable (p₂ z) Q)
    (m₃ : ∀ z, AEMeasurable (p₃ z) Q) (m₄ : ∀ z, AEMeasurable (p₄ z) Q)
    (mq : ∀ k, AEMeasurable (q k) Q) (i₁ : ∀ z, ∫⁻ x, p₁ z x ∂Q ≤ ℓ)
    (i₂ : ∀ z, ∫⁻ x, p₂ z x ∂Q ≤ ℓ) (i₃ : ∀ z, ∫⁻ x, p₃ z x ∂Q ≤ ℓ)
    (i₄ : ∀ z, ∫⁻ x, p₄ z x ∂Q ≤ ℓ) (iq : ∀ k, ∫⁻ x, q k x ∂Q ≤ ℓ * ν) {T : Set ι}
    (hcount : ∑' _z : T, (1 : ℝ≥0∞) ≤ ENNReal.ofReal D * ν)
    (hf : ∀ᵐ x ∂Q, f x ≤ ν⁻¹ * (ENNReal.ofReal c *
      (∑' z : T, (p₁ z x + p₂ z x + p₃ z x + p₄ z x) + ∑ k, q k x))) :
    ∫⁻ x, f x ∂Q ≤ ENNReal.ofReal (c * (D * 4 + (Fintype.card κ : ℝ))) * ℓ := by
  have hsum : ∫⁻ x, ∑' z : T, (p₁ z x + p₂ z x + p₃ z x + p₄ z x) ∂Q ≤
      ENNReal.ofReal D * ν * (4 * ℓ) := by
    have hm : ∀ z : T, AEMeasurable (fun x => p₁ z x + p₂ z x + p₃ z x + p₄ z x) Q := fun z =>
      (((m₁ z).add (m₂ z)).add (m₃ z)).add (m₄ z)
    rw [lintegral_tsum hm]
    calc _ ≤ ∑' _z : T, 1 * (4 * ℓ) := ENNReal.tsum_le_tsum fun z => by
          have a₂ : AEMeasurable (fun x => p₁ z x + p₂ z x) Q := (m₁ z).add (m₂ z)
          have a₃ : AEMeasurable (fun x => p₁ z x + p₂ z x + p₃ z x) Q := a₂.add (m₃ z)
          rw [lintegral_add_left' a₃, lintegral_add_left' a₂, lintegral_add_left' (m₁ z)]
          refine (add_le_add (add_le_add (add_le_add (i₁ z) (i₂ z)) (i₃ z)) (i₄ z)).trans ?_
          apply le_of_eq
          ring
      _ = (∑' _z : T, 1) * (4 * ℓ) := ENNReal.tsum_mul_right
      _ ≤ _ := mul_le_mul_left hcount _
  have hsumq : ∫⁻ x, ∑ k, q k x ∂Q ≤ ENNReal.ofReal (Fintype.card κ : ℝ) * (ℓ * ν) := by
    rw [lintegral_finsetSum' _ fun k _ => mq k]
    refine (Finset.sum_le_sum fun k _ => iq k).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_natCast]
  calc ∫⁻ x, f x ∂Q
      ≤ ∫⁻ x, ν⁻¹ * (ENNReal.ofReal c *
        (∑' z : T, (p₁ z x + p₂ z x + p₃ z x + p₄ z x) + ∑ k, q k x)) ∂Q := lintegral_mono_ae hf
    _ = ν⁻¹ * (ENNReal.ofReal c * (∫⁻ x, ∑' z : T, (p₁ z x + p₂ z x + p₃ z x + p₄ z x) ∂Q +
          ∫⁻ x, ∑ k, q k x ∂Q)) := by
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hν0),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right' _ (Finset.aemeasurable_fun_sum _ fun k _ => mq k)]
    _ ≤ ν⁻¹ * (ENNReal.ofReal c * (ENNReal.ofReal D * ν * (4 * ℓ) +
          ENNReal.ofReal (Fintype.card κ : ℝ) * (ℓ * ν))) := by gcongr
    _ = (ν⁻¹ * ν) * (ENNReal.ofReal c * (ENNReal.ofReal D * 4 +
          ENNReal.ofReal (Fintype.card κ : ℝ)) * ℓ) := by ring
    _ = _ := by
        rw [ENNReal.inv_mul_cancel hν0 hνt, one_mul, ENNReal.ofReal_mul (by linarith),
          ENNReal.ofReal_add (by positivity) (Nat.cast_nonneg _), ENNReal.ofReal_mul hD]
        norm_num

/-- It is enough to bound the first moment for the loads with `𝒢_U(b) = 1`. -/
theorem lintegral_localMin_le_of_form_one {d n : ℕ} {S : Type*} [MeasurableSpace S]
    {V : CellEnv d S} {c : ℝ} {F : Level d n S} (hF : IsLevel V c F)
    (hnet : ∀ᵐ x ∂V.law, ∀ z, IsNetwork (F.field x z) ∧ IsIrreducible (F.field x z)) {r Γ : ℝ}
    {x₀ : Vec d} {θ : Vec d → ℝ} {B : ℝ≥0∞}
    (h : ∀ b, F.form b = 1 → ∫⁻ x, localMin F x r x₀ θ b Γ ∂V.law ≤ B) (b : BlockVec d) :
    ∫⁻ x, localMin F x r x₀ θ b Γ ∂V.law ≤ B * ENNReal.ofReal (F.form b) := by
  have hU0 : 0 < F.U := by linarith [hF.one_le]
  have hform : 0 ≤ F.form b := div_nonneg (Level.meanForm_nonneg hF b) (Real.sqrt_nonneg _)
  rcases hform.eq_or_lt with h0 | h0
  · have hb : b = 0 := eq_zero_of_meanForm hF.isMeanMatrix.posDef <| by
      have := h0.symm
      rw [Level.form, div_eq_zero_iff] at this
      exact this.resolve_right (Real.sqrt_pos.2 hU0).ne'
    subst hb
    refine le_trans (le_of_eq ?_) bot_le
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hnet] with x hx
    exact localMin_zero_load F x hx _ _ _ _
  · set t := √(F.form b) with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 h0
    have ht2 : t ^ 2 = F.form b := Real.sq_sqrt hform
    have hb1 : F.form (t⁻¹ • b) = 1 := by
      have : F.form (t⁻¹ • b) = t⁻¹ ^ 2 * F.form b := by
        rw [Level.form, Level.form, Prod.smul_fst, Prod.smul_snd, meanForm_smul, mul_div_assoc]
      rw [this, ← ht2, inv_pow, inv_mul_cancel₀ (by positivity)]
    have hbt : b = t • (t⁻¹ • b) := by rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    calc ∫⁻ x, localMin F x r x₀ θ b Γ ∂V.law
        ≤ ∫⁻ x, ENNReal.ofReal (t ^ 2) * localMin F x r x₀ θ (t⁻¹ • b) Γ ∂V.law := by
          refine lintegral_mono_ae ?_
          filter_upwards [hnet] with x hx
          conv_lhs => rw [hbt]
          exact localMin_smul_le F x hx _ _ _ _ _ t ht0
      _ = ENNReal.ofReal (t ^ 2) * ∫⁻ x, localMin F x r x₀ θ (t⁻¹ • b) Γ ∂V.law :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (t ^ 2) * B := by
          gcongr
          exact h _ hb1
      _ = _ := by rw [ht2, mul_comm]

/-- The radius `S_U U^{-3Δ}` is at least `√U`, and the ellipsoid contains the unit ball. -/
theorem first_radius {d n : ℕ} {S : Type*} (hd : 1 ≤ d) {F : Level d n S} {β e E K Δ : ℝ}
    (hU : 1 ≤ F.U) (hexp : 1 / 2 ≤ β - 3 * Δ) (hS1 : F.U ^ β ≤ F.radius β e E K)
    (hS2 : HasRadiusGE (F.L β e E K) (10 * d * F.U ^ β)) :
    let r := F.radius β e E K * F.U ^ (-(3 * Δ))
    0 < r ∧ √F.U ≤ r ∧ F.U ≤ r ^ 2 ∧ HasRadiusGE (r • F.A) 1 := by
  intro r
  have hr : r = F.radius β e E K * F.U ^ (-(3 * Δ)) := rfl
  have hU0 : 0 < F.U := by linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hUr : F.U ^ (β - 3 * Δ) ≤ r := by
    rw [hr, show β - 3 * Δ = β + -(3 * Δ) by ring, Real.rpow_add hU0]
    exact mul_le_mul_of_nonneg_right hS1 (by positivity)
  have hsq : √F.U ≤ r := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hU hexp).trans hUr
  have hr0 : 0 < r := (Real.sqrt_pos.2 hU0).trans_le hsq
  have hr2 : F.U ≤ r ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    rwa [Real.sq_sqrt hU0.le] at this
  have hrad : HasRadiusGE (r • F.A) 1 := by
    have h := hS2.smul (F.U ^ (-(3 * Δ)))
    have e : F.U ^ (-(3 * Δ)) • F.L β e E K = r • F.A := by
      rw [Level.L, smul_smul, mul_comm]
    rw [e] at h
    refine h.of_le zero_le_one ?_
    have h5 : 1 ≤ F.U ^ (-(3 * Δ)) * F.U ^ β := by
      rw [← Real.rpow_add hU0]
      exact Real.one_le_rpow hU (by linarith)
    nlinarith
  exact ⟨hr0, hsq, hr2, hrad⟩

/-- **C22 from its items.** The number `N` of reductions is chosen from `β, η, g, Δ` only, the
exponent `G` of the support factor after the constants of DEC and before the loss `δ`. -/
theorem firstMomentSmaller_of (hLP : LocalPrices.Stmt) (hCC : CutCorrection.Stmt)
    (hmean : LocalPriceMeans.Stmt) (herr : TrialErrors.Stmt) (hload : TrialLoads.Stmt)
    (hdec : LevelDecay.Stmt) (hcomp : MeanComparison.Stmt) : FirstMomentSmaller.Stmt := by
  intro d 𝔟 E₀ cN β e η g Δ m₀ hd hκ hE₀ hcN hβ hm hη hη1 hΔ h1 h3 h4 hC hG
  obtain ⟨N₂, hN₂, herr⟩ := herr d 𝔟 E₀ β e η g Δ m₀ hd hκ hE₀ hβ hm hη hη1 hΔ h1 h3 h4 hC hG
  obtain ⟨N₃, hN₃, hload⟩ := hload d 𝔟 E₀ β e η g Δ m₀ hd hκ hE₀ hβ hm hη hη1 hΔ h1 h3 h4 hC hG
  set N₁ := max N₂ N₃ with hN₁
  have hN1 : 1 ≤ N₁ := hN₂.trans (le_max_left _ _)
  refine ⟨N₁ + 1, fun c E hc hE => ?_⟩
  set c' := cN c (N₁ + 1) with hc'def
  have hc' : 1 ≤ c' := by
    have := hcN.mono c hc (Nat.zero_le (N₁ + 1))
    rw [hcN.zero c hc] at this
    exact hc.trans this
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  -- the constants of DEC
  obtain ⟨s, kT, C₀, δ₁, cw, hkT, hδ₁, -, hdec⟩ := hdec d 𝔟 c' (1 / 4) (((d : ℝ) + 1) / (d - 2) + 1)
    hd hc' (by norm_num) (lt_min (by norm_num) (by linarith)) (by linarith)
  set θ₀ := ((d : ℝ) + 1) / (d - 2) + 1 with hθ₀
  have hθ₀0 : 0 ≤ θ₀ := by
    have : (0 : ℝ) < d - 2 := by linarith
    positivity
  set M := max kT θ₀ with hM
  obtain ⟨ρ, hρ⟩ := exists_isBump d
  obtain ⟨CA, hCA, hinv⟩ := exists_abs_inv_le hcomp (by omega : 1 ≤ d) s C₀
  -- the trial in one sample
  obtain ⟨k₀, cP, hcP, htrial⟩ := trial_cost_le hLP hCC (by omega : 2 ≤ d) N₁ (max 1 s.c)
    (le_max_left _ _)
  obtain ⟨G₀, hG₀, hload⟩ := hload N₁ (le_max_right _ _) c' E hc' hE
  set s₀ : ℝ := d * (k₀ + 1) with hs₀
  have hs₀0 : 0 ≤ s₀ := by positivity
  refine ⟨max G₀ (1 + s₀), hG₀.trans (le_max_left _ _), fun δ hδ => ?_⟩
  obtain ⟨C₂, hC₂, hmean⟩ := hmean d 𝔟 s c' (1 / 4) C₀ δ₁ M cw hd hc' (by norm_num) hδ₁ ρ ρ
    hρ hρ 0 0 δ le_rfl hδ
  obtain ⟨C₃, hC₃, herr⟩ := herr N₁ (le_max_left _ _) c' E hc' hE s (1 / 4) C₀ δ₁ M cw (by norm_num)
    hδ₁ ρ ρ hρ hρ cP δ (by linarith) hδ
  obtain ⟨C₄, hC₄, hload⟩ := hload s (1 / 4) C₀ δ₁ M cw (by norm_num) hδ₁ ρ ρ hρ hρ δ hδ
  -- the constants
  set DΘ : ℝ := 2 * (1 + d + CA) with hDΘ
  set C₅ : ℝ := max (C₂ + 2 * DΘ) (max C₃ C₄) with hC₅
  set Dv : ℝ := (1 + s₀ + d) ^ d with hDv
  have hDv1 : 1 ≤ Dv := one_le_pow₀ (by linarith)
  set Nk : ℝ := (Fintype.card (Option (Fin N₁ × Bool)) : ℝ) with hNk
  have hNk0 : 0 ≤ Nk := Nat.cast_nonneg _
  set κ : ℝ := cP * (Dv * 4 + Nk) with hκd
  have hκ1 : 1 ≤ κ := by nlinarith
  refine ⟨C₅ + κ, by have := le_max_left (C₂ + 2 * DΘ) (max C₃ C₄); positivity, ?_⟩
  intro n S _ _ V K hn hK hV F hF x₀ θ b r hθ
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  obtain ⟨hF', L, hL⟩ := hcN.exists_firstList hc hη.le hη1 hN1 hn hK hV hF
  obtain ⟨m, κ₀, hml, hDEC⟩ := hdec n S V K hn hK hV F hF'
  set T₀ := (2 * K) ^ kT * F.U ^ θ₀ with hT₀
  have hT1 : 1 ≤ T₀ := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h2K hkT)
    (Real.one_le_rpow hU hθ₀0)
  have hTM : T₀ ≤ (2 * K * F.U) ^ M := by
    rw [Real.mul_rpow (by linarith) hU0.le]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le hU (le_max_right _ _)) (by positivity) (by positivity)
  obtain ⟨hA, hAinv⟩ := hinv 𝔟 c' n S V K hK F m κ₀ T₀ (1 / 4) δ₁ cw hml hDEC
  -- the radius
  obtain ⟨hS1, hS2, -⟩ := hE₀.one_level β e c' E hβ hc' hE n S V K hn hK hV F hF'
  obtain ⟨hr0, hsq, hr2, hrad⟩ := first_radius (by omega : 1 ≤ d) hU
    (by nlinarith [hβ.half_lt] : 1 / 2 ≤ β - 3 * Δ) hS1 hS2
  have hrA : (r • F.A).PosDef := hA.smul hr0
  set ν := volume (ellipsoid x₀ (r • F.A)) with hν
  have hν0 : ν ≠ 0 := volume_ellipsoid_ne_zero x₀ hrA
  have hνt : ν ≠ ∞ := volume_ellipsoid_ne_top x₀ _
  have hnet : ∀ᵐ x ∂V.law, ∀ z, 1 ≤ V.weight (x z) ∧
      IsRegularCellMap F.U (max 1 s.c) (V.weight (x z)) (F.field x z) := by
    filter_upwards [hml.environment.isNetworkField] with x hx z
    exact ⟨hx.one_le_H z, (hx.regular z).mono hU0.le (hx.one_le_H z) (le_max_right _ _)
      (zero_le_one.trans (le_max_left _ _))⟩
  -- the case of a load of size one
  have hmain : ∀ b : BlockVec d, F.form b = 1 →
      ∫⁻ x, localMin F x r x₀ θ b ((2 * K) ^ max G₀ (1 + s₀)) ∂V.law ≤
        lossFactor K F.U (C₅ + κ) δ := by
    intro b hb
    obtain ⟨u₁, u₂, hu⟩ := hDEC.exists_isMinimizer b
    let X : Sample d S → CutData d n N₁ := listCut F β e E K N₁ L ρ ρ θ b u₁ u₂
    set Z := cellsMeeting (ellipsoid x₀ (((2 * K) ^ max G₀ (1 + s₀) * r) • F.A)) with hZ
    set T := supportCells k₀ θ with hTdef
    have hTmem : ∀ z ∈ T, intVec z ∈ ellipsoid x₀ ((1 + s₀) • (r • F.A)) := fun z hz =>
      intVec_mem_of_supportCells hrA hrad hθ.support k₀ hz
    have hTZ : T ⊆ Z := fun z hz => by
      refine ⟨0, fun i => by norm_num, ?_⟩
      rw [add_zero]
      have := hTmem z hz
      rw [smul_smul] at this
      refine ellipsoid_smul_subset x₀ F.A (by positivity) ?_ this
      refine mul_le_mul_of_nonneg_right ?_ hr0.le
      exact (le_two_mul_rpow hK (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le h2K (le_max_right _ _))
    -- the loads
    obtain ⟨y, j, hy, hcost⟩ := hload n S V K hn hK F m κ₀ T₀ L hml hT1 hTM hDEC hL b u₁ u₂ hb hu
      x₀ θ hθ
    -- the terms at flat price
    choose R hR hE1 hA1 using herr n S V K hn hK F m κ₀ T₀ L hml hT1 hTM hDEC hL b u₁ u₂ hb hu
      x₀ θ hθ
    -- the first two terms
    have hsm : IsSmoothAt r ((2 * K) ^ DΘ) θ :=
      hθ.isSmoothAt_rpow hK hCA hA.det_pos.ne'.isUnit hAinv (by omega)
    have hself : ∀ z : Fin d → ℤ, z ∈ latticeBox 0 z := fun z => by simp [latticeBox]
    have hP := fun z => hmean n S V K hn hK F m κ₀ T₀ hml hT1 hTM hDEC b u₁ u₂ hb hu N₁
      (fun i => (L i).L β e E K) (fun i _ => (L i).Km) r ((2 * K) ^ DΘ) θ hsq (by positivity) hsm
      z z (hself z)
    simp only [Real.rpow_zero, one_mul] at hP
    set ℓ := lossFactor K F.U C₅ δ with hℓ
    have hΘ2 : ((2 * K) ^ DΘ) ^ 2 = (2 * K) ^ (2 * DΘ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1
      push_cast
      ring
    have hl1 : lossFactor K F.U C₂ δ * ENNReal.ofReal (((2 * K) ^ DΘ) ^ 2) ≤ ℓ := by
      rw [hΘ2, lossFactor_mul_rpow hK hU0.le]
      exact lossFactor_mono hK hU0.le (le_max_left _ _)
    have hl2 : lossFactor K F.U C₂ δ * ENNReal.ofReal (((2 * K) ^ DΘ) ^ 2 * F.U / r ^ 2) ≤ ℓ := by
      refine le_trans ?_ hl1
      gcongr
      rw [mul_div_assoc]
      exact mul_le_of_le_one_right (sq_nonneg _) ((div_le_one (by positivity)).2 hr2)
    have hl3 : lossFactor K F.U C₃ δ ≤ ℓ :=
      lossFactor_mono hK hU0.le ((le_max_left _ _).trans (le_max_right _ _))
    have hl4 : lossFactor K F.U C₄ δ ≤ ℓ :=
      lossFactor_mono hK hU0.le ((le_max_right _ _).trans (le_max_right _ _))
    let p₁ : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun z x =>
      ENNReal.ofReal ((X x).firstPrice F.U (F.field x z) z)
    let p₂ : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun z x =>
      ENNReal.ofReal ((X x).localPrice F.U (F.field x z) z)
    let p₃ : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun z x =>
      ENNReal.ofReal (V.weight (x z) ^ cP * (X x).cellError z (R z x))
    let p₄ : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun z x => ENNReal.ofReal ((F.U * r ^ 2)⁻¹) *
      ENNReal.ofReal (areaNormSq (cellVolt ((X x).voltage (X x).meanPot) z))
    let q : Option (Fin N₁ × Bool) → Sample d S → ℝ≥0∞ := fun k x =>
      loadCost F x (F.U * r ^ 2)⁻¹ ((X x).load k) (y x k) (j x k)
    have m₁ : ∀ z, AEMeasurable (p₁ z) V.law := fun z => (hP z).1.1
    have m₂ : ∀ z, AEMeasurable (p₂ z) V.law := fun z => (hP z).2.1
    have m₃ : ∀ z, AEMeasurable (p₃ z) V.law := fun z => (hE1 z).1
    have m₄ : ∀ z, AEMeasurable (p₄ z) V.law := fun z => (hA1 z).1
    have i₁ : ∀ z, ∫⁻ x, p₁ z x ∂V.law ≤ ℓ := fun z => (hP z).1.2.trans hl1
    have i₂ : ∀ z, ∫⁻ x, p₂ z x ∂V.law ≤ ℓ := fun z => (hP z).2.2.trans hl2
    have i₃ : ∀ z, ∫⁻ x, p₃ z x ∂V.law ≤ ℓ := fun z => (hE1 z).2.trans hl3
    have i₄ : ∀ z, ∫⁻ x, p₄ z x ∂V.law ≤ ℓ := fun z => (hA1 z).2.trans hl3
    have mq : ∀ k, AEMeasurable (q k) V.law := fun k => (hcost k).1
    have iq : ∀ k, ∫⁻ x, q k x ∂V.law ≤ ℓ * ν := fun k =>
      (hcost k).2.trans (mul_le_mul_left hl4 _)
    have hR' : ∀ᵐ x ∂V.law, ∀ z, 0 ≤ R z x ∧ HasLipBound ((X x).residualMean z) (R z x) :=
      ae_all_iff.2 hR
    -- the bound in almost every sample
    have hpt : ∀ᵐ x ∂V.law, localMin F x r x₀ θ b ((2 * K) ^ max G₀ (1 + s₀)) ≤
        ν⁻¹ * (ENNReal.ofReal cP *
          (∑' z : T, (p₁ z x + p₂ z x + p₃ z x + p₄ z x) + ∑ k, q k x)) := by
      filter_upwards [hnet, hu.isCurrentField, hy, hR'] with x hx hcur hyx hRx
      have hX : (X x).IsAdmissible := ⟨hρ, hρ, hθ.contDiff, hθ.hasCompactSupport, hcur, fun i => by
        have hi : (i : ℕ) ≤ N₁ := by omega
        obtain ⟨g1, -⟩ := hE₀.one_level β e c' E hβ hc' hE n S V K hn hK hV (L i) (hL.level i hi)
        have g2 : 0 < (L i).U ^ β := Real.rpow_pos_of_pos (by linarith [(hL.level i hi).one_le]) _
        exact (Level.posDef_A (hL.level i hi)).smul (g2.trans_le g1),
        fun i _ => (hL.level i (by omega)).isMeanMatrix.skew⟩
      have hsub : cellsMeeting (ellipsoid x₀ (((2 * K) ^ G₀ * r) • F.A)) ⊆ Z := by
        rintro z ⟨w, hw, hz⟩
        refine ⟨w, hw, ellipsoid_smul_subset x₀ F.A (by positivity) ?_ hz⟩
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)) hr0.le
      obtain ⟨t1, t2⟩ := htrial n S F x (fun z => V.weight (x z)) hU (fun z => (hx z).1)
        (fun z => (hx z).2) (X x) hX (fun z => R z x) hRx Z (y x) (j x)
        (fun k => (hyx k).mono hsub) hTZ
      refine (localMin_le F x r x₀ θ b t1).trans ?_
      gcongr
      exact t2 _
    -- the number of cells
    have hcount : ∑' _z : T, (1 : ℝ≥0∞) ≤ ENNReal.ofReal Dv * ν :=
      tsum_cells_le hrA hrad (by linarith) T hTmem
    exact (lintegral_trial_le hcP (by linarith) hν0 hνt m₁ m₂ m₃ m₄ mq i₁ i₂ i₃ i₄ iq hcount
      hpt).trans (const_mul_lossFactor_le hK hU0.le hκ1)
  refine lintegral_localMin_le_of_form_one hF' ?_ hmain b
  filter_upwards [hnet] with x hx z
  exact ⟨(hx z).2.isNetwork, (hx z).2.isIrreducible⟩

end HDHC
