module

public import HDHC.Statements.Three.EllipsoidDecay
public import HDHC.Proofs.Three.EllipsoidDecay.Large
public import HDHC.Proofs.Three.EllipsoidDecay.Small

/-!
# The first time, ellipsoidal form

`EllipsoidDecay.Stmt`, from `StationaryOscillation`, `MassTestVariance` and `FirstDecay`, which are
hypotheses. For `U ≥ (2K)^C` the abstract iteration runs with the weights on the ellipsoids of
radius `S_U U^{7κ/16} 2^{e_i j}`; for smaller `U` all times are powers of `2K` and DEC at the time
of `FirstDecay` is moved down to `T_*`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC

namespace EllDecay

/-- DEC with larger constants and a smaller exponent of higher integrability. -/
theorem decayVoltage_mono {d n : ℕ} {S : Type*} [MeasurableSpace S] {W : WalkEnv d n S}
    [IsProbabilityMeasure W.law] {K U T₀ a C₀ C₁ δ₁ δ₂ : ℝ} {cw cw' : ℝ → ℝ → ℕ → ℝ → ℝ}
    {p : Vec d} {u : Sample d S → Contact d n → ℝ}
    (hu : IsDecayVoltage W K U T₀ a C₀ δ₁ cw p u) (hK : 1 < K) (hU : 1 ≤ U) (hδ : 0 < δ₂)
    (hδ' : δ₂ ≤ δ₁) (hC : C₀ + 1 ≤ C₁) (hC0 : 1 ≤ C₁)
    (hcw : ∀ a' r k δ, cw a' r k δ ≤ cw' a' r k δ) :
    IsDecayVoltage W K U T₀ a C₁ δ₂ cw' p u := by
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have hmono : (2 * K) ^ C₀ ≤ (2 * K) ^ C₁ :=
    Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)
  have hUδ : ∀ δ : ℝ, 0 ≤ U ^ δ := fun δ => Real.rpow_nonneg hU0.le _
  have hcw' : ∀ a' r k δ, (2 * K) ^ cw a' r k δ ≤ (2 * K) ^ cw' a' r k δ := fun a' r k δ =>
    Real.rpow_le_rpow_of_exponent_le h2K1 (hcw a' r k δ)
  refine
    { isSolution := hu.isSolution
      energy_lt_top := hu.energy_lt_top
      energy_le := fun j => (hu.energy_le j).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal hmono) _)
      decay := fun j => (hu.decay j).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg zero_le_two _))) _)
      slope_le := hu.slope_le.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hmono hU0.le)) _)
      weighted := ?_
      higher := ?_ }
  · intro a' r δ k ha' haa' hr hδ0
    obtain ⟨h1, h2⟩ := hu.weighted a' r δ k ha' haa' hr hδ0
    refine ⟨fun j => (h1 j).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _),
      h2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcw' _ _ _ _) (hUδ δ))
        (Real.rpow_nonneg zero_le_two _)
    · exact mul_le_mul_of_nonneg_right (hcw' _ _ _ _) (hUδ δ)
  · intro h0
    have hKU : 1 ≤ 2 * K * U := one_le_mul_of_one_le_of_one_le h2K1 hU
    have hpt : ∀ X : ℝ≥0∞, X ^ (1 + δ₂) ≤ 1 + X ^ (1 + δ₁) := by
      intro X
      rcases le_total X 1 with h | h
      · exact (ENNReal.rpow_le_one h (by linarith)).trans le_self_add
      · exact (ENNReal.rpow_le_rpow_of_exponent_le h (by linarith)).trans le_add_self
    refine (lintegral_mono fun x => hpt _).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
    refine (add_le_add le_rfl (hu.higher h0)).trans ?_
    have hx0 : 0 ≤ (2 * K * U) ^ C₀ := Real.rpow_nonneg (by linarith) _
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hx0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2KU : 2 ≤ 2 * K * U := h2K.trans (le_mul_of_one_le_right h2K0.le hU)
    have h3 : (1 : ℝ) ≤ (2 * K * U) ^ (C₁ - 1) := Real.one_le_rpow hKU (by linarith)
    have h4 : (2 * K * U) ^ C₀ ≤ (2 * K * U) ^ (C₁ - 1) :=
      Real.rpow_le_rpow_of_exponent_le hKU (by linarith)
    have h5 : (2 * K * U) ^ C₁ = (2 * K * U) ^ (C₁ - 1) * (2 * K * U) := by
      nth_rewrite 3 [← Real.rpow_one (2 * K * U)]
      rw [← Real.rpow_add (by linarith)]
      ring_nf
    have h6 := mul_le_mul_of_nonneg_left h2KU
      (show (0 : ℝ) ≤ (2 * K * U) ^ (C₁ - 1) by linarith)
    rw [h5]
    linarith

end EllDecay

/-- AC18e, DEC at the first time, from `StationaryOscillation`, `MassTestVariance` and
`FirstDecay`. -/
theorem EllipsoidDecay.proof_of (hosc : StationaryOscillation.Stmt) (hvar : MassTestVariance.Stmt)
    (hfd : FirstDecay.Stmt) : EllipsoidDecay.Stmt := by
  intro d 𝔟 E₀ β e m₀ c E M hstd s κ a hκ0 _ ha0 ha1
  obtain ⟨Cs, C₁, δ₁, cw₁, h1, h1', hL⟩ :=
    EllDecay.exists_large hosc hvar hfd d 𝔟 E₀ β e m₀ c E M hstd s κ a hκ0 ha0 ha1
  obtain ⟨C₂, δ₂, cw₂, h2, -, hS⟩ :=
    EllDecay.exists_small hfd d 𝔟 E₀ β e m₀ c E M hstd s κ a hκ0 ha0 ha1 Cs
  obtain ⟨C, hC1, hC2, hC0⟩ : ∃ C : ℝ, C₁ + 1 ≤ C ∧ C₂ + 1 ≤ C ∧ 1 ≤ C := by
    have h3 := le_max_left (max C₁ C₂) 0
    have h4 := le_max_right (max C₁ C₂) 0
    have h5 := le_max_left C₁ C₂
    have h6 := le_max_right C₁ C₂
    exact ⟨max (max C₁ C₂) 0 + 1, by linarith, by linarith, by linarith⟩
  refine ⟨C, min δ₁ δ₂, fun a' r k δ => max (cw₁ a' r k δ) (cw₂ a' r k δ), lt_min h1 h2,
    (min_le_left _ _).trans h1', ?_⟩
  intro n S _ _ V K hn hK F m κ₀ hm T₀ hT hT' W hW p
  have hU := hm.level.one_le
  have hE : W.IsEnvironment s K F.U := by
    rcases hW with rfl | rfl
    · exact hm.environment
    · exact (EnvironmentTranspose.proof d n s S _ K F.U hm.environment).1
  have := hE.isProbabilityMeasure
  by_cases hc : (2 * K) ^ Cs ≤ F.U
  · obtain ⟨u, hu⟩ := hL n S V K hn hK F m κ₀ hm hc T₀ hT hT' W hW p
    exact ⟨u, EllDecay.decayVoltage_mono hu hK hU (lt_min h1 h2) (min_le_left _ _) hC1 hC0
      fun _ _ _ _ => le_max_left _ _⟩
  · obtain ⟨u, hu⟩ := hS n S V K hn hK F m κ₀ hm (le_of_not_ge hc) T₀ hT hT' W hW p
    exact ⟨u, EllDecay.decayVoltage_mono hu hK hU (lt_min h1 h2) (min_le_right _ _) hC2 hC0
      fun _ _ _ _ => le_max_right _ _⟩

end HDHC
