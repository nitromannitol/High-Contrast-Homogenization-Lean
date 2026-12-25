module

public import HDHC.Proofs.Exterior.OneLevelCube.Fields
public import HDHC.Proofs.Compact.FieldBounds.Facts
public import HDHC.Proofs.Compact.FieldIdentities.Environment
public import HDHC.Proofs.Exterior.TrialMeasurable
public import HDHC.Defs.ThreeStart.Fields

/-!
# The expectations for `OneLevelCube.Stmt`

The weighted second moments of the means of the two fields, from the decay hypothesis, and the
weighted energies of the two solutions on any cell.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X4

open PairBounds

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

theorem measurable_weight_rpow (hE : E.IsEnvironment s K U) (z : Fin d → ℤ) (t : ℝ) :
    Measurable fun x => ENNReal.ofReal (E.weights x z ^ t) :=
  ((hE.measurable_weight.comp (measurable_pi_apply z)).pow_const t).ennreal_ofReal

theorem weight_rpow_le (hE : E.IsEnvironment s K U) (z : Fin d → ℤ) {t t' : ℝ} (ht : t ≤ t') :
    ∀ᵐ x ∂E.law, ENNReal.ofReal (E.weights x z ^ t) ≤ ENNReal.ofReal (E.weights x z ^ t') := by
  filter_upwards [ae_one_le_weight hE] with x hx
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (hx z) ht)

theorem lintegral_weight_le (hE : E.IsEnvironment s K U) (z : Fin d → ℤ) {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ x, ENNReal.ofReal (E.weights x z ^ t) ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ s.cH t) := by
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (lintegral_weight_rpow_le hE z ht)
  filter_upwards [ae_one_le_weight hE] with x hx
  exact (ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans_le (hx z))).symm

/-- The weighted energy of one solution on any cell. -/
theorem lintegral_weight_cellE_le [StandardBorelSpace S] (hE : E.IsEnvironment s K U)
    {u : Sample d S → Contact d n → ℝ} (hm : ∀ y, Measurable fun x => u x y)
    (hdiff : HasStationaryDiff E.law u) {t : ℝ} (ht : 0 ≤ t) {B : ℝ≥0∞}
    (hB : ∫⁻ x, E.nearWeight 0 x ^ t * ENNReal.ofReal (cellE (E.field x) 0 (u x)) ∂E.law ≤ B)
    (z : Fin d → ℤ) :
    ∫⁻ x, ENNReal.ofReal (E.weights x z ^ t) *
      ENNReal.ofReal (cellE (E.field x) z (u x)) ∂E.law ≤ B := by
  set F : Sample d S → ℝ≥0∞ := fun x => ENNReal.ofReal (E.weights x 0 ^ t) *
    ENNReal.ofReal (cellE (E.field x) 0 (u x)) with hF
  have hFm : Measurable F := (measurable_weight_rpow hE 0 t).mul
    (WalkW10.measurable_cellE hE 0 hm).ennreal_ofReal
  have h1 : ∫⁻ x, ENNReal.ofReal (E.weights x z ^ t) *
      ENNReal.ofReal (cellE (E.field x) z (u x)) ∂E.law = ∫⁻ x, F (shiftSample z x) ∂E.law := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_cellE_shift hE hdiff z] with x hx
    have hw : E.weights (shiftSample z x) 0 = E.weights x z := by
      simp [WalkEnv.weights, shiftSample]
    simp only [hF, hx, hw]
  rw [h1, lintegral_shift hE z hFm]
  refine le_trans (lintegral_mono_ae ?_) hB
  filter_upwards [ae_one_le_weight hE] with x hx
  refine mul_le_mul' ?_ le_rfl
  have h0 : (0 : ℝ) < E.weights x 0 := zero_lt_one.trans_le (hx 0)
  rw [← ENNReal.ofReal_rpow_of_pos h0]
  refine ENNReal.rpow_le_rpow ?_ ht
  have h1 := weight_le_nearWeight (E := E) x (R := 0) (w := 0) (z := 0)
    ((PotentialMoments.mem_latticeBox).2 fun i => by simp)
  have e : shiftSample (0 : Fin d → ℤ) x = x := by
    funext y
    simp [shiftSample]
  rw [e] at h1
  exact h1

variable {ρ : Vec d → ℝ} {b : BlockVec d} {u₁ u₂ : Sample d S → Contact d n → ℝ}

/-- The two fields of the minimizing pair form a measurable pair. -/
theorem isFieldPair_of (hρ : IsBump ρ) (hu₁ : ∀ y, Measurable fun x => u₁ x y)
    (hu₂ : ∀ y, Measurable fun x => u₂ x y)
    (hH : ∀ z a, Measurable fun x => E.pairCurrent U u₁ u₂ x z a) :
    IsFieldPair (fun x => vecGrad (potential b.1 (u₁ x + u₂ x)))
      (fun x => fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) where
  measF := PairFields.measurable_gradField_param (v := fun x => u₁ x + u₂ x) b.1
    fun y => (hu₁ y).add (hu₂ y)
  measJ := X5.measurable_fluxField_joint (H := E.pairCurrent U u₁ u₂) hρ b.2 hH
  intF _ := MeanPotential.locallyIntegrable_vecGrad
    (FieldRegularity.locallyLipschitz_potential b.1 _)
  intJ _ := (FieldFlux.contDiff_fluxField hρ b.2 _).continuous.locallyIntegrable

/-- The weighted second moment of the suprema of the two means over a cell, from the decay of the
means at the dyadic lengths. -/
theorem lintegral_weight_fieldSup_le (hE : E.IsEnvironment s K U) (hρ : IsBump ρ)
    (hFJ : IsFieldPair (fun x => vecGrad (potential b.1 (u₁ x + u₂ x)))
      (fun x => fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)))
    {a Λ B : ℝ} (hΛ : 1 ≤ Λ) (hker : ∀ k ≤ d, ∀ j : Fin k → Fin d,
      IsKernel 2 fun x => Λ⁻¹ * coordDeriv 1 j ρ x) (m : ℕ)
    (hdec : ∀ (χ : Vec d → ℝ), IsKernel 2 χ → ∀ (y : Vec d) (z : Fin d → ℤ),
      E.fieldMean U ρ b u₁ u₂ χ (((2 : ℝ) ^ m) • (1 : Mat d)) a y z ≤ ENNReal.ofReal B)
    (w : Fin d → ℤ) (y : Vec d) :
    ∫⁻ x, ENNReal.ofReal (E.weights x w ^ a) *
        fieldSup ρ ((2 : ℝ) ^ m) (vecGrad (potential b.1 (u₁ x + u₂ x)))
          (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) y ^ 2 ∂E.law ≤
      4 * supConst d * ENNReal.ofReal (Λ ^ 2) * ENNReal.ofReal B := by
  have := hE.isProbabilityMeasure
  refine lintegral_weight_fieldSup_sq (measurable_weight_rpow hE w a) hρ hFJ
    (one_le_pow₀ one_le_two) hΛ (fun I y' => ?_) y
  have hk := hker I.1 (Nat.le_of_lt_succ I.1.isLt) I.2
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hdec _ hk y' w)
  filter_upwards [ae_one_le_weight hE] with x hx
  have h0 : 0 ≤ E.weights x w ^ a := Real.rpow_nonneg (zero_le_one.trans (hx w)) _
  rw [← ENNReal.ofReal_mul h0]
  rfl

end HDHC.X4
