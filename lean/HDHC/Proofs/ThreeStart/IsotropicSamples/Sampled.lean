module

public import HDHC.Proofs.ThreeStart.IsotropicSamples.Scalar

/-!
# Isotropic averages: one sampled component

Target `IsotropicSamples.Stmt`. One component of one of the two samples: it is bounded by the
weighted energy of the cell, stationary, and its average against the weights is a flux observation.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.IsotropicT1

variable {n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv 3 n S} {s : WalkConst}
  {K U cS : ℝ}

/-- `H_z^{c} E_z(v)`. -/
@[expose] noncomputable def wEnergy (E : WalkEnv 3 n S) (cS : ℝ)
    (v : Sample 3 S → Contact 3 n → ℝ) (z : Fin 3 → ℤ) (x : Sample 3 S) : ℝ≥0∞ :=
  ENNReal.ofReal (E.weights x z) ^ cS * ENNReal.ofReal (cellE (E.field x) z (v x))

theorem measurable_weight_rpow (hE : E.IsEnvironment s K U) (cS : ℝ) (z : Fin 3 → ℤ) :
    Measurable fun x : Sample 3 S => ENNReal.ofReal (E.weights x z) ^ cS :=
  ((hE.measurable_weight.comp (measurable_pi_apply z)).ennreal_ofReal).pow_const cS

theorem measurable_wEnergy (hE : E.IsEnvironment s K U) (cS : ℝ)
    {v : Sample 3 S → Contact 3 n → ℝ} (hv : ∀ y, Measurable fun x => v x y) (z : Fin 3 → ℤ) :
    Measurable (wEnergy E cS v z) :=
  (measurable_weight_rpow hE cS z).mul (measurable_cellE hE.measurable_map hv z).ennreal_ofReal

theorem lqNorm_wEnergy_shift (hE : E.IsEnvironment s K U) (cS : ℝ)
    {v : Sample 3 S → Contact 3 n → ℝ} (hv : ∀ y, Measurable fun x => v x y)
    (hvs : HasStationaryDiff E.law v) (z : Fin 3 → ℤ) (q : ℝ) :
    lqNorm q (wEnergy E cS v z) E.law = lqNorm q (wEnergy E cS v 0) E.law := by
  have hm : Measurable fun x => wEnergy E cS v 0 x ^ q :=
    (measurable_wEnergy hE cS hv 0).pow_const q
  rw [lqNorm, lqNorm, ← lintegral_shift hE z hm]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [cellVolt_shift (E := E) (by norm_num) hvs z, hE.isNetworkField] with x hx hnet
  obtain ⟨κ, hκ⟩ := hx
  have h1 : cellE (E.field x) z (v x) =
      cellE (E.field (shiftSample z x)) 0 (v (shiftSample z x)) := by
    simp only [cellE]
    rw [field_shift, hκ, energy_add_const (hnet.regular z).isNetwork]
  simp only [wEnergy, h1, weights_shift]

/-- One component of one of the two samples. -/
structure Sampled (E : WalkEnv 3 n S) (U cS : ℝ) (u₀ : Sample 3 S → Contact 3 n → ℝ)
    (F : Finset (Fin 3 → ℤ)) (θ : (Fin 3 → ℤ) → ℝ) where
  Y : Sample 3 S → (Contact 3 n → ℝ) → (Fin 3 → ℤ) → ℝ
  m : ℝ
  ad : (Fin 3 → ℤ) → Vec 3
  cd : (Fin 3 → ℤ) → Vec 3
  bound : ∀ᵐ x ∂E.law, ∀ w z, ENNReal.ofReal (Y x w z ^ 2) ≤
    ENNReal.ofReal (cS * U) * (ENNReal.ofReal (E.weights x z) ^ cS *
      ENNReal.ofReal (cellE (E.field x) z w))
  meas : ∀ v : Sample 3 S → Contact 3 n → ℝ, (∀ y, Measurable fun x => v x y) →
    ∀ z, Measurable fun x => Y x (v x) z
  stationary : ∀ z, ∫ x, Y x (u₀ x) z ∂E.law = ∫ x, Y x (u₀ x) 0 ∂E.law
  mean : ∫ x, Y x (u₀ x) 0 ∂E.law = m
  observe : ∀ x w, ∑ z ∈ F, θ z * Y x w z = √U * Observation.fluxValue U (E.field x) ad cd w
  support : ∀ z ∉ F, ad z = 0 ∧ cd z = 0
  norm : ∀ z, vecNormSq (ad z) + vecNormSq (cd z) = θ z ^ 2

namespace Sampled

variable {u₀ : Sample 3 S → Contact 3 n → ℝ} {F : Finset (Fin 3 → ℤ)} {θ : (Fin 3 → ℤ) → ℝ}

/-- The squared deviation of the average from its mean. -/
@[expose] noncomputable def dev (c : Sampled E U cS u₀ F θ) (x : Sample 3 S) : ℝ≥0∞ :=
  ENNReal.ofReal ((∑ z ∈ F, θ z * (c.Y x (u₀ x) z - c.m)) ^ 2)

theorem measurable_dev (c : Sampled E U cS u₀ F θ) (hu : ∀ y, Measurable fun x => u₀ x y) :
    Measurable c.dev :=
  ((Finset.measurable_sum F fun z _ => ((c.meas u₀ hu z).sub_const _).const_mul _).pow_const 2
    ).ennreal_ofReal

theorem lqNorm_sample (c : Sampled E U cS u₀ F θ) (hE : E.IsEnvironment s K U) {q : ℝ}
    (hq : 1 ≤ q) {v : Sample 3 S → Contact 3 n → ℝ} (hv : ∀ y, Measurable fun x => v x y)
    (hvs : HasStationaryDiff E.law v) (z : Fin 3 → ℤ) :
    lqNorm q (fun x => ENNReal.ofReal (c.Y x (v x) z ^ 2)) E.law ≤
      ENNReal.ofReal (cS * U) * lqNorm q (wEnergy E cS v 0) E.law := by
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans_le hq
  refine (lqNorm_mono_ae (g := fun x => ENNReal.ofReal (cS * U) * wEnergy E cS v z x)
    (c.bound.mono fun x hx => hx (v x) z) hq0.le).trans ?_
  rw [lqNorm_const_mul (measurable_wEnergy hE cS hv z) _ hq0,
    lqNorm_wEnergy_shift hE cS hv hvs z q]

theorem lqNorm_dev (c : Sampled E U cS u₀ F θ) (hE : E.IsEnvironment s K U)
    (hu₀m : ∀ y, Measurable fun x => u₀ x y) (hstat : HasStationaryDiff E.law u₀)
    {Θ : ℝ} (hθ1 : ∑ z ∈ F, |θ z| ≤ Θ) {q : ℝ} (hq : 1 ≤ q)
    (hfin : lqNorm q (wEnergy E cS u₀ 0) E.law ≠ ∞) :
    lqNorm q c.dev E.law ≤
      ENNReal.ofReal (4 * Θ ^ 2 * cS * U) * lqNorm q (wEnergy E cS u₀ 0) E.law := by
  have := hE.isProbabilityMeasure
  have Ym : ∀ z, Measurable fun x => c.Y x (u₀ x) z := c.meas u₀ hu₀m
  have hGz : ∀ z, lqNorm q (fun x => ENNReal.ofReal (c.Y x (u₀ x) z ^ 2)) E.law ≤
      ENNReal.ofReal (cS * U) * lqNorm q (wEnergy E cS u₀ 0) E.law := fun z =>
    c.lqNorm_sample hE hq hu₀m hstat z
  have hGtop : ENNReal.ofReal (cS * U) * lqNorm q (wEnergy E cS u₀ 0) E.law ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hm : ENNReal.ofReal (c.m ^ 2) ≤
      ENNReal.ofReal (cS * U) * lqNorm q (wEnergy E cS u₀ 0) E.law := by
    have hm2 : Measurable fun x => ENNReal.ofReal (c.Y x (u₀ x) 0 ^ 2) :=
      ((Ym 0).pow_const 2).ennreal_ofReal
    have h1 := (lintegral_le_lqNorm (μ := E.law) hm2 hq).trans (hGz 0)
    have h2 : Integrable (fun x => c.Y x (u₀ x) 0 ^ 2) E.law := by
      refine ⟨((Ym 0).pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg _)]
      exact h1.trans_lt hGtop.lt_top
    have h3 : MemLp (fun x => c.Y x (u₀ x) 0) 2 E.law :=
      (memLp_two_iff_integrable_sq (Ym 0).aestronglyMeasurable).2 h2
    have h4 := sq_integral_le h3
    rw [c.mean] at h4
    refine (ENNReal.ofReal_le_ofReal h4).trans ?_
    rwa [ofReal_integral_eq_lintegral_ofReal h2
      (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  have h1 := lqNorm_centred_le (μ := E.law) F θ (Y := fun z x => c.Y x (u₀ x) z) (Θ := Θ)
    (m := c.m) (G := ENNReal.ofReal (cS * U) * lqNorm q (wEnergy E cS u₀ 0) E.law) hθ1 Ym hq
    (fun z _ => hGz z) hm
  refine h1.trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

end Sampled

end HDHC.IsotropicT1
