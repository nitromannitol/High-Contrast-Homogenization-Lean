import HDHC.Statements.Main
import HDHC.Defs.RandomScale
import HDHCAudit.Dictionary
import HDHCAudit.RandomScale

/-!
# From a law of the development to the bounds of the vocabulary

The three upper bounds are stated in `../lean` for the law of the class of the field. This file
turns their conclusion for the law of the class of the sample into `HasUpperBounds`, and the
assumptions of `HDHCAudit/RandomScale.lean` into those of `../lean` for the class of the field.
-/

open MeasureTheory

namespace HDHCAudit

variable {d : ℕ}

theorem hasUpperBounds_of_map {P : Measure (Sample d)} {X : ℝ}
    (hbound : ∀ L : ℕ, Odd L →
      HDHC.HasFiniteResponse (P.map Sample.toCoeff) (HDHC.centeredCube d L).toSet ∧
        HDHC.sampleContrast (P.map Sample.toCoeff) L - 1 ≤ X / L)
    (hlength : ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
      HDHC.sampleLength (P.map Sample.toCoeff) σ ≤ ENNReal.ofReal (X / σ)) :
    HasUpperBounds P X := by
  refine ⟨fun L hL => ?_, fun σ hσ hσ1 => ?_⟩
  · obtain ⟨hmean, hcontrast⟩ := finiteMean_and_contrast hL (hbound L hL).1
    refine ⟨hmean, ?_⟩
    rw [hcontrast]
    exact (hbound L hL).2
  · rw [homogenizationLength_eq fun L hL => (hbound L hL).1]
    exact hlength σ hσ hσ1

/-- The assumptions for a field and a scale on a probability space give those of `HDHC` for the
field of classes. -/
theorem RandomScaleAssumptions.randomScaleP123 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → Sample d} {E₀ : BlockMat d} {γ K : ℝ} {Ψ : ℝ → ℝ} {S : Ω → ℝ}
    (h : RandomScaleAssumptions P a E₀ γ K Ψ S) :
    HDHC.RandomScaleP123 P (fun ω => Sample.toCoeff (a ω)) (ofMat E₀) γ K Ψ S := by
  have := h.isProbability
  have hE := (posDef_iff E₀).1 h.posDef
  have hfield : Measurable fun ω => Sample.toCoeff (a ω) :=
    measurable_toCoeff.comp h.measurable_field
  have hmap : P.map (fun ω => Sample.toCoeff (a ω)) = (P.map a).map Sample.toCoeff :=
    (Measure.map_map measurable_toCoeff h.measurable_field).symm
  refine ⟨h.isProbability, hfield, ?_, ?_, hE.1, hE.2, h.gamma_nonneg, h.gamma_lt_one, h.one_lt_K,
    ⟨h.monotone, h.one_le, h.growth⟩, h.measurable_scale, h.scale_nonneg, fun t ht => ?_, ?_⟩
  · rw [hmap]
    exact isStationaryLaw_map h.stationary
  · rw [hmap]
    exact isUnitRangeLaw_map h.independent
  · refine ENNReal.toReal_le_of_le_ofReal ?_ (h.tail t ht)
    exact one_div_nonneg.2 (zero_le_one.trans (h.one_le t ht.le))
  · filter_upwards [h.ellipticity] with ω hω m hm Q hQ b
    obtain ⟨n, w, hw, rfl⟩ := (HDHC.isTriadicDescendant_centeredCube_iff m Q).1 hQ
    have hr : (0 : ℝ) < 3 ^ m / 3 ^ n := by positivity
    have he := hω m hm n w hw (Sum.elim b.1 b.2)
    rw [descendant, energy_eq _ hr (a ω) (Sample.toCoeff (a ω)) (field_toCoeff (a ω)),
      descendant_eq] at he
    have hratio : (3 : ℝ) ^ m / 3 ^ (m - (n : ℤ)) = 3 ^ n := by
      rw [← zpow_sub₀ (by norm_num), sub_sub_cancel, zpow_natCast]
    rw [HDHC.blockForm_responseMatrix _ _ (by positivity), blockForm_blockScale_ofMat, hratio]
    exact he

end HDHCAudit
