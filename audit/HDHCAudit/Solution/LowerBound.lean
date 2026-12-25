import HDHCAudit.Dictionary.Fields
import HDHC.Proofs.LowerBound.Main

/-!
# Solution: the lower bound

The development gives a class of fields that is invariant under the integer translations, with its
point mass. The statement asks for a field that is invariant at every point. If `f` represents the
class, `x ↦ f (x - ⌊x⌋)`, coordinate by coordinate, is such a field: it has period one everywhere,
and it is equal to `f` almost everywhere because there are countably many translations.
-/

open MeasureTheory Set Matrix

namespace HDHCAudit

variable {d : ℕ}

/-- An invariant class has a representative of period one at every point. -/
theorem exists_periodic_sample (a : HDHC.CoeffSpace d)
    (ha : ∀ z : Fin d → ℤ, HDHC.translateCoeff z a = a) :
    ∃ s : Sample d, Sample.toCoeff s = a ∧ ∀ z : Fin d → ℤ, translate z s = s := by
  have hper : ∀ᵐ x : HDHC.Vec d, ∀ z : Fin d → ℤ, a.field (x + HDHC.intVec z) = a.field x := by
    refine ae_all_iff.2 fun z => ?_
    have h := HDHC.translateField_ae z a.1
    have h1 : HDHC.translateField z a.1 = a.1 := congrArg Subtype.val (ha z)
    rw [h1] at h
    exact h.mono fun x hx => hx.symm
  have hfr : ∀ᵐ x : HDHC.Vec d, a.field (fun i => Int.fract (x i)) = a.field x := by
    filter_upwards [hper] with x hx
    have h : (fun i => Int.fract (x i)) = x + HDHC.intVec fun i => -⌊x i⌋ := by
      funext i
      simp [HDHC.intVec, Int.fract, sub_eq_add_neg]
    rw [h]
    exact hx _
  have hae : ∀ᵐ y : Space d, a.field (fun i => Int.fract (y i)) = a.field y.ofLp :=
    (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae hfr
  have hs : IsSample fun y : Space d => a.field fun i => Int.fract (y i) := by
    refine ⟨fun i j => (measurable_field_entry a i j).comp (measurable_pi_iff.2 fun k =>
      measurable_fract.comp ((measurable_pi_apply k).comp
        (PiLp.volume_preserving_ofLp (Fin d)).measurable)), ?_, fun R => ?_⟩
    · filter_upwards [(isSample_field a).posDef, hae] with y h1 h2
      rw [h2]
      exact h1
    · obtain ⟨M, hM⟩ := (isSample_field a).bounded R
      refine ⟨M, ?_⟩
      filter_upwards [hM, hae] with y h1 h2 hR
      rw [h2]
      exact h1 hR
  refine ⟨⟨_, hs⟩, Subtype.ext (AEEqFun.ext ?_), fun z => Subtype.ext (funext fun y => ?_)⟩
  · filter_upwards [field_toCoeff ⟨_, hs⟩, hfr] with x h1 h2
    exact h1.trans h2
  · exact congrArg a.field (funext fun i => Int.fract_add_intCast (y i) (z i))

private theorem measurable_translate (z : Fin d → ℤ) : Measurable (translate (d := d) z) := by
  intro A hA
  obtain ⟨B, hB, rfl⟩ := exists_preimage hA
  have h : translate z ⁻¹' (Sample.toCoeff ⁻¹' B) =
      Sample.toCoeff ⁻¹' (HDHC.translateCoeff z ⁻¹' B) := by
    ext s
    simp only [mem_preimage, toCoeff_translate]
  rw [h]
  exact measurable_toCoeff (HDHC.measurable_translateCoeff z hB)

private theorem restrictionSigma_le (U : Set (Space d)) :
    restrictionSigma U ≤ restrictionSigma univ :=
  iSup_le fun φ => iSup_le fun h => iSup_le fun i => iSup_le fun j =>
    le_iSup_of_le φ (le_iSup_of_le ⟨h.1, h.2.1, subset_univ _⟩
      (le_iSup_of_le i (le_iSup_of_le j le_rfl)))

private theorem indep_dirac (s : Sample d) (U V : Set (Space d)) :
    ProbabilityTheory.Indep (restrictionSigma U) (restrictionSigma V) (Measure.dirac s) := by
  rw [ProbabilityTheory.Indep_iff]
  intro A B hA hB
  have hA' : MeasurableSet A := restrictionSigma_le U A hA
  have hB' : MeasurableSet B := restrictionSigma_le V B hB
  rw [Measure.dirac_apply' s (hA'.inter hB'), Measure.dirac_apply' s hA',
    Measure.dirac_apply' s hB', inter_indicator_one]
  rfl

/-- The lower bound, `r:1.2`. -/
theorem lowerBound (d : ℕ) (hd : 2 ≤ d) (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ < 1) (K : ℝ) (hK : 1 < K)
    (ϖ : ℝ) (hϖ : 3 ≤ ϖ) :
    ∃ (a : Sample d) (E₀ : BlockMat d) (Ψ : ℝ → ℝ) (S : Sample d → ℝ),
      (∀ z : Fin d → ℤ, translate z a = a) ∧
      Assumptions (Measure.dirac a) E₀ γ K Ψ S ∧
      refContrast E₀ = ϖ ∧
      ∀ L : ℕ, Odd L → IsFiniteMean (Measure.dirac a) L ∧
        ϖ / (128 * L) ≤ sampleContrast (Measure.dirac a) L - 1 := by
  obtain ⟨a, ha, E, Ψ, S, hP, hθ, hL⟩ := HDHC.LowerBound.proof d hd γ hγ hγ1 K hK ϖ hϖ
  obtain ⟨s, rfl, hs⟩ := exists_periodic_sample a ha
  have hmap : (Measure.dirac s).map Sample.toCoeff = Measure.dirac (Sample.toCoeff s) :=
    Measure.map_dirac' measurable_toCoeff s
  rw [← hmap] at hP hL
  have hE : (toMat E).PosDef :=
    (posDef_iff (toMat E)).2 ⟨hP.coarse.E₀_isSymm, hP.coarse.E₀_posDef⟩
  have hS : Measurable fun u => S (Sample.toCoeff u) :=
    hP.coarse.measurable_S.comp measurable_toCoeff
  refine ⟨s, toMat E, Ψ, fun u => S (Sample.toCoeff u), hs, ?_, ?_, fun L hodd => ?_⟩
  · refine ⟨inferInstance, fun z => ⟨measurable_translate z, ?_⟩,
      fun U V _ _ _ => indep_dirac s U V, hE, hP.coarse.γ_nonneg, hP.coarse.γ_lt_one,
      hP.coarse.one_lt_K, hP.coarse.isGauge.monotone, hP.coarse.isGauge.one_le,
      hP.coarse.isGauge.growth, hS, fun u => hP.coarse.S_nonneg _, fun t ht => ?_, ?_⟩
    · rw [Measure.map_dirac' (measurable_translate z), hs z]
    · have h := hP.coarse.tail t ht
      rw [Measure.real, Measure.map_apply measurable_toCoeff
        (measurableSet_lt measurable_const hP.coarse.measurable_S)] at h
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
        (one_div_nonneg.2 (zero_le_one.trans (hP.coarse.isGauge.one_le t ht.le)))).2 h
    · filter_upwards [ae_of_ae_map measurable_toCoeff.aemeasurable hP.coarse.bound]
        with u hu m hm n w hw b
      have hr : (0 : ℝ) < 3 ^ m / 3 ^ n := by positivity
      have h := hu m hm ⟨fun i => (3 : ℝ) ^ (m - n) * w i, (3 : ℝ) ^ (m - n)⟩
        ((HDHC.isTriadicDescendant_centeredCube_iff m _).2 ⟨n, w, hw, rfl⟩) (toLoad b)
      have hratio : (3 : ℝ) ^ m / 3 ^ (m - (n : ℤ)) = 3 ^ n := by
        rw [← zpow_sub₀ (by norm_num), sub_sub_cancel, zpow_natCast]
      have hb : Sum.elim (toLoad b).1 (toLoad b).2 = b := Sum.elim_comp_inl_inr b
      have hR : HDHC.blockForm (HDHC.blockScale (((3 : ℝ) ^ n) ^ γ) E) (toLoad b) =
          ((3 : ℝ) ^ n) ^ γ * (b ⬝ᵥ toMat E *ᵥ b) := by
        have h' := blockForm_blockScale_ofMat (((3 : ℝ) ^ n) ^ γ) (toMat E) (toLoad b)
        rwa [ofMat_toMat, hb] at h'
      rw [HDHC.blockForm_responseMatrix _ _ (by positivity), hratio, hR] at h
      rw [descendant, energy_eq _ hr u (Sample.toCoeff u) (field_toCoeff u), descendant_eq]
      exact h
  · rw [refContrast_eq hE, ofMat_toMat]
    exact hθ
  · have h := hL L hodd
    refine ⟨(isFiniteMean_iff _ hodd.pos).2 h.1, ?_⟩
    rw [sampleContrast_eq hodd.pos h.1]
    exact h.2

end HDHCAudit
