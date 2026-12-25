module

public import HDHC.Proofs.Walk.WalkProjection.Second
public import HDHC.Proofs.Walk.WalkProjection.Sum
public import HDHC.Proofs.Three.LayerChange.Count

/-!
# The change estimate for two coupled arrays that agree off the removed layers

Helper for node AC19c. The change estimate (6.7) is used for an infinite set of changes; the growth
condition on the masses holds almost surely. Only the two marginals of the coupling enter, and the
sum over the phases gains the factor `1 / l`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H5

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {W : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-- The masses of almost every sample grow at most polynomially. -/
theorem ae_mass_growth (hE : W.IsEnvironment s K U) (hK : 1 ≤ K) :
    ∀ᵐ x ∂W.law, ∃ (q : ℕ) (b : ℝ), ∀ z,
      faceSum z (W.mass x) ≤ b * (1 + (latticeSize z : ℝ)) ^ q := by
  have hM := W8.isMeasurableEnv hE
  obtain ⟨c, hc⟩ := W8.lintegral_wsum_rpow d s.k s (q := 1) le_rfl
  set w : (Fin d → ℤ) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (((1 + (latticeSize z : ℝ)) ^ (2 * d))⁻¹) with hw
  set f : Sample d S → ℝ≥0∞ := fun x => ∑' z, ENNReal.ofReal (W8.wsum W s.k x z) * w z with hf
  have hfm : ∀ z, Measurable fun x => ENNReal.ofReal (W8.wsum W s.k x z) * w z := fun z =>
    ((W8.measurable_wsum hM s.k z).ennreal_ofReal).mul_const _
  have hfin : ∫⁻ x, f x ∂W.law ≠ ∞ := by
    rw [hf, lintegral_tsum fun z => (hfm z).aemeasurable]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := ENNReal.ofReal ((2 * K) ^ c))
      ENNReal.ofReal_ne_top (W8.latticeSum_ne_top d)) ?_
    refine (ENNReal.tsum_le_tsum (g := fun z => ENNReal.ofReal ((2 * K) ^ c) * w z)
      fun z => ?_).trans ?_
    · rw [lintegral_mul_const _ (W8.measurable_wsum hM s.k z).ennreal_ofReal]
      refine mul_le_mul_left ?_ _
      simpa only [ENNReal.rpow_one] using hc n S W K U hK hE z
    · rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right (W8.tsum_inv_latticeSize_le d) _
  have hae := ae_lt_top (Measurable.tsum hfm) hfin
  filter_upwards [hae, hE.isNetworkField, hE.isSpeedMass] with x hx h1 h2
  set c1 : ℝ := max s.c 1 with hc1
  have hc11 : 1 ≤ c1 := le_max_right _ _
  have hc10 : 0 ≤ c1 := by linarith
  have hsm := W8.isSpeedMass_mono (c' := c1) h2 (le_max_left _ _) hc10 h1.one_le_H
  set F : ℝ := (f x).toReal with hF
  have hF0 : 0 ≤ F := ENNReal.toReal_nonneg
  refine ⟨2 * d * ⌈c1⌉₊, c1 * F ^ c1, fun z => ?_⟩
  have hb : (1 : ℝ) ≤ 1 + (latticeSize z : ℝ) := by
    have : (0 : ℝ) ≤ latticeSize z := Nat.cast_nonneg _
    linarith
  have hb0 : (0 : ℝ) < (1 + (latticeSize z : ℝ)) ^ (2 * d) := pow_pos (by linarith) _
  have hw0 : 0 ≤ W8.wsum W s.k x z := zero_le_one.trans (W8.one_le_wsum h1.one_le_H _ _)
  have hwF : W8.wsum W s.k x z ≤ F * (1 + (latticeSize z : ℝ)) ^ (2 * d) := by
    have h3 : ENNReal.ofReal (W8.wsum W s.k x z) * w z ≤ f x :=
      ENNReal.le_tsum (f := fun z => ENNReal.ofReal (W8.wsum W s.k x z) * w z) z
    have h4 := ENNReal.toReal_mono hx.ne h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw0, hw,
      ENNReal.toReal_ofReal (inv_nonneg.2 hb0.le), ← div_eq_mul_inv, div_le_iff₀ hb0] at h4
    exact h4
  refine (hsm.mass_le z _ (W8.weightBound_wsum h1.one_le_H s.k z)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc10
  refine (Real.rpow_le_rpow hw0 hwF hc10).trans ?_
  rw [Real.mul_rpow hF0 hb0.le]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hF0 _)
  rw [pow_mul (1 + (latticeSize z : ℝ)) (2 * d), ← Real.rpow_natCast
    (((1 + (latticeSize z : ℝ)) ^ (2 * d))) ⌈c1⌉₊]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hb) (Nat.le_ceil _)

/-- The product form of one term of the change estimate. -/
theorem ofReal_change_term {h₁ h₂ C L c : ℝ} (h1 : 0 < h₁) (h2 : 0 < h₂) (hC : 0 ≤ C)
    (hL : 0 ≤ L) :
    ENNReal.ofReal (h₁ ^ c * h₂ ^ c * √(C * L)) =
      (ENNReal.ofReal h₁ ^ (2 * c) * ENNReal.ofReal C) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal h₂ ^ (2 * c) * ENNReal.ofReal L) ^ (1 / 2 : ℝ) := by
  have key : ∀ {h X : ℝ}, 0 < h → 0 ≤ X →
      (ENNReal.ofReal h ^ (2 * c) * ENNReal.ofReal X) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (h ^ c * √X) := by
    intro h X hh hX
    have h3 : 0 ≤ h ^ (2 * c) := Real.rpow_nonneg hh.le _
    rw [ENNReal.ofReal_rpow_of_pos hh, ← ENNReal.ofReal_mul h3,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg h3 hX) (by norm_num),
      Real.mul_rpow h3 hX, ← Real.rpow_mul hh.le, Real.sqrt_eq_rpow]
    congr 3
    ring
  rw [key h1 hC, key h2 hL, ← ENNReal.ofReal_mul
    (mul_nonneg (Real.rpow_nonneg h1.le _) (Real.sqrt_nonneg _)), Real.sqrt_mul hC]
  congr 1
  ring

/-- **The averaged change of an observation.** `Φ` is the weighted local cost and `Ψ` the weighted
local energy; the sum over the phases of the means of `|F x₁ - F x₂|` is at most `C / l` times the
number of phases times `Σ_z (E Φ_z)^{1/2} (E Ψ_z)^{1/2}`. -/
theorem sum_coupling_le (hE : W.IsEnvironment s K U) (hK : 1 ≤ K) (hU : 0 ≤ U) {cE c1 : ℝ}
    {kE : ℕ} (hc : s.c ≤ c1) (hc11 : 1 ≤ c1)
    (hCE : ∀ (n : ℕ) (U κ₀ : ℝ) (A₁ A₂ : (Fin d → ℤ) → CellMap d n) (H₁ H₂ : (Fin d → ℤ) → ℝ)
      (m₁ m₂ : Contact d n → ℝ), IsNetworkField U c1 κ₀ A₁ H₁ → IsNetworkField U c1 κ₀ A₂ H₂ →
      IsSpeedMass c1 s.k A₁ H₁ m₁ → IsSpeedMass c1 s.k A₂ H₂ m₂ →
      ∀ O : Set (Fin d → ℤ), ContainsChanges O A₁ A₂ m₁ m₂ →
      (O.Finite ∨ ∃ (q : ℕ) (b : ℝ), ∀ z, faceSum z m₂ ≤ b * (1 + (latticeSize z : ℝ)) ^ q) →
      ∀ (t : ℝ) (p : Vec d) (B : Set (Fin d → ℤ)) (o : Observation d), 1 ≤ t → B.Finite →
        o.SupportedIn B → ∀ h₁ h₂ : (Fin d → ℤ) → ℝ,
        (∀ z, WeightBound H₁ kE z (h₁ z) ∧ WeightBound H₂ kE z (h₂ z)) →
        ENNReal.ofReal |o.value U A₂ m₂ (affineVolt κ₀ t A₂ m₂ p) (affineCorr κ₀ t A₂ m₂ p) -
            o.value U A₁ m₁ (affineVolt κ₀ t A₁ m₁ p) (affineCorr κ₀ t A₁ m₁ p)| ≤
          ENNReal.ofReal (cE * √U) * ∑' z : latticeNbhd kE O,
            ENNReal.ofReal (h₁ z ^ cE * h₂ z ^ cE *
              √((∑ z' ∈ latticeBox kE z, o.cost κ₀ U t A₁ m₁ z') *
                ∑ z' ∈ latticeBox kE z, localEnergy κ₀ t A₂ m₂ p z')))
    (p : Vec d) {t : ℝ} (ht : 1 ≤ t) {o : Observation d} {B : Finset (Fin d → ℤ)}
    (ho : o.SupportedIn B) {l : ℕ} (hl : 1 ≤ l)
    (γ : (Fin d → Fin l) → Measure (Sample d S × Sample d S))
    (hγ : ∀ a, (γ a).map Prod.fst = W.law ∧ (γ a).map Prod.snd = W.law ∧
      ∀ᵐ x ∂γ a, gridData l (fun i => ((a i : ℕ) : ℤ)) x.1 =
        gridData l (fun i => ((a i : ℕ) : ℤ)) x.2) :
    ∑ a, ∫⁻ x, ENNReal.ofReal |W.observe U p t o x.1 - W.observe U p t o x.2| ∂γ a ≤
      ENNReal.ofReal (cE * √U) *
        (((2 * (kE + s.k) + 1) ^ d * (d * l ^ (d - 1)) : ℕ) : ℝ≥0∞) *
        ∑' z, (∫⁻ x, W8.weighted W kE (2 * cE)
            (o.cost W.rateBound U t (W.field x) (W.mass x)) x z ∂W.law) ^ (1 / 2 : ℝ) *
          (∫⁻ x, W8.weighted W kE (2 * cE)
            (localEnergy W.rateBound t (W.field x) (W.mass x) p) x z ∂W.law) ^ (1 / 2 : ℝ) := by
  classical
  have hM := W8.isMeasurableEnv hE
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hc10 : 0 ≤ c1 := by linarith
  obtain ⟨Φ, hΦ⟩ : ∃ f : (Fin d → ℤ) → Sample d S → ℝ≥0∞, f = fun z x => W8.weighted W kE (2 * cE)
      (o.cost W.rateBound U t (W.field x) (W.mass x)) x z := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ f : (Fin d → ℤ) → Sample d S → ℝ≥0∞, f = fun z x => W8.weighted W kE (2 * cE)
      (localEnergy W.rateBound t (W.field x) (W.mass x) p) x z := ⟨_, rfl⟩
  have hΦz : ∀ z, ∫⁻ x, W8.weighted W kE (2 * cE)
      (o.cost W.rateBound U t (W.field x) (W.mass x)) x z ∂W.law = ∫⁻ x, Φ z x ∂W.law :=
    fun z => by rw [hΦ]
  have hΨz : ∀ z, ∫⁻ x, W8.weighted W kE (2 * cE)
      (localEnergy W.rateBound t (W.field x) (W.mass x) p) x z ∂W.law = ∫⁻ x, Ψ z x ∂W.law :=
    fun z => by rw [hΨ]
  simp only [hΦz, hΨz]
  have hΦm : ∀ z, Measurable (Φ z) := fun z => by
    rw [hΦ]
    exact W8.measurable_weighted hM _ _ (fun w => hM.cost U t o w) z
  have hΨm : ∀ z, Measurable (Ψ z) := fun z => by
    rw [hΨ]
    exact W8.measurable_weighted hM _ _ (fun w => hM.localEnergy p t w) z
  set Good : Sample d S → Prop := fun x =>
    IsNetworkField U c1 W.rateBound (W.field x) (W.weights x) ∧
      IsSpeedMass c1 s.k (W.field x) (W.weights x) (W.mass x) with hGood
  have hgood : ∀ᵐ x ∂W.law, Good x := by
    filter_upwards [hE.isNetworkField, hE.isSpeedMass] with x h1 h2
    exact ⟨W8.isNetworkField_mono h1 hc hc10, W8.isSpeedMass_mono h2 hc hc10 h1.one_le_H⟩
  set I : (Fin d → Fin l) → (Fin d → ℤ) → ℝ≥0∞ := fun a z =>
    if ∃ w ∈ latticeBox (kE + s.k) z, Removed l (fun i => ((a i : ℕ) : ℤ)) w then 1 else 0 with hI
  have hone : ∀ a, ∫⁻ x, ENNReal.ofReal |W.observe U p t o x.1 - W.observe U p t o x.2| ∂γ a ≤
      ENNReal.ofReal (cE * √U) * ∑' z, I a z *
        ((∫⁻ x, Φ z x ∂W.law) ^ (1 / 2 : ℝ) * (∫⁻ x, Ψ z x ∂W.law) ^ (1 / 2 : ℝ)) := by
    intro a
    obtain ⟨hfst, hsnd, hag⟩ := hγ a
    have hpull : ∀ {P : Sample d S → Prop}, (∀ᵐ x ∂W.law, P x) → ∀ᵐ x ∂γ a, P x.1 :=
      fun h => ae_of_ae_map measurable_fst.aemeasurable (by rwa [hfst])
    have hpull' : ∀ {P : Sample d S → Prop}, (∀ᵐ x ∂W.law, P x) → ∀ᵐ x ∂γ a, P x.2 :=
      fun h => ae_of_ae_map measurable_snd.aemeasurable (by rwa [hsnd])
    have hpt : ∀ᵐ x ∂γ a,
        ENNReal.ofReal |W.observe U p t o x.1 - W.observe U p t o x.2| ≤
          ENNReal.ofReal (cE * √U) * ∑' z, I a z *
            (Φ z x.1 ^ (1 / 2 : ℝ) * Ψ z x.2 ^ (1 / 2 : ℝ)) := by
      filter_upwards [hag, hpull hgood, hpull' hgood, hpull' (ae_mass_growth hE hK)]
        with x h0 h1 h2 h3
      set O : Set (Fin d → ℤ) := {z | ∃ w ∈ latticeBox s.k z,
        Removed l (fun i => ((a i : ℕ) : ℤ)) w} with hO
      have hCC : ContainsChanges O (W.field x.1) (W.field x.2) (W.mass x.1) (W.mass x.2) := by
        intro z hz
        have h4 : ∀ w ∈ latticeBox s.k z, x.1 w = x.2 w := fun w hw =>
          eq_of_gridData hl h0 fun h => hz ⟨w, hw, h⟩
        refine ⟨?_, fun f => hE.mass_local x.1 x.2 (z, f) h4⟩
        simp only [WalkEnv.field]
        rw [h4 z (W8.self_mem_latticeBox _ _)]
      have h := hCE n U W.rateBound (W.field x.1) (W.field x.2) (W.weights x.1) (W.weights x.2)
        (W.mass x.1) (W.mass x.2) h1.1 h2.1 h1.2 h2.2 O hCC (Or.inr h3) t p B o ht
        B.finite_toSet ho (W8.wsum W kE x.1) (W8.wsum W kE x.2)
        (fun z => ⟨W8.weightBound_wsum h1.1.one_le_H kE z,
          W8.weightBound_wsum h2.1.one_le_H kE z⟩)
      rw [abs_sub_comm]
      refine h.trans (mul_le_mul_right ?_ _)
      refine (tsum_subtype (latticeNbhd kE O) fun z => ENNReal.ofReal
        (W8.wsum W kE x.1 z ^ cE * W8.wsum W kE x.2 z ^ cE *
          √((∑ z' ∈ latticeBox kE z, o.cost W.rateBound U t (W.field x.1) (W.mass x.1) z') *
            ∑ z' ∈ latticeBox kE z,
              localEnergy W.rateBound t (W.field x.2) (W.mass x.2) p z'))).trans_le
        (ENNReal.tsum_le_tsum fun z => ?_)
      by_cases hz : z ∈ latticeNbhd kE O
      swap
      · rw [Set.indicator_of_notMem hz]
        exact zero_le
      rw [Set.indicator_of_mem hz]
      have hIz : I a z = 1 := by
        obtain ⟨v, ⟨w, hw, hr⟩, hzv⟩ := hz
        refine ite_eq_left ⟨w, ?_, hr⟩
        rw [W8.mem_latticeBox] at hw ⊢
        intro i
        have h5 := abs_sub_le (w i) (v i) (z i)
        have h6 := hw i
        have h7 := hzv i
        rw [abs_sub_comm (z i)] at h7
        push_cast
        omega
      have hm0 : ∀ {y : Sample d S}, Good y → ∀ c, 0 ≤ W.mass y c := fun hy c =>
        (contactArea_pos d n).le.trans (hy.2.area_le c)
      rw [hIz, one_mul, ofReal_change_term
        (lt_of_lt_of_le one_pos (W8.one_le_wsum h1.1.one_le_H kE z))
        (lt_of_lt_of_le one_pos (W8.one_le_wsum h2.1.one_le_H kE z))
        (Finset.sum_nonneg fun w _ => W8.cost_nonneg ht0 hU h1.1 (hm0 h1) o w)
        (Finset.sum_nonneg fun w _ => W8.localEnergy_nonneg ht0 h2.1 (hm0 h2) p w)]
      rw [hΦ, hΨ]
      exact le_rfl
    have hterm : ∀ z, Measurable fun x : Sample d S × Sample d S =>
        Φ z x.1 ^ (1 / 2 : ℝ) * Ψ z x.2 ^ (1 / 2 : ℝ) := fun z =>
      (((hΦm z).comp measurable_fst).pow_const _).mul (((hΨm z).comp measurable_snd).pow_const _)
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_tsum fun z => ((hterm z).const_mul _).aemeasurable]
    refine mul_le_mul_right (ENNReal.tsum_le_tsum fun z => ?_) _
    rw [lintegral_const_mul _ (hterm z)]
    refine mul_le_mul_right ?_ _
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (γ a) Real.HolderConjugate.two_two
      (f := fun x => Φ z x.1 ^ (1 / 2 : ℝ)) (g := fun x => Ψ z x.2 ^ (1 / 2 : ℝ))
      (((hΦm z).comp measurable_fst).pow_const _).aemeasurable
      (((hΨm z).comp measurable_snd).pow_const _).aemeasurable).trans (le_of_eq ?_)
    have hsq : ∀ y : ℝ≥0∞, (y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = y := fun y => by
      rw [← ENNReal.rpow_mul]
      norm_num
    have e1 : ∫⁻ x, Φ z x ∂W.law = ∫⁻ y, Φ z y.1 ∂γ a := by
      rw [← hfst, lintegral_map (hΦm z) measurable_fst]
    have e2 : ∫⁻ x, Ψ z x ∂W.law = ∫⁻ y, Ψ z y.2 ∂γ a := by
      rw [← hsnd, lintegral_map (hΨm z) measurable_snd]
    simp only [hsq]
    rw [e1, e2]
  refine (Finset.sum_le_sum fun a _ => hone a).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_left ?_ _
  have h1 : ∑ a, I a z = ((Finset.univ.filter fun a : Fin d → Fin l =>
      ∃ w ∈ latticeBox (kE + s.k) z, Removed l (fun i => ((a i : ℕ) : ℤ)) w).card : ℝ≥0∞) := by
    rw [hI, Finset.sum_boole]
  rw [h1]
  have h2 := card_removed_box_le (l := l) (k := kE + s.k) z
  rw [W8.card_latticeBox] at h2
  exact_mod_cast h2

end HDHC.H5
