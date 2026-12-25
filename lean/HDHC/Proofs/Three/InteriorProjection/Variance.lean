module

public import HDHC.Proofs.Three.InteriorProjection.Sums
public import HDHC.Proofs.Three.UnitTestSize.Energy
public import HDHC.Proofs.Walk.MarkPairing

/-!
# The pairing of an observation with a function of the array

Helpers for `InteriorProjection.Stmt`: by `MarkPairing`, `(E[F G])² ≤ (2 / t) E[B] Σ_y E[m_y f₀(y)²
1 G_y²]` where `B` is the energy of the adjoint solution, the indicator says that the path from `y`
comes near the data, and `G_y` is the projection of `G` on the record of the path.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC.H7

open W8

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

theorem sq_variance_le [StandardBorelSpace S] {W : WalkEnv d n S} {s : WalkConst} {K U t : ℝ}
    (hd : 1 ≤ d) (hK : 1 ≤ K) (hU : 1 ≤ U) (ht : 1 ≤ t) (hW : W.IsEnvironment s K U)
    {a c : (Fin d → ℤ) → Vec d} {B : Finset (Fin d → ℤ)} (hac : ∀ z ∉ B, a z = 0 ∧ c z = 0)
    (p x₀ : Vec d) {G : Sample d S → ℝ} (hGm : Measurable G) (hG2 : MemLp G 2 W.law) :
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (ν : Measure Ξ) (_ : IsProbabilityMeasure ν)
      (P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S)
      (path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) → List (WPath d n)),
      Records W.transpose s t ν P path ∧
      (∀ y, ∀ᵐ x ∂W.law, ∀ l, ν {ξ | (path y ((P y).record ξ x)).flatten = l} =
        (W.transpose.walk t x).pathWeight y l) ∧
      ‖∫ x, W.observe U p t (.flux a c) x * G x ∂W.law‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 * t⁻¹) * ((∫⁻ x, energyTerm W U t a c x ∂W.law) *
          ∑' y : Contact d n, ∫⁻ q, ENNReal.ofReal (W.mass q.2 y) *
            ((ENNReal.ofReal (vecDot p (y.point - x₀) ^ 2) *
                (visitSet B y).indicator 1 (recPath P path y q)) *
              ENNReal.ofReal (recProj ν W.law P G y q ^ 2)) ∂ν.prod W.law) := by
  have := hW.isProbabilityMeasure
  have ht0 : 0 < t := by linarith
  have hacsupp : (Observation.flux a c).SupportedIn (B : Set (Fin d → ℤ)) := fun z hz =>
    hac z (by simpa using hz)
  obtain ⟨Ξ, mΞ, ν, pν, P, path, mz, hwalk, hrec, hpath, hmz, hlaw, hmzeq, hsq⟩ :=
    exists_flux_records hW ht0 hd a c
  refine ⟨Ξ, mΞ, ν, pν, P, path, ⟨hwalk, hrec, hpath⟩, hlaw, ?_⟩
  obtain ⟨hfin, hFobs, hpair⟩ := MarkPairing.proof d s hd n S W K U hK hU hW p x₀ t a c B ht
    B.finite_toSet hacsupp Ξ ν P (fun y w => (path y w).flatten) mz hrec hpath hmz hlaw hmzeq
    G hGm hG2
  set f₀ : Contact d n → ℝ := fun y => vecDot p (y.point - x₀) with hf₀
  set Z : Sample d S → Contact d n → WPath d n → ℝ := W.fluxMark U t a c with hZ
  -- the pairing
  have h1 : ∫ x, W.observe U p t (.flux a c) x * G x ∂W.law =
      t⁻¹ * ∑' y : (Set.univ : Set (Contact d n)), ∫ q, mz y ((P y).recordMap q) * f₀ y *
        recProj ν W.law P G y q ∂ν.prod W.law := by
    refine Eq.trans (integral_congr_ae (hFobs.mono fun x hx => ?_)) (hpair Set.univ)
    dsimp only
    rw [← hx]
  set w : Contact d n → Ξ × Sample d S → ℝ≥0∞ := fun y q =>
    ENNReal.ofReal (W.mass q.2 y) with hw
  set f : Contact d n → Ξ × Sample d S → ℝ≥0∞ := fun y q =>
    ‖Z q.2 y (recPath P path y q)‖ₑ with hf
  set g : Contact d n → Ξ × Sample d S → ℝ≥0∞ := fun y q =>
    ENNReal.ofReal |f₀ y| * (visitSet B y).indicator 1 (recPath P path y q) *
      ‖recProj ν W.law P G y q‖ₑ with hg
  have hwm : ∀ y, Measurable (w y) := fun y =>
    ((hW.measurable_mass y).comp measurable_snd).ennreal_ofReal
  have hZm : ∀ y, Measurable fun q : Ξ × Sample d S => Z q.2 y (recPath P path y q) := fun y =>
    measurable_of_countable_cases (fun q => recPath P path y q)
      (fun l => hrec y (hpath y l)) (fun l q => Z q.2 y l)
      fun l => (measurable_fluxMark hW t a c y l).comp measurable_snd
  have hfm : ∀ y, Measurable (f y) := fun y => (hZm y).enorm
  have hgm : ∀ y, Measurable (g y) := fun y =>
    ((measurable_recPath (hrec y) (hpath y) ((visitSet B y).indicator 1)).const_mul _).mul
      ((stronglyMeasurable_condExp.mono (hrec y).comap_le).measurable.enorm)
  -- the good samples
  have hgood := ae_goodSample hW
  have h2 : ∀ y : Contact d n, ‖∫ q, mz y ((P y).recordMap q) * f₀ y *
        recProj ν W.law P G y q ∂ν.prod W.law‖ₑ ≤
      ∫⁻ q, w y q * (f y q * g y q) ∂ν.prod W.law := by
    intro y
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hL : AEMeasurable (fun q => ‖mz y ((P y).recordMap q) * f₀ y *
        recProj ν W.law P G y q‖ₑ) (ν.prod W.law) :=
      ((((hmz y).comp (hrec y)).mul_const _).mul
        (stronglyMeasurable_condExp.mono (hrec y).comap_le).measurable).enorm.aemeasurable
    have hRm : Measurable fun q => w y q * (f y q * g y q) :=
      (hwm y).mul ((hfm y).mul (hgm y))
    rw [lintegral_prod_symm _ hL, lintegral_prod_symm _ hRm.aemeasurable]
    refine lintegral_mono_ae ?_
    have h3 : ∀ᵐ x ∂W.law, ∀ᵐ ξ ∂ν, mz y ((P y).recordMap (ξ, x)) =
        W.mass x y * Z x y (recPath P path y (ξ, x)) := by
      refine Measure.ae_ae_of_ae_prod
        (p := fun q : Sample d S × Ξ => mz y ((P y).recordMap q.swap) =
          W.mass q.1 y * Z q.1 y (recPath P path y q.swap)) ?_
      exact (Measure.measurePreserving_swap (μ := W.law) (ν := ν)).quasiMeasurePreserving.ae
        (hmzeq y)
    filter_upwards [h3, hlaw y, hgood] with x hx hxl hxg
    have h4 : ∀ᵐ ξ ∂ν, (W.transpose.walk t x).pathWeight y (recPath P path y (ξ, x)) ≠ 0 := by
      have h5 : ∀ l, (W.transpose.walk t x).pathWeight y l = 0 →
          ∀ᵐ ξ ∂ν, recPath P path y (ξ, x) ≠ l := by
        intro l hl
        refine measure_eq_zero_iff_ae_notMem.1 ?_
        exact (hxl l).trans hl
      have h6 : ∀ᵐ ξ ∂ν, ∀ l, (W.transpose.walk t x).pathWeight y l = 0 →
          recPath P path y (ξ, x) ≠ l := by
        refine ae_all_iff.2 fun l => ?_
        by_cases hl : (W.transpose.walk t x).pathWeight y l = 0
        · exact (h5 l hl).mono fun ξ h _ => h
        · exact Filter.Eventually.of_forall fun _ h => absurd h hl
      exact h6.mono fun ξ h h0 => h _ h0 rfl
    refine lintegral_mono_ae ?_
    filter_upwards [hx, h4] with ξ hξ hξ0
    have hmass := hxg.mass_nonneg y
    rw [hξ]
    simp only [hw, hf, hg]
    rw [enorm_mul, enorm_mul, enorm_mul, Real.enorm_eq_ofReal hmass,
      Real.enorm_eq_ofReal_abs (f₀ y), mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    by_cases hz : Z x y (recPath P path y (ξ, x)) = 0
    · rw [hz, enorm_zero, zero_mul]
      exact zero_le
    have hvis := (mark_sq_le (E := W) (s := s) hd (zero_le_one.trans hU) ht hac hxg).2.1 y _
      hξ0 hz
    rw [Set.indicator_of_mem hvis, Pi.one_apply, mul_one]
  -- Cauchy-Schwarz over the starts
  set Sf : ℝ≥0∞ := ∑' y, ∫⁻ q, w y q * f y q ^ 2 ∂ν.prod W.law with hSf
  set Sg : ℝ≥0∞ := ∑' y, ∫⁻ q, w y q * g y q ^ 2 ∂ν.prod W.law with hSg
  have h7 : ‖∫ x, W.observe U p t (.flux a c) x * G x ∂W.law‖ₑ ≤
      ENNReal.ofReal t⁻¹ * ∑' y, ∫⁻ q, w y q * (f y q * g y q) ∂ν.prod W.law := by
    rw [h1, enorm_mul, Real.enorm_eq_ofReal (inv_nonneg.2 ht0.le)]
    refine mul_le_mul' le_rfl (enorm_tsum_le_tsum_enorm.trans ?_)
    refine (ENNReal.tsum_le_tsum fun y : (Set.univ : Set (Contact d n)) => h2 y).trans_eq ?_
    exact tsum_univ fun y => ∫⁻ q, w y q * (f y q * g y q) ∂ν.prod W.law
  have h8 := sq_tsum_lintegral_le (μ := ν.prod W.law) w f g (fun y => (hwm y).aemeasurable)
    (fun y => (hfm y).aemeasurable) fun y => (hgm y).aemeasurable
  -- the energy
  have h9 : Sf ≤ ENNReal.ofReal (2 * t) * ∫⁻ x, energyTerm W U t a c x ∂W.law := by
    have hm : ∀ y, Measurable fun q => w y q * f y q ^ 2 := fun y =>
      (hwm y).mul ((hfm y).pow_const 2)
    have h10 : Sf = ∫⁻ x, ∑' y, ∫⁻ ξ, w y (ξ, x) * f y (ξ, x) ^ 2 ∂ν ∂W.law := by
      rw [lintegral_tsum fun y => (hm y).lintegral_prod_left'.aemeasurable]
      exact tsum_congr fun y => lintegral_prod_symm _ (hm y).aemeasurable
    rw [h10, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_all_iff.2 hlaw, hgood] with x hxl hxg
    refine le_trans (ENNReal.tsum_le_tsum fun y => ?_)
      (mark_sq_le (E := W) (s := s) hd (zero_le_one.trans hU) ht hac hxg).1
    have h11 := lintegral_seed_recPath (E := W.transpose) (hrec y) (hpath y) (hxl y)
      (fun l => ENNReal.ofReal (Z x y l ^ 2))
    have h13 : ∀ ξ, w y (ξ, x) * f y (ξ, x) ^ 2 =
        ENNReal.ofReal (W.mass x y) * ENNReal.ofReal (Z x y (recPath P path y (ξ, x)) ^ 2) := by
      intro ξ
      simp only [hw, hf]
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [lintegral_congr h13, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h11]
  have h12 : Sg = ∑' y : Contact d n, ∫⁻ q, ENNReal.ofReal (W.mass q.2 y) *
      ((ENNReal.ofReal (vecDot p (y.point - x₀) ^ 2) *
          (visitSet B y).indicator 1 (recPath P path y q)) *
        ENNReal.ofReal (recProj ν W.law P G y q ^ 2)) ∂ν.prod W.law := by
    refine tsum_congr fun y => lintegral_congr fun q => ?_
    have h13 : ∀ l, ((visitSet B y).indicator 1 l : ℝ≥0∞) ^ 2 = (visitSet B y).indicator 1 l :=
      fun l => by by_cases h : l ∈ visitSet B y <;> simp [h]
    simp only [hw, hg]
    rw [mul_pow, mul_pow, h13, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
      Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [← h12]
  calc ‖∫ x, W.observe U p t (.flux a c) x * G x ∂W.law‖ₑ ^ 2
      ≤ (ENNReal.ofReal t⁻¹ * ∑' y, ∫⁻ q, w y q * (f y q * g y q) ∂ν.prod W.law) ^ 2 :=
        pow_le_pow_left' h7 2
    _ ≤ ENNReal.ofReal t⁻¹ ^ 2 *
        ((ENNReal.ofReal (2 * t) * ∫⁻ x, energyTerm W U t a c x ∂W.law) * Sg) := by
        rw [mul_pow]
        exact mul_le_mul' le_rfl (h8.trans (mul_le_mul' h9 le_rfl))
    _ = ENNReal.ofReal (2 * t⁻¹) * ((∫⁻ x, energyTerm W U t a c x ∂W.law) * Sg) := by
        have h14 : ENNReal.ofReal t⁻¹ ^ 2 * ENNReal.ofReal (2 * t) =
            ENNReal.ofReal (2 * t⁻¹) := by
          rw [← ENNReal.ofReal_pow (inv_nonneg.2 ht0.le), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
        rw [← h14]
        ring

end HDHC.H7
