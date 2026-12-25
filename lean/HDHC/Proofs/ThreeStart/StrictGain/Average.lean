module

public import HDHC.Proofs.ThreeStart.StrictGain.Monomials
public import HDHC.Proofs.ThreeStart.StrictGain.Stationary
public import HDHC.Proofs.ThreeStart.StrictGain.Tiles

/-!
# The average of the flux defect over a finite set of cells

Step 6 of the proof of `StrictGain.Stmt`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.StrictGain

variable {n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv 3 n S} {s : WalkConst} {K U : ℝ}

/-- `⨍_Q F_C(w)` for the matrix `D₀`. -/
@[expose] noncomputable def avgFlux (E : WalkEnv 3 n S) (U : ℝ) (D₀ : Mat 3)
    (w : Sample 3 S → Contact 3 n → ℝ) (Q : Finset (Fin 3 → ℤ)) (x : Sample 3 S) : Vec 3 :=
  (Q.card : ℝ)⁻¹ • ∑ z ∈ Q, fluxDefect U D₀ (E.field x z) (cellVolt (w x) z)

theorem measurable_avgFlux_apply (hE : E.IsEnvironment s K U) (D₀ : Mat 3)
    {w : Sample 3 S → Contact 3 n → ℝ} (hw : ∀ y, Measurable fun x => w x y)
    (Q : Finset (Fin 3 → ℤ)) (i : Fin 3) :
    Measurable fun x => avgFlux E U D₀ w Q x i := by
  have h1 : ∀ z, Measurable fun x : Sample 3 S =>
      fluxDefect U D₀ (E.map (x z)) (cellVolt (w x) z) i := by
    intro z
    have h3 := (measurable_fluxDefect_map hE D₀ i).comp (measurable_cellPair hw z)
    exact h3
  have h2 : Measurable fun x : Sample 3 S => (Q.card : ℝ)⁻¹ *
      ∑ z ∈ Q, fluxDefect U D₀ (E.map (x z)) (cellVolt (w x) z) i :=
    (Finset.measurable_sum Q fun z _ => h1 z).const_mul _
  have h : (fun x => avgFlux E U D₀ w Q x i) = fun x => (Q.card : ℝ)⁻¹ *
      ∑ z ∈ Q, fluxDefect U D₀ (E.map (x z)) (cellVolt (w x) z) i := by
    funext x
    rw [avgFlux, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rfl
  rw [h]
  exact h2

theorem measurable_avgFlux (hE : E.IsEnvironment s K U) (D₀ : Mat 3)
    {w : Sample 3 S → Contact 3 n → ℝ} (hw : ∀ y, Measurable fun x => w x y)
    (Q : Finset (Fin 3 → ℤ)) :
    Measurable fun x => ENNReal.ofReal (vecNormSq (avgFlux E U D₀ w Q x)) := by
  have h := measurable_avgFlux_apply hE D₀ hw Q
  refine Measurable.ennreal_ofReal ?_
  exact Finset.measurable_sum Finset.univ fun i _ => (h i).mul (h i)

theorem ofReal_average {ι : Type*} (Q : Finset ι) (hQ : Q.Nonempty) {f : ι → ℝ}
    (hf : ∀ i ∈ Q, 0 ≤ f i) :
    ENNReal.ofReal ((Q.card : ℝ)⁻¹ * ∑ i ∈ Q, f i) =
      (Q.card : ℝ≥0∞)⁻¹ * ∑ i ∈ Q, ENNReal.ofReal (f i) := by
  have h : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos h, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg hf]

/-- The average of equal numbers. -/
theorem average_le {ι : Type*} (Q : Finset ι) (hQ : Q.Nonempty) {f : ι → ℝ≥0∞} {b : ℝ≥0∞}
    (hf : ∀ i ∈ Q, f i ≤ b) : (Q.card : ℝ≥0∞)⁻¹ * ∑ i ∈ Q, f i ≤ b := by
  refine (mul_le_mul_right (Finset.sum_le_card_nsmul Q f b hf) _).trans_eq ?_
  rw [nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by simpa using hQ.ne_empty)
    (ENNReal.natCast_ne_top _), one_mul]

theorem lintegral_average {ι : Type*} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Q : Finset ι) (hQ : Q.Nonempty) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, (Q.card : ℝ≥0∞)⁻¹ * ∑ i ∈ Q, f i x ∂μ =
      (Q.card : ℝ≥0∞)⁻¹ * ∑ i ∈ Q, ∫⁻ x, f i x ∂μ := by
  have h : (Q.card : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by simpa using hQ.ne_empty)
  rw [lintegral_const_mul' _ _ h, lintegral_finsetSum _ fun i _ => hf i]

/-- `|⨍ G|² ≤ ⨍ |G|²`. -/
theorem vecNormSq_average_le {ι : Type*} (Q : Finset ι) (hQ : Q.Nonempty) (F : ι → Vec 3) :
    vecNormSq ((Q.card : ℝ)⁻¹ • ∑ z ∈ Q, F z) ≤ (Q.card : ℝ)⁻¹ * ∑ z ∈ Q, vecNormSq (F z) := by
  have h : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have h1 := vecNormSq_sum_smul_le Q (fun _ => (Q.card : ℝ)⁻¹) F
  have h2 : |(Q.card : ℝ)⁻¹| = (Q.card : ℝ)⁻¹ := abs_of_nonneg (by positivity)
  simp only [h2, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ h.ne', one_mul] at h1
  rwa [Finset.smul_sum, Finset.mul_sum]

end HDHC.StrictGain
