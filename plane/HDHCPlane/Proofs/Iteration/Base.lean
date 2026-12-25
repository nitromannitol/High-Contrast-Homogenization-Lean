import HDHC.Defs.SanityField
import HDHC.Proofs.Foundation.ContrastMinimizers.Quotient
import HDHCPlane.Statements.Kernel.AverageMeasurable
import HDHCPlane.Statements.Iteration.Base
import HDHCPlane.Proofs.Kernel.AverageBounds

/-!
# Lemma `l:base`: proof of `Base.Stmt`

The `L^p(Ω)` norm of the bound `l:avg` (iv), with (D3) and stationarity. The measurability of the
averages is `AverageMeasurable.Stmt` (S20).
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

namespace P8

/-- The operator norm of a matrix whose entries are measurable on `Ω₀`. -/
theorem aestronglyMeasurable_opNorm_of_indicator {P : Measure (CoeffSpace 2)}
    {Ω : Set (CoeffSpace 2)} (hΩ : ∀ᵐ a ∂P, a ∈ Ω) (F : CoeffSpace 2 → Mat 2)
    (h : ∀ j i, Measurable (Ω.indicator fun a => F a j i)) :
    AEStronglyMeasurable (fun a => opNorm (F a)) P := by
  have h1 : Measurable (fun a => (fun j i => Ω.indicator (fun a => F a j i) a :
      Fin 2 → Fin 2 → ℝ)) :=
    measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun i => h j i
  have h2 : Continuous (fun A : Fin 2 → Fin 2 → ℝ => opNorm (d := 2) A) := F4.continuous_opNorm
  refine (h2.measurable.comp h1).aestronglyMeasurable.congr ?_
  filter_upwards [hΩ] with a ha
  refine congrArg opNorm ?_
  funext j i
  simp [Set.indicator, ha]

/-- The `L^p` norm of `𝒳(n)²`, from (D3) and stationarity. -/
theorem eLpNorm_sq_translate_le {c : Consts} {M : ℝ≥0∞ → ℝ} {Λ : ℝ}
    {P : Measure (CoeffSpace 2)} {D : HomData} (h : IsHomLaw c M Λ P D) (n : Fin 2 → ℤ)
    {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ∞) :
    eLpNorm (fun a => D.X (translateCoeff n a) ^ 2) p P ≤
      ENNReal.ofReal (M (2 * p) * Λ ^ c.m) ^ 2 := by
  have hst := h.isStationary n
  have hτ : AEMeasurable (translateCoeff n) P := (measurable_translateCoeff n).aemeasurable
  have hX : eLpNorm (fun a => D.X (translateCoeff n a)) (2 * p) P = eLpNorm D.X (2 * p) P := by
    conv_rhs => rw [← hst]
    exact (eLpNorm_map_measure (by rw [hst]; exact h.measurable_X.aestronglyMeasurable) hτ).symm
  have hXm : AEStronglyMeasurable (fun a => D.X (translateCoeff n a)) P :=
    (h.measurable_X.comp_aemeasurable hτ).aestronglyMeasurable
  have h2p : 2 * p ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hp'
  have h12p : 1 ≤ 2 * p := by
    calc (1 : ℝ≥0∞) ≤ 2 * 2 := by norm_num
      _ ≤ 2 * p := by gcongr
  have hmom := h.moment_X (2 * p) h12p h2p
  have e := eLpNorm_norm_rpow (μ := P) (fun a => D.X (translateCoeff n a)) (p := p) (q := 2) hXm
    (by norm_num)
  have e2 : (fun a => D.X (translateCoeff n a) ^ 2) =
      fun a => ‖D.X (translateCoeff n a)‖ ^ (2 : ℝ) := by
    ext a
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [e2, e, show p * ENNReal.ofReal 2 = 2 * p by rw [mul_comm]; norm_num, hX, ENNReal.rpow_two]
  gcongr

end P8

open P8 in
/-- S21, from S20. -/
theorem Base.proof_of (hM : AverageMeasurable.Stmt) : Base.Stmt := by
  intro c hc
  obtain ⟨m, C, hC, hA⟩ := AverageBounds.proof c hc
  refine ⟨m + 2 * c.m, fun M p hp hp' => ?_⟩
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨2 * C * |M (2 * p)| ^ 2 + 1,
    le_add_of_nonneg_left (by positivity), fun Λ P D h y r hr => ?_⟩
  have hP := h.isProbabilityMeasure
  obtain ⟨a₀, ha₀⟩ := h.ae_mem.exists
  have hΛ : 1 ≤ Λ := (h.isHomSample a₀ ha₀).isHomMatrix.one_le
  have hr0 : 0 < r := one_pos.trans_le hr
  set n := nearest 1 y
  have hsq := eLpNorm_sq_translate_le h n hp hp'
  have meas := (hM c M Λ P D hc h).1 r hr0
  have fix : ∀ F : Vec 2 → CoeffSpace 2 → Mat 2,
      (∀ j i, Measurable fun z : Vec 2 × CoeffSpace 2 =>
        D.Ω.indicator (fun a => F z.1 a j i) z.2) →
      AEStronglyMeasurable (fun a => opNorm (F y a)) P := fun F hF =>
    aestronglyMeasurable_opNorm_of_indicator h.ae_mem _ fun j i =>
      (hF j i).comp (measurable_const.prodMk measurable_id)
  have mV := fix (fun y a => D.V r y a) fun j i => (meas j i).1
  have mW := fix (fun y a => D.W r y a) fun j i => (meas j i).2
  have bd : ∀ᵐ a ∂P, opNorm (D.V r y a) + opNorm (D.W r y a) ≤
      C * Λ ^ m * r ^ (-c.κ) * D.X (translateCoeff n a) ^ 2 := by
    filter_upwards [h.ae_mem] with a ha
    have := (hA Λ D.sbar a (D.phi a) (D.sig a) _ _ (h.isHomSample a ha) y).2 r hr
    refine this.trans (le_of_eq ?_)
    ring
  have hk : 0 ≤ C * Λ ^ m * r ^ (-c.κ) := by positivity
  have one : ∀ F : CoeffSpace 2 → ℝ, AEStronglyMeasurable F P →
      (∀ᵐ a ∂P, |F a| ≤ C * Λ ^ m * r ^ (-c.κ) * D.X (translateCoeff n a) ^ 2) →
      eLpNorm F p P ≤
        ENNReal.ofReal (C * Λ ^ m * r ^ (-c.κ) * (|M (2 * p)| * Λ ^ c.m) ^ 2) := by
    intro F hF hb
    have h1 : eLpNorm F p P ≤ ENNReal.ofReal (C * Λ ^ m * r ^ (-c.κ)) *
        eLpNorm (fun a => D.X (translateCoeff n a) ^ 2) p P := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hF ?_ p
      filter_upwards [hb] with a ha
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      exact ha
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul hk]
    gcongr
    refine hsq.trans ?_
    rw [ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) 2
  have nn : ∀ A : Mat 2, 0 ≤ opNorm A := fun A => norm_nonneg _
  have hV := one _ mV (by
    filter_upwards [bd] with a ha
    rw [abs_of_nonneg (nn _)]
    linarith [nn (D.W r y a)])
  have hW := one _ mW (by
    filter_upwards [bd] with a ha
    rw [abs_of_nonneg (nn _)]
    linarith [nn (D.V r y a)])
  refine (add_le_add hV hW).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpos : 0 ≤ Λ ^ (m + 2 * c.m) * r ^ (-c.κ) := by positivity
  calc _ = 2 * C * |M (2 * p)| ^ 2 * (Λ ^ (m + 2 * c.m) * r ^ (-c.κ)) := by ring
    _ ≤ (2 * C * |M (2 * p)| ^ 2 + 1) * (Λ ^ (m + 2 * c.m) * r ^ (-c.κ)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hpos
    _ = _ := by ring

end HDHC.Plane
