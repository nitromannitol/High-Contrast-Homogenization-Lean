module

public import HDHC.Statements.Compact.FieldRegularity
public import HDHC.Proofs.Compact.FieldRegularity.Interp
public import HDHC.Proofs.Compact.FieldRegularity.Flux

/-!
# `FieldRegularity.Stmt`: regularity of the two fields

Everything here is for a single voltage and a single family of currents, so it holds for levels and
for general walk environments alike.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

namespace FieldRegularity

variable {d n : ℕ}

theorem locallyLipschitz_potential (a : Vec d) (v : Contact d n → ℝ) :
    LocallyLipschitz (potential a v) := by
  unfold potential interp
  exact FieldInterp.locallyLipschitz_cornerInterp _

theorem measurable_gradField (a : Vec d) (v : Contact d n → ℝ) : Measurable (gradField a v) :=
  Measurable.of_eval fun _ => measurable_fderiv_apply_const ℝ (potential a v) _

theorem locallyIntegrable_gradField (a : Vec d) (v : Contact d n → ℝ) :
    LocallyIntegrable (gradField a v) := by
  intro x
  obtain ⟨K, t, ht, hL⟩ := locallyLipschitz_potential a v x
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, ?_⟩
  refine IntegrableOn.of_bound measure_ball_lt_top
    (measurable_gradField a v).aestronglyMeasurable (K : ℝ) ?_
  refine ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_
  rw [pi_norm_le_iff_of_nonneg K.coe_nonneg]
  intro i
  have h1 : ‖fderiv ℝ (potential a v) y‖ ≤ K :=
    norm_fderiv_le_of_lipschitzOn ℝ (Filter.mem_of_superset
      (Metric.isOpen_ball.mem_nhds hy) hsub) hL
  refine ((fderiv ℝ (potential a v) y).le_opNorm (Pi.single i 1)).trans ?_
  rw [Pi.norm_single, norm_one, mul_one]
  exact h1

end FieldRegularity

open FieldRegularity in
theorem FieldRegularity.proof : FieldRegularity.Stmt := by
  intro d n ρ _ hρ
  refine ⟨fun a v => ⟨locallyLipschitz_potential a v, locallyIntegrable_gradField a v⟩,
    fun c H => ⟨FieldFlux.contDiff_fluxField hρ c H, fun hH θ hθ hθs => ?_⟩⟩
  exact FieldFlux.integral_fderiv_fluxField hρ c hH (hθ.of_le (by exact_mod_cast le_top)) hθs

end HDHC
