module

public import HDHC.Proofs.Walk.FluxVariance.Records

/-!
# The facts on the mark for almost every sample

Helpers for node (6.6). -/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.W8

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-- What is used of one sample. -/
structure FluxSample (E : WalkEnv d n S) (s : WalkConst) (U t : ℝ) (a c : (Fin d → ℤ) → Vec d)
    (B : Finset (Fin d → ℤ)) (x : Sample d S) : Prop extends GoodSample E s U x where
  admissible : (E.transpose.walk t x).IsAdmissible
  integrable : ∀ y, (E.transpose.walk t x).Integrable y (E.fluxMark U t a c x y)
  expect : ∀ y, E.adjoint U t (Observation.flux a c) x y =
    (E.transpose.walk t x).expect y (E.fluxMark U t a c x y)
  second : ∑' y, ENNReal.ofReal (E.mass x y) * (E.transpose.walk t x).lexpect y
      (fun l => ENNReal.ofReal (E.fluxMark U t a c x y l ^ 2)) ≤
    ENNReal.ofReal (2 * t) * E.totalCost U t (Observation.flux a c) x
  norm : ∑' y, ENNReal.ofReal
      (t⁻¹ * E.mass x y * E.adjoint U t (Observation.flux a c) x y ^ 2) ≤
    E.totalCost U t (Observation.flux a c) x
  near : ∀ y l, (E.transpose.walk t x).pathWeight y l ≠ 0 → E.fluxMark U t a c x y l ≠ 0 →
    ∃ v ∈ WalkPath.positions y l, ∃ z ∈ B, ∀ i, |v.1 i - z i| ≤ 1

theorem ae_fluxSample (hE : E.IsEnvironment s K U) (hd : 1 ≤ d) (hU : 0 ≤ U) {t : ℝ}
    (ht : 1 ≤ t) {a c : (Fin d → ℤ) → Vec d} {B : Finset (Fin d → ℤ)}
    (hac : ∀ z ∉ B, a z = 0 ∧ c z = 0) : ∀ᵐ x ∂E.law, FluxSample E s U t a c B x := by
  filter_upwards [ae_goodSample hE] with x hx
  have h := mark_facts (A := E.field x) (H := E.weights x) (m := E.mass x) (U := U)
    (κ := E.rateBound) (k := s.k) hd ht hU hx.field hx.mass hx.transposed
    (fun z hz => (hac z hz).1) (fun z hz => (hac z hz).2) (E.transpose.walk t x) rfl
    (E.fluxMark U t a c x) (fun _ _ => rfl) (E.adjoint U t (Observation.flux a c) x)
    (fun _ => rfl)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨hx, h1, h2, h3, h4, h5, h6⟩

end HDHC.W8
