import HDHCPlane.Defs.Kernel

/-!
# Lemma `l:avgmeas`: measurability of the averages

Inputs: LocalProjection, Localization, HeatPotential, Growth.
-/

open MeasureTheory

namespace HDHC.Plane

/-- S20, `l:avgmeas`. The functions `V_r(y)`, `W_r(y)`, set to zero off `Ω₀`, are jointly measurable
in `(y, 𝐚)`, and so are the differences `(φ_e * g_t)(x) - (φ_e * g_t)(0)`. For an ellipse or a cube
`E` the oscillation `‖φ_e - ⨍_E φ_e‖_E` is measurable, and so is `‖φ_e - φ_e * g_t‖_{L²(E)}`. The
same holds for `σ_e`. Measurability of `V_r(y)` for fixed `y` is a special case. -/
def AverageMeasurable.Stmt : Prop :=
  ∀ (c : Consts) (M : ENNReal → ℝ) (Λ : ℝ) (P : Measure (CoeffSpace 2)) (D : HomData),
    c.IsValid → IsHomLaw c M Λ P D →
      (∀ r : ℝ, 0 < r → ∀ j i : Fin 2,
        Measurable (fun z : Vec 2 × CoeffSpace 2 =>
          D.Ω.indicator (fun a => D.V r z.1 a j i) z.2) ∧
        Measurable fun z : Vec 2 × CoeffSpace 2 =>
          D.Ω.indicator (fun a => D.W r z.1 a j i) z.2) ∧
      ∀ f : CoeffSpace 2 → Potential, f = D.phi ∨ f = D.sig → ∀ e : Vec 2,
        (∀ t : ℝ, 0 < t → Measurable fun z : Vec 2 × CoeffSpace 2 =>
          D.Ω.indicator (fun a => heat D.q t ((f a).valAt e) z.1 -
            heat D.q t ((f a).valAt e) 0) z.2) ∧
        ∀ E : Set (Vec 2), (∃ (y : Vec 2) (r : ℝ), 0 < r ∧ E = ellipse D.q y r) ∨
            (∃ Q : Cube 2, 0 < Q.side ∧ E = Q.toSet) →
          Measurable (D.Ω.indicator fun a => oscNorm E ((f a).valAt e)) ∧
          ∀ t : ℝ, 0 < t → Measurable (D.Ω.indicator fun a =>
            intNorm E fun x => (f a).valAt e x - heat D.q t ((f a).valAt e) x)

end HDHC.Plane
