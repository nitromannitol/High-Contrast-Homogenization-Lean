module

public import HDHC.Defs.Walk.Iteration
public import HDHC.Defs.Network.Facts

/-!
# Stationary cell quantities

Helpers for `IterationLimit.Stmt` and `IsotropicOscillation.Stmt`: the energy of a cell and the mass
sum of a face are measurable, and their laws do not depend on the cell.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.W9

variable {d n : ℕ}

section Samplewise

variable {A A' : (Fin d → ℤ) → CellMap d n} {z z' : Fin d → ℤ} {v w : Contact d n → ℝ}

theorem cellE_nonneg (hA : IsNetwork (A z)) (v : Contact d n → ℝ) : 0 ≤ cellE A z v :=
  hA.energy_nonneg _

/-- The energy depends on the differences of the voltage only. -/
theorem cellE_congr (hA : IsNetwork (A z)) (hmap : A' z' = A z)
    (h : ∀ a b, cellVolt w z' a - cellVolt w z' b = cellVolt v z a - cellVolt v z b) :
    cellE A' z' w = cellE A z v := by
  rw [cellE, cellE, hmap, hA.energy_eq, hA.energy_eq]
  simp only [h]

end Samplewise

variable {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

theorem measurePreserving_shift (hE : E.IsEnvironment s K U) (a : Fin d → ℤ) :
    MeasurePreserving (shiftSample a) E.law E.law :=
  ⟨Measurable.of_eval fun _ => measurable_pi_apply _, hE.stationary a⟩

theorem measurable_cellE (hE : E.IsEnvironment s K U) {v : Sample d S → Contact d n → ℝ}
    (hv : ∀ y, Measurable fun x => v x y) (z : Fin d → ℤ) :
    Measurable fun x => cellE (E.field x) z (v x) := by
  simp only [cellE, energy, pairing, WalkEnv.field, cellVolt, RCLike.inner_apply,
    conj_trivial]
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  exact ((hE.measurable_map a b).comp (measurable_pi_apply z)).mul ((hv _).mul (hv _))

theorem measurable_faceMass (hE : E.IsEnvironment s K U) {F : Sample d S → Contact d n → ℝ}
    (hF : ∀ y, Measurable fun x => F x y) (z : Fin d → ℤ) :
    Measurable fun x => faceSum z fun y => E.mass x y * F x y ^ 2 :=
  Finset.measurable_sum _ fun _ _ => (hE.measurable_mass _).mul ((hF _).pow_const 2)

/-- The energy of the cell `C_w` is the energy of `C_0` of the shifted sample. -/
theorem cellE_shift {v : Sample d S → Contact d n → ℝ} (hv : HasStationaryDiff E.law v)
    (w : Fin d → ℤ) : ∀ᵐ x ∂E.law, IsNetwork (E.field x w) →
      cellE (E.field (shiftSample w x)) 0 (v (shiftSample w x)) = cellE (E.field x) w (v x) := by
  filter_upwards [hv w] with x hx hn
  refine cellE_congr hn (by simp [WalkEnv.field, shiftSample]) fun a b => ?_
  have h : ∀ c : Terminal d n, shiftContact w (glue 0 c) = glue w c := by
    intro c
    refine Prod.ext ?_ rfl
    simp only [shiftContact, glue]
    split
    · exact zero_add w
    · abel
  simp only [cellVolt, hx (glue 0 a) (glue 0 b), h]

theorem faceMass_shift (hE : E.IsEnvironment s K U) {F : Sample d S → Contact d n → ℝ}
    (hF : IsStationaryFun E.law F) (w : Fin d → ℤ) : ∀ᵐ x ∂E.law,
      (faceSum 0 fun y => E.mass (shiftSample w x) y * F (shiftSample w x) y ^ 2) =
        faceSum w fun y => E.mass x y * F x y ^ 2 := by
  filter_upwards [hF w] with x hx
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : shiftContact w ((0, c) : Contact d n) = (w, c) :=
    Prod.ext (zero_add w) rfl
  simp only [hE.mass_shift, hx, h]

/-- The law of the energy of `C_w` is that of `C_0`: all integrals of functions of it agree. -/
theorem lintegral_cellE_comp (hE : E.IsEnvironment s K U) {v : Sample d S → Contact d n → ℝ}
    (hm : ∀ y, Measurable fun x => v x y) (hv : HasStationaryDiff E.law v) (w : Fin d → ℤ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (cellE (E.field x) w (v x)) ∂E.law =
      ∫⁻ x, g (cellE (E.field x) 0 (v x)) ∂E.law := by
  have h := (measurePreserving_shift hE w).lintegral_comp
    (hg.comp (measurable_cellE hE hm 0))
  refine Eq.trans (lintegral_congr_ae ?_) h
  filter_upwards [cellE_shift hv w, hE.isNetworkField] with x hx hn
  simp only [Function.comp, hx (hn.regular w).isNetwork]

theorem lintegral_faceMass_comp (hE : E.IsEnvironment s K U) {F : Sample d S → Contact d n → ℝ}
    (hm : ∀ y, Measurable fun x => F x y) (hF : IsStationaryFun E.law F) (w : Fin d → ℤ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (faceSum w fun y => E.mass x y * F x y ^ 2) ∂E.law =
      ∫⁻ x, g (faceSum 0 fun y => E.mass x y * F x y ^ 2) ∂E.law := by
  have h := (measurePreserving_shift hE w).lintegral_comp
    (hg.comp (measurable_faceMass hE hm 0))
  refine Eq.trans (lintegral_congr_ae ?_) h
  filter_upwards [faceMass_shift hE hF w] with x hx
  simp only [Function.comp, hx]

end HDHC.W9
