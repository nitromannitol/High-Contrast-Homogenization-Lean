module

public import HDHC.Statements.Walk.WalkMeasurable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measurable dependence of the walk on parameters: proof

Target `HDHC.WalkMeasurable.Stmt`. The weights are finite products of measurable functions and the
expectations are countable sums (`Measurable.tsum`).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace HDHC.WalkW2

variable {ι V Ω : Type*} [Countable ι] [Countable V] [MeasurableSpace Ω]
  {W : Ω → KilledWalk ι V}

omit [Countable ι] [Countable V] in
theorem measurable_theta (hκ : Measurable fun ω => (W ω).clock)
    (ht : Measurable fun ω => (W ω).time) : Measurable fun ω => (W ω).theta := by
  unfold KilledWalk.theta
  exact hκ.div (hκ.add (measurable_const.div ht))

theorem measurable_stepWeight (hr : ∀ c x y, Measurable fun ω => (W ω).net.rate c x y)
    (hm : ∀ x, Measurable fun ω => (W ω).mass x) (hκ : Measurable fun ω => (W ω).clock)
    (x : V) (s : WalkStep ι V) : Measurable fun ω => (W ω).stepWeight x s := by
  classical
  have hden : Measurable fun ω => ENNReal.ofReal ((W ω).clock * (W ω).mass x) :=
    (hκ.mul (hm x)).ennreal_ofReal
  have htot : Measurable fun ω => (W ω).net.totalRate x := by
    unfold RateNetwork.totalRate
    exact Measurable.tsum fun e => (hr e.1 x e.2).coe_nnreal_ennreal
  obtain ⟨_ | c, y⟩ := s
  · simp only [KilledWalk.stepWeight]
    split_ifs
    · exact measurable_const.sub (htot.div hden)
    · exact measurable_const
  · simp only [KilledWalk.stepWeight]
    exact (hr c x y).coe_nnreal_ennreal.div hden

end HDHC.WalkW2

namespace HDHC

open WalkW2 in
theorem WalkMeasurable.proof : WalkMeasurable.Stmt := by
  intro ι V Ω _ _ _ W hr hm hκ ht
  have hθ := measurable_theta hκ ht
  have hpath : ∀ x l, Measurable fun ω => (W ω).pathWeight x l := by
    intro x l
    induction l generalizing x with
    | nil => exact (measurable_const.sub hθ).ennreal_ofReal
    | cons s l ih =>
      exact (hθ.ennreal_ofReal.mul (measurable_stepWeight hr hm hκ x s)).mul (ih s.2)
  have hlife : ∀ q x L, Measurable fun ω => (W ω).lifetimesWeight q x L := by
    intro q
    induction q with
    | zero => rintro x (_ | ⟨l, L⟩) <;> exact measurable_const
    | succ q ih =>
      rintro x (_ | ⟨l, L⟩)
      · exact measurable_const
      · exact (hpath x l).mul (ih _ L)
  refine ⟨hpath, hlife, fun x Φ hΦ => ?_, fun x Φ hΦ => ?_⟩
  · exact Measurable.tsum fun l => (hpath x l).mul (hΦ l)
  · exact Measurable.tsum fun l => (hpath x l).ennreal_toReal.mul (hΦ l)

end HDHC
