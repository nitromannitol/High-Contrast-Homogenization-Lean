module

public import HDHC.Proofs.Walk.IterationLimit.Algebra
public import HDHC.Proofs.Walk.IterationLimit.Cells
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The limit of the massive voltages

Helpers for `IterationLimit.Stmt`: if the energies of the increments decay geometrically then the
differences of the massive voltages converge almost surely, and the limits are the differences of a
measurable voltage with stationary differences.
-/

public section

open MeasureTheory Filter Topology Matrix
open scoped ENNReal

namespace HDHC.W9

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst}
  {K U T₀ : ℝ} {p : Vec d}

theorem shiftContact_point_sub (a : Fin d → ℤ) (y y' : Contact d n) :
    vecDot p (shiftContact a y).point - vecDot p (shiftContact a y').point =
      vecDot p y.point - vecDot p y'.point := by
  simp only [vecDot, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Contact.point, shiftContact, Pi.add_apply, intVec]
  push_cast
  ring

/-- The increments have stationary differences. -/
theorem hasStationaryDiff_increment
    (hstat : ∀ j, IsStationaryFun E.law (E.corr p (dyadicTime T₀ j))) (j : ℕ) :
    HasStationaryDiff E.law (E.increment p T₀ (j + 1)) := by
  intro a
  filter_upwards [hstat (j + 1) a, hstat j a] with x h1 h2 y y'
  simp only [WalkEnv.increment, h1 y, h1 y', h2 y, h2 y']

/-- The differences of `u_{T_{j+1}} - u_{T_j}` are those of the increment. -/
theorem volt_diff_succ (x : Sample d S) (j : ℕ) (y y' : Contact d n) :
    (E.volt p (dyadicTime T₀ (j + 1)) x y - E.volt p (dyadicTime T₀ (j + 1)) x y') -
        (E.volt p (dyadicTime T₀ j) x y - E.volt p (dyadicTime T₀ j) x y') =
      E.increment p T₀ (j + 1) x y - E.increment p T₀ (j + 1) x y' := by
  simp only [WalkEnv.increment, WalkEnv.corr]
  ring

/-- Geometric decay of `𝒟(v_j)` gives the almost sure convergence of all differences. -/
theorem ae_cauchy (hE : E.IsEnvironment s K U)
    (hvm : ∀ j y, Measurable fun x => E.volt p (dyadicTime T₀ j) x y)
    (hstat : ∀ j, IsStationaryFun E.law (E.corr p (dyadicTime T₀ j)))
    {q C : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC : 0 ≤ C)
    (hD : ∀ j, E.meanEnergy (E.increment p T₀ (j + 1)) ≤ ENNReal.ofReal (C * q ^ (2 * j))) :
    ∀ᵐ x ∂E.law, ∀ y y' : Contact d n, CauchySeq fun j =>
      E.volt p (dyadicTime T₀ j) x y - E.volt p (dyadicTime T₀ j) x y' := by
  have hvmi : ∀ j y, Measurable fun x => E.increment p T₀ (j + 1) x y := fun j y =>
    ((hvm (j + 1) y).sub_const _).sub ((hvm j y).sub_const _)
  set f : (Fin d → ℤ) → ℕ → Sample d S → ℝ≥0∞ := fun z j x =>
    ENNReal.ofReal (q ^ j)⁻¹ *
      ENNReal.ofReal (cellE (E.field x) z (E.increment p T₀ (j + 1) x)) with hf
  have hfm : ∀ z j, Measurable (f z j) := fun z j =>
    (measurable_cellE hE (hvmi j) z).ennreal_ofReal.const_mul _
  have hfin : ∀ z, ∀ᵐ x ∂E.law, ∑' j, f z j x < ∞ := by
    intro z
    refine ae_lt_top (Measurable.tsum (hfm z)) (ne_of_lt ?_)
    rw [lintegral_tsum fun j => (hfm z j).aemeasurable]
    have h1 : ∀ j, ∫⁻ x, f z j x ∂E.law ≤ ENNReal.ofReal (C * q ^ j) := by
      intro j
      rw [hf, lintegral_const_mul _ (measurable_cellE hE (hvmi j) z).ennreal_ofReal,
        lintegral_cellE_comp hE (hvmi j) (hasStationaryDiff_increment hstat j) z
          ENNReal.measurable_ofReal]
      refine (mul_le_mul_right (hD j) _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [two_mul, pow_add]
      field_simp
    refine (ENNReal.tsum_le_tsum h1).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left C)]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_all_iff.2 hfin, hE.isNetworkField] with x hx hnet
  refine rel_of_cells (fun y y' => CauchySeq fun j =>
    E.volt p (dyadicTime T₀ j) x y - E.volt p (dyadicTime T₀ j) x y') ⟨fun y => ?_,
    fun {y y'} h => ?_, fun {y y' y''} h h' => ?_⟩ fun z a b => ?_
  · simp only [sub_self]
    exact cauchySeq_const 0
  · simpa only [Function.comp_def, neg_sub] using uniformContinuous_neg.comp_cauchySeq h
  · simpa only [Pi.add_def, sub_add_sub_cancel] using h.add h'
  set A : ℝ := max (4 / contactArea d n * (s.c * E.weights x z ^ s.c * U)) 0 with hA
  set Sx : ℝ := (∑' j, f z j x).toReal with hSx
  have hreg := hnet.regular z
  have hA0 : 0 ≤ A := le_max_right _ _
  have he : ∀ j, cellE (E.field x) z (E.increment p T₀ (j + 1) x) ≤ Sx * q ^ j := by
    intro j
    have h0 : 0 ≤ cellE (E.field x) z (E.increment p T₀ (j + 1) x) :=
      cellE_nonneg hreg.isNetwork _
    have h1 : f z j x ≤ ∑' j, f z j x := ENNReal.le_tsum (f := fun j => f z j x) j
    have h2 := ENNReal.toReal_mono (hx z).ne h1
    rw [hf] at h2
    simp only at h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal h0, inv_mul_le_iff₀ (by positivity), mul_comm] at h2
    exact h2
  refine cauchySeq_of_le_geometric (√q) (√(A * Sx))
    (by rw [Real.sqrt_lt' one_pos]; simpa using hq1) fun j => ?_
  rw [dist_comm, Real.dist_eq, volt_diff_succ]
  have h1 : (E.increment p T₀ (j + 1) x (glue z a) - E.increment p T₀ (j + 1) x (glue z b)) ^ 2 ≤
      A * Sx * q ^ j := by
    have h2 := sq_diff_le hreg (cellVolt (E.increment p T₀ (j + 1) x) z) a b
    rw [mul_assoc]
    refine h2.trans (mul_le_mul (le_max_left _ _) (he j) ?_ hA0)
    exact cellE_nonneg hreg.isNetwork _
  have h3 := Real.abs_le_sqrt h1
  have h4 : √(q ^ j) = √q ^ j := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt hq0.le]
  rwa [Real.sqrt_mul (mul_nonneg hA0 ENNReal.toReal_nonneg), h4] at h3

/-- The limit voltage. -/
theorem exists_limit (hE : E.IsEnvironment s K U) (hd : 1 ≤ d)
    (hvm : ∀ j y, Measurable fun x => E.volt p (dyadicTime T₀ j) x y)
    (hstat : ∀ j, IsStationaryFun E.law (E.corr p (dyadicTime T₀ j)))
    {q C : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC : 0 ≤ C)
    (hD : ∀ j, E.meanEnergy (E.increment p T₀ (j + 1)) ≤ ENNReal.ofReal (C * q ^ (2 * j))) :
    ∃ u : Sample d S → Contact d n → ℝ, (∀ y, Measurable fun x => u x y) ∧
      HasStationaryDiff E.law u ∧ ∀ᵐ x ∂E.law, ∀ y y', Tendsto (fun j =>
        E.volt p (dyadicTime T₀ j) x y - E.volt p (dyadicTime T₀ j) x y') atTop
          (𝓝 (u x y - u x y')) := by
  classical
  have hae := ae_cauchy hE hvm hstat hq0 hq1 hC hD
  set v : ℕ → Sample d S → Contact d n → ℝ := fun j => E.volt p (dyadicTime T₀ j) with hv
  set Ω : Set (Sample d S) := {x | ∀ y y' : Contact d n, CauchySeq fun j => v j x y - v j x y'}
    with hΩ
  set x₀ : Contact d n := (0, ⟨⟨0, hd⟩, fun _ => ⟨0, by positivity⟩⟩) with hx₀
  have hΩm : MeasurableSet Ω := by
    have h : Ω = ⋂ y : Contact d n, ⋂ y' : Contact d n,
        {x | ∃ c, Tendsto (fun j => v j x y - v j x y') atTop (𝓝 c)} := by
      ext x
      simp only [hΩ, Set.mem_ofPred_eq, Set.mem_iInter]
      exact forall₂_congr fun y y' =>
        ⟨fun h => cauchySeq_tendsto_of_complete h, fun ⟨_, h⟩ => h.cauchySeq⟩
    rw [h]
    exact MeasurableSet.iInter fun y => MeasurableSet.iInter fun y' =>
      measurableSet_exists_tendsto fun j => (hvm j y).sub (hvm j y')
  set u : Sample d S → Contact d n → ℝ := fun x y =>
    if x ∈ Ω then limUnder atTop (fun j => v j x y - v j x x₀) else 0 with hu
  have hlim : ∀ x ∈ Ω, ∀ y y', Tendsto (fun j => v j x y - v j x y') atTop
      (𝓝 (u x y - u x y')) := by
    intro x hx y y'
    have h1 := (hx y x₀).tendsto_limUnder
    have h2 := (hx y' x₀).tendsto_limUnder
    have h3 := h1.sub h2
    simp only [sub_sub_sub_cancel_right] at h3
    simpa only [hu, ite_eq_left hx] using h3
  refine ⟨u, fun y => ?_, fun a => ?_, ?_⟩
  · refine measurable_of_tendsto_metrizable
      (f := fun j => Ω.piecewise (fun x => v j x y - v j x x₀) fun _ => 0)
      (fun j => Measurable.piecewise hΩm ((hvm j y).sub (hvm j x₀)) measurable_const)
      (tendsto_pi_nhds.2 fun x => ?_)
    by_cases hx : x ∈ Ω
    · simp only [Set.piecewise_eq_of_mem _ _ _ hx, hu, ite_eq_left hx]
      exact (hx y x₀).tendsto_limUnder
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hx, hu, ite_eq_right hx]
      exact tendsto_const_nhds
  · have h1 : ∀ᵐ x ∂E.law, shiftSample a x ∈ Ω :=
      (measurePreserving_shift hE a).quasiMeasurePreserving.ae hae
    filter_upwards [hae, h1, ae_all_iff.2 fun j => hstat j a] with x hx hsx hst y y'
    refine tendsto_nhds_unique (hlim _ hsx y y') ?_
    refine (hlim x hx (shiftContact a y) (shiftContact a y')).congr fun j => ?_
    have e : ∀ (x' : Sample d S) (w : Contact d n), v j x' w =
        E.corr p (dyadicTime T₀ j) x' w + vecDot p w.point := fun x' w => by
      simp only [hv, WalkEnv.corr, sub_add_cancel]
    have h2 := shiftContact_point_sub (p := p) a y y'
    rw [e (shiftSample a x), e (shiftSample a x), hst j y, hst j y', e, e]
    linear_combination h2
  · filter_upwards [hae] with x hx
    exact hlim x hx

end HDHC.W9
