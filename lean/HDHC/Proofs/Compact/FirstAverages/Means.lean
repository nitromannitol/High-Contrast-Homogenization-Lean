module

public import HDHC.Defs.Compact.Fields
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.StationaryCancellation.Flat
public import HDHC.Proofs.Walk.StationaryCancellation.Pairs
public import HDHC.Proofs.Walk.LossMoments.Weights

/-!
# The means of the cell moments of a stationary pair

Used for `FirstAverages.Stmt`, node C7. The slope of a stationary pair is the mean of `g_C(u)` on
every cell, and `g_C(u)` is square integrable.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.K7

variable {d n : ℕ}

/-- The normals add up to zero, so `g_C` does not see constants. -/
theorem cellSlope_sub_const (v : Terminal d n → ℝ) (c : ℝ) :
    cellSlope (v - fun _ => c) = cellSlope v := by
  funext i
  have h1 : cellSlope (fun _ : Terminal d n => c) i = 0 := by
    have h2 := WalkW10.flatCurrent_dotProduct (Pi.single i 1 : Vec d)
      (fun _ : Terminal d n => c)
    have h3 : flatCurrent (Pi.single i 1 : Vec d) ⬝ᵥ (fun _ : Terminal d n => c) = 0 := by
      have h4 : ∑ a : Terminal d n, flatCurrent (Pi.single i 1 : Vec d) a = 0 :=
        WalkW10.sum_flatCurrent _
      change ∑ a, flatCurrent (Pi.single i 1 : Vec d) a * c = 0
      rw [← Finset.sum_mul, h4, zero_mul]
    rw [h3] at h2
    simpa [vecDot, Pi.single_apply] using h2.symm
  have h5 : cellSlope (v - fun _ => c) i =
      cellSlope v i - cellSlope (fun _ : Terminal d n => c) i := by
    simp only [cellSlope, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [h5, h1, sub_zero]

theorem cellSlope_congr_const {v w : Terminal d n → ℝ} (h : ∀ a b, v a - v b = w a - w b) :
    cellSlope v = cellSlope w := by
  rcases isEmpty_or_nonempty (Terminal d n) with he | ⟨⟨a₀⟩⟩
  · funext i
    simp [cellSlope]
  have h1 : v - (fun _ => v a₀ - w a₀) = w := by
    funext a
    have := h a a₀
    simp only [Pi.sub_apply]
    linarith
  rw [← h1, cellSlope_sub_const]

variable {S : Type} [MeasurableSpace S] [StandardBorelSpace S] {E : WalkEnv d n S}
  {s : WalkConst} {K U : ℝ} {p : Vec d} {u : Sample d S → Contact d n → ℝ}
  {h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ}

omit [StandardBorelSpace S] in
/-- `g_{C_z}(u)` of the shifted sample is `g_{C_{z}}(u)`. -/
theorem ae_cellSlope_shift (hu : HasStationaryDiff E.law u) (z : Fin d → ℤ) :
    ∀ᵐ x ∂E.law, cellSlope (cellVolt (u (shiftSample z x)) 0) = cellSlope (cellVolt (u x) z) := by
  filter_upwards [hu z] with x hx
  have hglue : ∀ a : Terminal d n, shiftContact z (glue 0 a) = glue z a := by
    intro a
    obtain ⟨i, q, t⟩ := a
    cases q
    · simp only [shiftContact, glue, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
      abel
    · simp [shiftContact, glue]
  refine cellSlope_congr_const fun a b => ?_
  have h1 := hx (glue 0 a) (glue 0 b)
  rw [hglue, hglue] at h1
  exact h1

omit [StandardBorelSpace S] in
theorem measurable_cellSlope (hm : ∀ y, Measurable fun x => u x y) (z : Fin d → ℤ) (i : Fin d) :
    Measurable fun x => cellSlope (cellVolt (u x) z) i := by
  unfold cellSlope cellVolt
  exact Finset.measurable_sum _ fun a _ => (hm _).const_mul _

/-- `g_C(u)` is square integrable and its mean is the slope, on every cell. -/
theorem cellSlope_mean (hd : 1 ≤ d) (hK : 1 ≤ K) (hU : 1 ≤ U) (hE : E.IsEnvironment s K U)
    (hX : IsStationaryPair E.law p u h) (z : Fin d → ℤ) (i : Fin d) :
    MemLp (fun x => cellSlope (cellVolt (u x) z) i) 2 E.law ∧
      ∫ x, cellSlope (cellVolt (u x) z) i ∂E.law = p i := by
  have := hE.isProbabilityMeasure
  have h0 : MemLp (fun x => cellSlope (cellVolt (u x) 0) i) 2 E.law := by
    rcases isEmpty_or_nonempty (Terminal d n) with he | ⟨⟨a₀⟩⟩
    · simp [cellSlope]
    have h1 : (fun x => cellSlope (cellVolt (u x) 0) i) =
        fun x => ∑ a, contactArea d n * a.normal i *
          (cellVolt (u x) 0 a - cellVolt (u x) 0 a₀) := by
      funext x
      exact (congrFun (cellSlope_sub_const (cellVolt (u x) 0) (cellVolt (u x) 0 a₀)) i).symm
    rw [h1]
    exact memLp_finsetSum _ fun a _ => (hX.volt_sq a a₀).const_mul _
  have hz : (fun x => cellSlope (cellVolt (u x) z) i) =ᵐ[E.law]
      (fun x => cellSlope (cellVolt (u x) 0) i) ∘ shiftSample z := by
    filter_upwards [ae_cellSlope_shift hX.volt_diff z] with x hx
    exact (congrFun hx i).symm
  have hsh := WalkW7.measurePreserving_shift hE z
  refine ⟨(h0.comp_measurePreserving hsh).ae_eq hz.symm, ?_⟩
  have h2 : ∫ x, cellSlope (cellVolt (u (shiftSample z x)) 0) i ∂E.law =
      ∫ x, cellSlope (cellVolt (u x) 0) i ∂E.law := by
    have h3 := integral_map (μ := E.law) (φ := shiftSample z)
      (f := fun x => cellSlope (cellVolt (u x) 0) i) hsh.measurable.aemeasurable
      (by
        rw [hsh.map_eq]
        exact h0.aestronglyMeasurable)
    rw [hsh.map_eq] at h3
    exact h3.symm
  have h4 := WalkW10.integral_cellSlope StationaryParts.proof hd hK hU hE hX
  have h5 : ∀ j, Integrable (fun x => cellSlope (cellVolt (u x) 0) j) E.law := by
    intro j
    rcases isEmpty_or_nonempty (Terminal d n) with he | ⟨⟨a₀⟩⟩
    · simp [cellSlope]
    have h1 : (fun x => cellSlope (cellVolt (u x) 0) j) =
        fun x => ∑ a, contactArea d n * a.normal j *
          (cellVolt (u x) 0 a - cellVolt (u x) 0 a₀) := by
      funext x
      exact (congrFun (cellSlope_sub_const (cellVolt (u x) 0) (cellVolt (u x) 0 a₀)) j).symm
    rw [h1]
    exact integrable_finsetSum _ fun a _ => ((hX.volt_sq a a₀).integrable one_le_two).const_mul _
  calc ∫ x, cellSlope (cellVolt (u x) z) i ∂E.law
      = ∫ x, cellSlope (cellVolt (u (shiftSample z x)) 0) i ∂E.law := integral_congr_ae hz
    _ = ∫ x, cellSlope (cellVolt (u x) 0) i ∂E.law := h2
    _ = (∫ x, cellSlope (cellVolt (u x) 0) ∂E.law) i := (eval_integral h5 i).symm
    _ = p i := congrFun h4 i

omit [StandardBorelSpace S] in
theorem measurable_cellMoment (hm : ∀ z a, Measurable fun x => h x z a) (z : Fin d → ℤ)
    (i : Fin d) : Measurable fun x => cellMoment (h x z) i := by
  unfold cellMoment
  exact Finset.measurable_sum _ fun a _ => (hm _ _).const_mul _

omit [StandardBorelSpace S] in
/-- The cell moments of the currents are square integrable and have the same mean on every
cell. -/
theorem cellMoment_mean (hE : E.IsEnvironment s K U) (hX : IsStationaryPair E.law p u h)
    (z : Fin d → ℤ) (i : Fin d) :
    MemLp (fun x => cellMoment (h x z) i) 2 E.law ∧
      ∫ x, cellMoment (h x z) i ∂E.law = (∫ x, cellMoment (h x 0) ∂E.law) i := by
  have := hE.isProbabilityMeasure
  have h0 : ∀ j, MemLp (fun x => cellMoment (h x 0) j) 2 E.law := fun j =>
    memLp_finsetSum _ fun a _ => (hX.current_sq a).const_mul _
  have hz : (fun x => cellMoment (h x z) i) =ᵐ[E.law]
      (fun x => cellMoment (h x 0) i) ∘ shiftSample z := by
    filter_upwards [hX.current_stationary z] with x hx
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hx 0 a, zero_add]
  have hsh := WalkW7.measurePreserving_shift hE z
  refine ⟨((h0 i).comp_measurePreserving hsh).ae_eq hz.symm, ?_⟩
  have h3 := integral_map (μ := E.law) (φ := shiftSample z)
    (f := fun x => cellMoment (h x 0) i) hsh.measurable.aemeasurable
    (by
      rw [hsh.map_eq]
      exact (h0 i).aestronglyMeasurable)
  rw [hsh.map_eq] at h3
  rw [eval_integral fun j => (h0 j).integrable one_le_two, h3]
  exact integral_congr_ae hz

end HDHC.K7
