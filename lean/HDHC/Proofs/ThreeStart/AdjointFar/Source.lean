module

public import HDHC.Defs.Walk.Observation
public import HDHC.Proofs.Walk.GlobalNetwork.Glue

/-!
# The data of a flux observation as data of a mark

Helper for `AdjointFar.Stmt`: the flux observation of (6.1) is the mark source of (6.13) for the
reversed walk, with the voltages `a_C · (x - z_C)` and the currents `ω c_C · n_C / √U`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ENNReal NNReal

namespace HDHC.T4

variable {d n : ℕ}

/-- The voltages `l_C` as functions on all contacts. -/
def dataVolt (a : (Fin d → ℤ) → Vec d) (z : Fin d → ℤ) (x : Contact d n) : ℝ :=
  vecDot (a z) (x.point - intVec z)

/-- The currents `k` on the contacts. -/
def dataCurrent (U : ℝ) (c' : (Fin d → ℤ) → Vec d) (x : Contact d n) : ℝ :=
  (√U)⁻¹ * glueSum (fun z => flatCurrent (c' z)) x

theorem cellVolt_dataVolt (a : (Fin d → ℤ) → Vec d) (z : Fin d → ℤ) :
    cellVolt (dataVolt (n := n) a z) z = cellFlatVolt (a z) := by
  funext b
  simp only [cellVolt, dataVolt, cellFlatVolt, glue_point, add_sub_cancel_left]

theorem dataVolt_eq_zero {a : (Fin d → ℤ) → Vec d} {z : Fin d → ℤ} (h : a z = 0)
    (x : Contact d n) : dataVolt a z x = 0 := by
  simp [dataVolt, vecDot, h]

/-- The sum against the rates of one cell is the current of that cell. -/
theorem tsum_rate_cell {A : (Fin d → ℤ) → CellMap d n} (hA : ∀ z, IsNetwork (A z))
    (z : Fin d → ℤ) (f : Contact d n → ℝ) (x : Contact d n) :
    ∑' y, ((globalNet A).rate z x y : ℝ) * (f x - f y) =
      ∑ a, if glue z a = x then (A z *ᵥ cellVolt f z) a else 0 := by
  classical
  set A' : (Fin d → ℤ) → CellMap d n := Pi.single z (A z) with hA'
  have hA'z : A' z = A z := by simp [hA']
  have hnet : ∀ w, IsNetwork (A' w) := by
    intro w
    by_cases h : w = z
    · subst h
      rw [hA'z]
      exact hA w
    · rw [hA', Pi.single_eq_of_ne h]
      exact ⟨fun _ _ _ => le_rfl, fun _ => by simp, fun _ => by simp⟩
  have hrate : ∀ y, (globalNet A).rate z x y = (globalNet A').rate z x y := by
    intro y
    simp only [globalNet, hA'z]
  have hzero : ∀ w, w ≠ z → ∀ y, (globalNet A').rate w x y = 0 := by
    intro w hw y
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs
    · simp [hA', Pi.single_eq_of_ne hw]
    · rfl
  have hreg := W3.isRegular_globalNet hnet
  have hs : Summable fun e : (Fin d → ℤ) × Contact d n =>
      ((globalNet A').rate e.1 x e.2 : ℝ) * (f x - f e.2) := by
    refine summable_of_hasFiniteSupport ((hreg.finite_out x).subset fun e he => ?_)
    intro h
    exact he (by simp [h])
  have h1 : (globalNet A').op f x = ∑' y, ((globalNet A').rate z x y : ℝ) * (f x - f y) := by
    rw [RateNetwork.op, hs.tsum_prod, tsum_eq_single z]
    intro w hw
    simp [hzero w hw]
  have h2 : (globalNet A').op f x = ∑ a, if glue z a = x then (A z *ᵥ cellVolt f z) a else 0 := by
    rw [W3.op_globalNet hnet, glueSum, tsum_eq_single z, hA'z]
    intro w hw
    simp [hA', Pi.single_eq_of_ne hw]
  simp only [hrate]
  rw [← h1, h2]

/-- The source of the adjoint equation of a flux observation is the mark source. -/
theorem markSource_eq_source {A : (Fin d → ℤ) → CellMap d n} (hA : ∀ z, IsNetwork (A z))
    (κ₀ U t : ℝ) (m : Contact d n → ℝ) (a c' : (Fin d → ℤ) → Vec d) :
    (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).markSource (dataVolt a) (dataCurrent U c') =
      (Observation.flux a c').source U A m := by
  classical
  funext x
  have hT : ∀ z, IsNetwork ((A z)ᵀ) := fun z => (hA z).transpose
  have hreg := W3.isRegular_globalNet hT
  have hs : Summable fun e : (Fin d → ℤ) × Contact d n =>
      ((globalNet fun z => (A z)ᵀ).rate e.1 x e.2 : ℝ) *
        (dataVolt a e.1 x - dataVolt a e.1 e.2) := by
    refine summable_of_hasFiniteSupport ((hreg.finite_out x).subset fun e he => ?_)
    intro h
    exact he (by simp [h])
  have h1 : ∑' e : (Fin d → ℤ) × Contact d n, ((globalNet fun z => (A z)ᵀ).rate e.1 x e.2 : ℝ) *
        (dataVolt a e.1 x - dataVolt a e.1 e.2) =
      glueSum (fun z => (A z)ᵀ *ᵥ cellFlatVolt (a z)) x := by
    rw [hs.tsum_prod, glueSum]
    refine tsum_congr fun z => ?_
    rw [← cellVolt_dataVolt (n := n) a z]
    exact tsum_rate_cell hT z (dataVolt a z) x
  change (∑' e : (Fin d → ℤ) × Contact d n, ((globalNet fun z => (A z)ᵀ).rate e.1 x e.2 : ℝ) *
      (dataVolt a e.1 x - dataVolt a e.1 e.2)) + dataCurrent U c' x = _
  rw [h1]
  simp only [dataCurrent, Observation.source, W3.glueSum_eq, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Outside the cells of `B` there is no current. -/
theorem exists_cell_of_dataCurrent_ne_zero {B : Set (Fin d → ℤ)} {c' : (Fin d → ℤ) → Vec d}
    (h : ∀ z ∉ B, c' z = 0) {U : ℝ} {x : Contact d n} (hx : dataCurrent U c' x ≠ 0) :
    ∃ z ∈ B, ∃ b : Terminal d n, glue z b = x := by
  by_contra hc
  have h0 : ∀ (z : Fin d → ℤ) (b : Terminal d n), glue z b = x → flatCurrent (c' z) b = 0 := by
    intro z b hb
    have hz : z ∉ B := fun hz => hc ⟨z, hz, b, hb⟩
    simp [flatCurrent, vecDot, h z hz]
  refine hx ?_
  rw [dataCurrent, W3.glueSum_eq, h0 _ _ (W3.glue_posTerm x), h0 _ _ (W3.glue_negTerm x)]
  simp

/-- The source vanishes at contacts that belong to no cell of `B`. -/
theorem exists_cell_of_source_ne_zero {B : Set (Fin d → ℤ)} {a c' : (Fin d → ℤ) → Vec d}
    (h : (Observation.flux a c').SupportedIn B) {U : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    {m : Contact d n → ℝ} {x : Contact d n} (hx : (Observation.flux a c').source U A m x ≠ 0) :
    ∃ z ∈ B, ∃ b : Terminal d n, glue z b = x := by
  by_contra hc
  have h0 : ∀ (z : Fin d → ℤ) (b : Terminal d n), glue z b = x →
      ((A z)ᵀ *ᵥ cellFlatVolt (a z) + (√U)⁻¹ • flatCurrent (c' z) : Terminal d n → ℝ) b = 0 := by
    intro z b hb
    have hz : z ∉ B := fun hz => hc ⟨z, hz, b, hb⟩
    have h1 : cellFlatVolt (n := n) (a z) = 0 := by
      funext y
      simp [cellFlatVolt, vecDot, (h z hz).1]
    have h2 : flatCurrent (n := n) (c' z) = 0 := by
      funext y
      simp [flatCurrent, vecDot, (h z hz).2]
    simp [h1, h2]
  refine hx ?_
  change glueSum (fun z => (A z)ᵀ *ᵥ cellFlatVolt (a z) + (√U)⁻¹ • flatCurrent (c' z)) x = 0
  rw [W3.glueSum_eq, h0 _ _ (W3.glue_posTerm x), h0 _ _ (W3.glue_negTerm x), add_zero]

end HDHC.T4
