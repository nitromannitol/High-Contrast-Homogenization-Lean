module

public import HDHC.Proofs.Three.InteriorProjection.Records
public import HDHC.Proofs.Walk.MassVariance.Records
public import HDHC.Proofs.Walk.WalkProjection.Samples
public import HDHC.Proofs.Walk.WalkRecordStart

/-!
# One procedure per cell, and the records of the walks

Helpers for `InteriorProjection.Stmt`. The procedure of the cell `z` starts in `P_z` with the law
`m_x / m(P_z)` and runs one lifetime, stopped outside a finite set of cells. The projections of a
function of the array on the records of the walks from the points of `P_z`, summed with the mass,
are bounded by the projection on the record of this procedure times `m(P_z)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.H7

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-- The walk paths of the environment. -/
abbrev WPath (d n : ℕ) := List (WalkStep (Fin d → ℤ) (Contact d n))

/-- The cells that are read on the path `l` from `y`, with the reading radius `r`. -/
def qset (r : ℕ) (y : Contact d n) (l : WPath d n) : Set (Fin d → ℤ) :=
  ⋃ v ∈ WalkPath.positions y l, (latticeBox r v.1 : Set (Fin d → ℤ))

/-- The paths from `y` that stay in the cells of `D`. -/
def stays (D : Finset (Fin d → ℤ)) (y : Contact d n) : Set (WPath d n) :=
  {l | ∀ v ∈ WalkPath.positions y l, v.1 ∈ D}

theorem self_mem_positions (y : Contact d n) (l : WPath d n) :
    y ∈ WalkPath.positions y l := by simp [WalkPath.positions]

/-- The data of the procedure of the cell `z`, stopped outside `D`. -/
structure StartRecords (E : WalkEnv d n S) (t : ℝ) (r : ℕ) (z : Fin d → ℤ)
    (D : Finset (Fin d → ℤ)) {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ)
    (P : Procedure Ξ fun _ : Fin d → ℤ => S)
    (start : Record Ξ (fun _ : Fin d → ℤ => S) → Option (Unit × Contact d n))
    (path : Record Ξ (fun _ : Fin d → ℤ => S) → List (WPath d n)) : Prop where
  measurable_start : ∀ a, MeasurableSet (start ⁻¹' {a})
  measurable_path : ∀ L, MeasurableSet (path ⁻¹' {L})
  law : ∀ X, (E.walk t X).IsAdmissible → ∀ x L,
    ν {ξ | start (P.record ξ X) = some ((), x) ∧ path (P.record ξ X) = L} =
      (if x.1 = z then ENNReal.ofReal (E.mass X x) /
          ∑ a : FacePlace d n, ENNReal.ofReal (E.mass X (z, a)) else 0) *
        ∑' l' : {l' : List (WPath d n) // WalkPath.exitCutTrips {v | v.1 ∈ D} x l' = L},
          (Pi.single 1 1 : ℕ → ℝ≥0∞) l'.1.length *
            (E.walk t X).lifetimesWeight l'.1.length x l'.1
  queried : ∀ X, (E.walk t X).IsAdmissible → ∀ᵐ ξ ∂ν, P.Stops ξ X ∧
    ∃ x, x.1 = z ∧ start (P.record ξ X) = some ((), x) ∧
      (P.record ξ X).queried = (latticeBox r z : Set (Fin d → ℤ)) ∪
        ⋃ y ∈ {y | y ∈ WalkPath.positions x (path (P.record ξ X)).flatten ∧ y.1 ∈ D},
          (latticeBox r y.1 : Set (Fin d → ℤ))

/-- The mass and the rates at `y` depend only on the cells near `y`. -/
theorem walk_local (hE : E.IsEnvironment s K U) (t : ℝ) (y : Contact d n) (X X' : Sample d S)
    (h : ∀ i ∈ latticeBox (max s.k 1) y.1, X i = X' i) :
    (E.walk t X).mass y = (E.walk t X').mass y ∧
      ∀ c z, (E.walk t X).net.rate c y z = (E.walk t X').net.rate c y z := by
  refine ⟨hE.mass_local X X' y fun z hz => h z (W8.latticeBox_subset_latticeBox (m := 0)
    (W8.self_mem_latticeBox 0 y.1) (by simp) hz), fun c z => ?_⟩
  change (∑ i, ∑ j, if glue c i = y ∧ glue c j = z ∧ i ≠ j then
      (-E.field X c i j).toNNReal else 0) =
    ∑ i, ∑ j, if glue c i = y ∧ glue c j = z ∧ i ≠ j then (-E.field X' c i j).toNNReal else 0
  by_cases hc : c ∈ latticeBox (max s.k 1) y.1
  · have h1 : E.field X c = E.field X' c := by simp only [WalkEnv.field, h c hc]
    rw [h1]
  · have h1 : ∀ i : Terminal d n, glue c i ≠ y := fun i hi => by
      refine hc (W8.mem_latticeBox.2 fun j => ?_)
      have h2 := W8.abs_glue_sub_le c i j
      rw [hi, abs_sub_comm] at h2
      exact h2.trans (by exact_mod_cast le_max_right s.k 1)
    simp [h1]

theorem exists_start_records (hd : 1 ≤ d) (hE : E.IsEnvironment s K U) (t : ℝ) (z : Fin d → ℤ)
    (D : Finset (Fin d → ℤ)) :
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (_ : StandardBorelSpace Ξ) (ν : Measure Ξ)
      (_ : IsProbabilityMeasure ν) (P : Procedure Ξ fun _ : Fin d → ℤ => S)
      (start : Record Ξ (fun _ : Fin d → ℤ => S) → Option (Unit × Contact d n))
      (path : Record Ξ (fun _ : Fin d → ℤ => S) → List (WPath d n)),
      StartRecords E t (max s.k 1) z D ν P start path := by
  classical
  have hM := W8.isMeasurableEnv hE
  set r0 : ℕ := max s.k 1 with hr0
  have hm : ∀ x, Measurable fun X => E.mass X x := hE.measurable_mass
  set σ : Unit → Sample d S → Contact d n → ℝ≥0∞ := fun _ X x =>
    if x.1 = z then ENNReal.ofReal (E.mass X x) /
      ∑ a : FacePlace d n, ENNReal.ofReal (E.mass X (z, a)) else 0 with hσ
  have hσm : ∀ (u : Unit) x, Measurable fun X => σ u X x := fun _ x => by
    by_cases hx : x.1 = z
    · simp only [σ, hx, ite_true]
      exact (hm x).ennreal_ofReal.div
        (Finset.measurable_fun_sum _ fun a _ => (hm (z, a)).ennreal_ofReal)
    · simp only [σ, hx, ite_false]
      exact measurable_const
  have hσ1 : ∀ (u : Unit) (X : Sample d S), (E.walk t X).IsAdmissible →
      ∑' x, σ u X x = 1 := fun _ X hX => by
    have hpos : ∀ x, 0 < E.mass X x := hX.mass_pos
    have hne : Nonempty (FacePlace d n) := ⟨⟨⟨0, hd⟩, fun _ => ⟨0, by positivity⟩⟩⟩
    have hS0 : ∑ a : FacePlace d n, ENNReal.ofReal (E.mass X (z, a)) ≠ 0 := by
      obtain ⟨a⟩ := hne
      intro h0
      have := (Finset.sum_eq_zero_iff.1 h0) a (Finset.mem_univ a)
      exact absurd (hpos (z, a)) (not_lt.2 (ENNReal.ofReal_eq_zero.1 this))
    have hS1 : ∑ a : FacePlace d n, ENNReal.ofReal (E.mass X (z, a)) ≠ ∞ :=
      ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top
    rw [ENNReal.tsum_prod', tsum_eq_single z (fun z' hz' => by simp [σ, hz'])]
    simp only [σ, ite_true]
    rw [tsum_fintype]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact ENNReal.mul_inv_cancel hS0 hS1
  have hσl : ∀ (u : Unit) (X X' : Sample d S), (∀ i ∈ latticeBox r0 z, X i = X' i) →
      σ u X = σ u X' := fun _ X X' h => by
    have h1 : ∀ a : FacePlace d n, E.mass X (z, a) = E.mass X' (z, a) := fun a =>
      (walk_local hE t (z, a) X X' h).1
    funext x
    by_cases hx : x.1 = z
    · obtain ⟨x1, a⟩ := x
      subst hx
      simp only [σ, h1]
    · simp only [σ, hx, ite_false]
  obtain ⟨Ξ, i1, i2, ν, P, start, path, h1, h2, h3, h4, h5⟩ :=
    WalkRecordStart.proof (Fin d → ℤ) (Contact d n) (Fin d → ℤ) Unit (fun _ => S) (E.walk t)
      (fun x => latticeBox r0 x.1) (2 * E.rateBound) t (fun _ => ⟨rfl, rfl⟩) (hM.rate t) hm
      (fun x X X' h => walk_local hE t x X X' h) (Pi.single 1 1) 1
      (fun _ => latticeBox r0 z) σ (fun _ => {x | x.1 ∈ D}) (tsum_pi_single 1 1) (by simp)
      hσm hσ1 hσl
  have hlaw : ∀ X, (E.walk t X).IsAdmissible → ∀ x L,
      ν {ξ | start (P.record ξ X) = some ((), x) ∧ path (P.record ξ X) = L} =
        σ () X x * ∑' l' : {l' : List (WPath d n) //
            WalkPath.exitCutTrips {v | v.1 ∈ D} x l' = L},
          (Pi.single 1 1 : ℕ → ℝ≥0∞) l'.1.length *
            (E.walk t X).lifetimesWeight l'.1.length x l'.1 := fun X hX x L => by
    rw [h4 X hX () x L, Pi.one_apply, one_mul]
  refine ⟨Ξ, i1, i2, ν, h1, P, start, path, h2, h3, hlaw, fun X hX => ?_⟩
  have hcell : ∀ᵐ ξ ∂ν, ∀ x, start (P.record ξ X) = some ((), x) → x.1 = z := by
    refine ae_all_iff.2 fun x => ?_
    by_cases hx : x.1 = z
    · exact Filter.Eventually.of_forall fun _ _ => hx
    have h0 : ∀ L, ν {ξ | start (P.record ξ X) = some ((), x) ∧ path (P.record ξ X) = L} =
        0 := fun L => by
      rw [hlaw X hX x L]
      simp only [σ, hx, ite_false, zero_mul]
    have h6 : ν {ξ | start (P.record ξ X) = some ((), x)} = 0 := by
      refine measure_mono_null (t := ⋃ L, {ξ | start (P.record ξ X) = some ((), x) ∧
        path (P.record ξ X) = L}) (fun ξ hξ => Set.mem_iUnion.2 ⟨_, hξ, rfl⟩)
        (measure_iUnion_null h0)
    exact ae_iff.2 (measure_mono_null (fun ξ hξ => (Classical.not_imp.1 hξ).1) h6)
  filter_upwards [h5 X hX, hcell] with ξ hξ hc
  obtain ⟨hs, u, x, hstart, hq⟩ := hξ
  exact ⟨hs, x, hc x hstart, hstart, hq⟩

end HDHC.H7
