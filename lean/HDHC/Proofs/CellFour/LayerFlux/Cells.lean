module

public import HDHC.Defs.Cell.RefinedFields
public import HDHC.Proofs.Cell.PatchPairing.Geometry
public import HDHC.Proofs.Cell.PatchPairing.Restrict
import HDHC.Defs.Network.Facts
import HDHC.Proofs.Cell.Closing
import HDHC.Proofs.Cell.ForwardMeanMeasurable
import HDHC.Proofs.Cell.RobinMean

/-!
# The cubes of one generation of the cell

For `LayerFlux.Stmt`. The generation `l` consists of the descendants `C6.sub 0 l m` of side `3^{-l}`
of the cell at the origin.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.CellC.LayerFlux

variable {d : ℕ}

theorem sub_subset (l : ℕ) (m : Fin d → Fin (3 ^ l)) :
    (C6.sub 0 l m).toSet ⊆ (unitCell (0 : Fin d → ℤ)).toSet :=
  C3.toSet_subset_of_isTriadicDescendant (C6.descendant_sub 0 l m) one_pos

theorem center_mem (l : ℕ) (m : Fin d → Fin (3 ^ l)) :
    (C6.sub 0 l m).center ∈ (C6.sub 0 l m).toSet := fun i => by
  have := C6.mesh_pos l
  rw [C6.sub_side]
  constructor <;> linarith

theorem mem_closedCell {x : Vec d} (hx : x ∈ (unitCell (0 : Fin d → ℤ)).toSet) :
    x ∈ closedCell d := fun i => by
  have h := hx i
  simp only [unitCell, intVec, Pi.zero_apply, Int.cast_zero] at h
  exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩

theorem eucDist_le {x y : Vec d} {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, |x i - y i| ≤ s) :
    eucDist x y ≤ √d * s := by
  have h1 : vecNormSq (x - y) ≤ d * s ^ 2 := by
    have h2 : ∀ i, (x - y) i * (x - y) i ≤ s ^ 2 := fun i => by
      rw [Pi.sub_apply, ← sq]
      exact sq_le_sq' (abs_le.1 (h i)).1 (abs_le.1 (h i)).2
    simp only [vecNormSq, vecDot]
    exact (Finset.sum_le_sum fun i _ => h2 i).trans_eq (by simp)
  refine (Real.sqrt_le_sqrt h1).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hs]

theorem eucDist_center_le {D : Cube d} (hD : 0 ≤ D.side) {x : Vec d} (hx : x ∈ D.toSet) :
    eucDist x D.center ≤ √d * D.side :=
  eucDist_le hD fun i => abs_le.2 ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

theorem sub_injective (l : ℕ) : Function.Injective (C6.sub (d := d) 0 l) := fun m m' h => by
  by_contra hne
  exact Set.disjoint_left.1 (C6.sub_disjoint 0 l hne) (center_mem l m) (h ▸ center_mem l m)

theorem isCellUnion_cube {Q D : Cube d} (h : IsTriadicDescendant Q D) {k : ℕ}
    (hD : D.side = mesh k) : IsCellUnion Q (mesh k) 1 D.toBox :=
  ⟨{D}, by simp, by simp [h, hD], by simp⟩

theorem sum_gen [NeZero d] (l : ℕ) {f : Vec d → ℝ}
    (hf : IntegrableOn f (unitCell (0 : Fin d → ℤ)).toSet) :
    ∫ x in (unitCell (0 : Fin d → ℤ)).toSet, f x =
      ∑ m : Fin d → Fin (3 ^ l), ∫ x in (C6.sub 0 l m).toSet, f x := by
  have h := C6.setIntegral_eq_sum (z := (0 : Fin d → ℤ)) (l := l)
    (isCellUnion_cube (Q := unitCell 0) (D := unitCell 0) .refl (k := 0)
      (by simp [unitCell, mesh])) (Nat.zero_le _) hf
  have e : C6.inside (0 : Fin d → ℤ) (unitCell 0).toBox l = Finset.univ :=
    Finset.eq_univ_of_forall fun m => C6.mem_inside.2 (sub_subset l m)
  rw [e] at h
  exact h

/-- The parent of a cube of the generation `l + 1`. -/
def parent (l : ℕ) (m : Fin d → Fin (3 ^ (l + 1))) : Fin d → Fin (3 ^ l) := fun j =>
  ⟨(m j : ℕ) / 3, by
    have h1 := (m j).2
    have h2 : (3 : ℕ) ^ (l + 1) = 3 ^ l * 3 := pow_succ 3 l
    omega⟩

theorem subset_parent (l : ℕ) (m : Fin d → Fin (3 ^ (l + 1))) :
    (C6.sub 0 (l + 1) m).toSet ⊆ (C6.sub 0 l (parent l m)).toSet := by
  have h := C6.sub_third (0 : Fin d → ℤ) l (parent l m)
    (fun j => ⟨(m j : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩) m
    fun j => (Nat.div_add_mod _ _).symm
  rw [← h]
  exact C3.toSet_subset_of_isTriadicDescendant (.third .refl _) (C6.mesh_pos l)

theorem sum_children [NeZero d] (l : ℕ) (q : Fin d → Fin (3 ^ l)) {f : Vec d → ℝ}
    (hf : IntegrableOn f (C6.sub 0 l q).toSet) :
    ∫ x in (C6.sub 0 l q).toSet, f x =
      ∑ m ∈ Finset.univ.filter (fun m => parent l m = q),
        ∫ x in (C6.sub 0 (l + 1) m).toSet, f x := by
  have h := C6.setIntegral_eq_sum (z := (0 : Fin d → ℤ)) (l := l + 1)
    (isCellUnion_cube (C6.descendant_sub 0 l q) (C6.sub_side 0 l q)) (Nat.le_succ _) hf
  have e : C6.inside (0 : Fin d → ℤ) (C6.sub 0 l q).toBox (l + 1) =
      Finset.univ.filter (fun m => parent l m = q) := by
    ext m
    rw [C6.mem_inside, Finset.mem_filter, Cube.toBox_toSet]
    refine ⟨fun hm => ⟨Finset.mem_univ _, ?_⟩, fun hm => hm.2 ▸ subset_parent l m⟩
    by_contra hne
    exact Set.disjoint_left.1 (C6.sub_disjoint 0 l hne) (subset_parent l m (center_mem _ m))
      (hm (center_mem _ m))
  rw [e] at h
  exact h

/-! ## The solution on the cubes -/

section Field

variable {n m : ℕ} {a : CoeffSpace d}
  {Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet}

/-- The restriction of the solution to a cube of the generation `l`. -/
def onSub (Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet) (l : ℕ)
    (k : Fin d → Fin (3 ^ l)) : Fin m → H1Function (C6.sub 0 l k).toBox.toSet :=
  fun i => C6.restrictH1 (sub_subset l k) (Z i)

theorem isWeakSolution_onSub [NeZero d] {Λ : Type} [Fintype Λ]
    {𝒦 : ContactSystem d Λ} {f : Fin m → Λ → ℝ} {g : Fin m → Vec d → ℝ}
    (hZ : ∀ i, IsForwardExtension (unitCell 0).toBox 𝒦 a.field (f i) (Z i) (g i)) (l : ℕ)
    (k : Fin d → Fin (3 ^ l)) (i : Fin m) : IsWeakSolution a.field (onSub Z l k i) := by
  intro v
  have hsub := sub_subset l k
  have hQm : MeasurableSet (C6.sub (0 : Fin d → ℤ) l k).toSet := C6.sub_measurableSet 0 l k
  have hO : (unitCell (0 : Fin d → ℤ)).toBox.IsNondegenerate := C6.cell_nondeg 0
  set w := H10Function.ofLib (v.toLib.extendByZeroToOpenSuperset hQm
    (unitCell (0 : Fin d → ℤ)).toBox.isOpen_toSet hsub) with hw
  have h := (hZ i).weak w.toH1Function _ ((TraceZero.proof d _ hO).1 w)
  simp only [zero_mul, integral_zero, mul_zero, Finset.sum_const_zero] at h
  have e : ∀ x, vecDot (w.grad x) (matVecMul (a.field x) ((Z i).grad x)) =
      (C6.sub (0 : Fin d → ℤ) l k).toSet.indicator
        (fun x => vecDot (v.grad x) (matVecMul (a.field x) ((Z i).grad x))) x := fun x => by
    have h3 : w.grad x = (C6.sub (0 : Fin d → ℤ) l k).toSet.indicator v.grad x := rfl
    rw [h3]
    by_cases hx : x ∈ (C6.sub (0 : Fin d → ℤ) l k).toSet
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, vecDot]
  simp only [e] at h
  rw [setIntegral_indicator hQm] at h
  have h' : (unitCell (0 : Fin d → ℤ)).toBox.toSet ∩ (C6.sub 0 l k).toSet =
      (C6.sub 0 l k).toSet := Set.inter_eq_self_of_subset_right hsub
  rw [h'] at h
  exact h

/-- The energies of the cubes of one generation add up to at most the energy of the network. -/
theorem sum_gradEnergy [NeZero d] {Λ : CellMap d n} (hΛ : IsCellRobinMap a.field 0 Λ)
    {v : Terminal d n → Volt m} {g : Fin m → Vec d → ℝ}
    (hZ : ∀ i, IsForwardExtension (unitCell 0).toBox ((unitCell 0).contacts n (mesh n)⁻¹)
      a.field (fun x => v x i) (Z i) (g i)) (l : ℕ) :
    ∑ k : Fin d → Fin (3 ^ l), gradEnergy (C6.sub 0 l k).toSet a.field (onSub Z l k) ≤
      energy Λ v := by
  have ha : IsEllipticOn (unitCell (0 : Fin d → ℤ)).toBox.toSet a.field :=
    RobinMean.ellipticOn_unitCell a 0
  have hO : (unitCell (0 : Fin d → ℤ)).toBox.IsNondegenerate := C6.cell_nondeg 0
  have hint : ∀ i, Integrable (fun x => vecDot ((Z i).grad x)
      (matVecMul (a.field x) ((Z i).grad x)))
      (volume.restrict (unitCell (0 : Fin d → ℤ)).toSet) := fun i =>
    C3.integrable_flux ha (Z i).gradMemL2 (Z i).gradMemL2
  have e : ∑ k : Fin d → Fin (3 ^ l), gradEnergy (C6.sub 0 l k).toSet a.field (onSub Z l k) =
      gradEnergy (unitCell (0 : Fin d → ℤ)).toSet a.field Z :=
    (sum_gen l (integrable_finsetSum _ fun i _ => hint i)).symm
  rw [e, gradEnergy, integral_finsetSum _ fun i _ => hint i, energy_eq_sum_components]
  refine Finset.sum_le_sum fun i _ => ?_
  have hσ : (0 : ℝ) < (mesh n)⁻¹ := inv_pos.2 (C6.mesh_pos n)
  obtain ⟨hV, -⟩ := CellContacts.proof d (unitCell (0 : Fin d → ℤ)) (by norm_num [unitCell]) n
    (mesh n)⁻¹ hσ
  obtain ⟨-, hen, -⟩ := RobinEnergy.proof d _ hO a.field ha _ _ hV Λ hΛ _ (Z i) (g i) (hZ i)
  rw [hen]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ =>
    mul_nonneg (hV.cond_pos x).le (integral_nonneg fun _ => sq_nonneg _))

end Field

end HDHC.CellC.LayerFlux
