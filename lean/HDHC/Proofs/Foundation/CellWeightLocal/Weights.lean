module

public import HDHC.Bridge.Descendants

/-!
# Descendants of a cube and measurability of the weight `H_Q`

Helper for `HDHC.CellWeightLocal.Stmt`: a cube has countably many triadic descendants, they lie in
the cube, and the weight is measurable for every σ-field that makes the matrices of the descendants
measurable.
-/

public section

open MeasureTheory

namespace HDHC.F2

variable {d : ℕ}

theorem countable_descendants (Q : Cube d) : {Q' | IsTriadicDescendant Q Q'}.Countable := by
  refine (Set.countable_range fun l : List (Fin d → Fin 3) => l.foldl Cube.third Q).mono ?_
  intro Q' h
  induction h with
  | refl => exact ⟨[], rfl⟩
  | third _ e ih =>
    obtain ⟨l, rfl⟩ := ih
    exact ⟨l ++ [e], by simp⟩

private theorem third_toSet_subset (Q : Cube d) (hQ : 0 < Q.side) (e : Fin d → Fin 3) :
    (Q.third e).toSet ⊆ Q.toSet := by
  intro x hx i
  have h := hx i
  simp only [Cube.third] at h
  have h0 : (0 : ℝ) ≤ ((e i : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : ((e i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (e i).2
  constructor <;> nlinarith [h.1, h.2]

theorem descendant_toSet_subset {Q Q' : Cube d} (h : IsTriadicDescendant Q Q') (hQ : 0 < Q.side) :
    Q'.toSet ⊆ Q.toSet := by
  induction h with
  | refl => exact subset_rfl
  | third h e ih => exact (third_toSet_subset _ (h.side_pos hQ) e).trans ih

theorem coeffSigma_le_of_subset {U V : Set (Vec d)} (h : U ⊆ V) :
    coeffSigma d U ≤ coeffSigma d V := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro s ⟨e, e', φ, hφ, t, ht, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom
    ⟨e, e', φ, ⟨hφ.contDiff, hφ.hasCompactSupport, hφ.tsupport_subset.trans h⟩, t, ht, rfl⟩

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- `‖E^{-1/2} A E^{-1/2}‖` is continuous in the entries of `A`. -/
theorem measurable_blockRelNorm {α : Type*} [MeasurableSpace α] {A : α → BlockMat d}
    (E : BlockMat d) (hA : ∀ i j, Measurable fun a => blockMatEntry (A a) i j) :
    Measurable fun a => blockRelNorm (A a) E := by
  set C : Matrix (BlockCoord d) (BlockCoord d) ℝ := CFC.sqrt (blockFull E)⁻¹ with hC
  have hg : Continuous fun M : BlockCoord d → BlockCoord d → ℝ =>
      ‖Matrix.toEuclideanCLM (n := BlockCoord d) (𝕜 := ℝ) (C * Matrix.of M * C)‖ := by
    have hmul : Continuous fun M : BlockCoord d → BlockCoord d → ℝ => C * Matrix.of M * C := by
      have h1 : Continuous fun M : BlockCoord d → BlockCoord d → ℝ => Matrix.of M :=
        continuous_id
      exact (continuous_const.matrix_mul h1).matrix_mul continuous_const
    exact ((Matrix.toEuclideanCLM (n := BlockCoord d)
      (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional.comp hmul).norm
  exact hg.measurable.comp (Measurable.of_eval fun i => Measurable.of_eval fun j => hA i j)

theorem measurable_cellWeight {m : MeasurableSpace (CoeffSpace d)} (E₀ : BlockMat d) (γ : ℝ)
    (Q : Cube d) (h : ∀ Q', IsTriadicDescendant Q Q' → ∀ α β : BlockCoord d,
      Measurable[m] fun a : CoeffSpace d => blockMatEntry (responseMatrix Q'.toSet a.field) α β) :
    Measurable[m] (cellWeight E₀ γ Q) := by
  refine measurable_const.max (Measurable.biSup _ (countable_descendants Q) fun Q' hQ' => ?_)
  exact ((measurable_blockRelNorm E₀ (h Q' hQ')).const_mul _).ennreal_ofReal

end HDHC.F2
