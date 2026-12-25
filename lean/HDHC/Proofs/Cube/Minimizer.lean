module

public import HDHC.Proofs.Cube.CubeMeasurable

/-!
# The minimizer of the finite cube problem

The full form of node D2.8-wp: for irreducible networks exactly one admissible pair (as far as its
values on the cells of `F` are concerned) attains the minimum in `M_{Λ,L}[b]`; it is linear in the
load `b`, and its values are measurable functions of the maps of the cells of `F`. It is used for
(6.23).
-/

@[expose] public section

namespace HDHC

open CubeQ1

/-- There are pairs `(V M b, J M b)`, linear in the load `b` and measurable in the maps `M` on the
cells of `F`, admissible for all maps, such that for irreducible networks they attain `M_{Λ,L}[b]`
and every admissible pair that attains it agrees with them on the cells of `F`. -/
theorem exists_cube_minimizer (d n : ℕ) [NeZero d] (F : Finset (Fin d → ℤ)) :
    ∃ V J : (F → CellMap d n) → BlockVec d →ₗ[ℝ] ((Fin d → ℤ) → Terminal d n → ℝ),
      (∀ b z x, Measurable fun M => V M b z x) ∧ (∀ b z x, Measurable fun M => J M b z x) ∧
      (∀ M b, IsAdmissiblePair F b (V M b) (J M b)) ∧
      ∀ Λ : (Fin d → ℤ) → CellMap d n, (∀ z ∈ F, IsNetwork (Λ z) ∧ IsIrreducible (Λ z)) →
        ∀ b : BlockVec d,
          (F.card : ℝ)⁻¹ * ∑ z ∈ F,
              price (Λ z) (V (fun w => Λ w.1) b z) (J (fun w => Λ w.1) b z) = cubePrice Λ F b ∧
          ∀ f h : (Fin d → ℤ) → Terminal d n → ℝ, IsAdmissiblePair F b f h →
            (F.card : ℝ)⁻¹ * ∑ z ∈ F, price (Λ z) (f z) (h z) = cubePrice Λ F b →
              ∀ z ∈ F, f z = V (fun w => Λ w.1) b z ∧ h z = J (fun w => Λ w.1) b z := by
  refine ⟨fun M => (extendCells F).comp ((LinearMap.fst ℝ _ _).comp (cubeSol F M)),
    fun M => (extendCells F).comp ((LinearMap.snd ℝ _ _).comp (cubeSol F M)),
    fun b z x => ?_, fun b z x => ?_, fun M b => isCellAdmissible_cubeSol M b,
    fun Λ hΛ b => ⟨?_, fun f h H hmin z hz => ?_⟩⟩
  · by_cases hz : z ∈ F
    · simpa only [LinearMap.comp_apply, LinearMap.fst_apply, extendCells_of_mem _ hz]
        using (measurable_cubeSol b ⟨z, hz⟩ x).1
    · simp [extendCells, hz]
  · by_cases hz : z ∈ F
    · simpa only [LinearMap.comp_apply, LinearMap.snd_apply, extendCells_of_mem _ hz]
        using (measurable_cubeSol b ⟨z, hz⟩ x).2
    · simp [extendCells, hz]
  · simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]
    rw [sum_price_cubeSol hΛ, cubePrice_eq_cubeForm hΛ]
  · rcases F.eq_empty_or_nonempty with rfl | hF
    · simp at hz
    have hM : ∀ z : F, IsNetwork (Λ z.1) ∧ IsIrreducible (Λ z.1) := fun z => hΛ z.1 z.2
    have H' := isCellAdmissible_restrictPair H
    rw [sum_price_eq_cubeForm hΛ H.zeroTotal, cubePrice_eq_cubeForm hΛ] at hmin
    have h1 := mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.2 hF.card_pos.ne')) hmin
    rw [cubeForm_eq_add hM H', add_eq_left] at h1
    have h2 := eq_zero_of_cubeForm_self_eq_zero hM
      (sub_mem_loadZero H' (isCellAdmissible_cubeSol _ b)) h1
    rw [sub_eq_zero] at h2
    simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      extendCells_of_mem _ hz]
    exact ⟨congrFun (congrArg Prod.fst h2) ⟨z, hz⟩, congrFun (congrArg Prod.snd h2) ⟨z, hz⟩⟩

end HDHC
