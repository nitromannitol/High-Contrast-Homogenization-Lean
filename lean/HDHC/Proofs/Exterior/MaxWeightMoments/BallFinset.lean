module

public import HDHC.Defs.Exterior.ThinBox

/-!
# The cells of a ball as a finite set

Helper for `MaxWeightMoments`, `TotalCosts` and `FarCosts`: the integer points at distance at most
`R` from a point of `ℝ⁴` form a set of at most `(2 R + 1)⁴` elements.
-/

public section

open MeasureTheory

namespace HDHC.X10

/-- The cells of a ball, as a finite set with at most `(2 R + 1)^4` elements. -/
theorem exists_ballFinset (x₀ : Vec 4) {R : ℝ} (hR : 0 ≤ R) :
    ∃ A : Finset (Fin 4 → ℤ), (∀ z, ‖intVec z - x₀‖ ≤ R → z ∈ A) ∧
      (A.card : ℝ) ≤ (2 * R + 1) ^ 4 := by
  refine ⟨Finset.Icc (fun i => ⌈x₀ i - R⌉) (fun i => ⌊x₀ i + R⌋), fun z hz => ?_, ?_⟩
  · have h : ∀ i, |(z i : ℝ) - x₀ i| ≤ R := fun i => by
      have := (norm_le_pi_norm (intVec z - x₀) i).trans hz
      simpa [intVec] using this
    refine Finset.mem_Icc.2 ⟨fun i => Int.ceil_le.2 ?_, fun i => Int.le_floor.2 ?_⟩
    · linarith [(abs_le.1 (h i)).1]
    · linarith [(abs_le.1 (h i)).2]
  · rw [Pi.card_Icc]
    push_cast
    calc ∏ i : Fin 4, ((Finset.Icc ⌈x₀ i - R⌉ ⌊x₀ i + R⌋).card : ℝ)
        ≤ ∏ _i : Fin 4, (2 * R + 1) := by
          refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
          have h1 : ((Finset.Icc ⌈x₀ i - R⌉ ⌊x₀ i + R⌋).card : ℤ) =
              max (⌊x₀ i + R⌋ + 1 - ⌈x₀ i - R⌉) 0 := by
            rw [Int.card_Icc, Int.toNat_eq_max]
          have h2 : ((Finset.Icc ⌈x₀ i - R⌉ ⌊x₀ i + R⌋).card : ℝ) =
              max ((⌊x₀ i + R⌋ : ℝ) + 1 - ⌈x₀ i - R⌉) 0 := by exact_mod_cast h1
          rw [h2]
          refine max_le ?_ (by linarith)
          linarith [Int.floor_le (x₀ i + R), Int.le_ceil (x₀ i - R)]
      _ = _ := by simp

end HDHC.X10
