module

public import HDHC.Statements.CellFour.ChainPrices
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Comparison along a branch with a general constant

The argument is that of `LevelPrices.proof` with `κ` in place of the numerical constants.
-/

public section

namespace HDHC

theorem ChainPrices.proof : ChainPrices.Stmt := by
  intro X _ κ k V Λ hκ hV hE
  have hpos : ∀ j ≤ k, 0 < V j := fun j hj => lt_of_lt_of_le one_pos (hV j hj)
  have main : ∀ j ≤ k,
      (∀ f : X → ℝ, energy (Λ j) f ≤ κ ^ j * √(V 0 / V j) * energy (Λ 0) f) ∧
      ∀ f h : X → ℝ, IsZeroTotal h →
        price (Λ 0) f h / √(V 0) ≤ κ ^ j * (price (Λ j) f h / √(V j)) ∧
        price (Λ j) f h / √(V j) ≤ κ ^ j * (V 0 / V j) * (price (Λ 0) f h / √(V 0)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h0 := hpos 0 hj
      refine ⟨fun f => ?_, fun f h _ => ⟨?_, ?_⟩⟩ <;> simp [div_self h0.ne']
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2⟩ := ih (by omega)
      have h0 := hpos 0 (by omega)
      have hj0 := hpos j (by omega)
      have hj1 := hpos (j + 1) hj
      have s0 := Real.sqrt_pos.2 h0
      have sj := Real.sqrt_pos.2 hj0
      have sj1 := Real.sqrt_pos.2 hj1
      refine ⟨fun f => ?_, fun f h hh => ⟨?_, ?_⟩⟩
      · refine ((hE j (by omega)).energy_le f).1.trans ?_
        refine (mul_le_mul_of_nonneg_left (i1 f) (by positivity)).trans (le_of_eq ?_)
        rw [Real.sqrt_div hj0.le, Real.sqrt_div h0.le, Real.sqrt_div h0.le]
        field_simp
        ring
      · refine (i2 f h hh).1.trans ?_
        have := ((hE j (by omega)).price_le f h hh).2
        rw [Real.sqrt_div hj0.le] at this
        rw [pow_succ, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ sj]
        refine this.trans (le_of_eq ?_)
        field_simp
      · have := ((hE j (by omega)).price_le f h hh).1
        rw [Real.sqrt_div hj0.le] at this
        have h3 := (i2 f h hh).2
        calc price (Λ (j + 1)) f h / √(V (j + 1))
            ≤ (κ * (√(V j) / √(V (j + 1))) * price (Λ j) f h) / √(V (j + 1)) := by
              gcongr
          _ = κ * (V j / V (j + 1)) * (price (Λ j) f h / √(V j)) := by
              have a := Real.mul_self_sqrt hj0.le
              have b := Real.mul_self_sqrt hj1.le
              rw [← a, ← b]
              simp only [Real.sqrt_mul_self, Real.sqrt_nonneg]
              field_simp
          _ ≤ κ * (V j / V (j + 1)) *
                (κ ^ j * (V 0 / V j) * (price (Λ 0) f h / √(V 0))) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = _ := by field_simp; ring
  exact main k le_rfl

end HDHC
