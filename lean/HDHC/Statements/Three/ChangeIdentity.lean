module

public import HDHC.Defs.Walk.Observation

/-!
# The exact difference of a corrected test between two samples
-/

@[expose] public section

open Matrix

namespace HDHC

/-- AC17f, for two samples and any dimension. The test is `Σ_C (⟨𝖠_C v, l_C⟩ + ⟨k_C, v⟩ / √U) +
⟨g, v - f⟩_m`, with data `l`, `k`, `g` of finite support that may differ between the samples. The
function `w` is the adjoint solution in the first sample, `f(x) = p · x`. The functions `v` (in
the text `ũ`) and `w'` (in the text `w̃`) are arbitrary functions that differ from `u₂` and `w` at
finitely many terminals only. The terms of both infinite sums vanish off a finite set. -/
def ChangeIdentity.Stmt : Prop :=
  ∀ (d n k : ℕ) (U κ₀ c₁ t : ℝ) (A₁ A₂ : (Fin d → ℤ) → CellMap d n) (H₁ H₂ : (Fin d → ℤ) → ℝ)
    (m₁ m₂ : Contact d n → ℝ), 1 ≤ d → 1 ≤ t →
    IsNetworkField U c₁ κ₀ A₁ H₁ → IsNetworkField U c₁ κ₀ A₂ H₂ →
    IsSpeedMass c₁ k A₁ H₁ m₁ → IsSpeedMass c₁ k A₂ H₂ m₂ →
    ∀ O B : Finset (Fin d → ℤ), ContainsChanges (O : Set (Fin d → ℤ)) A₁ A₂ m₁ m₂ →
    ∀ (p : Vec d) (l₁ l₂ k₁ k₂ : (Fin d → ℤ) → Terminal d n → ℝ) (g₁ g₂ v w' : Contact d n → ℝ),
      (∀ z ∉ B, l₁ z = 0 ∧ l₂ z = 0 ∧ k₁ z = 0 ∧ k₂ z = 0 ∧ ∀ s, g₁ (z, s) = 0 ∧ g₂ (z, s) = 0) →
      let f : Contact d n → ℝ := fun y => vecDot p y.point
      let u₁ := affineVolt κ₀ t A₁ m₁ p
      let u₂ := affineVolt κ₀ t A₂ m₂ p
      let T₁ : (Fin d → ℤ) → (Contact d n → ℝ) → ℝ := fun z u =>
        (A₁ z *ᵥ cellVolt u z) ⬝ᵥ l₁ z + (√U)⁻¹ * (k₁ z ⬝ᵥ cellVolt u z)
      let T₂ : (Fin d → ℤ) → (Contact d n → ℝ) → ℝ := fun z u =>
        (A₂ z *ᵥ cellVolt u z) ⬝ᵥ l₂ z + (√U)⁻¹ * (k₂ z ⬝ᵥ cellVolt u z)
      let w : Contact d n → ℝ := fun x =>
        t * (fieldWalk κ₀ (fun z => (A₁ z)ᵀ) m₁ t).resolvent (fun y =>
          (glueSum (fun z => (A₁ z)ᵀ *ᵥ l₁ z + (√U)⁻¹ • k₁ z) y + m₁ y * g₁ y) / m₁ y) x
      {y | v y ≠ u₂ y ∨ w' y ≠ w y}.Finite →
      (∑ z ∈ B, (T₂ z u₂ + faceSum z fun y => m₂ y * g₂ y * (u₂ y - f y))) -
          ∑ z ∈ B, (T₁ z u₁ + faceSum z fun y => m₁ y * g₁ y * (u₁ y - f y)) =
        ∑ z ∈ B, (T₂ z u₂ - T₁ z v + (faceSum z fun y => m₂ y * g₂ y * (u₂ y - f y)) -
            faceSum z fun y => m₁ y * g₁ y * (v y - f y)) +
          ∑' z, ((A₁ z *ᵥ cellVolt v z) ⬝ᵥ cellVolt w z -
            (A₂ z *ᵥ cellVolt u₂ z) ⬝ᵥ cellVolt w' z) +
          t⁻¹ * ∑' y, (m₁ y * (v y - f y) * w y - m₂ y * (u₂ y - f y) * w' y)

end HDHC
