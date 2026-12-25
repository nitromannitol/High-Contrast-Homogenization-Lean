module

public import HDHC.Defs.Compact.FirstList

/-!
# The existence of the first list
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- The first list with `N₁` steps below a level of the class `c`. It has the class constant
`c_{N₁+1}`, because the step from `Λ_U` to `Λ_W` is one more reduction; `Λ_U` is in that class. -/
theorem IsChainConst.exists_firstList {d : ℕ} {𝔟 : CompactBase} {cN : ℝ → ℕ → ℝ}
    (h : IsChainConst d 𝔟 cN) {c η : ℝ} (hc : 1 ≤ c) (hη : 0 ≤ η) (hη1 : η < 1) {N₁ : ℕ}
    (hN : 1 ≤ N₁) {n : ℕ} {S : Type} [MeasurableSpace S] [StandardBorelSpace S]
    {V : CellEnv d S} {K : ℝ} (hn : 1 ≤ n) (hK : 1 < K) (hV : IsCellEnv 𝔟 K V) {F : Level d n S}
    (hF : IsLevel V c F) : IsLevel V (cN c (N₁ + 1)) F ∧
      ∃ G : ℕ → Level d n S, IsFirstList 𝔟 V (cN c (N₁ + 1)) η N₁ F G := by
  have hU0 : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
  have hN0 : (0 : ℝ) < N₁ := by exact_mod_cast hN
  let p : ℕ → ℝ := fun j => (1 - η) * ((N₁ - j : ℕ) : ℝ) / N₁
  let Z : ℕ → ℝ
    | 0 => F.U
    | j + 1 => F.U ^ p j
  have hp0 : ∀ j, 0 ≤ p j := fun j =>
    div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hN0.le
  have hp1 : ∀ j, p (j + 1) ≤ p j := fun j => by
    have : ((N₁ - (j + 1) : ℕ) : ℝ) ≤ ((N₁ - j : ℕ) : ℝ) := by exact_mod_cast by omega
    simp only [p]
    gcongr
  have hpN : p 0 = 1 - η := by simp only [p, Nat.sub_zero]; field_simp
  have hZ : Antitone Z := antitone_nat_of_succ_le fun j => by
    cases j with
    | zero =>
      change F.U ^ p 0 ≤ F.U
      calc F.U ^ p 0 ≤ F.U ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hF.one_le (by linarith)
        _ = F.U := Real.rpow_one _
    | succ j => exact Real.rpow_le_rpow_of_exponent_le hF.one_le (hp1 j)
  have hZ1 : ∀ j, 1 ≤ Z j := fun j => by
    cases j with
    | zero => exact hF.one_le
    | succ j => exact Real.one_le_rpow hF.one_le (hp0 j)
  obtain ⟨G, hG0, hGl, hGr⟩ := h.chain c (N₁ + 1) hc n S V K hn hK hV F hF Z rfl hZ hZ1
  have hidx : ∀ i ≤ N₁, N₁ + 1 - i = (N₁ - i) + 1 := fun i hi => by omega
  have hUG : ∀ i ≤ N₁, (G (N₁ + 1 - i)).U = F.U ^ ((1 - η) * i / N₁) := fun i hi => by
    rw [(hGl _ (by omega)).1, hidx i hi]
    change F.U ^ p (N₁ - i) = _
    simp only [p, show N₁ - (N₁ - i) = i by omega]
  refine ⟨hG0 ▸ (hGl 0 (by omega)).2, fun i => G (N₁ + 1 - i),
    ⟨fun i hi => (hGl _ (by omega)).2, ?_, fun i hi => ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · rw [hUG 0 (by omega)]
    simp
  · have := hGr (N₁ - i) (by omega)
    rwa [show N₁ - i + 1 = N₁ + 1 - i by omega, show N₁ - i = N₁ + 1 - (i + 1) by omega] at this
  · rw [hUG _ hi.le, hUG _ hi, ← Real.rpow_add hU0]
    refine Real.rpow_le_rpow_of_exponent_le hF.one_le ?_
    push_cast
    rw [← add_div]
    gcongr
    linarith
  · have := hGr 0 (by omega)
    rwa [hG0, zero_add, show 1 = N₁ + 1 - N₁ by omega] at this
  · rw [hUG N₁ le_rfl]
    congr 1

end HDHC
