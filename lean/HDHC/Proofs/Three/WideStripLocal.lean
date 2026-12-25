module

public import HDHC.Proofs.Three.WideStripLocal.Normalized
public import HDHC.Proofs.Three.WideStripSlope.Cost
public import HDHC.Statements.Three.WideStripLocal

/-!
# The local terms and the last pair of a strip, for `e = 1/2`

`WideStripLocal.Stmt`, the lines 1, 2, 3, 5 of the table.

The bound for the loads with `𝒢_U(b) = 1` is `H13.normalized`. A general load is a multiple of such
a load, or it vanishes, and then the fields are constants (`H8.normalize`). The number of steps of
the list plays no role in these terms, so `N₀ = 1`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

open HDHC.H8 (normalize hasNetworks_of_level exists_level_data U_le_of_list zeroData_vanish)
open HDHC.X7 (scaled scaled_stripVolt scaled_stripCurrent scaled_slopeVolt scaled_slopeCurrent)

/-- AC16, (a), (b), (d): `WideStripLocal.Stmt`. -/
theorem WideStripLocal.proof : WideStripLocal.Stmt := by
  intro d 𝔟 E₀ β m₀ hd h𝔟 hE₀ hsh hm₀ hCB ρ χ hρ hχ δ hδ
  have hd1 : 1 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  refine ⟨1, le_rfl, fun N c E _ hc hE => ?_⟩
  obtain ⟨C₁, hC₁, h⟩ :=
    H13.normalized d 𝔟 E₀ β m₀ hd h𝔟 hE₀ hsh hm₀ hCB ρ χ hρ hχ δ hδ N c E hc hE
  obtain ⟨A, -, hlev⟩ := exists_level_data d 𝔟 E₀ β hd hE₀ hsh c E hc hE
  refine ⟨C₁, hC₁, fun Cw M hCw => ?_⟩
  obtain ⟨C, hC, h⟩ := h Cw M hCw
  refine ⟨C, hC, ?_⟩
  intro n S _ _ V K hn hK hV F hF hchild _ G hG b u₁ u₂ hu z₀ L ξ hL w hξ X
  have hnet := hasNetworks_of_level 𝔟 hd hc hn hK hV hF
  have hGl : ∀ i : Fin (N + 1), ((G i).L β (1 / 2) E K).PosDef := fun i => by
    have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.2
    exact (hlev n S V K hn hK hV F (G i) hF (hG.level i hi) (U_le_of_list hG hi)).posDef
  have hform : 0 ≤ F.form b := div_nonneg (Level.meanForm_nonneg hF b) (Real.sqrt_nonneg _)
  have e : lossFactor K F.U C δ * ENNReal.ofReal (w * F.form b * (L : ℝ) ^ (d - 1)) =
      ENNReal.ofReal (F.form b) *
        (lossFactor K F.U C δ * ENNReal.ofReal (w * (L : ℝ) ^ (d - 1))) := by
    rw [mul_left_comm (ENNReal.ofReal (F.form b)), ← ENNReal.ofReal_mul hform]
    congr 2
    ring
  rw [e]
  refine normalize (𝔟 := 𝔟) (c := c) (K := K) hd hc hn hK hV hF hnet (ρ := ρ) (χ := χ) (θ := ξ)
    hχ (Lm := fun i : Fin (N + 1) => (G i).L β (1 / 2) E K) hGl
    (Km := fun (i : Fin N) _ => (G i).Km)
    (fun X z a => X.stripVolt z a - X.slopeVolt z a)
    (fun X z a => X.stripCurrent z a - X.slopeCurrent z a)
    (fun X t z a => by rw [scaled_stripVolt, scaled_slopeVolt, mul_sub])
    (fun X t z a => by rw [scaled_stripCurrent, scaled_slopeCurrent, mul_sub])
    (fun X hX z a => by
      obtain ⟨h1, -, h3, -⟩ := zeroData_vanish hd1 hX z a
      rw [h1, h3, sub_zero])
    (fun X hX z a => by
      obtain ⟨-, h2, -, h4⟩ := zeroData_vanish hd1 hX z a
      rw [h2, h4, sub_zero]) ?_ b u₁ u₂ hu
  intro b' v₁ v₂ hb' hv
  exact h n S V K hn hK hV F hF hchild G hG b' v₁ v₂ hb' hv z₀ L ξ hL hξ

end HDHC
