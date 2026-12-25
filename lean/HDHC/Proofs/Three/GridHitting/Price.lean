module

public import HDHC.Proofs.Three.GridHitting.Current
public import HDHC.Proofs.Network.PriceValues
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Proofs.Walk.UnitPriceBounds.DualEnergy

/-!
# The price of the trial pair on one cell

Helpers for `GridHitting.Stmt`. The trial voltage `g + y` and the trial current `κ⁰ + h'` of a cell
are the sums of the load at the center of the cell plus the pair `(y, h')`, and of the errors of the
sampling of `g` and `K ∇g`.
-/

public section

open Matrix
open scoped ContDiff

namespace HDHC.GridHit

variable {d n : ℕ}

/-- `Q(a + b) ≤ 2 Q(a) + 2 Q(b)`. -/
theorem unitPrice_add_le {U : ℝ} {A : CellMap d n} (hn : IsNetwork A) (hi : IsIrreducible A)
    (f f' : Terminal d n → ℝ) {h h' : Terminal d n → ℝ} (hh : IsZeroTotal h)
    (hh' : IsZeroTotal h') :
    unitPrice U A (f + f') (h + h') ≤ 2 * unitPrice U A f h + 2 * unitPrice U A f' h' := by
  have hz : ∀ {w : Terminal d n → ℝ}, IsZeroTotal w → IsZeroTotal ((√U)⁻¹ • w) := fun hw => by
    simp only [IsZeroTotal, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hw ⊢
    rw [hw, mul_zero]
  obtain ⟨s, hs⟩ := PriceN2.exists_price_solution hn hi f (hz hh)
  obtain ⟨s', hs'⟩ := PriceN2.exists_price_solution hn hi f' (hz hh')
  have h3 : symPart A *ᵥ (s + s') = (√U)⁻¹ • (h + h') - antiPart A *ᵥ (f + f') := by
    rw [mulVec_add, mulVec_add, hs, hs', smul_add]
    abel
  unfold unitPrice
  rw [PriceN2.price_eq_of_solution hn hs, PriceN2.price_eq_of_solution hn hs',
    PriceN2.price_eq_of_solution hn h3]
  have h1 := WalkW5.energy_add_le_two hn f f'
  have h2 := WalkW5.energy_add_le_two hn s s'
  linarith

private theorem isZeroTotal_add' {h h' : Terminal d n → ℝ} (hh : IsZeroTotal h)
    (hh' : IsZeroTotal h') : IsZeroTotal (h + h') := by
  simp only [IsZeroTotal, Pi.add_apply, Finset.sum_add_distrib] at hh hh' ⊢
  rw [hh, hh', add_zero]

private theorem isZeroTotal_sub' {h h' : Terminal d n → ℝ} (hh : IsZeroTotal h)
    (hh' : IsZeroTotal h') : IsZeroTotal (h - h') := by
  simp only [IsZeroTotal, Pi.sub_apply, Finset.sum_sub_distrib] at hh hh' ⊢
  rw [hh, hh', sub_zero]

/-- The price of the trial pair on one cell. -/
theorem price_trial (d : ℕ) (hd : 1 ≤ d) (c₁ : ℝ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ A : CellMap d n, IsRegularCellMap U c₁ H A →
    ∀ (g : Vec d → ℝ), ContDiff ℝ ∞ g → ∀ (B E : ℝ), 0 ≤ B →
      (∀ a b u : Vec d, |dir a (dir b g) u| ≤ B * ‖a‖ * ‖b‖) →
    ∀ (K : Mat d), Kᵀ = -K → ∀ (z : Fin d → ℤ),
      (∀ i, |flux K (fun w => g (intVec w)) z i - (K *ᵥ vgrad g (intVec z)) i| ≤ E) →
      (∀ i, |flux K (fun w => g (intVec w)) (z - Pi.single i 1) i -
        (K *ᵥ vgrad g (intVec z)) i| ≤ E) →
    ∀ (y h : Terminal d n → ℝ), IsZeroTotal h →
      unitPrice U A (fun a => g (intVec z + a.point) + y a)
          (curr0 K (fun w => g (intVec w)) z + h) ≤
        2 * unitPrice U A (cellFlatVolt (vgrad g (intVec z)) + y)
            (flatCurrent (K *ᵥ vgrad g (intVec z)) + h) +
          2 * (c * H ^ c * (B ^ 2 + 2 * d * E ^ 2)) := by
  obtain ⟨c, hc1, hu⟩ := UnitPriceBounds.proof d c₁ hd
  refine ⟨c, hc1, fun n U H hU hH A hA g hg B E hB h2 K hK z hE1 hE2 y h hh => ?_⟩
  have hn := hA.isNetwork
  have hi := hA.isIrreducible
  obtain ⟨-, -, -, h4⟩ := hu n U H hU hH A hA
  set φ : (Fin d → ℤ) → ℝ := fun w => g (intVec w)
  set p := vgrad g (intVec z)
  set ρ : Terminal d n → ℝ :=
    fun a => g (intVec z + a.point) - g (intVec z) - cellFlatVolt p a with hρ
  set κ : Terminal d n → ℝ := curr0 K φ z - flatCurrent (K *ᵥ p) with hκ
  have hfc : IsZeroTotal (flatCurrent (d := d) (n := n) (K *ᵥ p)) := isZeroTotal_flatCurrent _
  have hκ0 : IsZeroTotal κ := isZeroTotal_sub' (isZeroTotal_curr0 K hK φ z) hfc
  have e1 : (fun a => g (intVec z + a.point) + y a) =
      fun a => ((cellFlatVolt p : Terminal d n → ℝ) + y + ρ) a + g (intVec z) := by
    funext a
    simp only [Pi.add_apply, hρ]
    ring
  have e2 : curr0 K φ z + h = (flatCurrent (K *ᵥ p) + h) + κ := by
    rw [hκ]
    abel
  have e3 : ∀ (f k : Terminal d n → ℝ),
      unitPrice U A (fun a => f a + g (intVec z)) k = unitPrice U A f k := fun f k =>
    PriceN2.price_add_const hn f _ _
  rw [e1, e2, e3]
  refine (unitPrice_add_le hn hi _ _ (isZeroTotal_add' hfc hh) hκ0).trans (add_le_add le_rfl ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h5 := h4 ρ κ B hB (hasLipBound_sub hg hB h2 (intVec z)) hκ0
  refine h5.trans ?_
  have h6 : currentNormSq κ ≤ 2 * d * E ^ 2 :=
    currentNormSq_curr0_sub K φ z (K *ᵥ p) hE1 hE2
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h6)
    (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))

end HDHC.GridHit
