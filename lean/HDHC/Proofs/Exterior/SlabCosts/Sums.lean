module

public import HDHC.Proofs.Exterior.SlabCosts.Basic
public import HDHC.Proofs.Exterior.SlabCosts.Cells
import HDHC.Proofs.Exterior.GoodPhase
import HDHC.Proofs.Exterior.ThinProposition

/-!
# Sums over a set of cells

For a set of cells indexed by `ι`, without repetition and with boxes near the point of the test:
the sums of the costs and of the energies of a good cut, integrated against the law of the data.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC.ExtG

variable {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S} (C : ThinCut D)

theorem measurable_nearCost (hw : Measurable D.V.weight)
    (hd : ∀ z, Measurable fun x => D.cost x z) (k : ℕ) (v : ℝ) (z : Fin 4 → ℤ) :
    Measurable fun x => D.nearCost k v x z :=
  ((ThinData.measurable_boxWeight hw k z).pow_const v).mul
    (Finset.measurable_sum _ fun z' _ => (hd z').ennreal_ofReal)

theorem measurable_nearEnergy (hw : Measurable D.V.weight) {k : ℕ}
    (hd : ∀ z, Measurable fun x => D.energy k x z) (v : ℝ) (z : Fin 4 → ℤ) :
    Measurable fun x => D.nearEnergy k v x z :=
  ((ThinData.measurable_boxWeight hw k z).pow_const v).mul
    (Finset.measurable_sum _ fun z' _ => (hd z').ennreal_ofReal)

theorem measurable_costPart (hw : Measurable D.V.weight)
    (hc : ∀ z, Measurable fun X => C.cost X z) (k : ℕ) (w : ℝ) (z : Fin 4 → ℤ) :
    Measurable fun X => C.costPart k w X z :=
  measurable_const.mul (((C.measurable_localWeight hw k z).pow_const w).mul
    (Finset.measurable_sum _ fun z' _ => (hc z').ennreal_ofReal))

theorem measurable_energyPart (hw : Measurable D.V.weight) {k : ℕ}
    (he : ∀ z, Measurable fun X => C.energy k X z) (w : ℝ) (z : Fin 4 → ℤ) :
    Measurable fun X => C.energyPart k w X z :=
  measurable_const.mul (((C.measurable_localWeight hw k z).pow_const w).mul
    (Finset.measurable_sum _ fun z' _ => (he z').ennreal_ofReal))

/-- The boxes of cells without repetition cover every cell boundedly often. -/
theorem tsum_box_le {ι : Type*} (e : ι → Fin 4 → ℤ) (he : Function.Injective e) (k : ℕ)
    (f : (Fin 4 → ℤ) → ℝ≥0∞) :
    ∑' i, ∑ z ∈ latticeBox k (e i), f z ≤
      ((latticeBox k (0 : Fin 4 → ℤ)).card : ℝ≥0∞) * ∑' y, f y := by
  refine (tsum_sum_latticeBox_le k e he Set.univ (fun _ _ _ => Set.mem_univ _) f).trans_eq ?_
  rw [tsum_univ]

private theorem tsum_add_le {ι : Type*} {e : ι → Fin 4 → ℤ} (he : Function.Injective e) (k : ℕ)
    (f t : (Fin 4 → ℤ) → ℝ≥0∞) (a b m : ℝ≥0∞) :
    ∑' i, a * (b * f (e i) + m * ∑ z' ∈ latticeBox k (e i), t z') ≤
      a * (b * (∑' i, f (e i)) +
        ((latticeBox k (0 : Fin 4 → ℤ)).card : ℝ≥0∞) * (m * ∑' y, t y)) := by
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl (tsum_box_le e he k t)

variable {ι : Type*} [Countable ι] (c : ι → D.CutIndex C.lam C.r₀)

/-- The sum of the costs over the cells, from the good cut. -/
theorem sum_costPart_le (hc : Function.Injective fun i => (c i).1) {k : ℕ} {w w' B : ℝ}
    (hw : 0 ≤ w) (hw' : 2 * w ≤ w') (hB : 0 ≤ B)
    (hball : ∀ i, ∀ z' ∈ latticeBox k (c i).1, z' ∈ D.ball (D.F.U ^ 16))
    (hwm : Measurable D.V.weight) (hcost : ∀ z, Measurable fun X => C.cost X z)
    (hd : ∀ z, Measurable fun x => D.cost x z)
    (s : (Fin 4 → ℤ) → Sample 4 S → ℝ≥0∞) (hsm : ∀ z, Measurable (s z))
    (hsae : ∀ᵐ x ∂D.V.law, ∀ z, ENNReal.ofReal (C.cost (C.restrict x) z) ≤
      ENNReal.ofReal (B * D.cost x z) + s z x)
    (Fc : Sample 4 S → ℝ≥0∞) (hFm : Measurable Fc)
    (hFc : ∀ x, ∑' i, D.nearCost k (2 * w) x (c i).1 ≤ Fc x) :
    ∑' i, ∫⁻ X, C.localWeight k X (c i).1 ^ w * C.costPart k w X (c i).1 ∂C.law ≤
      ENNReal.ofReal D.vol * (ENNReal.ofReal B * (∫⁻ x, Fc x ∂D.V.law) +
        ((latticeBox k (0 : Fin 4 → ℤ)).card : ℝ≥0∞) *
          ∫⁻ x, D.maxWeight x ^ w' * ∑' z, s z x ∂D.V.law) := by
  set N : ℕ := (latticeBox k (0 : Fin 4 → ℤ)).card with hN
  have hsm' : Measurable fun x => D.maxWeight x ^ w' * ∑' z, s z x :=
    ((ThinData.measurable_maxWeight hwm).pow_const w').mul (Measurable.tsum hsm)
  set g : ι → Sample 4 S → ℝ≥0∞ := fun i x => ENNReal.ofReal D.vol *
    (ENNReal.ofReal B * D.nearCost k (2 * w) x (c i).1 +
      D.maxWeight x ^ w' * ∑ z' ∈ latticeBox k (c i).1, s z' x) with hg
  have hgm : ∀ i, Measurable (g i) := fun i => measurable_const.mul
    ((measurable_const.mul (measurable_nearCost hwm hd _ _ _)).add
      (((ThinData.measurable_maxWeight hwm).pow_const w').mul
        (Finset.measurable_sum _ fun z' _ => hsm z')))
  have h1 : ∀ i, ∫⁻ X, C.localWeight k X (c i).1 ^ w * C.costPart k w X (c i).1 ∂C.law ≤
      ∫⁻ x, g i x ∂D.V.law := by
    intro i
    have hm : Measurable fun X =>
        C.localWeight k X (c i).1 ^ w * C.costPart k w X (c i).1 :=
      ((C.measurable_localWeight hwm k _).pow_const w).mul
        (measurable_costPart C hwm hcost k w _)
    rw [ThinCut.law, lintegral_map hm C.measurable_restrict]
    refine lintegral_mono_ae (hsae.mono fun x hx => ?_)
    exact costPart_le C hw hw' hB s x hx _ (hball i)
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [← lintegral_tsum fun i => (hgm i).aemeasurable]
  have h2 : ∀ x, ∑' i, g i x ≤ ENNReal.ofReal D.vol * (ENNReal.ofReal B * Fc x +
      (N : ℝ≥0∞) * (D.maxWeight x ^ w' * ∑' z, s z x)) := fun x =>
    (tsum_add_le hc k (fun y => D.nearCost k (2 * w) x y) (fun y => s y x) _ _ _).trans
      (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (hFc x)) le_rfl))
  refine (lintegral_mono h2).trans_eq ?_
  rw [lintegral_const_mul _ (show Measurable fun x => ENNReal.ofReal B * Fc x +
        (N : ℝ≥0∞) * (D.maxWeight x ^ w' * ∑' z, s z x) from
      (hFm.const_mul _).add (hsm'.const_mul _)),
    lintegral_add_left (hFm.const_mul _), lintegral_const_mul _ hFm, lintegral_const_mul _ hsm']

/-- The sum of the energies over the cells, from the good cut. -/
theorem sum_energyPart_le (hc : Function.Injective fun i => (c i).1) {k : ℕ} {w w' B : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ w') (hB : 0 ≤ B)
    (hball : ∀ i, ∀ z' ∈ latticeBox k (c i).1, z' ∈ D.ball (D.F.U ^ 16))
    (hwm : Measurable D.V.weight) (henergy : ∀ z, Measurable fun X => C.energy k X z)
    (hd : ∀ z, Measurable fun x => D.energy k x z)
    (r : (Fin 4 → ℤ) → Sample 4 S → ℝ≥0∞) (hrm : ∀ z, Measurable (r z))
    (hrae : ∀ᵐ x ∂D.V.law, ∀ z, ENNReal.ofReal (C.energy k (C.restrict x) z) ≤
      ENNReal.ofReal (B * D.energy k x z) + r z x) :
    ∑' i, ∫⁻ X, C.energyPart k w X (c i).1 ∂C.law ≤
      ENNReal.ofReal D.vol⁻¹ * (ENNReal.ofReal B *
          (∫⁻ x, ∑' y, D.nearEnergy k w x y ∂D.V.law) +
        ((latticeBox k (0 : Fin 4 → ℤ)).card : ℝ≥0∞) *
          ∫⁻ x, D.maxWeight x ^ w' * ∑' z, r z x ∂D.V.law) := by
  set N : ℕ := (latticeBox k (0 : Fin 4 → ℤ)).card with hN
  have hrm' : Measurable fun x => D.maxWeight x ^ w' * ∑' z, r z x :=
    ((ThinData.measurable_maxWeight hwm).pow_const w').mul (Measurable.tsum hrm)
  set g : ι → Sample 4 S → ℝ≥0∞ := fun i x => ENNReal.ofReal D.vol⁻¹ *
    (ENNReal.ofReal B * D.nearEnergy k w x (c i).1 +
      D.maxWeight x ^ w' * ∑ z' ∈ latticeBox k (c i).1, r z' x) with hg
  have hgm : ∀ i, Measurable (g i) := fun i => measurable_const.mul
    ((measurable_const.mul (measurable_nearEnergy hwm hd _ _)).add
      (((ThinData.measurable_maxWeight hwm).pow_const w').mul
        (Finset.measurable_sum _ fun z' _ => hrm z')))
  have h1 : ∀ i, ∫⁻ X, C.energyPart k w X (c i).1 ∂C.law ≤ ∫⁻ x, g i x ∂D.V.law := by
    intro i
    rw [ThinCut.law, lintegral_map (measurable_energyPart C hwm henergy w _)
      C.measurable_restrict]
    refine lintegral_mono_ae (hrae.mono fun x hx => ?_)
    exact energyPart_le C hw hw' hB r x hx _ (hball i)
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [← lintegral_tsum fun i => (hgm i).aemeasurable]
  have hnm : Measurable fun x => ∑' y, D.nearEnergy k w x y :=
    Measurable.tsum fun y => measurable_nearEnergy hwm hd w y
  have h2 : ∀ x, ∑' i, g i x ≤ ENNReal.ofReal D.vol⁻¹ * (ENNReal.ofReal B *
      (∑' y, D.nearEnergy k w x y) + (N : ℝ≥0∞) * (D.maxWeight x ^ w' * ∑' z, r z x)) :=
    fun x => (tsum_add_le hc k (fun y => D.nearEnergy k w x y) (fun y => r y x) _ _ _).trans
      (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl
        (ENNReal.tsum_comp_le_tsum_of_injective hc fun y => D.nearEnergy k w x y)) le_rfl))
  refine (lintegral_mono h2).trans_eq ?_
  rw [lintegral_const_mul _ (show Measurable fun x =>
        ENNReal.ofReal B * (∑' y, D.nearEnergy k w x y) +
          (N : ℝ≥0∞) * (D.maxWeight x ^ w' * ∑' z, r z x) from
      (hnm.const_mul _).add (hrm'.const_mul _)),
    lintegral_add_left (hnm.const_mul _), lintegral_const_mul _ hnm,
    lintegral_const_mul _ hrm']

end HDHC.ExtG
