module

public import HDHC.Defs.Exterior.Trial
public import HDHC.Proofs.Compact.LocalMinimizer
public import HDHC.Proofs.Compact.RadiusCovering.Cost
public import HDHC.Proofs.Exterior.Costs
public import HDHC.Proofs.Exterior.TrialSum
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Proofs.Network.PriceValues

/-!
# Rules for centered prices

Helper of `StripLocal.Stmt` and `StripSlope.Stmt`, and of the wide strips. Rules for centered
currents and centered prices, and `HasCost` from an almost everywhere measurable majorant. The
bounds on one cell and the count of the cells near the faces are in
`Proofs/Exterior/StripFlat/Cells.lean`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.X7

variable {d n : ℕ} {S : Type}

/-! ## Centering -/

theorem centerCurrent_add (r s : Terminal d n → ℝ) :
    centerCurrent (r + s) = centerCurrent r + centerCurrent s := by
  funext a
  simp only [centerCurrent, Pi.add_apply, Finset.sum_add_distrib]
  ring

theorem centerCurrent_smul (t : ℝ) (r : Terminal d n → ℝ) :
    centerCurrent (t • r) = t • centerCurrent r := by
  funext a
  simp only [centerCurrent, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem centerCurrent_zero : centerCurrent (0 : Terminal d n → ℝ) = 0 := by
  funext a
  simp [centerCurrent]

theorem centerCurrent_sum {ι : Type*} (t : Finset ι) (r : ι → Terminal d n → ℝ) :
    centerCurrent (∑ i ∈ t, r i) = ∑ i ∈ t, centerCurrent (r i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [centerCurrent_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, centerCurrent_add, ih]

theorem centerCurrent_of_isZeroTotal {r : Terminal d n → ℝ} (h : IsZeroTotal r) :
    centerCurrent r = r := by
  funext a
  unfold IsZeroTotal at h
  simp [centerCurrent, h]

/-! ## Rules for centered prices -/

section

variable [NeZero d] {A : CellMap d n}

theorem isZeroTotal_scaled (c : ℝ) (r : Terminal d n → ℝ) :
    IsZeroTotal (c • centerCurrent r) := by
  have h := centerCurrent_isZeroTotal r
  unfold IsZeroTotal at h ⊢
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h, mul_zero]

theorem centeredPrice_sum_le (hn : IsNetwork A) (hi : IsIrreducible A) (U : ℝ) {ι : Type*}
    (t : Finset ι) (f h : ι → Terminal d n → ℝ) :
    centeredPrice U A (∑ i ∈ t, f i) (∑ i ∈ t, h i) ≤
      t.card * ∑ i ∈ t, centeredPrice U A (f i) (h i) := by
  have e : (√U)⁻¹ • centerCurrent (∑ i ∈ t, h i) =
      ∑ i ∈ t, (√U)⁻¹ • centerCurrent (h i) := by
    rw [centerCurrent_sum, Finset.smul_sum]
  simp only [centeredPrice, unitPrice, e]
  exact CompactK2.price_sum_le hn hi t f _ fun i => isZeroTotal_scaled _ _

omit [NeZero d] in
theorem centeredPrice_add_const (hn : IsNetwork A) (U c : ℝ) (f h : Terminal d n → ℝ) :
    centeredPrice U A (fun a => f a + c) h = centeredPrice U A f h :=
  PriceN2.price_add_const hn f _ c

theorem centeredPrice_smul (hn : IsNetwork A) (hi : IsIrreducible A) (U t : ℝ)
    (f h : Terminal d n → ℝ) :
    centeredPrice U A (t • f) (t • h) = t ^ 2 * centeredPrice U A f h := by
  simp only [centeredPrice, unitPrice, centerCurrent_smul, smul_comm (√U)⁻¹ t]
  exact PriceN2.price_smul_pair hn hi t f (isZeroTotal_scaled _ _)

omit [NeZero d] in
theorem centeredPrice_neg (U : ℝ) (f h : Terminal d n → ℝ) :
    centeredPrice U A (-f) (-h) = centeredPrice U A f h := by
  have e : centerCurrent (-h) = -centerCurrent h := by
    rw [← neg_one_smul ℝ h, centerCurrent_smul, neg_one_smul]
  rw [centeredPrice, centeredPrice, unitPrice, unitPrice, e, smul_neg, price_neg]

omit [NeZero d] in
theorem centeredPrice_zero (U : ℝ) : centeredPrice U A 0 0 = 0 := by
  rw [centeredPrice, unitPrice, centerCurrent_zero, smul_zero, LocalMin.price_zero_zero]

theorem centeredPrice_nonneg (hn : IsNetwork A) (hi : IsIrreducible A) (U : ℝ)
    (f h : Terminal d n → ℝ) : 0 ≤ centeredPrice U A f h :=
  PriceN2.price_nonneg hn hi f (isZeroTotal_scaled _ _)

end

/-! ## Costs from a majorant -/

variable [MeasurableSpace S]

/-- `HasCost` from a majorant that is measurable almost everywhere. -/
theorem hasCost_of_ae {V : CellEnv d S} {F : Level d n S} {z₀ : Fin d → ℤ} {L : ℕ}
    {f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ} {g : Sample d S → ℝ≥0∞}
    (hg : AEMeasurable g V.law) {B : ℝ≥0∞} (hB : ∫⁻ x, g x ∂V.law ≤ B)
    (hle : ∀ᵐ x ∂V.law, ∑ z ∈ cubeCells z₀ L,
      ENNReal.ofReal (centeredPrice F.U (F.field x z) (f x z) (h x z)) ≤ g x) :
    HasCost V F z₀ L f h B := by
  refine ⟨hg.mk g, hg.measurable_mk, (lintegral_congr_ae hg.ae_eq_mk).symm.trans_le hB, ?_⟩
  filter_upwards [hle, hg.ae_eq_mk] with x h1 h2
  rwa [← h2]

end HDHC.X7
