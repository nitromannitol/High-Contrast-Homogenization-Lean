module

public import HDHC.Defs.Exterior.Trial
public import HDHC.Proofs.Compact.TrialCost
public import HDHC.Proofs.Exterior.StripLocal.Cells

/-!
# Trials with a correction on a cube

Helper of `StripSlope.Stmt`. `HasTrialCost` is the form of the conclusion for one pair on the cells
of the cube: a random correction on the cube and the bound of the cost. Such bounds can be added and
the pair can be multiplied by a sign.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.X7.Slope

variable {d n : ℕ} {S : Type}

/-! ## Rules for centered prices -/

section

variable [NeZero d] {A : CellMap d n}

/-- The price of a sum of two pairs. -/
theorem centeredPrice_add_le (hn : IsNetwork A) (hi : IsIrreducible A) (U : ℝ)
    (f f' h h' : Terminal d n → ℝ) :
    centeredPrice U A (f + f') (h + h') ≤
      2 * (centeredPrice U A f h + centeredPrice U A f' h') := by
  have H := centeredPrice_sum_le hn hi U (Finset.univ : Finset Bool)
    (fun b => cond b f f') (fun b => cond b h h')
  simpa [Fintype.sum_bool] using H

end

/-! ## Trials with a correction -/

variable [MeasurableSpace S] {V : CellEnv d S} {F : Level d n S} {z₀ : Fin d → ℤ} {L : ℕ}

/-- The pair `(f, h)` plus some random correction on the cube costs at most `B`. -/
def HasTrialCost (V : CellEnv d S) (F : Level d n S) (z₀ : Fin d → ℤ) (L : ℕ)
    (f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ) (B : ℝ≥0∞) : Prop :=
  ∃ (y : Sample d S → Contact d n → ℝ) (h' : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
    IsCubeCorrection V z₀ L y h' ∧
    HasCost V F z₀ L (fun x z a => f x z a + cellVolt (y x) z a)
      (fun x z a => h x z a + h' x z a) B

theorem HasTrialCost.mono {f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ} {B B' : ℝ≥0∞}
    (H : HasTrialCost V F z₀ L f h B) (hB : B ≤ B') : HasTrialCost V F z₀ L f h B' := by
  obtain ⟨y, h', hc, hcost⟩ := H
  exact ⟨y, h', hc, hcost.mono hB⟩

/-- A trial can be multiplied by a sign. -/
theorem HasTrialCost.sign {f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ} {B : ℝ≥0∞}
    (H : HasTrialCost V F z₀ L f h B) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    HasTrialCost V F z₀ L (fun x z a => s * f x z a) (fun x z a => s * h x z a) B := by
  rcases hs with rfl | rfl
  · simpa only [one_mul] using H
  obtain ⟨y, h', hc, g, hg, hgB, hle⟩ := H
  refine ⟨fun x => -(y x), fun x => -(h' x), ⟨fun y' => (hc.measurable_volt y').neg,
    fun z a => (hc.measurable_current z a).neg, ?_⟩, g, hg, hgB, ?_⟩
  · filter_upwards [hc.isCorrection] with x hx
    simpa only [neg_one_smul] using hx.smul (-1)
  · filter_upwards [hle] with x hx
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) hx
    congr 1
    rw [← centeredPrice_neg]
    congr 1 <;> funext a
    · change -(-1 * f x z a + -(y x (glue z a))) = f x z a + y x (glue z a)
      ring
    · change -(-1 * h x z a + -(h' x z a)) = h x z a + h' x z a
      ring

/-- Trials can be added. -/
theorem HasTrialCost.sum [NeZero d] {ι : Type*} [Fintype ι]
    (hnet : ∀ᵐ x ∂V.law, ∀ z, IsNetwork (F.field x z) ∧ IsIrreducible (F.field x z))
    {f h : ι → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ} {B : ℝ≥0∞}
    (H : ∀ k, HasTrialCost V F z₀ L (f k) (h k) B) :
    HasTrialCost V F z₀ L (fun x z a => ∑ k, f k x z a) (fun x z a => ∑ k, h k x z a)
      ((Fintype.card ι : ℝ≥0∞) ^ 2 * B) := by
  choose y h' hc g hg hgB hle using H
  refine ⟨fun x => ∑ k, y k x, fun x => ∑ k, h' k x, ⟨fun y' => ?_, fun z a => ?_, ?_⟩,
    fun x => (Fintype.card ι : ℝ≥0∞) * ∑ k, g k x,
    (Finset.measurable_fun_sum _ fun k _ => hg k).const_mul _, ?_, ?_⟩
  · simp only [Finset.sum_apply]
    exact Finset.measurable_fun_sum _ fun k _ => (hc k).measurable_volt y'
  · simp only [Finset.sum_apply]
    exact Finset.measurable_fun_sum _ fun k _ => (hc k).measurable_current z a
  · filter_upwards [ae_all_iff.2 fun k => (hc k).isCorrection] with x hx
    exact IsCorrection.sum _ hx
  · rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun k _ => hg k),
      lintegral_finsetSum _ fun k _ => hg k, pow_two, mul_assoc]
    refine mul_le_mul_right ((Finset.sum_le_sum fun k _ => hgB k).trans_eq ?_) _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · filter_upwards [ae_all_iff.2 hle, hnet] with x hx hn
    have key : ∀ z, ENNReal.ofReal (centeredPrice F.U (F.field x z)
          (fun a => (∑ k, f k x z a) + cellVolt (∑ k, y k x) z a)
          (fun a => (∑ k, h k x z a) + (∑ k, h' k x) z a)) ≤
        (Fintype.card ι : ℝ≥0∞) * ∑ k, ENNReal.ofReal (centeredPrice F.U (F.field x z)
          (fun a => f k x z a + cellVolt (y k x) z a) (fun a => h k x z a + h' k x z a)) := by
      intro z
      have e1 : (fun a => (∑ k, f k x z a) + cellVolt (∑ k, y k x) z a) =
          ∑ k, fun a => f k x z a + cellVolt (y k x) z a := by
        funext a
        simp only [cellVolt, Finset.sum_apply, Finset.sum_add_distrib]
      have e2 : (fun a => (∑ k, h k x z a) + (∑ k, h' k x) z a) =
          ∑ k, fun a => h k x z a + h' k x z a := by
        funext a
        simp only [Finset.sum_apply, Finset.sum_add_distrib]
      rw [e1, e2]
      refine (ENNReal.ofReal_le_ofReal
        (centeredPrice_sum_le (hn z).1 (hn z).2 F.U Finset.univ _ _)).trans_eq ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Finset.card_univ,
        ENNReal.ofReal_sum_of_nonneg fun k _ => centeredPrice_nonneg (hn z).1 (hn z).2 _ _ _]
    refine (Finset.sum_le_sum fun z _ => key z).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    exact mul_le_mul_right (Finset.sum_le_sum fun k _ => hx k) _

end HDHC.X7.Slope
