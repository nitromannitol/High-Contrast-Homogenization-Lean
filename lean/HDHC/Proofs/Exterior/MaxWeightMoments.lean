module

public import HDHC.Statements.Exterior.MaxWeightMoments
public import HDHC.Proofs.Exterior.MaxWeightMoments.BallFinset
public import HDHC.Proofs.Walk.LossMoments
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The maximal weight in a large ball

Target `MaxWeightMoments.Stmt`; walk (6.16). Input: `LossMoments` with `T = U`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.X10

/-- A finite maximum of powers of the weights is measurable. -/
theorem measurable_sup_weight_rpow {S : Type} [MeasurableSpace S] {V : S → ℝ} {a : ℝ}
    (A : Finset (Fin 4 → ℤ)) (hV : Measurable V) :
    Measurable fun x : Sample 4 S => A.sup fun z => ENNReal.ofReal (V (x z)) ^ a := by
  simp only [Finset.sup_eq_iSup]
  exact Measurable.iSup fun z => Measurable.iSup fun _ =>
    ((hV.comp (measurable_pi_apply z)).ennreal_ofReal).pow_const a

end HDHC.X10

namespace HDHC

open X10

/-- Proof of `MaxWeightMoments.Stmt`. -/
theorem MaxWeightMoments.proof : MaxWeightMoments.Stmt := by
  have hloss := LossMoments.proof
  intro q _ w hw
  set a := max w 1 with ha
  have ha1 : 1 ≤ a := le_max_right _ _
  have key : ∀ r δ : ℝ, 1 ≤ r → 0 < δ → ∃ c : ℝ,
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
        IsThinSetting q D →
          lqNorm r (fun x => D.maxWeight x ^ w) D.V.law ≤ lossFactor D.K D.F.U c δ := by
    intro r δ hr hδ
    obtain ⟨c, q', h⟩ := hloss 4 q.s a 71 2 r δ (by norm_num) ha1 (by norm_num) (by norm_num) hr hδ
    refine ⟨|c| + 1, ?_⟩
    intro n S _ _ D hD
    have hK := hD.one_lt
    have hU : 1 ≤ D.F.U := hD.level.massLevel.level.one_le
    have hE := hD.level.massLevel.environment
    obtain ⟨A, hA, hcard⟩ := exists_ballFinset D.x₀ (R := D.F.U ^ 16) (by positivity)
    have hU16 : 1 ≤ D.F.U ^ 16 := one_le_pow₀ hU
    have hcard' : (A.card : ℝ) ≤ (2 * D.K * D.F.U) ^ (71 : ℝ) := by
      have e : (2 * D.K * D.F.U) ^ (71 : ℝ) = (2 * D.K * D.F.U) ^ (71 : ℕ) := by
        exact_mod_cast Real.rpow_natCast _ 71
      rw [e]
      calc (A.card : ℝ) ≤ (2 * D.F.U ^ 16 + 1) ^ 4 := hcard
        _ ≤ (3 * D.F.U ^ 16) ^ 4 := by gcongr; linarith
        _ = 81 * D.F.U ^ 64 := by ring
        _ ≤ 2 ^ 71 * D.F.U ^ 71 := by
            have h64 : D.F.U ^ 64 ≤ D.F.U ^ 71 := pow_le_pow_right₀ hU (by norm_num)
            nlinarith [pow_nonneg (zero_le_one.trans hU) 71]
        _ = (2 * D.F.U) ^ 71 := by ring
        _ ≤ _ := by gcongr; nlinarith
    have h1 := (h n S (D.F.walkEnv D.V D.m D.κ₀) D.K D.F.U hK.le hU hE D.F.U A hU hcard').1
    set Y : Sample 4 S → ℝ≥0∞ := fun x => A.sup fun z => ENNReal.ofReal (D.V.weight (x z)) ^ a
      with hY
    have h1 : lqNorm r Y D.V.law ≤ lossFactor D.K D.F.U c δ := h1
    have hwm := hD.level.massLevel.cellEnv.measurable_weight
    have hYm : Measurable Y := measurable_sup_weight_rpow _ hwm
    have hprob := hD.level.massLevel.cellEnv.isProbabilityMeasure
    have hle : ∀ x, D.maxWeight x ^ w ≤ 1 + Y x := by
      intro x
      have hm1 : 1 ≤ D.maxWeight x := le_max_left _ _
      have h2 : D.maxWeight x ^ w ≤ D.maxWeight x ^ a :=
        ENNReal.rpow_le_rpow_of_exponent_le hm1 (le_max_left _ _)
      refine h2.trans ?_
      have h3 : D.maxWeight x ≤ max 1 (Y x ^ (1 / a)) := by
        refine max_le_max le_rfl (iSup₂_le fun z hz => ?_)
        have h4 : ENNReal.ofReal (D.V.weight (x z)) ^ a ≤ Y x :=
          Finset.le_sup (f := fun z => ENNReal.ofReal (D.V.weight (x z)) ^ a) (hA z hz)
        calc ENNReal.ofReal (D.V.weight (x z))
            = (ENNReal.ofReal (D.V.weight (x z)) ^ a) ^ (1 / a) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel (by linarith), ENNReal.rpow_one]
          _ ≤ _ := by gcongr
      calc D.maxWeight x ^ a ≤ (max 1 (Y x ^ (1 / a))) ^ a := by gcongr
        _ ≤ 1 + Y x := by
          rcases le_total 1 (Y x ^ (1 / a)) with h | h
          · rw [max_eq_right h, ← ENNReal.rpow_mul, one_div_mul_cancel (by linarith),
              ENNReal.rpow_one]
            exact le_add_self
          · rw [max_eq_left h, ENNReal.one_rpow]
            exact le_self_add
    have hr0 : 0 ≤ r := by linarith
    have h2K : 2 < 2 * D.K := by linarith
    have hUδ : 1 ≤ D.F.U ^ δ := Real.one_le_rpow hU hδ.le
    calc lqNorm r (fun x => D.maxWeight x ^ w) D.V.law
        ≤ lqNorm r (fun x => 1 + Y x) D.V.law := by
          unfold lqNorm
          gcongr with x
          exact hle x
      _ ≤ lqNorm r (fun _ => 1) D.V.law + lqNorm r Y D.V.law :=
          ENNReal.lintegral_Lp_add_le aemeasurable_const hYm.aemeasurable hr
      _ ≤ 1 + lossFactor D.K D.F.U c δ := by
          gcongr
          simp [lqNorm]
      _ ≤ lossFactor D.K D.F.U (|c| + 1) δ := by
          have h0 : 1 ≤ (2 * D.K) ^ |c| := Real.one_le_rpow (by linarith) (abs_nonneg c)
          have h5 : (2 * D.K) ^ c ≤ (2 * D.K) ^ |c| :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self c)
          rw [lossFactor, lossFactor, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.rpow_add (by linarith), Real.rpow_one]
          have h6 : 1 ≤ (2 * D.K) ^ |c| * D.F.U ^ δ := one_le_mul_of_one_le_of_one_le h0 hUδ
          have h7 : (2 * D.K) ^ c * D.F.U ^ δ ≤ (2 * D.K) ^ |c| * D.F.U ^ δ := by gcongr
          nlinarith
  choose! c hc using key
  refine ⟨c, fun n S _ _ D hD r δ hr hδ => ?_⟩
  rw [mul_one]
  exact hc r δ hr hδ n S D hD

end HDHC
