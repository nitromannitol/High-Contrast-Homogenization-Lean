module

public import HDHC.Proofs.Walk.LossMoments
public import HDHC.Proofs.ThreeStart.IsotropicSamples.Numbers
public import HDHC.Defs.Walk.Iteration

/-!
# Isotropic averages: removing the near weight

Target `IsotropicSamples.Stmt`: the weight `H_{0,k}^b` is removed by (6.16).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace HDHC.IsotropicT1

theorem card_box_le (k : ℕ) {V bb : ℝ} (hV : 2 ≤ V) (hbb : 3 * (2 * (k : ℝ) + 1) ≤ bb) :
    ((latticeBox k (0 : Fin 3 → ℤ)).card : ℝ) ≤ V ^ bb := by
  have h1 : (latticeBox k (0 : Fin 3 → ℤ)).card = (2 * k + 1) ^ 3 := by
    have h2 : ∀ i : Fin 3, (Finset.Icc ((0 : Fin 3 → ℤ) i - k) ((0 : Fin 3 → ℤ) i + k)).card =
        2 * k + 1 := by
      intro i
      rw [Int.card_Icc]
      simp only [Pi.zero_apply]
      omega
    rw [latticeBox, Pi.card_Icc, Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have h3 : ((2 * k + 1 : ℕ) : ℝ) ≤ 2 ^ (2 * k + 1) := by
    exact_mod_cast Nat.lt_two_pow_self.le
  have h4 : ((latticeBox k (0 : Fin 3 → ℤ)).card : ℝ) ≤ 2 ^ (3 * (2 * k + 1)) := by
    rw [h1, Nat.cast_pow, mul_comm 3, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h3 3
  refine h4.trans ((pow_le_pow_left₀ zero_le_two hV _).trans ?_)
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (le_trans one_le_two hV) ?_
  push_cast
  exact hbb

theorem remove_nearWeight (s : WalkConst) (b : ℝ) (k : ℕ) {p0 bb δ : ℝ} (hp0 : 1 < p0)
    (hbb1 : 1 ≤ bb) (hbb : 3 * (2 * (k : ℝ) + 1) ≤ bb) (hδ : 0 < δ) : ∃ cL : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv 3 n S)
      (K U : ℝ), 1 ≤ K → 1 ≤ U → E.IsEnvironment s K U →
      ∀ (V M cm c : ℝ) (Z : Sample 3 S → ℝ≥0∞) (e : ℝ≥0∞), 1 ≤ V → 1 / V ≤ M →
        Measurable Z → cL + max cm 0 + 1 ≤ c →
        ∫⁻ x, Z x ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ cm * V ^ (δ / 2) * M) * e →
        lqNorm p0 Z E.law ≤ ENNReal.ofReal ((2 * K * V) ^ bb) * e →
        ∫⁻ x, E.nearWeight k x ^ b * Z x ∂E.law ≤ lossFactor K V c δ * ENNReal.ofReal M * e := by
  obtain ⟨cL, qL, hLM⟩ := LossMoments.proof 3 s (max b 1) bb p0 1 (δ / 2) (by norm_num)
    (le_max_right _ _) hbb1 hp0 le_rfl (by positivity)
  refine ⟨cL, ?_⟩
  intro n S _ _ E K U hK hU hE V M cm c Z e hV hM hZm hc hZint hZp
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hV0 : (0 : ℝ) < V := zero_lt_one.trans_le hV
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  have h2V : (2 : ℝ) ≤ 2 * K * V :=
    le_trans (by linarith) (le_mul_of_one_le_right h2K0.le hV)
  have hY : ∀ᵐ x ∂E.law, E.nearWeight k x ^ b ≤
      (latticeBox k (0 : Fin 3 → ℤ)).sup fun z => ENNReal.ofReal (E.weights x z) ^ max b 1 := by
    filter_upwards [hE.isNetworkField] with x hx
    have hne : (latticeBox k (0 : Fin 3 → ℤ)).Nonempty :=
      ⟨0, by rw [W3.mem_latticeBox]; intro i; simp⟩
    obtain ⟨z, hz, hsup⟩ := Finset.exists_mem_eq_sup _ hne
      fun z => ENNReal.ofReal (E.weights x z)
    rw [WalkEnv.nearWeight, hsup]
    refine le_trans ?_ (Finset.le_sup (f := fun z => ENNReal.ofReal (E.weights x z) ^ max b 1) hz)
    exact ENNReal.rpow_le_rpow_of_exponent_le
      (ENNReal.one_le_ofReal.2 (hx.one_le_H z)) (le_max_left _ _)
  have hfinal := ((hLM n S E K U hK hU hE V (latticeBox k 0) hV
    (card_box_le k h2V hbb)).2.2 Z e hZm hZp).1
  have h1 : ∫⁻ x, E.nearWeight k x ^ b * Z x ∂E.law ≤
      lossFactor K V cL (δ / 2) * (∫⁻ x, Z x ∂E.law + ENNReal.ofReal (V ^ (-1 : ℝ)) * e) := by
    refine le_trans (lintegral_mono_ae ?_) hfinal
    filter_upwards [hY] with x hx
    exact mul_le_mul_left hx _
  have h2 : ENNReal.ofReal (V ^ (-1 : ℝ)) * e ≤ ENNReal.ofReal M * e := by
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rwa [Real.rpow_neg_one, ← one_div]
  have hA : (0 : ℝ) ≤ (2 * K) ^ cm * V ^ (δ / 2) * M :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hV0.le _)) hM0
  have hL : (0 : ℝ) ≤ (2 * K) ^ cL * V ^ (δ / 2) :=
    mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hV0.le _)
  refine h1.trans ((mul_le_mul_right (add_le_add hZint h2) _).trans ?_)
  rw [← add_mul, ← ENNReal.ofReal_add hA hM0, ← mul_assoc, lossFactor, lossFactor,
    ← ENNReal.ofReal_mul hL, ← ENNReal.ofReal_mul
      (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hV0.le _))]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (loss_numbers hK hV hδ hM0 hc)) _

end HDHC.IsotropicT1
