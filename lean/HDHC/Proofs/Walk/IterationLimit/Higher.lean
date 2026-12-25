module

public import HDHC.Proofs.Walk.IterationLimit.Weighted
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The higher moment of the energy of the limit voltage

Helpers for `IterationLimit.Stmt`: interpolation between the first moment of `E(v_j)`, which decays,
and the second moment, which grows like a power of `T_j`.
-/

public section

open MeasureTheory Filter Topology Matrix
open scoped ENNReal

namespace HDHC.W9

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst}
  {K U T₀ ca cq : ℝ} {p : Vec d}

/-- `E X^{1+δ} ≤ (E X)^{1-δ} (E X²)^δ`. -/
theorem lintegral_rpow_interpolate {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {X : Ω → ℝ≥0∞} (hX : Measurable X) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∫⁻ x, X x ^ (1 + δ) ∂Q ≤
      (∫⁻ x, X x ∂Q) ^ (1 - δ) * (lqNorm 2 X Q ^ (2 : ℝ)) ^ δ := by
  have h1 : lqNorm 2 X Q ^ (2 : ℝ) = ∫⁻ x, X x ^ (2 : ℝ) ∂Q := by
    rw [lqNorm, ← ENNReal.rpow_mul]
    norm_num
  rw [h1]
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_))
    (ENNReal.lintegral_mul_norm_pow_le hX.aemeasurable (hX.pow_const 2).aemeasurable
      (by linarith : (0 : ℝ) ≤ 1 - δ) hδ0 (by ring))
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by positivity)]
  congr 1
  ring

/-- A weighted power mean bound for a sum. -/
theorem sum_rpow_le {m : ℕ} {lam : ℕ → ℝ} (hlam : ∀ j, 0 < lam j) (X : ℕ → ℝ≥0∞) {q : ℝ}
    (hq : 1 ≤ q) :
    (ENNReal.ofReal (∑ j ∈ Finset.range (m + 1), lam j) *
        ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal (lam j)⁻¹ * X j) ^ q ≤
      ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal
        ((∑ j ∈ Finset.range (m + 1), lam j) ^ (2 * q - 1) * lam j ^ (1 - 2 * q)) * X j ^ q := by
  set L : ℝ := ∑ j ∈ Finset.range (m + 1), lam j with hL
  have hL0 : 0 < L := Finset.sum_pos (fun j _ => hlam j) ⟨0, by simp⟩
  have hq0 : 0 ≤ q := by linarith
  have hw : ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal (lam j / L) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => (div_pos (hlam j) hL0).le, ← Finset.sum_div,
      div_self hL0.ne', ENNReal.ofReal_one]
  have h := ENNReal.rpow_arith_mean_le_arith_mean_rpow (Finset.range (m + 1))
    (fun j => ENNReal.ofReal (lam j / L))
    (fun j => ENNReal.ofReal (L ^ 2 / lam j ^ 2) * X j) hw hq
  have e1 : ∑ j ∈ Finset.range (m + 1),
        ENNReal.ofReal (lam j / L) * (ENNReal.ofReal (L ^ 2 / lam j ^ 2) * X j) =
      ENNReal.ofReal L * ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal (lam j)⁻¹ * X j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hlam j
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hL0.le]
    congr 2
    field_simp
  rw [e1] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  have hj := hlam j
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0, ← mul_assoc,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have e2 : (L ^ 2 / lam j ^ 2) ^ q = L ^ (2 * q) / lam j ^ (2 * q) := by
    rw [Real.div_rpow (sq_nonneg _) (sq_nonneg _), ← Real.rpow_two, ← Real.rpow_two,
      ← Real.rpow_mul hL0.le, ← Real.rpow_mul hj.le]
  rw [e2, Real.rpow_sub hL0, Real.rpow_sub hj, Real.rpow_one, Real.rpow_one]
  field_simp

/-- `E E(v_j)^{1+δ₁}` decays geometrically. -/
theorem lintegral_cellPart_rpow (hE : E.IsEnvironment s K U) (hf : MassiveFacts E p K U ca cq)
    (hK : 1 ≤ K) (hU : 0 ≤ U) (hT : 1 ≤ T₀) (hUT : U ≤ T₀) {σ M : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (hL : Levels E p T₀ σ M) (j : ℕ) :
    ∫⁻ x, cellPart E p T₀ j x ^ (1 + σ / (16 - σ)) ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ max (cq + ca + 2) 0 * T₀ ^ (6 * (σ / (16 - σ))) *
        2 ^ (-(σ * (10 - 2 * σ) / (16 - σ) * j)) * M ^ (1 + σ / (16 - σ))) := by
  set δ : ℝ := σ / (16 - σ) with hδ
  have h16 : (0 : ℝ) < 16 - σ := by linarith
  have hδ0 : 0 < δ := div_pos hσ0 h16
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδ, div_le_iff₀ h16]
    linarith
  have hM := hL.nonneg
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hT0 : 0 < T₀ := by linarith
  set c3 : ℝ := cq + ca + 2 with hc3
  set B : ℝ := (2 * K) ^ c3 * dyadicTime T₀ j ^ 3 * M with hB
  have ht0 : 0 ≤ dyadicTime T₀ j := hT0.le.trans (dyadicTime_ge hT j)
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht0 _)) hM
  have h4 : 0 ≤ (2 : ℝ) ^ (-(σ * j)) * M := mul_nonneg (by positivity) hM
  refine (lintegral_rpow_interpolate (measurable_cellPart hE hf hT j) hδ0.le
    (by linarith)).trans ?_
  refine (mul_le_mul' (ENNReal.rpow_le_rpow (lintegral_cellPart_le hL j) (by linarith))
    (ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow
      (lqNorm_cellPart_le hE hf hK hU hT hUT hL j) zero_le_two) hδ0.le)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg h4 (by linarith),
    ENNReal.ofReal_rpow_of_nonneg hB0 zero_le_two,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hB0 _) hδ0.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg h4 _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : (B ^ (2 : ℝ)) ^ δ = (2 * K) ^ (c3 * (2 * δ)) * T₀ ^ (6 * δ) *
      2 ^ ((j : ℝ) * (6 * δ)) * M ^ (2 * δ) := by
    rw [← Real.rpow_mul hB0, hB, dyadicTime,
      Real.mul_rpow (mul_nonneg (by positivity) (by positivity)) hM,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h2K0.le,
      ← Real.rpow_natCast (2 ^ j * T₀) 3, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by positivity) hT0.le, ← Real.rpow_natCast 2 j,
      ← Real.rpow_mul zero_le_two]
    push_cast
    ring_nf
  have e2 : (2 ^ (-(σ * j)) * M) ^ (1 - δ) =
      2 ^ (-(σ * j) * (1 - δ)) * M ^ (1 - δ) := by
    rw [Real.mul_rpow (by positivity) hM, ← Real.rpow_mul zero_le_two]
  have e3 : M ^ (1 - δ) * M ^ (2 * δ) = M ^ (1 + δ) := by
    rw [← Real.rpow_add' hM (by linarith)]
    congr 1
    ring
  have e4 : (2 : ℝ) ^ (-(σ * j) * (1 - δ)) * 2 ^ ((j : ℝ) * (6 * δ)) =
      2 ^ (-(σ * (10 - 2 * σ) / (16 - σ) * j)) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    rw [hδ]
    field_simp
    ring
  have h5 : (2 * K) ^ (c3 * (2 * δ)) ≤ (2 * K) ^ max c3 0 := by
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    rcases le_total 0 c3 with h | h
    · exact (mul_le_of_le_one_right h (by linarith)).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg h (by linarith)).trans (le_max_right _ _)
  rw [e1, e2]
  calc 2 ^ (-(σ * j) * (1 - δ)) * M ^ (1 - δ) *
        ((2 * K) ^ (c3 * (2 * δ)) * T₀ ^ (6 * δ) * 2 ^ ((j : ℝ) * (6 * δ)) * M ^ (2 * δ))
      = (2 * K) ^ (c3 * (2 * δ)) * T₀ ^ (6 * δ) *
          (2 ^ (-(σ * j) * (1 - δ)) * 2 ^ ((j : ℝ) * (6 * δ))) *
          (M ^ (1 - δ) * M ^ (2 * δ)) := by ring
    _ ≤ _ := by
        rw [e3, e4]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h5 (by positivity)) (by positivity))
          (Real.rpow_nonneg hM _)

/-- The higher moment: `E E(u)^{1+δ₁} ≤ (2K)^c T_0^{6δ₁} M^{1+δ₁}`. -/
theorem higher_bound (ca cq σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (d n : ℕ) (S : Type) [MeasurableSpace S] (E : WalkEnv d n S) (s : WalkConst) (K U : ℝ),
      1 ≤ K → 0 ≤ U → E.IsEnvironment s K U → ∀ (p : Vec d) (T₀ M : ℝ),
      MassiveFacts E p K U ca cq → 1 ≤ T₀ → U ≤ T₀ → Levels E p T₀ σ M →
      ∀ u : Sample d S → Contact d n → ℝ, (∀ᵐ x ∂E.law, ∀ y y', Tendsto (fun j =>
        E.volt p (dyadicTime T₀ j) x y - E.volt p (dyadicTime T₀ j) x y') atTop
          (𝓝 (u x y - u x y'))) →
      ∫⁻ x, ENNReal.ofReal (cellE (E.field x) 0 (u x)) ^ (1 + σ / (16 - σ)) ∂E.law ≤
        ENNReal.ofReal ((2 * K) ^ c * T₀ ^ (6 * (σ / (16 - σ))) *
          M ^ (1 + σ / (16 - σ))) := by
  set δ : ℝ := σ / (16 - σ) with hδ
  have h16 : (0 : ℝ) < 16 - σ := by linarith
  have hδ0 : 0 < δ := div_pos hσ0 h16
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one h16]
    linarith
  set γ : ℝ := σ * (10 - 2 * σ) / (16 - σ) with hγ
  have hγ0 : 0 < γ := div_pos (mul_pos hσ0 (by linarith)) h16
  set ρ : ℝ := 2 ^ (-(γ / 6)) with hρ
  set τ : ℝ := 2 ^ (-(γ / 2)) with hτ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set L0 : ℝ := (1 - ρ)⁻¹ with hL0
  set G : ℝ := (1 - τ)⁻¹ with hG
  have hL01 : 1 ≤ L0 := (one_le_inv₀ (by linarith)).2 (by linarith)
  have hG0 : 0 ≤ G := inv_nonneg.2 (by linarith)
  set D : ℝ := L0 ^ 3 * G with hD
  have hD0 : 0 ≤ D := mul_nonneg (pow_nonneg (by linarith) _) hG0
  set c3 : ℝ := max (cq + ca + 2) 0 with hc3
  refine ⟨c3 + D, add_nonneg (le_max_right _ _) hD0, ?_⟩
  intro d n S _ E s K U hK hU hE p T₀ M hf hT hUT hL u hlim
  have hM := hL.nonneg
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hT0 : 0 < T₀ := by linarith
  set Q : ℝ := (2 * K) ^ c3 * T₀ ^ (6 * δ) * M ^ (1 + δ) with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg (mul_nonneg (by positivity) (by positivity))
    (Real.rpow_nonneg hM _)
  set F : ℕ → Sample d S → ℝ≥0∞ := fun m x =>
    ENNReal.ofReal (cellE (E.field x) 0 (E.volt p (dyadicTime T₀ m) x)) ^ (1 + δ) with hF
  have htj : ∀ m, 1 ≤ dyadicTime T₀ m := fun m => hT.trans (dyadicTime_ge hT m)
  have hFm : ∀ m, Measurable (F m) := fun m =>
    ((measurable_cellE hE (hf.measurable_volt (htj m)) 0).ennreal_ofReal).pow_const _
  have hlimF : ∀ᵐ x ∂E.law, ENNReal.ofReal (cellE (E.field x) 0 (u x)) ^ (1 + δ) =
      liminf (fun m => F m x) atTop := by
    filter_upwards [hlim, hE.isNetworkField] with x hx hnet
    refine (Tendsto.liminf_eq ?_).symm
    exact (ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.tendsto_ofReal
      (tendsto_cellE (hnet.regular 0).isNetwork hx))
  have hbound : ∀ m, ∫⁻ x, F m x ∂E.law ≤ ENNReal.ofReal (D * Q) := by
    intro m
    set Λ : ℝ := ∑ j ∈ Finset.range (m + 1), ρ ^ j with hΛ
    have hΛ1 : 1 ≤ Λ := by
      refine le_trans (by simp) (Finset.single_le_sum (f := fun j => ρ ^ j)
        (fun j _ => by positivity) (Finset.mem_range.2 m.succ_pos))
    have hΛL : Λ ≤ L0 := by
      have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := m + 1) hρ0.le hρ1
      rw [pow_zero, one_div, ← Finset.range_eq_Ico] at h
      exact h
    have hpt : ∀ᵐ x ∂E.law, F m x ≤ ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal
        (Λ ^ (2 * (1 + δ) - 1) * (ρ ^ j) ^ (1 - 2 * (1 + δ))) *
          cellPart E p T₀ j x ^ (1 + δ) := by
      filter_upwards [hE.isNetworkField] with x hnet
      have hn := (hnet.regular 0).isNetwork
      set w : ℕ → Contact d n → ℝ := fun j => match j with
        | 0 => E.volt p T₀ x
        | i + 1 => E.increment p T₀ (i + 1) x with hw
      have hpart : ∀ j, cellPart E p T₀ j x = ENNReal.ofReal (cellE (E.field x) 0 (w j)) := by
        intro j
        cases j <;> rfl
      have htel : cellVolt (E.volt p (dyadicTime T₀ m) x) 0 =
          ∑ j ∈ Finset.range (m + 1), cellVolt (w j) 0 := by
        funext a
        have h1 := Finset.sum_range_sub
          (fun i => E.corr p (dyadicTime T₀ i) x (glue 0 a)) m
        rw [Finset.sum_range_succ', Pi.add_apply, Finset.sum_apply]
        simp only [cellVolt, hw, WalkEnv.increment]
        rw [h1]
        simp only [WalkEnv.corr, dyadicTime, pow_zero, one_mul]
        ring
      have h2 : cellE (E.field x) 0 (E.volt p (dyadicTime T₀ m) x) ≤
          Λ * ∑ j ∈ Finset.range (m + 1), cellE (E.field x) 0 (w j) / ρ ^ j := by
        rw [cellE, htel]
        exact energy_sum_le hn _ _ (fun j _ => by positivity) _
      have h3 : ENNReal.ofReal (cellE (E.field x) 0 (E.volt p (dyadicTime T₀ m) x)) ≤
          ENNReal.ofReal Λ * ∑ j ∈ Finset.range (m + 1),
            ENNReal.ofReal (ρ ^ j)⁻¹ * cellPart E p T₀ j x := by
        refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
        have he : ∀ j, 0 ≤ cellE (E.field x) 0 (w j) := fun j => cellE_nonneg hn _
        rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_sum_of_nonneg
          (fun j _ => div_nonneg (he j) (by positivity))]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hpart, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.rpow_le_rpow h3 (by linarith)).trans
        (sum_rpow_le (fun j => pow_pos hρ0 j) _ (by linarith))
    refine (lintegral_mono_ae hpt).trans ?_
    have hXm : ∀ j, Measurable fun x => cellPart E p T₀ j x ^ (1 + δ) := fun j =>
      (measurable_cellPart hE hf hT j).pow_const _
    rw [lintegral_finsetSum _ fun j _ => (hXm j).const_mul _]
    have h1 : ∀ j ∈ Finset.range (m + 1), ∫⁻ x, ENNReal.ofReal
          (Λ ^ (2 * (1 + δ) - 1) * (ρ ^ j) ^ (1 - 2 * (1 + δ))) *
            cellPart E p T₀ j x ^ (1 + δ) ∂E.law ≤
        ENNReal.ofReal (L0 ^ 3 * Q * τ ^ j) := by
      intro j _
      rw [lintegral_const_mul _ (hXm j)]
      refine (mul_le_mul_right (lintegral_cellPart_rpow hE hf hK hU hT hUT hσ0 hσ1 hL j)
        _).trans ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (by positivity) _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : Λ ^ (2 * (1 + δ) - 1) ≤ L0 ^ 3 := by
        refine (Real.rpow_le_rpow (by linarith) hΛL (by linarith)).trans ?_
        rw [← Real.rpow_natCast L0 3]
        exact Real.rpow_le_rpow_of_exponent_le hL01 (by push_cast; linarith)
      have h3 : (ρ ^ j) ^ (1 - 2 * (1 + δ)) * 2 ^ (-(γ * j)) ≤ τ ^ j := by
        rw [hρ, hτ, ← Real.rpow_natCast (2 ^ (-(γ / 6))) j,
          ← Real.rpow_natCast (2 ^ (-(γ / 2))) j, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have : 0 ≤ γ * j := mul_nonneg hγ0.le (Nat.cast_nonneg _)
        have h4 := mul_le_mul_of_nonneg_left hδ1 this
        nlinarith
      have e : (2 * K) ^ c3 * T₀ ^ (6 * δ) * 2 ^ (-(γ * j)) * M ^ (1 + δ) =
          Q * 2 ^ (-(γ * j)) := by
        rw [hQ]
        ring
      rw [e]
      calc Λ ^ (2 * (1 + δ) - 1) * (ρ ^ j) ^ (1 - 2 * (1 + δ)) * (Q * 2 ^ (-(γ * j)))
          = Λ ^ (2 * (1 + δ) - 1) * Q *
              ((ρ ^ j) ^ (1 - 2 * (1 + δ)) * 2 ^ (-(γ * j))) := by ring
        _ ≤ L0 ^ 3 * Q * τ ^ j := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right h2 hQ0) h3 (mul_nonneg
              (Real.rpow_nonneg (by positivity) _) (by positivity))
              (mul_nonneg (pow_nonneg (by linarith) _) hQ0)
    refine (Finset.sum_le_sum h1).trans ?_
    have h5 : 0 ≤ L0 ^ 3 * Q := mul_nonneg (pow_nonneg (by linarith) _) hQ0
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg h5 (by positivity),
      ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    have h6 := geom_sum_Ico_le_of_lt_one (m := 0) (n := m + 1) hτ0.le hτ1
    rw [pow_zero, one_div, ← Finset.range_eq_Ico] at h6
    refine (mul_le_mul_of_nonneg_left h6 h5).trans (le_of_eq ?_)
    rw [hD, hG]
    ring
  rw [lintegral_congr_ae hlimF]
  refine (lintegral_liminf_le hFm).trans (liminf_le_of_frequently_le'
    (Eventually.frequently (Eventually.of_forall hbound))) |>.trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have h7 : D ≤ (2 * K) ^ D := le_rpow_self_of_two_le h2K hD0
  refine (mul_le_mul_of_nonneg_right h7 hQ0).trans (le_of_eq ?_)
  rw [hQ, Real.rpow_add h2K0]
  ring

end HDHC.W9
