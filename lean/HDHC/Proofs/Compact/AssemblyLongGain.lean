module

public import HDHC.Defs.SanityLinear
public import HDHC.Statements.Compact.FieldRegularity
public import HDHC.Statements.Compact.KernelDerivative
public import HDHC.Statements.Compact.LongGain
public import HDHC.Statements.Compact.LongMeans

/-!
# The gain for d ≥ 4 from the long means
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

theorem kernelMean_const_mul {d : ℕ} (t : ℝ) (χ : Vec d → ℝ) (L : Mat d) (g : Vec d → Vec d)
    (x : Vec d) : kernelMean (fun y => t * χ y) L g x = t • kernelMean χ L g x := by
  unfold kernelMean
  rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [smul_smul]
  congr 1
  ring

theorem meanNormSq_smul {d : ℕ} {S : Type*} [MeasurableSpace S] (V : CellEnv d S) (t : ℝ)
    (X : Sample d S → Vec d) :
    meanNormSq V (fun x => t • X x) = ENNReal.ofReal (t ^ 2) * meanNormSq V X := by
  unfold meanNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg t)]
  congr 1
  simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Level.posDef_A {d n : ℕ} {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ}
    {F : Level d n S} (hF : IsLevel V c F) : F.A.PosDef := by
  have hM : F.M.PosDef := hF.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 (by linarith [hF.one_le]))
  refine (psdSqrt_posSemidef F.M).posDef_iff_isUnit.2 ?_
  have h : F.A * F.A = F.M := psdSqrt_mul_self hM.posSemidef
  exact isUnit_of_mul_isUnit_left (h ▸ hM.isUnit)

/-- The numerical step of C19b, for one of the two fields: `X` is the mean for the normalized kernel
and `N` is `U` or `U / W`. -/
theorem gain_numerics {K U N s S C₁ C₂ δ η β' g Λ : ℝ} {X : ℝ≥0∞} (hK : 1 < K) (hU : 1 ≤ U)
    (hN : 0 ≤ N) (hs : 0 < s) (hS : 0 < S) (hratio : (2 * K) ^ (-C₂) * (U ^ (-η)) ^ β' ≤ s / S)
    (hexp : 2 * g ≤ δ / 5 - 2 * (β' * η))
    (hX : ENNReal.ofReal (s ^ 2) * X ≤
      ENNReal.ofReal ((2 * K) ^ C₁ * (N * (S * U ^ (-(δ / 10))) ^ 2))) :
    ENNReal.ofReal (Λ ^ 2) * X ≤
      ENNReal.ofReal ((2 * K) ^ (2 * Λ ^ 2 + C₁ + 2 * C₂) * (N * U ^ (-(2 * g)))) := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have hK0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have hs2 : 0 < s ^ 2 := by positivity
  have hX' : X ≤ ENNReal.ofReal ((s ^ 2)⁻¹ * ((2 * K) ^ C₁ * (N * (S * U ^ (-(δ / 10))) ^ 2))) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hs2, mul_comm,
      ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (by simpa using hs2.ne'))
        (.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hX
  refine (mul_le_mul_right hX' _).trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hS' : S ≤ (2 * K) ^ C₂ * U ^ (β' * η) * s := by
    have h1 : (U ^ (-η)) ^ β' = (U ^ (β' * η))⁻¹ := by
      rw [← Real.rpow_mul hU0.le, ← Real.rpow_neg hU0.le]
      ring_nf
    rw [h1, Real.rpow_neg hK0.le, ← mul_inv, le_div_iff₀ hS, inv_mul_le_iff₀ (by positivity)]
      at hratio
    exact hratio
  have hS2 : S ^ 2 ≤ ((2 * K) ^ C₂ * U ^ (β' * η) * s) ^ 2 := pow_le_pow_left₀ hS.le hS' 2
  have hΛ : Λ ^ 2 ≤ (2 * K) ^ (2 * Λ ^ 2) := by
    calc Λ ^ 2 ≤ (2 : ℝ) ^ (2 * Λ ^ 2) := by
          have h' := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) (p := 1 + 2 * Λ ^ 2)
            (by nlinarith [sq_nonneg Λ])
          rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one] at h'
          nlinarith
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
  have hpow : (U ^ (β' * η)) ^ 2 * (U ^ (-(δ / 10))) ^ 2 ≤ U ^ (-(2 * g)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hU0.le, ← Real.rpow_mul hU0.le,
      ← Real.rpow_add hU0]
    refine Real.rpow_le_rpow_of_exponent_le hU ?_
    push_cast
    linarith
  have hC2 : ((2 * K) ^ C₂) ^ 2 = (2 * K) ^ (2 * C₂) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK0.le]
    push_cast
    ring_nf
  rw [Real.rpow_add hK0, Real.rpow_add hK0, ← hC2]
  calc Λ ^ 2 * ((s ^ 2)⁻¹ * ((2 * K) ^ C₁ * (N * (S * U ^ (-(δ / 10))) ^ 2)))
      = Λ ^ 2 * (2 * K) ^ C₁ * N * (U ^ (-(δ / 10))) ^ 2 * ((s ^ 2)⁻¹ * S ^ 2) := by ring
    _ ≤ (2 * K) ^ (2 * Λ ^ 2) * (2 * K) ^ C₁ * N * (U ^ (-(δ / 10))) ^ 2 *
        ((s ^ 2)⁻¹ * ((2 * K) ^ C₂ * U ^ (β' * η) * s) ^ 2) := by gcongr
    _ = (2 * K) ^ (2 * Λ ^ 2) * (2 * K) ^ C₁ * ((2 * K) ^ C₂) ^ 2 * N *
        ((U ^ (β' * η)) ^ 2 * (U ^ (-(δ / 10))) ^ 2) := by field_simp
    _ ≤ (2 * K) ^ (2 * Λ ^ 2) * (2 * K) ^ C₁ * ((2 * K) ^ C₂) ^ 2 * N * U ^ (-(2 * g)) := by gcongr
    _ = _ := by ring

theorem longGain_of (hlong : LongMeans.Stmt) (hker : KernelDerivative.Stmt)
    (hreg : FieldRegularity.Stmt) : LongGain.Stmt := by
  intro d 𝔟 E₀ β e m₀ hd hκ hE₀ hβ hβ3 hm hC δ χ₀ ρ hχ₀ hρ c E hc hE
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith [hβ.half_lt])
  have hδ1 : δ ≤ 1 / 40 := min_le_left _ _
  obtain ⟨C₁, hC₁, hlong⟩ := hlong d 𝔟 E₀ β e m₀ hd hκ hE₀ hβ hβ3 hm hC (δ / 1000) (by positivity)
    le_rfl ρ hρ c E 0 hc hE le_rfl
  obtain ⟨C₂, hC₂, htwo⟩ := hE₀.two_levels e c 1 hβ.quarter_le hβ.le_half hc
  have hcomp : HasCompactSupport χ₀ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Vec d) 1) fun x hx => ?_
    obtain ⟨w, hw, rfl⟩ := hχ₀.support (subset_tsupport _ hx)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp only [one_mulVec, zero_add]
    have h1 : w i ^ 2 ≤ vecNormSq w := by
      simp only [vecNormSq, vecDot, ← sq]
      exact Finset.single_le_sum (f := fun i => w i ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ i)
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  obtain ⟨hder, hmul⟩ := hker d χ₀ (by omega) hχ₀.contDiff hcomp hχ₀.support
  obtain ⟨Λ, hΛ, hmul⟩ := hmul (m₀ + d + 2) (m₀ + d + 2)
  refine ⟨2 * Λ ^ 2 + C₁ + 2 * C₂, by positivity,
    fun n S _ _ V K hn hK hV F W hF hW hred hWU b u₁ u₂ hb hmin k hk j x => ?_⟩
  have hU0 : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
  have hW0 : 0 < W.U := lt_of_lt_of_le one_pos hW.one_le
  have hK0 : (0 : ℝ) < 2 * K := by linarith
  obtain ⟨hSW, hrad, -⟩ := hE₀.one_level β e c E hβ hc hE n S V K hn hK hV W hW
  obtain ⟨hSF, -, -⟩ := hE₀.one_level β e c E hβ hc hE n S V K hn hK hV F hF
  have hSW0 : 0 < W.radius β e E K := (Real.rpow_pos_of_pos hW0 β).trans_le hSW
  have hSF0 : 0 < F.radius β e E K := (Real.rpow_pos_of_pos hU0 β).trans_le hSF
  obtain ⟨hratio, -⟩ := htwo β E hβ hE n S V K hn hK hV F W hF ⟨W, hW, hred, rfl⟩
  have hdiv : W.U / F.U = F.U ^ (-(δ / 1000)) := by
    rw [hWU, sub_eq_add_neg, Real.rpow_add hU0, Real.rpow_one]
    field_simp
  rw [hdiv] at hratio
  have hexp : 2 * (δ / 11) ≤ δ / 5 - 2 * ((β + e) * (δ / 1000)) := by
    nlinarith [hβ.le_half]
  have hL : (W.L β e E K).PosDef := (Level.posDef_A hW).smul hSW0
  obtain ⟨hF1, hF2⟩ := hlong n S V K hn hK hV F W hF hW hred hWU b u₁ u₂ hb hmin
    (W.radius β e E K) _ x le_rfl (by simp) (hmul k hk j)
  have hreg := hreg d n ρ (by omega) hρ
  have hgrad : ∀ s', LocallyIntegrable (minGrad b u₁ u₂ s') := fun s' =>
    (hreg.1 b.1 (u₁ s' + u₂ s')).2
  have hflux : ∀ s', LocallyIntegrable (minFlux F ρ b u₁ u₂ s') := fun s' =>
    (hreg.2 b.2 _).1.continuous.locallyIntegrable
  have hdiff : ∀ s', LocallyIntegrable
      fun y => minFlux F ρ b u₁ u₂ s' y - W.Km *ᵥ minGrad b u₁ u₂ s' y := fun s' =>
    (hflux s').sub fun y => by
      obtain ⟨u, hu, hi⟩ := hgrad s' y
      exact ⟨u, hu, (Matrix.mulVecLin W.Km).toContinuousLinearMap.integrable_comp hi⟩
  have hΛ0 : Λ ≠ 0 := by linarith
  have key : ∀ (B : Mat d) (g : Sample d S → Vec d → Vec d), (∀ s', LocallyIntegrable (g s')) →
      meanNormSq V (fun s' => B *ᵥ coordDeriv (W.L β e E K) j
          (kernelMean χ₀ (W.L β e E K) (g s')) x) =
        ENNReal.ofReal (Λ ^ 2) * meanNormSq V (fun s' => B *ᵥ kernelMean
          (fun y => Λ⁻¹ * coordDeriv 1 j χ₀ y) (W.radius β e E K • W.A) (g s') x) := by
    intro B g hg
    rw [← meanNormSq_smul]
    congr 1
    funext s'
    rw [hder _ _ hL (hg s'), kernelMean_const_mul, mulVec_smul, smul_smul, mul_inv_cancel₀ hΛ0,
      one_smul]
    rfl
  constructor
  · rw [key _ _ hgrad]
    refine (gain_numerics hK hF.one_le hU0.le hSW0 hSF0 hratio hexp hF1).trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add hU0, Real.rpow_one]
  · rw [key _ _ hdiff]
    refine (gain_numerics hK hF.one_le (by positivity) hSW0 hSF0 hratio hexp hF2).trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add hU0, Real.rpow_one]
    congr 1
    ring

end HDHC
