module

public import HDHC.Statements.Exterior.ThinCrude
public import HDHC.Statements.Exterior.ThinScales
import HDHC.Proofs.Exterior.ThinScales
import HDHC.Proofs.Exterior.ThinCrude.Sample
import HDHC.Proofs.Closing.Walk
import HDHC.Proofs.Compact.CellSumVariance.Flux
import HDHC.Proofs.Compact.Closing
import HDHC.Proofs.Compact.FlatPriceMoments.LevelBounds
import HDHC.Proofs.Compact.SampleVarianceSplit
import HDHC.Proofs.Compact.TailFour.Long
import HDHC.Proofs.Walk.Closing
import HDHC.Proofs.Walk.ConstantMono
import HDHC.Proofs.Walk.LossMoments.Weights

/-!
# The crude bound for bounded levels

The variance is at most the second moment. For one sample the term of the cell `z` in `𝓕(u_t)` is at
most `C |ψ(z)| h_z^a t |p| |b₁|`, where `h_z` is the maximum of the weights near `z`: this is the
bound of one cell by its energy and the bound of the energy of `u_t`. The sum of `|ψ|` is bounded,
and the moments of the weights are powers of `2K`. So the second moment is at most `(2KU)^C`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

open ExtE in
theorem ThinCrude.proof_of (hT : ThinScales.Stmt) : ThinCrude.Stmt := by
  intro q hq C₀ hC₀
  obtain ⟨C₁, hC₁, hscales⟩ := hT q hq
  obtain ⟨cm, hform⟩ := LocalMin.exists_level_form_bounds LevelEnvironment.proof
    StartSolutions.proof (d := 4) (by norm_num) q.𝔟 hq.one_le_c
  set c₁ : ℝ := max q.s.c 1 with hc₁
  obtain ⟨a, M, k', ha, hM, hsq⟩ := sq_fluxValue_le_weights c₁ q.s.k (le_max_right _ _)
  -- the constants
  set N : ℝ := 8 * M * (2 * (4 + 1)) ^ 4 * (2 * (4 + 1)) ^ 4 * (2 * (k' : ℝ) + 1) ^ 4 with hN
  set C : ℝ := (⌈N⌉₊ : ℝ) + max cm 0 + C₁ + 8 * C₀ + max (q.s.cH a) 0 with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun n S _ _ D h hU => ?_⟩
  have hK : 1 < D.K := h.one_lt
  have h2K : 2 ≤ 2 * D.K := by linarith
  have h2K1 : 1 ≤ 2 * D.K := by linarith
  have h2K0 : 0 < 2 * D.K := by linarith
  have hm := h.level.massLevel
  have hW := h.lower
  have hU1 : 1 ≤ D.F.U := hm.level.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU1
  obtain ⟨htest, -, -, -, -, -, -, -, hpsq, -⟩ := hscales n S D h
  -- the environment
  have hE : D.env.IsEnvironment q.s D.K D.F.U :=
    CompactK12.isEnvironment_side hm D.side
  have hlaw : D.env.law = D.V.law := CompactK12.sideEnv_law (F := D.F) (V := D.V) (m := D.m)
    (κ₀ := D.κ₀) D.side
  have : IsProbabilityMeasure D.env.law := hE.isProbabilityMeasure
  -- the load
  have hb : vecNormSq D.b₁.1 + vecNormSq D.b₁.2 ≤ (2 * D.K) ^ max cm 0 * D.F.U := by
    have hform' := (hform n S D.V D.K h.mesh hK hm.cellEnv D.W hW).1
    have key : ∀ b : BlockVec 4, D.W.form b ≤ 1 →
        vecNormSq b.1 + vecNormSq b.2 ≤ (2 * D.K) ^ max cm 0 * D.F.U := by
      intro b hb
      refine (hform' b).2.trans ?_
      have h1 : D.W.U * D.W.form b ≤ D.F.U :=
        (mul_le_of_le_one_right (zero_le_one.trans hW.one_le) hb).trans h.reduction.le
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _)) h1
        (mul_nonneg (zero_le_one.trans hW.one_le) (hform' b).1) (Real.rpow_nonneg h2K0.le _)
    have hside := h.form_le
    cases hs : D.side
    · rw [hs] at hside
      exact key _ hside
    · rw [hs] at hside
      have h1 := key _ hside
      have h2 : vecNormSq (-D.b₁.2) = vecNormSq D.b₁.2 := by simp [vecNormSq, vecDot]
      rwa [h2] at h1
  set B : ℝ := (2 * D.K) ^ max cm 0 * D.F.U with hB
  have hB0 : 0 ≤ B := mul_nonneg (Real.rpow_nonneg h2K0.le _) hU0.le
  have hnn : ∀ v : Vec 4, 0 ≤ vecNormSq v := vecNormSq_nonneg
  have hα : vecNormSq D.b₁.1 ≤ B := le_trans (le_add_of_nonneg_right (hnn _)) hb
  have hγ : vecNormSq D.b₁.2 ≤ B := le_trans (le_add_of_nonneg_left (hnn _)) hb
  -- the weights of the test
  set L : Mat 4 := D.l • D.W.A with hL
  have hl : 0 ≤ D.l ∧ HasRadiusGE L 1 := by
    have hshape : IsShape Exterior.bet (1 / 4) := by
      refine ⟨?_, ?_, le_rfl, by norm_num⟩ <;> norm_num [Exterior.bet, Exterior.eps]
    obtain ⟨-, hr, -⟩ := hq.threshold.one_level Exterior.bet (1 / 4) q.c q.E hshape hq.one_le_c
      hq.radius n S D.V D.K h.mesh hK hm.cellEnv D.W hW
    set r : ℝ := D.W.radius Exterior.bet (1 / 4) q.E D.K with hrdef
    have hr0 : 0 ≤ r := by
      rw [hrdef, Level.radius]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _)
        (Real.rpow_nonneg (zero_le_one.trans hW.one_le) _))
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hrl : r ≤ D.l := h.radius_le
    refine ⟨hr0.trans hrl, fun w => ?_⟩
    have hsm : ∀ s : ℝ, vecNormSq ((s • D.W.A) *ᵥ w) = s ^ 2 * vecNormSq (D.W.A *ᵥ w) := by
      intro s
      rw [smul_mulVec]
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h1 := hr w
    rw [show D.W.L Exterior.bet (1 / 4) q.E D.K = r • D.W.A from rfl, hsm] at h1
    have h2 : (1 : ℝ) ≤ 10 * ((4 : ℕ) : ℝ) * D.W.U ^ Exterior.bet := by
      have := Real.one_le_rpow hW.one_le (z := Exterior.bet)
        (by norm_num [Exterior.bet, Exterior.eps])
      push_cast
      linarith
    rw [hL, hsm]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (hnn w)) (h1.trans ?_)
    · exact pow_le_pow_left₀ zero_le_one h2 2
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hrl 2) (hnn _)
  have hLpd : L.PosDef := by
    have h1 : L.PosSemidef := (psdSqrt_posSemidef D.W.M).smul hl.1
    exact h1.posDef_iff_det_ne_zero.2 htest.ne'
  obtain ⟨Z, hZ⟩ := CompactK12.exists_finset_sampleWeight h.kernel.support L D.x₀
  set ψ : (Fin 4 → ℤ) → ℝ := sampleWeight D.χ L D.x₀ with hψ
  have hψsum : ∑ z ∈ Z, |ψ z| ≤ (2 * (4 + 1)) ^ 4 := by
    have h1 := (K7.ellipsoidWeight_bounds h.kernel hLpd hl.2 D.x₀ Z ψ fun z => rfl).2.2
    exact_mod_cast h1
  have hψ0 : 0 ≤ ∑ z ∈ Z, |ψ z| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- the time and the slope
  have ht1 : 1 ≤ D.t :=
    (Real.one_le_rpow hU1 (by norm_num [Exterior.alp])).trans h.le_time
  have ht2 : D.t ≤ 2 * D.F.U ^ 3 := by
    refine h.time_le.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [← Real.rpow_natCast D.F.U 3]
    exact Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num [Exterior.alp])
  -- the bound for one sample
  set F : ℝ := M * B * D.t ^ 2 * vecNormSq D.p * ∑ z ∈ Z, |ψ z| with hF
  have hF0 : 0 ≤ F := by
    have := hnn D.p
    positivity
  have hsample : ∀ᵐ x ∂D.env.law, ENNReal.ofReal (D.observed x ^ 2) ≤
      ENNReal.ofReal F * ∑ z ∈ Z, ENNReal.ofReal |ψ z| *
        ∑ z' ∈ latticeBox k' z, ENNReal.ofReal (D.env.weights x z') ^ a := by
    filter_upwards [hE.isNetworkField, hE.isSpeedMass] with x hx hmx
    have hsc : 0 ≤ q.s.c := (hx.regular 0).const_nonneg (hx.one_le_H 0)
    have hx' := hx.mono_const (c' := c₁) (le_max_left _ _)
    have hmx' := hmx.mono_const (c' := c₁) hsc hx.one_le_H (le_max_left _ _)
    have h1 := hsq n D.F.U D.env.rateBound (D.env.field x) (D.env.weights x) (D.env.mass x)
      hx' hmx' D.t B D.p ψ D.b₁.1 D.b₁.2 Z ht1 hB0 hα hγ hZ
    have hw : ∀ z', 0 ≤ D.env.weights x z' := fun z' => zero_le_one.trans (hx.one_le_H z')
    have h2 : ∀ z, ENNReal.ofReal (|ψ z| * ∑ z' ∈ latticeBox k' z, D.env.weights x z' ^ a) =
        ENNReal.ofReal |ψ z| *
          ∑ z' ∈ latticeBox k' z, ENNReal.ofReal (D.env.weights x z') ^ a := by
      intro z
      rw [ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_sum_of_nonneg fun z' _ => Real.rpow_nonneg (hw z') _]
      exact congrArg _ (Finset.sum_congr rfl fun z' _ =>
        (ENNReal.ofReal_rpow_of_nonneg (hw z') (by linarith)).symm)
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    rw [ENNReal.ofReal_mul hF0, ENNReal.ofReal_sum_of_nonneg fun z _ =>
      mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun z' _ => Real.rpow_nonneg (hw z') _)]
    exact congrArg _ (Finset.sum_congr rfl fun z _ => h2 z)
  -- the moments of the weights
  set W : ℝ := (2 * D.K) ^ max (q.s.cH a) 0 with hW'
  have hW0 : 0 ≤ W := Real.rpow_nonneg h2K0.le _
  have hmeas : ∀ z', Measurable fun x => ENNReal.ofReal (D.env.weights x z') ^ a := fun z' =>
    ((WalkW7.measurable_weights hE z').ennreal_ofReal).pow_const a
  have hbox : ∀ z : Fin 4 → ℤ,
      ∫⁻ x, ∑ z' ∈ latticeBox k' z, ENNReal.ofReal (D.env.weights x z') ^ a ∂D.env.law ≤
        ENNReal.ofReal ((2 * (k' : ℝ) + 1) ^ 4 * W) := by
    intro z
    rw [lintegral_finsetSum _ fun z' _ => hmeas z']
    have h1 : ∀ z' ∈ latticeBox k' z,
        ∫⁻ x, ENNReal.ofReal (D.env.weights x z') ^ a ∂D.env.law ≤ ENNReal.ofReal W :=
      fun z' _ => (WalkW7.lintegral_weights_rpow_le hE z' ha).trans
        (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _)))
    refine (Finset.sum_le_sum h1).trans_eq ?_
    have hcard : (latticeBox k' z).card = (2 * k' + 1) ^ 4 := by
      have h1 : ∀ i, z i + (k' : ℤ) + 1 - (z i - k') = ((2 * k' + 1 : ℕ) : ℤ) := fun i => by
        push_cast; ring
      simp only [latticeBox, Pi.card_Icc, Int.card_Icc, h1, Int.toNat_natCast, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_const, hcard, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (2 * (k' : ℝ) + 1) ^ 4 = (((2 * k' + 1) ^ 4 : ℕ) : ℝ) by push_cast; ring,
      ENNReal.ofReal_natCast]
  have hint : ∫⁻ x, ENNReal.ofReal (D.observed x ^ 2) ∂D.env.law ≤
      ENNReal.ofReal (F * ((2 * (4 + 1)) ^ 4 * ((2 * (k' : ℝ) + 1) ^ 4 * W))) := by
    refine (lintegral_mono_ae hsample).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hF0,
      lintegral_finsetSum Z fun z _ =>
        (Finset.measurable_sum _ fun z' _ => hmeas z').const_mul _]
    refine mul_le_mul_right ?_ _
    have h1 : ∀ z ∈ Z, ∫⁻ x, ENNReal.ofReal |ψ z| *
          ∑ z' ∈ latticeBox k' z, ENNReal.ofReal (D.env.weights x z') ^ a ∂D.env.law ≤
        ENNReal.ofReal |ψ z| * ENNReal.ofReal ((2 * (k' : ℝ) + 1) ^ 4 * W) := by
      intro z _
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (hbox z) _
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun z _ => abs_nonneg _,
      ← ENNReal.ofReal_mul hψ0]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hψsum (by positivity))
  -- the sum of the exponents
  have hfinal : F * ((2 * (4 + 1)) ^ 4 * ((2 * (k' : ℝ) + 1) ^ 4 * W)) ≤ (2 * D.K) ^ C := by
    have hU8 : D.F.U ^ 8 ≤ (2 * D.K) ^ (8 * C₀) := by
      have h1 := pow_le_pow_left₀ hU0.le hU 8
      rwa [← Real.rpow_mul_natCast h2K0.le, mul_comm C₀, Nat.cast_ofNat] at h1
    have hNle : N ≤ (2 * D.K) ^ (⌈N⌉₊ : ℝ) := le_rpow_ceil h2K
    have ht4 : D.t ^ 2 ≤ 4 * D.F.U ^ 6 := by
      have h1 := pow_le_pow_left₀ (zero_le_one.trans ht1) ht2 2
      refine h1.trans_eq (by ring)
    have hp0 := hnn D.p
    have h1 : F ≤ M * B * (4 * D.F.U ^ 6) * ((2 * D.K) ^ C₁ * D.F.U) * (2 * (4 + 1)) ^ 4 := by
      rw [hF]
      gcongr
    calc F * ((2 * (4 + 1)) ^ 4 * ((2 * (k' : ℝ) + 1) ^ 4 * W))
        ≤ M * B * (4 * D.F.U ^ 6) * ((2 * D.K) ^ C₁ * D.F.U) * (2 * (4 + 1)) ^ 4 *
            ((2 * (4 + 1)) ^ 4 * ((2 * (k' : ℝ) + 1) ^ 4 * W)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (N / 2) * (2 * D.K) ^ max cm 0 * (2 * D.K) ^ C₁ * D.F.U ^ 8 * W := by
          rw [hN, hB]; ring
      _ ≤ (2 * D.K) ^ (⌈N⌉₊ : ℝ) * (2 * D.K) ^ max cm 0 * (2 * D.K) ^ C₁ *
            (2 * D.K) ^ (8 * C₀) * W := by
          have hN0 : 0 ≤ N := by positivity
          gcongr
          linarith
      _ = (2 * D.K) ^ C := by
          rw [hC, hW', Real.rpow_add h2K0, Real.rpow_add h2K0, Real.rpow_add h2K0,
            Real.rpow_add h2K0]
  rw [← hlaw]
  exact (evariance_le_lintegral_ofReal_sq _).trans
    (hint.trans (ENNReal.ofReal_le_ofReal hfinal))

/-- The crude bound for bounded levels. -/
theorem ThinCrude.proof : ThinCrude.Stmt := ThinCrude.proof_of ThinScales.proof

end HDHC
