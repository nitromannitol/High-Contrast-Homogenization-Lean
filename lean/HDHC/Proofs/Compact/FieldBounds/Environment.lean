module

public import HDHC.Proofs.Compact.RandomIntegral
public import HDHC.Proofs.Compact.FieldBounds.Facts

/-!
# The two continuous fields of the minimizing pair of a walk environment: bounds

Node C4, part 3, for a general `WalkEnv` with mean matrices `T`, `K`, the decay `DEC` and a
minimizing pair. The load is arbitrary; the right sides carry `meanForm T K b / √U`.
`FieldBounds.Stmt` is the case of a level.

Main results: `WalkEnv.fieldBounds` and, with a measurable majorant,
`WalkEnv.exists_cellMajorant`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.PairBounds

open PairFields

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

variable [StandardBorelSpace S] {T Km : Mat d} {b : BlockVec d}
  {u₁ u₂ : Sample d S → Contact d n → ℝ}

/-! ## The bound on one sample -/

omit [StandardBorelSpace S] in
/-- The size of the pair near `C_z` is at most a sum over the cells near `C_z` of the energies of
shifted samples with a power of the near weight, plus the load. -/
theorem ae_cellSize_le (hE : E.IsEnvironment s K U) (hu : E.IsMinPair U T Km b u₁ u₂)
    {ρ : Vec d → ℝ} {k : ℕ} {γ K₁ Bval : ℝ} (hγ : 0 ≤ γ) (hK₁ : 0 ≤ K₁) (hU : 1 ≤ U)
    (hsample : ∀ (n : ℕ) (U κ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
      IsNetworkField U (max 1 s.c) κ A H → IsNetworkField U (max 1 s.c) κ (fun z => (A z)ᵀ) H →
      ∀ (h : ℝ) (z : Fin d → ℤ), 1 ≤ h → WeightBound H 2 z h →
      ∀ (v₁ v₂ : Contact d n → ℝ) (a c : Vec d) (j : Fin k → Fin d),
        cellSize ρ a c (v₁ + v₂)
            (√U • (A z *ᵥ cellVolt v₁ z - (A z)ᵀ *ᵥ cellVolt v₂ z)) j z ≤
          ENNReal.ofReal (K₁ * (U * h ^ γ *
              ∑ z' ∈ latticeBox 2 z, (cellE A z' v₁ + cellE A z' v₂) +
            vecNormSq a + vecNormSq c)))
    (hload : vecNormSq b.1 + vecNormSq b.2 ≤ Bval) {r₀ : ℕ} (j : Fin k → Fin d)
    (z z' : Fin d → ℤ) (hz' : z' ∈ latticeBox r₀ z) :
    ∀ᵐ x ∂E.law, (∀ w ∈ latticeBox 2 z, 1 ≤ E.nearWeight (r₀ + 4) (shiftSample w x) ∧
        ENNReal.ofReal (E.weight (x z')) ≤ E.nearWeight (r₀ + 4) (shiftSample w x)) ∧
      cellSize ρ b.1 b.2 (u₁ x + u₂ x) (E.pairCurrent U u₁ u₂ x z) j z ≤
        ENNReal.ofReal K₁ * (ENNReal.ofReal U * (∑ w ∈ latticeBox 2 z,
          E.nearWeight (r₀ + 4) (shiftSample w x) ^ γ * twoEnergy E u₁ u₂ (shiftSample w x)) +
        ENNReal.ofReal Bval) := by
  have hU0 : (0 : ℝ) ≤ U := by linarith
  obtain ⟨R, hR⟩ : ∃ R, R = r₀ + 4 := ⟨_, rfl⟩
  rw [← hR]
  have hall : ∀ᵐ x ∂E.law, ∀ w : Fin d → ℤ,
      cellE (E.field (shiftSample w x)) 0 (u₁ (shiftSample w x)) =
        cellE (E.field x) w (u₁ x) ∧
      cellE (E.field (shiftSample w x)) 0 (u₂ (shiftSample w x)) =
        cellE (E.field x) w (u₂ x) := by
    rw [ae_all_iff]
    intro w
    exact (ae_cellE_shift hE hu.forward.volt_diff w).and
      (ae_cellE_shift hE hu.adjoint.volt_diff w)
  filter_upwards [hE.isNetworkField, (EnvironmentTranspose.proof d _ s S E K U hE).1
    |>.isNetworkField, hall] with x hx hxt hxs
  have hx' := hx.mono_const (le_max_right 1 s.c)
  have hxt' := hxt.mono_const (le_max_right 1 s.c)
  have hw1 : ∀ w, 1 ≤ E.weight (x w) := fun w => hx'.one_le_H w
  have hne : (latticeBox 2 z).Nonempty := ⟨z, by
    simp only [latticeBox, Finset.mem_Icc, Pi.le_def]
    exact ⟨fun i => by omega, fun i => by omega⟩⟩
  set h := (latticeBox 2 z).sup' hne fun w => E.weight (x w) with hh
  obtain ⟨wm, hwm, hhm⟩ := Finset.exists_mem_eq_sup' hne fun w => E.weight (x w)
  rw [← hh] at hhm
  have h1 : 1 ≤ h := hhm ▸ hw1 wm
  have hnear : ∀ w ∈ latticeBox 2 z, ∀ w' : Fin d → ℤ, w' ∈ latticeBox 2 z ∨
      w' ∈ latticeBox r₀ z → w' - w ∈ latticeBox R (0 : Fin d → ℤ) := by
    intro w hw w' hw'
    simp only [latticeBox, Finset.mem_Icc, Pi.le_def, Pi.sub_apply, Pi.zero_apply, hR,
      Nat.cast_add, Nat.cast_ofNat] at hw hw' ⊢
    rcases hw' with hw' | hw'
    · exact ⟨fun i => by have := hw.1 i; have := hw.2 i; have := hw'.1 i; omega,
        fun i => by have := hw.1 i; have := hw.2 i; have := hw'.2 i; omega⟩
    · exact ⟨fun i => by have := hw.1 i; have := hw.2 i; have := hw'.1 i; omega,
        fun i => by have := hw.1 i; have := hw.2 i; have := hw'.2 i; omega⟩
  refine ⟨fun w hw => ?_, ?_⟩
  · have h2 := weight_le_nearWeight (E := E) x (hnear w hw z' (Or.inr hz'))
    exact ⟨(ENNReal.one_le_ofReal.2 (hw1 z')).trans h2, h2⟩
  · have h2 := hsample n U E.rateBound (E.field x) (E.weights x) hx' hxt' h z h1
      (fun w hw => Finset.le_sup' (fun w => E.weight (x w)) hw) (u₁ x) (u₂ x) b.1 b.2 j
    have hJ : E.pairCurrent U u₁ u₂ x z =
        √U • (E.field x z *ᵥ cellVolt (u₁ x) z - (E.field x z)ᵀ *ᵥ cellVolt (u₂ x) z) :=
      (smul_sub _ _ _).symm
    change cellSize ρ b.1 b.2 (u₁ x + u₂ x) (E.pairCurrent U u₁ u₂ x z) j z ≤ _
    rw [hJ]
    refine le_trans h2 ?_
    have hce : ∀ w, 0 ≤ cellE (E.field x) w (u₁ x) := fun w =>
      (hx'.regular w).isNetwork.energy_nonneg _
    have hce' : ∀ w, 0 ≤ cellE (E.field x) w (u₂ x) := fun w =>
      (hx'.regular w).isNetwork.energy_nonneg _
    have hhγ : 0 ≤ h ^ γ := Real.rpow_nonneg (zero_le_one.trans h1) _
    have hS : 0 ≤ ∑ w ∈ latticeBox 2 z,
        (cellE (E.field x) w (u₁ x) + cellE (E.field x) w (u₂ x)) :=
      Finset.sum_nonneg fun w _ => add_nonneg (hce w) (hce' w)
    rw [ENNReal.ofReal_mul hK₁]
    refine mul_le_mul' le_rfl ?_
    rw [add_assoc, ENNReal.ofReal_add (by positivity)
      (add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _))]
    refine add_le_add ?_ (ENNReal.ofReal_le_ofReal hload)
    rw [ENNReal.ofReal_mul (mul_nonneg hU0 hhγ), ENNReal.ofReal_mul hU0, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ => add_nonneg (hce w) (hce' w), Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    have h3 : ENNReal.ofReal (h ^ γ) ≤ E.nearWeight R (shiftSample w x) ^ γ := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans h1) hγ, hhm]
      exact ENNReal.rpow_le_rpow
        (weight_le_nearWeight x (hnear w hw wm (Or.inl hwm))) hγ
    refine mul_le_mul' h3 (le_of_eq ?_)
    rw [twoEnergy, (hxs w).1, (hxs w).2, ENNReal.ofReal_add (hce w) (hce' w)]


/-! ## Integrating the bound on one sample -/

section Abstract

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Finset ι}

theorem integral_mul_le_of_sum {X H : Ω → ℝ≥0∞} {W : ι → Ω → ℝ≥0∞} {c U Bv A B : ℝ≥0∞}
    (hc : c ≠ ∞) (hU : U ≠ ∞) (hBv : Bv ≠ ∞) (hW : ∀ w, Measurable (W w)) (hH : Measurable H)
    (hpt : ∀ᵐ x ∂μ, H x * X x ≤ c * (U * ∑ w ∈ s, W w x + Bv * H x))
    (hA : ∀ w ∈ s, ∫⁻ x, W w x ∂μ ≤ A) (hB : ∫⁻ x, H x ∂μ ≤ B) :
    ∫⁻ x, H x * X x ∂μ ≤ c * (U * (s.card * A) + Bv * B) := by
  have hS : Measurable fun x => ∑ w ∈ s, W w x := Finset.measurable_sum _ fun w _ => hW w
  have h1 : Measurable fun x => Bv * H x := measurable_const.mul hH
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ hc, lintegral_add_right _ h1, lintegral_const_mul' _ _ hU,
    lintegral_const_mul' _ _ hBv, lintegral_finsetSum _ fun w _ => hW w]
  refine mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl ?_) (mul_le_mul' le_rfl hB))
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ hA

theorem lqNorm_le_of_sum [IsProbabilityMeasure μ] {X : Ω → ℝ≥0∞} {W : ι → Ω → ℝ≥0∞}
    {c U Bv A : ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p) (hc : c ≠ ∞) (hU : U ≠ ∞)
    (hW : ∀ w, Measurable (W w))
    (hpt : ∀ᵐ x ∂μ, X x ≤ c * (U * ∑ w ∈ s, W w x + Bv))
    (hA : ∀ w ∈ s, lqNorm p (W w) μ ≤ A) :
    lqNorm p X μ ≤ c * (U * (s.card * A) + Bv) := by
  have hp0 : 0 < p := by linarith
  have hS : Measurable fun x => ∑ w ∈ s, W w x := Finset.measurable_sum _ fun w _ => hW w
  have h1 : Measurable fun x => U * ∑ w ∈ s, W w x := measurable_const.mul hS
  refine (lqNorm_mono_ae hp0.le hpt).trans ?_
  rw [lqNorm_const_mul hp0 hc]
  refine mul_le_mul' le_rfl ((lqNorm_add_le (Z' := fun _ => Bv) hp h1.aemeasurable
    aemeasurable_const).trans ?_)
  rw [lqNorm_const_mul hp0 hU, lqNorm_const hp0]
  refine add_le_add (mul_le_mul' le_rfl ?_) le_rfl
  refine (lqNorm_finset_sum_le hp _ fun w _ => (hW w).aemeasurable).trans ?_
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ hA

/-- Hölder's inequality for a weight and an energy. -/
theorem lqNorm_weight_energy_le {G f : Ω → ℝ≥0∞} (hG : Measurable G) (hf : Measurable f)
    {p q r : ℝ} (hp : 0 < p) (hpq : p < q) (hpqr : 1 / p = 1 / q + 1 / r) {M D : ℝ≥0∞}
    {c C₀ : ℝ} (hc : 1 ≤ c) (hM : lqNorm r G μ ≤ M)
    (hmom : ∫⁻ x, f x ^ q ∂μ ≤ ENNReal.ofReal (c ^ C₀) * D ^ q) (hq : 1 ≤ q) :
    lqNorm p (fun x => G x * f x) μ ≤ M * (ENNReal.ofReal (c ^ max C₀ 0) * D) := by
  have hq0 : 0 < q := hp.trans hpq
  have h1 := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hp hpq hpqr μ hf.aemeasurable hG.aemeasurable
  have h2 : lqNorm p (fun x => G x * f x) μ = (∫⁻ x, (f * G) x ^ p ∂μ) ^ (1 / p) := by
    unfold lqNorm
    congr 1
    refine lintegral_congr fun x => ?_
    rw [Pi.mul_apply, mul_comm]
  rw [h2]
  refine h1.trans ?_
  rw [mul_comm]
  refine mul_le_mul' hM ?_
  refine (ENNReal.rpow_le_rpow hmom (one_div_nonneg.2 hq0.le)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq0.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  refine mul_le_mul' ?_ le_rfl
  have h3 : 0 ≤ c ^ C₀ := Real.rpow_nonneg (zero_le_one.trans hc) _
  rw [ENNReal.ofReal_rpow_of_nonneg h3 (one_div_nonneg.2 hq0.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.rpow_mul (zero_le_one.trans hc)]
  refine Real.rpow_le_rpow_of_exponent_le hc ?_
  rw [mul_one_div, div_le_iff₀ hq0]
  have h4 : C₀ ≤ max C₀ 0 := le_max_left _ _
  have h5 : max C₀ 0 * 1 ≤ max C₀ 0 * q := mul_le_mul_of_nonneg_left hq (le_max_right _ _)
  linarith

end Abstract

/-! ## The constants -/

theorem second_moment_arith {β U g δ K₁ Bc nb nR mw mr E₁ cA C : ℝ} (hβ : 1 ≤ β) (hU : 1 ≤ U)
    (hg : 0 ≤ g) (hδ : 0 ≤ δ) (hK₁ : 0 ≤ K₁) (hBc : 0 ≤ Bc) (hnb : 0 ≤ nb) (hnR : 1 ≤ nR)
    (hA : K₁ * (nb * nR + Bc) ≤ β ^ cA) (hC : cA + max (max mw (E₁ + mr)) 0 ≤ C) :
    K₁ * (U * (nb * (β ^ mw * U ^ δ * (g / 2))) + Bc * β ^ E₁ * (U * g) * β ^ mr) ≤
      β ^ C * U ^ δ * (U * g) := by
  set e1 : ℝ := max (max mw (E₁ + mr)) 0 with he1
  have hβ0 : 0 < β := by linarith
  have hpow : ∀ x : ℝ, 0 ≤ β ^ x := fun x => Real.rpow_nonneg hβ0.le x
  have hU0 : 0 ≤ U := by linarith
  have hUδ : 1 ≤ U ^ δ := Real.one_le_rpow hU hδ
  have hUδ0 : 0 ≤ U ^ δ := zero_le_one.trans hUδ
  have h6 : β ^ mw ≤ β ^ e1 :=
    Real.rpow_le_rpow_of_exponent_le hβ ((le_max_left _ _).trans (le_max_left _ _))
  have h7 : β ^ E₁ * β ^ mr ≤ β ^ e1 := by
    rw [← Real.rpow_add hβ0]
    exact Real.rpow_le_rpow_of_exponent_le hβ ((le_max_right _ _).trans (le_max_left _ _))
  have h8 : K₁ * (nb + Bc) ≤ β ^ cA := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hK₁) hA
    have : nb ≤ nb * nR := le_mul_of_one_le_right hnb hnR
    linarith
  have h9 : β ^ cA * β ^ e1 ≤ β ^ C := by
    rw [← Real.rpow_add hβ0]
    exact Real.rpow_le_rpow_of_exponent_le hβ hC
  have hUg : 0 ≤ U * g := mul_nonneg hU0 hg
  have h10 : U * (nb * (β ^ mw * U ^ δ * (g / 2))) ≤ nb * β ^ e1 * U ^ δ * (U * g) := by
    have h11 : β ^ mw * U ^ δ * (g / 2) ≤ β ^ e1 * U ^ δ * g :=
      mul_le_mul (mul_le_mul_of_nonneg_right h6 hUδ0) (by linarith) (by positivity)
        (mul_nonneg (hpow _) hUδ0)
    have h12 := mul_le_mul_of_nonneg_left h11 (mul_nonneg hU0 hnb)
    linarith
  have h13 : Bc * β ^ E₁ * (U * g) * β ^ mr ≤ Bc * β ^ e1 * U ^ δ * (U * g) := by
    have h14 : β ^ e1 ≤ β ^ e1 * U ^ δ := le_mul_of_one_le_right (hpow _) hUδ
    have h15 := mul_le_mul_of_nonneg_left (h7.trans h14) (mul_nonneg hBc hUg)
    linarith
  calc K₁ * (U * (nb * (β ^ mw * U ^ δ * (g / 2))) + Bc * β ^ E₁ * (U * g) * β ^ mr)
      ≤ K₁ * (nb * β ^ e1 * U ^ δ * (U * g) + Bc * β ^ e1 * U ^ δ * (U * g)) :=
        mul_le_mul_of_nonneg_left (add_le_add h10 h13) hK₁
    _ = (K₁ * (nb + Bc)) * β ^ e1 * (U ^ δ * (U * g)) := by ring
    _ ≤ β ^ cA * β ^ e1 * (U ^ δ * (U * g)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 (hpow _))
          (mul_nonneg hUδ0 hUg)
    _ ≤ β ^ C * (U ^ δ * (U * g)) := mul_le_mul_of_nonneg_right h9 (mul_nonneg hUδ0 hUg)
    _ = β ^ C * U ^ δ * (U * g) := by ring

theorem higher_moment_arith {β U g K₁ Bc nb nR mN C₀ E₁ cA C : ℝ} (hβ : 1 ≤ β) (hU : 1 ≤ U)
    (hg : 0 ≤ g) (hK₁ : 0 ≤ K₁) (hBc : 0 ≤ Bc) (hnb : 0 ≤ nb) (hnR : 0 ≤ nR) (hE₁ : 0 ≤ E₁)
    (hA : K₁ * (nb * nR + Bc) ≤ (β * U) ^ cA)
    (hC : cA + (max (max mN 0 + max C₀ 0) E₁ + 1) ≤ C) :
    K₁ * (U * (nb * (nR * β ^ max mN 0 * ((β * U) ^ max C₀ 0 * (g / 2)))) +
        Bc * β ^ E₁ * (U * g)) ≤ (β * U) ^ C * g := by
  set e3 : ℝ := max (max mN 0 + max C₀ 0) E₁ with he3
  obtain ⟨βU, hβU⟩ : ∃ βU, βU = β * U := ⟨_, rfl⟩
  rw [← hβU] at hA ⊢
  have hβ0 : 0 < β := by linarith
  have hU0 : 0 ≤ U := by linarith
  have hKU : β ≤ βU := by rw [hβU]; exact le_mul_of_one_le_right hβ0.le hU
  have hUβ : U ≤ βU := by rw [hβU]; exact le_mul_of_one_le_left hU0 hβ
  have hKU1 : 1 ≤ βU := hβ.trans hKU
  have hpowU : ∀ x : ℝ, 0 ≤ βU ^ x := fun x => Real.rpow_nonneg (zero_le_one.trans hKU1) x
  have hββU : ∀ x : ℝ, 0 ≤ x → β ^ x ≤ βU ^ x := fun x hx => Real.rpow_le_rpow hβ0.le hKU hx
  have h4 : β ^ max mN 0 * βU ^ max C₀ 0 ≤ βU ^ e3 := by
    refine (mul_le_mul_of_nonneg_right (hββU _ (le_max_right _ _)) (hpowU _)).trans ?_
    rw [← Real.rpow_add (zero_lt_one.trans_le hKU1)]
    exact Real.rpow_le_rpow_of_exponent_le hKU1 (le_max_left _ _)
  have h5 : β ^ E₁ ≤ βU ^ e3 :=
    (hββU _ hE₁).trans (Real.rpow_le_rpow_of_exponent_le hKU1 (le_max_right _ _))
  have h6 : βU ^ cA * (βU ^ e3 * βU) ≤ βU ^ C := by
    have h7 : βU ^ e3 * βU = βU ^ (e3 + 1) := by
      rw [Real.rpow_add (zero_lt_one.trans_le hKU1), Real.rpow_one]
    rw [h7, ← Real.rpow_add (zero_lt_one.trans_le hKU1)]
    exact Real.rpow_le_rpow_of_exponent_le hKU1 hC
  have hβU0 : 0 ≤ βU := zero_le_one.trans hKU1
  have h8 : U * (nb * (nR * β ^ max mN 0 * (βU ^ max C₀ 0 * (g / 2)))) ≤
      (nb * nR) * (βU ^ e3 * βU) * g := by
    have h9 : β ^ max mN 0 * βU ^ max C₀ 0 * U ≤ βU ^ e3 * βU := mul_le_mul h4 hUβ hU0 (hpowU _)
    have h10 := mul_le_mul_of_nonneg_right h9
      (show 0 ≤ nb * nR * (g / 2) by positivity)
    have h11 : 0 ≤ nb * nR * (βU ^ e3 * βU) * g :=
      mul_nonneg (mul_nonneg (mul_nonneg hnb hnR) (mul_nonneg (hpowU _) hβU0)) hg
    linarith
  have h12 : Bc * β ^ E₁ * (U * g) ≤ Bc * (βU ^ e3 * βU) * g := by
    have h13 : β ^ E₁ * U ≤ βU ^ e3 * βU := mul_le_mul h5 hUβ hU0 (hpowU _)
    have h14 := mul_le_mul_of_nonneg_right h13 (mul_nonneg hBc hg)
    linarith
  have h15 : 0 ≤ (βU ^ e3 * βU) * g := mul_nonneg (mul_nonneg (hpowU _) hβU0) hg
  calc K₁ * (U * (nb * (nR * β ^ max mN 0 * (βU ^ max C₀ 0 * (g / 2)))) +
        Bc * β ^ E₁ * (U * g))
      ≤ K₁ * ((nb * nR) * (βU ^ e3 * βU) * g + Bc * (βU ^ e3 * βU) * g) :=
        mul_le_mul_of_nonneg_left (add_le_add h8 h12) hK₁
    _ = (K₁ * (nb * nR + Bc)) * ((βU ^ e3 * βU) * g) := by ring
    _ ≤ βU ^ cA * ((βU ^ e3 * βU) * g) := mul_le_mul_of_nonneg_right hA h15
    _ = βU ^ cA * (βU ^ e3 * βU) * g := by ring
    _ ≤ βU ^ C * g := mul_le_mul_of_nonneg_right h6 hg

/-! ## The two moments -/

omit [StandardBorelSpace S] in
/-- The second moment with a power of the weight of the cell `z'`. -/
theorem second_moment (hE : E.IsEnvironment s K U) (hu : E.IsMinPair U T Km b u₁ u₂)
    {X : Sample d S → ℝ≥0∞} {z z' : Fin d → ℤ} {R : ℕ} {γ r K₁ Bval mw δ g : ℝ} (hγ : 0 ≤ γ)
    (hr : 0 ≤ r) (hK₁ : 0 ≤ K₁) (hBval : 0 ≤ Bval) (hg : 0 ≤ g) (hK : 1 ≤ K) (hU : 0 ≤ U)
    (hpt : ∀ᵐ x ∂E.law, (∀ w ∈ latticeBox 2 z, 1 ≤ E.nearWeight R (shiftSample w x) ∧
        ENNReal.ofReal (E.weight (x z')) ≤ E.nearWeight R (shiftSample w x)) ∧
      X x ≤ ENNReal.ofReal K₁ * (ENNReal.ofReal U * (∑ w ∈ latticeBox 2 z,
          E.nearWeight R (shiftSample w x) ^ γ * twoEnergy E u₁ u₂ (shiftSample w x)) +
        ENNReal.ofReal Bval))
    (hsum : E.meanEnergy u₁ + E.meanEnergy u₂ = ENNReal.ofReal (g / 2))
    (h1 : ∫⁻ x, E.nearWeight R x ^ max (r + γ) 1 *
        ENNReal.ofReal (cellE (E.field x) 0 (u₁ x)) ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ mw * U ^ δ) * E.meanEnergy u₁)
    (h2 : ∫⁻ x, E.nearWeight R x ^ max (r + γ) 1 *
        ENNReal.ofReal (cellE (E.field x) 0 (u₂ x)) ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ mw * U ^ δ) * E.meanEnergy u₂) :
    ∫⁻ x, ENNReal.ofReal (E.weight (x z') ^ r) * X x ∂E.law ≤
      ENNReal.ofReal (K₁ * (U * ((latticeBox 2 z).card * ((2 * K) ^ mw * U ^ δ * (g / 2))) +
        Bval * (2 * K) ^ s.cH (max r 1))) := by
  have hβ0 : ∀ x : ℝ, 0 ≤ (2 * K) ^ x := fun x => Real.rpow_nonneg (by linarith) x
  have hUδ0 : 0 ≤ U ^ δ := Real.rpow_nonneg hU _
  obtain ⟨t, ht⟩ : ∃ t, t = max (r + γ) 1 := ⟨_, rfl⟩
  rw [← ht] at h1 h2
  obtain ⟨e, he⟩ : ∃ e, e = twoEnergy E u₁ u₂ := ⟨_, rfl⟩
  have hm1 : Measurable fun x => ENNReal.ofReal (cellE (E.field x) 0 (u₁ x)) :=
    (WalkW10.measurable_cellE hE 0 hu.forward.measurable_volt).ennreal_ofReal
  have hm2 : Measurable fun x => ENNReal.ofReal (cellE (E.field x) 0 (u₂ x)) :=
    (WalkW10.measurable_cellE hE 0 hu.adjoint.measurable_volt).ennreal_ofReal
  have hem : Measurable e := by rw [he]; exact hm1.add hm2
  have hNm : Measurable (E.nearWeight R) := measurable_nearWeight hE R
  have hshift : ∀ w : Fin d → ℤ, Measurable (shiftSample w : Sample d S → Sample d S) :=
    fun w => (measurePreserving_shiftSample hE w).measurable
  have hN : ∫⁻ x, E.nearWeight R x ^ t * e x ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ mw * U ^ δ * (g / 2)) := by
    have e' : ∀ x, E.nearWeight R x ^ t * e x =
        E.nearWeight R x ^ t * ENNReal.ofReal (cellE (E.field x) 0 (u₁ x)) +
          E.nearWeight R x ^ t * ENNReal.ofReal (cellE (E.field x) 0 (u₂ x)) := fun x => by
      rw [he, twoEnergy, mul_add]
    simp_rw [e']
    have hm4 : Measurable fun x =>
        E.nearWeight R x ^ t * ENNReal.ofReal (cellE (E.field x) 0 (u₁ x)) :=
      (hNm.pow_const t).mul hm1
    rw [lintegral_add_left hm4]
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    rw [← mul_add, hsum, ← ENNReal.ofReal_mul (mul_nonneg (hβ0 _) hUδ0)]
  have hH : ∫⁻ x, ENNReal.ofReal (E.weight (x z') ^ r) ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ s.cH (max r 1)) := by
    refine le_trans (lintegral_mono_ae ?_) (lintegral_weight_rpow_le hE z' (le_max_right r 1))
    filter_upwards [ae_one_le_weight hE] with x hx
    rw [← ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans (hx z')) hr]
    exact ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 (hx z')) (le_max_left _ _)
  have hHm : Measurable fun x : Sample d S => ENNReal.ofReal (E.weight (x z') ^ r) :=
    ((hE.measurable_weight.comp (measurable_pi_apply z')).pow_const r).ennreal_ofReal
  obtain ⟨W, hW⟩ : ∃ W : (Fin d → ℤ) → Sample d S → ℝ≥0∞, W = fun w x =>
      E.nearWeight R (shiftSample w x) ^ t * e (shiftSample w x) := ⟨_, rfl⟩
  have hWm : ∀ w, Measurable (W w) := fun w => by
    rw [hW]; exact ((hNm.pow_const t).mul hem).comp (hshift w)
  have hmain : ∀ᵐ x ∂E.law, ENNReal.ofReal (E.weight (x z') ^ r) * X x ≤
      ENNReal.ofReal K₁ * (ENNReal.ofReal U * (∑ w ∈ latticeBox 2 z, W w x) +
        ENNReal.ofReal Bval * ENNReal.ofReal (E.weight (x z') ^ r)) := by
    filter_upwards [hpt, ae_one_le_weight hE] with x hx hw1
    rw [← he] at hx
    refine (mul_le_mul' le_rfl hx.2).trans ?_
    have h0 : 0 ≤ E.weight (x z') := zero_le_one.trans (hw1 z')
    have h3 : ENNReal.ofReal (E.weight (x z') ^ r) * (∑ w ∈ latticeBox 2 z,
        E.nearWeight R (shiftSample w x) ^ γ * e (shiftSample w x)) ≤
        ∑ w ∈ latticeBox 2 z, W w x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw => ?_
      rw [← mul_assoc, hW]
      refine mul_le_mul' ?_ le_rfl
      obtain ⟨h4, h5⟩ := hx.1 w hw
      have h6 : ENNReal.ofReal (E.weight (x z') ^ r) ≤ E.nearWeight R (shiftSample w x) ^ r := by
        rw [← ENNReal.ofReal_rpow_of_nonneg h0 hr]
        exact ENNReal.rpow_le_rpow h5 hr
      refine (mul_le_mul' h6 le_rfl).trans ?_
      rw [← ENNReal.rpow_add_of_nonneg _ _ hr hγ, ht]
      exact ENNReal.rpow_le_rpow_of_exponent_le h4 (le_max_left _ _)
    have e2 : ∀ a b c f g' : ℝ≥0∞, a * (b * (c * f + g')) = b * (c * (a * f) + g' * a) :=
      fun a b c f g' => by ring
    rw [e2]
    exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl h3) le_rfl)
  have h5 : ∀ w ∈ latticeBox 2 z, ∫⁻ x, W w x ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ mw * U ^ δ * (g / 2)) := by
    intro w _
    have hm7 : Measurable fun x => E.nearWeight R x ^ t * e x := (hNm.pow_const t).mul hem
    rw [hW]
    exact (lintegral_shift hE w hm7).le.trans hN
  refine (integral_mul_le_of_sum ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hWm hHm hmain h5 hH).trans (le_of_eq ?_)
  have p1 : 0 ≤ (2 * K) ^ mw * U ^ δ * (g / 2) :=
    mul_nonneg (mul_nonneg (hβ0 _) hUδ0) (by linarith)
  have p2 : 0 ≤ ((latticeBox 2 z).card : ℝ) * ((2 * K) ^ mw * U ^ δ * (g / 2)) :=
    mul_nonneg (Nat.cast_nonneg _) p1
  have p4 : 0 ≤ Bval * (2 * K) ^ s.cH (max r 1) := mul_nonneg hBval (hβ0 _)
  rw [← ENNReal.ofReal_natCast (latticeBox 2 z).card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul hU, ← ENNReal.ofReal_mul hBval,
    ← ENNReal.ofReal_add (mul_nonneg hU p2) p4, ← ENNReal.ofReal_mul hK₁]

omit [StandardBorelSpace S] in
/-- The moment of order `p` of the bound. -/
theorem higher_moment (hE : E.IsEnvironment s K U) (hu : E.IsMinPair U T Km b u₁ u₂)
    {X : Sample d S → ℝ≥0∞} {z : Fin d → ℤ} {R : ℕ} {γ K₁ Bval g C₀ p q rH : ℝ}
    (hK₁ : 0 ≤ K₁) (hBval : 0 ≤ Bval) (hg : 0 ≤ g) (hK : 1 ≤ K) (hU : 1 ≤ U)
    (hp1 : 1 ≤ p) (hpq : p < q) (hpqr : 1 / p = 1 / q + 1 / rH) (hrH : 0 < rH)
    (hrH1 : 1 / rH ≤ 1)
    (hpt : ∀ᵐ x ∂E.law, X x ≤ ENNReal.ofReal K₁ * (ENNReal.ofReal U * (∑ w ∈ latticeBox 2 z,
          E.nearWeight R (shiftSample w x) ^ γ * twoEnergy E u₁ u₂ (shiftSample w x)) +
        ENNReal.ofReal Bval))
    (hsum : E.meanEnergy u₁ + E.meanEnergy u₂ = ENNReal.ofReal (g / 2))
    (h1 : ∫⁻ x, ENNReal.ofReal (cellE (E.field x) 0 (u₁ x)) ^ q ∂E.law ≤
      ENNReal.ofReal ((2 * K * U) ^ C₀) * E.meanEnergy u₁ ^ q)
    (h2 : ∫⁻ x, ENNReal.ofReal (cellE (E.field x) 0 (u₂ x)) ^ q ∂E.law ≤
      ENNReal.ofReal ((2 * K * U) ^ C₀) * E.meanEnergy u₂ ^ q) :
    lqNorm p X E.law ≤ ENNReal.ofReal (K₁ * (U * ((latticeBox 2 z).card *
      ((latticeBox R (0 : Fin d → ℤ)).card * (2 * K) ^ max (s.cH (max (γ * rH) 1)) 0 *
        ((2 * K * U) ^ max C₀ 0 * (g / 2)))) + Bval)) := by
  have hP := hE.isProbabilityMeasure
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hKU1 : (1 : ℝ) ≤ 2 * K * U := one_le_mul_of_one_le_of_one_le h2K1 hU
  have hβ0 : ∀ x : ℝ, 0 ≤ (2 * K) ^ x := fun x => Real.rpow_nonneg (by linarith) x
  have hp0 : 0 < p := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hU0 : 0 ≤ U := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = twoEnergy E u₁ u₂ := ⟨_, rfl⟩
  have hm1 : Measurable fun x => ENNReal.ofReal (cellE (E.field x) 0 (u₁ x)) :=
    (WalkW10.measurable_cellE hE 0 hu.forward.measurable_volt).ennreal_ofReal
  have hm2 : Measurable fun x => ENNReal.ofReal (cellE (E.field x) 0 (u₂ x)) :=
    (WalkW10.measurable_cellE hE 0 hu.adjoint.measurable_volt).ennreal_ofReal
  have hem : Measurable e := by rw [he]; exact hm1.add hm2
  have hNm : Measurable (E.nearWeight R) := measurable_nearWeight hE R
  have hshift : ∀ w : Fin d → ℤ, Measurable (shiftSample w : Sample d S → Sample d S) :=
    fun w => (measurePreserving_shiftSample hE w).measurable
  have hNγm : Measurable fun x => E.nearWeight R x ^ γ := hNm.pow_const γ
  obtain ⟨nR, hnR⟩ : ∃ nR, nR = (latticeBox R (0 : Fin d → ℤ)).card := ⟨_, rfl⟩
  obtain ⟨mN, hmN⟩ : ∃ mN, mN = s.cH (max (γ * rH) 1) := ⟨_, rfl⟩
  rw [← hnR, ← hmN]
  have hnR1 : 1 ≤ nR := hnR ▸ Finset.card_pos.2 ⟨0, by
    simp only [latticeBox, Finset.mem_Icc, Pi.le_def, Pi.zero_apply]
    exact ⟨fun i => by omega, fun i => by omega⟩⟩
  have hnR1' : (1 : ℝ) ≤ nR := by exact_mod_cast hnR1
  have hNN : lqNorm rH (fun x => E.nearWeight R x ^ γ) E.law ≤
      ENNReal.ofReal (nR * (2 * K) ^ max mN 0) := by
    have h6 : 1 ≤ (nR : ℝ) * (2 * K) ^ max mN 0 :=
      one_le_mul_of_one_le_of_one_le hnR1' (Real.one_le_rpow h2K1 (le_max_right _ _))
    refine lqNorm_nearWeight_le hE R hrH hrH1 h6 ?_
    rw [← hmN, ← hnR, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _)))
  obtain ⟨W, hW⟩ : ∃ W : (Fin d → ℤ) → Sample d S → ℝ≥0∞, W = fun w x =>
      E.nearWeight R (shiftSample w x) ^ γ * e (shiftSample w x) := ⟨_, rfl⟩
  have hWm : ∀ w, Measurable (W w) := fun w => by
    rw [hW]; exact (hNγm.mul hem).comp (hshift w)
  have p1 : 0 ≤ (nR : ℝ) * (2 * K) ^ max mN 0 := mul_nonneg (Nat.cast_nonneg _) (hβ0 _)
  have p2 : 0 ≤ (2 * K * U) ^ max C₀ 0 := Real.rpow_nonneg (zero_le_one.trans hKU1) _
  have p3 : 0 ≤ (nR : ℝ) * (2 * K) ^ max mN 0 * ((2 * K * U) ^ max C₀ 0 * (g / 2)) :=
    mul_nonneg p1 (mul_nonneg p2 (by linarith))
  have hW0 : lqNorm p (fun x => E.nearWeight R x ^ γ * e x) E.law ≤
      ENNReal.ofReal (nR * (2 * K) ^ max mN 0 * ((2 * K * U) ^ max C₀ 0 * (g / 2))) := by
    have h3 := lqNorm_weight_energy_le hNγm hm1 hp0 hpq hpqr hKU1 hNN h1 hq1
    have h4 := lqNorm_weight_energy_le hNγm hm2 hp0 hpq hpqr hKU1 hNN h2 hq1
    have e' : (fun x => E.nearWeight R x ^ γ * e x) = fun x =>
        E.nearWeight R x ^ γ * ENNReal.ofReal (cellE (E.field x) 0 (u₁ x)) +
          E.nearWeight R x ^ γ * ENNReal.ofReal (cellE (E.field x) 0 (u₂ x)) := by
      funext x
      rw [he, twoEnergy, mul_add]
    rw [e']
    have hm5 : Measurable fun x =>
        E.nearWeight R x ^ γ * ENNReal.ofReal (cellE (E.field x) 0 (u₁ x)) := hNγm.mul hm1
    have hm6 : Measurable fun x =>
        E.nearWeight R x ^ γ * ENNReal.ofReal (cellE (E.field x) 0 (u₂ x)) := hNγm.mul hm2
    refine (lqNorm_add_le hp1 hm5.aemeasurable hm6.aemeasurable).trans
      ((add_le_add h3 h4).trans (le_of_eq ?_))
    rw [← mul_add, ← mul_add, hsum, ← ENNReal.ofReal_mul p2, ← ENNReal.ofReal_mul p1]
  have hWl : ∀ w ∈ latticeBox 2 z, lqNorm p (W w) E.law ≤
      ENNReal.ofReal (nR * (2 * K) ^ max mN 0 * ((2 * K * U) ^ max C₀ 0 * (g / 2))) := by
    intro w _
    refine le_trans (le_of_eq ?_) hW0
    have hm8 : Measurable fun x => (E.nearWeight R x ^ γ * e x) ^ p := (hNγm.mul hem).pow_const p
    rw [hW]
    unfold lqNorm
    exact congrArg (· ^ (1 / p)) (lintegral_shift hE w hm8)
  have hXW : ∀ᵐ x ∂E.law, X x ≤ ENNReal.ofReal K₁ * (ENNReal.ofReal U *
      (∑ w ∈ latticeBox 2 z, W w x) + ENNReal.ofReal Bval) := by
    filter_upwards [hpt] with x hx
    rw [← he] at hx
    rw [hW]
    exact hx
  refine (lqNorm_le_of_sum hp1 ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hWm hXW hWl).trans
    (le_of_eq ?_)
  have p4 : 0 ≤ ((latticeBox 2 z).card : ℝ) *
      (nR * (2 * K) ^ max mN 0 * ((2 * K * U) ^ max C₀ 0 * (g / 2))) :=
    mul_nonneg (Nat.cast_nonneg _) p3
  rw [← ENNReal.ofReal_natCast (latticeBox 2 z).card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul hU0, ← ENNReal.ofReal_add (mul_nonneg hU0 p4) hBval,
    ← ENNReal.ofReal_mul hK₁]

end HDHC.PairBounds

namespace HDHC

open PairBounds PairFields

/-- **C4.3**, (7.6), for a walk environment, with a measurable bound `Y` of the size of the pair
near `C_z` that has the second moment `≲ U 𝒢`, also with a power of the weight of a near cell, and
a moment of an order `p₁ > 2` that is polynomial. -/
theorem WalkEnv.exists_cellMajorant (d : ℕ) (s : WalkConst) (a C₀ δ₁ : ℝ)
    (cw : ℝ → ℝ → ℕ → ℝ → ℝ) (hd : 1 ≤ d) (ha : 0 < a) (hδ₁ : 0 < δ₁) : ∃ p₁ : ℝ, 2 < p₁ ∧
    ∀ ρ : Vec d → ℝ, IsBump ρ → ∀ (k r₀ : ℕ) (r δ : ℝ), 0 ≤ r → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S)
      (K U T₀ : ℝ), 1 ≤ K → 1 ≤ U → E.IsEnvironment s K U →
      ∀ T Km, E.IsMeanMatrix U T Km → HasDecay E K U T₀ a C₀ δ₁ cw →
      ∀ b u₁ u₂, E.IsMinPair U T Km b u₁ u₂ →
      ∀ (z z' : Fin d → ℤ), z' ∈ latticeBox r₀ z → ∃ Y : Sample d S → ℝ≥0∞, Measurable Y ∧
        (∀ j : Fin k → Fin d, ∀ᵐ x ∂E.law,
          cellSize ρ b.1 b.2 (u₁ x + u₂ x) (E.pairCurrent U u₁ u₂ x z) j z ≤ Y x) ∧
        ∫⁻ x, ENNReal.ofReal (E.weight (x z') ^ r) * Y x ∂E.law ≤
            lossFactor K U C δ * ENNReal.ofReal (U * (meanForm T Km b.1 b.2 / √U)) ∧
          lqNorm (p₁ / 2) Y E.law ≤
            ENNReal.ofReal ((2 * K * U) ^ C) * ENNReal.ofReal (meanForm T Km b.1 b.2 / √U) := by
  refine ⟨2 + δ₁, by linarith, fun ρ hρ k r₀ r δ hr hδ => ?_⟩
  obtain ⟨γ, K₁, hγ, hK₁, hsample⟩ := exists_cellSize_le hd (le_max_left 1 s.c) hρ k
  obtain ⟨cQ, hcQ1, hQ⟩ := UnitPriceBounds.proof d (max 1 s.c) hd
  have hcQ : 0 ≤ cQ := by linarith
  obtain ⟨R, hR⟩ : ∃ R, R = r₀ + 4 := ⟨_, rfl⟩
  obtain ⟨nb, hnb⟩ : ∃ nb, nb = (latticeBox 2 (0 : Fin d → ℤ)).card := ⟨_, rfl⟩
  obtain ⟨nR, hnR⟩ : ∃ nR, nR = (latticeBox R (0 : Fin d → ℤ)).card := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 1 + δ₁ / 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 + δ₁ := ⟨_, rfl⟩
  obtain ⟨rH, hrH⟩ : ∃ rH : ℝ, rH = p * q / (q - p) := ⟨_, rfl⟩
  obtain ⟨mw, hmw⟩ : ∃ mw, mw = cw (a / 2) (max (r + γ) 1) R δ := ⟨_, rfl⟩
  obtain ⟨mr, hmr⟩ : ∃ mr, mr = s.cH (max r 1) := ⟨_, rfl⟩
  obtain ⟨mQ, hmQ⟩ : ∃ mQ, mQ = s.cH (max cQ 1) := ⟨_, rfl⟩
  obtain ⟨mN, hmN⟩ : ∃ mN, mN = s.cH (max (γ * rH) 1) := ⟨_, rfl⟩
  obtain ⟨E₁, hE₁⟩ : ∃ E₁, E₁ = max (max C₀ mQ) 0 := ⟨_, rfl⟩
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = 1 + 2 * d * cQ := ⟨_, rfl⟩
  obtain ⟨cA, hcA, hA⟩ := exists_le_rpow (K₁ * (nb * nR + Bc))
  obtain ⟨e1, he1⟩ : ∃ e1, e1 = max (max mw (E₁ + mr)) 0 := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e2, e2 = max (max mN 0 + max C₀ 0) E₁ + 1 := ⟨_, rfl⟩
  have he10 : 0 ≤ e1 := he1 ▸ le_max_right _ _
  have hE₁0 : 0 ≤ E₁ := hE₁ ▸ le_max_right _ _
  refine ⟨cA + max e1 e2, add_nonneg hcA (he10.trans (le_max_left _ _)), ?_⟩
  intro n S _ _ E K U T₀ hK hU hE T Km hM hdec b u₁ u₂ hu z z' hz'
  obtain ⟨g, hg⟩ : ∃ g, g = meanForm T Km b.1 b.2 / √U := ⟨_, rfl⟩
  rw [← hg]
  have hg0 : 0 ≤ g := hg ▸ div_nonneg (meanForm_nonneg' hM _ _) (Real.sqrt_nonneg _)
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hKU : 2 * K ≤ 2 * K * U := le_mul_of_one_le_right h2K0.le hU
  have hU0 : (0 : ℝ) ≤ U := by linarith
  have hpowβ : ∀ {x y : ℝ}, x ≤ y → (2 * K) ^ x ≤ (2 * K) ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le h2K1 h
  have hβ0 : ∀ x : ℝ, 0 ≤ (2 * K) ^ x := fun x => Real.rpow_nonneg h2K0.le x
  -- the load
  have hBc0 : 0 ≤ Bc := by rw [hBc]; positivity
  obtain ⟨Bval, hBval⟩ : ∃ Bval, Bval = Bc * (2 * K) ^ E₁ * (U * g) := ⟨_, rfl⟩
  have hBval0 : 0 ≤ Bval := by
    rw [hBval]; exact mul_nonneg (mul_nonneg hBc0 (hβ0 _)) (mul_nonneg hU0 hg0)
  have hload : vecNormSq b.1 + vecNormSq b.2 ≤ Bval := by
    refine (load_bound hd ha hδ₁ hK hU hE hM hdec hu hcQ hQ).trans ?_
    rw [← hg, hBval, ← hmQ]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hU0 hg0)
    have h1 : (2 * K) ^ C₀ ≤ (2 * K) ^ E₁ :=
      hpowβ (hE₁ ▸ (le_max_left _ _).trans (le_max_left _ _))
    have h2 : (2 * K) ^ mQ ≤ (2 * K) ^ E₁ :=
      hpowβ (hE₁ ▸ (le_max_right _ _).trans (le_max_left _ _))
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * (d : ℝ) * cQ by positivity)
    rw [hBc, add_mul, one_mul]
    exact add_le_add h1 h3
  -- the energies
  have hsum := sum_meanEnergy hd hK hU hE hM hdec hu
  rw [← hg] at hsum
  have hfacts := pair_facts hd ha hδ₁ hK hU hE hdec hu
  have hf1 := hfacts _ (Or.inl rfl)
  have hf2 := hfacts _ (Or.inr rfl)
  dsimp only at hf1 hf2
  -- the bound on one sample
  have hptw := fun j : Fin k → Fin d => ae_cellSize_le hE hu hγ hK₁ hU hsample hload j z z' hz'
  rw [← hR] at hptw
  obtain ⟨Y, hY⟩ : ∃ Y : Sample d S → ℝ≥0∞, Y = fun x => ENNReal.ofReal K₁ *
      (ENNReal.ofReal U * (∑ w ∈ latticeBox 2 z, E.nearWeight R (shiftSample w x) ^ γ *
        twoEnergy E u₁ u₂ (shiftSample w x)) + ENNReal.ofReal Bval) := ⟨_, rfl⟩
  have hYm : Measurable Y := by
    have he : Measurable (twoEnergy E u₁ u₂) :=
      (WalkW10.measurable_cellE hE 0 hu.forward.measurable_volt).ennreal_ofReal.add
        (WalkW10.measurable_cellE hE 0 hu.adjoint.measurable_volt).ennreal_ofReal
    rw [hY]
    refine measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun w _ => ?_)).add
      measurable_const)
    exact (((measurable_nearWeight hE R).pow_const γ).mul he).comp
      (measurePreserving_shiftSample hE w).measurable
  have hYle : ∀ j : Fin k → Fin d, ∀ᵐ x ∂E.law,
      cellSize ρ b.1 b.2 (u₁ x + u₂ x) (E.pairCurrent U u₁ u₂ x z) j z ≤ Y x := fun j =>
    (hptw j).mono fun x hx => by rw [hY]; exact hx.2
  have hYpt : ∀ᵐ x ∂E.law, (∀ w ∈ latticeBox 2 z, 1 ≤ E.nearWeight R (shiftSample w x) ∧
        ENNReal.ofReal (E.weight (x z')) ≤ E.nearWeight R (shiftSample w x)) ∧
      Y x ≤ ENNReal.ofReal K₁ * (ENNReal.ofReal U * (∑ w ∈ latticeBox 2 z,
        E.nearWeight R (shiftSample w x) ^ γ * twoEnergy E u₁ u₂ (shiftSample w x)) +
        ENNReal.ofReal Bval) := by
    cases k with
    | zero =>
      exact (hptw Fin.elim0).mono fun x hx => ⟨hx.1, by rw [hY]⟩
    | succ k => exact (hptw fun _ => ⟨0, hd⟩).mono fun x hx => ⟨hx.1, by rw [hY]⟩
  have hcard : (latticeBox 2 z).card = nb := hnb ▸ card_latticeBox 2 z
  have hnR1 : (1 : ℝ) ≤ nR := by
    have : 1 ≤ nR := hnR ▸ Finset.card_pos.2 ⟨0, by
      simp only [latticeBox, Finset.mem_Icc, Pi.le_def, Pi.zero_apply]
      exact ⟨fun i => by omega, fun i => by omega⟩⟩
    exact_mod_cast this
  have hA1 : K₁ * (nb * nR + Bc) ≤ (2 * K) ^ cA := hA _ h2K
  refine ⟨Y, hYm, hYle, ?_, ?_⟩
  · -- the second moment with a weight
    have h1 := hf1.2.1 (max (r + γ) 1) δ R (le_max_right _ _) hδ
    have h2 := hf2.2.1 (max (r + γ) 1) δ R (le_max_right _ _) hδ
    rw [← hmw] at h1 h2
    refine (second_moment (X := Y) hE hu hγ hr hK₁ hBval0 hg0 hK hU0 hYpt hsum h1 h2).trans ?_
    rw [hcard, ← hmr, lossFactor, ← ENNReal.ofReal_mul
      (mul_nonneg (hβ0 _) (Real.rpow_nonneg hU0 _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hBval]
    refine second_moment_arith h2K1 hU hg0 hδ.le hK₁ hBc0 (Nat.cast_nonneg _) hnR1 hA1 ?_
    rw [← he1]
    have := le_max_left e1 e2
    linarith
  · -- the higher moment
    have hp2 : (2 + δ₁) / 2 = p := by rw [hp]; ring
    rw [hp2]
    have hp0 : 0 < p := by rw [hp]; linarith
    have hp1 : 1 ≤ p := by rw [hp]; linarith
    have hq0 : 0 < q := by rw [hq]; linarith
    have hpq : p < q := by rw [hp, hq]; linarith
    have hrH0 : 0 < rH := by rw [hrH]; exact div_pos (mul_pos hp0 hq0) (by linarith)
    have hpqr : 1 / p = 1 / q + 1 / rH := by
      have : q - p ≠ 0 := by linarith
      rw [hrH]; field_simp; ring
    have hrH1 : 1 / rH ≤ 1 := by
      rw [div_le_one hrH0, hrH, le_div_iff₀ (by linarith)]
      nlinarith
    have hD1 : E.meanEnergy u₁ ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsum ▸ le_self_add)
    have hD2 : E.meanEnergy u₂ ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsum ▸ le_add_self)
    have h1 := hf1.2.2 hD1
    have h2 := hf2.2.2 hD2
    rw [← hq] at h1 h2
    have hXW := hYpt.mono fun x hx => hx.2
    refine (higher_moment (X := Y) hE hu hK₁ hBval0 hg0 hK hU hp1 hpq hpqr hrH0 hrH1 hXW
      hsum h1 h2).trans ?_
    rw [hcard, ← hmN, ← hnR, ← ENNReal.ofReal_mul
      (Real.rpow_nonneg (zero_le_one.trans (h2K1.trans hKU)) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hBval]
    refine higher_moment_arith h2K1 hU hg0 hK₁ hBc0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hE₁0
      (hA _ (h2K.trans hKU)) ?_
    rw [← he2]
    have := le_max_right e1 e2
    linarith

/-- **C4.3**, (7.6), for a walk environment: the essential supremum of `F` on a cell, the
oscillation of `φ` and the derivatives of `J_z` have second moments `≲ U 𝒢`, also with a power of
the weight of a near cell, and a moment of an order `p₁ > 2` that is polynomial. -/
theorem WalkEnv.fieldBounds (d : ℕ) (s : WalkConst) (a C₀ δ₁ : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ)
    (hd : 1 ≤ d) (ha : 0 < a) (hδ₁ : 0 < δ₁) : ∃ p₁ : ℝ, 2 < p₁ ∧
    ∀ ρ : Vec d → ℝ, IsBump ρ → ∀ (k r₀ : ℕ) (r δ : ℝ), 0 ≤ r → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S)
      (K U T₀ : ℝ), 1 ≤ K → 1 ≤ U → E.IsEnvironment s K U →
      ∀ T Km, E.IsMeanMatrix U T Km → HasDecay E K U T₀ a C₀ δ₁ cw →
      ∀ b u₁ u₂, E.IsMinPair U T Km b u₁ u₂ →
      ∀ (j : Fin k → Fin d) (z z' : Fin d → ℤ), z' ∈ latticeBox r₀ z →
        let X : Sample d S → ℝ≥0∞ := fun x =>
          cellSize ρ b.1 b.2 (u₁ x + u₂ x) (E.pairCurrent U u₁ u₂ x z) j z
        ∫⁻ x, ENNReal.ofReal (E.weight (x z') ^ r) * X x ∂E.law ≤
            lossFactor K U C δ * ENNReal.ofReal (U * (meanForm T Km b.1 b.2 / √U)) ∧
          lqNorm (p₁ / 2) X E.law ≤
            ENNReal.ofReal ((2 * K * U) ^ C) * ENNReal.ofReal (meanForm T Km b.1 b.2 / √U) := by
  obtain ⟨p₁, hp₁, H⟩ := WalkEnv.exists_cellMajorant d s a C₀ δ₁ cw hd ha hδ₁
  refine ⟨p₁, hp₁, fun ρ hρ k r₀ r δ hr hδ => ?_⟩
  obtain ⟨C, hC, H⟩ := H ρ hρ k r₀ r δ hr hδ
  refine ⟨C, hC, ?_⟩
  intro n S _ _ E K U T₀ hK hU hE T Km hM hdec b u₁ u₂ hu j z z' hz' X
  obtain ⟨Y, -, hle, h1, h2⟩ := H n S E K U T₀ hK hU hE T Km hM hdec b u₁ u₂ hu z z' hz'
  refine ⟨le_trans (lintegral_mono_ae ((hle j).mono fun x hx => ?_)) h1,
    le_trans (lqNorm_mono_ae (by linarith) (hle j)) h2⟩
  exact mul_le_mul' le_rfl hx

end HDHC
