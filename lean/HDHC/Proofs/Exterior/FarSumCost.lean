module

public import HDHC.Proofs.Exterior.FarSumArith
public import HDHC.Proofs.Exterior.FarSumPoint
public import HDHC.Proofs.Exterior.FarSumEnv

/-!
# The sum of the costs far from the data

The costs are estimated by T3.12(a) from their total sum.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtE.FarSum

/-- Far from the data the sum of the costs, with the powers of the weights and of the distance, is
negligible in every `L^s`. -/
theorem exists_farCost_le (hT : ThinScales.Stmt) (q : ThinConst) (hq : q.IsValid) (ρ : ℕ)
    {w a s j : ℝ} (hw : 0 ≤ w) (hs : 1 ≤ s) :
    ∃ C₀ C : ℝ, 0 ≤ C₀ ∧ 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
        IsThinSetting q D → ∀ r₁ : ℝ, (2 * D.K) ^ C₀ * D.F.U ^ (5 : ℝ) ≤ r₁ →
          lqNorm s (fun x => ∑' z : ↥((D.ball r₁)ᶜ),
              ENNReal.ofReal ((1 + ‖intVec z.1 - D.x₀‖) ^ a) * D.nearCost ρ w x z.1) D.V.law ≤
            ENNReal.ofReal ((2 * D.K) ^ C * D.F.U ^ (-j) * min 1 D.testVol⁻¹) := by
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = max q.s.c 1 := ⟨_, rfl⟩
  have hc₁1 : 1 ≤ c₁ := hc₁ ▸ le_max_right _ _
  have hcs : q.s.c ≤ c₁ := hc₁ ▸ le_max_left _ _
  have hc₁0 : 0 ≤ c₁ := zero_le_one.trans hc₁1
  obtain ⟨a', ha'⟩ : ∃ a' : ℕ, a' = ⌈a⌉₊ := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈j⌉₊ + 5 * (a' + 8) + 44 := ⟨_, rfl⟩
  obtain ⟨cA, hcA1, hadj⟩ := AdjointFar.proof 4 J q.s.k c₁ (by norm_num) (by omega) hc₁1
  obtain ⟨CD, hCD0, hdata⟩ := exists_data_cells hT q hq
  obtain ⟨CT, hCT0, hsc⟩ := hT q hq
  obtain ⟨prof, hprof⟩ := Plain.sum_cost q hq
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 8 + 4 * (ρ + 404 + q.s.k) + 2 * ⌈cA⌉₊ := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : ℝ, w' = max w 1 := ⟨_, rfl⟩
  have hww : w ≤ w' := hw' ▸ le_max_left _ _
  have hw1 : 1 ≤ w' := hw' ▸ le_max_right _ _
  obtain ⟨Mw, hMw⟩ : ∃ Mw : ℝ, Mw = max (q.𝔟.moment (w' * (2 * s))) 0 := ⟨_, rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ P0 : ℝ, P0 = max (prof (2 * s) 1) 0 := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = (W8.latticeSum 4).toReal := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := hΛ ▸ ENNReal.toReal_nonneg
  have hΛe : W8.latticeSum 4 = ENNReal.ofReal Λ :=
    by rw [hΛ, ENNReal.ofReal_toReal (W8.latticeSum_ne_top 4)]
  set Nρ : ℕ := (2 * ρ + 1) ^ 4 with hNρ
  have hcA0 : 0 ≤ cA := zero_le_one.trans hcA1
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = cA * 512 * Λ * (Nρ : ℝ) ^ 2 := ⟨_, rfl⟩
  have hMw0 : 0 ≤ Mw := hMw ▸ le_max_right _ _
  have hP00 : 0 ≤ P0 := hP0 ▸ le_max_right _ _
  have hKc1 : 0 ≤ max Kc 1 := zero_le_one.trans (le_max_right _ _)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max Kc 1 + 3 * J + Mw + P0 + 2 * CT := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hCc : max Kc 1 + (3 * J : ℕ) + (Mw + P0 + 2 * CT) ≤ C := by
    rw [hC]
    push_cast
    linarith
  refine ⟨CD + N, C, by positivity, hC0, fun n S _ _ D h r₁ hr₁ => ?_⟩
  obtain ⟨hU, ht1, htU⟩ := thin_time h
  have hU0 : 0 < D.F.U := by linarith
  have hK := h.one_lt
  have hκ2 : 2 ≤ 2 * D.K := by linarith
  have hκ1 : 1 ≤ 2 * D.K := by linarith
  have hκ0 : 0 < 2 * D.K := by linarith
  have ht0 : 0 < D.t := zero_lt_one.trans_le ht1
  obtain ⟨hr₁5, hr₁D, hr₁ρ, hr₁A, hr₁8⟩ :=
    far_radius (cA := cA) (ρ := ρ) (k := q.s.k) hκ2 hU hCD0 hN hr₁
  have hr₁1 : 1 ≤ r₁ := by linarith
  have hr₁0 : 0 < r₁ := by linarith
  obtain ⟨B, hB, hslope, -⟩ := hdata n S D h
  have henv : D.env.IsEnvironment q.s D.K D.F.U :=
    CompactK12.isEnvironment_side h.level.massLevel D.side
  have hmass : D.env.mass = D.m ∧ D.env.rateBound = D.κ₀ := by
    unfold ThinData.env
    cases D.side <;> exact ⟨rfl, rfl⟩
  have hae := ae_network_speed h hcs hc₁0
  have hAm : ∀ z a b, Measurable fun x => D.env.field x z a b := fun z a b =>
    (W8.isMeasurableEnv henv).field z a b
  have hmm : ∀ y, Measurable fun x => D.m x y := fun y => by
    have := (W8.isMeasurableEnv henv).mass y
    rwa [hmass.1] at this
  set Ds : Sample 4 S → ℝ≥0∞ := fun x => ∑' z, ENNReal.ofReal (D.cost x z) with hDs
  have hDsm : Measurable Ds := Measurable.tsum fun z =>
    (measurable_family_cost (A := fun x => D.env.field x) (m := D.m) hAm hmm D.κ₀ D.F.U D.t
      (Observation.flux D.slopes D.loads) z).ennreal_ofReal
  have hV := h.level.massLevel.cellEnv
  set Wf : (Fin 4 → ℤ) → Sample 4 S → ℝ≥0∞ :=
    fun z x => ∑ y ∈ latticeBox ρ z, ENNReal.ofReal (D.V.weight (x y) ^ w') with hWf
  have hwm : ∀ (y : Fin 4 → ℤ) (b : ℝ),
      Measurable fun x : Sample 4 S => ENNReal.ofReal (D.V.weight (x y) ^ b) := fun y b =>
    LocalMin.measurable_weight_at hV y b
  have hWm : ∀ z, Measurable (Wf z) := fun z => Finset.measurable_sum _ fun y _ => hwm y w'
  have h2s : 1 ≤ 2 * s := by linarith
  have hs0 : 0 < s := by linarith
  have hWn : ∀ z, lqNorm (2 * s) (Wf z) D.V.law ≤
      (Nρ : ℝ≥0∞) * ENNReal.ofReal ((2 * D.K) ^ Mw) := by
    rw [hMw]
    exact fun z => lqNorm_weightBox_le h hw1 h2s ρ z
  -- the exponents
  set p : ℕ := J - (a' + 8) with hp
  have hpJ : p + 8 + a' = J := by omega
  have haa : a ≤ (a' : ℝ) := ha' ▸ Nat.le_ceil a
  set β : ℕ → ↥((D.ball r₁)ᶜ) → ℝ≥0∞ := fun e z =>
    ENNReal.ofReal (((1 + ‖intVec z.1 - D.x₀‖) ^ (e + 8))⁻¹) with hβ
  have hβsum : ∀ e, ∑' z, β e z ≤ ENNReal.ofReal (256 * (r₁ ^ e)⁻¹ * Λ) := by
    intro e
    refine (tsum_tail_le D.x₀ hr₁1 e).trans_eq ?_
    rw [hΛe, ← ENNReal.ofReal_mul (by positivity)]
  set G : Sample 4 S → ℝ≥0∞ := fun x => ∑' z, β p z * Wf z.1 x with hG
  set α : ℝ := cA * D.t * (4 * D.t) ^ J * Nρ with hα
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hpt : ∀ᵐ x ∂D.V.law,
      (∑' z : ↥((D.ball r₁)ᶜ),
          ENNReal.ofReal ((1 + ‖intVec z.1 - D.x₀‖) ^ a) * D.nearCost ρ w x z.1) ≤
        ENNReal.ofReal α * (G x * Ds x) := by
    filter_upwards [hae] with x hx
    obtain ⟨hxn, hxs⟩ := hx
    have hm0 : ∀ y, 0 ≤ D.m x y := fun y =>
      (AdjointObservation.contactArea_pos 4 n).le.trans (hxs.area_le y)
    have hsupp : (Observation.flux D.slopes D.loads).SupportedIn (↑B : Set (Fin 4 → ℤ)) :=
      fun y hy => hslope y hy
    have hadj' := fun r hr => hadj n D.F.U D.κ₀ D.t (D.env.field x) (fun z => D.V.weight (x z))
      (D.m x) hxn hxs ht1 D.slopes D.loads (↑B) B.finite_toSet hsupp r hr
    have key : ∀ z : ↥((D.ball r₁)ᶜ),
        ENNReal.ofReal ((1 + ‖intVec z.1 - D.x₀‖) ^ a) * D.nearCost ρ w x z.1 ≤
          ENNReal.ofReal α * (β p z * Wf z.1 x * Ds x) := by
      intro z
      have hz : r₁ < ‖intVec z.1 - D.x₀‖ := lt_of_not_ge z.2
      have hfar := far_of_near (ρ := ρ) (z := z.1) hB rfl (hr₁D.trans hz.le) (hr₁ρ.trans hz.le)
      have hL4 : 4 ≤ ‖intVec z.1 - D.x₀‖ := by linarith
      have hrA : cA ≤ ‖intVec z.1 - D.x₀‖ / 2 := by linarith
      exact nearCost_far_le D x hU0.le ht0.le hcA0 hxn hm0 hadj' hslope hw hww
        haa hpJ hL4 hrA fun z' hz' =>
          hfar z' hz' z' (W3.mem_latticeBox.2 fun i => by omega)
    refine (ENNReal.tsum_le_tsum key).trans_eq ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  have hGm : Measurable G := Measurable.tsum fun z => (hWm z.1).const_mul _
  have hsc' := hsc n S D h
  have hV0 : 0 < D.testVol := hsc'.1
  have hGn : lqNorm (2 * s) G D.V.law ≤ ENNReal.ofReal (256 * (r₁ ^ p)⁻¹ * Λ) *
      ((Nρ : ℝ≥0∞) * ENNReal.ofReal ((2 * D.K) ^ Mw)) := by
    have hZ : ∀ z : ↥((D.ball r₁)ᶜ), AEMeasurable (fun x => β p z * Wf z.1 x) D.V.law :=
      fun z => ((hWm z.1).const_mul (β p z)).aemeasurable
    refine (lqNorm_tsum_le (Z := fun (z : ↥((D.ball r₁)ᶜ)) x => β p z * Wf z.1 x)
      h2s hZ).trans ?_
    refine le_trans (ENNReal.tsum_le_tsum (g := fun z => β p z *
      ((Nρ : ℝ≥0∞) * ENNReal.ofReal ((2 * D.K) ^ Mw))) fun z => ?_) ?_
    · rw [LocalMin.lqNorm_const_mul (by linarith) ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (hWn z.1) _
    · rw [ENNReal.tsum_mul_right]
      exact mul_le_mul_left (hβsum p) _
  have hDn : lqNorm (2 * s) Ds D.V.law ≤
      ENNReal.ofReal ((2 * D.K) ^ P0 * D.F.U * D.testVol⁻¹) := by
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hκ0.le _) hU0.le)]
    refine (hprof n S D h (2 * s) 1 h2s one_pos).trans (mul_le_mul_left ?_ _)
    unfold lossFactor
    rw [Real.rpow_one]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hκ1 (hP0 ▸ le_max_left _ _)) hU0.le)
  refine (LocalMin.lqNorm_mono_ae hs0.le hpt).trans ?_
  rw [LocalMin.lqNorm_const_mul hs0 ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right ((lqNorm_mul_le hs0 hGm.aemeasurable hDsm.aemeasurable).trans
    (mul_le_mul' hGn hDn)) _).trans ?_
  have h1 : 0 ≤ 256 * (r₁ ^ p)⁻¹ * Λ := by positivity
  have h2 : 0 ≤ (Nρ : ℝ) * (2 * D.K) ^ Mw :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hκ0.le _)
  rw [← ENNReal.ofReal_natCast Nρ, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul (mul_nonneg h1 h2),
    ← ENNReal.ofReal_mul hα0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hWμ := inv_testVol_le (κ := 2 * D.K) hκ1 hU hV0 hCT0 hsc'.2.2.1 hsc'.2.2.2.1 h.le_time
  exact cost_arith hκ2 hU ht0.le htU hr₁5 hΛ0 hcA0 (inv_nonneg.2 hV0.le)
    (le_min zero_le_one (inv_nonneg.2 hV0.le)) hWμ (by omega) (hKc ▸ hCc)

end HDHC.ExtE.FarSum
