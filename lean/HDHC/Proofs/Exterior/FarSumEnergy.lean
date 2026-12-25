module

public import HDHC.Proofs.Exterior.FarSumArith
public import HDHC.Proofs.Exterior.FarSumPoint
public import HDHC.Proofs.Exterior.FarSumEnv

/-!
# The sum of the energies far from the data

The energies are estimated by the moments of the range of the walk and the bound of the energy of a
cell by masses.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtE.FarSum

/-- Far from the data the sum of the energies, with the powers of the weights and of the distance,
is negligible in every `L^s`. -/
theorem exists_farEnergy_le (hT : ThinScales.Stmt) (q : ThinConst) (hq : q.IsValid) (ρ : ℕ)
    {w a s j : ℝ} (hw : 0 ≤ w) (hs : 1 ≤ s) :
    ∃ C₀ C : ℝ, 0 ≤ C₀ ∧ 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
        IsThinSetting q D → ∀ r₁ : ℝ, (2 * D.K) ^ C₀ * D.F.U ^ (5 : ℝ) ≤ r₁ →
          lqNorm s (fun x => ∑' z : ↥((D.ball r₁)ᶜ),
              ENNReal.ofReal ((1 + ‖intVec z.1 - D.x₀‖) ^ a) * D.nearEnergy ρ w x z.1) D.V.law ≤
            ENNReal.ofReal ((2 * D.K) ^ C * D.F.U ^ (-j)) := by
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = max q.s.c 1 := ⟨_, rfl⟩
  have hc₁1 : 1 ≤ c₁ := hc₁ ▸ le_max_right _ _
  have hcs : q.s.c ≤ c₁ := hc₁ ▸ le_max_left _ _
  have hc₁0 : 0 ≤ c₁ := zero_le_one.trans hc₁1
  obtain ⟨a', ha'⟩ : ∃ a' : ℕ, a' = ⌈a⌉₊ := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈j⌉₊ + 5 * (a' + 8) + 44 := ⟨_, rfl⟩
  obtain ⟨cr, hcr⟩ := (WalkRange.proof 4 1 (by norm_num)).1 J
  obtain ⟨CD, hCD0, hdata⟩ := exists_data_cells hT q hq
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 8 + 4 * (ρ + 404 + q.s.k) + 2 * ⌈(0 : ℝ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : ℝ, w' = max w 1 := ⟨_, rfl⟩
  have hww : w ≤ w' := hw' ▸ le_max_left _ _
  have hw1 : 1 ≤ w' := hw' ▸ le_max_right _ _
  obtain ⟨Mw, hMw⟩ : ∃ Mw : ℝ, Mw = max (q.𝔟.moment (w' * (2 * s))) 0 := ⟨_, rfl⟩
  obtain ⟨Mc, hMc⟩ : ∃ Mc : ℝ, Mc = max (q.𝔟.moment (c₁ * (2 * s))) 0 := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = (W8.latticeSum 4).toReal := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := hΛ ▸ ENNReal.toReal_nonneg
  have hΛe : W8.latticeSum 4 = ENNReal.ofReal Λ :=
    by rw [hΛ, ENNReal.ofReal_toReal (W8.latticeSum_ne_top 4)]
  set Nρ : ℕ := (2 * ρ + 1) ^ 4 with hNρ
  set Nb : ℕ := (2 * 404 + 1) ^ 4 with hNb
  set Nk : ℕ := (2 * q.s.k + 1) ^ 4 with hNk
  obtain ⟨cr', hcr'⟩ : ∃ cr' : ℝ, cr' = max cr 0 := ⟨_, rfl⟩
  have hcrr : cr ≤ cr' := hcr' ▸ le_max_left _ _
  have hcr0 : 0 ≤ cr' := hcr' ▸ le_max_right _ _
  obtain ⟨Ke, hKe⟩ : ∃ Ke : ℝ,
      Ke = 2 * c₁ * 8 * cr' ^ 2 * 256 * Λ * (Nρ : ℝ) ^ 2 * Nb * Nk := ⟨_, rfl⟩
  have hMw0 : 0 ≤ Mw := hMw ▸ le_max_right _ _
  have hMc0 : 0 ≤ Mc := hMc ▸ le_max_right _ _
  have hKe1 : 0 ≤ max Ke 1 := zero_le_one.trans (le_max_right _ _)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max Ke 1 + 6 * J + Mw + Mc := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hCe : max Ke 1 + (6 * J : ℕ) + (Mw + Mc) ≤ C := by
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
  obtain ⟨hr₁5, hr₁D, hr₁ρ, -, hr₁8⟩ :=
    far_radius (cA := 0) (ρ := ρ) (k := q.s.k) hκ2 hU hCD0 hN hr₁
  have hr₁1 : 1 ≤ r₁ := by linarith
  have hr₁0 : 0 < r₁ := by linarith
  obtain ⟨B, hB, -, hdat⟩ := hdata n S D h
  obtain ⟨hmass, hrate⟩ : D.env.mass = D.m ∧ D.env.rateBound = D.κ₀ := by
    unfold ThinData.env
    cases D.side <;> exact ⟨rfl, rfl⟩
  have hae := ae_network_speed h hcs hc₁0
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
  set Tf : (Fin 4 → ℤ) → Sample 4 S → ℝ≥0∞ := fun z x => ∑ z' ∈ latticeBox ρ z,
    ∑ z'' ∈ latticeBox 404 z', ∑ y ∈ latticeBox q.s.k z'',
      ENNReal.ofReal (D.V.weight (x y) ^ c₁) with hTf
  have hTm : ∀ z, Measurable (Tf z) := fun z => Finset.measurable_sum _ fun _ _ =>
    Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun y _ => hwm y c₁
  have hTn : ∀ z, lqNorm (2 * s) (Tf z) D.V.law ≤
      (Nρ : ℝ≥0∞) * ((Nb : ℝ≥0∞) * ((Nk : ℝ≥0∞) * ENNReal.ofReal ((2 * D.K) ^ Mc))) := by
    rw [hMc]
    intro z
    refine lqNorm_box_le h2s ρ z (fun z' => Finset.measurable_sum _ fun _ _ =>
      Finset.measurable_sum _ fun y _ => hwm y c₁) fun z' => ?_
    refine lqNorm_box_le h2s 404 z' (fun z'' => Finset.measurable_sum _ fun y _ => hwm y c₁)
      fun z'' => ?_
    exact lqNorm_weightBox_le h hc₁1 h2s q.s.k z''
  -- the exponents
  set p' : ℕ := 2 * J - (a' + 8) with hp'
  have hp'J : p' + 8 + a' = 2 * J := by omega
  have haa : a ≤ (a' : ℝ) := ha' ▸ Nat.le_ceil a
  set β : ℕ → ↥((D.ball r₁)ᶜ) → ℝ≥0∞ := fun e z =>
    ENNReal.ofReal (((1 + ‖intVec z.1 - D.x₀‖) ^ (e + 8))⁻¹) with hβ
  have hβsum : ∀ e, ∑' z, β e z ≤ ENNReal.ofReal (256 * (r₁ ^ e)⁻¹ * Λ) := by
    intro e
    refine (tsum_tail_le D.x₀ hr₁1 e).trans_eq ?_
    rw [hΛe, ← ENNReal.ofReal_mul (by positivity)]
  set α' : ℝ := 2 * c₁ * D.datumBound ^ 2 * cr' ^ 2 * D.t ^ (2 * J) * 4 ^ (2 * J) with hα'
  have hα'0 : 0 ≤ α' := by rw [hα']; positivity
  have hpt : ∀ᵐ x ∂D.V.law,
      (∑' z : ↥((D.ball r₁)ᶜ),
          ENNReal.ofReal ((1 + ‖intVec z.1 - D.x₀‖) ^ a) * D.nearEnergy ρ w x z.1) ≤
        ENNReal.ofReal α' * ∑' z, β p' z * (Wf z.1 x * Tf z.1 x) := by
    filter_upwards [hae] with x hx
    obtain ⟨hxn, hxs⟩ := hx
    have hu : D.volt x = (fieldWalk D.κ₀ (D.env.field x) (D.m x) D.t).resolvent D.datum := by
      unfold ThinData.volt WalkEnv.walk
      rw [hmass, hrate]
    have hrange : ∀ y, (fieldWalk D.κ₀ (D.env.field x) (D.m x) D.t).lexpectLifetimes 1 y (fun l =>
        ENNReal.ofReal ((1 + (WalkPath.visited Prod.fst y l).ncard +
          Metric.diam (WalkPath.visited Prod.fst y l)) ^ J)) ≤ ENNReal.ofReal (cr' * D.t ^ J) :=
      fun y => (hcr n q.s.k D.F.U D.κ₀ c₁ c₁ _ _ _ hxn hxs D.t ht1 y).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcrr
          (pow_nonneg ht0.le _)))
    have key : ∀ z : ↥((D.ball r₁)ᶜ),
        ENNReal.ofReal ((1 + ‖intVec z.1 - D.x₀‖) ^ a) * D.nearEnergy ρ w x z.1 ≤
          ENNReal.ofReal α' * (β p' z * (Wf z.1 x * Tf z.1 x)) := by
      intro z
      have hz : r₁ < ‖intVec z.1 - D.x₀‖ := lt_of_not_ge z.2
      have hfar := far_of_near (ρ := ρ) (z := z.1) hB rfl (hr₁D.trans hz.le) (hr₁ρ.trans hz.le)
      have hL4 : 4 ≤ ‖intVec z.1 - D.x₀‖ := by linarith
      exact nearEnergy_far_le D x hc₁1 ht1 hxn hxs (Plain.abs_datum_le h) hdat hcr0 hrange hu
        hw hww haa hp'J hL4 (hr₁ρ.trans hz.le) hfar
    refine (ENNReal.tsum_le_tsum key).trans_eq ?_
    rw [ENNReal.tsum_mul_left]
  refine (LocalMin.lqNorm_mono_ae hs0.le hpt).trans ?_
  rw [LocalMin.lqNorm_const_mul hs0 ENNReal.ofReal_ne_top]
  set Xw : ℝ≥0∞ := (Nρ : ℝ≥0∞) * ENNReal.ofReal ((2 * D.K) ^ Mw) with hXw
  set Xt : ℝ≥0∞ := (Nρ : ℝ≥0∞) *
    ((Nb : ℝ≥0∞) * ((Nk : ℝ≥0∞) * ENNReal.ofReal ((2 * D.K) ^ Mc))) with hXt
  have hsum : lqNorm s (fun x => ∑' z, β p' z * (Wf z.1 x * Tf z.1 x)) D.V.law ≤
      ENNReal.ofReal (256 * (r₁ ^ p')⁻¹ * Λ) * (Xw * Xt) := by
    have hZ : ∀ z : ↥((D.ball r₁)ᶜ),
        AEMeasurable (fun x => β p' z * (Wf z.1 x * Tf z.1 x)) D.V.law :=
      fun z => (((hWm z.1).mul (hTm z.1)).const_mul (β p' z)).aemeasurable
    refine (lqNorm_tsum_le (Z := fun (z : ↥((D.ball r₁)ᶜ)) x => β p' z * (Wf z.1 x * Tf z.1 x))
      hs hZ).trans ?_
    refine le_trans (ENNReal.tsum_le_tsum (g := fun z => β p' z * (Xw * Xt)) fun z => ?_) ?_
    · rw [LocalMin.lqNorm_const_mul hs0 ENNReal.ofReal_ne_top]
      exact mul_le_mul_right ((lqNorm_mul_le hs0 (hWm z.1).aemeasurable
        (hTm z.1).aemeasurable).trans (mul_le_mul' (hWn z.1) (hTn z.1))) _
    · rw [ENNReal.tsum_mul_right]
      exact mul_le_mul_left (hβsum p') _
  refine (mul_le_mul_right hsum _).trans ?_
  have h1 : 0 ≤ 256 * (r₁ ^ p')⁻¹ * Λ := by positivity
  have h2 : 0 ≤ (2 * D.K) ^ Mw := Real.rpow_nonneg hκ0.le _
  have h3 : 0 ≤ (2 * D.K) ^ Mc := Real.rpow_nonneg hκ0.le _
  rw [hXw, hXt, ← ENNReal.ofReal_natCast Nρ, ← ENNReal.ofReal_natCast Nb,
    ← ENNReal.ofReal_natCast Nk, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) h2), ← ENNReal.ofReal_mul h1,
    ← ENNReal.ofReal_mul hα'0]
  refine ENNReal.ofReal_le_ofReal ?_
  exact energy_arith hκ2 hU ht0.le htU hr₁5 hΛ0 hc₁0 (datumBound_sq_le D hU ht0.le htU)
    (by omega) (hKe ▸ hCe)

end HDHC.ExtE.FarSum
