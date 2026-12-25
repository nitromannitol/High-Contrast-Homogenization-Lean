module

public import HDHC.Proofs.Exterior.FarSum
public import HDHC.Proofs.Exterior.ThinScales
public import HDHC.Proofs.Exterior.SampleRegularity
public import HDHC.Proofs.Walk.LossMoments
public import HDHC.Proofs.Compact.RandomIntegral
public import HDHC.Statements.Exterior.TotalCosts

/-!
# The weighted sums of all the costs and energies

Lemma E42 and the decay lemma. The cells are split at the radius `(2K)^C₀ U^5`. In this ball the
maximum of the weights is removed with `LossMoments` and the unweighted sums are those of
`PlainCosts`. Outside it the sums are smaller than every negative power of `U`. Both parts hold for
every level `U ≥ 1`, so no case distinction in `U` is made.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtE

namespace TotalSum

/-- The weighted sum over the cells of `B`: the maximum of the weights is taken out, and the boxes
overlap at most `(2ρ+1)^4` times. -/
theorem tsum_near_le {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S) (ρ : ℕ) {w a : ℝ}
    (hw : 0 ≤ w) (ha : w ≤ a) (x : Sample 4 S) (B : Set (Fin 4 → ℤ)) (A : Finset (Fin 4 → ℤ))
    (hA : ∀ z ∈ B, ∀ y ∈ latticeBox ρ z, y ∈ A) (f : (Fin 4 → ℤ) → ℝ≥0∞) :
    ∑' z : B, D.boxWeight ρ x z.1 ^ w * ∑ y ∈ latticeBox ρ z.1, f y ≤
      (1 + A.sup fun z => ENNReal.ofReal (D.V.weight (x z)) ^ a) *
        ((((2 * ρ + 1) ^ 4 : ℕ) : ℝ≥0∞) * ∑' y, f y) := by
  set Y : ℝ≥0∞ := A.sup fun z => ENNReal.ofReal (D.V.weight (x z)) ^ a with hY
  have ha0 : 0 ≤ a := hw.trans ha
  have hbox : ∀ z ∈ B, D.boxWeight ρ x z ^ w ≤ 1 + Y := by
    intro z hz
    have hne : (latticeBox ρ z).Nonempty := ⟨z, W3.mem_latticeBox.2 fun i => by omega⟩
    obtain ⟨y, hy, hmax⟩ := Finset.exists_mem_eq_sup _ hne
      fun z' => ENNReal.ofReal (D.V.weight (x z'))
    have h1 : 1 ≤ D.boxWeight ρ x z := le_max_left _ _
    refine (ENNReal.rpow_le_rpow_of_exponent_le h1 ha).trans ?_
    unfold ThinData.boxWeight
    rw [hmax, (ENNReal.monotone_rpow_of_nonneg ha0).map_max, ENNReal.one_rpow]
    refine max_le le_self_add (le_add_left ?_)
    exact Finset.le_sup (f := fun z => ENNReal.ofReal (D.V.weight (x z)) ^ a) (hA z hz y hy)
  have hsum : ∑' z : B, ∑ y ∈ latticeBox ρ z.1, f y ≤
      (((2 * ρ + 1) ^ 4 : ℕ) : ℝ≥0∞) * ∑' y, f y := by
    refine (ENNReal.tsum_comp_le_tsum_of_injective (f := fun z : B => z.1) Subtype.val_injective
      fun z => ∑ y ∈ latticeBox ρ z, f y).trans ?_
    refine (T4.tsum_sum_latticeBox_le ρ f).trans_eq ?_
    rw [W8.card_latticeBox]
  refine (ENNReal.tsum_le_tsum fun z : B => mul_le_mul_left (hbox z.1 z.2) _).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right hsum _

/-- The norm of a sum which is split into a near part `(1 + Y) N Z` and a far part `F`. -/
theorem lqNorm_split_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {κ U q δ c p C : ℝ} (hκ : 2 ≤ κ) (hU : 1 ≤ U) (hq : 1 ≤ q) (hδ : 0 < δ) (N : ℕ)
    {T Y Z F : Ω → ℝ≥0∞} {V : ℝ≥0∞} (hY : Measurable Y) (hZ : Measurable Z) (hF : Measurable F)
    (hT : ∀ x, T x ≤ (1 + Y x) * ((N : ℝ≥0∞) * Z x) + F x)
    (hYq : lqNorm (2 * q) Y μ ≤ ENNReal.ofReal (κ ^ c * U ^ (δ / 2)))
    (hZq : lqNorm (2 * q) Z μ ≤ ENNReal.ofReal (κ ^ p * U ^ (δ / 2)) * V)
    (hFq : lqNorm q F μ ≤ ENNReal.ofReal (κ ^ C) * V) :
    lqNorm q T μ ≤ ENNReal.ofReal (κ ^ (max (max c 0 + 1 + N + p) C + 1) * U ^ δ) * V := by
  have hκ0 : 0 < κ := by linarith
  have hκ1 : 1 ≤ κ := by linarith
  have hU0 : 0 < U := by linarith
  have hq0 : 0 < q := by linarith
  have h2q : 1 ≤ 2 * q := by linarith
  set c' : ℝ := max c 0 with hc'
  set e₁ : ℝ := c' + 1 + N + p with he₁
  set E : ℝ := max e₁ C with hE
  have hUh : 1 ≤ U ^ (δ / 2) := Real.one_le_rpow hU (by linarith)
  have hUd : 1 ≤ U ^ δ := Real.one_le_rpow hU hδ.le
  -- the factor of the weights
  have hA : lqNorm (2 * q) (fun x => 1 + Y x) μ ≤
      ENNReal.ofReal (κ ^ (c' + 1) * U ^ (δ / 2)) := by
    refine (HDHC.lqNorm_add_le h2q aemeasurable_const hY.aemeasurable).trans ?_
    rw [HDHC.lqNorm_const (by linarith)]
    have h1 : 1 ≤ κ ^ c' * U ^ (δ / 2) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hκ1 (le_max_right _ _)) hUh
    have h2 : lqNorm (2 * q) Y μ ≤ ENNReal.ofReal (κ ^ c' * U ^ (δ / 2)) :=
      hYq.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hκ1 (le_max_left _ _)) (by positivity)))
    refine (add_le_add le_rfl h2).trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_add hκ0, Real.rpow_one]
    nlinarith only [h1, hκ]
  have hN : (N : ℝ≥0∞) ≤ ENNReal.ofReal (κ ^ (N : ℝ)) := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_natCast]
    have h1 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    exact h1.trans (pow_le_pow_left₀ zero_le_two hκ N)
  have hNZ : lqNorm (2 * q) (fun x => (N : ℝ≥0∞) * Z x) μ ≤
      ENNReal.ofReal (κ ^ (N : ℝ)) * (ENNReal.ofReal (κ ^ p * U ^ (δ / 2)) * V) := by
    rw [HDHC.lqNorm_const_mul (by linarith) (ENNReal.natCast_ne_top N)]
    exact mul_le_mul' hN hZq
  have hnear : lqNorm q (fun x => (1 + Y x) * ((N : ℝ≥0∞) * Z x)) μ ≤
      ENNReal.ofReal (κ ^ e₁ * U ^ δ) * V := by
    refine (FarSum.lqNorm_mul_le hq0 (hY.const_add 1).aemeasurable
      (hZ.const_mul _).aemeasurable).trans ((mul_le_mul' hA hNZ).trans_eq ?_)
    have e : κ ^ e₁ * U ^ δ =
        κ ^ (c' + 1) * U ^ (δ / 2) * (κ ^ (N : ℝ) * (κ ^ p * U ^ (δ / 2))) := by
      have h1 : U ^ δ = U ^ (δ / 2) * U ^ (δ / 2) := by
        rw [← Real.rpow_add hU0, add_halves]
      rw [he₁, Real.rpow_add hκ0, Real.rpow_add hκ0, h1]
      ring
    rw [e, ENNReal.ofReal_mul (p := κ ^ (c' + 1) * U ^ (δ / 2)) (by positivity),
      ENNReal.ofReal_mul (p := κ ^ (N : ℝ)) (by positivity)]
    ring
  refine (HDHC.lqNorm_mono_ae hq0.le (Filter.Eventually.of_forall hT)).trans ?_
  refine (HDHC.lqNorm_add_le hq
    ((hY.const_add 1).mul (hZ.const_mul _)).aemeasurable hF.aemeasurable).trans ?_
  refine (add_le_add hnear hFq).trans ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h1 : κ ^ e₁ * U ^ δ ≤ κ ^ E * U ^ δ :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hκ1 (le_max_left _ _))
      (by positivity)
  have h2 : κ ^ C ≤ κ ^ E * U ^ δ :=
    (Real.rpow_le_rpow_of_exponent_le hκ1 (le_max_right _ _)).trans
      (le_mul_of_one_le_right (by positivity) hUd)
  have h3 : 2 * κ ^ E ≤ κ ^ (E + 1) := by
    rw [Real.rpow_add hκ0, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left hκ (by positivity)
  have h4 := mul_le_mul_of_nonneg_right h3 (zero_le_one.trans hUd)
  linarith

/-- The two sums at one exponent `q` and one loss `δ`. The constant does not depend on the
setting. -/
theorem exists_total_le (q : ThinConst) (hq : q.IsValid) (ρ : ℕ) {w : ℝ} (hw : 0 ≤ w)
    {s δ : ℝ} (hs : 1 ≤ s) (hδ : 0 < δ) :
    ∃ e : ℝ, ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D →
        lqNorm s (fun x => ∑' z, D.nearCost ρ w x z) D.V.law ≤
          lossFactor D.K D.F.U e δ * ENNReal.ofReal D.testVol⁻¹ ∧
        lqNorm s (fun x => ∑' z, D.nearEnergy ρ w x z) D.V.law ≤
          lossFactor D.K D.F.U e δ *
            ENNReal.ofReal (D.F.U ^ (12 * Exterior.tau) * D.vol) := by
  obtain ⟨C₀, CF, hC₀, hCF, hfar⟩ := exists_farSum_le ThinScales.proof q hq ρ
    (w := w) (a := 0) (s := s) (j := 0) hw le_rfl hs le_rfl
  obtain ⟨CT, hCT0, hsc⟩ := ThinScales.proof q hq
  obtain ⟨prof, hprof⟩ := PlainCosts.proof q hq ρ
  set a : ℝ := max w 1 with ha
  set b : ℝ := 4 * (C₀ + (2 * ρ + 3 : ℕ)) + 20 with hb
  have hb1 : 1 ≤ b := by
    have : (0 : ℝ) ≤ ((2 * ρ + 3 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hb]; linarith
  obtain ⟨c, _, hloss⟩ := LossMoments.proof 4 q.s a b 2 (2 * s) (δ / 2) (by norm_num)
    (le_max_right _ _) hb1 one_lt_two (by linarith) (by linarith)
  set N : ℕ := (2 * ρ + 1) ^ 4 with hN
  set p : ℝ := prof (2 * s) (δ / 2) with hp
  refine ⟨max (max (max c 0 + 1 + N + p) CF + 1) (max (max c 0 + 1 + N + p) (CF + CT) + 1),
    fun n S _ _ D h => ?_⟩
  have hU : 1 ≤ D.F.U := h.level.massLevel.level.one_le
  have hU0 : 0 < D.F.U := by linarith
  have hK := h.one_lt
  set κ : ℝ := 2 * D.K with hκ
  have hκ2 : 2 ≤ κ := by rw [hκ]; linarith
  have hκ1 : 1 ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  have henv := CompactK12.isEnvironment_side h.level.massLevel D.side
  have hlaw : (D.F.sideEnv D.V D.m D.κ₀ D.side).law = D.V.law :=
    CompactK12.sideEnv_law D.side
  have hwt : (D.F.sideEnv D.V D.m D.κ₀ D.side).weights = fun x z => D.V.weight (x z) := by
    cases D.side <;> rfl
  have : IsProbabilityMeasure D.V.law := hlaw ▸ henv.isProbabilityMeasure
  -- the ball
  set r₁ : ℝ := κ ^ C₀ * D.F.U ^ (5 : ℝ) with hr₁
  have hr1 : 1 ≤ r₁ := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hκ1 hC₀)
    (Real.one_le_rpow hU (by norm_num))
  have hR0 : 0 ≤ r₁ + ρ := add_nonneg (zero_le_one.trans hr1) (Nat.cast_nonneg _)
  obtain ⟨A, hA, hAcard⟩ := X10.exists_ballFinset D.x₀ hR0
  have hAB : ∀ z ∈ D.ball r₁, ∀ y ∈ latticeBox ρ z, y ∈ A := by
    intro z hz y hy
    refine hA y ?_
    have hyz : latticeSize (y - z) ≤ ρ := by
      have h0 : latticeSize (z - y) ≤ ρ := FarSum.latticeSize_sub_le_of_mem hy
      have e : latticeSize (y - z) = latticeSize (z - y) := by
        unfold latticeSize
        refine Finset.sup_congr rfl fun i _ => ?_
        simp only [Pi.sub_apply]
        omega
      rwa [e]
    have h1 := (FarSum.norm_intVec_sub_le y z).trans (Nat.cast_le.2 hyz)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (intVec y) (intVec z) D.x₀
    have h3 : ‖intVec z - D.x₀‖ ≤ r₁ := hz
    linarith
  have hcard : (A.card : ℝ) ≤ (2 * D.K * D.F.U) ^ b := by
    set M : ℕ := 2 * ρ + 3 with hM
    have h1 : 2 * (r₁ + ρ) + 1 ≤ κ ^ (C₀ + M) * D.F.U ^ (5 : ℝ) := by
      have h2 : 2 * (r₁ + ρ) + 1 ≤ (M : ℝ) * r₁ := by
        have h3 : (ρ : ℝ) * 1 ≤ ρ * r₁ := mul_le_mul_of_nonneg_left hr1 (Nat.cast_nonneg _)
        have h4 : (0 : ℝ) ≤ ρ * r₁ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        rw [hM]; push_cast; nlinarith only [h3, h4, hr1]
      have h5 : (M : ℝ) ≤ κ ^ (M : ℝ) := by
        rw [Real.rpow_natCast]
        have h6 : (M : ℝ) ≤ 2 ^ M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
        exact h6.trans (pow_le_pow_left₀ zero_le_two hκ2 M)
      refine h2.trans ((mul_le_mul_of_nonneg_right h5 (by linarith)).trans_eq ?_)
      rw [hr₁, Real.rpow_add hκ0]
      ring
    have h7 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 2 * (r₁ + ρ) + 1) h1 4
    refine hAcard.trans (h7.trans ?_)
    rw [Real.mul_rpow hκ0.le hU0.le, mul_pow, ← Real.rpow_mul_natCast hκ0.le,
      ← Real.rpow_mul_natCast hU0.le]
    have h8 : (0 : ℝ) ≤ C₀ + M := add_nonneg hC₀ (Nat.cast_nonneg _)
    refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hκ1 ?_)
      (Real.rpow_le_rpow_of_exponent_le hU ?_) (by positivity) (by positivity)
    · rw [hb]; push_cast; linarith
    · rw [hb]
      have : (0 : ℝ) ≤ ((2 * ρ + 3 : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at this ⊢
      linarith
  -- the maximum of the weights in the ball
  set Y : Sample 4 S → ℝ≥0∞ := fun x => A.sup fun z => ENNReal.ofReal (D.V.weight (x z)) ^ a
    with hY
  have hYm : Measurable Y := by
    have := WalkW7.measurable_sup_weights henv A a
    rwa [hwt] at this
  have hYq : lqNorm (2 * s) Y D.V.law ≤ ENNReal.ofReal (κ ^ c * D.F.U ^ (δ / 2)) := by
    have h1 := (hloss n S _ D.K D.F.U hK.le hU henv D.F.U A hU hcard).1
    rw [hwt, hlaw] at h1
    exact h1
  -- measurability
  obtain ⟨-, -, hcm, hem⟩ := SampleRegularity.proof q hq n S D h
  have hwm : ∀ z, Measurable fun x : Sample 4 S => D.V.weight (x z) := fun z => by
    have h1 := henv.measurable_weight
    have h2 : (D.F.sideEnv D.V D.m D.κ₀ D.side).weight = D.V.weight := by
      cases D.side <;> rfl
    rw [h2] at h1
    exact h1.comp (measurable_pi_apply z)
  have hbm : ∀ z, Measurable fun x => D.boxWeight ρ x z := fun z => by
    unfold ThinData.boxWeight
    refine measurable_const.max ?_
    have h1 := WalkW7.measurable_sup_weights henv (latticeBox ρ z) 1
    rw [hwt] at h1
    simpa only [ENNReal.rpow_one] using h1
  have hncm : ∀ z, Measurable fun x => D.nearCost ρ w x z := fun z =>
    ((hbm z).pow_const w).mul (Finset.measurable_sum _ fun y _ => (hcm y).ennreal_ofReal)
  have hnem : ∀ z, Measurable fun x => D.nearEnergy ρ w x z := fun z =>
    ((hbm z).pow_const w).mul (Finset.measurable_sum _ fun y _ => (hem ρ y).ennreal_ofReal)
  -- the far part
  obtain ⟨hFc, hFe⟩ := hfar n S D h r₁ le_rfl
  simp only [Real.rpow_zero, ENNReal.ofReal_one, one_mul, neg_zero, mul_one] at hFc hFe
  have hsplit : ∀ f : (Fin 4 → ℤ) → ℝ≥0∞,
      ∑' z, f z = ∑' z : D.ball r₁, f z + ∑' z : ↥((D.ball r₁)ᶜ), f z := fun f =>
    (ENNReal.summable.tsum_add_tsum_compl ENNReal.summable).symm
  obtain ⟨hPc, hPe⟩ := hprof n S D h
  refine ⟨?_, ?_⟩
  · have key := lqNorm_split_le (μ := D.V.law) (V := ENNReal.ofReal D.testVol⁻¹) (p := p) (C := CF)
      (c := c) (q := s) hκ2 hU hs hδ N
      (T := fun x => ∑' z, D.nearCost ρ w x z) (Y := Y)
      (Z := fun x => ∑' z, ENNReal.ofReal (D.cost x z))
      (F := fun x => ∑' z : ↥((D.ball r₁)ᶜ), D.nearCost ρ w x z) hYm
      (Measurable.tsum fun z => (hcm z).ennreal_ofReal)
      (Measurable.tsum fun z => hncm z.1)
      (fun x => by
        rw [hsplit]
        exact add_le_add (tsum_near_le D ρ hw (le_max_left _ _) x _ A hAB _) le_rfl)
      hYq (hPc (2 * s) (δ / 2) (by linarith) (by linarith))
      (hFc.trans (by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))))
    refine key.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hκ1 (le_max_left _ _)) (by positivity)
  · have hvol : 1 ≤ κ ^ CT * (D.F.U ^ (12 * Exterior.tau) * D.vol) := by
      have hsc' := hsc n S D h
      have hv : 0 < D.vol := hsc'.2.1
      have ht : D.t ≤ κ ^ CT * D.F.U ^ (-(1 / 2) - Exterior.alp + Exterior.the / 2) * D.vol :=
        hsc'.2.2.2.1
      have h1 : 1 ≤ D.t :=
        (Real.one_le_rpow hU (by norm_num [Exterior.alp])).trans h.le_time
      have h2 : D.F.U ^ (-(1 / 2) - Exterior.alp + Exterior.the / 2) ≤
          D.F.U ^ (12 * Exterior.tau) :=
        Real.rpow_le_rpow_of_exponent_le hU
          (by norm_num [Exterior.alp, Exterior.the, Exterior.tau])
      refine h1.trans (ht.trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hv.le) (by positivity)
    have key := lqNorm_split_le (μ := D.V.law)
      (V := ENNReal.ofReal (D.F.U ^ (12 * Exterior.tau) * D.vol)) (p := p) (C := CF + CT)
      (c := c) (q := s) hκ2 hU hs hδ N
      (T := fun x => ∑' z, D.nearEnergy ρ w x z) (Y := Y)
      (Z := fun x => ∑' z, ENNReal.ofReal (D.energy ρ x z))
      (F := fun x => ∑' z : ↥((D.ball r₁)ᶜ), D.nearEnergy ρ w x z) hYm
      (Measurable.tsum fun z => (hem ρ z).ennreal_ofReal)
      (Measurable.tsum fun z => hnem z.1)
      (fun x => by
        rw [hsplit]
        exact add_le_add (tsum_near_le D ρ hw (le_max_left _ _) x _ A hAB _) le_rfl)
      hYq (hPe (2 * s) (δ / 2) (by linarith) (by linarith))
      (hFe.trans (by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_add hκ0, mul_assoc]
        exact le_mul_of_one_le_right (by positivity) hvol))
    refine key.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hκ1 (le_max_right _ _)) (by positivity)

end TotalSum

end HDHC.ExtE

namespace HDHC

/-- E42.1 with weights, the last claim of E45d. -/
theorem TotalCosts.proof : TotalCosts.Stmt := by
  intro q hq ρ w hw
  classical
  have key := fun (s δ : ℝ) (h : 1 ≤ s ∧ 0 < δ) =>
    ExtE.TotalSum.exists_total_le q hq ρ hw h.1 h.2
  refine ⟨fun s δ => if h : 1 ≤ s ∧ 0 < δ then (key s δ h).choose else 0,
    fun n S _ _ D h => ⟨fun s δ hs hδ => ?_, fun s δ hs hδ => ?_⟩⟩
  · simp only [dite_eq_left (show 1 ≤ s ∧ 0 < δ from ⟨hs, hδ⟩)]
    exact ((key s δ ⟨hs, hδ⟩).choose_spec n S D h).1
  · simp only [dite_eq_left (show 1 ≤ s ∧ 0 < δ from ⟨hs, hδ⟩)]
    exact ((key s δ ⟨hs, hδ⟩).choose_spec n S D h).2

end HDHC
