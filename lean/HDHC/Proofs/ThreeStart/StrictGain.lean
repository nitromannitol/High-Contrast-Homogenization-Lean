module

public import HDHC.Statements.ThreeStart.GoodCubes
public import HDHC.Statements.ThreeStart.StartSolutions
public import HDHC.Statements.ThreeStart.StartVoltage
public import HDHC.Statements.ThreeStart.StrictGain
public import HDHC.Statements.Walk.MeanComparison
public import HDHC.Proofs.ThreeStart.StrictGain.FiniteTime
public import HDHC.Proofs.ThreeStart.StrictGain.Split
public import HDHC.Proofs.ThreeStart.StrictGain.TileBound

/-!
# Strict gain for the flux minus the effective response, d = 3

Target `HDHC.StrictGain.Stmt`, section 4.

The solution `u` is compared with the massive voltage `u_T` at the time `T ≈ r^{9/5}`. The sum
`Σ θ F(u)` has mean zero; the variance of `Σ θ F(u_T)` is bounded by `LinearVariance`
(`StrictGain/FiniteTime.lean`); in `Σ θ F(u - u_T)` the weights are replaced by their means on tiles
of side `⌈r^{1/4}⌉²` (`StrictGain/Tiles.lean`), and on each tile the good cubes give the critical
exponent `-133/125` (`StrictGain/GoodSet.lean`, `StrictGain/BadSet.lean`).

The inputs that are not proved in this folder are hypotheses of `StrictGain.proof_of`.
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal

namespace HDHC

namespace StrictGain

/-- The first dyadic time after `r^{9/5}`. -/
theorem exists_dyadicTime {T₀ R : ℝ} (hT : 1 ≤ T₀) (hR : 1 ≤ R) :
    ∃ j : ℕ, R ≤ dyadicTime T₀ j ∧ dyadicTime T₀ j ≤ 2 * T₀ * R := by
  classical
  have hex : ∃ j : ℕ, R ≤ dyadicTime T₀ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt R one_lt_two
    exact ⟨j, hj.le.trans (le_mul_of_one_le_right (by positivity) hT)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases h : Nat.find hex with _ | i
  · rw [dyadicTime, pow_zero, one_mul]
    nlinarith
  · have h1 := Nat.find_min hex (show i < Nat.find hex by omega)
    rw [not_le, dyadicTime] at h1
    have h2 : 2 * R ≤ 2 * T₀ * R := by nlinarith
    rw [dyadicTime, pow_succ, mul_right_comm]
    linarith

/-- The decay factor at the time `t ≥ r^{9/5}`: `2^{-12j/25} ≤ T₀ r^{-108/125}`. -/
theorem decay_factor_le {T₀ r : ℝ} {j : ℕ} (hT : 1 ≤ T₀) (hr : 1 ≤ r)
    (h : r ^ (9 / 5 : ℝ) ≤ dyadicTime T₀ j) :
    (2 : ℝ) ^ (-(12 / 25 * (j : ℝ))) ≤ T₀ * r ^ (-(108 / 125) : ℝ) := by
  have hr0 : 0 < r := by linarith
  have hT0 : 0 < T₀ := by linarith
  have h1 : r ^ (9 / 5 : ℝ) / T₀ ≤ 2 ^ (j : ℝ) := by
    rw [div_le_iff₀ hT0, Real.rpow_natCast]
    exact h
  have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1
    (by norm_num : (-(12 / 25) : ℝ) ≤ 0)
  rw [← Real.rpow_mul zero_le_two] at h2
  have h3 : (j : ℝ) * -(12 / 25) = -(12 / 25 * (j : ℝ)) := by ring
  rw [h3] at h2
  refine h2.trans ?_
  rw [Real.div_rpow (by positivity) hT0.le, ← Real.rpow_mul hr0.le, Real.rpow_neg hT0.le,
    div_inv_eq_mul, mul_comm,
    show (9 / 5 : ℝ) * -(12 / 25) = -(108 / 125) by norm_num]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le hT (by norm_num)).trans_eq (Real.rpow_one _)

end StrictGain

open StrictGain

/-- T3.8, from the statements of its inputs. -/
theorem StrictGain.proof_of (hlv : LinearVariance.Stmt) (hgc : GoodCubes.Stmt)
    (hfr : FluxResponse.Stmt) (hsv : StartVoltage.Stmt) (hss : StartSolutions.Stmt)
    (hsc : StationaryCancellation.Stmt) (hmc : MeanComparison.Stmt) (hres : AffineResolvent.Stmt)
    (henv : AffineEnvironment.Stmt) (hlm : LossMoments.Stmt) (hgn : GlobalNetwork.Stmt) :
    StrictGain.Stmt := by
  intro s C₀ hC
  obtain ⟨σ, δ₁, hσ, -, hδ, hδ1, hsv⟩ := hsv (12 / 25) (by norm_num) (by norm_num)
  obtain ⟨cs, ks, hsv⟩ := hsv s
  set k : ℝ := max ks 0 with hk
  have hk0 : 0 ≤ k := le_max_right _ _
  obtain ⟨cw, c₄, hsv⟩ := hsv k (le_max_left _ _)
  obtain ⟨c₀, hss⟩ := hss 3 s le_rfl
  obtain ⟨cm, hmc⟩ := hmc 3 s c₀ (by norm_num)
  obtain ⟨cg, hgc⟩ := hgc s
  set q : ℕ := 2 * ⌈104 / δ₁⌉₊ with hq
  obtain ⟨cq, hgc⟩ := hgc q (even_two_mul _)
  have hqle : 208 / δ₁ ≤ (q : ℝ) := by
    have h1 := Nat.le_ceil (104 / δ₁)
    have h2 : 208 / δ₁ = 2 * (104 / δ₁) := by ring
    rw [h2, hq]
    push_cast
    linarith
  set aτ : ℝ := 2 * |cm| + 1 with haτ
  have haτ0 : 0 ≤ aτ := by positivity
  set aD : ℝ := 20 * k + 5 with haD
  set aT : ℝ := aD + 1 with haT
  set ap : ℝ := |cs| + 1 with hap
  obtain ⟨av, hv⟩ := finite_time_variance hlv s (aT := aT) (aτ := aτ) hC
  obtain ⟨aq, htile⟩ := tile_bound hfr hlm hres hgn henv s (aT := aT) (aD := aD) (aτ := aτ)
    (ap := ap) (cg := cg) (δ₁ := δ₁) (c₄ := c₄) (cq := cq) (q := q) haτ0 hδ hδ1 hqle
  set c₁ : ℝ := max s.c 1 with hc₁
  have hc₁1 : 1 ≤ c₁ := le_max_right _ _
  obtain ⟨n1, hn1⟩ := pow_unbounded_of_one_lt ((8 * C₀ ^ 4) ^ 2) one_lt_two
  obtain ⟨n2, hn2⟩ := pow_unbounded_of_one_lt (729 * 16 * C₀ ^ 2) one_lt_two
  obtain ⟨n3, hn3⟩ := pow_unbounded_of_one_lt (156 * c₁) one_lt_two
  set aA : ℝ := n2 + ((n3 + (aτ * 2 + 1)) + (|cw (12 / 25) c₁ 0 1| + 1 + aD)) with haA
  set aH : ℝ := n1 + aq with haH
  set aW : ℝ := max aA aH + 1 + 1 with haW
  refine ⟨max (av + 1) (aW + 1) + 1, ?_⟩
  intro n S _ _ E K U hK hU hE hm T Km hT p u hu r θ hr hθ
  obtain ⟨u', hu'⟩ := hsv n S E K U hK hU hE hm p
  set B : ℝ := 2 * K * U with hBdef
  have hU0 : 0 < U := by linarith
  have hB : 2 ≤ B := by
    have := mul_le_mul hK hU zero_le_one (by linarith)
    rw [hBdef]
    linarith
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hUB : U ≤ B := le_mul_of_one_le_left hU0.le (by linarith)
  have hKB : 2 * K ≤ B := le_mul_of_one_le_right (by linarith) hU
  have hK2 : 1 ≤ 2 * K := by linarith
  have hr0 : 0 < r := by linarith
  have := hE.isProbabilityMeasure
  -- the solution `u` has the differences of `u'`
  have hdiff := (hsc 3 s (by norm_num) n S E K U hK hU hE).2 p u u' hu hu'.isSolution
  have hconst : ∀ᵐ x ∂E.law, ∀ z, ∃ c : ℝ, ∀ a, cellVolt (u x) z a = cellVolt (u' x) z a + c := by
    filter_upwards [hdiff] with x hx z
    let a₀ : Terminal 3 n := ⟨0, true, fun _ => ⟨0, by positivity⟩⟩
    refine ⟨u x (glue z a₀) - u' x (glue z a₀), fun a => ?_⟩
    have := hx (glue z a) (glue z a₀)
    simp only [cellVolt]
    linarith
  have hmean : E.meanEnergy u = E.meanEnergy u' := by
    refine lintegral_congr_ae ?_
    filter_upwards [hconst, hE.isNetworkField] with x hx hnf
    obtain ⟨c, hc⟩ := hx 0
    exact congrArg _ (energy_add_const (hnf.regular 0).isNetwork hc)
  have hint : ∫⁻ x, ENNReal.ofReal (vecNormSq
      (∑' z, θ z • fluxDefect U (T + Km) (E.field x z) (cellVolt (u x) z))) ∂E.law =
      ∫⁻ x, ENNReal.ofReal (vecNormSq
      (∑' z, θ z • fluxDefect U (T + Km) (E.field x z) (cellVolt (u' x) z))) ∂E.law := by
    refine lintegral_congr_ae ?_
    filter_upwards [hconst, hE.isNetworkField] with x hx hnf
    refine congrArg (fun v => ENNReal.ofReal (vecNormSq v)) (tsum_congr fun z => ?_)
    obtain ⟨c, hc⟩ := hx z
    rw [fluxDefect_add_const U (T + Km) (hnf.regular z).isNetwork hc]
  rw [hint, hmean]
  set e := E.meanEnergy u' with he
  set D₀ : Mat 3 := T + Km with hD₀
  have hum : ∀ y, Measurable fun x => u' x y := hu'.measurable
  -- the matrices
  have hTb : ∀ b : Vec 3, b ⬝ᵥ T *ᵥ b ≤ B ^ aτ * vecNormSq b ∧
      vecNormSq (Km *ᵥ b) ≤ (B ^ aτ) ^ 2 * vecNormSq b := by
    intro b
    obtain ⟨-, h2, h3⟩ := (hmc n S E K U hK hU hE (hss n S E K U hK hU hE hm) T Km hT).2.1 b
    have hb := vecNormSq_nonneg b
    have hTb0 : 0 ≤ b ⬝ᵥ T *ᵥ b := by
      simpa using hT.posDef.posSemidef.dotProduct_mulVec_nonneg b
    have hsU : 1 ≤ √U := Real.one_le_sqrt.2 hU
    have hKc : (2 * K) ^ cm ≤ B ^ |cm| := rpow_le_base_rpow hK2 hKB
    have hKc0 : 0 ≤ (2 * K) ^ cm := Real.rpow_nonneg (by linarith) _
    have h4 : √U * b ⬝ᵥ T *ᵥ b ≤ B ^ (|cm| + 1) * vecNormSq b := by
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ hb)
      rw [Real.rpow_add hB0, Real.rpow_one]
      exact mul_le_mul hKc hUB hU0.le (by positivity)
    constructor
    · refine (le_mul_of_one_le_left hTb0 hsU).trans (h4.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hB1 ?_) hb))
      rw [haτ]
      linarith [abs_nonneg cm]
    · refine h3.trans ((mul_le_mul hKc h4 (mul_nonneg (Real.sqrt_nonneg _) hTb0)
        (by positivity)).trans ?_)
      rw [← mul_assoc, ← Real.rpow_add hB0, ← Real.rpow_natCast (B ^ aτ), ← Real.rpow_mul hB0.le]
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hB1 ?_) hb
      rw [haτ]
      push_cast
      linarith [abs_nonneg cm]
  set τ : ℝ := B ^ aτ with hτ
  have hτ1 : 1 ≤ τ := Real.one_le_rpow hB1 haτ0
  -- the time
  set T₀ : ℝ := ((2 * K) ^ k) ^ (20 : ℝ) * U ^ (5 : ℝ) with hT₀
  have hK20 : ((2 * K) ^ k) ^ (20 : ℝ) = (2 * K) ^ (k * 20) := by
    rw [← Real.rpow_mul (by linarith)]
  have hT₀1 : 1 ≤ T₀ := by
    rw [hT₀, hK20]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hK2 (by positivity))
      (Real.one_le_rpow hU (by norm_num))
  have hUT₀ : U ≤ T₀ := by
    rw [hT₀, hK20]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow hK2 (by positivity)))
    exact (Real.rpow_one U).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hU (by norm_num))
  have hT₀B : T₀ ≤ B ^ aD := by
    have h1 : aD = k * 20 + 5 := by rw [haD]; ring
    rw [hT₀, hK20, h1, Real.rpow_add hB0]
    exact mul_le_mul (Real.rpow_le_rpow (by linarith) hKB (by positivity))
      (Real.rpow_le_rpow hU0.le hUB (by norm_num)) (by positivity) (by positivity)
  obtain ⟨j, hrt, htT⟩ := exists_dyadicTime hT₀1
    (Real.one_le_rpow hr (by norm_num : (0 : ℝ) ≤ 9 / 5))
  set t := dyadicTime T₀ j with ht
  have ht1 : 1 ≤ t := le_trans (Real.one_le_rpow hr (by norm_num)) hrt
  have hUt : U ≤ t := hUT₀.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two))
  have htB : t ≤ B ^ aT * r ^ (9 / 5 : ℝ) := by
    refine htT.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [haT, Real.rpow_add hB0, Real.rpow_one, mul_comm (B ^ aD)]
    exact mul_le_mul (by linarith) hT₀B (by linarith) (by positivity)
  -- the decay
  have hdecfac : ENNReal.ofReal (2 ^ (-(12 / 25 * (j : ℝ)))) ≤ mon B r aD (-(108 / 125)) :=
    ofReal_le_mon ((decay_factor_le hT₀1 hr hrt).trans
      (mul_le_mul_of_nonneg_right hT₀B (by positivity)))
  have hσfac : ENNReal.ofReal (2 ^ (-(σ * (j : ℝ)))) ≤ mon B r aD (-(108 / 125)) := by
    refine le_trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)) hdecfac
    exact neg_le_neg (mul_le_mul_of_nonneg_right hσ.le (Nat.cast_nonneg j))
  have hdecay := hu'.decay j
  have hcorr : E.corrLevel p T₀ j ≤ mon B r aD (-(108 / 125)) * e :=
    (le_self_add.trans hdecay).trans (mul_le_mul_left hσfac _)
  have hneg : ∀ (A : CellMap 3 n) (f g : Terminal 3 n → ℝ),
      energy A (f - g) = energy A (g - f) := by
    intro A f g
    rw [energy, energy, pairing_eq_dotProduct, pairing_eq_dotProduct, ← neg_sub g f, mulVec_neg,
      neg_dotProduct_neg]
  have hvdec : E.meanEnergy (fun x y => u' x y - E.volt p t x y) ≤
      mon B r aD (-(108 / 125)) * e := by
    have h1 : E.meanEnergy (fun x y => u' x y - E.volt p t x y) =
        E.meanEnergy (fun x y => E.volt p t x y - u' x y) :=
      lintegral_congr fun x => congrArg _ (hneg _ _ _)
    rw [h1]
    exact (le_add_self.trans hdecay).trans (mul_le_mul_left hσfac _)
  have hp : ENNReal.ofReal (vecNormSq p) ≤ mon B r ap 0 * e := by
    refine hu'.slope_le.trans (mul_le_mul_left (ofReal_le_mon ?_) _)
    rw [Real.rpow_zero, mul_one, hap, Real.rpow_add hB0, Real.rpow_one]
    exact mul_le_mul (rpow_le_base_rpow hK2 hKB) hUB hU0.le (by positivity)
  -- the weights and the tiles
  obtain ⟨lo, m', hm'1, hm', hsupp⟩ := exists_support_cube hC hr hθ.toIsBoundedWeight
  set Q := cubeCells lo m' with hQ
  have htsum : ∀ x : Sample 3 S,
      ∑' z, θ z • fluxDefect U D₀ (E.field x z) (cellVolt (u' x) z) =
        ∑ z ∈ Q, θ z • fluxDefect U D₀ (E.field x z) (cellVolt (u' x) z) := fun x =>
    tsum_eq_sum fun z hz => by rw [hsupp z hz, zero_smul]
  simp only [htsum]
  set mt : ℕ := ⌈r ^ (1 / 4 : ℝ)⌉₊ with hmt
  have hr4 : 1 ≤ r ^ (1 / 4 : ℝ) := Real.one_le_rpow hr (by norm_num)
  have hmt1 : r ^ (1 / 4 : ℝ) ≤ mt := Nat.le_ceil _
  have hmt2 : (mt : ℝ) ≤ 2 * r ^ (1 / 4 : ℝ) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ r ^ (1 / 4 : ℝ) by positivity)
    rw [hmt]
    linarith
  have hmt0 : 0 < mt := by
    have : (0 : ℝ) < mt := lt_of_lt_of_le (by positivity) hmt1
    exact_mod_cast this
  set sd : ℕ := mt ^ 2 with hsd
  have hsd0 : 0 < sd := by positivity
  set v : Sample 3 S → Contact 3 n → ℝ := fun x y => u' x y - E.volt p t x y with hvdef
  obtain ⟨ce, cqe, henv'⟩ := henv 3 s (by norm_num)
  have hcm := (henv' n S E K U hK hU hE p t ht1).1
  have hvolt : ∀ y, Measurable fun x => E.volt p t x y := by
    intro y
    have h1 : (fun x => E.volt p t x y) = fun x => E.corr p t x y + vecDot p y.point := by
      funext x
      simp [WalkEnv.corr]
    rw [h1]
    exact (hcm y).add_const _
  have hvm : ∀ y, Measurable fun x => v x y := fun y => (hum y).sub (hvolt y)
  have hFm : ∀ (w : Sample 3 S → Contact 3 n → ℝ), (∀ y, Measurable fun x => w x y) →
      ∀ (z : Fin 3 → ℤ) (i : Fin 3),
        Measurable fun x => fluxDefect U D₀ (E.field x z) (cellVolt (w x) z) i := by
    intro w hw z i
    have h3 := (measurable_fluxDefect_map hE D₀ i).comp (measurable_cellPair hw z)
    exact h3
  have hFsq : ∀ z, Measurable fun x => ENNReal.ofReal (vecNormSq
      (fluxDefect U D₀ (E.field x z) (cellVolt (v x) z))) := fun z =>
    (Finset.measurable_sum Finset.univ fun i _ =>
      (hFm v hvm z i).mul (hFm v hvm z i)).ennreal_ofReal
  -- the average over a tile
  have hG : ∀ y : Fin 3 → ℤ, ∫⁻ x, ENNReal.ofReal (vecNormSq
      (avgFlux E U D₀ v (tile sd y) x)) ∂E.law ≤ mon B r aq (-(21 / 20)) * e := by
    intro y
    exact htile n S E K U hK hU hE hm T Km hT.posDef hT.skew hTb p u' hum
      hu'.isSolution.volt_diff hu'.op_eq_zero hu'.energy_lt_top hu'.higher T₀ r j mt
      (fun i => (sd : ℤ) * (y i / sd)) hr hmt1 hmt2 hrt htB hcorr hvdec hp
      (hgc n S E K U hK hU hE hm T Km hT _ mt hmt0)
  set α : (Fin 3 → ℤ) → ℝ := fun z => θ z - ((sd : ℝ) ^ 3)⁻¹ * ∑ y ∈ tile sd z, θ y with hα
  set Q' := Q.biUnion (tile sd) with hQ'
  have hQQ : Q ⊆ Q' := fun y hy => Finset.mem_biUnion.2 ⟨y, hy, self_mem_tile hsd0 y⟩
  -- the error of the tile means
  have hA : ∫⁻ x, ENNReal.ofReal (vecNormSq
      (∑ z ∈ Q', α z • fluxDefect U D₀ (E.field x z) (cellVolt (v x) z))) ∂E.law ≤
        mon B r aA (-(21 / 20)) * e := by
    have hcell : ∀ z, ∫⁻ x, ENNReal.ofReal (vecNormSq
        (fluxDefect U D₀ (E.field x z) (cellVolt (v x) z))) ∂E.law ≤
          mon B r ((n3 + (aτ * 2 + 1)) + (|cw (12 / 25) c₁ 0 1| + 1 + aD))
            (-(108 / 125)) * e := by
      intro z
      have hpt := flux_weight_ae hE hU0.le hT.posDef hT.skew hτ1 hTb v
      set Ψ : S → (Terminal 3 n → ℝ) → ℝ≥0∞ := fun y f =>
        ENNReal.ofReal (E.weight y) ^ c₁ * ENNReal.ofReal (energy (E.map y) f) with hΨ
      have hΨm : Measurable fun q : S × (Terminal 3 n → ℝ) => Ψ q.1 q.2 :=
        ((hE.measurable_weight.comp measurable_fst).ennreal_ofReal.pow_const c₁).mul
          (measurable_energy_map hE).ennreal_ofReal
      have hvd : HasStationaryDiff E.law v := by
        intro a
        have hcs := (henv' n S E K U hK hU hE p t ht1).2.1
        filter_upwards [hu'.isSolution.volt_diff a, hcs a] with x h1 h2 y y'
        have h3 := h1 y y'
        have h6 : ∀ y : Contact 3 n, vecDot p (shiftContact a y).point =
            vecDot p y.point + vecDot p (intVec a) := by
          intro y
          have h7 : (shiftContact a y).point = y.point + intVec a := by
            funext i
            simp only [Contact.point, shiftContact, intVec, Pi.add_apply, Int.cast_add]
            ring
          rw [h7]
          exact dotProduct_add p y.point (intVec a)
        have h4 := h2 y
        have h5 := h2 y'
        simp only [WalkEnv.corr] at h4 h5
        simp only [hvdef]
        linarith [h6 y, h6 y']
      have hshift := lintegral_cell hE hvm hvd Ψ hΨm
        (fun y f f' c hn hf => by simp only [hΨ, energy_add_const hn hf]) z
      have hzero : ∫⁻ x, Ψ (x 0) (cellVolt (v x) 0) ∂E.law ≤
          mon B r (|cw (12 / 25) c₁ 0 1| + 1 + aD) (-(108 / 125)) * e := by
        have hw := ((hu'.weighted (12 / 25) c₁ 1 0 (by norm_num) hσ hc₁1 one_pos).1 j)
        have h1 : ∫⁻ x, Ψ (x 0) (cellVolt (v x) 0) ∂E.law ≤
            ENNReal.ofReal ((2 * K) ^ cw (12 / 25) c₁ 0 1 * U ^ (1 : ℝ) *
              2 ^ (-(12 / 25 * (j : ℝ)))) * e := by
          refine le_trans (lintegral_mono fun x => ?_) hw
          have h2 : E.nearWeight 0 x = ENNReal.ofReal (E.weight (x 0)) := by
            have h3 : latticeBox 0 (0 : Fin 3 → ℤ) = {0} := by
              have h4 : (fun i : Fin 3 => (0 : Fin 3 → ℤ) i - ((0 : ℕ) : ℤ)) = 0 := by
                funext i; simp
              have h5 : (fun i : Fin 3 => (0 : Fin 3 → ℤ) i + ((0 : ℕ) : ℤ)) = 0 := by
                funext i; simp
              rw [latticeBox, h4, h5, Finset.Icc_self]
            rw [WalkEnv.nearWeight, h3, Finset.sup_singleton]
            rfl
          have h6 : cellE (E.field x) 0 (v x) =
              cellE (E.field x) 0 (fun y => E.volt p t x y - u' x y) := hneg _ _ _
          rw [h2, ← h6]
          exact mul_le_mul_right le_self_add _
        refine h1.trans (mul_le_mul_left ?_ _)
        rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by linarith) _)
          (Real.rpow_nonneg hU0.le _))]
        have h7 : ENNReal.ofReal ((2 * K) ^ cw (12 / 25) c₁ 0 1 * U ^ (1 : ℝ)) ≤
            mon B r (|cw (12 / 25) c₁ 0 1| + 1) 0 := by
          refine ofReal_le_mon ?_
          rw [Real.rpow_zero, mul_one, Real.rpow_add hB0, Real.rpow_one, Real.rpow_one]
          exact mul_le_mul (rpow_le_base_rpow hK2 hKB) hUB hU0.le (by positivity)
        refine (mul_le_mul' h7 hdecfac).trans_eq ?_
        rw [mon_mul hB hr, zero_add]
      have h8 : ENNReal.ofReal (156 * τ ^ 2 * U * c₁) ≤ mon B r (n3 + (aτ * 2 + 1)) 0 := by
        refine ofReal_le_mon ?_
        rw [Real.rpow_zero, mul_one, Real.rpow_add hB0, Real.rpow_add hB0, Real.rpow_one]
        have h9 : 156 * c₁ ≤ B ^ (n3 : ℝ) := by
          rw [Real.rpow_natCast]
          exact hn3.le.trans (pow_le_pow_left₀ zero_le_two hB n3)
        have h10 : τ ^ 2 = B ^ (aτ * 2) := by
          rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le]
          norm_num
        calc 156 * τ ^ 2 * U * c₁ = (156 * c₁) * (τ ^ 2 * U) := by ring
          _ ≤ B ^ (n3 : ℝ) * (B ^ (aτ * 2) * B) := by
            rw [h10]
            exact mul_le_mul h9 (mul_le_mul_of_nonneg_left hUB (by positivity)) (by positivity)
              (by positivity)
      have h11 : ∫⁻ x, ENNReal.ofReal (vecNormSq
          (fluxDefect U D₀ (E.field x z) (cellVolt (v x) z))) ∂E.law ≤
            ENNReal.ofReal (156 * τ ^ 2 * U * c₁) * ∫⁻ x, Ψ (x z) (cellVolt (v x) z) ∂E.law := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono_ae (hpt.mono fun x hx => hx z)
      rw [hshift] at h11
      refine h11.trans ((mul_le_mul' h8 hzero).trans_eq ?_)
      rw [← mul_assoc, mon_mul hB hr, zero_add]
    have hαsum : ∑ z ∈ Q', |α z| ≤ 3 ^ 3 * sd * (C₀ / r) := by
      have hfin : θ.support.Finite := by
        refine Q.finite_toSet.subset fun z hz => ?_
        by_contra h
        exact hz (hsupp z h)
      exact sum_abs_sub_tileMean_le hsd0 hfin Q' hθ.diff
    refine (lintegral_sum_smul_le Q' α (fun z x => fluxDefect U D₀ (E.field x z) (cellVolt (v x) z))
      hFsq fun z _ => hcell z).trans ?_
    have h1 : ENNReal.ofReal ((∑ z ∈ Q', |α z|) ^ 2) ≤ mon B r n2 (-1) := by
      refine ofReal_le_mon ?_
      have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hαsum 2
      have h3 : (sd : ℝ) ^ 2 ≤ 16 * r := by
        have h4 := pow_le_pow_left₀ (Nat.cast_nonneg mt) hmt2 4
        have h5 : (2 * r ^ (1 / 4 : ℝ)) ^ 4 = 16 * r := by
          rw [mul_pow, ← Real.rpow_natCast (r ^ (1 / 4 : ℝ)), ← Real.rpow_mul hr0.le]
          norm_num
        have h6 : (sd : ℝ) ^ 2 = (mt : ℝ) ^ 4 := by
          rw [hsd]
          push_cast
          ring
        rw [h6]
        exact h4.trans h5.le
      have h7 : (3 ^ 3 * sd * (C₀ / r)) ^ 2 ≤ 729 * 16 * C₀ ^ 2 * r⁻¹ := by
        have h8 : (3 ^ 3 * (sd : ℝ) * (C₀ / r)) ^ 2 = 729 * C₀ ^ 2 * (sd : ℝ) ^ 2 / r ^ 2 := by
          ring
        have h9 : 729 * 16 * C₀ ^ 2 * r⁻¹ = 729 * C₀ ^ 2 * (16 * r) / r ^ 2 := by
          field_simp
        rw [h8, h9]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity))
          (by positivity)
      rw [Real.rpow_neg_one, Real.rpow_natCast]
      exact h2.trans (h7.trans (mul_le_mul_of_nonneg_right
        (hn2.le.trans (pow_le_pow_left₀ zero_le_two hB n2)) (by positivity)))
    refine (mul_le_mon hB hr h1 le_rfl).trans (mul_le_mul_left (mon_mono hB hr ?_ ?_) _)
    · rw [haA]
    · norm_num
  -- the sum against the tile means
  have hH : ∫⁻ x, ENNReal.ofReal (vecNormSq
      (∑ y ∈ Q, θ y • avgFlux E U D₀ v (tile sd y) x)) ∂E.law ≤ mon B r aH (-(21 / 20)) * e := by
    refine (lintegral_sum_smul_le Q θ (fun y x => avgFlux E U D₀ v (tile sd y) x)
      (fun y => measurable_avgFlux hE D₀ hvm _) fun y _ => hG y).trans ?_
    have h1 : ENNReal.ofReal ((∑ y ∈ Q, |θ y|) ^ 2) ≤ mon B r n1 0 := by
      refine ofReal_le_mon_const hB ((pow_le_pow_left₀
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_ 2).trans hn1.le)
      exact (sum_abs_weight_le hC hr hθ.toIsBoundedWeight hm').1
    refine (mul_le_mon hB hr h1 le_rfl).trans_eq ?_
    rw [zero_add, haH]
  -- the splitting of `u'`
  have hsplit : ∀ x : Sample 3 S,
      ∑ z ∈ Q, θ z • fluxDefect U D₀ (E.field x z) (cellVolt (v x) z) =
        (∑ z ∈ Q', α z • fluxDefect U D₀ (E.field x z) (cellVolt (v x) z)) +
          ∑ y ∈ Q, θ y • avgFlux E U D₀ v (tile sd y) x := by
    intro x
    have h1 : ∑ y ∈ Q, θ y • avgFlux E U D₀ v (tile sd y) x =
        ∑ z ∈ Q', (((sd : ℝ) ^ 3)⁻¹ * ∑ y ∈ tile sd z, θ y) •
          fluxDefect U D₀ (E.field x z) (cellVolt (v x) z) := by
      rw [sum_tileMean_smul hsd0 θ Q hsupp]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [avgFlux, card_tile, Nat.cast_pow]
    rw [h1, ← Finset.sum_add_distrib, Finset.sum_subset hQQ fun z _ hz => by
      rw [hsupp z hz, zero_smul]]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← add_smul]
    exact congrArg (· • _) (sub_add_cancel _ _).symm
  have hW : ∫⁻ x, ENNReal.ofReal (vecNormSq
      (∑ z ∈ Q, θ z • fluxDefect U D₀ (E.field x z) (cellVolt (v x) z))) ∂E.law ≤
        mon B r aW (-(21 / 20)) * e := by
    have h1 : ∀ a b : Vec 3, ENNReal.ofReal (vecNormSq (a + b)) ≤
        2 * ENNReal.ofReal (vecNormSq a) + 2 * ENNReal.ofReal (vecNormSq b) := by
      intro a b
      have h2 : vecNormSq (a + b) ≤ 2 * vecNormSq a + 2 * vecNormSq b := by
        have h3 := vecNormSq_sub_le a (-b)
        rw [sub_neg_eq_add] at h3
        refine h3.trans_eq ?_
        simp [vecNormSq, vecDot]
      refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
      rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (vecNormSq_nonneg _))
        (mul_nonneg zero_le_two (vecNormSq_nonneg _)), ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    have hAm : Measurable fun x => ENNReal.ofReal (vecNormSq
        (∑ z ∈ Q', α z • fluxDefect U D₀ (E.field x z) (cellVolt (v x) z))) := by
      have h4 : ∀ i, Measurable fun x =>
          (∑ z ∈ Q', α z • fluxDefect U D₀ (E.field x z) (cellVolt (v x) z)) i := by
        intro i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.measurable_sum Q' fun z _ => (hFm v hvm z i).const_mul _
      exact (Finset.measurable_sum Finset.univ fun i _ => (h4 i).mul (h4 i)).ennreal_ofReal
    refine (lintegral_mono fun x => (congrArg (fun v => ENNReal.ofReal (vecNormSq v))
      (hsplit x)).le.trans (h1 _ _)).trans ?_
    rw [lintegral_add_left (hAm.const_mul _), lintegral_const_mul' _ _ (by finiteness),
      lintegral_const_mul' _ _ (by finiteness), ← mul_add]
    have h5 := add_le_mon hB hr hA hH (le_max_left aA aH) (le_max_right _ _) le_rfl le_rfl
    have h6 : (2 : ℝ≥0∞) ≤ mon B r 1 0 := by
      have := ofReal_le_mon_const (r := r) hB (x := 2) (k := 1) (by norm_num)
      simpa using this
    refine (mul_le_mon hB hr h6 h5).trans_eq ?_
    rw [haW, zero_add, add_comm (1 : ℝ)]
  -- the variance at finite time and the conclusion
  have hslope : E.slopeEnergy p t ≤ 3 * e := hu'.energy_le j
  obtain ⟨hYm, -, hvar⟩ := hv n S E K U hK hU hE D₀ p t r θ lo m' e
    (fun y => (vecNormSq_D_le hT.posDef hT.skew (by linarith) hTb y).2) hr hθ.toIsBoundedWeight
    hm'1 hm' hsupp hUt hrt htB hslope
  have hF := fun z i => mean_flux_zero hsc (by norm_num : 1 ≤ 3) hK hU hE hT hu'.isSolution hum z i
  have hXi : ∀ i : Fin 3, (fun x : Sample 3 S =>
      (∑ z ∈ Q, θ z • fluxDefect U D₀ (E.field x z) (cellVolt (u' x) z)) i) =
        fun x => ∑ z ∈ Q, θ z * fluxDefect U D₀ (E.field x z) (cellVolt (u' x) z) i := by
    intro i
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hX : ∀ i : Fin 3, Integrable (fun x : Sample 3 S =>
      (∑ z ∈ Q, θ z • fluxDefect U D₀ (E.field x z) (cellVolt (u' x) z)) i) E.law := by
    intro i
    rw [hXi]
    exact integrable_finsetSum _ fun z _ => (hF z i).1.const_mul _
  have hX0 : ∀ i : Fin 3, ∫ x,
      (∑ z ∈ Q, θ z • fluxDefect U D₀ (E.field x z) (cellVolt (u' x) z)) i ∂E.law = 0 := by
    intro i
    rw [hXi, integral_finsetSum _ fun z _ => (hF z i).1.const_mul _]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [integral_const_mul, (hF z i).2, mul_zero]
  have hWm : ∀ i : Fin 3, AEMeasurable (fun x =>
      (∑ z ∈ Q, θ z • fluxDefect U D₀ (E.field x z) (cellVolt (v x) z)) i) E.law := by
    intro i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (Finset.measurable_sum Q fun z _ => (hFm v hvm z i).const_mul _).aemeasurable
  have hXYW : ∀ x : Sample 3 S,
      ∑ z ∈ Q, θ z • fluxDefect U D₀ (E.field x z) (cellVolt (u' x) z) =
        (∑ z ∈ Q, θ z • fluxDefect U D₀ (E.field x z) (cellVolt (E.volt p t x) z)) +
          ∑ z ∈ Q, θ z • fluxDefect U D₀ (E.field x z) (cellVolt (v x) z) := by
    intro x
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← smul_add, ← fluxDefect_add]
    refine congrArg (fun f => θ z • fluxDefect U D₀ (E.field x z) f) (funext fun a => ?_)
    simp only [hvdef, cellVolt, Pi.add_apply, add_sub_cancel]
  refine (lintegral_vecNormSq_split _ _ _ hXYW hX hX0 hYm hWm).trans ?_
  have h2 : (2 : ℝ≥0∞) ≤ mon B r 1 0 := by
    have := ofReal_le_mon_const (r := r) hB (x := 2) (k := 1) (by norm_num)
    simpa using this
  have h3 := mul_le_mon hB hr h2 hvar
  have h4 := mul_le_mon hB hr h2 hW
  rw [add_comm (1 : ℝ), zero_add] at h3 h4
  refine (add_le_mon hB hr h3 h4 (le_max_left (av + 1) (aW + 1)) (le_max_right _ _) le_rfl
    le_rfl).trans_eq ?_
  rfl

end HDHC
