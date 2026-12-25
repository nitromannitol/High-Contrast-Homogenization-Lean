module

public import HDHC.Statements.Walk.AffineEnvironment
public import HDHC.Proofs.ThreeStart.StrictGain.BadSet
public import HDHC.Proofs.ThreeStart.StrictGain.GoodSet

/-!
# The average of the flux defect of `u - u_T` over one tile

Step 6 of the proof of `StrictGain.Stmt`: the two parts, on and off the good event, together.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.StrictGain

variable {n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv 3 n S} {s : WalkConst} {K U : ℝ}

/-- The higher moment of the energy of the solution, also when the mean energy vanishes. -/
theorem lq_energy_le {u : Sample 3 S → Contact 3 n → ℝ} (hm : Measurable fun x =>
      ENNReal.ofReal (cellE (E.field x) 0 (u x))) (hfin : E.meanEnergy u < ∞) {q C : ℝ}
    (hq : 1 ≤ q) {M : ℝ≥0∞} (hM : ENNReal.ofReal C ^ (1 / q) ≤ M)
    (h : E.meanEnergy u ≠ 0 → ∫⁻ x, (ENNReal.ofReal (cellE (E.field x) 0 (u x)) /
      E.meanEnergy u) ^ q ∂E.law ≤ ENNReal.ofReal C) :
    lqNorm q (fun x => ENNReal.ofReal (cellE (E.field x) 0 (u x))) E.law ≤
      M * E.meanEnergy u := by
  have hq0 : 0 < q := by linarith
  set e := E.meanEnergy u with he
  set f : Sample 3 S → ℝ≥0∞ := fun x => ENNReal.ofReal (cellE (E.field x) 0 (u x)) with hf
  have hint : ∫⁻ x, f x ∂E.law = e := rfl
  have h1 : ∫⁻ x, f x ^ q ∂E.law ≤ ENNReal.ofReal C * e ^ q := by
    by_cases h0 : e = 0
    · have h2 : f =ᵐ[E.law] 0 := (lintegral_eq_zero_iff hm).1 (hint.trans h0)
      have h3 : ∫⁻ x, f x ^ q ∂E.law = 0 := by
        rw [lintegral_congr_ae (h2.mono fun x hx => by
          rw [hx, Pi.zero_apply, ENNReal.zero_rpow_of_pos hq0]), lintegral_zero]
      rw [h3]
      exact zero_le
    have h4 : e ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq0.le hfin.ne
    have h5 : ∀ x, f x ^ q = (f x / e) ^ q * e ^ q := by
      intro x
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.div_mul_cancel h0 hfin.ne]
    simp only [h5]
    rw [lintegral_mul_const' _ _ h4]
    exact mul_le_mul_left (h h0) _
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  exact mul_le_mul_left hM _

/-- Step 1 in an environment: `|F_C(v)|² ≤ 156 τ² U c₁ H_C^{c₁} E_C(v)`, `c₁ = max(c, 1)`. -/
theorem flux_weight_ae (hE : E.IsEnvironment s K U) (hU : 0 ≤ U) {T Km : Mat 3} (hT : T.PosDef)
    (hKm : Kmᵀ = -Km) {τ : ℝ} (hτ : 1 ≤ τ)
    (hTb : ∀ b : Vec 3, b ⬝ᵥ T *ᵥ b ≤ τ * vecNormSq b ∧ vecNormSq (Km *ᵥ b) ≤ τ ^ 2 * vecNormSq b)
    (v : Sample 3 S → Contact 3 n → ℝ) :
    ∀ᵐ x ∂E.law, ∀ z, ENNReal.ofReal (vecNormSq
      (fluxDefect U (T + Km) (E.field x z) (cellVolt (v x) z))) ≤
        ENNReal.ofReal (156 * τ ^ 2 * U * max s.c 1) *
          (ENNReal.ofReal (E.weights x z) ^ max s.c 1 *
            ENNReal.ofReal (cellE (E.field x) z (v x))) := by
  set c₁ : ℝ := max s.c 1 with hc₁
  have hc₁1 : 1 ≤ c₁ := le_max_right _ _
  have hsc : s.c ≤ c₁ := le_max_left _ _
  filter_upwards [hE.isNetworkField] with x hnf z
  have hreg := hnf.regular z
  have hH := hnf.one_le_H z
  have hD : ∀ y, vecNormSq ((T + Km) *ᵥ y) ≤ 4 * τ ^ 2 * vecNormSq y := fun y =>
    (vecNormSq_D_le hT hKm (by linarith) hTb y).1
  have hM' : s.c * E.weights x z ^ s.c ≤ c₁ * E.weights x z ^ c₁ := by
    rcases le_or_gt 0 s.c with h6 | h6
    · exact mul_rpow_mono h6 hsc hH
    · exact (mul_neg_of_neg_of_pos h6 (Real.rpow_pos_of_pos (by linarith) _)).le.trans
        (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
  have hM0 : 0 ≤ c₁ * E.weights x z ^ c₁ :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  have h1 := fluxDefect_sq_le hU hτ hreg.isNetwork hreg.isIrreducible hreg.bounds
    (T + Km) hD hM' hM0 (cellVolt (v x) z)
  have h2 : 0 ≤ 156 * τ ^ 2 * U * c₁ :=
    mul_nonneg (mul_nonneg (by positivity) hU) (by linarith)
  have h3 : vecNormSq (fluxDefect U (T + Km) (E.field x z) (cellVolt (v x) z)) ≤
      156 * τ ^ 2 * U * c₁ * (E.weights x z ^ c₁ * cellE (E.field x) z (v x)) :=
    h1.trans (le_of_eq (by rw [cellE]; ring))
  refine (ENNReal.ofReal_le_ofReal h3).trans_eq ?_
  rw [ENNReal.ofReal_mul h2, ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _),
    ENNReal.ofReal_rpow_of_pos (by linarith)]

/-- Step 6: `𝔼 |⨍_Q F(u - u_T)|² ≤ (2KU)^a r^{-21/20} 𝒟(u)` for every tile `Q`. -/
theorem tile_bound (hfr : FluxResponse.Stmt) (hlm : LossMoments.Stmt)
    (hres : AffineResolvent.Stmt) (hgn : GlobalNetwork.Stmt) (henv : AffineEnvironment.Stmt)
    (s : WalkConst) {aT aD aτ ap cg δ₁ c₄ cq : ℝ} {q : ℕ} (haτ : 0 ≤ aτ) (hδ : 0 < δ₁)
    (hδ1 : δ₁ ≤ 1) (hq : 208 / δ₁ ≤ q) : ∃ a : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv 3 n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ (T Km : Mat 3), T.PosDef → Kmᵀ = -Km →
      (∀ b : Vec 3, b ⬝ᵥ T *ᵥ b ≤ (2 * K * U) ^ aτ * vecNormSq b ∧
        vecNormSq (Km *ᵥ b) ≤ ((2 * K * U) ^ aτ) ^ 2 * vecNormSq b) →
      ∀ (p : Vec 3) (u : Sample 3 S → Contact 3 n → ℝ), (∀ y, Measurable fun x => u x y) →
      HasStationaryDiff E.law u →
      (∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (u x) y = 0) →
      E.meanEnergy u < ∞ →
      (E.meanEnergy u ≠ 0 → ∫⁻ x, (ENNReal.ofReal (cellE (E.field x) 0 (u x)) /
        E.meanEnergy u) ^ (1 + δ₁) ∂E.law ≤ ENNReal.ofReal ((2 * K * U) ^ c₄)) →
      ∀ (T₀ r : ℝ) (j m : ℕ) (z₀ : Fin 3 → ℤ), 1 ≤ r →
      r ^ (1 / 4 : ℝ) ≤ m → (m : ℝ) ≤ 2 * r ^ (1 / 4 : ℝ) →
      r ^ (9 / 5 : ℝ) ≤ dyadicTime T₀ j →
      dyadicTime T₀ j ≤ (2 * K * U) ^ aT * r ^ (9 / 5 : ℝ) →
      E.corrLevel p T₀ j ≤ mon (2 * K * U) r aD (-(108 / 125)) * E.meanEnergy u →
      E.meanEnergy (fun x y => u x y - E.volt p (dyadicTime T₀ j) x y) ≤
        mon (2 * K * U) r aD (-(108 / 125)) * E.meanEnergy u →
      ENNReal.ofReal (vecNormSq p) ≤ mon (2 * K * U) r ap 0 * E.meanEnergy u →
      E.law {x | ¬ IsGoodCube U ((2 * K * U) ^ cg * (m : ℝ) ^ (-(4 / 5) : ℝ)) (E.field x) T Km
          (cubeCells z₀ (m ^ 2))} ≤
        ENNReal.ofReal ((2 * K) ^ cq * U ^ q * (m : ℝ) ^ (-(7 * q / 10) : ℝ)) →
      ∫⁻ x, ENNReal.ofReal (vecNormSq (avgFlux E U (T + Km)
          (fun x y => u x y - E.volt p (dyadicTime T₀ j) x y) (cubeCells z₀ (m ^ 2)) x))
        ∂E.law ≤ mon (2 * K * U) r a (-(21 / 20)) * E.meanEnergy u := by
  obtain ⟨ag, hg⟩ := good_part hfr hlm hres hgn s (aT := aD) (aτ := aτ) (ap := ap) (cg := cg) haτ
  obtain ⟨ce, cqe, he⟩ := henv 3 s (by norm_num)
  set c₁ : ℝ := max s.c 1 with hc₁
  have hc₁1 : 1 ≤ c₁ := le_max_right _ _
  have hsc : s.c ≤ c₁ := le_max_left _ _
  set p₀ : ℝ := 1 + δ₁ / 2 with hp₀
  set r₁ : ℝ := p₀ * (1 + δ₁) / (δ₁ / 2) with hr₁
  obtain ⟨nC, hnC⟩ := pow_unbounded_of_one_lt (156 * c₁) one_lt_two
  set aE : ℝ := max |c₄| (|cqe (1 + δ₁)| + aT * 2 + ap) with haE
  set aL : ℝ := nC + (aτ * 2 + 1) + (2 + aE + |s.cH (c₁ * r₁)|) with haL
  set aB : ℝ := aL + (|cq| + q) with haB
  refine ⟨max aB ag + 1, ?_⟩
  intro n S _ _ E K U hK hU hE hm T Km hT hKm hTb p u hum hud hop hfin hhigh T₀ r j m z₀ hr hm1
    hm2 hrt htu hcorr hdec hp hbad
  set t := dyadicTime T₀ j with ht
  set B : ℝ := 2 * K * U with hBdef
  have hU0 : 0 < U := by linarith
  have hB : 2 ≤ B := by
    have := mul_le_mul hK hU zero_le_one (by linarith)
    rw [hBdef]
    linarith
  have hB0 : 0 < B := by linarith
  have hUB : U ≤ B := le_mul_of_one_le_left hU0.le (by linarith)
  have hKB : 2 * K ≤ B := le_mul_of_one_le_right (by linarith) hU
  have hr0 : 0 < r := by linarith
  have ht1 : 1 ≤ t := le_trans (Real.one_le_rpow hr (by norm_num)) hrt
  have ht0 : 0 < t := by linarith
  have hm0 : (0 : ℝ) < m := (Real.rpow_pos_of_pos hr0 _).trans_le hm1
  have hm0' : 0 < m := by exact_mod_cast hm0
  set Q := cubeCells z₀ (m ^ 2) with hQdef
  have hQ : Q.Nonempty := by
    rw [← Finset.card_pos, hQdef, card_cubeCells]
    positivity
  obtain ⟨hcm, hcs, -, -, -, -, -, -, hmom⟩ := he n S E K U hK hU hE p t ht1
  set v : Sample 3 S → Contact 3 n → ℝ := fun x y => u x y - E.volt p t x y with hv
  have hvolt : ∀ y, Measurable fun x => E.volt p t x y := by
    intro y
    have h1 : (fun x => E.volt p t x y) = fun x => E.corr p t x y + vecDot p y.point := by
      funext x
      simp [WalkEnv.corr]
    rw [h1]
    exact (hcm y).add_const _
  have hvm : ∀ y, Measurable fun x => v x y := fun y => (hum y).sub (hvolt y)
  have hvd : HasStationaryDiff E.law v := by
    intro a
    filter_upwards [hud a, hcs a] with x h1 h2 y y'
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
    simp only [hv]
    linarith [h6 y, h6 y']
  -- the bad event
  set bad : Set (Sample 3 S) := {x | ¬ IsGoodCube U (B ^ cg * (m : ℝ) ^ (-(4 / 5) : ℝ))
    (E.field x) T Km Q} with hbaddef
  set N := toMeasurable E.law bad with hNdef
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hgood : ∀ x ∉ N, IsGoodCube U (B ^ cg * (m : ℝ) ^ (-(4 / 5) : ℝ)) (E.field x) T Km Q := by
    intro x hx
    by_contra h
    exact hx (subset_toMeasurable _ _ h)
  have hG := hg n S E K U hK hU hE hm T Km hT hKm hTb p u hum hud hop T₀ r j m z₀
    (E.meanEnergy u) hr hm1 hm2 hrt hcm hcs hcorr hdec hp N hN hgood
  set X : Sample 3 S → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (vecNormSq (avgFlux E U (T + Km) v Q x)) with hX
  have hXm : Measurable X := measurable_avgFlux hE _ hvm Q
  -- the moments of the energies
  have henergy : ∀ {w : Sample 3 S → Contact 3 n → ℝ}, (∀ y, Measurable fun x => w x y) →
      Measurable fun x => ENNReal.ofReal (cellE (E.field x) 0 (w x)) := by
    intro w hw
    have h3 := ((measurable_energy_map hE).comp (measurable_cellPair hw 0)).ennreal_ofReal
    exact h3
  set M : ℝ≥0∞ := mon B r aE (18 / 5) * E.meanEnergy u with hM
  have hq1 : (1 : ℝ) ≤ 1 + δ₁ := by linarith
  have hMu : lqNorm (1 + δ₁) (fun x => ENNReal.ofReal (cellE (E.field x) 0 (u x))) E.law ≤ M := by
    refine lq_energy_le (henergy hum) hfin hq1 ?_ hhigh
    have h1 : ENNReal.ofReal (B ^ c₄) ≤ mon B r |c₄| 0 := by
      refine ofReal_le_mon ?_
      rw [Real.rpow_zero, mul_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self _)
    have h2 : 1 ≤ mon B r |c₄| 0 := by
      rw [mon, Real.rpow_zero, mul_one]
      exact ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by linarith) (abs_nonneg _))
    refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans ?_
    refine ((ENNReal.rpow_le_rpow_of_exponent_le h2
      ((div_le_one (by linarith)).2 hq1)).trans_eq (ENNReal.rpow_one _)).trans ?_
    exact mon_mono hB hr (le_max_left _ _) (by norm_num)
  have hMT : lqNorm (1 + δ₁)
      (fun x => ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t x))) E.law ≤ M := by
    have h1 := le_trans le_self_add (hmom (1 + δ₁) hq1)
    refine h1.trans ?_
    have h2 : ENNReal.ofReal ((2 * K) ^ cqe (1 + δ₁) * t ^ 2) ≤
        mon B r (|cqe (1 + δ₁)| + aT * 2) (18 / 5) := by
      refine ofReal_le_mon ?_
      have h3 : t ^ 2 ≤ B ^ (aT * 2) * r ^ (18 / 5 : ℝ) := by
        refine (pow_le_pow_left₀ ht0.le htu 2).trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast (B ^ aT), ← Real.rpow_natCast (r ^ (9 / 5 : ℝ)),
          ← Real.rpow_mul hB0.le, ← Real.rpow_mul hr0.le]
        norm_num
      rw [Real.rpow_add hB0, mul_assoc]
      exact mul_le_mul (rpow_le_base_rpow (by linarith) hKB) h3 (sq_nonneg _) (by positivity)
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _))]
    refine (mul_le_mon hB hr h2 hp).trans (mul_le_mul_left (mon_mono hB hr ?_ ?_) _)
    · exact le_max_right _ _
    · norm_num
  -- the norm of the average
  have hp0 : 0 < p₀ := by rw [hp₀]; linarith
  have hp1 : 1 < p₀ := by rw [hp₀]; linarith
  have hr1 : 1 ≤ r₁ := by
    rw [hr₁, le_div_iff₀ (by linarith)]
    have := one_le_mul_of_one_le_of_one_le hp1.le hq1
    linarith
  have hpqr : 1 / p₀ = 1 / (1 + δ₁) + 1 / r₁ := by
    have h1 : (1 + δ₁) ≠ 0 := by linarith
    have h2 : δ₁ ≠ 0 := hδ.ne'
    have h3 : (1 + δ₁ / 2) ≠ 0 := by linarith
    rw [hr₁, hp₀]
    field_simp
    ring
  have hVle : ∀ᵐ x ∂E.law, ENNReal.ofReal (cellE (E.field x) 0 (v x)) ≤
      2 * ENNReal.ofReal (cellE (E.field x) 0 (u x)) +
        2 * ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t x)) := by
    filter_upwards [hE.isNetworkField] with x hnf
    have hn := (hnf.regular 0).isNetwork
    have h1 : cellE (E.field x) 0 (v x) ≤ 2 * cellE (E.field x) 0 (u x) +
        2 * cellE (E.field x) 0 (E.volt p t x) := by
      have h2 := energy_add_le hn (cellVolt (u x) 0) (-cellVolt (E.volt p t x) 0)
      have h3 : energy (E.field x 0) (-cellVolt (E.volt p t x) 0) =
          energy (E.field x 0) (cellVolt (E.volt p t x) 0) := by
        rw [hn.energy_eq, hn.energy_eq]
        simp only [Pi.neg_apply, neg_sub_neg, norm_sub_rev]
      rw [h3, ← sub_eq_add_neg] at h2
      exact h2
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    have h4 : ∀ w : Contact 3 n → ℝ, 0 ≤ cellE (E.field x) 0 w := fun w => hn.energy_nonneg _
    rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (h4 _)) (mul_nonneg zero_le_two (h4 _)),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hW := weight_energy_lq_le (r := r) hE hum hvolt hc₁1 hp0 (by rw [hp₀]; linarith) hq1 hr1 hpqr
    (by linarith) hB hKB hvm hVle hMu hMT
  set τ : ℝ := B ^ aτ with hτ
  have hτ1 : 1 ≤ τ := Real.one_le_rpow (by linarith) haτ
  set C : ℝ≥0∞ := ENNReal.ofReal (156 * τ ^ 2 * U * c₁) with hC
  have hpt : ∀ᵐ x ∂E.law, ∀ z, ENNReal.ofReal (vecNormSq
      (fluxDefect U (T + Km) (E.field x z) (cellVolt (v x) z))) ≤
        C * (ENNReal.ofReal (E.weights x z) ^ c₁ *
          ENNReal.ofReal (cellE (E.field x) z (v x))) :=
    flux_weight_ae hE hU0.le hT hKm hτ1 hTb v
  have hXlq : lqNorm p₀ X E.law ≤ mon B r aL (18 / 5) * E.meanEnergy u := by
    have h1 := avgFlux_lq_le hE (T + Km) hvm hvd (c₁ := c₁) (p₀ := p₀) hp1.le Q hQ
      (C := C) ENNReal.ofReal_ne_top hpt
    refine h1.trans ((mul_le_mul_right hW _).trans ?_)
    have h2 : C ≤ mon B r (nC + (aτ * 2 + 1)) 0 := by
      refine ofReal_le_mon ?_
      rw [Real.rpow_zero, mul_one, Real.rpow_add hB0, Real.rpow_add hB0, Real.rpow_one]
      have h3 : 156 * c₁ ≤ B ^ (nC : ℝ) := by
        rw [Real.rpow_natCast]
        exact hnC.le.trans (pow_le_pow_left₀ zero_le_two hB nC)
      have h4 : τ ^ 2 = B ^ (aτ * 2) := by
        rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le]
        norm_num
      calc 156 * τ ^ 2 * U * c₁ = (156 * c₁) * (τ ^ 2 * U) := by ring
        _ ≤ B ^ (nC : ℝ) * (B ^ (aτ * 2) * B) := by
          rw [h4]
          exact mul_le_mul h3 (mul_le_mul_of_nonneg_left hUB (by positivity)) (by positivity)
            (by positivity)
    have h5 : (4 : ℝ≥0∞) ≤ mon B r 2 0 := by
      have := ofReal_le_mon_const (r := r) hB (x := 4) (k := 2) (by norm_num)
      simpa using this
    have h6 : 4 * M * mon B r |s.cH (c₁ * r₁)| 0 ≤
        mon B r (2 + aE + |s.cH (c₁ * r₁)|) (18 / 5) * E.meanEnergy u := by
      rw [hM, ← mul_assoc, mul_right_comm]
      refine mul_le_mul_left ?_ _
      refine (mul_le_mon' hB hr (mul_le_mon' hB hr h5 le_rfl) le_rfl).trans_eq ?_
      norm_num
    refine (mul_le_mon hB hr h2 h6).trans_eq ?_
    rw [haL, zero_add]
  -- the probability of the bad event
  have hlaw : E.law N ^ (1 - 1 / p₀) ≤ mon B r (|cq| + q) (-6) := by
    set θ : ℝ := 1 - 1 / p₀ with hθ
    have hθ0 : 0 ≤ θ := by
      have := (div_le_one hp0).2 hp1.le
      linarith
    have hθ1 : θ ≤ 1 := by
      have : 0 ≤ 1 / p₀ := by positivity
      linarith
    have hθδ : δ₁ / 3 ≤ θ := by
      have h1 : θ = δ₁ / (2 + δ₁) := by
        have h2 : (1 + δ₁ / 2) ≠ 0 := by linarith
        have h3 : (2 + δ₁) ≠ 0 := by linarith
        rw [hθ, hp₀]
        field_simp
        ring
      rw [h1]
      exact div_le_div_of_nonneg_left hδ.le (by linarith) (by linarith)
    have h1 : E.law N ≤ mon B r (|cq| + q) (-(7 * q / 40)) := by
      rw [hNdef, measure_toMeasurable]
      refine hbad.trans (ofReal_le_mon ?_)
      have h2 : (m : ℝ) ^ (-(7 * q / 10) : ℝ) ≤ r ^ (-(7 * q / 40) : ℝ) := by
        have h3 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr0 _) hm1
          (show (-(7 * q / 10) : ℝ) ≤ 0 by
            have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
            linarith)
        rw [← Real.rpow_mul hr0.le] at h3
        exact h3.trans_eq (by ring_nf)
      rw [Real.rpow_add hB0, Real.rpow_natCast]
      exact mul_le_mul (mul_le_mul (rpow_le_base_rpow (by linarith) hKB)
        (pow_le_pow_left₀ hU0.le hUB q) (by positivity) (by positivity)) h2 (by positivity)
        (by positivity)
    refine (ENNReal.rpow_le_rpow h1 hθ0).trans ?_
    rw [mon_rpow hB hr hθ0]
    refine mon_mono hB hr (mul_le_of_le_one_right (by positivity) hθ1) ?_
    have h4 : 208 ≤ (q : ℝ) * δ₁ := (div_le_iff₀ hδ).1 hq
    have h5 := mul_le_mul_of_nonneg_left hθδ (Nat.cast_nonneg (α := ℝ) q)
    nlinarith
  have hbadint : ∫⁻ x in N, X x ∂E.law ≤ mon B r aB (-(21 / 20)) * E.meanEnergy u := by
    refine (setLIntegral_le_lq hXm hN hp1).trans ((mul_le_mul' hXlq hlaw).trans ?_)
    rw [mul_right_comm, mon_mul hB hr, haB]
    exact mul_le_mul_left (mon_mono hB hr le_rfl (by norm_num)) _
  rw [← lintegral_add_compl X hN]
  exact add_le_mon hB hr hbadint hG (le_max_left _ _) (le_max_right _ _) le_rfl le_rfl

end HDHC.StrictGain
