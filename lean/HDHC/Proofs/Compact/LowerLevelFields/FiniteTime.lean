module

public import HDHC.Proofs.Compact.LowerLevelFields.Cost
public import HDHC.Statements.Compact.EllipsoidStartSet
public import HDHC.Statements.Walk.FluxVariance

/-!
# The variance of a flux observation at a finite time

`LowerLevelFields`, first part: the loss profile of the total cost, the start set of the ellipsoid
(C17b) and `FluxVariance` (6.6).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.CompactK12

variable {d n : ℕ}

theorem vecNormSq_mulVec_le (M : Mat d) (v : Vec d) :
    vecNormSq (M *ᵥ v) ≤ opNorm M ^ 2 * vecNormSq v := by
  have h := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 v)
  rw [Matrix.toEuclideanCLM_toLp] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rwa [mul_pow, norm_toLp_sq, norm_toLp_sq] at h2

theorem volt_zero_slope {S : Type*} [MeasurableSpace S] (E : WalkEnv d n S) (t : ℝ)
    (x : Sample d S) : E.volt 0 t x = 0 := by
  funext y
  simp [WalkEnv.volt, KilledWalk.resolvent, KilledWalk.expect, vecDot]

theorem fluxValue_zero (U : ℝ) (A : (Fin d → ℤ) → CellMap d n) (a c : (Fin d → ℤ) → Vec d) :
    Observation.fluxValue U A a c 0 = 0 := by
  have h : ∀ z, cellVolt (0 : Contact d n → ℝ) z = 0 := fun z => rfl
  simp only [Observation.fluxValue, h, mulVec_zero, zero_dotProduct, dotProduct_zero, mul_zero,
    add_zero, tsum_zero]

theorem abs_entry_le_of_norm {A : Mat d} {Q : ℝ} (hQ : 0 ≤ Q)
    (h : ∀ a, vecNormSq (A *ᵥ a) ≤ Q ^ 2 * vecNormSq a) (i j : Fin d) : |A i j| ≤ Q := by
  refine abs_le_of_sq_le_sq ?_ hQ
  have h1 := h (Pi.single j 1)
  have e : vecNormSq (Pi.single j 1 : Vec d) = 1 := by
    simp [vecNormSq, vecDot, Pi.single_apply]
  rw [e, mul_one] at h1
  refine le_trans ?_ h1
  have h2 := Finset.single_le_sum
    (f := fun i => (A *ᵥ Pi.single j 1) i * (A *ᵥ Pi.single j 1) i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  simp only [mulVec_single_one, col_apply] at h2
  rw [sq]
  exact h2.trans_eq (by simp only [vecNormSq, vecDot, mulVec_single_one, col_apply])

/-- A point of the ellipsoid of the data, `r A_Z B`, lies in `κ A_U B`. -/
theorem intVec_mem_smaller_ellipsoid {χ : Vec d → ℝ} (hχ : tsupport χ ⊆ ellipsoid 0 1)
    {L FA WA : Mat d} (hL : L.PosDef) (hFA : FA.PosDef) {r κ P : ℝ} (hLW : L = r • WA)
    (hr : 0 < r) (hκ : 0 < κ) (hop : opNorm (FA⁻¹ * WA) ≤ P) (hrκ : r * P ≤ κ)
    {y : Vec d} (z : Fin d → ℤ) (hz : sampleWeight χ L y z ≠ 0) :
    intVec z ∈ ellipsoid y (κ • FA) := by
  have hT : intVec z ∈ tsupport (weightFn χ L y) :=
    subset_tsupport _ (by rwa [Function.mem_support, weightFn_intVec])
  obtain ⟨v, hv, he⟩ := tsupport_weightFn_subset hχ hL y hT
  have hP : 0 ≤ P := (norm_nonneg _).trans hop
  set w : Vec d := (r / κ) • ((FA⁻¹ * WA) *ᵥ v) with hw
  have hwv : vecNormSq w < 1 := by
    have h1 : vecNormSq w = (r / κ) ^ 2 * vecNormSq ((FA⁻¹ * WA) *ᵥ v) := by
      rw [hw]
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 := vecNormSq_mulVec_le (FA⁻¹ * WA) v
    have h3 : opNorm (FA⁻¹ * WA) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
    have h4 : vecNormSq w ≤ (r * P / κ) ^ 2 * vecNormSq v := by
      rw [h1]
      refine (mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_right h3 (vecNormSq_nonneg _)))
        (sq_nonneg _)).trans_eq ?_
      ring
    have h5 : (r * P / κ) ^ 2 ≤ 1 :=
      pow_le_one₀ (div_nonneg (mul_nonneg hr.le hP) hκ.le) ((div_le_one hκ).2 hrκ)
    exact (h4.trans (mul_le_of_le_one_left (vecNormSq_nonneg _) h5)).trans_lt hv
  refine ⟨w, hwv, ?_⟩
  have e : (κ • FA) *ᵥ w = L *ᵥ v := by
    rw [hw, smul_mulVec, mulVec_smul, smul_smul, mul_div_cancel₀ _ hκ.ne', mulVec_mulVec,
      ← Matrix.mul_assoc, mul_nonsing_inv _ hFA.det_pos.ne'.isUnit, Matrix.one_mul, hLW,
      smul_mulVec]
  rw [e]
  exact he

/-- A loss in the time `t ≤ (2KU)^M` is a loss in the level. -/
theorem lossFactor_time_le {K U t cc M δ : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (ht : 1 ≤ t)
    (htM : t ≤ (2 * K * U) ^ M) (hM : 0 ≤ M) (hδ : 0 < δ) :
    lossFactor K t cc (δ / (M + 1)) ≤ lossFactor K U (|cc| + δ) δ := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have ht0 : 0 < t := by linarith
  have hM1 : 0 < M + 1 := by linarith
  have hδ' : 0 < δ / (M + 1) := div_pos hδ hM1
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : t ^ (δ / (M + 1)) ≤ (2 * K) ^ δ * U ^ δ := by
    have h2KU : 1 ≤ 2 * K * U := one_le_mul_of_one_le_of_one_le h2K hU
    refine (Real.rpow_le_rpow ht0.le htM hδ'.le).trans ?_
    rw [← Real.rpow_mul (zero_le_one.trans h2KU), ← Real.mul_rpow h2K0.le hU0.le]
    refine Real.rpow_le_rpow_of_exponent_le h2KU ?_
    rw [mul_div_assoc', div_le_iff₀ hM1, mul_comm M]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
  rw [Real.rpow_add h2K0, mul_assoc]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K (le_abs_self _)) h1
    (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg h2K0.le _)

/-- `t V⁻¹ √D (U e)^(1/2) = (√U t / V) (e D)^(1/2)`. -/
theorem ofReal_mul_rpow_half {U t V D : ℝ} (e : ℝ≥0∞) (hU : 0 < U) (ht : 0 ≤ t) (hV : 0 < V)
    (hD : 0 ≤ D) :
    ENNReal.ofReal (t * V⁻¹ * √D) * (ENNReal.ofReal U * e) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (√U * t / V) * (e * ENNReal.ofReal D) ^ (1 / 2 : ℝ) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have e2 : (ENNReal.ofReal U) ^ (1 / 2 : ℝ) = ENNReal.ofReal √U := by
    rw [ENNReal.ofReal_rpow_of_nonneg hU.le hhalf, ← Real.sqrt_eq_rpow]
  have e3 : (ENNReal.ofReal D) ^ (1 / 2 : ℝ) = ENNReal.ofReal √D := by
    rw [ENNReal.ofReal_rpow_of_nonneg hD hhalf, ← Real.sqrt_eq_rpow]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf, ENNReal.mul_rpow_of_nonneg _ _ hhalf, e2, e3]
  have e4 : ENNReal.ofReal (t * V⁻¹ * √D) * ENNReal.ofReal √U =
      ENNReal.ofReal (√U * t / V) * ENNReal.ofReal √D := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg ht (inv_nonneg.2 hV.le))
      (Real.sqrt_nonneg _)), ← ENNReal.ofReal_mul (div_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) ht) hV.le)]
    congr 1
    ring
  rw [← mul_assoc, e4]
  ring

/-- **The first part of C18.2**: the variance of the observation `ψ b₁` at a late time `t`. -/
theorem exists_finiteTime (hlow : LowerLevelLoads.Stmt) (hstart : EllipsoidStartSet.Stmt)
    (hflux : FluxVariance.Stmt) (hdec : LevelDecay.Stmt) (d : ℕ) (𝔟 : CompactBase)
    (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ) (hd : 3 ≤ d) (h𝔟 : 2000 ≤ 𝔟.compare)
    (hE₀ : IsThreshold d 𝔟 E₀) (hs : IsShape β e) (hm : 2 ≤ m₀)
    (hC : CompactBound d 𝔟 E₀ β e m₀) (c E : ℝ) (hc : 1 ≤ c) (hE : E₀ e c ≤ E)
    (s : WalkConst) (N : ℕ) (A M δ : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → ∀ (F W : Level d n S), IsLevel V c W →
      ∀ (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ), IsMassLevel 𝔟 s K c V F m κ₀ →
      IsChainBelow V 𝔟.compare c N F W →
      ∀ (r : ℝ) (χ : Vec d → ℝ) (y : Vec d), W.radius β e E K ≤ r → r ≤ (2 * K * F.U) ^ M →
        IsKernel (m₀ + d + 2) χ →
      ∀ (side : Bool) (b₁ : BlockVec d), W.form (b₁.1, sideSign side • b₁.2) ≤ 1 →
      ∀ (p : Vec d) (u : Sample d S → Contact d n → ℝ),
        (F.sideEnv V m κ₀ side).IsSolution F.U p u →
      ∀ t : ℝ, F.U ≤ t → t ≤ (2 * K * F.U) ^ M →
        (2 * K) ^ (-A) * (F.U * max (F.radius β e E K) r ^ 2) ≤ t →
        evariance ((F.sideEnv V m κ₀ side).observe F.U p t
            (testFlux (sampleWeight χ (r • W.A) y) b₁)) V.law ≤
          lossFactor K F.U C δ * ENNReal.ofReal (√F.U * t / (r • W.A).det) *
            ((F.sideEnv V m κ₀ side).slopeEnergy p t *
              (F.sideEnv V m κ₀ side).meanEnergy u) ^ (1 / 2 : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨C₂, hC₂, htwo⟩ := hE₀.two_levels e c N hs.quarter_le hs.le_half hc
  obtain ⟨Cb, hCb, hbounds⟩ := exists_level_bounds hdec d 𝔟 c hd hc
  obtain ⟨prof, hprof⟩ :=
    exists_totalCost_profile hlow hdec d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hs hm hC c E hc hE s N A hA
  set b₀ : ℝ := Cb + A + (2 * d + 3) with hb₀
  set b : ℝ := b₀ + A + C₂ + 1 with hb
  have h23 : (1 : ℝ) ≤ 2 * d + 3 := by linarith
  have hb₀0 : 0 ≤ b₀ := by rw [hb₀]; linarith
  have hb0 : 0 ≤ b := by rw [hb]; linarith
  obtain ⟨b', prof', hbb', hpp', hHS⟩ :=
    hstart d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hs hm hC c E hc hE s A b prof hA hb0
  set δ' : ℝ := δ / (M + 1) with hδ'
  have hM1 : 0 < M + 1 := by linarith
  have hδ'0 : 0 < δ' := div_pos hδ hM1
  obtain ⟨cc, hFV⟩ := hflux d s b' prof' hd1 δ' hδ'0
  refine ⟨|cc| + δ, by positivity, fun n S _ _ V K hn hK F W hW m κ₀ hF hchain r χ y hr hrM hχ
    side b₁ hb₁ p u hu t hUt htM hat => ?_⟩
  set Es := F.sideEnv V m κ₀ side with hEs
  have hlaw : Es.law = V.law := sideEnv_law side
  have henv : Es.IsEnvironment s K F.U := isEnvironment_side hF side
  set ψ := sampleWeight χ (r • W.A) y with hψ
  rcases eq_or_ne p 0 with hp | hp
  · have h0 : Es.observe F.U p t (testFlux ψ b₁) = 0 := by
      funext x
      change Observation.fluxValue F.U (Es.field x) _ _ (Es.volt p t x) = 0
      rw [hp, volt_zero_slope]
      exact fluxValue_zero _ _ _ _
    rw [h0, evariance_zero]
    exact zero_le
  have hU1 := hF.level.one_le
  have hU0 : 0 < F.U := by linarith
  have hsU : 0 < √F.U := Real.sqrt_pos.2 hU0
  have ht1 : 1 ≤ t := hU1.trans hUt
  have ht0 : 0 < t := by linarith
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hV := hF.cellEnv
  obtain ⟨hS1, hr0, hL, -, -⟩ := posDef_and_radius hd1 hE₀ hs hc hE hn hK hV hW hr
  set L : Mat d := r • W.A with hLdef
  have hdet : 0 < L.det := hL.det_pos
  set B : ℝ := L.det⁻¹ with hB
  have hB0 : 0 < B := inv_pos.2 hdet
  have hEmem : Es ∈ ({F.walkEnv V m κ₀, (F.walkEnv V m κ₀).transpose} :
      Set (WalkEnv d n S)) := by
    rw [hEs]
    cases side
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- the number `L_p`
  have hMM := Level.isMeanMatrix_walkEnv hF.level.isMeanMatrix m κ₀
  have hen := hMM.energy Es hEmem p u hu
  have hpTp : 0 < p ⬝ᵥ F.T *ᵥ p := by
    have h := hMM.posDef.dotProduct_mulVec_pos hp
    simpa using h
  have hDt : Es.meanEnergy u ≠ (⊤ : ℝ≥0∞) := by
    intro h
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hsU).ne'] at hen
    exact ENNReal.ofReal_ne_top hen
  set D : ℝ := (Es.meanEnergy u).toReal with hDdef
  have hDeq : Es.meanEnergy u = ENNReal.ofReal D := (ENNReal.ofReal_toReal hDt).symm
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hpD : p ⬝ᵥ F.T *ᵥ p = √F.U * D := by
    rw [hDeq, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hen
    have h := congrArg ENNReal.toReal hen
    rwa [ENNReal.toReal_ofReal hpTp.le,
      ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) hD0)] at h
  have hDpos : 0 < D := by
    rcases hD0.eq_or_lt with h | h
    · rw [← h, mul_zero] at hpD
      exact absurd hpD hpTp.ne'
    · exact h
  set Lp : ℝ := √(vecNormSq (F.A *ᵥ p)) / √F.U with hLp
  have hLpD : Lp = √D := by
    rw [hLp, vecNormSq_levelA hF.level]
    have e1 : √F.U * (p ⬝ᵥ F.T *ᵥ p) = F.U * D := by
      rw [hpD, ← mul_assoc, Real.mul_self_sqrt hU0.le]
    change √(√F.U * (p ⬝ᵥ F.T *ᵥ p)) / √F.U = √D
    rw [e1, Real.sqrt_mul hU0.le, mul_div_cancel_left₀ _ hsU.ne']
  have hLp0 : 0 < Lp := by
    rw [hLpD]
    exact Real.sqrt_pos.2 hDpos
  -- the box of the data
  obtain ⟨hb1, hb2, -, -, -⟩ := hbounds n S V K hn hK hV W hW
  have hWU1 := hW.one_le
  have hWUr : W.U ≤ r ^ 2 := by
    obtain ⟨h1, -, -⟩ := hE₀.one_level β e c E hs hc hE n S V K hn hK hV W hW
    have h2 : W.U ^ (1 / 2 : ℝ) ≤ W.U ^ β :=
      Real.rpow_le_rpow_of_exponent_le hWU1 hs.half_lt.le
    rw [← Real.sqrt_eq_rpow] at h2
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h2.trans (h1.trans hr)) 2
    rwa [Real.sq_sqrt (by linarith)] at h3
  have hUr : F.U * r ^ 2 ≤ (2 * K) ^ A * t := by
    have h1 : F.U * r ^ 2 ≤ F.U * max (F.radius β e E K) r ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le (le_max_right _ _) 2) hU0.le
    have h2 := (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h2K0.le (-A))).trans hat
    rwa [Real.rpow_neg h2K0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos h2K0 _)] at h2
  have hr2 : r ^ 2 ≤ (2 * K) ^ A * t := (le_mul_of_one_le_left (sq_nonneg r) hU1).trans hUr
  set R : Fin d → ℝ := fun i => ∑ j, |L i j| with hR
  have hRb : ∀ i, 2 * R i + 3 ≤ (2 * K) ^ b₀ * t := by
    intro i
    have hent : ∀ j, |W.A i j| ≤ (2 * K) ^ Cb * r := by
      intro j
      refine abs_entry_le_of_norm (mul_nonneg (Real.rpow_nonneg h2K0.le _) hr0.le)
        (fun a => (hb2 a).trans (mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg _))) i j
      rw [mul_pow, sq ((2 * K) ^ Cb)]
      refine mul_le_mul ?_ hWUr (by linarith) (mul_nonneg (Real.rpow_nonneg h2K0.le _)
        (Real.rpow_nonneg h2K0.le _))
      exact le_mul_of_one_le_left (Real.rpow_nonneg h2K0.le _) (Real.one_le_rpow h2K hCb)
    have h1 : R i ≤ d * ((2 * K) ^ Cb * r ^ 2) := by
      refine (Finset.sum_le_sum fun j _ => (?_ : |L i j| ≤ (2 * K) ^ Cb * r ^ 2)).trans_eq
        (by simp)
      rw [hLdef, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr0]
      refine (mul_le_mul_of_nonneg_left (hent j) hr0.le).trans_eq ?_
      ring
    set Q : ℝ := (2 * K) ^ Cb * (2 * K) ^ A * t with hQ
    have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h2K hCb) (Real.one_le_rpow h2K hA)) ht1
    have h2 : R i ≤ d * Q := by
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hd0)
      rw [hQ, mul_assoc]
      exact mul_le_mul_of_nonneg_left hr2 (Real.rpow_nonneg h2K0.le _)
    have h3 : 2 * R i + 3 ≤ (2 * d + 3) * Q := by
      have e : (2 * (d : ℝ) + 3) * Q = 2 * (d * Q) + 3 * Q := by ring
      rw [e]
      exact add_le_add (mul_le_mul_of_nonneg_left h2 zero_le_two)
        (le_mul_of_one_le_right (by norm_num) hQ1)
    refine h3.trans ?_
    have h4 := self_le_two_mul_rpow hK h23
    refine (mul_le_mul_of_nonneg_right h4 (by linarith)).trans_eq ?_
    rw [hb₀, hQ, Real.rpow_add h2K0 (Cb + A), Real.rpow_add h2K0 Cb]
    ring
  set lo : Fin d → ℤ := fun i => ⌊y i - R i⌋ with hlo
  set hi : Fin d → ℤ := fun i => ⌈y i + R i⌉ with hhi
  have hR0 : ∀ i, 0 ≤ R i := fun i => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hside : ∀ i, (hi i : ℝ) - lo i + 1 ≤ (2 * K) ^ b₀ * t := by
    intro i
    have h1 := Int.ceil_lt_add_one (y i + R i)
    have h2 := Int.sub_one_lt_floor (y i - R i)
    simp only [hlo, hhi]
    have h3 := hRb i
    linarith
  have hx₀ : ∀ i, (lo i : ℝ) - 1 / 2 ≤ y i ∧ y i ≤ hi i + 1 / 2 := by
    intro i
    have h1 := Int.floor_le (y i - R i)
    have h2 := Int.le_ceil (y i + R i)
    have h3 := hR0 i
    simp only [hlo, hhi]
    constructor <;> linarith
  have hsupp : ∀ z, ψ z ≠ 0 → z ∈ Set.Icc lo hi := by
    intro z hz
    have h := fun i => abs_le.1 (abs_sub_le_of_sampleWeight_ne_zero hχ.support hz i)
    refine ⟨fun i => Int.floor_le_iff.2 ?_, fun i => Int.le_ceil_iff.2 ?_⟩
    · have := (h i).2
      change y i - R i < z i + 1
      have e : R i = ∑ j, |L i j| := rfl
      linarith
    · have := (h i).1
      change (z i : ℝ) - 1 < y i + R i
      have e : R i = ∑ j, |L i j| := rfl
      linarith
  -- the variance setting
  have hb₀b : (2 * K) ^ b₀ ≤ (2 * K) ^ b :=
    Real.rpow_le_rpow_of_exponent_le h2K (by rw [hb]; linarith)
  have hbb : (2 * K) ^ b ≤ (2 * K) ^ b' := Real.rpow_le_rpow_of_exponent_le h2K hbb'
  have hlate : (2 * K) ^ (-A) * (F.U * F.radius β e E K ^ 2) ≤ t := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ?_ (le_max_left _ _) 2) hU0.le) (Real.rpow_nonneg h2K0.le _)) hat
    obtain ⟨h1, -, -⟩ := hE₀.one_level β e c E hs hc hE n S V K hn hK hV F hF.level
    exact (Real.rpow_nonneg hU0.le _).trans h1
  have hlateW : (2 * K) ^ (-A) * (F.U * W.radius β e E K ^ 2) ≤ t := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (hr.trans (le_max_right _ _)) 2) hU0.le)
      (Real.rpow_nonneg h2K0.le _)) hat
  have hcost := hprof n S V K hn hK F W hW m κ₀ hF hchain r χ y hr hχ side b₁ hb₁ t hUt hlateW
  rw [← hlaw] at hcost
  have hvs : IsVarianceSetting Es K F.U b t B prof
      (Observation.flux (fun z => ψ z • b₁.1) fun z => ψ z • b₁.2) lo hi :=
    { level_le := hUt
      pos := hB0
      side := fun i => (hside i).trans (mul_le_mul_of_nonneg_right hb₀b ht0.le)
      supported := fun z hz => by
        have h0 : ψ z = 0 := by
          by_contra h
          exact hz (hsupp z h)
        simp only [h0, zero_smul, and_self]
      profile := hcost }
  have hvs' : IsVarianceSetting Es K F.U b' t B prof'
      (Observation.flux (fun z => ψ z • b₁.1) fun z => ψ z • b₁.2) lo hi :=
    { level_le := hUt
      pos := hB0
      side := fun i => (hvs.side i).trans (mul_le_mul_of_nonneg_right hbb ht0.le)
      supported := hvs.supported
      profile := fun q δ₂ hq hδ₂ => (hvs.profile q δ₂ hq hδ₂).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le h2K (hpp' q δ₂))
          (Real.rpow_nonneg ht0.le _))) _) }
  -- the data are supported in a small multiple of the ellipsoid of the level
  have hchain2 := htwo β E hs hE n S V K hn hK hV F W hF.level hchain
  have hop : opNorm (F.A⁻¹ * W.A) ≤ (2 * K) ^ C₂ := hchain2.2.2.1
  have hFA := posDef_levelA hF.level
  have hrt : r ≤ (2 * K) ^ A * √(t / F.U) := by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.rpow_nonneg h2K0.le _)
      (Real.sqrt_nonneg _)) |>.2
    rw [mul_pow, Real.sq_sqrt (div_pos ht0 hU0).le]
    have h2 : r ^ 2 ≤ (2 * K) ^ A * (t / F.U) := by
      rw [mul_div_assoc', le_div_iff₀ hU0, mul_comm (r ^ 2)]
      exact hUr
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (div_pos ht0 hU0).le)
    rw [sq]
    exact le_mul_of_one_le_left (Real.rpow_nonneg h2K0.le _) (Real.one_le_rpow h2K hA)
  have hsq : 0 < √(t / F.U) := Real.sqrt_pos.2 (div_pos ht0 hU0)
  have hrκ : r * (2 * K) ^ C₂ ≤ (2 * K) ^ b * √(t / F.U) := by
    refine (mul_le_mul_of_nonneg_right hrt (Real.rpow_nonneg h2K0.le _)).trans ?_
    rw [mul_right_comm, ← Real.rpow_add h2K0]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h2K (by rw [hb]; linarith)) hsq.le
  have hell : ∀ z, (ψ z • b₁.1 ≠ 0 ∨ ψ z • b₁.2 ≠ 0) →
      intVec z ∈ ellipsoid y (((2 * K) ^ b * √(t / F.U)) • F.A) := by
    intro z hz
    have hz0 : ψ z ≠ 0 := by
      intro h
      rw [h, zero_smul, zero_smul] at hz
      exact hz.elim (fun h => h rfl) fun h => h rfl
    exact intVec_mem_smaller_ellipsoid hχ.support hL (posDef_levelA hF.level) hLdef hr0
      (mul_pos (Real.rpow_pos_of_pos h2K0 _) hsq) hop hrκ z hz0
  obtain ⟨hLpb, hset⟩ := hHS n S V K hn hK F m κ₀ t hF hUt hlate Es hEmem p y B
    (fun z => ψ z • b₁.1) (fun z => ψ z • b₁.2) lo hi hvs hell
  have hside3 : ∀ i, 2 * ((hi i : ℝ) - lo i + 1) ≤ (2 * K) ^ b' * t ^ 3 := by
    intro i
    have h1 := hside i
    have h2 : 2 * (2 * K) ^ b₀ ≤ (2 * K) ^ b' := by
      have h3 : (2 : ℝ) * (2 * K) ^ b₀ ≤ (2 * K) ^ (b₀ + 1) := by
        rw [Real.rpow_add h2K0 b₀ 1, Real.rpow_one, mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg h2K0.le _)
      exact h3.trans (Real.rpow_le_rpow_of_exponent_le h2K
        (le_trans (by rw [hb]; linarith) hbb'))
    have h4 : t ≤ t ^ 3 := le_self_pow₀ ht1 three_ne_zero
    calc 2 * ((hi i : ℝ) - lo i + 1) ≤ 2 * ((2 * K) ^ b₀ * t) := by linarith
      _ = 2 * (2 * K) ^ b₀ * t := by ring
      _ ≤ (2 * K) ^ b' * t ^ 3 :=
          mul_le_mul h2 h4 ht0.le (Real.rpow_nonneg h2K0.le _)
  have hFVr := hFV n S Es K F.U hK.le hU1 henv p y t B Lp _ _ lo hi hvs' hx₀ hLp0 hLpb hside3
    hset
  rw [hlaw] at hFVr
  refine hFVr.trans ?_
  -- the arithmetic
  have h1 := lossFactor_time_le (cc := cc) hK hU1 ht1 htM hM hδ
  rw [← hδ'] at h1
  have h2 := ofReal_mul_rpow_half (U := F.U) (t := t) (V := L.det) (D := D)
    (Es.slopeEnergy p t) hU0 ht0.le hdet hD0
  rw [← hB, ← hLpD, ← hDeq] at h2
  rw [mul_assoc, h2, ← mul_assoc]
  exact mul_le_mul_left (mul_le_mul_left h1 _) _

end HDHC.CompactK12
