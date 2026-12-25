module

public import HDHC.Proofs.Compact.StationaryOscillation.Sample
public import HDHC.Proofs.Walk.Closing

/-!
# The bounds at one scale

Helper for `StationaryOscillation.Stmt`: the bounds by the box sum of the differences, the second
moment of `b_z - b_0`, its mean, and the pointwise bound of the mass norm of `v - b_z` on the faces
of a cell.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK10

open CompactK2 MeanPotential IsotropicT1

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-- `b - P_L b` and `A ∇P_L b`, `L = r A`, are bounded by the box sum of the differences of the
area means. -/
theorem resid_sq_le {χ : Vec d → ℝ} {Cχ : ℝ}
    (hχK : ∀ (n : ℕ) (v : Contact d n → ℝ) (L : Mat d), L.PosDef → ∀ (y : Vec d) (T : ℝ),
      (∀ q : Vec d, ‖q‖ ≤ 2 → |cellStep v (y - L *ᵥ q) - cellStep v y| ≤ T) →
      |cellStep v y - kernelMean χ L (cellStep v) y| ≤ T ∧
        ∀ i, |fderiv ℝ (kernelMean χ L (cellStep v)) y (L *ᵥ Pi.single i 1)| ≤ Cχ * T)
    {A : Mat d} (hA : A.PosDef) (hAt : Aᵀ = A) {r : ℝ} (hr : 1 ≤ r) {ρ : ℝ}
    (hρ : ∀ u : Vec d, eLen ((r • A) *ᵥ u) ≤ ρ * eLen u) (hρ0 : 0 ≤ ρ) {J : ℕ}
    (hJ : 2 * √d * ρ + 1 ≤ J) (v : Contact d n → ℝ) (y : Vec d) :
    let T := ((d * (2 * J) : ℕ) : ℝ) *
      boxDiff (fun u => areaMean (cellVolt v u)) J (cellIndex y)
    (cellStep v y - kernelMean χ (r • A) (cellStep v) y) ^ 2 ≤ ((1 + d * Cχ ^ 2) * T) ^ 2 ∧
      vecNormSq (A *ᵥ vecGrad (kernelMean χ (r • A) (cellStep v)) y) ≤
        ((1 + d * Cχ ^ 2) * T) ^ 2 := by
  intro T
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hT0 : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (boxDiff_nonneg _ _ _)
  have hstep : ∀ q : Vec d, ‖q‖ ≤ 2 →
      |cellStep v (y - (r • A) *ᵥ q) - cellStep v y| ≤ T := by
    intro q hq
    have h1 : eLen q ≤ √d * 2 := by
      rw [eLen_le_iff (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      have h2 : ∀ i, q i * q i ≤ 2 ^ 2 := by
        intro i
        have h3 := (norm_le_pi_norm q i).trans hq
        rw [Real.norm_eq_abs] at h3
        have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        rwa [sq_abs, sq (q i)] at h4
      change ∑ i, q i * q i ≤ (d : ℝ) * 2 ^ 2
      refine (Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h5 : ∀ i, |(y - (r • A) *ᵥ q) i - y i| ≤ 2 * √d * ρ := by
      intro i
      rw [Pi.sub_apply, sub_sub_cancel_left, abs_neg]
      refine (abs_apply_le_eLen _ i).trans ((hρ q).trans ?_)
      refine (mul_le_mul_of_nonneg_left h1 hρ0).trans_eq ?_
      ring
    have h6 := cellIndex_mem_latticeBox h5 hJ
    have h7 : cellIndex y ∈ latticeBox J (cellIndex y) :=
      cellIndex_mem_latticeBox (σ := 0) (fun i => by simp) (by
        have : 0 ≤ 2 * √d * ρ := by positivity
        linarith)
    exact abs_sub_le_boxDiff (fun u => areaMean (cellVolt v u)) h7 h6
  have h := hχK n v (r • A) (hA.smul hr0) y T hstep
  set Cp : ℝ := 1 + d * Cχ ^ 2 with hCp
  have hCp1 : 1 ≤ Cp := by
    have : (0 : ℝ) ≤ d * Cχ ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    rw [hCp]
    linarith
  constructor
  · rw [← sq_abs (cellStep v y - _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.1.trans (le_mul_of_one_le_left hT0 hCp1)) 2
  · have h1 : ∀ i, |(A *ᵥ vecGrad (kernelMean χ (r • A) (cellStep v)) y) i| ≤ Cχ * T := by
      intro i
      have h2 := h.2 i
      rw [smul_mulVec, map_smul, smul_eq_mul, abs_mul, abs_of_pos hr0] at h2
      rw [mulVec_vecGrad_apply hAt]
      exact (le_mul_of_one_le_left (abs_nonneg _) hr).trans h2
    have h3 : ∀ i, (A *ᵥ vecGrad (kernelMean χ (r • A) (cellStep v)) y) i *
        (A *ᵥ vecGrad (kernelMean χ (r • A) (cellStep v)) y) i ≤ (Cχ * T) ^ 2 := by
      intro i
      have h4 := pow_le_pow_left₀ (abs_nonneg _) (h1 i) 2
      rwa [sq_abs, sq ((A *ᵥ _) i)] at h4
    change ∑ i, (A *ᵥ vecGrad (kernelMean χ (r • A) (cellStep v)) y) i *
      (A *ᵥ vecGrad (kernelMean χ (r • A) (cellStep v)) y) i ≤ (Cp * T) ^ 2
    refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h5 : (d : ℝ) * Cχ ^ 2 ≤ Cp ^ 2 := by
      have h6 : (d : ℝ) * Cχ ^ 2 ≤ Cp := by
        rw [hCp]
        linarith only
      exact h6.trans (le_self_pow₀ hCp1 two_ne_zero)
    have h7 := mul_le_mul_of_nonneg_right h5 (sq_nonneg T)
    linear_combination h7

/-- The `3/2`-norm of a square. -/
theorem lqNorm_ofReal_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (c : ℝ)
    (hc : 0 ≤ c) {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    lqNorm (3 / 2) (fun x => ENNReal.ofReal ((c * f x) ^ 2)) μ =
      (ENNReal.ofReal c * lqNorm 3 (fun x => ENNReal.ofReal (f x)) μ) ^ 2 := by
  have h1 : lqNorm (3 / 2) (fun x => ENNReal.ofReal ((c * f x) ^ 2)) μ =
      lqNorm 3 (fun x => ENNReal.ofReal c * ENNReal.ofReal (f x)) μ ^ 2 := by
    have h2 : ∀ x, ENNReal.ofReal ((c * f x) ^ 2) ^ (3 / 2 : ℝ) =
        (ENNReal.ofReal c * ENNReal.ofReal (f x)) ^ (3 : ℝ) := by
      intro x
      rw [ENNReal.ofReal_pow (mul_nonneg hc (hf0 x)), ENNReal.ofReal_mul hc,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    unfold lqNorm
    simp only [h2]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [h1, lqNorm_const_mul hf.ennreal_ofReal _ (by norm_num : (0 : ℝ) < 3)]

/-- The average over a set of translates, with an exceptional event. -/
theorem stationary_average (hE : E.IsEnvironment s K U) {Q : Finset (Fin d → ℤ)}
    (hQ : Q.Nonempty) {G : Sample d S → ℝ≥0∞} (hG : Measurable G)
    {Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞} (hZ : ∀ k, Measurable (Z k))
    (hGZ : ∀ k ∈ Q, ∀ᵐ x ∂E.law, G (shiftSample k x) ≤ Z k x) {N : ℝ≥0∞}
    (hN : ∀ k ∈ Q, lqNorm (3 / 2) (Z k) E.law ≤ N) {bad : Set (Sample d S)}
    {W : Sample d S → ℝ≥0∞}
    (hgood : ∀ᵐ x ∂E.law, x ∉ bad → ∑ k ∈ Q, G (shiftSample k x) ≤ W x) :
    ∫⁻ x, G x ∂E.law ≤ (∫⁻ x, W x ∂E.law) / Q.card + E.law bad ^ (1 / 3 : ℝ) * N :=
  average_le Q hQ (G := fun k x => G (shiftSample k x)) (Z := Z)
    (fun k => hG.comp (WalkW7.measurable_shiftSample k)) hZ
    (fun k _ => (WalkW7.measurePreserving_shift hE k).lintegral_comp hG) hGZ hN hgood

/-- The second moment of `b_z - b_0` from the bounds of `b - P b` at `z` and `0` and of `A ∇P b`
on the segment. -/
theorem second_moment_le (hE : E.IsEnvironment s K U) {χ : Vec d → ℝ} (hχ : IsBump χ)
    {A : Mat d} (hA : A.PosDef) (hAt : Aᵀ = A) {r : ℝ} (hr : 0 < r)
    {v : Sample d S → Contact d n → ℝ} (hv : ∀ y, Measurable fun x => v x y)
    (z : Fin d → ℤ) (hz : intVec z ∈ ellipsoid 0 (r • A)) {B1 B2 : ℝ≥0∞}
    (hg0 : ∫⁻ x, ENNReal.ofReal (resid χ (r • A) v x 0 ^ 2) ∂E.law ≤ B1)
    (hgz : ∫⁻ x, ENNReal.ofReal (resid χ (r • A) v x (intVec z) ^ 2) ∂E.law ≤ B1)
    (hgrad : ∀ q ∈ Set.Icc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (vecNormSq
      (A *ᵥ vecGrad (kernelMean χ (r • A) (cellStep (v x))) (q • intVec z))) ∂E.law ≤ B2) :
    ∫⁻ x, ENNReal.ofReal ((areaVal v x z - areaVal v x 0) ^ 2) ∂E.law ≤
      3 * (B1 + B1 + ENNReal.ofReal (r ^ 2) * B2) := by
  have hL : (r • A).PosDef := hA.smul hr
  have := hE.isProbabilityMeasure
  have hdet : A.det ≠ 0 := hA.det_pos.ne'
  set I : Sample d S → ℝ≥0∞ := fun x => ∫⁻ q in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (vecNormSq
    (A *ᵥ vecGrad (kernelMean χ (r • A) (cellStep (v x))) (q • intVec z))) with hI
  set g1 : Sample d S → ℝ≥0∞ := fun x => ENNReal.ofReal (resid χ (r • A) v x (intVec z) ^ 2)
    with hg1
  set g2 : Sample d S → ℝ≥0∞ := fun x => ENNReal.ofReal (resid χ (r • A) v x 0 ^ 2) with hg2
  have hrm : ∀ y, Measurable fun x => resid χ (r • A) v x y := fun y =>
    (measurable_cellStep_comp hv measurable_id measurable_const).sub
      (measurable_smoothed hχ _ hv y)
  have hg1m : Measurable g1 := ((hrm _).pow_const 2).ennreal_ofReal
  have hg2m : Measurable g2 := ((hrm _).pow_const 2).ennreal_ofReal
  have hjm := measurable_gradSq_segment hχ hL A hv (intVec z)
  have hIm : Measurable I := by
    refine Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Icc (0 : ℝ) 1))
      (f := fun q : Sample d S × ℝ => ENNReal.ofReal (vecNormSq
        (A *ᵥ vecGrad (kernelMean χ (r • A) (cellStep (v q.1))) (q.2 • intVec z)))) ?_
    exact (hjm.comp measurable_swap).ennreal_ofReal
  have hpt : ∀ x, ENNReal.ofReal ((areaVal v x z - areaVal v x 0) ^ 2) ≤
      3 * (g1 x + g2 x + ENNReal.ofReal (r ^ 2) * I x) := by
    intro x
    have hF := MeanPotential.contDiff_kernelMean hχ hL (locallyIntegrable_cellStep (v x))
    set F := kernelMean χ (r • A) (cellStep (v x)) with hFF
    have h1 : eLen (A⁻¹ *ᵥ intVec z) ≤ r := by
      obtain ⟨w, hw, h⟩ := hz
      rw [zero_add, smul_mulVec] at h
      have hw1 : eLen w < 1 := by
        rw [eLen_lt_iff zero_le_one, one_pow]
        exact hw
      rw [h, mulVec_smul, inv_mulVec_mulVec hdet, eLen_smul, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le hw1.le
    have h2 := sq_sub_le_segment hAt hdet hF hr.le h1
    have h3 : cellStep (v x) (intVec z) = areaVal v x z := by
      unfold cellStep areaVal
      rw [cellIndex_intVec]
    have h4 : cellStep (v x) 0 = areaVal v x 0 := by
      have : (0 : Vec d) = intVec 0 := by
        funext i
        simp [intVec]
      rw [this]
      unfold cellStep areaVal
      rw [cellIndex_intVec]
    set a := resid χ (r • A) v x (intVec z) with ha
    set b := resid χ (r • A) v x 0 with hb
    set c := F (intVec z) - F 0 with hc
    have h5 : areaVal v x z - areaVal v x 0 = a - b + c := by
      rw [ha, hb, hc]
      unfold resid
      rw [h3, h4]
      ring
    have h6 : (a - b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a + b), sq_nonneg (a - c), sq_nonneg (b + c)]
    rw [h5]
    refine (ENNReal.ofReal_le_ofReal h6).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_add
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_ofNat]
    exact mul_le_mul_right (add_le_add le_rfl h2) _
  have hsw : ∫⁻ x, I x ∂E.law ≤ B2 := by
    have h1 : ∫⁻ x, I x ∂E.law = ∫⁻ q in Set.Icc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (vecNormSq
        (A *ᵥ vecGrad (kernelMean χ (r • A) (cellStep (v x))) (q • intVec z))) ∂E.law :=
      lintegral_lintegral_swap (hjm.comp measurable_swap).ennreal_ofReal.aemeasurable
    rw [h1]
    refine (setLIntegral_mono measurable_const hgrad).trans_eq ?_
    rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
  refine (lintegral_mono hpt).trans ?_
  have hsum : ∫⁻ x, (g1 x + g2 x + ENNReal.ofReal (r ^ 2) * I x) ∂E.law =
      ∫⁻ x, g1 x ∂E.law + ∫⁻ x, g2 x ∂E.law + ENNReal.ofReal (r ^ 2) * ∫⁻ x, I x ∂E.law := by
    have h1 : ∫⁻ x, (g1 x + g2 x) ∂E.law = ∫⁻ x, g1 x ∂E.law + ∫⁻ x, g2 x ∂E.law :=
      lintegral_add_left hg1m _
    have h2 : ∫⁻ x, ENNReal.ofReal (r ^ 2) * I x ∂E.law =
        ENNReal.ofReal (r ^ 2) * ∫⁻ x, I x ∂E.law := lintegral_const_mul _ hIm
    rw [← h1, ← h2]
    exact lintegral_add_left (hg1m.add hg2m) _
  rw [lintegral_const_mul' _ _ (by norm_num), hsum]
  exact mul_le_mul_right (add_le_add (add_le_add hgz hg0) (mul_le_mul_right hsw _)) _

/-- The mean of `b_z - b_0` is `p · z`. -/
theorem mean_areaVal_sub (hd : 1 ≤ d) (hE : E.IsEnvironment s K U)
    {v : Sample d S → Contact d n → ℝ} (hv : ∀ y, Measurable fun x => v x y) {p : Vec d}
    (hvs : IsStationaryFun E.law fun x y => v x y - vecDot p y.point) (z : Fin d → ℤ)
    (h2 : ∫⁻ x, ENNReal.ofReal ((areaVal v x z - areaVal v x 0) ^ 2) ∂E.law ≠ ∞) :
    ∫ x, (areaVal v x z - areaVal v x 0) ∂E.law = vecDot p (intVec z) := by
  have := hE.isProbabilityMeasure
  set X : Sample d S → ℝ := fun x => areaVal v x z - areaVal v x 0 with hX
  have hXm : Measurable X := (measurable_areaVal hv z).sub (measurable_areaVal hv 0)
  have hXi : Integrable X E.law := by
    have h3 : Integrable (fun x => X x ^ 2) E.law := by
      refine ⟨(hXm.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg _)]
      exact h2.lt_top
    exact ((memLp_two_iff_integrable_sq hXm.aestronglyMeasurable).2 h3).integrable one_le_two
  have hs : ∀ᵐ x ∂E.law, areaVal v (shiftSample z x) 0 - areaVal v x 0 =
      X x - vecDot p (intVec z) := by
    filter_upwards [ae_shift_voltage hvs z] with x hx
    have h3 := cellStep_shift hd (v := v x) (w := v (shiftSample z x)) hx 0
    have h4 : (0 : Vec d) = intVec 0 := by
      funext i
      simp [intVec]
    have h5 : (0 : Vec d) + intVec z = intVec z := zero_add _
    rw [h5] at h3
    unfold cellStep at h3
    rw [h4] at h3
    simp only [cellIndex_intVec] at h3
    change areaVal v (shiftSample z x) 0 = areaVal v x z - vecDot p (intVec z) at h3
    rw [h3, hX]
    ring
  have h6 := integral_comp_sub_self (WalkW7.measurePreserving_shift hE z)
    (Y := fun x => areaVal v x 0) (measurable_areaVal hv 0)
    ((hXi.sub (integrable_const (vecDot p (intVec z)))).congr
      (hs.mono fun x hx => by simpa using hx.symm))
  rw [integral_congr_ae hs, integral_sub hXi (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_eq_zero] at h6
  exact h6

/-- The mass norm of `v - b_z` on the faces of `C_z`, (5.6). -/
theorem face_bound (hd : 1 ≤ d) {c₁ c_A c_M κ₀ : ℝ} (hc_A : 1 ≤ c_A) (hc_M : 1 ≤ c_M)
    (hosc : ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
      IsNetworkField U c₁ κ₀ A H →
      ∀ (lo hi : Fin d → ℤ) (B : Finset (Fin d → ℤ)), (∀ i, hi i - lo i ≤ (1 : ℕ)) →
        B.Nonempty → B ⊆ Finset.Icc lo hi → ∀ h : ℝ, (∀ z ∈ Finset.Icc lo hi, H z ≤ h) →
        ∀ (v : Contact d n → ℝ) (b : ℝ),
          (b = boxMean B v ∨ ∃ z ∈ Finset.Icc lo hi, b = areaMean (cellVolt v z)) →
          ∑ z ∈ Finset.Icc lo hi, areaNormSq (fun a => cellVolt v z a - b) ≤
            c_A * h ^ c_A * U * ∑ z ∈ Finset.Icc lo hi, cellE A z v)
    {N kM k J1 : ℕ}
    (hMO : ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
      IsNetworkField U c₁ κ₀ A H → ∀ D : MassData d n N, D.IsAdmissible U c₁ A H →
      ∀ (lo hi : Fin d → ℤ) (B : Finset (Fin d → ℤ)), (∀ i, hi i - lo i ≤ (0 : ℕ)) →
        B.Nonempty → B ⊆ Finset.Icc lo hi →
        let Bp := Finset.Icc (fun i => lo i - kM) fun i => hi i + kM
        ∀ h : ℝ, (∀ z ∈ Bp, H z ≤ h) → ∀ u F : Contact d n → ℝ,
          (∀ x, x.1 ∈ Bp → (globalNet A).op u x = D.mass x * F x) →
          ∑ z ∈ B, faceSum z (fun x => D.mass x * (u x - boxMean B u) ^ 2) ≤
            c_M * h ^ c_M * (U * ∑ z ∈ Bp, cellE A z u +
              ∑ z ∈ Bp, faceSum z fun x => D.mass x * F x ^ 2))
    {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} (hx : IsNetworkField U c₁ κ₀ A H)
    {D : MassData d n N} (hD : D.IsAdmissible U c₁ A H) (hm : ∀ y, 0 ≤ D.mass y) {sc : ℝ}
    (hmass : ∀ (z : Fin d → ℤ) (h : ℝ), WeightBound H k z h → faceSum z D.mass ≤ sc * h ^ sc)
    (hkM : kM ≤ J1) (hk : k ≤ J1) (z : Fin d → ℤ) {v f : Contact d n → ℝ}
    (heq : ∀ y, (globalNet A).op v y = D.mass y * f y) {h : ℝ} (hh1 : 1 ≤ h)
    (hh : ∀ u ∈ latticeBox J1 z, H u ≤ h) :
    faceSum z (fun y => D.mass y * (v y - areaMean (cellVolt v z)) ^ 2) ≤
      (2 * c_M + 4 * max sc 1 * c_A) * h ^ max c_M (max sc 1 + c_A) *
        (U * ∑ u ∈ latticeBox kM z, cellE A u v +
          ∑ u ∈ latticeBox kM z, faceSum u fun y => D.mass y * f y ^ 2) ∧
    faceSum z D.mass ≤ max sc 1 * h ^ max c_M (max sc 1 + c_A) := by
  set cs : ℝ := max sc 1 with hcs
  have hcs1 : 1 ≤ cs := le_max_right _ _
  set pa : ℝ := max c_M (cs + c_A) with hpa
  have hh0 : 0 < h := lt_of_lt_of_le one_pos hh1
  have hbox : ∀ j ≤ J1, ∀ u ∈ latticeBox j z, u ∈ latticeBox J1 z := by
    intro j hj u hu
    have h1 := Finset.mem_Icc.1 hu
    refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
    · have h2 := h1.1 i
      simp only at h2 ⊢
      omega
    · have h2 := h1.2 i
      simp only at h2 ⊢
      omega
  have hz : z ∈ latticeBox kM z := by
    refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
    · simp only
      omega
    · simp only
      omega
  have hmf : faceSum z D.mass ≤ cs * h ^ cs := by
    have h1 := hmass z h fun u hu => hh u (hbox k hk u hu)
    refine h1.trans ?_
    have h2 : 0 ≤ h ^ sc := Real.rpow_nonneg hh0.le _
    have h3 : h ^ sc ≤ h ^ cs := Real.rpow_le_rpow_of_exponent_le hh1 (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right (le_max_left sc 1) h2).trans
      (mul_le_mul_of_nonneg_left h3 (by linarith))
  have hmf0 : 0 ≤ faceSum z D.mass := Finset.sum_nonneg fun _ _ => hm _
  set Ya : ℝ := U * ∑ u ∈ latticeBox kM z, cellE A u v +
    ∑ u ∈ latticeBox kM z, faceSum u fun y => D.mass y * f y ^ 2 with hYa
  have hU0 : 0 ≤ U := zero_le_one.trans hx.one_le_U
  have hce : ∀ u, 0 ≤ cellE A u v := fun u => W9.cellE_nonneg (hx.regular u).isNetwork _
  have hfs : 0 ≤ ∑ u ∈ latticeBox kM z, faceSum u fun y => D.mass y * f y ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _)
  have hEz : U * cellE A z v ≤ Ya := by
    have h1 : cellE A z v ≤ ∑ u ∈ latticeBox kM z, cellE A u v :=
      Finset.single_le_sum (f := fun u => cellE A u v) (fun u _ => hce u) hz
    have h2 := mul_le_mul_of_nonneg_left h1 hU0
    rw [hYa]
    linarith
  have hYa0 : 0 ≤ Ya := (mul_nonneg hU0 (hce z)).trans hEz
  set bP := boxMean {z} v with hbP
  set bz := areaMean (cellVolt v z) with hbz
  have h1 : faceSum z (fun y => D.mass y * (v y - bP) ^ 2) ≤ c_M * h ^ c_M * Ya := by
    have h2 := hMO n U κ₀ A H hx D hD z z {z} (fun i => by simp) (Finset.singleton_nonempty z)
      (by simp) h (fun u hu => hh u (hbox kM hkM u hu)) v f (fun y _ => heq y)
    rwa [Finset.sum_singleton] at h2
  have h3 : (bP - bz) ^ 2 ≤ 2 * c_A * h ^ c_A * (U * cellE A z v) := by
    have h4 : ∀ b : ℝ, (b = boxMean {z} v ∨ ∃ z' ∈ Finset.Icc z z,
        b = areaMean (cellVolt v z')) →
        areaNormSq (fun a => cellVolt v z a - b) ≤ c_A * h ^ c_A * U * cellE A z v := by
      intro b hb
      have h5 := hosc n U κ₀ A H hx z z {z} (fun i => by simp) (Finset.singleton_nonempty z)
        (by simp) h (fun u hu => by
          rw [Finset.Icc_self, Finset.mem_singleton] at hu
          subst hu
          exact hh u (hbox 0 (Nat.zero_le _) u (Finset.mem_Icc.2 ⟨fun i => by simp,
            fun i => by simp⟩))) v b hb
      rwa [Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton] at h5
    have h6 := h4 bP (Or.inl rfl)
    have h7 := h4 bz (Or.inr ⟨z, by simp, rfl⟩)
    have h8 : 2 * (d : ℝ) * (bP - bz) ^ 2 ≤
        2 * areaNormSq (fun a => cellVolt v z a - bz) +
          2 * areaNormSq (fun a => cellVolt v z a - bP) := by
      have h9 : 2 * (d : ℝ) * (bP - bz) ^ 2 =
          ∑ _a : Terminal d n, contactArea d n * (bP - bz) ^ 2 := by
        rw [← Finset.sum_mul, sum_contactArea]
      rw [h9]
      unfold areaNormSq
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      simp only [Real.norm_eq_abs, sq_abs]
      have h10 := (contactArea_pos d n).le
      have h11 : (bP - bz) ^ 2 ≤
          2 * (cellVolt v z a - bz) ^ 2 + 2 * (cellVolt v z a - bP) ^ 2 := by
        nlinarith [sq_nonneg (2 * cellVolt v z a - bz - bP)]
      have h12 := mul_le_mul_of_nonneg_left h11 h10
      linear_combination h12
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h13 : 2 * (bP - bz) ^ 2 ≤ 2 * (d : ℝ) * (bP - bz) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  have hpow : ∀ q ≤ pa, h ^ q ≤ h ^ pa := fun q hq => Real.rpow_le_rpow_of_exponent_le hh1 hq
  have hpa0 : 0 ≤ h ^ pa := Real.rpow_nonneg hh0.le _
  constructor
  swap
  · exact hmf.trans (mul_le_mul_of_nonneg_left (hpow _ (le_trans
      (le_add_of_nonneg_right (by linarith)) (le_max_right _ _))) (by linarith))
  have h14 : faceSum z (fun y => D.mass y * (v y - bz) ^ 2) ≤
      2 * faceSum z (fun y => D.mass y * (v y - bP) ^ 2) +
        2 * (faceSum z D.mass * (bP - bz) ^ 2) := by
    unfold faceSum
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have h15 : (v (z, q) - bz) ^ 2 ≤ 2 * (v (z, q) - bP) ^ 2 + 2 * (bP - bz) ^ 2 := by
      nlinarith [sq_nonneg (v (z, q) - bP - (bP - bz))]
    have h16 := mul_le_mul_of_nonneg_left h15 (hm (z, q))
    linear_combination h16
  have h17 : faceSum z D.mass * (bP - bz) ^ 2 ≤ 2 * cs * c_A * h ^ (cs + c_A) * Ya := by
    have h18 : (bP - bz) ^ 2 ≤ 2 * c_A * h ^ c_A * Ya :=
      h3.trans (mul_le_mul_of_nonneg_left hEz (mul_nonneg (by linarith)
        (Real.rpow_nonneg hh0.le _)))
    have h19 := mul_le_mul hmf h18 (sq_nonneg _)
      (mul_nonneg (by linarith) (Real.rpow_nonneg hh0.le _))
    rw [Real.rpow_add hh0]
    exact h19.trans_eq (by ring)
  have h20 : c_M * h ^ c_M * Ya ≤ c_M * h ^ pa * Ya :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow _ (le_max_left _ _))
      (by linarith)) hYa0
  have h21 : 2 * cs * c_A * h ^ (cs + c_A) * Ya ≤ 2 * cs * c_A * h ^ pa * Ya :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow _ (le_max_right _ _))
      (by have := mul_nonneg (show (0 : ℝ) ≤ cs by linarith) (show (0 : ℝ) ≤ c_A by linarith)
          linarith)) hYa0
  linear_combination h14 + 2 * h1 + 2 * h17 + 2 * h20 + 2 * h21

end HDHC.CompactK10
