import HDHCPlane.Statements.Iteration.Averaging
import HDHCPlane.Statements.Iteration.Comparison
import HDHCPlane.Proofs.Iteration.Averaging.Entry
import HDHCPlane.Proofs.Iteration.Exponents
import HDHCPlane.Proofs.Closing.Kernels

/-!
# Lemma `l:var`: averaging of the local fields

Target `Averaging.Stmt`. With `r = R^{1-κ/2}` and `R'² = R² - r²`, `D_R = g_{R'²} * D_r`, and `D_r`
is replaced by `𝐀 - s̄` (`Comparison.Stmt`): `D_R = g * (D_r - (𝐀 - s̄)) + g * (𝔼𝐀 - s̄) + g * (𝐀 -
𝔼𝐀)`. The mean is bounded by `Mean`, the last term by the variance of a local field
(`Averaging/Variance.lean`, `Averaging/Entry.lean`).

The input `Comparison.Stmt` is a hypothesis; `Growth.Stmt`, `AverageStationary.Stmt`,
`AverageMeasurable.Stmt`, `Mean.Stmt` and `Exponents.Stmt` are proved.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

namespace P11

theorem exists_isLocalSide {Λ ϱ : ℝ} (h : 0 < Λ * ϱ) : ∃ T, IsLocalSide Λ ϱ T := by
  obtain ⟨n, hn⟩ := exists_mem_Ioc_zpow (show 0 < 72 * Λ * ϱ by nlinarith)
    (show (1 : ℝ) < 3 by norm_num)
  refine ⟨3 ^ (n + 1), ⟨n + 1, rfl⟩, hn.2, ?_⟩
  have := hn.1
  rw [zpow_add_one₀ (by norm_num)]
  nlinarith

/-- `r = R^{1-κ/2} ≤ R/2` for `R ≥ 2^{2/κ}`. -/
theorem rpow_one_sub_le_half {R κ : ℝ} (hκ : 0 < κ) (hR : (2 : ℝ) ^ (2 / κ) ≤ R) :
    R ^ (1 - κ / 2) ≤ R / 2 := by
  have hR0 : 0 < R := (Real.rpow_pos_of_pos two_pos _).trans_le hR
  have h2 : 2 ≤ R ^ (κ / 2) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) hR (by positivity : 0 ≤ κ / 2)
    have e : 2 / κ * (κ / 2) = 1 := by field_simp
    rwa [← Real.rpow_mul zero_le_two, e, Real.rpow_one] at h
  rw [Real.rpow_sub hR0, Real.rpow_one]
  exact div_le_div_of_nonneg_left hR0.le two_pos h2

theorem gauss_le_inv_sq {Λ R t : ℝ} {q : Mat 2} (hq : IsShape q Λ) (hR : 0 < R)
    (ht : 3 / 4 * R ^ 2 ≤ t) (x : Vec 2) : gauss q t x ≤ (R ^ 2)⁻¹ := by
  have hd := P7.one_le_det hq
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1 : R ^ 2 ≤ 4 * Real.pi * t * q.det := by
    have hpi := Real.two_le_pi
    have h2 : R ^ 2 ≤ 4 * Real.pi * t := by nlinarith
    exact h2.trans (le_mul_of_one_le_right (by positivity) hd)
  have h3 : Real.exp (-gaugeSq q x / (4 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.2 (div_nonneg (P7.gaugeSq_nonneg q x) (by positivity))
  refine (mul_le_of_le_one_right (inv_nonneg.2 ?_) h3).trans (inv_anti₀ (by positivity) h1)
  exact (le_trans (by positivity) h1)

/-- The sum of the three terms of one entry. -/
theorem total_le {Λ M' Rβ C₁ Cm t : ℝ} {m : ℕ} (hΛ : 1 ≤ Λ) (hM : 0 ≤ M') (hRβ : 0 ≤ Rβ)
    (hC₁ : 0 ≤ C₁) (hCm : 0 ≤ Cm)
    (h3 : t ≤ 864 * (Λ * (C₁ * Λ ^ m * M' * Rβ)) + 2592 * (Λ ^ 2 * M' * Rβ)) :
    C₁ * Λ ^ m * M' * Rβ + (t + (C₁ * Λ ^ m * M' * Rβ + Cm * Λ * M' * Rβ)) ≤
      (866 * C₁ + Cm + 2592) * (Λ ^ (m + 2) * M' * Rβ) := by
  have p1 : Λ ^ m ≤ Λ ^ (m + 2) := pow_le_pow_right₀ hΛ (by omega)
  have p2 : Λ * Λ ^ m ≤ Λ ^ (m + 2) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hΛ (by omega)
  have p3 : Λ ≤ Λ ^ (m + 2) := le_self_pow₀ hΛ (by omega)
  have p4 : Λ ^ 2 ≤ Λ ^ (m + 2) := pow_le_pow_right₀ hΛ (by omega)
  have hMR : 0 ≤ M' * Rβ := mul_nonneg hM hRβ
  have q1 := mul_le_mul_of_nonneg_left p1 (mul_nonneg hC₁ hMR)
  have q2 := mul_le_mul_of_nonneg_left p2 (mul_nonneg hC₁ hMR)
  have q3 := mul_le_mul_of_nonneg_left p3 (mul_nonneg hCm hMR)
  have q4 := mul_le_mul_of_nonneg_left p4 hMR
  linarith

end P11

open P11 in
/-- S28, `l:var`, from `Comparison.Stmt`. -/
theorem Averaging.proof_of (hC : Comparison.Stmt) : Averaging.Stmt := by
  intro c hc
  obtain ⟨m₂, m, hC⟩ := hC c hc
  refine ⟨m₂, m + 2, fun M => ?_⟩
  obtain ⟨C₂, C₁, hC₂, hC₁, hC⟩ := hC M
  obtain ⟨Cm, hCm, hMean⟩ := Mean.proof c hc M
  have hκ := hc.κ_pos
  have hκ4 := hc.κ_le
  refine ⟨max C₂ (2 ^ (2 / c.κ)), 2 * (866 * C₁ + Cm + 2592), le_trans hC₂ (le_max_left _ _),
    by linarith, fun Λ P D h α M' hκα hα hM' hR R hRR z => ?_⟩
  have F := facts Growth.proof AverageStationary.proof AverageMeasurable.proof hc h
  have := F.prob
  have hM0 : 0 ≤ M' := zero_le_one.trans hM'
  have hα0 : 0 < α := hκ.trans_le hκα
  have hΛ := F.matrix.one_le
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hΛm : 1 ≤ Λ ^ m₂ := one_le_pow₀ hΛ
  set C₂' := max C₂ (2 ^ (2 / c.κ)) with hC₂'
  have hC₂'0 : 0 ≤ C₂' := le_trans (zero_le_one.trans hC₂) (le_max_left _ _)
  have hC₂R : C₂' ≤ R := le_trans (le_mul_of_one_le_right hC₂'0 hΛm) hRR
  have hR1 : 1 ≤ R := hC₂.trans ((le_max_left _ _).trans hC₂R)
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hRC : C₂ * Λ ^ m₂ ≤ R :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hΛm)) hRR
  obtain ⟨hς0, hς1, _, _, _, h6, _, h8⟩ := Exponents.proof c.κ α hκ hκ4 hκα hα
  set ς := expShort c.κ α with hς
  set β := α + c.κ / 160 with hβ
  set r := R ^ (1 - c.κ / 2) with hr
  set ϱ := R ^ (1 - ς) with hϱ
  have hr1 : 1 ≤ r := Real.one_le_rpow hR1 (by linarith)
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hϱ1 : 1 ≤ ϱ := Real.one_le_rpow hR1 (by linarith)
  have hrR : r ≤ R / 2 := rpow_one_sub_le_half hκ ((le_max_right _ _).trans hC₂R)
  obtain ⟨T, hT⟩ := exists_isLocalSide (mul_pos hΛ0 (one_pos.trans_le hϱ1))
  have hT1 : 1 ≤ T := by
    have h1 : 1 ≤ Λ * ϱ := one_le_mul_of_one_le_of_one_le hΛ hϱ1
    have := hT.2.1
    linarith
  obtain ⟨A, hAm, hAb, hAe⟩ := hC Λ P D h α M' hκα hα hM' hR R T hRC hT
  -- `R'² = R² - r²`
  set R' := √(R ^ 2 - r ^ 2) with hR'
  have hsq : 3 / 4 * R ^ 2 ≤ R ^ 2 - r ^ 2 := by
    have h := pow_le_pow_left₀ hr0.le hrR 2
    rw [div_pow] at h
    linarith only [h]
  have hsq0 : 0 < R ^ 2 - r ^ 2 := lt_of_lt_of_le (by positivity) hsq
  have hR'0 : 0 < R' := Real.sqrt_pos.2 hsq0
  have hR'2 : R' ^ 2 = R ^ 2 - r ^ 2 := Real.sq_sqrt hsq0.le
  have hRR' : √(r ^ 2 + R' ^ 2) = R := by
    rw [hR'2, add_sub_cancel, Real.sqrt_sq hR0.le]
  have hq : IsShape D.q Λ := F.matrix.isShape
  set w : Vec 2 → ℝ := fun y => gauss D.q (R' ^ 2) (z - y) with hw
  have hw0 (y : Vec 2) : 0 ≤ w y := P7.gauss_nonneg hq (pow_pos hR'0 2) _
  have hwm : Measurable w :=
    (P7.continuous_gauss D.q _).measurable.comp (measurable_const.sub measurable_id)
  have hwi : Integrable w := (P7.integrable_gauss hq (pow_pos hR'0 2)).comp_sub_left z
  have hw1 : ∫ y, w y = 1 := by
    simp only [hw]
    rw [integral_sub_left_eq_self (gauss D.q (R' ^ 2)) volume z,
      P7.integral_gauss hq (pow_pos hR'0 2)]
  have hwb (y : Vec 2) : w y ≤ (R ^ 2)⁻¹ := gauss_le_inv_sq hq hR0 (by rw [hR'2]; exact hsq) _
  -- the powers of `R`
  set Rβ := R ^ (-α - c.κ / 160) with hRβ
  have hRβ0 : 0 ≤ Rβ := Real.rpow_nonneg hR0.le _
  have hr2 : (r ^ 2)⁻¹ ≤ Rβ := by
    have e : (r ^ 2)⁻¹ = R ^ (-(2 * (1 - c.κ / 2))) := by
      rw [Real.rpow_neg hR0.le, mul_comm, Real.rpow_mul hR0.le, Real.rpow_two]
    rw [e, hRβ]
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hϱR : ϱ / R = R ^ (-ς) := by
    have e : -ς = (1 - ς) - 1 := by ring
    rw [e, Real.rpow_sub hR0, Real.rpow_one]
  have hϱR1 : ϱ / R ≤ 1 := by
    rw [hϱR]
    exact Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
  have hϱr : ϱ / R * r ^ (-α) ≤ Rβ := by
    rw [hϱR, hr, ← Real.rpow_mul hR0.le, ← Real.rpow_add hR0, hRβ]
    refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
    linarith
  set δ := C₁ * Λ ^ m * M' * Rβ with hδ
  have hC₁0 : 0 ≤ C₁ := zero_le_one.trans hC₁
  have hCm0 : 0 ≤ Cm := zero_le_one.trans hCm
  have hδ0 : 0 ≤ δ := by positivity
  set E := Λ ^ (m + 2) * M' * Rβ with hE
  have hE0 : 0 ≤ E := by positivity
  set K := (866 * C₁ + Cm + 2592) * E with hK
  have hK0 : 0 ≤ K := by positivity
  -- one entry
  set g := 3 * Λ * M' * r ^ (-α) with hg
  set μ₀ := Cm * Λ * M' * Rβ with hμ₀
  set s := 216 * Λ * (ϱ / R) with hs
  have hr0α : 0 ≤ r ^ (-α) := Real.rpow_nonneg hr0.le _
  have hϱR0 : 0 ≤ ϱ / R := div_nonneg (zero_le_one.trans hϱ1) hR0.le
  have hg0 : 0 ≤ g := by positivity
  have hμ0 : 0 ≤ μ₀ := by positivity
  have hs0 : 0 ≤ s := by positivity
  have hsT : (R ^ 2)⁻¹ * T ^ 2 ≤ s ^ 2 := by
    have e : s ^ 2 = (R ^ 2)⁻¹ * (216 * Λ * ϱ) ^ 2 := by
      rw [hs]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hT1) hT.2.2.le 2)
      (inv_nonneg.2 (sq_nonneg R))
  set N := δ + (4 * (δ + g) * s + (δ + μ₀)) with hN
  have hN0 : 0 ≤ N := by positivity
  have hNK : N ≤ K := by
    have h1 : g * (ϱ / R) ≤ 3 * Λ * M' * Rβ := by
      have e : g * (ϱ / R) = 3 * Λ * M' * (ϱ / R * r ^ (-α)) := by rw [hg]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hϱr (by positivity)
    have h2 : (δ + g) * (ϱ / R) ≤ δ + 3 * Λ * M' * Rβ := by
      rw [add_mul]
      exact add_le_add (mul_le_of_le_one_right hδ0 hϱR1) h1
    have h3 : 4 * (δ + g) * s ≤ 864 * (Λ * δ) + 2592 * (Λ ^ 2 * M' * Rβ) := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 864 * Λ)
      rw [hs]
      linarith
    exact total_le hΛ hM0 hRβ0 hC₁0 hCm0 h3
  have hentry (j i : Fin 2) : MemLp (Dm D R z j i) 2 P ∧
      ∫ a, Dm D R z j i a ^ 2 ∂P ≤ K ^ 2 := by
    have hBloc : IsLocalField T fun y a => A y a j i - D.sbar j i :=
      isLocalField_entry_sub (fun k => hAm k j i) _
    have hDL (y : Vec 2) := memLp_Dm F hM0 hR hr1 y j i
    have hsg (a : CoeffSpace 2) : Integrable (fun y => w y * Dm D r y j i a) ∧
        Dm D R z j i a = ∫ y, w y * Dm D r y j i a := by
      have h1 := Dm_semigroup F hr0 hR'0 z j i a
      rw [hRR'] at h1
      exact h1
    have hHe (y : Vec 2) : eLpNorm (fun a => Dm D r y j i a - (A y a j i - D.sbar j i)) 2 P ≤
        ENNReal.ofReal δ := by
      have hm : AEStronglyMeasurable (fun a => Dm D r y j i a - (A y a j i - D.sbar j i)) P :=
        (hDL y).1.aestronglyMeasurable.sub
          (hBloc.measurable.comp measurable_prodMk_left).aestronglyMeasurable
      refine le_trans (eLpNorm_mono_ae hm ?_) (hAe y)
      filter_upwards [F.ae_mem] with a ha
      have e : (A y a - D.sbar - D.Dev r y a) j i =
          -(Dm D r y j i a - (A y a j i - D.sbar j i)) := by
        simp only [Dm, Set.indicator_of_mem ha, Matrix.sub_apply]
        ring
      have h := abs_apply_le_opNorm (A y a - D.sbar - D.Dev r y a) j i
      rw [e, abs_neg] at h
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ opNorm _ from norm_nonneg _)]
      exact h
    have hGe (y : Vec 2) : eLpNorm (Dm D r y j i) 2 P ≤ ENNReal.ofReal g :=
      eLpNorm_two_le_of_sq (hDL y).1 hg0 (hDL y).2
    have hmean (y : Vec 2) : |∫ a, Dm D r y j i a ∂P| ≤ μ₀ := by
      have h1 := (hMean Λ P D h α M' hα0 (by linarith) hM' hR r y j i hr1).2
      have h2 : ∫ a, Dm D r y j i a ∂P = ∫ a, D.Dev r y a j i ∂P :=
        integral_congr_ae (Dm_ae F r y j i)
      rw [h2]
      exact h1.trans (mul_le_mul_of_nonneg_left hr2 (by positivity))
    have hnorm : eLpNorm (Dm D R z j i) 2 P ≤ ENNReal.ofReal K :=
      (eLpNorm_average_le F hT1 hBloc (measurable_Dm F hr0 j i) (fun y => (hDL y).1)
        (Kb := 3 * Λ) (fun y a => (abs_apply_le_opNorm (A y a - D.sbar) j i).trans (hAb y a))
        hwm hw0 hwi hw1 hwb (Z := Dm D R z j i) (fun a => (hsg a).1) (fun a => (hsg a).2)
        hδ0 hg0 hμ0 hs0 hHe hGe hmean hsT).trans (ENNReal.ofReal_le_ofReal hNK)
    have hL : MemLp (Dm D R z j i) 2 P := hnorm.trans_lt ENNReal.ofReal_lt_top
    exact ⟨hL, integral_sq_le_of_eLpNorm_le hL hK0 hnorm⟩
  -- the operator norm
  have hfin := eLpNorm_opNorm_le (A := fun a => D.Dev R z a) (X := fun j i => Dm D R z j i)
    (μ := P) (fun j i => (hentry j i).1) (fun j i => (Dm_ae F R z j i).symm)
    (B := 2 * K) (by positivity) (by
      have e : (2 * K) ^ 2 = K ^ 2 + K ^ 2 + (K ^ 2 + K ^ 2) := by ring
      rw [e]
      simp only [Fin.sum_univ_two]
      exact add_le_add (add_le_add (hentry 0 0).2 (hentry 0 1).2)
        (add_le_add (hentry 1 0).2 (hentry 1 1).2))
  refine hfin.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [hK, hE]
  ring

end HDHC.Plane
