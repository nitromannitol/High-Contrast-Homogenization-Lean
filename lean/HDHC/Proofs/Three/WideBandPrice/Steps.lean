module

public import HDHC.Proofs.Exterior.BandPrice.Final
public import HDHC.Proofs.Exterior.TrialPrices
public import HDHC.Proofs.Three.WideBandPrice.Levels

/-!
# The steps of the price of the band

Helper of `WideBandPrice.Stmt`: the coordinates of the lower levels against the chart `l A_U` of the
band, the moments of the loads, the derivatives of the load in these coordinates and the bounds of
the two pairs of the trial. With `a = w_U l / S_U` the flat pair costs `(U^{β+1/2} + a) S_U / l ≲
w_U`, and the sampling error costs `a U (S_U / l) l^{-2} ≲ w_U`.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC.H14

open X8

variable {d n : ℕ} {S : Type}

/-! ## The chart of the band -/

/-- The coordinates of a lower level are bounded against the chart `l A_U` of the band, at the
lengths `l ≥ S_U`. -/
theorem chart_le {F G : Level d n S} {C E β e K l : ℝ} (hK : 1 < K) (hl : 0 < l)
    (hF : F.A.PosDef) (hS : 0 < F.radius β e E K) (hGr : RedBounds C E β e K F G)
    (hβ : 0 ≤ β) (hGU : G.U ≤ F.U) (hG0 : 0 ≤ G.U) (hF0 : 0 < F.U)
    (hlS : F.radius β e E K ≤ l) :
    opNorm ((l • F.A)⁻¹ * G.L β e E K) ≤ (2 * K) ^ (2 * C) := by
  have h2K0 : 0 < 2 * K := by linarith
  set SF := F.radius β e E K with hSF
  set SG := G.radius β e E K with hSG
  have hFL : (F.L β e E K)⁻¹ = SF⁻¹ • F.A⁻¹ :=
    inv_smul_matrix hF.det_pos.ne' hS.ne'
  have e1 : (l • F.A)⁻¹ * G.L β e E K = (SF / l) • ((F.L β e E K)⁻¹ * G.L β e E K) := by
    rw [inv_smul_matrix hF.det_pos.ne' hl.ne', hFL, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
    congr 1
    field_simp
  have hP : 0 ≤ (2 * K) ^ C := Real.rpow_nonneg h2K0.le _
  have hGS : SG ≤ (2 * K) ^ C * SF := by
    refine hGr.radius_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hP ?_) hS.le)
    exact Real.rpow_le_one (div_nonneg hG0 hF0.le) ((div_le_one hF0).2 hGU) hβ
  have h1 : opNorm ((F.L β e E K)⁻¹ * G.L β e E K) ≤ (2 * K) ^ (2 * C) := by
    refine hGr.L_le.trans ?_
    rw [two_mul C, Real.rpow_add h2K0]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hS).2 hGS) hP
  rw [e1, CompactK1.opNorm_smul_of_nonneg (div_nonneg hS.le hl.le)]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hl).2 hlS)).trans h1

/-! ## The moments of a load -/

/-- The mean and the higher moment of a price of a derivative which the size of the band bounds. -/
theorem face_moments {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {g Y : Ω → ℝ≥0∞}
    (hY : Measurable Y) {p K U c0 Cs Cx Ch M δ A f : ℝ} (hp : 1 ≤ p) (hK : 1 < K) (hU : 1 ≤ U)
    (hδ : 0 ≤ δ) (hc0 : 0 ≤ c0) (hCs : 0 ≤ Cs) (hcx : c0 ≤ (2 * K) ^ (Cx - Cs))
    (hCh : 0 ≤ Ch) (hA : 0 ≤ A) (hf : 0 ≤ f)
    (hfA : (2 * K * U) ^ (-(2 * M)) * f ≤ A) (hg : ∀ᵐ o ∂Q, g o ≤ ENNReal.ofReal c0 * Y o ^ 2)
    (h2 : ∫⁻ o, Y o ^ 2 ∂Q ≤ lossFactor K U Cs δ * ENNReal.ofReal A)
    (h2p : ∫⁻ o, (Y o ^ 2) ^ p ∂Q ≤ ENNReal.ofReal ((2 * K * U) ^ Ch) * ENNReal.ofReal f ^ p) :
    ∫⁻ o, g o ∂Q ≤ ENNReal.ofReal ((2 * K) ^ Cx * U ^ δ * A) ∧
      lqNorm p g Q ≤
        ENNReal.ofReal ((2 * K * U) ^ (Ch + 2 * M) * ((2 * K) ^ Cx * U ^ δ * A)) := by
  have hp0 : 0 < p := by linarith
  have hU0 : 0 < U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hZ0 : 0 < 2 * K * U := mul_pos h2K0 hU0
  have hZ1 : 1 ≤ 2 * K * U := one_le_mul_of_one_le_of_one_le h2K hU
  have hUZ : U ≤ 2 * K * U := le_mul_of_one_le_left hU0.le h2K
  have hUδ : 0 ≤ U ^ δ := Real.rpow_nonneg hU0.le _
  have hcCs : c0 * (2 * K) ^ Cs ≤ (2 * K) ^ Cx := by
    refine (mul_le_mul_of_nonneg_right hcx (Real.rpow_nonneg h2K0.le _)).trans_eq ?_
    rw [← Real.rpow_add h2K0, sub_add_cancel]
  constructor
  · refine (lintegral_mono_ae hg).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right h2 _).trans ?_
    unfold lossFactor
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _) hUδ),
      ← ENNReal.ofReal_mul hc0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcCs hUδ) hA
  · unfold lqNorm
    have h3 : ∫⁻ o, g o ^ p ∂Q ≤ ENNReal.ofReal c0 ^ p * ∫⁻ o, (Y o ^ 2) ^ p ∂Q := by
      rw [← lintegral_const_mul _ ((hY.pow_const 2).pow_const p)]
      refine lintegral_mono_ae ?_
      filter_upwards [hg] with o ho
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      exact ENNReal.rpow_le_rpow ho hp0.le
    have h4 : (∫⁻ o, g o ^ p ∂Q) ^ (1 / p) ≤
        ENNReal.ofReal (c0 * ((2 * K * U) ^ Ch * f)) := by
      refine (ENNReal.rpow_le_rpow (h3.trans (mul_le_mul_right h2p _))
        (by positivity)).trans ?_
      have hq : 0 ≤ 1 / p := by positivity
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ hq,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
        ENNReal.rpow_one, ENNReal.ofReal_mul hc0,
        ENNReal.ofReal_mul (Real.rpow_nonneg hZ0.le _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hZ0.le _) hq, ← Real.rpow_mul hZ0.le]
      refine mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le hZ1 ?_)) _) _
      rw [mul_one_div]
      exact div_le_self hCh hp
    refine h4.trans (ENNReal.ofReal_le_ofReal ?_)
    have h5 : f ≤ (2 * K * U) ^ (2 * M) * A := by
      have h6 : f = (2 * K * U) ^ (2 * M) * ((2 * K * U) ^ (-(2 * M)) * f) := by
        rw [← mul_assoc, ← Real.rpow_add hZ0, add_neg_cancel, Real.rpow_zero, one_mul]
      calc f = (2 * K * U) ^ (2 * M) * ((2 * K * U) ^ (-(2 * M)) * f) := h6
        _ ≤ (2 * K * U) ^ (2 * M) * A :=
          mul_le_mul_of_nonneg_left hfA (Real.rpow_nonneg hZ0.le _)
    have h7 : c0 ≤ (2 * K) ^ Cx * U ^ δ := by
      refine hcx.trans ((Real.rpow_le_rpow_of_exponent_le h2K
        (show Cx - Cs ≤ Cx by linarith)).trans ?_)
      exact le_mul_of_one_le_right (Real.rpow_nonneg h2K0.le _) (Real.one_le_rpow hU hδ)
    have h8 := mul_le_mul h7 (mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hZ0.le Ch))
      (mul_nonneg (Real.rpow_nonneg hZ0.le _) hf)
      (mul_nonneg (Real.rpow_nonneg h2K0.le _) hUδ)
    refine h8.trans_eq ?_
    rw [Real.rpow_add hZ0 Ch]
    ring

/-! ## The derivatives of the load in the coordinates of the lower levels -/

theorem form_smul [MeasurableSpace S] {V : CellEnv d S} {c : ℝ} {F : Level d n S}
    (hF : IsLevel V c F) (t : ℝ) (v : BlockVec d) : F.form (t • v) = t ^ 2 * F.form v := by
  have e : formMap F ((t • v).1, (t • v).2) = t • formMap F (v.1, v.2) := by
    rw [← map_smul]
  rw [form_eq hF, form_eq hF, e, Prod.smul_fst, Prod.smul_snd, CompactK1.vecNormSq_smul,
    CompactK1.vecNormSq_smul]
  ring

/-- The price form of a derivative of the load in coordinates that are at most `lam` times the chart
of the band. -/
theorem form_load_le [MeasurableSpace S] {V : CellEnv d S} {c : ℝ} {F : Level d n S}
    (hF : IsLevel V c F) {χ : Vec d → ℝ} {B M : Mat d} {l κ lam : ℝ} {Φ : Vec d → ℝ}
    {J : Vec d → Vec d} (h : BandData F χ B l κ Φ J) (hdiv : ∀ x, divergence J x = 0)
    (hκ : 1 ≤ κ) {z₀ : Fin d → ℤ} {L : ℕ} {ar : ℝ} {M' : ℕ → ℝ} {r ρ' : Vec d → ℝ}
    (hr : IsRamp z₀ L ar M' r) (hρ' : ρ' = fun y => r y - 1) (har : 0 < ar)
    (hAr : ∀ v : Vec d, ‖(l • B) *ᵥ v‖ ≤ d * ar * ‖v‖)
    (hAe : ∀ i, ‖F.A *ᵥ Pi.single i 1‖ ≤ ar / l) (hlam : 1 ≤ lam)
    (hM : opNorm ((l • B)⁻¹ * M) ≤ lam)
    {N k : ℕ} (hk : k ≤ N) (j : Fin k → Fin d) {x : Vec d} {Y : ℝ≥0∞} (hY : Y ≠ ⊤)
    (hcb : CellBound χ (l • B) (bandMat B l) N (formField F Φ J) x Y.toReal) :
    ENNReal.ofReal (F.form (coordDeriv M j (fun y => bandLoad F χ B l Φ J ρ' y) x)) ≤
      ENNReal.ofReal (lam ^ (2 * N) * (2 * d * bandConst d N M' ^ 2 * κ ^ 2)) * Y ^ 2 := by
  have hlam0 : 0 < lam := by linarith
  have hρs : ContDiff ℝ ∞ ρ' := by
    rw [hρ']
    exact hr.contDiff.sub contDiff_const
  set M₀ : Mat d := lam⁻¹ • M with hM₀
  have hMM : M = lam • M₀ := by rw [hM₀, smul_inv_smul₀ hlam0.ne']
  have hM1 : ∀ i, ‖((l • B)⁻¹ * M₀) *ᵥ Pi.single i 1‖ ≤ 1 := by
    intro i
    have h1 : vecNormSq (Pi.single i (1 : ℝ) : Vec d) = 1 := by
      simp [vecNormSq, vecDot, Pi.single_apply]
    have h2 := sqrt_vecNormSq_le_opNorm ((l • B)⁻¹ * M₀) (Pi.single i 1)
    rw [h1, Real.sqrt_one, mul_one] at h2
    refine (norm_le_sqrt_vecNormSq' _).trans (h2.trans ?_)
    rw [hM₀, Matrix.mul_smul, CompactK1.opNorm_smul_of_nonneg (inv_nonneg.2 hlam0.le),
      inv_mul_eq_div, div_le_one hlam0]
    exact hM
  have hLd : IsUnit (l • B).det := isUnit_iff_ne_zero.2 (h.posB.smul h.l_pos).det_pos.ne'
  have hxx : x ∈ cellAt x := by
    rw [mem_cellAt, sub_self]
    intro i
    simp
  have h1 := bdd_ramp_load h hdiv hκ hr har hAr hAe hcb hxx
  rw [← hρ'] at h1
  have h2 := form_coordDeriv_le hF hLd hM1 (b := fun y => bandLoad F χ B l Φ J ρ' y)
    (h.contDiff_load_fst hρs) (h.contDiff_load_snd hρs) hk j h1
  have hbs : ContDiff ℝ ∞ fun y => bandLoad F χ B l Φ J ρ' y :=
    (h.contDiff_load_fst hρs).prodMk (h.contDiff_load_snd hρs)
  have h3 : F.form (coordDeriv M j (fun y => bandLoad F χ B l Φ J ρ' y) x) ≤
      lam ^ (2 * N) * (2 * d * (bandConst d N M' * κ * Y.toReal) ^ 2) := by
    rw [hMM, coordDeriv_smul_matrix lam M₀ j hbs, form_smul hF, ← pow_mul, mul_comm k]
    refine mul_le_mul (pow_le_pow_right₀ hlam (by omega)) h2 ?_ (pow_nonneg hlam0.le _)
    exact Level.form_nonneg hF _
  refine (ENNReal.ofReal_le_ofReal h3).trans_eq ?_
  have e1 : lam ^ (2 * N) * (2 * (d : ℝ) * (bandConst d N M' * κ * Y.toReal) ^ 2) =
      lam ^ (2 * N) * (2 * d * bandConst d N M' ^ 2 * κ ^ 2) * Y.toReal ^ 2 := by ring
  have h0 : (0 : ℝ) ≤ lam ^ (2 * N) * (2 * d * bandConst d N M' ^ 2 * κ ^ 2) :=
    mul_nonneg (pow_nonneg hlam0.le _) (by positivity)
  rw [e1, ENNReal.ofReal_mul h0, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hY]

/-! ## The bounds of the two pairs -/

/-- The bound of the flat pair: the length `2 a + 1` of the load, `a = w l / S`, is paid by the
factor `S / l` of the second moments. -/
theorem face_bound {K U δ Cbig CF Cx w P l SF f Lp : ℝ} (hK : 1 < K) (hU : 1 ≤ U)
    (hf : 0 ≤ f) (hLp : 0 ≤ Lp) (hS : 0 < SF) (hl : SF ≤ l) (hP : P ≤ w) (hw : 1 ≤ w)
    (hP0 : 0 ≤ P) (hC : CF + Cx + 2 ≤ Cbig) (hδ : 0 ≤ δ) :
    lossFactor K U CF (δ / 4) * ENNReal.ofReal
        ((P + (2 * (w * (l / SF)) + 1) * U / U) *
          ((2 * K) ^ Cx * U ^ (δ / 4) * (SF / l * f)) * Lp) ≤
      lossFactor K U Cbig δ * ENNReal.ofReal (w * f * Lp) := by
  have hU0 : 0 < U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hl0 : 0 < l := lt_of_lt_of_le hS hl
  have hw0 : 0 ≤ w := by linarith
  have hq0 : 0 ≤ SF / l := div_nonneg hS.le hl0.le
  have hq1 : SF / l ≤ 1 := (div_le_one hl0).2 hl
  have h1 : (P + (2 * (w * (l / SF)) + 1) * U / U) * (SF / l) ≤ 4 * w := by
    have e : (P + (2 * (w * (l / SF)) + 1) * U / U) * (SF / l) =
        (P + 1) * (SF / l) + 2 * w := by
      have hS' : SF ≠ 0 := hS.ne'
      have hl' : l ≠ 0 := hl0.ne'
      field_simp
      ring
    rw [e]
    have h2 : (P + 1) * (SF / l) ≤ P + 1 := mul_le_of_le_one_right (by linarith) hq1
    linarith
  have h4K : (4 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  unfold lossFactor
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _)
      (Real.rpow_nonneg hU0.le _)),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _)
      (Real.rpow_nonneg hU0.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  set Q : ℝ := f * Lp with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg hf hLp
  have hA : 0 ≤ (2 * K) ^ CF := Real.rpow_nonneg h2K0.le _
  have hB : 0 ≤ (2 * K) ^ Cx := Real.rpow_nonneg h2K0.le _
  have hT : 0 ≤ U ^ (δ / 4) := Real.rpow_nonneg hU0.le _
  have e1 : (2 * K) ^ CF * U ^ (δ / 4) *
        ((P + (2 * (w * (l / SF)) + 1) * U / U) *
          ((2 * K) ^ Cx * U ^ (δ / 4) * (SF / l * f)) * Lp) =
      ((2 * K) ^ CF * (2 * K) ^ Cx) * (U ^ (δ / 4) * U ^ (δ / 4)) *
        (((P + (2 * (w * (l / SF)) + 1) * U / U) * (SF / l)) * Q) := by
    rw [hQ]
    ring
  have e2 : U ^ (δ / 4) * U ^ (δ / 4) = U ^ (δ / 2) := by
    rw [← Real.rpow_add hU0]
    ring_nf
  have h5 : (2 * K) ^ CF * (2 * K) ^ Cx * (2 * K) ^ (2 : ℝ) ≤ (2 * K) ^ Cbig := by
    rw [← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
    exact Real.rpow_le_rpow_of_exponent_le h2K hC
  rw [e1, e2]
  have h7 : U ^ (δ / 2) ≤ U ^ δ := Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  have h8 : ((P + (2 * (w * (l / SF)) + 1) * U / U) * (SF / l)) * Q ≤
      (2 * K) ^ (2 : ℝ) * (w * Q) := by
    refine (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right h4K hw0))
      hQ0).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_left h8 (mul_nonneg (mul_nonneg hA hB)
    (Real.rpow_nonneg hU0.le _))).trans ?_
  have e3 : (2 * K) ^ CF * (2 * K) ^ Cx * U ^ (δ / 2) * ((2 * K) ^ (2 : ℝ) * (w * Q)) =
      ((2 * K) ^ CF * (2 * K) ^ Cx * (2 * K) ^ (2 : ℝ)) * U ^ (δ / 2) * (w * Q) := by ring
  have e4 : (2 * K) ^ Cbig * U ^ δ * (w * f * Lp) = (2 * K) ^ Cbig * U ^ δ * (w * Q) := by
    rw [hQ]
    ring
  rw [e3, e4]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h5 h7 (Real.rpow_nonneg hU0.le _)
    (Real.rpow_nonneg h2K0.le _)) (mul_nonneg hw0 hQ0)

/-- The bound of the sampling error. -/
theorem sample_bound {K U δ Cbig Cs Cm e k Cb l SF w f Lp : ℝ} {d T : ℕ} (hK : 1 < K)
    (hU : 1 ≤ U) (hδ : 0 ≤ δ) (hf : 0 ≤ f) (hLp : 0 ≤ Lp) (hk : 0 ≤ k) (hS : 1 ≤ SF)
    (hSl : SF ≤ l) (hUl : U ≤ l ^ 2) (hw : 1 ≤ w)
    (hT : (T : ℝ) ≤ 2 * d * (2 * (w * (l / SF)) + 3) * Lp)
    (hC : 60 * d ^ 6 * k * Cb ^ 2 + 2 * Cm + e + Cs ≤ Cbig) :
    (T : ℝ≥0∞) * (ENNReal.ofReal (6 * d ^ 5 * k * Cb ^ 2 * 1 ^ 2 * ((2 * K) ^ Cm) ^ 2 *
          ((2 * K) ^ e * U) / l ^ 2) *
        (lossFactor K U Cs (δ / 4) * ENNReal.ofReal (SF / l * f))) ≤
      lossFactor K U Cbig δ * ENNReal.ofReal (w * f * Lp) := by
  have hU0 : 0 < U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hS0 : 0 < SF := by linarith
  have hl0 : 0 < l := lt_of_lt_of_le hS0 hSl
  have hw0 : 0 ≤ w := by linarith
  have hq0 : 0 ≤ SF / l := div_nonneg hS0.le hl0.le
  have hq1 : SF / l ≤ 1 := (div_le_one hl0).2 hSl
  set c3 : ℝ := 6 * d ^ 5 * k * Cb ^ 2 * 1 ^ 2 * ((2 * K) ^ Cm) ^ 2 *
    ((2 * K) ^ e * U) / l ^ 2 with hc3
  have hc30 : 0 ≤ c3 := by
    have h1 : 0 ≤ (2 * K) ^ e := Real.rpow_nonneg h2K0.le _
    positivity
  unfold lossFactor
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _)
      (Real.rpow_nonneg hU0.le _)), ← ENNReal.ofReal_mul hc30,
    ← ENNReal.ofReal_natCast T, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _)
      (Real.rpow_nonneg hU0.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  set c4 : ℝ := 60 * d ^ 6 * k * Cb ^ 2 with hc4
  have hc40 : 0 ≤ c4 := by positivity
  set Q : ℝ := f * Lp with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg hf hLp
  have hA : 0 ≤ ((2 * K) ^ Cm) ^ 2 * (2 * K) ^ e * (2 * K) ^ Cs :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg h2K0.le _))
      (Real.rpow_nonneg h2K0.le _)
  have hTd : 0 ≤ U ^ (δ / 4) := Real.rpow_nonneg hU0.le _
  -- the factor of the lengths
  have h1 : (2 * (w * (l / SF)) + 3) * (SF / l) * (U / l ^ 2) ≤ 5 * w := by
    have e1 : (2 * (w * (l / SF)) + 3) * (SF / l) = 2 * w + 3 * (SF / l) := by
      have hS' : SF ≠ 0 := hS0.ne'
      have hl' : l ≠ 0 := hl0.ne'
      field_simp
    have h2 : U / l ^ 2 ≤ 1 := (div_le_one (pow_pos hl0 2)).2 hUl
    have h3 : 2 * w + 3 * (SF / l) ≤ 5 * w := by linarith
    rw [e1]
    exact (mul_le_of_le_one_right (add_nonneg (by linarith) (by linarith)) h2).trans h3
  have hc3' : 0 ≤ c3 * ((2 * K) ^ Cs * U ^ (δ / 4) * (SF / l * f)) :=
    mul_nonneg hc30 (mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _) hTd)
      (mul_nonneg hq0 hf))
  refine (mul_le_mul_of_nonneg_right hT hc3').trans ?_
  have e2 : 2 * (d : ℝ) * (2 * (w * (l / SF)) + 3) * Lp *
        (c3 * ((2 * K) ^ Cs * U ^ (δ / 4) * (SF / l * f))) =
      12 * d ^ 6 * k * Cb ^ 2 * (((2 * K) ^ Cm) ^ 2 * (2 * K) ^ e * (2 * K) ^ Cs) *
        U ^ (δ / 4) * ((2 * (w * (l / SF)) + 3) * (SF / l) * (U / l ^ 2)) * Q := by
    rw [hc3, hQ]
    ring
  rw [e2]
  have h4 : 12 * d ^ 6 * k * Cb ^ 2 * (((2 * K) ^ Cm) ^ 2 * (2 * K) ^ e * (2 * K) ^ Cs) *
        U ^ (δ / 4) * ((2 * (w * (l / SF)) + 3) * (SF / l) * (U / l ^ 2)) * Q ≤
      12 * d ^ 6 * k * Cb ^ 2 * (((2 * K) ^ Cm) ^ 2 * (2 * K) ^ e * (2 * K) ^ Cs) *
        U ^ (δ / 4) * (5 * w) * Q := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 ?_) hQ0
    exact mul_nonneg (mul_nonneg (by positivity) hA) hTd
  refine h4.trans ?_
  have e3 : 12 * d ^ 6 * k * Cb ^ 2 * (((2 * K) ^ Cm) ^ 2 * (2 * K) ^ e * (2 * K) ^ Cs) *
        U ^ (δ / 4) * (5 * w) * Q =
      c4 * (((2 * K) ^ Cm) ^ 2 * (2 * K) ^ e * (2 * K) ^ Cs) * U ^ (δ / 4) * (w * Q) := by
    rw [hc4]
    ring
  have e4 : (2 * K) ^ Cbig * U ^ δ * (w * f * Lp) = (2 * K) ^ Cbig * U ^ δ * (w * Q) := by
    rw [hQ]
    ring
  rw [e3, e4]
  refine mul_le_mul_of_nonneg_right (mul_le_mul ?_
    (Real.rpow_le_rpow_of_exponent_le hU (by linarith)) hTd (Real.rpow_nonneg h2K0.le _))
    (mul_nonneg hw0 hQ0)
  have h5 : c4 ≤ (2 * K) ^ c4 := X6.le_two_mul_rpow hK.le hc40
  have h6 : (2 * K) ^ c4 * (((2 * K) ^ Cm) ^ 2 * (2 * K) ^ e * (2 * K) ^ Cs) =
      (2 * K) ^ (c4 + 2 * Cm + e + Cs) := by
    rw [← Real.rpow_natCast ((2 * K) ^ Cm), ← Real.rpow_mul h2K0.le,
      ← Real.rpow_add h2K0, ← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
    congr 1
    push_cast
    ring
  refine (mul_le_mul_of_nonneg_right h5 hA).trans ?_
  rw [h6]
  exact Real.rpow_le_rpow_of_exponent_le h2K hC

end HDHC.H14
