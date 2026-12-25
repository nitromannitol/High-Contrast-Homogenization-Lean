module

public import HDHC.Statements.Exterior.ThinScales
import HDHC.Proofs.Closing.Walk
import HDHC.Proofs.Compact.EarlierDecay.Matrices
import HDHC.Proofs.Compact.ShapeAxioms.Forms
import HDHC.Proofs.Compact.TailFour.Kernel
import HDHC.Proofs.Three.DeterminantRatio.LevelComparison
import HDHC.Proofs.Walk.GlobalNetwork
import HDHC.Proofs.Exterior.ThinProposition

/-!
# The scales of Section 10

Proof of `ThinScales.Stmt`, Lemma E33 and the bounds for the slope that follow it.

The bounds (6.22) for `M_U` and the comparison of the mean matrices of a level and a reduction
replace the constants `C_K` of the text.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

namespace ExtE

/-- The mean matrix in the basis of its eigenvectors. -/
private theorem diagonal_forms {M : Mat 4} {e : Fin 4 → Vec 4} {ev : Fin 4 → ℝ}
    (ho : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0)
    (he : ∀ i, M *ᵥ e i = ev i • e i) :
    M.det = ∏ i, ev i ∧ ∀ w : Vec 4, ∃ c : Vec 4, (∀ i, c i = vecDot (e i) w) ∧
      vecNormSq w = ∑ i, c i ^ 2 ∧ w ⬝ᵥ (M *ᵥ w) = ∑ i, ev i * c i ^ 2 ∧
      vecNormSq (M *ᵥ w) = ∑ i, (ev i * c i) ^ 2 := by
  set Q : Mat 4 := Matrix.of fun a i => e i a with hQ
  have hQQ : Qᵀ * Q = 1 := by
    ext i j
    rw [Matrix.one_apply, ← ho i j]
    rfl
  have hQQ' : Q * Qᵀ = 1 := mul_eq_one_comm.1 hQQ
  have hMQ : M * Q = Q * diagonal ev := by
    ext a i
    rw [mul_diagonal]
    have h := congrFun (he i) a
    rw [Pi.smul_apply, smul_eq_mul, mul_comm] at h
    exact h
  have hM : M = Q * diagonal ev * Qᵀ := by
    rw [← hMQ, Matrix.mul_assoc, hQQ', Matrix.mul_one]
  have hiso : ∀ u : Vec 4, (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ u := by
    intro u
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQQ, one_mulVec]
  have hsum : ∀ u : Vec 4, u ⬝ᵥ u = ∑ i, u i ^ 2 := fun u =>
    Finset.sum_congr rfl fun i _ => (sq (u i)).symm
  constructor
  · calc M.det = (Q * diagonal ev * Qᵀ).det := by rw [← hM]
      _ = (Q * Qᵀ).det * ∏ i, ev i := by
        rw [det_mul, det_mul, det_diagonal, det_mul]; ring
      _ = ∏ i, ev i := by rw [hQQ', det_one, one_mul]
  · intro w
    set c : Vec 4 := Qᵀ *ᵥ w with hc
    have hQc : Q *ᵥ c = w := by rw [hc, mulVec_mulVec, hQQ', one_mulVec]
    have hMw : M *ᵥ w = Q *ᵥ (diagonal ev *ᵥ c) := by
      rw [hc, mulVec_mulVec, mulVec_mulVec, ← hM]
    refine ⟨c, fun i => rfl, ?_, ?_, ?_⟩
    · rw [CompactK1.vecNormSq_eq_dotProduct', ← hsum, ← hiso c, hQc]
    · rw [hMw, dotProduct_mulVec, ← mulVec_transpose, ← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_diagonal]; ring
    · rw [CompactK1.vecNormSq_eq_dotProduct', hMw, hiso, hsum]
      exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]

/-- `‖M‖ ≤ t` if the form of a positive matrix `M` is at most `t`. -/
private theorem opNorm_le_of_form {M : Mat 4} (hM : M.PosSemidef) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ w : Vec 4, w ⬝ᵥ (M *ᵥ w) ≤ t * vecNormSq w) : opNorm M ≤ t := by
  have hA : opNorm (psdSqrt M) ≤ √t := by
    refine CompactK1.opNorm_le_of_sq (Real.sqrt_nonneg t) fun w => ?_
    rw [CompactK1.vecNormSq_psdSqrt hM, Real.sq_sqrt ht]
    exact h w
  have hmul : opNorm M ≤ opNorm (psdSqrt M) * opNorm (psdSqrt M) := by
    have h2 : opNorm (psdSqrt M * psdSqrt M) ≤ opNorm (psdSqrt M) * opNorm (psdSqrt M) := by
      unfold opNorm
      rw [map_mul]
      exact norm_mul_le _ _
    rwa [psdSqrt_mul_self hM] at h2
  refine hmul.trans ?_
  calc opNorm (psdSqrt M) * opNorm (psdSqrt M) ≤ √t * √t :=
        mul_le_mul hA hA (norm_nonneg _) (Real.sqrt_nonneg t)
    _ = t := Real.mul_self_sqrt ht

/-- `n_t` is at least `U^{(1+α)/2}` and at most `√2 U^{(1+α)/2}`. -/
private theorem time_bounds {U t a : ℝ} (hU : 1 ≤ U) (h1 : U ^ (2 + a) ≤ t)
    (h2 : t ≤ 2 * U ^ (2 + a)) :
    U ^ ((1 + a) / 2) ≤ √(t / U) ∧ √(t / U) ≤ √2 * U ^ ((1 + a) / 2) := by
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hsplit : U ^ (2 + a) = U ^ (1 + a) * U := by
    rw [← Real.rpow_add_one hU0.ne']; congr 1; ring
  have hroot : √(U ^ (1 + a)) = U ^ ((1 + a) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hU0.le]; congr 1; ring
  rw [← hroot, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_⟩
  · rw [le_div_iff₀ hU0, ← hsplit]; exact h1
  · rw [div_le_iff₀ hU0, mul_assoc, ← hsplit]; exact h2

/-- `A ≤ (2K)^C` if `2A ≤ C`. -/
private theorem le_two_mul_rpow {K A C : ℝ} (hK : 1 < K) (hA : 0 ≤ A) (hC : 2 * A ≤ C) :
    A ≤ (2 * K) ^ C :=
  (const_le_power hK hA).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hC)

/-- `|f₀| ≤ D_f`. -/
private theorem abs_datum_le {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)
    (hU : 1 ≤ D.F.U) (ht : 0 < D.t) (_hM : D.F.M.PosSemidef)
    (hp : vecNormSq (D.F.A *ᵥ D.p) ≤ D.F.U) (x : Contact 4 n) :
    |D.datum x| ≤ D.datumBound := by
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU
  have hDf : 0 ≤ D.datumBound := by unfold ThinData.datumBound; positivity
  unfold ThinData.datum
  split_ifs with hx
  swap
  · rwa [abs_zero]
  obtain ⟨w, hw, hxw⟩ := hx
  set r : ℝ := 2 * D.F.U ^ (2 * Exterior.tau) * D.timeLength with hr
  have hr0 : 0 ≤ r := by unfold ThinData.timeLength at hr; rw [hr]; positivity
  have hsub : x.point - D.x₀ = r • (D.F.A *ᵥ w) := by
    rw [hxw, add_sub_cancel_left, smul_mulVec]
  have hdot : vecDot D.p (D.F.A *ᵥ w) = vecDot (D.F.A *ᵥ D.p) w := by
    have hA : D.F.Aᵀ = D.F.A := psdSqrt_transpose D.F.M
    rw [vecDot_eq_dotProduct, vecDot_eq_dotProduct, dotProduct_mulVec]
    conv_rhs => rw [← hA, mulVec_transpose]
  have hcs : |vecDot D.p (D.F.A *ᵥ w)| ≤ √D.F.U := by
    refine Real.abs_le_sqrt ?_
    rw [hdot]
    refine (vecDot_sq_le _ _).trans ?_
    calc vecNormSq (D.F.A *ᵥ D.p) * vecNormSq w ≤ D.F.U * 1 :=
          mul_le_mul hp hw.le (CompactK1.vecNormSq_nonneg' w) hU0.le
      _ = D.F.U := mul_one _
  have hlin : vecDot D.p (r • (D.F.A *ᵥ w)) = r * vecDot D.p (D.F.A *ᵥ w) := by
    rw [vecDot_eq_dotProduct, vecDot_eq_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [hsub, hlin, abs_mul, abs_of_nonneg hr0]
  refine (mul_le_mul_of_nonneg_left hcs hr0).trans (le_of_eq ?_)
  have hroot : D.timeLength * √D.F.U = √D.t := by
    rw [ThinData.timeLength, ← Real.sqrt_mul (div_nonneg ht.le hU0.le),
      div_mul_cancel₀ _ hU0.ne']
  rw [hr, ThinData.datumBound, ← hroot]
  ring

private theorem det_psdSqrt_pos {M : Mat 4} (hM : M.PosDef) : 0 < (psdSqrt M).det := by
  have h1 : (psdSqrt M).det ^ 2 = M.det := by
    rw [sq, ← det_mul, psdSqrt_mul_self hM.posSemidef]
  refine lt_of_le_of_ne (psdSqrt_posSemidef M).det_nonneg fun h0 => ?_
  rw [← h0] at h1
  exact hM.det_pos.ne' (by rw [← h1]; norm_num)

/-- A comparison of the quadratic forms gives a comparison of the determinants of the roots. -/
private theorem det_psdSqrt_le {M N : Mat 4} (hM : M.PosDef) (hN : N.PosDef) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w, w ⬝ᵥ M *ᵥ w ≤ c * (w ⬝ᵥ N *ᵥ w)) :
    (psdSqrt M).det ≤ c ^ 2 * (psdSqrt N).det := by
  set X : Mat 4 := (psdSqrt N)⁻¹ * psdSqrt M with hX
  have hXn : opNorm X ≤ √c := CompactK1.opNorm_inv_psdSqrt_mul hN hM hc h
  have hXdet : X.det = (psdSqrt M).det / (psdSqrt N).det := by
    rw [hX, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', div_eq_inv_mul]
  have hXpos : 0 < X.det := by
    rw [hXdet]; exact div_pos (det_psdSqrt_pos hM) (det_psdSqrt_pos hN)
  have hXn0 : 0 < opNorm X := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    have h1 : X = 0 := (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).injective
      (by rw [map_zero]; exact norm_eq_zero.1 h0.symm)
    rw [h1, det_zero] at hXpos
    exact lt_irrefl _ hXpos
  have h1 : X.det ≤ c ^ 2 := by
    refine (le_abs_self _).trans ((K7.abs_det_le_opNorm_pow X hXn0).trans ?_)
    refine (pow_le_pow_left₀ (norm_nonneg _) hXn 4).trans (le_of_eq ?_)
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hc]
  rwa [hXdet, div_le_iff₀ (det_psdSqrt_pos hN)] at h1

/-- The weight of the sample is supported in the near region of radius `κ`. -/
private theorem support_mem_region {n : ℕ} {S : Type} [MeasurableSpace S] {q : ThinConst}
    (D : ThinData n S) (h : IsThinSetting q D) (hMF : D.F.M.PosDef) (hMW : D.W.M.PosDef)
    {cc κ : ℝ} (hcc0 : 0 ≤ cc) (hsq : 2 * cc + 1 ≤ κ)
    (hWF : ∀ w, w ⬝ᵥ D.W.M *ᵥ w ≤ cc * (w ⬝ᵥ D.F.M *ᵥ w)) (hlnt : D.l ≤ 2 * D.timeLength)
    (hnt0 : 0 < D.timeLength) (hl0 : 0 < D.l) (htest0 : 0 < D.testVol) :
    ∀ z, sampleWeight D.χ (D.l • D.W.A) D.x₀ z ≠ 0 → intVec z ∈ D.region κ := by
  have hκ0 : 0 < κ := by linarith only [hcc0, hsq]
  intro z hz
  set L : Mat 4 := D.l • D.W.A with hL
  have hLdet : L.det ≠ 0 := by
    rw [show L.det = D.testVol from rfl]; exact htest0.ne'
  set y : Vec 4 := L⁻¹ *ᵥ (D.x₀ - intVec z) with hy
  have hχ : D.χ y ≠ 0 := right_ne_zero_of_mul hz
  obtain ⟨v, hv, hyv⟩ := h.kernel.support (subset_tsupport D.χ hχ)
  have hy1 : vecNormSq y < 1 := by
    rw [hyv, zero_add, one_mulVec]; exact hv
  have hLy : L *ᵥ y = D.x₀ - intVec z := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hLdet), one_mulVec]
  set X : Mat 4 := (psdSqrt D.F.M)⁻¹ * psdSqrt D.W.M with hX
  have hXn : opNorm X ≤ √cc :=
    CompactK1.opNorm_inv_psdSqrt_mul hMF hMW hcc0 hWF
  have hXy : vecNormSq (X *ᵥ y) ≤ cc := by
    refine (K13.vecNormSq_mulVec_le X y).trans ?_
    have h1 : opNorm X ^ 2 ≤ cc := by
      have := pow_le_pow_left₀ (norm_nonneg _) hXn 2
      rwa [Real.sq_sqrt hcc0] at this
    calc opNorm X ^ 2 * vecNormSq y ≤ cc * 1 :=
          mul_le_mul h1 hy1.le (CompactK1.vecNormSq_nonneg' y) hcc0
      _ = cc := mul_one _
  have hAX : D.F.A * X = D.W.A := by
    have hu : IsUnit (psdSqrt D.F.M).det := CompactK1.isUnit_det_psdSqrt hMF
    rw [hX, show D.F.A = psdSqrt D.F.M from rfl, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.one_mul]
    rfl
  set r : ℝ := κ * D.timeLength with hr
  have hr0 : 0 < r := mul_pos hκ0 hnt0
  refine ⟨(-(D.l / r)) • (X *ᵥ y), ?_, ?_⟩
  · have h1 : D.l / r ≤ 2 / κ := by
      rw [div_le_div_iff₀ hr0 hκ0, hr]
      linarith only [mul_le_mul_of_nonneg_right hlnt hκ0.le]
    have h2 : (D.l / r) ^ 2 ≤ (2 / κ) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hl0.le hr0.le) h1 2
    rw [CompactK1.vecNormSq_smul, neg_sq]
    refine (mul_le_mul h2 hXy (CompactK1.vecNormSq_nonneg' _) (sq_nonneg _)).trans_lt ?_
    have h3 : 4 * cc < κ ^ 2 := by
      have h4 : (2 * cc + 1) ^ 2 ≤ κ ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hcc0]) hsq 2
      have h5 : (2 * cc + 1) ^ 2 = 4 * cc ^ 2 + 4 * cc + 1 := by ring
      linarith only [h4, h5, sq_nonneg cc]
    rw [div_pow, div_mul_eq_mul_div, div_lt_one (pow_pos hκ0 2)]
    linarith
  · have h1 : r * -(D.l / r) = -D.l := by rw [mul_neg, mul_div_cancel₀ _ hr0.ne']
    rw [show (κ * D.timeLength) • D.F.A = r • D.F.A from rfl, smul_mulVec, mulVec_smul,
      mulVec_mulVec, hAX, smul_smul, h1, neg_smul, ← smul_mulVec, ← hL, hLy]
    abel

private theorem abs_volt_le {n : ℕ} {S : Type} [MeasurableSpace S] [StandardBorelSpace S]
    {q : ThinConst} (D : ThinData n S) (h : IsThinSetting q D) (ht0 : 0 < D.t)
    (hMF : D.F.M.PosSemidef) : ∀ᵐ x ∂D.V.law, ∀ y, |D.volt x y| ≤ D.datumBound := by
  have hm := h.level.massLevel
  have hU1 : 1 ≤ D.F.U := hm.level.one_le
  have hE : D.env.IsEnvironment q.s D.K D.F.U ∧ D.env.law = D.V.law := by
    unfold ThinData.env
    cases D.side
    · exact ⟨hm.environment, rfl⟩
    · exact ⟨(EnvironmentTranspose.proof 4 n q.s S _ D.K D.F.U hm.environment).1, rfl⟩
  have h1 : ∀ᵐ x ∂D.env.law, (D.env.walk D.t x).IsAdmissible := by
    filter_upwards [hE.1.isNetworkField, hE.1.isSpeedMass] with x h2 h3
    exact W3.isAdmissible_fieldWalk (by norm_num) h2 ht0 h3.area_le
  rw [hE.2] at h1
  filter_upwards [h1] with x hx y
  exact WalkW2.abs_resolvent_le_of_bounded hx (abs_datum_le D hU1 ht0 hMF h.slope_le) y

end ExtE

open ExtE in
theorem ThinScales.proof : ThinScales.Stmt := by
  intro q hq
  obtain ⟨κF, hκF, hform⟩ := K13.exists_level_form_bounds LimitVoltage.proof 4 q.𝔟 q.c
    (by norm_num) hq.one_le_c
  have hcc : (2000 : ℝ) ≤ q.𝔟.compare := hq.compare
  obtain ⟨κc, -, hcmp⟩ := ThreeRatio.exists_level_comparison LimitVoltage.proof 4 q.𝔟 q.c
    (by norm_num) (by linarith) hq.one_le_c
  set cc : ℝ := q.𝔟.compare with hccdef
  have hcc0 : 0 ≤ cc := by linarith
  set C : ℝ := 2 * κF + 2 * (4 * cc ^ 2) + 2 * (2 * cc + 1) with hCdef
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun n S _ _ D h => ?_⟩
  intro κ U
  have hK : 1 < D.K := h.one_lt
  have h2K : 1 ≤ 2 * D.K := by linarith
  have h2K0 : 0 < 2 * D.K := by linarith
  have hm := h.level.massLevel
  have hF := hm.level
  have hW := h.lower
  have hU1 : 1 ≤ U := hF.one_le
  have hU0 : 0 < U := zero_lt_one.trans_le hU1
  have hcc2 : 0 ≤ 4 * cc ^ 2 := by positivity
  -- the constants
  set k : ℝ := (2 * D.K) ^ κF with hk
  have hk0 : 0 < k := Real.rpow_pos_of_pos h2K0 _
  have hk1 : 1 ≤ k := Real.one_le_rpow h2K hκF
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos h2K0 _
  have hκ1 : 1 ≤ κ := Real.one_le_rpow h2K hC0
  have hkκ : k ≤ κ := Real.rpow_le_rpow_of_exponent_le h2K (by nlinarith)
  have hsq : 2 * cc + 1 ≤ κ :=
    le_two_mul_rpow hK (by linarith) (by rw [hCdef]; nlinarith)
  have hbig : 4 * cc ^ 2 * k ≤ κ := by
    have h1 : 4 * cc ^ 2 ≤ (2 * D.K) ^ (C - κF) :=
      le_two_mul_rpow hK hcc2 (by rw [hCdef]; linarith)
    refine (mul_le_mul_of_nonneg_right h1 hk0.le).trans (le_of_eq ?_)
    rw [hk, ← Real.rpow_add h2K0, sub_add_cancel]
  have hk32 : k ^ 3 ≤ κ ^ 2 := by
    have h1 : k ^ 2 ≤ κ := by
      rw [hk, ← Real.rpow_mul_natCast h2K0.le]
      exact Real.rpow_le_rpow_of_exponent_le h2K (by push_cast; nlinarith)
    calc k ^ 3 ≤ k ^ 4 := pow_le_pow_right₀ hk1 (by norm_num)
      _ = (k ^ 2) ^ 2 := by ring
      _ ≤ κ ^ 2 := pow_le_pow_left₀ (sq_nonneg k) h1 2
  -- the mean matrices
  have hFb := hform n S D.V D.K h.mesh hK hm.cellEnv D.F hF
  have hWb := hform n S D.V D.K h.mesh hK hm.cellEnv D.W hW
  have hred := (hcmp n S D.V D.K hK hm.cellEnv D.F hF).2 D.W hW h.reduction
  have hMF : D.F.M.PosDef := ThreeRatio.posDef_M hF
  have hMW : D.W.M.PosDef := ThreeRatio.posDef_M hW
  have hWU : D.W.U = U ^ (1 - Exterior.eta) := h.lower_eq
  have hWU0 : 0 < D.W.U := zero_lt_one.trans_le hW.one_le
  have hUW : U / D.W.U = U ^ Exterior.eta := by
    rw [hWU, div_eq_iff (Real.rpow_pos_of_pos hU0 _).ne', ← Real.rpow_add hU0]
    rw [add_sub_cancel, Real.rpow_one]
  obtain ⟨hdet, hdiag⟩ := diagonal_forms h.orthonormal h.eigenvector
  have hunit : ∀ i, vecNormSq (D.e i) = 1 := fun i => by
    rw [vecNormSq, h.orthonormal i i, ite_eq_left rfl]
  have heig : ∀ i, D.eig i = D.e i ⬝ᵥ (D.F.M *ᵥ D.e i) := fun i => by
    rw [h.eigenvector i, dotProduct_smul, ← vecDot_eq_dotProduct, h.orthonormal i i,
      ite_eq_left rfl, smul_eq_mul, mul_one]
  have hkinv : (2 * D.K) ^ (-κF) = k⁻¹ := Real.rpow_neg h2K0.le _
  have hlow : ∀ i, k⁻¹ ≤ D.eig i := fun i => by
    have h1 := (hFb (D.e i)).1
    rwa [hunit i, mul_one, ← heig i, hkinv] at h1
  have heig0 : ∀ i, 0 ≤ D.eig i := fun i => (inv_nonneg.2 hk0.le).trans (hlow i)
  have hnorm : opNorm D.F.M ≤ D.eig 0 := by
    refine opNorm_le_of_form hMF.posSemidef (heig0 0) fun w => ?_
    obtain ⟨c, -, h1, h2, -⟩ := hdiag w
    rw [h1, h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h.eig_le i) (sq_nonneg _)
  have htop : U ^ (1 - Exterior.the) < D.eig 0 := h.norm_lt.trans_le hnorm
  have hsecond : ∀ i, i ≠ 0 → D.eig i < U ^ Exterior.kap := by
    intro i hi
    by_contra hcon
    rw [not_lt] at hcon
    refine h.thin.2 ⟨D.e 0, D.e i, hunit 0, hunit i, ?_, fun s t => ?_⟩
    · rw [h.orthonormal, ite_eq_right (Ne.symm hi)]
    have h0 : D.F.M *ᵥ (s • D.e 0 + t • D.e i) =
        (s * D.eig 0) • D.e 0 + (t * D.eig i) • D.e i := by
      rw [mulVec_add, mulVec_smul, mulVec_smul, h.eigenvector, h.eigenvector, smul_smul,
        smul_smul]
    have h1 : vecDot (s • D.e 0 + t • D.e i) (D.F.M *ᵥ (s • D.e 0 + t • D.e i)) =
        D.eig 0 * s ^ 2 + D.eig i * t ^ 2 := by
      rw [h0, vecDot_eq_dotProduct]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        ← vecDot_eq_dotProduct, h.orthonormal, ite_eq_right hi, ite_eq_right (Ne.symm hi), ite_true,
        smul_eq_mul]
      ring
    rw [h1, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (hcon.trans (h.eig_le i)) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hcon (sq_nonneg _))
  -- the time and the length of the test
  have hnt := time_bounds hU1 h.le_time h.time_le
  set nt : ℝ := D.timeLength with hntdef
  have hnteq : nt = √(D.t / U) := rfl
  rw [← hnteq] at hnt
  have hnt0 : 0 < nt := (Real.rpow_pos_of_pos hU0 _).trans_le hnt.1
  have ht0 : 0 < D.t := (Real.rpow_pos_of_pos hU0 _).trans_le h.le_time
  have hntsq : nt ^ 2 = D.t / U := by rw [hnteq, Real.sq_sqrt (div_nonneg ht0.le hU0.le)]
  set a : ℝ := k ^ ((-1 : ℝ) / 4) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hk0 _
  have ha4 : a ^ 4 = k⁻¹ := by
    rw [ha, ← Real.rpow_mul_natCast hk0.le, ← Real.rpow_neg_one]; norm_num
  have hNW : opNorm D.W.M ≤ k * D.W.U := by
    refine opNorm_le_of_form hMW.posSemidef (mul_nonneg hk0.le hWU0.le) fun w => ?_
    exact (hWb w).2
  have hNW0 : 0 < opNorm D.W.M := ThreeRatio.opNorm_M_pos (by norm_num) hW
  have hE : 0 ≤ q.E := (hq.threshold.nonneg _ _).trans hq.radius
  have hl : a * U ^ ((1 - Exterior.eta) / 2) ≤ D.l := by
    refine le_trans ?_ h.radius_le
    have h1 : (k * D.W.U) ^ (-(1 / 4) : ℝ) ≤ opNorm D.W.M ^ (-(1 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hNW0 hNW (by norm_num)
    have h2 : (1 : ℝ) ≤ (2 * D.K) ^ q.E := Real.one_le_rpow h2K hE
    have h3 : a * D.W.U ^ ((1 : ℝ) / 2) ≤
        D.W.U ^ (Exterior.bet + 1 / 4) * (k * D.W.U) ^ (-(1 / 4) : ℝ) := by
      rw [Real.mul_rpow hk0.le hWU0.le, mul_left_comm, ← Real.rpow_add hWU0, ha]
      refine mul_le_mul (le_of_eq (by norm_num))
        (Real.rpow_le_rpow_of_exponent_le hW.one_le ?_) (Real.rpow_nonneg hWU0.le _)
        (Real.rpow_nonneg hk0.le _)
      norm_num [Exterior.bet, Exterior.eps]
    have h4 : D.W.U ^ ((1 : ℝ) / 2) = U ^ ((1 - Exterior.eta) / 2) := by
      rw [hWU, ← Real.rpow_mul hU0.le]; congr 1; ring
    rw [h4] at h3
    refine h3.trans ?_
    unfold Level.radius
    calc D.W.U ^ (Exterior.bet + 1 / 4) * (k * D.W.U) ^ (-(1 / 4) : ℝ)
        ≤ D.W.U ^ (Exterior.bet + 1 / 4) * opNorm D.W.M ^ (-(1 / 4) : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hWU0.le _)
      _ ≤ (2 * D.K) ^ q.E * D.W.U ^ (Exterior.bet + 1 / 4) *
            opNorm D.W.M ^ (-(1 / 4) : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
          exact le_mul_of_one_le_left (Real.rpow_nonneg hWU0.le _) h2
  have hl0 : 0 < D.l := lt_of_lt_of_le (mul_pos ha0 (Real.rpow_pos_of_pos hU0 _)) hl
  -- determinants
  have hAF : 0 < D.F.A.det := det_psdSqrt_pos hMF
  have hAW : 0 < D.W.A.det := det_psdSqrt_pos hMW
  have hvol : D.vol = nt ^ 4 * D.F.A.det := by
    rw [ThinData.vol, det_smul, Fintype.card_fin]
  have htest : D.testVol = D.l ^ 4 * D.W.A.det := by
    rw [ThinData.testVol, det_smul, Fintype.card_fin]
  have hvol0 : 0 < D.vol := by rw [hvol]; positivity
  have htest0 : 0 < D.testVol := by rw [htest]; positivity
  have hdetle : D.F.A.det ≤ (cc * U ^ Exterior.eta) ^ 2 * D.W.A.det := by
    refine det_psdSqrt_le hMF hMW (mul_nonneg hcc0 (Real.rpow_nonneg hU0.le _)) fun w => ?_
    have h1 := (hred.1 w).2
    rwa [show D.F.U = U from rfl, hUW] at h1
  refine ⟨htest0, hvol0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `V_t ≤ κ U^{2α+4η} V_0`
    have hntl : nt ^ 4 ≤ 4 * k * (U ^ (Exterior.alp + Exterior.eta)) ^ 2 * D.l ^ 4 := by
      have h1 : a ^ 4 * (U ^ ((1 - Exterior.eta) / 2)) ^ 4 ≤ D.l ^ 4 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg ha0.le (Real.rpow_nonneg hU0.le _)) hl 4
      have h2 : nt ^ 4 ≤ 4 * (U ^ ((1 + Exterior.alp) / 2)) ^ 4 := by
        have h3 := pow_le_pow_left₀ hnt0.le hnt.2 4
        rwa [mul_pow, show √2 ^ 4 = 4 by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num] at h3
      have h3 : (U ^ ((1 + Exterior.alp) / 2)) ^ 4 =
          (U ^ (Exterior.alp + Exterior.eta)) ^ 2 * (U ^ ((1 - Exterior.eta) / 2)) ^ 4 := by
        simp only [← Real.rpow_mul_natCast hU0.le]
        rw [← Real.rpow_add hU0]; congr 1; push_cast; ring
      rw [ha4, inv_mul_le_iff₀ hk0] at h1
      calc nt ^ 4 ≤ 4 * (U ^ ((1 + Exterior.alp) / 2)) ^ 4 := h2
        _ = 4 * (U ^ (Exterior.alp + Exterior.eta)) ^ 2 *
              (U ^ ((1 - Exterior.eta) / 2)) ^ 4 := by rw [h3]; ring
        _ ≤ 4 * (U ^ (Exterior.alp + Exterior.eta)) ^ 2 * (k * D.l ^ 4) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * k * (U ^ (Exterior.alp + Exterior.eta)) ^ 2 * D.l ^ 4 := by ring
    have hpow : (U ^ (Exterior.alp + Exterior.eta)) ^ 2 * (U ^ Exterior.eta) ^ 2 =
        U ^ (2 * Exterior.alp + 4 * Exterior.eta) := by
      simp only [← Real.rpow_mul_natCast hU0.le]
      rw [← Real.rpow_add hU0]; congr 1; push_cast; ring
    rw [hvol, htest, ← hpow]
    calc nt ^ 4 * D.F.A.det
        ≤ (4 * k * (U ^ (Exterior.alp + Exterior.eta)) ^ 2 * D.l ^ 4) *
            ((cc * U ^ Exterior.eta) ^ 2 * D.W.A.det) :=
          mul_le_mul hntl hdetle hAF.le (by positivity)
      _ = (4 * cc ^ 2 * k) * ((U ^ (Exterior.alp + Exterior.eta)) ^ 2 * (U ^ Exterior.eta) ^ 2) *
            (D.l ^ 4 * D.W.A.det) := by ring
      _ ≤ κ * ((U ^ (Exterior.alp + Exterior.eta)) ^ 2 * (U ^ Exterior.eta) ^ 2) *
            (D.l ^ 4 * D.W.A.det) := by gcongr
  · -- `t ≤ κ U^{-1/2-α+θ/2} V_t`
    have hdet2 : (U ^ ((1 - Exterior.the) / 2)) ^ 2 ≤ κ ^ 2 * D.F.A.det ^ 2 := by
      have h1 : D.F.A.det ^ 2 = ∏ i, D.eig i := by
        rw [sq, ← det_mul, ← hdet, show D.F.A = psdSqrt D.F.M from rfl,
          psdSqrt_mul_self hMF.posSemidef]
      have h2 : U ^ (1 - Exterior.the) * (k⁻¹) ^ 3 ≤ ∏ i, D.eig i := by
        rw [Fin.prod_univ_four]
        have h3 : (k⁻¹) ^ 3 ≤ D.eig 1 * D.eig 2 * D.eig 3 := by
          rw [show (k⁻¹) ^ 3 = k⁻¹ * k⁻¹ * k⁻¹ by ring]
          have hi : 0 ≤ k⁻¹ := inv_nonneg.2 hk0.le
          exact mul_le_mul (mul_le_mul (hlow 1) (hlow 2) hi (heig0 1)) (hlow 3) hi
            (mul_nonneg (heig0 1) (heig0 2))
        refine (mul_le_mul htop.le h3 (by positivity) (heig0 0)).trans (le_of_eq (by ring))
      have h4 : (U ^ ((1 - Exterior.the) / 2)) ^ 2 = U ^ (1 - Exterior.the) := by
        rw [← Real.rpow_mul_natCast hU0.le]; congr 1; push_cast; ring
      rw [h4, h1]
      rw [inv_pow, mul_inv_le_iff₀ (pow_pos hk0 3)] at h2
      refine h2.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hk32 (Finset.prod_nonneg fun i _ => heig0 i)
    have hdet3 : U ^ ((1 - Exterior.the) / 2) ≤ κ * D.F.A.det := by
      rw [← mul_pow] at hdet2
      exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hU0.le _) (mul_nonneg hκ0.le hAF.le)
        two_ne_zero).1 hdet2
    have hmain : U ^ 2 ≤ U ^ (-(1 / 2) - Exterior.alp + Exterior.the / 2) *
        U ^ ((1 - Exterior.the) / 2) * D.t := by
      have h1 : U ^ 2 = U ^ (-(1 / 2) - Exterior.alp + Exterior.the / 2) *
          U ^ ((1 - Exterior.the) / 2) * U ^ (2 + Exterior.alp) := by
        rw [← Real.rpow_add hU0, ← Real.rpow_add hU0, ← Real.rpow_natCast U 2]
        congr 1; push_cast; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left h.le_time (by positivity)
    have h4 : nt ^ 4 = D.t ^ 2 / U ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hntsq, div_pow]
    rw [hvol, h4]
    have h5 : U ^ 2 ≤ U ^ (-(1 / 2) - Exterior.alp + Exterior.the / 2) * (κ * D.F.A.det) *
        D.t := by
      refine hmain.trans ?_
      gcongr
    have h6 : κ * U ^ (-(1 / 2) - Exterior.alp + Exterior.the / 2) *
        (D.t ^ 2 / U ^ 2 * D.F.A.det) =
        D.t * (U ^ (-(1 / 2) - Exterior.alp + Exterior.the / 2) * (κ * D.F.A.det) * D.t) /
          U ^ 2 := by ring
    rw [h6, le_div_iff₀ (pow_pos hU0 2)]
    exact mul_le_mul_of_nonneg_left h5 ht0.le
  · -- the support of the weight
    have hlnt : D.l ≤ 2 * nt := by
      refine h.length_le.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hnt.1) zero_le_two)
      refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
      norm_num [Exterior.sig, Exterior.alp]
    exact support_mem_region D h hMF hMW hcc0 hsq (fun w => (hred.1 w).1) hlnt hnt0 hl0 htest0
  · -- the radius along `v`
    have h1 : U ^ ((1 - Exterior.the) / 2) ≤ √(D.eig 0) := by
      have h2 : U ^ ((1 - Exterior.the) / 2) = √(U ^ (1 - Exterior.the)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hU0.le]; congr 1; ring
      rw [h2]; exact Real.sqrt_le_sqrt htop.le
    have h3 : U ^ (1 + (Exterior.alp - Exterior.the) / 2) =
        U ^ ((1 + Exterior.alp) / 2) * U ^ ((1 - Exterior.the) / 2) := by
      rw [← Real.rpow_add hU0]; congr 1; ring
    rw [h3]
    exact mul_le_mul hnt.1 h1 (Real.rpow_nonneg hU0.le _) hnt0.le
  · -- the other radii
    intro i hi
    constructor
    · have h1 : κ⁻¹ ≤ √(D.eig i) := by
        refine Real.le_sqrt_of_sq_le (le_trans ?_ (hlow i))
        rw [inv_pow]
        refine inv_anti₀ hk0 (hkκ.trans ?_)
        exact le_self_pow₀ hκ1 two_ne_zero
      have h2 : √U ≤ nt := by
        refine le_trans ?_ hnt.1
        rw [Real.sqrt_eq_rpow]
        refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
        norm_num [Exterior.alp]
      rw [mul_comm nt]
      exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · have h1 : √(D.eig i) ≤ U ^ (Exterior.kap / 2) := by
        have h2 : U ^ (Exterior.kap / 2) = √(U ^ Exterior.kap) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hU0.le]; congr 1; ring
        rw [h2]; exact Real.sqrt_le_sqrt (hsecond i hi).le
      have h3 : √2 ≤ 2 := by
        rw [Real.sqrt_le_left zero_le_two]; norm_num
      have h4 : U ^ ((1 + Exterior.alp + Exterior.kap) / 2) =
          U ^ ((1 + Exterior.alp) / 2) * U ^ (Exterior.kap / 2) := by
        rw [← Real.rpow_add hU0]; congr 1; ring
      rw [h4, ← mul_assoc]
      refine mul_le_mul (hnt.2.trans ?_) h1 (Real.sqrt_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hU0.le _)
  · -- `|p · v| ≤ U^{θ/2}`
    obtain ⟨c, hc, -, h2, -⟩ := hdiag D.p
    have hAp : vecNormSq (D.F.A *ᵥ D.p) = ∑ i, D.eig i * c i ^ 2 := by
      rw [← h2]; exact CompactK1.vecNormSq_psdSqrt hMF.posSemidef D.p
    have h3 : D.eig 0 * c 0 ^ 2 ≤ U := by
      refine le_trans ?_ (hAp ▸ h.slope_le)
      exact Finset.single_le_sum (f := fun i => D.eig i * c i ^ 2)
        (fun i _ => mul_nonneg (heig0 i) (sq_nonneg _)) (Finset.mem_univ 0)
    have h4 : vecDot D.p (D.e 0) = c 0 := by
      rw [hc 0]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h4]
    refine abs_le_of_sq_le_sq ?_ (Real.rpow_nonneg hU0.le _)
    have h5 : (U ^ (Exterior.the / 2)) ^ 2 = U ^ Exterior.the := by
      rw [← Real.rpow_mul_natCast hU0.le]; congr 1; push_cast; ring
    have h6 : U ^ (1 - Exterior.the) * U ^ Exterior.the = U := by
      rw [← Real.rpow_add hU0, sub_add_cancel, Real.rpow_one]
    rw [h5]
    refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hU0 (1 - Exterior.the))
    rw [h6]
    exact (mul_le_mul_of_nonneg_right htop.le (sq_nonneg _)).trans h3
  · -- `|p|² ≤ κ U`
    have h1 : k⁻¹ * vecNormSq D.p ≤ U := by
      refine le_trans ?_ h.slope_le
      rw [show D.F.A = psdSqrt D.F.M from rfl, CompactK1.vecNormSq_psdSqrt hMF.posSemidef,
        ← hkinv]
      exact (hFb D.p).1
    rw [inv_mul_le_iff₀ hk0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hkκ hU0.le)
  · exact abs_datum_le D hU1 ht0 hMF.posSemidef h.slope_le
  · exact abs_volt_le D h ht0 hMF.posSemidef

end HDHC
