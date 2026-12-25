module

public import HDHC.Proofs.Compact.SmoothedGradient.Pairing
public import HDHC.Proofs.Compact.SmoothedGradient.Kernel

/-!
# The bound at one point

Helper for `SmoothedGradient.Stmt`: for one test function `Ψ` concentrated near `x`, `∫ b ∂_w Ψ` is
bounded by the local energy of `v` with its loads and by the cost of the correction of the load `(0,
Ψ w)`. The statement is deterministic.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.CompactK10

open CompactK2

variable {d n : ℕ}

/-- The constant of the error term. -/
noncomputable def errConst (d : ℕ) : ℝ := (d : ℝ) ^ 2 / 2 * (1 + 2 * √d) ^ d * ballVol d

theorem errConst_nonneg (d : ℕ) : 0 ≤ errConst d := by
  have := ballVol_nonneg d
  unfold errConst
  positivity

/-- The number of cells near `x` is bounded by the determinant. -/
theorem card_cells_le {L : Mat d} (hL : HasRadiusGE L 1) (hdet : 0 < L.det) (x : Vec d)
    (Mx : Finset (Fin d → ℤ)) (h : ∀ z ∈ Mx, z ∈ cellsMeeting (ellipsoid x ((1 : ℝ) • L))) :
    (Mx.card : ℝ) ≤ (1 + 2 * √d) ^ d * L.det * ballVol d := by
  have hs : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have h1 : ∀ z ∈ Mx, intVec z ∈ ellipsoid x ((1 + √d) • L) := by
    intro z hz
    have h2 := mem_ellipsoid_of_mem_cellsMeeting hL one_pos (h z hz)
    rw [mem_ellipsoid_smul_iff hdet.ne' (by linarith)] at h2 ⊢
    rw [← neg_sub, mulVec_neg, eLen_neg]
    exact h2
  have h3 : (Mx.card : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + 2 * √d) ^ d * L.det * ballVol d) := by
    have h4 := tsum_indicator_lattice_le hL (κ := 1 + √d) (by linarith) x 0
    have h5 : (1 + √d + √d : ℝ) = 1 + 2 * √d := by ring
    rw [h5, volume_ellipsoid_smul_det x hdet (by positivity)] at h4
    refine le_trans ?_ h4
    refine le_trans ?_ (ENNReal.sum_le_tsum Mx)
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [add_zero, Set.indicator_of_mem (h1 z hz), Nat.cast_one]
  rw [← ENNReal.ofReal_natCast] at h3
  have h6 := ballVol_nonneg d
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg (by positivity) hdet.le) h6)).1 h3

/-- The error of replacing `Ψ` by its values at the centers. -/
theorem sq_errorTerm_le {U Λw Λc Mφ ρ : ℝ} (hU : 0 ≤ U) (hΛw : 0 ≤ Λw)
    {A₀ : (Fin d → ℤ) → CellMap d n} (hA₀ : ∀ z, IsNetwork (A₀ z)) {L : Mat d}
    (hL : HasRadiusGE L 1) (hdet : 0 < L.det) (hρ : 0 < ρ) (hLρ : HasRadiusGE L ρ) {w : Vec d}
    (hw : eLen w / ρ ≤ Λc) {φ : Vec d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : tsupport φ ⊆ ellipsoid 0 1) (hM : ∀ u, ‖fderiv ℝ φ u‖ ≤ Mφ) (x : Vec d)
    (v : Contact d n → ℝ) (N Mx : Finset (Fin d → ℤ)) (hMN : Mx ⊆ N)
    (hMx : ∀ z, z ∈ Mx ↔ z ∈ cellsMeeting (ellipsoid x ((1 : ℝ) • L)))
    (hbound : ∀ z ∈ Mx, ∀ g : Terminal d n → ℝ,
      areaNormSq (fun a => g a - areaMean g) ≤ Λw * U * energy (A₀ z) g)
    (H : ℝ) (hH : ∑ z ∈ N, cellE A₀ z v ≤ H) :
    (∑ z ∈ N, ∑ a, (v (glue z a) - areaMean (cellVolt v z)) *
        (faceFlux (fun y => testFun φ L x y • w) z a -
          flatCurrent (testFun φ L x (intVec z) • w) a)) ^ 2 ≤
      errConst d * Mφ ^ 2 * Λc ^ 2 * Λw * U * H / L.det := by
  have hMφ : 0 ≤ Mφ := (norm_nonneg _).trans (hM 0)
  have hs : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  set Ψ := testFun φ L x with hΨ
  set osc : ℝ := L.det⁻¹ * (Mφ * (√d / 2 / ρ)) with hosc
  have hosc0 : 0 ≤ osc := by
    have := inv_nonneg.2 hdet.le
    rw [hosc]; positivity
  set a : (Fin d → ℤ) → ℝ := fun z =>
    areaNormSq (fun b => v (glue z b) - areaMean (cellVolt v z)) with ha
  have ha0 : ∀ z, 0 ≤ a z := fun z => areaNormSq_nonneg _
  -- outside `Mx` nothing
  have hzero : ∀ z ∉ Mx, ∀ t ∈ closedCell d, Ψ (intVec z + t) = 0 := by
    intro z hz t ht
    refine image_eq_zero_of_notMem_tsupport fun h => hz ((hMx z).2 ⟨t, ht, ?_⟩)
    exact tsupport_testFun_subset hφs hdet.ne' x h
  have h0mem : (0 : Vec d) ∈ closedCell d := fun i => by simp
  have hflux : ∀ (z : Fin d → ℤ) (b : Terminal d n),
      faceFlux (fun y => Ψ y • w) z b - flatCurrent (Ψ (intVec z) • w) b =
      (w b.dir * b.sign) * (contactArea d n *
        ∫ t in closedCell d, (Ψ (intVec z + squarePoint b t) - Ψ (intVec z))) := by
    intro z b
    have hvol : volume.real (closedCell d) = 1 := by
      have h1 : volume (closedCell d) = 1 := by
        rw [← measure_congr halfCell_ae_eq_closedCell, halfCell, volume_pi_pi]
        simp only [Real.volume_Ico]
        norm_num
      simp [Measure.real, h1]
    have hint : IntegrableOn (fun t => Ψ (intVec z + squarePoint b t)) (closedCell d) := by
      refine ContinuousOn.integrableOn_compact isCompact_closedCell (Continuous.continuousOn ?_)
      have hc : Continuous fun t : Vec d => squarePoint b t :=
        continuous_const.add ((continuous_id.update b.dir continuous_const).const_smul (mesh n))
      exact (contDiff_testFun hφ L x).continuous.comp (continuous_const.add hc)
    rw [faceFlux_smul, flatCurrent_eq, integral_sub hint
      (integrableOn_const (hs := isCompact_closedCell.measure_lt_top.ne)), setIntegral_const,
      hvol, one_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hterm : ∀ (z : Fin d → ℤ) (b : Terminal d n),
      |faceFlux (fun y => Ψ y • w) z b - flatCurrent (Ψ (intVec z) • w) b| ≤
      eLen w * osc * contactArea d n := by
    intro z b
    have hω := (contactArea_pos d n).le
    have hvol : volume.real (closedCell d) = 1 := by
      have h1 : volume (closedCell d) = 1 := by
        rw [← measure_congr halfCell_ae_eq_closedCell, halfCell, volume_pi_pi]
        simp only [Real.volume_Ico]
        norm_num
      simp [Measure.real, h1]
    have h1 : ‖∫ t in closedCell d, (Ψ (intVec z + squarePoint b t) - Ψ (intVec z))‖ ≤
        osc * volume.real (closedCell d) := by
      refine norm_setIntegral_le_of_norm_le_const isCompact_closedCell.measure_lt_top
        fun t ht => ?_
      have h2 := abs_testFun_sub_le hφ hM hdet hρ hLρ x (intVec z + squarePoint b t) (intVec z)
      rw [add_sub_cancel_left] at h2
      have hsq := squarePoint_mem b ht
      refine h2.trans ?_
      rw [hosc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hMφ) (inv_nonneg.2 hdet.le)
      exact div_le_div_of_nonneg_right (eLen_le_of_mem_closedCell hsq) hρ.le
    rw [hvol, mul_one, Real.norm_eq_abs] at h1
    have h3 : |w b.dir * b.sign| ≤ eLen w := by
      have h4 : |b.sign| = 1 := by
        unfold Terminal.sign
        split_ifs <;> simp
      rw [abs_mul, h4, mul_one]
      exact abs_apply_le_eLen w _
    rw [hflux, abs_mul, abs_mul (contactArea d n), abs_of_nonneg hω]
    refine (mul_le_mul h3 (mul_le_mul_of_nonneg_left h1 hω)
      (mul_nonneg hω (abs_nonneg _)) (eLen_nonneg w)).trans_eq ?_
    ring
  set K : ℝ := eLen w * osc * √(2 * d) with hK
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg (eLen_nonneg w) hosc0) (Real.sqrt_nonneg _)
  have hcell : ∀ z, |∑ b, (v (glue z b) - areaMean (cellVolt v z)) *
      (faceFlux (fun y => Ψ y • w) z b - flatCurrent (Ψ (intVec z) • w) b)| ≤ K * √(a z) := by
    intro z
    set g : Terminal d n → ℝ := fun b => v (glue z b) - areaMean (cellVolt v z) with hg
    have h1 : ∑ b : Terminal d n, contactArea d n * |g b| ≤ √(2 * d) * √(a z) := by
      have h2 : (∑ b : Terminal d n, contactArea d n * |g b|) ^ 2 ≤
          (∑ _b : Terminal d n, contactArea d n) * ∑ b, contactArea d n * |g b| ^ 2 := by
        refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => (contactArea_pos d n).le)
          (fun _ _ => mul_nonneg (contactArea_pos d n).le (sq_nonneg _))
          fun _ _ => le_of_eq (by ring)
      have h3 : ∑ b : Terminal d n, contactArea d n * |g b| ^ 2 = a z := rfl
      rw [sum_contactArea, h3] at h2
      have h4 := Real.abs_le_sqrt h2
      rw [Real.sqrt_mul (by positivity)] at h4
      exact (le_abs_self _).trans h4
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h5 : ∀ b ∈ Finset.univ, |g b * (faceFlux (fun y => Ψ y • w) z b -
        flatCurrent (Ψ (intVec z) • w) b)| ≤ (eLen w * osc) * (contactArea d n * |g b|) := by
      intro b _
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (hterm z b) (abs_nonneg _)).trans_eq ?_
      ring
    refine (Finset.sum_le_sum h5).trans ?_
    rw [← Finset.mul_sum, hK, mul_assoc (eLen w * osc)]
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (eLen_nonneg w) hosc0)
  have hsum : ∑ z ∈ N, ∑ b, (v (glue z b) - areaMean (cellVolt v z)) *
        (faceFlux (fun y => Ψ y • w) z b - flatCurrent (Ψ (intVec z) • w) b) =
      ∑ z ∈ Mx, ∑ b, (v (glue z b) - areaMean (cellVolt v z)) *
        (faceFlux (fun y => Ψ y • w) z b - flatCurrent (Ψ (intVec z) • w) b) := by
    refine (Finset.sum_subset hMN fun z _ hz => Finset.sum_eq_zero fun b _ => ?_).symm
    have h1 : Ψ (intVec z) = 0 := by
      have := hzero z hz 0 h0mem
      rwa [add_zero] at this
    have h2 : ∫ t in closedCell d, (Ψ (intVec z + squarePoint b t) - Ψ (intVec z)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      rw [hzero z hz _ (squarePoint_mem b ht), h1, sub_zero]
    rw [hflux, h2, mul_zero, mul_zero, mul_zero]
  have habs : |∑ z ∈ Mx, ∑ b, (v (glue z b) - areaMean (cellVolt v z)) *
      (faceFlux (fun y => Ψ y • w) z b - flatCurrent (Ψ (intVec z) • w) b)| ≤
      K * ∑ z ∈ Mx, √(a z) := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => hcell z)
  have h1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs, mul_pow] at h1
  rw [hsum]
  refine h1.trans ?_
  have h2 : (∑ z ∈ Mx, √(a z)) ^ 2 ≤ Mx.card * ∑ z ∈ Mx, a z := by
    refine (sq_sum_le_card_mul_sum_sq (s := Mx) (f := fun z => √(a z))).trans_eq ?_
    rw [Finset.sum_congr rfl fun z _ => Real.sq_sqrt (ha0 z)]
  have h3 : ∑ z ∈ Mx, a z ≤ Λw * U * H := by
    have h4 : ∀ z ∈ Mx, a z ≤ Λw * U * cellE A₀ z v := by
      intro z hz
      exact hbound z hz (cellVolt v z)
    refine (Finset.sum_le_sum h4).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hΛw hU)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hMN fun z _ _ => ?_).trans hH
    exact cellE_nonneg hA₀ z v
  have h5 := card_cells_le hL hdet x Mx fun z hz => (hMx z).1 hz
  have hsa : 0 ≤ ∑ z ∈ Mx, a z := Finset.sum_nonneg fun z _ => ha0 z
  have hV := ballVol_nonneg d
  have h6 := h2.trans (mul_le_mul h5 h3 hsa
    (mul_nonneg (mul_nonneg (by positivity) hdet.le) hV))
  refine (mul_le_mul_of_nonneg_left h6 (sq_nonneg K)).trans ?_
  have hK2 : K ^ 2 = (eLen w / ρ) ^ 2 * (Mφ ^ 2 * ((d : ℝ) ^ 2 / 2)) * (L.det⁻¹) ^ 2 := by
    have h7 : √(2 * (d : ℝ)) ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
    have h8 : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
    rw [hK, hosc, mul_pow, mul_pow, h7, mul_pow, mul_pow, div_pow (√(d : ℝ) / 2),
      div_pow (√(d : ℝ)), h8]
    field_simp
  have hH0 : 0 ≤ H := (Finset.sum_nonneg fun z _ => cellE_nonneg hA₀ z v).trans hH
  have hΛ : (eLen w / ρ) ^ 2 ≤ Λc ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (eLen_nonneg w) hρ.le) hw 2
  have hX : 0 ≤ Mφ ^ 2 * ((d : ℝ) ^ 2 / 2) * (L.det⁻¹) ^ 2 *
      ((1 + 2 * √d) ^ d * L.det * ballVol d * (Λw * U * H)) := by
    have := hdet.le
    have : 0 ≤ L.det⁻¹ := inv_nonneg.2 hdet.le
    positivity
  rw [hK2]
  refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right hΛ hX).trans (le_of_eq ?_))
  unfold errConst
  field_simp

/-- The bound at one point. -/
theorem sq_integral_testFun_le {U t Λw Λc Mφ ρ σ Mc : ℝ} (hU : 0 < U) (ht : 0 < t)
    (hΛw : 0 ≤ Λw) {A₀ A : (Fin d → ℤ) → CellMap d n} (hA₀ : ∀ z, IsNetwork (A₀ z))
    (hAn : ∀ z, IsNetwork (A z)) (hAi : ∀ z, IsIrreducible (A z)) (hσ : σ = 1 ∨ σ = -1)
    (hQ : ∀ z (f k : Terminal d n → ℝ), unitPrice U (A z) f k = unitPrice U (A₀ z) f (σ • k))
    (hE : ∀ z (v : Contact d n → ℝ), cellE A z v = cellE A₀ z v)
    {L : Mat d} (hL : HasRadiusGE L 1) (hdet : 0 < L.det) (hρ : 0 < ρ) (hLρ : HasRadiusGE L ρ)
    {w : Vec d} (hw : eLen w / ρ ≤ Λc) {φ : Vec d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : tsupport φ ⊆ ellipsoid 0 1) (hM : ∀ u, ‖fderiv ℝ φ u‖ ≤ Mφ) (x : Vec d)
    {m v f : Contact d n → ℝ} (hm : ∀ y, 0 ≤ m y) {l k : (Fin d → ℤ) → Terminal d n → ℝ}
    {O : Set (Vec d)} (hsol : SolvesLoaded U A m v f l k O) (N : Finset (Fin d → ℤ))
    (hN : ∀ z ∈ N, z ∈ cellsMeeting O)
    (hNx : ∀ z ∈ cellsMeeting (ellipsoid x ((1 : ℝ) • L)), z ∈ N)
    (hbound : ∀ z ∈ cellsMeeting (ellipsoid x ((1 : ℝ) • L)), ∀ g : Terminal d n → ℝ,
      areaNormSq (fun a => g a - areaMean g) ≤ Λw * U * energy (A₀ z) g)
    {y : Contact d n → ℝ} {h : (Fin d → ℤ) → Terminal d n → ℝ}
    (hcor : IsCorrection (N : Set (Fin d → ℤ)) y h)
    (hcost : ∑ z ∈ N, unitPrice U (A₀ z) (cellVolt y z)
          (flatCurrent ((σ * testFun φ L x (intVec z)) • w) + h z) +
        t⁻¹ * ∑ z ∈ N, faceSum z (fun x' => m x' * y x' ^ 2) ≤ Mc) :
    (∫ y', cellStep v y' * fderiv ℝ (testFun φ L x) y' w) ^ 2 ≤
      U * (∑ z ∈ N, cellData U t A m v f l k z) *
        (32 * Mc + 2 * errConst d * Mφ ^ 2 * Λc ^ 2 * Λw / L.det) := by
  classical
  set Ψ := testFun φ L x with hΨ
  set H := ∑ z ∈ N, cellData U t A m v f l k z with hH
  have hfin : (cellsMeeting (ellipsoid x ((1 : ℝ) • L))).Finite :=
    finite_cellsMeeting (isBounded_ellipsoid _ _)
  set Mx := hfin.toFinset with hMx
  have hMmem : ∀ z, z ∈ Mx ↔ z ∈ cellsMeeting (ellipsoid x ((1 : ℝ) • L)) := fun z =>
    hfin.mem_toFinset
  have hMN : Mx ⊆ N := fun z hz => hNx z ((hMmem z).1 hz)
  have hΨ1 : ContDiff ℝ 1 Ψ :=
    (contDiff_testFun hφ L x).of_le (by exact_mod_cast le_top)
  have hsupp : cellsMeeting (tsupport Ψ) ⊆ (N : Set (Fin d → ℤ)) := by
    rintro z ⟨q, hq, h⟩
    exact Finset.mem_coe.2 (hNx z ⟨q, hq, tsupport_testFun_subset hφs hdet.ne' x h⟩)
  have hrep := integral_cellStep_mul_fderiv hΨ1 (hasCompactSupport_testFun hφs hdet.ne' x) v w
    N hsupp
  have hcor' : IsCorrection (N : Set (Fin d → ℤ)) y (σ • h) := by
    refine ⟨⟨fun z => isZeroTotal_smul' (hcor.isCurrentField.1 z) σ, fun c => ?_⟩,
      fun z hz => ?_, hcor.volt_eq_zero⟩
    · have h1 := hcor.isCurrentField.2 c
      rw [W3.glueSum_eq] at h1 ⊢
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, h1, mul_zero]
    · rw [Pi.smul_apply, hcor.current_eq_zero z hz, smul_zero]
  have hpair := sq_flatPairing_le (t := t) hU ht hAn hAi hm hsol hN hcor'
    (fun z => Ψ (intVec z) • w)
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hcost' : ∑ z ∈ N, unitPrice U (A z) (cellVolt y z)
        (flatCurrent (Ψ (intVec z) • w) + (σ • h) z) =
      ∑ z ∈ N, unitPrice U (A₀ z) (cellVolt y z)
        (flatCurrent ((σ * Ψ (intVec z)) • w) + h z) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hQ]
    congr 1
    funext a
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, flatCurrent_eq]
    linear_combination h z a * hσ2
  rw [hcost', ← hH] at hpair
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun z _ =>
    cellData_nonneg hAn hAi ht.le hm hsol.1 z
  have hEH : ∑ z ∈ N, cellE A₀ z v ≤ H := by
    refine Finset.sum_le_sum fun z _ => ?_
    have h1 := unitPrice_nonneg (hAn z).transpose (hAi z).transpose U (l z) (hsol.1 z)
    have h2 : 0 ≤ t * ∑ a, m (glue z a) * f (glue z a) ^ 2 :=
      mul_nonneg ht.le (Finset.sum_nonneg fun a _ => mul_nonneg (hm _) (sq_nonneg _))
    unfold cellData
    rw [hE]
    linarith
  have herr := sq_errorTerm_le hU.le hΛw hA₀ hL hdet hρ hLρ hw hφ hφs hM x v N Mx hMN hMmem
    (fun z hz => hbound z ((hMmem z).1 hz)) H hEH
  rw [← hΨ] at herr
  rw [hrep, neg_sq]
  have hpair' := hpair.trans (mul_le_mul_of_nonneg_left hcost
    (mul_nonneg (mul_nonneg (by norm_num) hU.le) hH0))
  refine add_sq_le.trans ?_
  have h3 : errConst d * Mφ ^ 2 * Λc ^ 2 * Λw * U * H / L.det =
      U * H * (errConst d * Mφ ^ 2 * Λc ^ 2 * Λw / L.det) := by ring
  have h4 : U * H * (32 * Mc + 2 * errConst d * Mφ ^ 2 * Λc ^ 2 * Λw / L.det) =
      2 * (16 * U * H * Mc) + 2 * (U * H * (errConst d * Mφ ^ 2 * Λc ^ 2 * Λw / L.det)) := by
    ring
  rw [h4, ← h3]
  linarith

end HDHC.CompactK10
