module

public import HDHC.Proofs.Three.SmoothedVoltage.Calculus
public import HDHC.Proofs.Three.SmoothedVoltage.Cutoff
public import HDHC.Proofs.Compact.ListGeometry

/-!
# The smoothing under the cutoff near one cell

`SmoothedVoltage.Stmt` (node AC17; Theorem `th:ac17`, the estimates (th:cut), (th:rem) and
(th:osc)). Deterministic: from bounds for the derivatives of `A ∇s`, for the oscillation of the cell
means and for `s - c` near the cell `z`, the three bounds of `IsCutSmoothing.oscillation` at `z`.
-/

@[expose] public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC.H10

open CompactK2 CompactK10

variable {d n : ℕ}

/-! ## The box of a cell -/

/-- The points at maximum distance at most `3/2` from `z`. -/
def bigBox (z : Fin d → ℤ) : Set (Vec d) := {y | ∀ i, |y i - z i| ≤ 3 / 2}

theorem intVec_mem_bigBox {z w : Fin d → ℤ} (hw : w ∈ latticeBox 1 z) : intVec w ∈ bigBox z := by
  intro i
  simp only [latticeBox, Finset.mem_Icc, Pi.le_def] at hw
  have h1 : (z i : ℝ) - 1 ≤ w i := by exact_mod_cast hw.1 i
  have h2 : (w i : ℝ) ≤ z i + 1 := by exact_mod_cast hw.2 i
  change |(w i : ℝ) - z i| ≤ 3 / 2
  rw [abs_le]
  constructor <;> linarith

theorem mem_bigBox_of_cell {z : Fin d → ℤ} {y : Vec d} (hy : y - intVec z ∈ closedCell d) :
    y ∈ bigBox z := by
  intro i
  have h : |y i - z i| ≤ 1 / 2 := hy i
  linarith

theorem self_mem_latticeBox (k : ℕ) (z : Fin d → ℤ) : z ∈ latticeBox k z := by
  simp only [latticeBox, Finset.mem_Icc, Pi.le_def]
  exact ⟨fun i => by omega, fun i => by omega⟩

/-- The box of `z` is covered by the closed cells at distance at most one from `z`. -/
theorem exists_cell_of_bigBox {z : Fin d → ℤ} {y : Vec d} (hy : y ∈ bigBox z) :
    ∃ w ∈ latticeBox 1 z, y - intVec w ∈ closedCell d := by
  have h : ∀ i, z i - 1 ≤ min (z i + 1) ⌊y i + 1 / 2⌋ ∧ min (z i + 1) ⌊y i + 1 / 2⌋ ≤ z i + 1 ∧
      |y i - (min (z i + 1) ⌊y i + 1 / 2⌋ : ℤ)| ≤ 1 / 2 := by
    intro i
    have h1 := abs_le.1 (hy i)
    have h2 : z i - 1 ≤ ⌊y i + 1 / 2⌋ := Int.le_floor.2 (by push_cast; linarith [h1.1])
    have h3 := Int.floor_le (y i + 1 / 2)
    have h4 := Int.lt_floor_add_one (y i + 1 / 2)
    refine ⟨le_min (by omega) h2, min_le_left _ _, ?_⟩
    rw [abs_le]
    rcases le_total ⌊y i + 1 / 2⌋ (z i + 1) with h5 | h5
    · rw [min_eq_right h5]
      constructor <;> linarith
    · rw [min_eq_left h5]
      have h6 : ((z i + 1 : ℤ) : ℝ) ≤ ⌊y i + 1 / 2⌋ := by exact_mod_cast h5
      push_cast at h6 ⊢
      constructor <;> linarith [h1.2]
  refine ⟨fun i => min (z i + 1) ⌊y i + 1 / 2⌋, ?_, fun i => (h i).2.2⟩
  simp only [latticeBox, Finset.mem_Icc, Pi.le_def]
  exact ⟨fun i => (h i).1, fun i => (h i).2.1⟩

theorem eLen_sub_le_of_bigBox {z : Fin d → ℤ} {y w : Vec d} (hy : y ∈ bigBox z)
    (hw : w ∈ bigBox z) : eLen (y - w) ≤ 3 * d := by
  refine (eLen_le_iff (by positivity)).2 ?_
  have h : ∀ i, |(y - w) i| ≤ (3 : ℝ) := by
    intro i
    have h1 := abs_le.1 (hy i)
    have h2 := abs_le.1 (hw i)
    rw [Pi.sub_apply, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine (HDHC.vecNormSq_le_of_abs_le h).trans ?_
  have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
  nlinarith

theorem segment_mem_bigBox {z : Fin d → ℤ} {y w : Vec d} (hy : y ∈ bigBox z) (hw : w ∈ bigBox z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : w + t • (y - w) ∈ bigBox z := by
  intro i
  have h1 := abs_le.1 (hy i)
  have h2 := abs_le.1 (hw i)
  have e : (w + t • (y - w)) i - z i = (1 - t) * (w i - z i) + t * (y i - z i) := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [e, abs_le]
  have h3 : 0 ≤ 1 - t := by linarith [ht.2]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2.1 h3, mul_le_mul_of_nonneg_left h1.1 ht.1]
  · nlinarith [mul_le_mul_of_nonneg_left h2.2 h3, mul_le_mul_of_nonneg_left h1.2 ht.1]

/-! ## Gradients -/

theorem vecDot_vecGrad (f : Vec d → ℝ) (y v : Vec d) :
    vecDot (vecGrad f y) v = fderiv ℝ f y v := by
  conv_rhs => rw [pi_eq_sum_univ' v]
  rw [map_sum, vecDot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, vecGrad, mul_comm]

theorem abs_vecDot_le (a b : Vec d) : |vecDot a b| ≤ eLen a * eLen b := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (eLen_nonneg _) (eLen_nonneg _))
  rw [mul_pow, ← vecNormSq_eq_eLen_sq, ← vecNormSq_eq_eLen_sq]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simpa [vecNormSq, vecDot, sq] using h

theorem le_of_sq_le_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b * a) : a ≤ b := by
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0]; exact hb
  · rw [sq] at h
    exact le_of_mul_le_mul_right h h0

theorem vecGrad_eq_zero_of_eventually {f : Vec d → ℝ} {y : Vec d}
    (h : ∀ᶠ y' in nhds y, f y' = 0) : vecGrad f y = 0 := by
  have h' : f =ᶠ[nhds y] fun _ => (0 : ℝ) := h
  funext i
  rw [vecGrad, h'.fderiv_eq]
  simp

/-! ## The setting -/

/-- `L = S A`, the bounds for `A⁻¹` and for the skew matrix, and the bounds for the derivatives of
the cutoff. -/
structure CutGeom (d : ℕ) (A K L : Mat d) (S κ C₁ C₂ : ℝ) (χ : Vec d → ℝ) : Prop where
  dim : 1 ≤ d
  symm : Aᵀ = A
  det : IsUnit A.det
  eq : L = S • A
  pos : 0 < S
  one_le : 1 ≤ κ
  inv_le : ∀ a, eLen (A⁻¹ *ᵥ a) ≤ κ * eLen a
  skew_le : ∀ a, eLen (K *ᵥ a) ≤ κ * eLen (A *ᵥ a)
  smooth : ContDiff ℝ ∞ χ
  nonneg : ∀ y, 0 ≤ χ y
  le_one : ∀ y, χ y ≤ 1
  C₁_nonneg : 0 ≤ C₁
  C₂_nonneg : 0 ≤ C₂
  deriv1 : ∀ (j : Fin 1 → Fin d) y, |coordDeriv L j χ y| ≤ C₁
  deriv2 : ∀ (j : Fin 2 → Fin d) y, |coordDeriv L j χ y| ≤ C₂

namespace CutGeom

variable {A K L : Mat d} {S κ C₁ C₂ : ℝ} {χ : Vec d → ℝ} (h : CutGeom d A K L S κ C₁ C₂ χ)
include h

theorem isUnit_L : IsUnit L.det := by
  rw [h.eq, det_smul]
  exact ((isUnit_iff_ne_zero.2 h.pos.ne').pow _).mul h.det

theorem eLen_Linv_le (v : Vec d) : eLen (L⁻¹ *ᵥ v) ≤ κ * eLen v / S := by
  rw [h.eq, TrialLoad.inv_smul_mat h.pos.ne' h.det, smul_mulVec, eLen_smul,
    abs_of_nonneg (inv_nonneg.2 h.pos.le), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (h.inv_le v) h.pos.le

theorem L_mulVec (u : Vec d) : A *ᵥ u = S⁻¹ • (L *ᵥ u) := by
  rw [h.eq, smul_mulVec, smul_smul, inv_mul_cancel₀ h.pos.ne', one_smul]

theorem vecNormSq_A (u : Vec d) : eLen (A *ᵥ u) ^ 2 = vecDot u (A *ᵥ (A *ᵥ u)) := by
  rw [← vecNormSq_eq_eLen_sq, vecNormSq, vecDot_eq_dotProduct, vecDot_eq_dotProduct]
  conv_rhs => rw [dotProduct_mulVec, ← mulVec_transpose, h.symm]

theorem abs_fderiv_chi_L (y u : Vec d) : |fderiv ℝ χ y (L *ᵥ u)| ≤ d * eLen u * C₁ := by
  have e : L⁻¹ *ᵥ (L *ᵥ u) = u := by
    rw [mulVec_mulVec, nonsing_inv_mul L h.isUnit_L, one_mulVec]
  have h1 := norm_fderiv_le_coord h.isUnit_L h.smooth (y := y) (v := L *ᵥ u) (G := C₁)
    fun i => by rw [Real.norm_eq_abs]; exact h.deriv1 _ _
  rwa [e, Real.norm_eq_abs] at h1

theorem abs_fderiv_chi (y v : Vec d) : |fderiv ℝ χ y v| ≤ d * C₁ * κ / S * eLen v := by
  have h1 := norm_fderiv_le_coord h.isUnit_L h.smooth (y := y) (v := v) (G := C₁)
    fun i => by rw [Real.norm_eq_abs]; exact h.deriv1 _ _
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have h2 := h.eLen_Linv_le v
  calc (d : ℝ) * eLen (L⁻¹ *ᵥ v) * C₁ ≤ d * (κ * eLen v / S) * C₁ := by
        have := h.C₁_nonneg
        gcongr
    _ = _ := by ring

/-- `|A ∇χ| ≤ d C₁ / S`. -/
theorem eLen_A_grad (y : Vec d) : eLen (A *ᵥ vecGrad χ y) ≤ d * C₁ / S := by
  refine le_of_sq_le_mul (eLen_nonneg _)
    (div_nonneg (mul_nonneg (Nat.cast_nonneg d) h.C₁_nonneg) h.pos.le) ?_
  set u := A *ᵥ vecGrad χ y with hu
  have e : eLen u ^ 2 = S⁻¹ * fderiv ℝ χ y (L *ᵥ u) := by
    rw [hu, h.vecNormSq_A, ← hu, vecDot_vecGrad, h.L_mulVec u, map_smul, smul_eq_mul]
  rw [e]
  have h1 := (le_abs_self _).trans (h.abs_fderiv_chi_L y u)
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h.pos.le)).trans_eq ?_
  ring

/-- `|A (∇χ(y) - ∇χ(w))| ≤ d² C₂ κ |y - w| / S²`. -/
theorem eLen_A_grad_sub (y w : Vec d) :
    eLen (A *ᵥ (vecGrad χ y - vecGrad χ w)) ≤ d ^ 2 * C₂ * κ * eLen (y - w) / S ^ 2 := by
  have hκ : 0 ≤ κ := zero_le_one.trans h.one_le
  have hg : ∀ i : Fin d, ‖coordDeriv L ![i] χ y - coordDeriv L ![i] χ w‖ ≤
      d * (κ * eLen (y - w) / S) * C₂ := by
    intro i
    have hsm := contDiff_coordDeriv L ![i] h.smooth
    refine norm_sub_le_of_segment hsm y w fun t _ => ?_
    refine (norm_fderiv_le_coord h.isUnit_L hsm (G := C₂) fun k => ?_).trans ?_
    · obtain ⟨I', hI'⟩ := exists_coordDeriv_comp L h.smooth le_rfl ![i] ![k]
      rw [hI', Real.norm_eq_abs]
      exact h.deriv2 _ _
    · have := h.C₂_nonneg
      gcongr
      exact h.eLen_Linv_le _
  refine le_of_sq_le_mul (eLen_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (sq_nonneg _) h.C₂_nonneg) hκ) (eLen_nonneg _)) (sq_nonneg _)) ?_
  set u := A *ᵥ (vecGrad χ y - vecGrad χ w) with hu
  have e : eLen u ^ 2 = S⁻¹ * (fderiv ℝ χ y (L *ᵥ u) - fderiv ℝ χ w (L *ᵥ u)) := by
    rw [hu, h.vecNormSq_A, ← hu]
    have e1 : vecDot (vecGrad χ y - vecGrad χ w) (A *ᵥ u) =
        vecDot (vecGrad χ y) (A *ᵥ u) - vecDot (vecGrad χ w) (A *ᵥ u) := by
      simp only [vecDot_eq_dotProduct, sub_dotProduct]
    rw [e1, vecDot_vecGrad, vecDot_vecGrad, h.L_mulVec u, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, mul_sub]
  have e2 : ∀ z, fderiv ℝ χ z (L *ᵥ u) = ∑ i, u i * coordDeriv L ![i] χ z := by
    intro z
    have e3 : L⁻¹ *ᵥ (L *ᵥ u) = u := by
      rw [mulVec_mulVec, nonsing_inv_mul L h.isUnit_L, one_mulVec]
    rw [fderiv_eq_sum_coord h.isUnit_L h.smooth, e3]
    simp only [smul_eq_mul]
  have h1 : fderiv ℝ χ y (L *ᵥ u) - fderiv ℝ χ w (L *ᵥ u) ≤
      d * (eLen u * (d * (κ * eLen (y - w) / S) * C₂)) := by
    rw [e2, e2, ← Finset.sum_sub_distrib]
    have h2 : ∀ i, u i * coordDeriv L ![i] χ y - u i * coordDeriv L ![i] χ w ≤
        eLen u * (d * (κ * eLen (y - w) / S) * C₂) := by
      intro i
      rw [← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (CompactK2.abs_apply_le_eLen _ _)
        (by rw [← Real.norm_eq_abs]; exact hg i) (abs_nonneg _) (eLen_nonneg _)
    refine (Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [e]
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h.pos.le)).trans_eq ?_
  ring

theorem abs_chi_sub (y w : Vec d) : |χ y - χ w| ≤ d * C₁ * κ / S * eLen (y - w) := by
  rw [← Real.norm_eq_abs]
  exact norm_sub_le_of_segment h.smooth y w fun t _ => by
    rw [Real.norm_eq_abs]
    exact h.abs_fderiv_chi _ _

section Smooth

variable {s : Vec d → ℝ} (hs : ContDiff ℝ ∞ s) {z : Fin d → ℤ} {G : ℝ}
  (hG : ∀ y ∈ bigBox z, ∀ k ≤ 1, ∀ j : Fin k → Fin d,
    eLen (coordDeriv L j (fun y => A *ᵥ vecGrad s y) y) ≤ G)
include hs

omit h in
theorem contDiff_grad : ContDiff ℝ ∞ fun y => A *ᵥ vecGrad s y := by
  have h1 : ContDiff ℝ ∞ (vecGrad s) :=
    contDiff_pi.2 fun i => (hs.fderiv_right (by simp)).clm_apply contDiff_const
  exact (Matrix.mulVecLin A).toContinuousLinearMap.contDiff.comp h1

include hG

omit hs h in
theorem eLen_grad_le {y : Vec d} (hy : y ∈ bigBox z) : eLen (A *ᵥ vecGrad s y) ≤ G := by
  have h1 := hG y hy 0 (Nat.zero_le _) Fin.elim0
  rwa [coordDeriv_zero] at h1

omit hs h in
theorem G_nonneg : 0 ≤ G := by
  refine (eLen_nonneg _).trans (eLen_grad_le hG (y := intVec z) ?_)
  exact intVec_mem_bigBox (self_mem_latticeBox 1 z)

theorem eLen_grad_sub {y w : Vec d} (hy : y ∈ bigBox z) (hw : w ∈ bigBox z) :
    eLen (A *ᵥ vecGrad s y - A *ᵥ vecGrad s w) ≤ d * (κ * eLen (y - w) / S) * G := by
  set f : Vec d → EuclideanSpace ℝ (Fin d) := fun y => WithLp.toLp 2 (A *ᵥ vecGrad s y) with hf
  have hfg := contDiff_grad (A := A) hs
  let T : Vec d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).symm.toContinuousLinearMap
  have hfc : ContDiff ℝ ∞ f := T.contDiff.comp hfg
  have h1 : ‖f y - f w‖ ≤ d * (κ * eLen (y - w) / S) * G := by
    refine norm_sub_le_of_segment hfc y w fun t ht => ?_
    refine (norm_fderiv_le_coord h.isUnit_L hfc (G := G) fun i => ?_).trans ?_
    · have e : coordDeriv L ![i] f (w + t • (y - w)) =
          T (coordDeriv L ![i] (fun y => A *ᵥ vecGrad s y) (w + t • (y - w))) :=
        coordDeriv_clm L _ hfg T _
      rw [e]
      exact hG _ (segment_mem_bigBox hy hw ht) 1 le_rfl _
    · have := G_nonneg hG
      gcongr
      exact h.eLen_Linv_le _
  exact h1

theorem abs_s_sub {y w : Vec d} (hy : y ∈ bigBox z) (hw : w ∈ bigBox z) :
    |s y - s w| ≤ κ * G * eLen (y - w) := by
  rw [← Real.norm_eq_abs]
  refine norm_sub_le_of_segment hs y w fun t ht => ?_
  rw [Real.norm_eq_abs, ← vecDot_vecGrad]
  refine (abs_vecDot_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (eLen_nonneg _))
  have h1 := h.inv_le (A *ᵥ vecGrad s (w + t • (y - w)))
  rw [inv_mulVec_mulVec h.det.ne_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (eLen_grad_le hG (segment_mem_bigBox hy hw ht))
    (zero_le_one.trans h.one_le))

/-- The one estimate behind the three bounds. -/
theorem eLen_key {y w : Vec d} (hy : y ∈ bigBox z) (hw : w ∈ bigBox z) (α β : ℝ) :
    eLen (A *ᵥ (χ y • vecGrad s y - χ w • vecGrad s w + α • vecGrad χ y +
        β • (vecGrad χ y - vecGrad χ w))) ≤
      3 * d ^ 3 * (1 + C₁ + C₂) * κ * ((G + |α|) / S + |β| / S ^ 2) := by
  have hκ : 0 ≤ κ := zero_le_one.trans h.one_le
  have hS := h.pos
  have hC₁ := h.C₁_nonneg
  have hC₂ := h.C₂_nonneg
  have hG0 := G_nonneg hG
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast h.dim
  have hd2 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := pow_le_pow_right₀ hd1 (by norm_num)
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ 3 := le_self_pow₀ hd1 (by norm_num)
  have hyw := eLen_sub_le_of_bigBox hy hw
  have e : A *ᵥ (χ y • vecGrad s y - χ w • vecGrad s w + α • vecGrad χ y +
        β • (vecGrad χ y - vecGrad χ w)) =
      χ y • (A *ᵥ vecGrad s y - A *ᵥ vecGrad s w) + (χ y - χ w) • (A *ᵥ vecGrad s w) +
        α • (A *ᵥ vecGrad χ y) + β • (A *ᵥ (vecGrad χ y - vecGrad χ w)) := by
    simp only [mulVec_add, mulVec_sub, mulVec_smul]
    module
  have h1 : eLen (χ y • (A *ᵥ vecGrad s y - A *ᵥ vecGrad s w)) ≤ 3 * d ^ 2 * κ * G / S := by
    rw [eLen_smul, abs_of_nonneg (h.nonneg y)]
    refine (mul_le_of_le_one_left (eLen_nonneg _) (h.le_one y)).trans
      ((h.eLen_grad_sub hs hG hy hw).trans ?_)
    calc (d : ℝ) * (κ * eLen (y - w) / S) * G ≤ d * (κ * (3 * d) / S) * G := by gcongr
      _ = _ := by ring
  have h2 : eLen ((χ y - χ w) • (A *ᵥ vecGrad s w)) ≤ 3 * d ^ 2 * C₁ * κ * G / S := by
    rw [eLen_smul]
    have h3 : |χ y - χ w| ≤ d * C₁ * κ / S * (3 * d) :=
      (h.abs_chi_sub y w).trans (mul_le_mul_of_nonneg_left hyw (by positivity))
    refine (mul_le_mul h3 (eLen_grad_le hG hw) (eLen_nonneg _) (by positivity)).trans_eq ?_
    ring
  have h4 : eLen (α • (A *ᵥ vecGrad χ y)) ≤ d * C₁ * |α| / S := by
    rw [eLen_smul]
    refine (mul_le_mul_of_nonneg_left (h.eLen_A_grad y) (abs_nonneg _)).trans_eq ?_
    ring
  have h5 : eLen (β • (A *ᵥ (vecGrad χ y - vecGrad χ w))) ≤
      3 * d ^ 3 * C₂ * κ * |β| / S ^ 2 := by
    rw [eLen_smul]
    have h6 : eLen (A *ᵥ (vecGrad χ y - vecGrad χ w)) ≤ d ^ 2 * C₂ * κ * (3 * d) / S ^ 2 :=
      (h.eLen_A_grad_sub y w).trans (by gcongr)
    refine (mul_le_mul_of_nonneg_left h6 (abs_nonneg _)).trans_eq ?_
    ring
  rw [e]
  refine (eLen_add_le _ _).trans ((add_le_add ((eLen_add_le _ _).trans
    (add_le_add ((eLen_add_le _ _).trans (add_le_add h1 h2)) h4)) h5).trans ?_)
  set P : ℝ := 3 * d ^ 3 * (1 + C₁ + C₂) * κ with hP
  have c1 : 3 * d ^ 2 * κ * (1 + C₁) ≤ P := by
    have h7 : (d : ℝ) ^ 2 * (1 + C₁) ≤ d ^ 3 * (1 + C₁ + C₂) :=
      mul_le_mul hd2 (by linarith) (by linarith) (by positivity)
    have h8 := mul_le_mul_of_nonneg_right h7 hκ
    rw [hP]
    linarith
  have c2 : d * C₁ ≤ P := by
    have h7 : (d : ℝ) * C₁ ≤ d ^ 3 * (1 + C₁ + C₂) :=
      mul_le_mul hdd (by linarith) hC₁ (by positivity)
    have h8 : (d : ℝ) ^ 3 * (1 + C₁ + C₂) * 1 ≤ d ^ 3 * (1 + C₁ + C₂) * (3 * κ) :=
      mul_le_mul_of_nonneg_left (by linarith [h.one_le]) (by positivity)
    rw [hP]
    linarith
  have c3 : 3 * d ^ 3 * C₂ * κ ≤ P := by
    have h7 : (d : ℝ) ^ 3 * C₂ ≤ d ^ 3 * (1 + C₁ + C₂) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h8 := mul_le_mul_of_nonneg_right h7 hκ
    rw [hP]
    linarith
  have d1 := mul_le_mul_of_nonneg_right c1 (div_nonneg hG0 hS.le)
  have d2 := mul_le_mul_of_nonneg_right c2 (div_nonneg (abs_nonneg α) hS.le)
  have d3 := mul_le_mul_of_nonneg_right c3 (div_nonneg (abs_nonneg β) (sq_nonneg S))
  have e1 : 3 * d ^ 2 * κ * G / S + 3 * d ^ 2 * C₁ * κ * G / S =
      3 * d ^ 2 * κ * (1 + C₁) * (G / S) := by ring
  have e2 : d * C₁ * |α| / S = d * C₁ * (|α| / S) := by ring
  have e3 : 3 * d ^ 3 * C₂ * κ * |β| / S ^ 2 = 3 * d ^ 3 * C₂ * κ * (|β| / S ^ 2) := by ring
  have e4 : P * ((G + |α|) / S + |β| / S ^ 2) =
      P * (G / S) + P * (|α| / S) + P * (|β| / S ^ 2) := by ring
  rw [e1, e2, e3, e4]
  exact add_le_add (add_le_add d1 d2) d3

end Smooth

end CutGeom

/-! ## The three bounds of `IsCutSmoothing` -/

/-- The constant of the bounds near one cell. -/
def cellConst (d : ℕ) (κ C₁ C₂ : ℝ) : ℝ := 12 * d ^ 4 * (1 + C₁ + C₂) * κ ^ 3

theorem cellConst_nonneg {κ C₁ C₂ : ℝ} (hκ : 0 ≤ κ) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) :
    0 ≤ cellConst d κ C₁ C₂ := by
  unfold cellConst
  have : 0 ≤ 1 + C₁ + C₂ := by linarith
  positivity

/-- The bounds of `IsCutSmoothing.oscillation` at the cell `z` with the number `ρ`. -/
def IsCellBound (K : Mat d) (χ s : Vec d → ℝ) (v : Contact d n → ℝ) (z : Fin d → ℤ) (ρ : ℝ) :
    Prop :=
  HasLipBound (cutError χ s v z) ρ ∧
    (∀ y, y - intVec z ∈ closedCell d →
      vecNormSq (K *ᵥ (cutGrad χ s v y - cutSlope χ s v z)) ≤ ρ ^ 2) ∧
    ∀ z' ∈ latticeBox 1 z, vecNormSq (K *ᵥ (cutSlope χ s v z - cutSlope χ s v z')) ≤ ρ ^ 2

theorem CutGeom.isCellBound {A K L : Mat d} {S κ C₁ C₂ : ℝ} {χ s : Vec d → ℝ}
    (h : CutGeom d A K L S κ C₁ C₂ χ) (hs : ContDiff ℝ ∞ s) (v : Contact d n → ℝ)
    (z : Fin d → ℤ) {G I Δ : ℝ}
    (hG : ∀ y ∈ bigBox z, ∀ k ≤ 1, ∀ j : Fin k → Fin d,
      eLen (coordDeriv L j (fun y => A *ᵥ vecGrad s y) y) ≤ G)
    (hI1 : ∀ y, y - intVec z ∈ closedCell d → |interp v y - areaMean (cellVolt v z)| ≤ I)
    (hI2 : ∀ w ∈ latticeBox 1 z, |areaMean (cellVolt v w) - areaMean (cellVolt v z)| ≤ I)
    (hΔ : ∀ w ∈ latticeBox 1 z, |s (intVec w) - areaMean (cellVolt v w)| ≤ Δ) :
    IsCellBound K χ s v z (cellConst d κ C₁ C₂ * ((G + I) / S + Δ / S ^ 2)) := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans h.one_le
  have hS := h.pos
  have hC₁ := h.C₁_nonneg
  have hC₂ := h.C₂_nonneg
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast h.dim
  have hzbox : intVec z ∈ bigBox z := intVec_mem_bigBox (self_mem_latticeBox 1 z)
  have hG0 := CutGeom.G_nonneg hG
  have hcell0 : intVec z - intVec z ∈ closedCell d := fun i => by simp
  have hI0 : 0 ≤ I := (abs_nonneg _).trans (hI1 _ hcell0)
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans (hΔ z (self_mem_latticeBox 1 z))
  set E : ℝ := (G + I) / S + Δ / S ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  set ρ := cellConst d κ C₁ C₂ * E with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg (cellConst_nonneg hκ0 hC₁ hC₂) hE0
  -- the common bound
  have key : ∀ y w : Vec d, y ∈ bigBox z → w ∈ bigBox z → ∀ α β : ℝ,
      |α| ≤ 3 * d * κ * G + I → |β| ≤ Δ →
      let V := χ y • vecGrad s y - χ w • vecGrad s w + α • vecGrad χ y +
        β • (vecGrad χ y - vecGrad χ w)
      eLen V ≤ ρ ∧ eLen (K *ᵥ V) ≤ ρ := by
    intro y w hy hw α β hα hβ V
    have h1 := h.eLen_key hs hG hy hw α β
    have h2 : (G + |α|) / S + |β| / S ^ 2 ≤ 4 * d * κ * E := by
      have h3 : G + |α| ≤ 4 * d * κ * (G + I) := by
        have h4 : (1 : ℝ) ≤ d * κ := one_le_mul_of_one_le_of_one_le hd1 h.one_le
        nlinarith [mul_le_mul_of_nonneg_right h4 hG0, mul_le_mul_of_nonneg_right h4 hI0]
      have h5 : Δ ≤ 4 * d * κ * Δ := by
        have h4 : (1 : ℝ) ≤ 4 * d * κ := by
          nlinarith [one_le_mul_of_one_le_of_one_le hd1 h.one_le]
        exact le_mul_of_one_le_left hΔ0 h4
      have e : 4 * d * κ * E = 4 * d * κ * (G + I) / S + 4 * d * κ * Δ / S ^ 2 := by
        rw [hE]; ring
      rw [e]
      exact add_le_add (div_le_div_of_nonneg_right h3 hS.le)
        (div_le_div_of_nonneg_right (hβ.trans h5) (sq_nonneg _))
    have h6 : eLen (A *ᵥ V) ≤ 12 * d ^ 4 * (1 + C₁ + C₂) * κ ^ 2 * E := by
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
      ring
    have h7 : κ * (12 * d ^ 4 * (1 + C₁ + C₂) * κ ^ 2 * E) = ρ := by
      rw [hρ, cellConst]; ring
    have h8 := mul_le_mul_of_nonneg_left h6 hκ0
    rw [h7] at h8
    refine ⟨?_, (h.skew_le V).trans h8⟩
    have h9 := h.inv_le (A *ᵥ V)
    rw [inv_mulVec_mulVec h.det.ne_zero] at h9
    exact h9.trans h8
  have hsq : ∀ V : Vec d, eLen V ≤ ρ → vecNormSq V ≤ ρ ^ 2 := fun V hV => by
    rw [vecNormSq_eq_eLen_sq]
    exact pow_le_pow_left₀ (eLen_nonneg _) hV 2
  have hss : ∀ y w : Vec d, y ∈ bigBox z → w ∈ bigBox z → |s y - s w| ≤ 3 * d * κ * G := by
    intro y w hy hw
    refine (h.abs_s_sub hs hG hy hw).trans ?_
    refine (mul_le_mul_of_nonneg_left (eLen_sub_le_of_bigBox hy hw)
      (mul_nonneg hκ0 hG0)).trans_eq ?_
    ring
  have hzz := hΔ z (self_mem_latticeBox 1 z)
  refine ⟨?_, ?_, ?_⟩
  · -- the remainder
    set c := areaMean (cellVolt v z) with hc
    set p := cutSlope χ s v z with hp
    set R : Vec d → ℝ := fun y => χ y * (s y - c) - vecDot p (y - intVec z) with hR
    have hlin : ∀ y, HasFDerivAt (fun y => vecDot p (y - intVec z))
        (∑ i, p i • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)) y := by
      intro y
      have e : (fun y : Vec d => vecDot p (y - intVec z)) =
          fun y => ∑ i, p i * (y i - intVec z i) := rfl
      rw [e]
      exact HasFDerivAt.fun_sum fun i _ =>
        ((hasFDerivAt_apply i y).sub_const _).const_mul (p i)
    have hRs : ContDiff ℝ ∞ R := by
      refine (h.smooth.mul (hs.sub contDiff_const)).sub ?_
      change ContDiff ℝ ∞ fun y : Vec d => ∑ i, p i * (y i - intVec z i)
      exact ContDiff.sum fun i _ => contDiff_const.mul ((contDiff_apply ℝ ℝ i).sub contDiff_const)
    have hdR : ∀ y v', fderiv ℝ R y v' =
        vecDot (χ y • vecGrad s y - χ (intVec z) • vecGrad s (intVec z) +
          (s y - s (intVec z)) • vecGrad χ y +
          (s (intVec z) - c) • (vecGrad χ y - vecGrad χ (intVec z))) v' := by
      intro y v'
      have h1 := ((h.smooth.differentiable (by simp) y).hasFDerivAt.mul
        (((hs.differentiable (by simp)) y).hasFDerivAt.sub_const c)).sub (hlin y)
      rw [show fderiv ℝ R y = _ from h1.fderiv]
      have e2 : ∀ q : Vec d, (∑ i, p i •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)) q = vecDot p q := by
        intro q
        simp [vecDot]
      simp only [_root_.sub_apply, _root_.add_apply,
        _root_.smul_apply, smul_eq_mul, e2, ← vecDot_vecGrad]
      rw [hp, cutSlope, ← hc]
      simp only [vecDot_eq_dotProduct, add_dotProduct, sub_dotProduct, smul_dotProduct,
        smul_eq_mul]
      ring
    intro a b
    have hpt : ∀ a : Terminal d n, intVec z + a.point - intVec z ∈ closedCell d := by
      intro a
      rw [add_sub_cancel_left]
      intro i
      exact Terminal.point_mem a i
    have e : ∀ a : Terminal d n, cutError χ s v z a = R (intVec z + a.point) := by
      intro a
      simp only [cutError, hR, add_sub_cancel_left, cellFlatVolt, ← hc, ← hp]
    rw [e a, e b, eucDist, vecNormSq_eq_eLen_sq, Real.sqrt_sq (eLen_nonneg _),
      ← Real.norm_eq_abs]
    have hya := mem_bigBox_of_cell (hpt a)
    have hyb := mem_bigBox_of_cell (hpt b)
    have e3 : intVec z + a.point - (intVec z + b.point) = a.point - b.point :=
      add_sub_add_left_eq_sub _ _ _
    refine norm_sub_le_of_segment hRs _ _ fun t ht => ?_
    rw [e3, Real.norm_eq_abs, hdR]
    refine (abs_vecDot_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (eLen_nonneg _))
    have hm := segment_mem_bigBox hya hyb ht
    rw [e3] at hm
    exact (key _ _ hm hzbox _ _ ((hss _ _ hm hzbox).trans (le_add_of_nonneg_right hI0)) hzz).1
  · intro y hy
    refine hsq _ ?_
    have hyb := mem_bigBox_of_cell hy
    have e : cutGrad χ s v y - cutSlope χ s v z =
        χ y • vecGrad s y - χ (intVec z) • vecGrad s (intVec z) +
          ((s y - s (intVec z)) - (interp v y - areaMean (cellVolt v z))) • vecGrad χ y +
          (s (intVec z) - areaMean (cellVolt v z)) • (vecGrad χ y - vecGrad χ (intVec z)) := by
      rw [cutGrad, cutSlope]
      module
    rw [e]
    refine (key _ _ hyb hzbox _ _ ((abs_sub _ _).trans ?_) hzz).2
    exact add_le_add (hss _ _ hyb hzbox) (hI1 y hy)
  · intro w hw
    refine hsq _ ?_
    have hwb := intVec_mem_bigBox hw
    have e : cutSlope χ s v z - cutSlope χ s v w =
        χ (intVec z) • vecGrad s (intVec z) - χ (intVec w) • vecGrad s (intVec w) +
          ((s (intVec z) - s (intVec w)) -
            (areaMean (cellVolt v z) - areaMean (cellVolt v w))) • vecGrad χ (intVec z) +
          (s (intVec w) - areaMean (cellVolt v w)) •
            (vecGrad χ (intVec z) - vecGrad χ (intVec w)) := by
      rw [cutSlope, cutSlope]
      module
    rw [e]
    refine (key _ _ hzbox hwb _ _ ((abs_sub _ _).trans ?_) (hΔ w hw)).2
    refine add_le_add (hss _ _ hzbox hwb) ?_
    rw [abs_sub_comm]
    exact hI2 w hw

/-- All bounds vanish at a cell near which the cutoff is zero. -/
theorem isCellBound_zero (K : Mat d) {χ s : Vec d → ℝ} (v : Contact d n → ℝ) {z : Fin d → ℤ}
    (h0 : ∀ w ∈ latticeBox 1 z, ∀ y, y - intVec w ∈ closedCell d → χ y = 0) :
    IsCellBound K χ s v z 0 := by
  have hev : ∀ y : Vec d, (∀ i, |y i - z i| ≤ 1 / 2) → ∀ᶠ y' in nhds y, χ y' = 0 := by
    intro y hy
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds y (by norm_num : (0 : ℝ) < 1 / 2))
      fun y' hy' => ?_
    have h1 : ∀ i, |y' i - z i| ≤ 1 := by
      intro i
      have h2 : |y' i - y i| ≤ 1 / 2 := by
        have h3 := (norm_le_pi_norm (y' - y) i)
        rw [mem_ball_iff_norm] at hy'
        exact (h3.trans hy'.le)
      have := abs_sub_le (y' i) (y i) (z i)
      linarith [hy i]
    have h4 : y' ∈ bigBox z := fun i => (h1 i).trans (by norm_num)
    have h5 : ∀ i, z i - 1 ≤ ⌊y' i + 1 / 2⌋ ∧ ⌊y' i + 1 / 2⌋ ≤ z i + 1 := by
      intro i
      have h6 := abs_le.1 (h1 i)
      refine ⟨Int.le_floor.2 (by push_cast; linarith [h6.1]), ?_⟩
      have h7 : ⌊y' i + 1 / 2⌋ < z i + 2 := Int.floor_lt.2 (by push_cast; linarith [h6.2])
      omega
    refine h0 (fun i => ⌊y' i + 1 / 2⌋) ?_ y' fun i => ?_
    · simp only [latticeBox, Finset.mem_Icc, Pi.le_def]
      exact ⟨fun i => (h5 i).1, fun i => (h5 i).2⟩
    · change |y' i - (⌊y' i + 1 / 2⌋ : ℝ)| ≤ 1 / 2
      have h8 := Int.floor_le (y' i + 1 / 2)
      have h9 := Int.lt_floor_add_one (y' i + 1 / 2)
      rw [abs_le]
      constructor <;> linarith
  have hgrad : ∀ y : Vec d, (∀ i, |y i - z i| ≤ 1 / 2) → vecGrad χ y = 0 := fun y hy =>
    vecGrad_eq_zero_of_eventually (hev y hy)
  have hchi : ∀ y, y - intVec z ∈ closedCell d → χ y = 0 := fun y hy =>
    h0 z (self_mem_latticeBox 1 z) y hy
  have hcen : ∀ w ∈ latticeBox 1 z, cutSlope χ s v w = 0 := by
    intro w hw
    have h1 : χ (intVec w) = 0 := h0 w hw _ fun i => by simp
    have h2 : vecGrad χ (intVec w) = 0 := by
      refine vecGrad_eq_zero_of_eventually ?_
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds (intVec w)
        (by norm_num : (0 : ℝ) < 1 / 2)) fun y' hy' => h0 w hw y' fun i => ?_
      rw [mem_ball_iff_norm] at hy'
      exact (norm_le_pi_norm (y' - intVec w) i).trans hy'.le
    rw [cutSlope, h1, h2, zero_smul, smul_zero, add_zero]
  have hz := hcen z (self_mem_latticeBox 1 z)
  refine ⟨?_, ?_, ?_⟩
  · have e : ∀ a : Terminal d n, cutError χ s v z a = 0 := by
      intro a
      have h1 : χ (intVec z + a.point) = 0 := by
        refine hchi _ fun i => ?_
        rw [add_sub_cancel_left]
        exact Terminal.point_mem a i
      rw [cutError, h1, hz, zero_mul, zero_sub, cellFlatVolt, neg_eq_zero]
      simp [vecDot]
    intro a b
    rw [e a, e b, sub_self, abs_zero, zero_mul]
  · intro y hy
    have h1 := hchi y hy
    have h2 := hgrad y fun i => hy i
    rw [cutGrad, h1, h2, hz, zero_smul, smul_zero, add_zero, sub_zero, mulVec_zero]
    simp [vecNormSq, vecDot]
  · intro w hw
    rw [hz, hcen w hw, sub_zero, mulVec_zero]
    simp [vecNormSq, vecDot]

end HDHC.H10
