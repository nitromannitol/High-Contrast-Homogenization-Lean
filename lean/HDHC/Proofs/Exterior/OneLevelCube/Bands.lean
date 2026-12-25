module

public import HDHC.Proofs.Exterior.OneLevelCube.Fields
public import HDHC.Proofs.Compact.FaceValues
public import HDHC.Proofs.Compact.FirstAverages
public import HDHC.Proofs.Compact.MeanPotential.Segment
public import HDHC.Defs.Exterior.Trial

/-!
# The bands and the remainder on one cell, for `OneLevelCube.Stmt`

Pointwise bounds on a cell of the potential and of the tensor of one band, by `bandSup`, and the
centered price of a voltage and a current that come from a function with bounded derivatives and a
bounded field.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X4

open MeanPotential PotentialMoments PriceRules K7

variable {d n : ℕ}

/-! ## Norms -/

theorem norm_le_of_enorm_le {V : Type*} [SeminormedAddGroup V] {x : V} {Z : ℝ≥0∞} (hZ : Z ≠ ⊤)
    (h : ‖x‖ₑ ≤ Z) : ‖x‖ ≤ Z.toReal := by
  have := ENNReal.toReal_mono hZ h
  rwa [toReal_enorm] at this

theorem mem_cell_iff_cellAt {w : Fin d → ℤ} {y : Vec d} :
    y - intVec w ∈ closedCell d ↔ y ∈ cellAt (intVec w) := mem_cellAt.symm

theorem convex_cellAt (a : Vec d) : Convex ℝ (cellAt a) :=
  convex_pi fun _ _ => convex_Icc _ _

theorem point_sub_mem_cell (w : Fin d → ℤ) (a : Terminal d n) :
    intVec w + a.point - intVec w ∈ closedCell d := by
  rw [add_sub_cancel_left]
  exact Terminal.point_mem a

/-! ## Voltages and face currents -/

/-- A function with bounded partial derivatives on a cell is Lipschitz at its terminals. -/
theorem hasLipBound_of_deriv_le {g : Vec d → ℝ} (hg : Differentiable ℝ g) (w : Fin d → ℤ) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ y, y - intVec w ∈ closedCell d → ∀ i, |vecGrad g y i| ≤ B) :
    HasLipBound (fun a : Terminal d n => g (intVec w + a.point)) (d * B) := by
  intro a b
  have hb : ∀ y ∈ cellAt (intVec w), ‖fderiv ℝ g y‖ ≤ d * B := by
    intro y hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have e : fderiv ℝ g y v = ∑ i, v i * vecGrad g y i := by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_smul, smul_eq_mul, vecGrad]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ i ∈ Finset.univ, ‖v i * vecGrad g y i‖ ≤ ‖v‖ * B := by
      intro i _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm v i) (h y (mem_cell_iff_cellAt.2 hy) i) (norm_nonneg _)
        (norm_nonneg _)
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h2 := (convex_cellAt (intVec w)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hg y) hb (mem_cell_iff_cellAt.1 (point_sub_mem_cell w b))
    (mem_cell_iff_cellAt.1 (point_sub_mem_cell w a))
  rw [Real.norm_eq_abs] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [add_sub_add_left_eq_sub]
  exact K9.norm_le_eucDist _ _

theorem abs_vecDot_normal_le (v : Vec d) (a : Terminal d n) : |vecDot v a.normal| ≤ ‖v‖ := by
  have e : vecDot v a.normal = v a.dir * a.sign := by
    simp only [vecDot, Terminal.normal, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have h : |a.sign| = 1 := by
    unfold Terminal.sign
    split_ifs <;> simp
  rw [e, abs_mul, h, mul_one, ← Real.norm_eq_abs]
  exact norm_le_pi_norm v _

theorem contactArea_pos' (d n : ℕ) : 0 < contactArea d n := by
  unfold contactArea mesh
  positivity

theorem volume_closedCell (d : ℕ) : volume (closedCell d) = 1 := by
  have e : closedCell d = cellAt (0 : Vec d) := by
    ext y
    rw [mem_cellAt, sub_zero]
  rw [e, volume_cellAt]

theorem abs_faceFlux_le {V : Vec d → Vec d} (w : Fin d → ℤ) (a : Terminal d n) {B : ℝ}
    (h : ∀ y, y - intVec w ∈ closedCell d → ‖V y‖ ≤ B) :
    |faceFlux V w a| ≤ contactArea d n * B := by
  rw [faceFlux, abs_mul, abs_of_pos (contactArea_pos' d n)]
  refine mul_le_mul_of_nonneg_left ?_ (contactArea_pos' d n).le
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := closedCell d)
    (f := fun t => vecDot (V (intVec w + squarePoint a t)) a.normal) (C := B)
    (by rw [volume_closedCell]; exact ENNReal.one_lt_top) fun t ht => by
      rw [Real.norm_eq_abs]
      refine (abs_vecDot_normal_le _ _).trans (h _ ?_)
      rw [add_sub_cancel_left]
      exact K9.squarePoint_mem a ht
  rwa [Real.norm_eq_abs, measureReal_def, volume_closedCell, ENNReal.toReal_one, mul_one] at h1

theorem currentNormSq_le {r : Terminal d n → ℝ} {B : ℝ}
    (h : ∀ a, |r a| ≤ contactArea d n * B) : currentNormSq r ≤ 2 * d * B ^ 2 := by
  have hA := contactArea_pos' d n
  have h1 : ∀ a ∈ Finset.univ, ‖r a‖ ^ 2 / contactArea d n ≤ contactArea d n * B ^ 2 := by
    intro a _
    rw [div_le_iff₀ hA, Real.norm_eq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (h a) 2).trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, sum_contactArea]

/-- What `LocalPrices.Stmt` gives for one cell. -/
@[expose] def IsPriceBound (U H c : ℝ) (A : CellMap d n) : Prop :=
  ∀ (ℓ r : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
    centeredPrice U A ℓ r ≤ c * H ^ c * (b ^ 2 + currentNormSq r)

/-- The centered price of a voltage with bounded derivatives and a bounded current. -/
theorem centeredPrice_le_of_deriv {U H c : ℝ} {A : CellMap d n} (hP : IsPriceBound U H c A)
    (hc : 0 ≤ c) (hH : 1 ≤ H) (hd : 1 ≤ d) {g : Vec d → ℝ} (hg : Differentiable ℝ g)
    (w : Fin d → ℤ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ y, y - intVec w ∈ closedCell d → ∀ i, |vecGrad g y i| ≤ B)
    {r : Terminal d n → ℝ} (hr : ∀ a, |r a| ≤ contactArea d n * B) :
    centeredPrice U A (fun a => g (intVec w + a.point)) r ≤
      c * H ^ c * (3 * d ^ 2 * B ^ 2) := by
  have h1 := hP _ r _ (by positivity : (0 : ℝ) ≤ d * B) (hasLipBound_of_deriv_le hg w hB h)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg hc (Real.rpow_nonneg (zero_le_one.trans hH) _)))
  have h2 := currentNormSq_le hr
  have h3 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg B)]

theorem cellVolt_apply_point (g : Vec d → ℝ) (w : Fin d → ℤ) :
    cellVolt (n := n) (fun y => g y.point) w = fun a => g (intVec w + a.point) := by
  funext a
  simp only [cellVolt, glue_point]

/-! ## The band on a cell -/

section Band

variable {ρ : Vec d → ℝ} {Φ : Vec d → ℝ} {J : Vec d → Vec d}

theorem enorm_lengthMean_le (ρ : Vec d → ℝ) (l : ℝ) (F J : Vec d → Vec d) {y w : Vec d}
    (h : y - w ∈ closedCell d) :
    ‖lengthMean ρ l F y‖ₑ + ‖lengthMean ρ l J y‖ₑ ≤ fieldSup ρ l F J w :=
  add_le_add (le_cellSup h) (le_cellSup h)

/-- The kernel of the length `M` lives at distance less than `M`. -/
theorem norm_le_of_meanKernel_ne_zero (hρ : IsBump ρ) {M : ℝ} (hM : 0 < M) {v : Vec d}
    (h : meanKernel ρ (M • (1 : Mat d)) v ≠ 0) : ‖v‖ ≤ M := by
  have h1 : ρ (M⁻¹ • v) ≠ 0 := by
    rw [← inv_smul_one_mulVec hM.ne']
    exact right_ne_zero_of_mul h
  obtain ⟨u, hu, e⟩ := hρ.support (subset_tsupport ρ h1)
  rw [zero_add, one_mulVec] at e
  have h2 : ‖u‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have h3 := Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
    have h4 : u i * u i ≤ 1 := h3.trans (le_of_lt hu)
    rw [Real.norm_eq_abs]
    nlinarith [abs_mul_abs_self (u i), abs_nonneg (u i)]
  have h5 : v = M • u := by rw [← e, smul_inv_smul₀ hM.ne']
  rw [h5, norm_smul, Real.norm_of_nonneg hM.le]
  exact mul_le_of_le_one_right hM.le h2

/-- An average over the displacements of the length `M`, bounded by `shiftSup`. -/
theorem lintegral_disp_le (hρ : IsBump ρ) {l M : ℝ} (hM : 0 < M) {w : Vec d}
    {f : Vec d → ℝ → ℝ≥0∞} {C : ℝ}
    (hf : ∀ v t, ‖v‖ ≤ M → t ∈ Set.Icc (0 : ℝ) 1 → f v t ≤ ENNReal.ofReal C *
      fieldSup ρ l (vecGrad Φ) J (w - t • v)) :
    ∫⁻ v, ENNReal.ofReal (meanKernel ρ (M • (1 : Mat d)) v) *
        ∫⁻ t in Set.Icc (0 : ℝ) 1, f v t ≤
      ENNReal.ofReal C * shiftSup ρ l M (vecGrad Φ) J w := by
  rw [shiftSup, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v => ?_
  by_cases h0 : meanKernel ρ (M • (1 : Mat d)) v = 0
  · simp [h0]
  have hv := norm_le_of_meanKernel_ne_zero hρ hM h0
  rw [mul_left_comm]
  refine mul_le_mul' le_rfl ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' measurableSet_Icc fun t ht => hf v t hv ht

theorem enorm_vecDot_le (v u : Vec d) : ‖vecDot v u‖ₑ ≤ ENNReal.ofReal (d * ‖v‖) * ‖u‖ₑ := by
  have h : ‖vecDot v u‖ ≤ d * ‖v‖ * ‖u‖ := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ i ∈ Finset.univ, ‖v i * u i‖ ≤ ‖v‖ * ‖u‖ := fun i _ => by
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm u i) (norm_nonneg _)
        (norm_nonneg _)
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← ofReal_norm, ← ofReal_norm u, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

theorem enorm_mean_sub_mean_le (hρ : IsBump ρ) (hΦ : LocallyLipschitz Φ) {l M : ℝ}
    (hl : 0 < l) (hM : 0 < M) {y w : Vec d}
    (hy : y - w ∈ closedCell d) :
    ‖kernelMean ρ (l • (1 : Mat d)) Φ y -
        kernelMean ρ (M • (1 : Mat d)) (kernelMean ρ (l • (1 : Mat d)) Φ) y‖ₑ ≤
      ENNReal.ofReal (d * M) * shiftSup ρ l M (vecGrad Φ) J w := by
  have hF := locallyIntegrable_vecGrad hΦ
  have hsm : ContDiff ℝ ∞ (kernelMean ρ (l • (1 : Mat d)) Φ) :=
    contDiff_kernelMean hρ (posDef_length hl) hΦ.continuous.locallyIntegrable
  have hΨ : LocallyLipschitz (kernelMean ρ (l • (1 : Mat d)) Φ) :=
    (hsm.of_le (by exact_mod_cast le_top)).locallyLipschitz
  refine (enorm_sub_kernelMean_le hρ (posDef_length hM) hΨ y).trans ?_
  refine lintegral_disp_le hρ hM fun v t hv _ => ?_
  rw [vecGrad_kernelMean hρ (posDef_length hl) hΦ]
  refine (enorm_vecDot_le _ _).trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hv (by positivity))) ?_)
  have h1 : y - t • v - (w - t • v) ∈ closedCell d := by
    rwa [sub_sub_sub_cancel_right]
  exact le_trans le_self_add (enorm_lengthMean_le ρ l (vecGrad Φ) J h1)

theorem abs_bandPot_le (hρ : IsBump ρ) (hΦ : LocallyLipschitz Φ)
    {l : ℝ} (hl : 0 < l) {y w : Vec d} (hy : y - w ∈ closedCell d)
    (hZ : bandSup ρ l (vecGrad Φ) J w ≠ ⊤) :
    |bandPot ρ 1 l Φ y| ≤ 2 * d * l * (bandSup ρ l (vecGrad Φ) J w).toReal := by
  have h2 : 0 < 2 * l := by linarith
  have e : bandPot ρ 1 l Φ y =
      (kernelMean ρ (l • (1 : Mat d)) Φ y - kernelMean ρ ((2 * l) • (1 : Mat d))
          (kernelMean ρ (l • (1 : Mat d)) Φ) y) -
        (kernelMean ρ ((2 * l) • (1 : Mat d)) Φ y - kernelMean ρ (l • (1 : Mat d))
          (kernelMean ρ ((2 * l) • (1 : Mat d)) Φ) y) := by
    rw [kernelMean_comm hρ (posDef_length hl) (posDef_length h2)
      hΦ.continuous.locallyIntegrable, bandPot]
    ring
  have hle : ‖bandPot ρ 1 l Φ y‖ₑ ≤
      ENNReal.ofReal (d * (2 * l)) * bandSup ρ l (vecGrad Φ) J w := by
    rw [e]
    refine enorm_sub_le.trans ((add_le_add
      (enorm_mean_sub_mean_le (J := J) hρ hΦ hl h2 hy)
      (enorm_mean_sub_mean_le (J := J) hρ hΦ h2 hl hy)).trans ?_)
    have h3 : ENNReal.ofReal (d * l) ≤ ENNReal.ofReal (d * (2 * l)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    refine (add_le_add le_rfl (mul_le_mul' h3 le_rfl)).trans ?_
    rw [← mul_add]
    refine mul_le_mul' le_rfl ?_
    exact (add_le_add le_add_self le_rfl).trans le_rfl
  have h4 := norm_le_of_enorm_le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Real.norm_eq_abs] at h4
  linarith

theorem enorm_skewPotential_le (hρ : IsBump ρ) (hΦ : LocallyLipschitz Φ) {l M : ℝ}
    (hM : 0 < M) {y w : Vec d}
    (hy : y - w ∈ closedCell d) {D : Vec d → Vec d}
    (hD : ∀ x u, x - u ∈ closedCell d → ‖D x‖ₑ ≤ fieldSup ρ l (vecGrad Φ) J u) (i j : Fin d) :
    ‖skewPotential ρ (M • (1 : Mat d)) D y i j‖ₑ ≤
      ENNReal.ofReal (2 * M) * shiftSup ρ l M (vecGrad Φ) J w := by
  have hF := locallyIntegrable_vecGrad hΦ
  have e : skewPotential ρ (M • (1 : Mat d)) D y i j =
      ∫ v, meanKernel ρ (M • (1 : Mat d)) v *
        ∫ t in (0 : ℝ)..1, (v j * D (y - t • v) i - v i * D (y - t • v) j) := rfl
  rw [e]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have h1 : ∀ v : Vec d, ‖meanKernel ρ (M • (1 : Mat d)) v *
      ∫ t in (0 : ℝ)..1, (v j * D (y - t • v) i - v i * D (y - t • v) j)‖ₑ ≤
      ENNReal.ofReal (meanKernel ρ (M • (1 : Mat d)) v) * ∫⁻ t in Set.Icc (0 : ℝ) 1,
        ‖v j * D (y - t • v) i - v i * D (y - t • v) j‖ₑ := by
    intro v
    rw [enorm_mul, Real.enorm_of_nonneg (meanKernel_nonneg hρ (posDef_length hM) v)]
    refine mul_le_mul' le_rfl ?_
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact (enorm_integral_le_lintegral_enorm _).trans
      (lintegral_mono_set Set.Ioc_subset_Icc_self)
  refine (lintegral_mono h1).trans ?_
  refine lintegral_disp_le hρ hM fun v t hv _ => ?_
  have h2 : y - t • v - (w - t • v) ∈ closedCell d := by
    rwa [sub_sub_sub_cancel_right]
  have h3 : ∀ a b : Fin d, ‖v a * D (y - t • v) b‖ₑ ≤
      ENNReal.ofReal M * ‖D (y - t • v)‖ₑ := by
    intro a b
    rw [enorm_mul]
    refine mul_le_mul' ?_ ?_
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_le_pi_norm v a).trans hv)
    · rw [← ofReal_norm, ← ofReal_norm (D _)]
      exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm (D (y - t • v)) b)
  refine enorm_sub_le.trans ((add_le_add (h3 j i) (h3 i j)).trans ?_)
  rw [← two_mul, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hD _ _ h2))

theorem abs_bandTensor_le (hρ : IsBump ρ) (hΦ : LocallyLipschitz Φ)
    {l : ℝ} (hl : 0 < l) {y w : Vec d} (hy : y - w ∈ closedCell d)
    (hZ : bandSup ρ l (vecGrad Φ) J w ≠ ⊤) (i j : Fin d) :
    |bandTensor ρ 1 l 0 Φ J y i j| ≤ 4 * l * (bandSup ρ l (vecGrad Φ) J w).toReal := by
  have h2 : 0 < 2 * l := by linarith
  have hD : ∀ m : ℝ, 0 < m → ∀ x u : Vec d, x - u ∈ closedCell d →
      ‖driftField ρ (some (m • (1 : Mat d))) 0 (vecGrad Φ) J x‖ₑ ≤
        fieldSup ρ m (vecGrad Φ) J u := by
    intro m _ x u hx
    have e : driftField ρ (some (m • (1 : Mat d))) 0 (vecGrad Φ) J = lengthMean ρ m J := by
      have e0 : (fun x => J x - (0 : Mat d) *ᵥ vecGrad Φ x) = J := by
        funext x
        rw [zero_mulVec, sub_zero]
      simp only [driftField, optMean, e0, lengthMean]
    rw [e]
    exact le_trans le_add_self (enorm_lengthMean_le ρ m (vecGrad Φ) J hx)
  have e : bandTensor ρ 1 l 0 Φ J y i j =
      skewPotential ρ ((2 * l) • (1 : Mat d))
          (driftField ρ (some (l • (1 : Mat d))) 0 (vecGrad Φ) J) y i j -
        skewPotential ρ (l • (1 : Mat d))
          (driftField ρ (some ((2 * l) • (1 : Mat d))) 0 (vecGrad Φ) J) y i j := by
    simp only [bandTensor, smul_zero, zero_add, Matrix.sub_apply]
  have hle : ‖bandTensor ρ 1 l 0 Φ J y i j‖ₑ ≤
      ENNReal.ofReal (4 * l) * bandSup ρ l (vecGrad Φ) J w := by
    rw [e]
    refine enorm_sub_le.trans ((add_le_add
      (enorm_skewPotential_le hρ hΦ h2 hy (hD l hl) i j)
      (enorm_skewPotential_le hρ hΦ hl hy (hD _ h2) i j)).trans ?_)
    have h3 : ENNReal.ofReal (2 * l) ≤ ENNReal.ofReal (2 * (2 * l)) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    refine (add_le_add le_rfl (mul_le_mul' h3 le_rfl)).trans ?_
    rw [← mul_add, show 2 * (2 * l) = 4 * l by ring]
    refine mul_le_mul' le_rfl ?_
    exact (add_le_add le_add_self le_rfl).trans le_rfl
  have h4 := norm_le_of_enorm_le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Real.norm_eq_abs] at h4

/-! ## The prices of a band and of the remainder -/

theorem ofReal_le_mul_sq {p K : ℝ} {Z : ℝ≥0∞} (hK : 0 < K) (h : Z ≠ ⊤ → p ≤ K * Z.toReal ^ 2) :
    ENNReal.ofReal p ≤ ENNReal.ofReal K * Z ^ 2 := by
  by_cases hZ : Z = ⊤
  · rw [hZ, ENNReal.top_pow two_ne_zero, ENNReal.mul_top (ENNReal.ofReal_pos.2 hK).ne']
    exact le_top
  refine (ENNReal.ofReal_le_ofReal (h hZ)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hZ]

/-- The price of a band `(r - 1) f`, `face div((r - 1) s)` on one cell. -/
theorem band_price (hρ : IsBump ρ) (hΦ : LocallyLipschitz Φ) {U H c M : ℝ} {A : CellMap d n}
    (hP : IsPriceBound U H c A) (hc : 0 < c) (hH : 1 ≤ H) (hd : 1 ≤ d) (hM : 0 ≤ M) {l : ℝ}
    (hl : 0 < l) {r : Vec d → ℝ} (hr : ContDiff ℝ ∞ r) (hr0 : ∀ y, 0 ≤ r y)
    (hr1 : ∀ y, r y ≤ 1) (hrd : ∀ y i, |vecGrad r y i| ≤ M / l)
    (hf : ContDiff ℝ ∞ (bandPot ρ 1 l Φ))
    (hs : ∀ i, ContDiff ℝ ∞ fun y => bandTensor ρ 1 l 0 Φ J y i)
    (hdiv : ∀ y, rowDiv (bandTensor ρ 1 l 0 Φ J) y =
      kernelMean ρ (l • (1 : Mat d)) J y - kernelMean ρ ((2 * l) • (1 : Mat d)) J y)
    (z : Fin d → ℤ) :
    ENNReal.ofReal (centeredPrice U A
        (cellVolt (bandVolt (fun y => r y - 1) (bandPot ρ 1 l Φ)) z)
        (bandCurrent (fun y => r y - 1) (bandTensor ρ 1 l 0 Φ J) z)) ≤
      ENNReal.ofReal (c * H ^ c * (3 * d ^ 2 * (1 + 4 * d * M) ^ 2)) *
        bandSup ρ l (vecGrad Φ) J (intVec z) ^ 2 := by
  have hHc : 0 < H ^ c := Real.rpow_pos_of_pos (zero_lt_one.trans_le hH) _
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ofReal_le_mul_sq (by positivity) fun hZ => ?_
  set m := (bandSup ρ l (vecGrad Φ) J (intVec z)).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  set C := 1 + 4 * (d : ℝ) * M with hC
  have hC0 : 0 ≤ C := by positivity
  have h2 : 0 < 2 * l := by linarith
  have hF := locallyIntegrable_vecGrad hΦ
  set g : Vec d → ℝ := fun y => (r y - 1) * bandPot ρ 1 l Φ y with hg
  have hgd : Differentiable ℝ g :=
    (hr.differentiable (by simp)).sub_const 1 |>.mul (hf.differentiable (by simp))
  have hr1' : ∀ y, |r y - 1| ≤ 1 := fun y => by
    rw [abs_le]
    constructor <;> linarith [hr0 y, hr1 y]
  -- the gradient of the voltage
  have hgrad : ∀ y, y - intVec z ∈ closedCell d → ∀ i, |vecGrad g y i| ≤ C * m := by
    intro y hy i
    have hfd : |vecGrad (bandPot ρ 1 l Φ) y i| ≤ m := by
      have hsm : ∀ t : ℝ, 0 < t → ContDiff ℝ ∞ (kernelMean ρ (t • (1 : Mat d)) Φ) := fun t ht =>
        contDiff_kernelMean hρ (posDef_length ht) hΦ.continuous.locallyIntegrable
      have e : vecGrad (bandPot ρ 1 l Φ) y i =
          lengthMean ρ l (vecGrad Φ) y i - lengthMean ρ (2 * l) (vecGrad Φ) y i := by
        have e1 : bandPot ρ 1 l Φ = kernelMean ρ (l • (1 : Mat d)) Φ -
            kernelMean ρ ((2 * l) • (1 : Mat d)) Φ := rfl
        rw [e1, lengthMean, lengthMean, ← vecGrad_kernelMean hρ (posDef_length hl) hΦ,
          ← vecGrad_kernelMean hρ (posDef_length h2) hΦ]
        simp only [vecGrad]
        rw [fderiv_sub ((hsm l hl).differentiable (by simp) y)
          ((hsm _ h2).differentiable (by simp) y)]
        rfl
      have hle : ‖vecGrad (bandPot ρ 1 l Φ) y i‖ₑ ≤ bandSup ρ l (vecGrad Φ) J (intVec z) := by
        rw [e]
        have hco : ∀ t : ℝ, ‖lengthMean ρ t (vecGrad Φ) y i‖ₑ ≤
            fieldSup ρ t (vecGrad Φ) J (intVec z) := by
          intro t
          refine le_trans ?_ (le_trans le_self_add (enorm_lengthMean_le ρ t (vecGrad Φ) J hy))
          rw [← ofReal_norm, ← ofReal_norm (lengthMean ρ t (vecGrad Φ) y)]
          exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm (lengthMean ρ t (vecGrad Φ) y) i)
        exact enorm_sub_le.trans ((add_le_add (hco l) (hco (2 * l))).trans
          (le_self_add.trans le_self_add))
      simpa only [Real.norm_eq_abs] using norm_le_of_enorm_le hZ hle
    have hfv := abs_bandPot_le hρ hΦ hl hy hZ
    have e : vecGrad g y i = (r y - 1) * vecGrad (bandPot ρ 1 l Φ) y i +
        bandPot ρ 1 l Φ y * vecGrad r y i := by
      have hrd' : DifferentiableAt ℝ (fun y => r y - 1) y :=
        (hr.differentiable (by simp) y).sub_const 1
      simp only [vecGrad, hg]
      rw [fderiv_fun_mul hrd' (hf.differentiable (by simp) y), fderiv_sub_const]
      simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 : |r y - 1| * |vecGrad (bandPot ρ 1 l Φ) y i| ≤ 1 * m :=
      mul_le_mul (hr1' y) hfd (abs_nonneg _) zero_le_one
    have t2 : |bandPot ρ 1 l Φ y| * |vecGrad r y i| ≤ (2 * d * l * m) * (M / l) :=
      mul_le_mul hfv (hrd y i) (abs_nonneg _) (by positivity)
    have t3 : (2 * (d : ℝ) * l * m) * (M / l) = 2 * d * M * m := by
      field_simp
    have t4 : 0 ≤ (d : ℝ) * M * m := by positivity
    rw [hC]
    nlinarith
  -- the field of the current
  have hV : ∀ y, y - intVec z ∈ closedCell d →
      ‖rowDiv (fun y => (r y - 1) • bandTensor ρ 1 l 0 Φ J y) y‖ ≤ C * m := by
    intro y hy
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hrd' : DifferentiableAt ℝ (fun y => r y - 1) y :=
      (hr.differentiable (by simp) y).sub_const 1
    have hsd : ∀ j, DifferentiableAt ℝ (fun y => bandTensor ρ 1 l 0 Φ J y i j) y := fun j =>
      ((contDiff_pi.1 (hs i) j).differentiable (by simp)) y
    have e : rowDiv (fun y => (r y - 1) • bandTensor ρ 1 l 0 Φ J y) y i =
        (r y - 1) * rowDiv (bandTensor ρ 1 l 0 Φ J) y i +
          ∑ j, bandTensor ρ 1 l 0 Φ J y i j * vecGrad r y j := by
      simp only [rowDiv, divergence, vecGrad]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : DifferentiableAt ℝ
          (fun y' => ((r y' - 1) • bandTensor ρ 1 l 0 Φ J y') i) y :=
        differentiableAt_pi.2 fun k => by
          simpa only [Matrix.smul_apply, smul_eq_mul] using hrd'.fun_mul (hsd k)
      have h2 : DifferentiableAt ℝ (fun y' => bandTensor ρ 1 l 0 Φ J y' i) y :=
        differentiableAt_pi.2 hsd
      have p1 : ∀ {G : Vec d → Vec d}, DifferentiableAt ℝ G y →
          fderiv ℝ G y (Pi.single j 1) j = fderiv ℝ (fun x => G x j) y (Pi.single j 1) := by
        intro G hG
        rw [fderiv_pi fun k => differentiableAt_pi.1 hG k]
        rfl
      rw [p1 h1, p1 h2]
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [fderiv_fun_mul hrd' (hsd j), fderiv_sub_const]
      simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
    rw [Real.norm_eq_abs, e]
    refine (abs_add_le _ _).trans ?_
    have t1 : |(r y - 1) * rowDiv (bandTensor ρ 1 l 0 Φ J) y i| ≤ m := by
      rw [abs_mul]
      have hle : ‖rowDiv (bandTensor ρ 1 l 0 Φ J) y‖ₑ ≤
          bandSup ρ l (vecGrad Φ) J (intVec z) := by
        rw [hdiv]
        have hco : ∀ t : ℝ, ‖kernelMean ρ (t • (1 : Mat d)) J y‖ₑ ≤
            fieldSup ρ t (vecGrad Φ) J (intVec z) := fun t =>
          le_trans le_add_self (enorm_lengthMean_le ρ t (vecGrad Φ) J hy)
        exact enorm_sub_le.trans ((add_le_add (hco l) (hco (2 * l))).trans
          (le_self_add.trans le_self_add))
      have h3 := (norm_le_pi_norm (rowDiv (bandTensor ρ 1 l 0 Φ J) y) i).trans
        (norm_le_of_enorm_le hZ hle)
      rw [Real.norm_eq_abs] at h3
      exact (mul_le_mul (hr1' y) h3 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    have t2 : |∑ j, bandTensor ρ 1 l 0 Φ J y i j * vecGrad r y j| ≤ 4 * d * M * m := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h3 : ∀ j ∈ Finset.univ, |bandTensor ρ 1 l 0 Φ J y i j * vecGrad r y j| ≤
          (4 * l * m) * (M / l) := fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (abs_bandTensor_le hρ hΦ hl hy hZ i j) (hrd y j) (abs_nonneg _)
          (by positivity)
      refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hC]
    linarith
  have h := centeredPrice_le_of_deriv hP hc.le hH hd hgd z (mul_nonneg hC0 hm0) hgrad
    (r := bandCurrent (fun y => r y - 1) (bandTensor ρ 1 l 0 Φ J) z)
    (fun a => abs_faceFlux_le z a hV)
  have ev : cellVolt (n := n) (bandVolt (fun y => r y - 1) (bandPot ρ 1 l Φ)) z =
      fun a => g (intVec z + a.point) := cellVolt_apply_point g z
  rw [ev]
  refine h.trans (le_of_eq ?_)
  ring

/-- The price of the remainder `-P_N Φ`, `-face(P_N J)` on one cell. -/
theorem rem_price (hρ : IsBump ρ) (hΦ : LocallyLipschitz Φ) {U H c : ℝ} {A : CellMap d n}
    (hP : IsPriceBound U H c A) (hc : 0 < c) (hH : 1 ≤ H) (hd : 1 ≤ d) {N : ℝ} (hN : 0 < N)
    (z : Fin d → ℤ) :
    ENNReal.ofReal (centeredPrice U A
        (cellVolt (fun y => -kernelMean ρ (N • (1 : Mat d)) Φ y.point) z)
        (fun a => -faceFlux (kernelMean ρ (N • (1 : Mat d)) J) z a)) ≤
      ENNReal.ofReal (c * H ^ c * (3 * d ^ 2)) *
        fieldSup ρ N (vecGrad Φ) J (intVec z) ^ 2 := by
  have hHc : 0 < H ^ c := Real.rpow_pos_of_pos (zero_lt_one.trans_le hH) _
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ofReal_le_mul_sq (by positivity) fun hZ => ?_
  set m := (fieldSup ρ N (vecGrad Φ) J (intVec z)).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  set g : Vec d → ℝ := fun y => -kernelMean ρ (N • (1 : Mat d)) Φ y with hg
  have hsm : ContDiff ℝ ∞ (kernelMean ρ (N • (1 : Mat d)) Φ) :=
    contDiff_kernelMean hρ (posDef_length hN) hΦ.continuous.locallyIntegrable
  have hgd : Differentiable ℝ g := (hsm.differentiable (by simp)).neg
  have hgrad : ∀ y, y - intVec z ∈ closedCell d → ∀ i, |vecGrad g y i| ≤ m := by
    intro y hy i
    have e : vecGrad g y i = -(lengthMean ρ N (vecGrad Φ) y i) := by
      rw [lengthMean, ← vecGrad_kernelMean hρ (posDef_length hN) hΦ]
      simp only [vecGrad, hg]
      rw [fderiv_fun_neg]
      rfl
    have hle : ‖lengthMean ρ N (vecGrad Φ) y‖ₑ ≤ fieldSup ρ N (vecGrad Φ) J (intVec z) :=
      le_trans le_self_add (enorm_lengthMean_le ρ N (vecGrad Φ) J hy)
    have h3 := (norm_le_pi_norm (lengthMean ρ N (vecGrad Φ) y) i).trans
      (norm_le_of_enorm_le hZ hle)
    rw [e, abs_neg]
    simpa only [Real.norm_eq_abs] using h3
  have hV : ∀ y, y - intVec z ∈ closedCell d → ‖kernelMean ρ (N • (1 : Mat d)) J y‖ ≤ m :=
    fun y hy => norm_le_of_enorm_le hZ
      (le_trans le_add_self (enorm_lengthMean_le ρ N (vecGrad Φ) J hy))
  have h := centeredPrice_le_of_deriv hP hc.le hH hd hgd z hm0 hgrad
    (r := fun a => -faceFlux (kernelMean ρ (N • (1 : Mat d)) J) z a)
    (fun a => by
      rw [abs_neg]
      exact abs_faceFlux_le z a hV)
  have ev : cellVolt (n := n) (fun y => -kernelMean ρ (N • (1 : Mat d)) Φ y.point) z =
      fun a => g (intVec z + a.point) := cellVolt_apply_point g z
  rw [ev]
  refine h.trans (le_of_eq ?_)
  ring

end Band

end HDHC.X4
