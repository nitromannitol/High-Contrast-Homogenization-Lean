module

public import HDHC.Proofs.Compact.LocalMeasurement.Skew

/-!
# The estimate for one sample

Helper of `LocalMeasurement.Stmt`. From the test with `η v`, the pairing with a correction and the
estimate of the skew part: the energy of a solution where `η = 1` is bounded by the energy around
it, times the size of `∇η`, plus the cost of the correction.
-/

@[expose] public section

open Matrix
open scoped ContDiff

namespace HDHC.K11

variable {d n : ℕ}

/-- A function with the gradient bounded by `γ₁` is Lipschitz on a cell. -/
theorem abs_sub_le_of_fderiv {η : Vec d → ℝ} (hη : ContDiff ℝ ∞ η) {γ : ℝ}
    (h : ∀ y v, |fderiv ℝ η y v| ≤ γ * elen v) (c x y : Vec d) :
    |η (c + x) - η (c + y)| ≤ γ * elen (x - y) := by
  have hF : ∀ s : ℝ, HasDerivAt (fun s => η (c + y + s • (x - y)))
      (fderiv ℝ η (c + y + s • (x - y)) (x - y)) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => c + y + s • (x - y)) (x - y) s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (x - y)).const_add (c + y)
    exact (hη.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h1
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := γ * elen (x - y))
    (fun s _ => (hF s).hasDerivWithinAt) fun s _ => by
      rw [Real.norm_eq_abs]
      exact h _ _
  rwa [Real.norm_eq_abs, one_smul, zero_smul, add_zero, show c + y + (x - y) = c + x by abel]
    at h2

/-- The part of a cutoff that is not linear on a cell. -/
theorem abs_nonlinear_sub_le {η : Vec d → ℝ} (hη : ContDiff ℝ ∞ η) {γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∀ y y' v, |fderiv ℝ η y v - fderiv ℝ η y' v| ≤ γ * elen (y - y') * elen v)
    (c x y : Vec d) (hx : x ∈ closedCell d) (hy : y ∈ closedCell d) :
    |η (c + x) - η (c + y) - fderiv ℝ η c (x - y)| ≤ γ * d * elen (x - y) := by
  have hF : ∀ s : ℝ, HasDerivAt (fun s => η (c + y + s • (x - y)) - s * fderiv ℝ η c (x - y))
      (fderiv ℝ η (c + y + s • (x - y)) (x - y) - fderiv ℝ η c (x - y)) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => c + y + s • (x - y)) (x - y) s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (x - y)).const_add (c + y)
    have h2 := (hη.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h1
    have h3 := (hasDerivAt_id' s).mul_const (fderiv ℝ η c (x - y))
    rw [one_mul] at h3
    exact h2.sub h3
  have h4 := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := γ * d * elen (x - y))
    (fun s _ => (hF s).hasDerivWithinAt) fun s hs => by
      rw [Real.norm_eq_abs]
      refine (h _ _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ hγ) (elen_nonneg _))
      rw [add_assoc, add_sub_cancel_left]
      refine elen_le_of_mem_closedCell fun i => ?_
      have h1 := abs_le.1 (hx i)
      have h2 := abs_le.1 (hy i)
      have hs0 : (0 : ℝ) ≤ s := hs.1
      have hs1 : s ≤ (1 : ℝ) := hs.2.le
      have h5 : (y + s • (x - y)) i = (1 - s) * y i + s * x i := by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      have h6 : 0 ≤ 1 - s := by linarith
      rw [h5, abs_le]
      constructor
      · have h7 := mul_le_mul_of_nonneg_left h2.1 h6
        have h8 := mul_le_mul_of_nonneg_left h1.1 hs0
        linear_combination h7 + h8
      · have h7 := mul_le_mul_of_nonneg_left h2.2 h6
        have h8 := mul_le_mul_of_nonneg_left h1.2 hs0
        linear_combination h7 + h8
  have h5 : c + y + (x - y) = c + x := by abel
  rw [Real.norm_eq_abs, one_smul, zero_smul, add_zero, h5] at h4
  refine le_of_eq_of_le (congrArg abs ?_) h4
  ring

theorem cellFlatVolt_vecGrad (η : Vec d → ℝ) (c : Vec d) (a : Terminal d n) :
    cellFlatVolt (vecGrad η c) a = fderiv ℝ η c a.point := by
  have h : a.point = ∑ j, a.point j • (Pi.single j 1 : Vec d) := pi_eq_sum_univ' _
  conv_rhs => rw [h]
  rw [_root_.map_sum, cellFlatVolt, vecDot]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

theorem cellFlatVolt_smul (s : ℝ) (q : Vec d) :
    cellFlatVolt (n := n) (s • q) = s • cellFlatVolt q := by
  funext a
  rw [Pi.smul_apply, cellFlatVolt, cellFlatVolt, vecDot_eq_dotProduct, vecDot_eq_dotProduct,
    smul_dotProduct]

/-- The estimate for one sample. -/
theorem core_estimate (hd : 1 ≤ d) {B : (Fin d → ℤ) → CellMap d n} {m v : Contact d n → ℝ}
    {t U M : ℝ} (hU : 1 ≤ U) (ht : 0 < t) (hM : 1 ≤ M)
    (hn : ∀ z, IsNetwork (B z)) (hi : ∀ z, IsIrreducible (B z))
    {W Z0 N1 N2 : Finset (Fin d → ℤ)} (hbounds : ∀ z ∈ W, HasCellBounds U M M (B z))
    (hm : ∀ x, contactArea d n ≤ m x) (hN1 : N1 = Z0.biUnion (latticeBox 1))
    (hN2 : N2 = N1.biUnion (latticeBox 1)) (hN2W : N2 ⊆ W) (hsol : SolvesOn W B m v t)
    {η : Vec d → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη0 : ∀ y, 0 ≤ η y)
    (hZ0 : ∀ z, ∀ u ∈ closedCell d, intVec z + u ∈ tsupport η → z ∈ Z0)
    {K : Mat d} (hK : Kᵀ = -K) {γ1 γ2 β1 β2 : ℝ} (hγ1 : 0 ≤ γ1) (hγ2 : 0 ≤ γ2)
    (hβ1 : 0 ≤ β1) (hβ2 : 0 ≤ β2) (hD1 : ∀ y w, |fderiv ℝ η y w| ≤ γ1 * elen w)
    (hD2 : ∀ y y' w, |fderiv ℝ η y w - fderiv ℝ η y' w| ≤ γ2 * elen (y - y') * elen w)
    (hG1 : ∀ y, elen (K *ᵥ vecGrad η y) ≤ β1)
    (hG2 : ∀ y y', elen (K *ᵥ vecGrad η y - K *ᵥ vecGrad η y') ≤ β2 * elen (y - y'))
    (e bm : (Fin d → ℤ) → ℝ) (he : ∀ z, 0 ≤ e z)
    (h1 : ∀ z ∈ N2, ∀ u ∈ closedCell d, |interp v (intVec z + u) - bm z| ≤ e z)
    (h2 : ∀ z ∈ N2, ∀ u ∈ closedCell d, ∀ u' ∈ closedCell d,
      |interp v (intVec z + u) - interp v (intVec z + u')| ≤
        e z * eucDist (intVec z + u) (intVec z + u'))
    (h3 : ∀ z ∈ N2, areaNormSq (fun a => cellVolt v z a - bm z) ≤ e z ^ 2)
    {H Eb Q : ℝ} (hEb : ∑ z ∈ N2, e z ^ 2 ≤ Eb)
    (hH : ∑ z ∈ W, (cellE B z v + t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2) ≤ H)
    {Nc : Finset (Fin d → ℤ)} (hN1c : N1 ⊆ Nc) (hNcW : Nc ⊆ W)
    {y : Contact d n → ℝ} {h : (Fin d → ℤ) → Terminal d n → ℝ} (hh : IsCurrentField h)
    (hhN : ∀ z ∉ Nc, h z = 0) (hy : Fits Nc y)
    (hQ : ∑ z ∈ Nc, (unitPrice U (B z)
        (cellFlatVolt (areaMean (cellVolt v z) • vecGrad η (intVec z)) + cellVolt y z)
        (flatCurrent (areaMean (cellVolt v z) • (K *ᵥ vecGrad η (intVec z))) + h z) +
      t⁻¹ * ∑ a, m (glue z a) * y (glue z a) ^ 2) ≤ Q)
    {Zin : Finset (Fin d → ℤ)} (hZin : Zin ⊆ N1)
    (hone : ∀ z ∈ Zin, η (intVec z) = 1 ∧ ∀ a : Terminal d n, η (intVec z + a.point) = 1) :
    ∑ z ∈ Zin, (cellE B z v + t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2) ≤
      2 * ((d + 4) * M ^ 2 * γ1 * √U * H + √(2 * M) * (γ2 * d) * √t * H + 3 * √(H * Q) +
        10 * d * (β1 * Eb + β2 * (Eb + √Eb * √(t * H))) / √U) := by
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hsU : 0 < √U := Real.sqrt_pos.2 hU0
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm x)
  set q : (Fin d → ℤ) → Terminal d n → ℝ := fun z => cellVolt v z with hq
  set b : (Fin d → ℤ) → ℝ := fun z => areaMean (q z) with hb
  set T : (Fin d → ℤ) → ℝ := fun z =>
    cellE B z v + t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2 with hT
  have hE0 : ∀ z, 0 ≤ energy (B z) (q z) := fun z => (hn z).energy_nonneg _
  have hmv : ∀ z, 0 ≤ ∑ a, m (glue z a) * v (glue z a) ^ 2 := fun z =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hm0 _) (sq_nonneg _)
  have hmv' : ∀ z, 0 ≤ t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2 := fun z =>
    mul_nonneg (inv_nonneg.2 ht.le) (hmv z)
  have hT0 : ∀ z, 0 ≤ T z := fun z => add_nonneg (hE0 z) (hmv' z)
  have hsub : ∀ (S : Finset (Fin d → ℤ)), S ⊆ S.biUnion (latticeBox 1) := fun S z hz =>
    Finset.mem_biUnion.2 ⟨z, hz, Interp.self_mem_latticeBox 1 z⟩
  have hZ1 : Z0 ⊆ N1 := hN1 ▸ hsub Z0
  have h12 : N1 ⊆ N2 := hN2 ▸ hsub N1
  have hN1W : N1 ⊆ W := h12.trans hN2W
  have hH1 : ∑ z ∈ N1, T z ≤ H :=
    (Finset.sum_le_sum_of_subset_of_nonneg hN1W fun z _ _ => hT0 z).trans hH
  have hH0 : 0 ≤ H := (Finset.sum_nonneg fun z _ => hT0 z).trans hH1
  have hEsum : ∑ z ∈ N1, energy (B z) (q z) ≤ H :=
    (Finset.sum_le_sum fun z _ => le_add_of_nonneg_right (hmv' z)).trans hH1
  have hbT : ∀ z, b z ^ 2 ≤ t * T z := by
    intro z
    have h4 := sq_areaMean_le_mass hd (q z) (fun a => m (glue z a)) fun a => hm _
    refine h4.trans ?_
    change ∑ a, m (glue z a) * v (glue z a) ^ 2 ≤ t * T z
    rw [hT]
    dsimp only
    rw [mul_add, mul_inv_cancel_left₀ ht.ne']
    exact le_add_of_nonneg_left (mul_nonneg ht.le (hE0 z))
  have hbsum : ∀ S ⊆ W, ∑ z ∈ S, b z ^ 2 ≤ t * H := by
    intro S hS
    refine (Finset.sum_le_sum fun z _ => hbT z).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg hS fun z _ _ => hT0 z).trans hH) ht.le
  -- the test with `η v`
  have hfit : Fits N1 fun x : Contact d n => η x.point := by
    intro z a ha
    refine hZ1 (hZ0 z a.point (point_mem_closedCell a) ?_)
    rw [← glue_point]
    exact subset_tsupport _ ha
  have hid := sum_cutoff_identity hsol hN1W hfit
  -- the splitting on one cell
  set ηc : (Fin d → ℤ) → ℝ := fun z => η (intVec z) with hηc'
  set ℓ : (Fin d → ℤ) → Terminal d n → ℝ := fun z a => η (intVec z + a.point) - ηc z with hℓ
  set g : (Fin d → ℤ) → Terminal d n → ℝ := fun z =>
    ℓ z - cellFlatVolt (vecGrad η (intVec z)) with hg
  set e1 : (Fin d → ℤ) → ℝ := fun z =>
    (ℓ z * (q z - fun _ => b z)) ⬝ᵥ (B z *ᵥ q z) with he1
  set e2 : (Fin d → ℤ) → ℝ := fun z => b z * (g z ⬝ᵥ (B z *ᵥ q z)) with he2
  set r : (Fin d → ℤ) → ℝ := fun z =>
    b z * (cellFlatVolt (vecGrad η (intVec z)) ⬝ᵥ (B z *ᵥ q z)) with hr
  have hcell : ∀ z, ∑ a, η (glue z a).point * v (glue z a) * (B z *ᵥ q z) a =
      ηc z * energy (B z) (q z) + e1 z + e2 z + r z := by
    intro z
    rw [energy_eq_dot]
    simp only [he1, he2, hr, hg, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [glue_point, hℓ, Pi.mul_apply, Pi.sub_apply, hq, cellVolt]
    ring
  set P : (Fin d → ℤ) → ℝ := fun z =>
    ∑ a, η (glue z a).point * (m (glue z a) * v (glue z a) ^ 2) with hP
  have hP0 : ∀ z, 0 ≤ P z := fun z => Finset.sum_nonneg fun a _ =>
    mul_nonneg (hη0 _) (mul_nonneg (hm0 _) (sq_nonneg _))
  have hid2 : ∑ z ∈ N1, (ηc z * energy (B z) (q z) + t⁻¹ / 2 * P z) =
      -(∑ z ∈ N1, e1 z + ∑ z ∈ N1, e2 z + ∑ z ∈ N1, r z) := by
    have h4 : ∑ z ∈ N1, ∑ a, η (glue z a).point * v (glue z a) * (B z *ᵥ q z) a =
        ∑ z ∈ N1, (ηc z * energy (B z) (q z) + e1 z + e2 z + r z) :=
      Finset.sum_congr rfl fun z _ => hcell z
    change ∑ z ∈ N1, ∑ a, η (glue z a).point * v (glue z a) * (B z *ᵥ q z) a +
      t⁻¹ / 2 * ∑ z ∈ N1, P z = 0 at hid
    rw [h4] at hid
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hid ⊢
    linear_combination hid
  have hin : ∑ z ∈ Zin, T z ≤ 2 * ∑ z ∈ N1, (ηc z * energy (B z) (q z) + t⁻¹ / 2 * P z) := by
    have h4 : ∀ z ∈ Zin, T z ≤ 2 * (ηc z * energy (B z) (q z) + t⁻¹ / 2 * P z) := by
      intro z hz
      obtain ⟨hc, ha⟩ := hone z hz
      have h5 : P z = ∑ a, m (glue z a) * v (glue z a) ^ 2 :=
        Finset.sum_congr rfl fun a _ => by rw [glue_point, ha a, one_mul]
      have h6 : ηc z = 1 := hc
      rw [h6, h5, one_mul]
      change energy (B z) (q z) + t⁻¹ * _ ≤ _
      have := hE0 z
      linear_combination this
    refine (Finset.sum_le_sum h4).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hZin
      fun z _ _ => ?_) zero_le_two
    exact add_nonneg (mul_nonneg (hη0 _) (hE0 z))
      (mul_nonneg (div_nonneg (inv_nonneg.2 ht.le) zero_le_two) (hP0 z))
  -- the first error
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hb1 : |∑ z ∈ N1, e1 z| ≤ (d + 4) * M ^ 2 * γ1 * √U * H := by
    have h4 : ∀ z ∈ N1, |e1 z| ≤ (d + 4) * M ^ 2 * γ1 * √U * energy (B z) (q z) := by
      intro z hz
      refine abs_cutoff_pairing_le (hn z) (hbounds z (hN1W hz)) hU hM le_rfl hγ1 (q z) (ℓ z)
        (fun a a' => ?_) fun a => ?_
      · have h5 := abs_sub_le_of_fderiv hη hD1 (intVec z) a.point a'.point
        simp only [hℓ, sub_sub_sub_cancel_right]
        rwa [eucDist, ← elen_eq_sqrt]
      · have h5 := abs_sub_le_of_fderiv hη hD1 (intVec z) a.point 0
        rw [add_zero, sub_zero] at h5
        exact h5.trans (mul_le_mul_of_nonneg_left
          (elen_le_of_mem_closedCell (point_mem_closedCell a)) hγ1)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h4).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hEsum (mul_nonneg (mul_nonneg
      (mul_nonneg (by positivity) (sq_nonneg _)) hγ1) (Real.sqrt_nonneg _))
  -- the second error
  have hb2 : |∑ z ∈ N1, e2 z| ≤ √(2 * M) * (γ2 * d) * √t * H := by
    have h4 : ∀ z ∈ N1, |e2 z| ≤
        √(2 * M) * (γ2 * d) * (|b z| * √(energy (B z) (q z))) := by
      intro z hz
      have h5 := abs_voltage_pairing_le (hn z) (hi z) (hbounds z (hN1W hz)) hM0
        (mul_nonneg hγ2 hdR) (q z) (g z) fun a a' => by
        have h6 := abs_nonlinear_sub_le hη hγ2 hD2 (intVec z) a.point a'.point
          (point_mem_closedCell a) (point_mem_closedCell a')
        rw [eucDist, ← elen_eq_sqrt]
        refine le_of_eq_of_le (congrArg abs ?_) h6
        simp only [hg, hℓ, Pi.sub_apply, cellFlatVolt_vecGrad, map_sub]
        ring
      rw [he2]
      dsimp only
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left h5 (abs_nonneg _)).trans_eq ?_
      ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h4).trans ?_)
    rw [← Finset.mul_sum]
    have h5 : ∑ z ∈ N1, |b z| * √(energy (B z) (q z)) ≤ √t * H := by
      have h6 := Real.sum_mul_le_sqrt_mul_sqrt N1 (fun z => |b z|)
        fun z => √(energy (B z) (q z))
      have h7 : ∑ z ∈ N1, √(energy (B z) (q z)) ^ 2 = ∑ z ∈ N1, energy (B z) (q z) :=
        Finset.sum_congr rfl fun z _ => Real.sq_sqrt (hE0 z)
      simp only [sq_abs] at h6
      rw [h7] at h6
      refine h6.trans ((mul_le_mul (Real.sqrt_le_sqrt (hbsum N1 hN1W))
        (Real.sqrt_le_sqrt hEsum) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
      rw [Real.sqrt_mul ht.le, mul_assoc, Real.mul_self_sqrt hH0]
    refine (mul_le_mul_of_nonneg_left h5 (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg hγ2 hdR))).trans_eq ?_
    ring
  -- the linear part
  have hb3 : |∑ z ∈ N1, r z| ≤
      3 * √(H * Q) + 10 * d * (β1 * Eb + β2 * (Eb + √Eb * √(t * H))) / √U := by
    set f' : (Fin d → ℤ) → Terminal d n → ℝ := fun z =>
      cellFlatVolt (b z • vecGrad η (intVec z)) with hf'
    set g' : (Fin d → ℤ) → Terminal d n → ℝ := fun z =>
      flatCurrent (b z • (K *ᵥ vecGrad η (intVec z))) with hg'
    have hH2 : ∑ z ∈ Nc, T z ≤ H :=
      (Finset.sum_le_sum_of_subset_of_nonneg hNcW fun z _ _ => hT0 z).trans hH
    have hJ := abs_sum_cellJ_le hsol hNcW hn hi hU0 ht hm0 f' g'
      (fun z => isZeroTotal_flatCurrent _) hh hhN hy (H := H) (K := Q) hH2 hQ
    have h0 : (0 : Vec d) ∈ closedCell d := fun i => by simp
    have hgr : ∀ z ∉ N1, vecGrad η (intVec z) = 0 := by
      intro z hz
      have h4 : intVec z ∉ tsupport η := fun hmem =>
        hz (hZ1 (hZ0 z 0 h0 (by rwa [add_zero])))
      have h5 : fderiv ℝ η (intVec z) = 0 := by
        have h6 : η =ᶠ[nhds (intVec z)] 0 := notMem_tsupport_iff_eventuallyEq.1 h4
        rw [h6.fderiv_eq]
        simp
      funext j
      simp [vecGrad, h5]
    have hJN : ∑ z ∈ Nc, cellJ U (B z) (q z) (f' z) (g' z) =
        ∑ z ∈ N1, cellJ U (B z) (q z) (f' z) (g' z) := by
      refine (Finset.sum_subset hN1c fun z _ hz => ?_).symm
      have h4 : f' z = 0 := by
        funext a
        simp [hf', hgr z hz, cellFlatVolt, vecDot]
      have h5 : g' z = 0 := by
        funext a
        simp [hg', hgr z hz, flatCurrent, vecDot]
      simp [cellJ, h4, h5]
    rw [hJN] at hJ
    set S' : ℝ := ∑ z ∈ N1, b z * ∑ a : Terminal d n,
      contactArea d n * q z a * ((K *ᵥ vecGrad η (intVec z)) ⬝ᵥ a.normal) with hS'
    have hS : |S'| ≤ 10 * d * (β1 * (∑ z ∈ N2, e z ^ 2) + β2 * ((∑ z ∈ N2, e z ^ 2) +
        √(∑ z ∈ N2, e z ^ 2) * √(∑ z ∈ N2, b z ^ 2))) :=
      abs_skew_sum_le hd v hη hηc hK Z0 N1 N2 hZ0 hN1 hN2 e bm he h1 h2 h3 hβ1 hβ2 hG1 hG2
    have hsum : ∑ z ∈ N1, cellJ U (B z) (q z) (f' z) (g' z) =
        √U * ∑ z ∈ N1, r z + S' := by
      rw [hS', Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h4 : q z ⬝ᵥ g' z = b z * ∑ a : Terminal d n,
          contactArea d n * q z a * ((K *ᵥ vecGrad η (intVec z)) ⬝ᵥ a.normal) := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [hg', flatCurrent, vecDot_eq_dotProduct, smul_dotProduct, smul_eq_mul]
        ring
      have h5 : f' z ⬝ᵥ (B z *ᵥ q z) =
          b z * (cellFlatVolt (vecGrad η (intVec z)) ⬝ᵥ (B z *ᵥ q z)) := by
        simp only [hf', cellFlatVolt_smul, smul_dotProduct, smul_eq_mul]
      unfold cellJ
      rw [h4, h5, hr, add_comm]
    have hEb0 : 0 ≤ ∑ z ∈ N2, e z ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hS2 : |S'| ≤ 10 * d * (β1 * Eb + β2 * (Eb + √Eb * √(t * H))) := by
      refine hS.trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hEb hβ1) (mul_le_mul_of_nonneg_left (add_le_add hEb ?_) hβ2))
        (by positivity))
      exact mul_le_mul (Real.sqrt_le_sqrt hEb) (Real.sqrt_le_sqrt (hbsum N2 hN2W))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h4 : √U * |∑ z ∈ N1, r z| ≤
        3 * √U * √(H * Q) + 10 * d * (β1 * Eb + β2 * (Eb + √Eb * √(t * H))) := by
      have h5 : √U * ∑ z ∈ N1, r z = (∑ z ∈ N1, cellJ U (B z) (q z) (f' z) (g' z)) - S' := by
        rw [hsum, add_sub_cancel_right]
      have h6 : √U * |∑ z ∈ N1, r z| = |√U * ∑ z ∈ N1, r z| := by
        rw [abs_mul, abs_of_pos hsU]
      rw [h6, h5]
      exact (abs_sub _ _).trans (add_le_add hJ hS2)
    refine le_of_mul_le_mul_left (h4.trans_eq ?_) hsU
    field_simp
  have h4 : ∑ z ∈ N1, (ηc z * energy (B z) (q z) + t⁻¹ / 2 * P z) ≤
      |∑ z ∈ N1, e1 z| + |∑ z ∈ N1, e2 z| + |∑ z ∈ N1, r z| := by
    rw [hid2]
    refine (neg_le_abs _).trans ?_
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  refine hin.trans (mul_le_mul_of_nonneg_left (h4.trans ?_) zero_le_two)
  have h5 := add_le_add (add_le_add hb1 hb2) hb3
  refine h5.trans_eq ?_
  ring

end HDHC.K11
