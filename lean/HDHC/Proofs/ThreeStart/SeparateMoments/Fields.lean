module

public import HDHC.Proofs.ThreeStart.SeparateMoments.Current
public import HDHC.Proofs.ThreeStart.SeparateMoments.Energy
public import HDHC.Proofs.ThreeStart.SeparateMoments.Lattice
public import HDHC.Statements.Walk.UnitPriceBounds

/-!
# The stationary functions of one solution

Helper for `SeparateMoments.Stmt`. The centered cell voltage, the face remainder `R`, the slope, the
moment and the higher moments of the current: algebraic identities, bounds by `cellSize`, and
stationarity.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.T4

/-! ## One cell -/

section Cell

variable {n : ℕ}

theorem vecNormSq_nonneg (p : Vec 3) : 0 ≤ vecNormSq p := by
  unfold vecNormSq vecDot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)

private theorem const_le {c κ H : ℝ} (hc : c ≤ κ) (hκ : 1 ≤ κ) (hH : 1 ≤ H) :
    c * H ^ c ≤ κ * H ^ κ := by
  have h0 : 0 ≤ H := zero_le_one.trans hH
  rcases le_total c 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (Real.rpow_nonneg h0 _)).trans
      (mul_nonneg (zero_le_one.trans hκ) (Real.rpow_nonneg h0 _))
  · exact mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le hH hc) (Real.rpow_nonneg h0 _)
      (zero_le_one.trans hκ)

/-- The centered voltage minus the flat one, in the norm of the area. -/
theorem areaNormSq_centered_le {U c H κ : ℝ} {A : CellMap 3 n} (hA : IsRegularCellMap U c H A)
    (hU : 0 ≤ U) (hH : 1 ≤ H) (hc : c ≤ κ) (hκ : 1 ≤ κ) (v : Terminal 3 n → ℝ) (p : Vec 3) :
    areaNormSq (fun a => v a - areaMean v - vecDot p a.point) ≤
      2 * κ * (U * H ^ κ * energy A v) + 9 * vecNormSq p := by
  have hE := hA.isNetwork.energy_nonneg v
  have h1 : areaNormSq (fun a => v a - areaMean v) ≤ κ * (U * H ^ κ * energy A v) := by
    refine (hA.bounds.mean v).trans ?_
    have h2 := const_le hc hκ hH
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hU hE)
    calc c * H ^ c * U * energy A v = c * H ^ c * (U * energy A v) := by ring
      _ ≤ κ * H ^ κ * (U * energy A v) := h3
      _ = κ * (U * H ^ κ * energy A v) := by ring
  have h4 : areaNormSq (fun a => v a - areaMean v - vecDot p a.point) ≤
      2 * areaNormSq (fun a => v a - areaMean v) +
        2 * areaNormSq (fun a : Terminal 3 n => vecDot p a.point) := by
    simp only [areaNormSq, Real.norm_eq_abs, sq_abs, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have hω := (contactArea_pos 3 n).le
    nlinarith only [mul_nonneg hω (sq_nonneg (v a - areaMean v + vecDot p a.point))]
  have h5 := areaNormSq_flat_le (n := n) p
  have h6 : ((3 : ℕ) : ℝ) ^ 2 / 2 = 9 / 2 := by norm_num
  rw [h6] at h5
  linarith

/-- A higher moment of the current of a voltage, by the duality of the price. -/
theorem sq_corner_le {U c cU H κ : ℝ} {A : CellMap 3 n} (hA : IsRegularCellMap U c H A)
    (hU : 1 ≤ U) (hH : 1 ≤ H) (hκ : 1 ≤ κ) (hc0 : 1 ≤ cU) (hcU : cU ≤ κ)
    (hpair : ∀ v h v' h' : Terminal 3 n → ℝ, IsZeroTotal h → IsZeroTotal h' →
      |pairPairing v h v' h'| / √U ≤ √(unitPrice U A v h * unitPrice U A v' h'))
    (hsol : ∀ v, unitPrice U A v (√U • A *ᵥ v) = 2 * energy A v)
    (hlip : ∀ (ℓ h : Terminal 3 n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b → IsZeroTotal h →
      unitPrice U A ℓ h ≤ cU * H ^ cU * (b ^ 2 + currentNormSq h))
    (v : Terminal 3 n → ℝ) (S : Finset (Fin 3)) (hz : IsZeroTotal (√U • A *ᵥ v)) :
    ((√U • A *ᵥ v) ⬝ᵥ fun a => ∏ i ∈ S, corner i a) ^ 2 ≤
      18 * κ * (U * H ^ κ * energy A v) := by
  have hE := hA.isNetwork.energy_nonneg v
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  set f : Terminal 3 n → ℝ := fun a => ∏ i ∈ S, corner i a with hf
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = S.card := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := hb ▸ Nat.cast_nonneg _
  have hb3 : b ≤ 3 := by
    have h1 := S.card_le_univ
    rw [Fintype.card_fin] at h1
    rw [hb]
    exact_mod_cast h1
  have h0 : IsZeroTotal (0 : Terminal 3 n → ℝ) := by simp [IsZeroTotal]
  have hq : unitPrice U A f 0 ≤ cU * H ^ cU * b ^ 2 := by
    have h1 := hlip f 0 b hb0 (hb ▸ hasLipBound_prod_corner S) h0
    have h2 : currentNormSq (0 : Terminal 3 n → ℝ) = 0 := by simp [currentNormSq]
    rwa [h2, add_zero] at h1
  have h1 := hpair v (√U • A *ᵥ v) f 0 hz h0
  have h2 : pairPairing v (√U • A *ᵥ v) f 0 = (√U • A *ᵥ v) ⬝ᵥ f := by
    simp [pairPairing]
  rw [h2, hsol] at h1
  have hK : 0 ≤ cU * H ^ cU * b ^ 2 :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hc0) (Real.rpow_nonneg hH0 _)) (sq_nonneg _)
  have h3 : |(√U • A *ᵥ v) ⬝ᵥ f| / √U ≤ √(2 * energy A v * (cU * H ^ cU * b ^ 2)) :=
    h1.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hq (mul_nonneg zero_le_two hE)))
  have h4 := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) h3 2
  rw [div_pow, sq_abs, Real.sq_sqrt hU0.le,
    Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hE) hK), div_le_iff₀ hU0] at h4
  refine h4.trans ?_
  have h5 : cU * H ^ cU ≤ κ * H ^ κ := const_le hcU hκ hH
  have h6 : b ^ 2 ≤ 9 := by nlinarith only [hb0, hb3]
  have h7 : cU * H ^ cU * b ^ 2 ≤ κ * H ^ κ * 9 :=
    mul_le_mul h5 h6 (sq_nonneg _)
      (mul_nonneg (zero_le_one.trans hκ) (Real.rpow_nonneg hH0 _))
  have h8 := mul_le_mul_of_nonneg_left h7 (mul_nonneg (mul_nonneg zero_le_two hE) hU0.le)
  calc 2 * energy A v * (cU * H ^ cU * b ^ 2) * U
      = 2 * energy A v * U * (cU * H ^ cU * b ^ 2) := by ring
    _ ≤ 2 * energy A v * U * (κ * H ^ κ * 9) := h8
    _ = 18 * κ * (U * H ^ κ * energy A v) := by ring

theorem isZeroTotal_current {A : CellMap 3 n} (hA : IsNetwork A) (U : ℝ)
    (v : Terminal 3 n → ℝ) : IsZeroTotal (√U • A *ᵥ v) := by
  simp only [IsZeroTotal, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, hA.col_sum]

end Cell

/-! ## The functions of a solution -/

variable {n : ℕ} {S : Type*} [MeasurableSpace S]

/-- The voltage of the cell `C_z` minus its area mean and the flat voltage `p · (x - z)`. -/
noncomputable def cen (u : Sample 3 S → Contact 3 n → ℝ) (p : Vec 3) (x : Sample 3 S)
    (z : Fin 3 → ℤ) : Terminal 3 n → ℝ :=
  fun a => cellVolt (u x) z a - areaMean (cellVolt (u x) z) - vecDot p a.point

/-- `b_z`, the area mean of `u - p · x` over the boundary of `C_z`. -/
noncomputable def bmean (u : Sample 3 S → Contact 3 n → ℝ) (p : Vec 3) (x : Sample 3 S)
    (z : Fin 3 → ℤ) : ℝ :=
  areaMean (cellVolt (fun y => u x y - vecDot p y.point) z)

/-- The mean of the centered voltage over the negative face; `R_i(z) = -faceRem i (z + e_i)`. -/
noncomputable def faceRem (u : Sample 3 S → Contact 3 n → ℝ) (p : Vec 3) (i : Fin 3)
    (x : Sample 3 S) (z : Fin 3 → ℤ) : ℝ :=
  faceMean i false (cen u p x z)

/-- `g_{C_z}(u)_i - p_i`. -/
noncomputable def slopeErr (u : Sample 3 S → Contact 3 n → ℝ) (p : Vec 3) (i : Fin 3)
    (x : Sample 3 S) (z : Fin 3 → ℤ) : ℝ :=
  cellSlope (cellVolt (u x) z) i - p i

variable {u : Sample 3 S → Contact 3 n → ℝ} {p : Vec 3}

omit [MeasurableSpace S] in
theorem cellVolt_sub_flat (x : Sample 3 S) (z : Fin 3 → ℤ) :
    cellVolt (fun y => u x y - vecDot p y.point) z =
      fun a => cellVolt (u x) z a - (vecDot p (intVec z) + vecDot p a.point) := by
  funext a
  simp only [cellVolt, glue_point, vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [MeasurableSpace S] in
theorem cellVolt_sub_bmean (x : Sample 3 S) (z : Fin 3 → ℤ) (a : Terminal 3 n) :
    cellVolt (fun y => u x y - vecDot p y.point) z a - bmean u p x z = cen u p x z a := by
  have h : bmean u p x z = areaMean (cellVolt (u x) z) - vecDot p (intVec z) := by
    have h1 : areaMean (fun a : Terminal 3 n => vecDot p (intVec z) + vecDot p a.point) =
        vecDot p (intVec z) := by
      rw [areaMean_add, areaMean_const (by norm_num), areaMean_flat, add_zero]
    rw [bmean, cellVolt_sub_flat, areaMean_sub, h1]
  rw [h, cellVolt_sub_flat, cen]
  ring

omit [MeasurableSpace S] in
theorem areaMean_cen (x : Sample 3 S) (z : Fin 3 → ℤ) : areaMean (cen u p x z) = 0 := by
  have h : cen u p x z =
      fun a => (cellVolt (u x) z a - areaMean (cellVolt (u x) z)) - vecDot p a.point := rfl
  rw [h, areaMean_sub, areaMean_sub, areaMean_const (by norm_num), areaMean_flat, sub_self,
    sub_zero]

omit [MeasurableSpace S] in
theorem slopeErr_eq (i : Fin 3) (x : Sample 3 S) (z : Fin 3 → ℤ) :
    slopeErr u p i x z = faceMean i true (cen u p x z) - faceMean i false (cen u p x z) := by
  have h : cellVolt (u x) z = fun a =>
      cen u p x z a + vecDot p a.point + areaMean (cellVolt (u x) z) := by
    funext a
    simp only [cen]
    ring
  have h1 : ∀ e : Bool, faceMean i e (cellVolt (u x) z) = faceMean i e (cen u p x z) +
      (if e then 1 else -1) * p i / 2 + areaMean (cellVolt (u x) z) := by
    intro e
    conv_lhs => rw [h]
    rw [faceMean_add, faceMean_add, faceMean_flat, faceMean_const]
  rw [slopeErr, cellSlope_eq_faceMean, h1, h1]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

omit [MeasurableSpace S] in
/-- The difference of the means `b` of two neighbors. -/
theorem bmean_sub (i : Fin 3) (x : Sample 3 S) (z : Fin 3 → ℤ) :
    bmean u p x (z + unit i) - bmean u p x z =
      slopeErr u p i x z + faceRem u p i x z - faceRem u p i x (z + unit i) := by
  have h1 : ∀ (e : Bool) (z' : Fin 3 → ℤ),
      faceMean i e (cellVolt (fun y => u x y - vecDot p y.point) z') =
        faceMean i e (cen u p x z') + bmean u p x z' := by
    intro e z'
    have h2 : cellVolt (fun y => u x y - vecDot p y.point) z' =
        fun a => cen u p x z' a + bmean u p x z' := by
      funext a
      rw [← cellVolt_sub_bmean]
      ring
    conv_lhs => rw [h2]
    rw [faceMean_add, faceMean_const]
  have h3 : faceMean i true (cellVolt (fun y => u x y - vecDot p y.point) z) =
      faceMean i false (cellVolt (fun y => u x y - vecDot p y.point) (z + unit i)) := by
    simp only [faceMean, cellVolt]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by rw [W3.glue_shared z i s]
  rw [h1, h1] at h3
  rw [slopeErr_eq, faceRem, faceRem]
  linarith

/-! ## Stationarity and measurability -/

theorem shiftContact_glue (c z : Fin 3 → ℤ) (a : Terminal 3 n) :
    shiftContact c (glue z a) = glue (z + c) a := by
  simp only [shiftContact, glue, Prod.mk.injEq, and_true]
  split_ifs
  · rfl
  · exact sub_add_eq_add_sub _ _ _

theorem cen_shift {Q : Measure (Sample 3 S)} (hu : HasStationaryDiff Q u) (c : Fin 3 → ℤ) :
    ∀ᵐ x ∂Q, ∀ z, cen u p (shiftSample c x) z = cen u p x (z + c) := by
  filter_upwards [hu c] with x hx z
  have h : ∀ (w : Terminal 3 n → ℝ) (a), w a - areaMean w = areaMean fun b => w a - w b :=
    fun w a => by rw [areaMean_sub, areaMean_const (by norm_num)]
  funext a
  simp only [cen, h]
  congr 2
  funext b
  simp only [cellVolt]
  rw [hx, shiftContact_glue, shiftContact_glue]

theorem measurable_cen (hu : ∀ y, Measurable fun x => u x y) (z : Fin 3 → ℤ)
    (a : Terminal 3 n) : Measurable fun x => cen u p x z a := by
  have h : Measurable fun x => areaMean (cellVolt (u x) z) := by
    simp only [areaMean, cellVolt, smul_eq_mul]
    exact measurable_const.mul
      (Finset.measurable_sum _ fun b _ => measurable_const.mul (hu _))
  exact ((hu _).sub h).sub measurable_const

theorem measurable_faceMean_cen (hu : ∀ y, Measurable fun x => u x y) (z : Fin 3 → ℤ)
    (i : Fin 3) (e : Bool) : Measurable fun x => faceMean i e (cen u p x z) := by
  unfold faceMean
  exact measurable_const.mul (Finset.measurable_sum _ fun s _ => measurable_cen hu z _)

/-- A function with a square at most `K Ψ`, where `Ψ` is integrable, which commutes with the
shifts, is stationary and square integrable. -/
theorem latStat_of_sq_le {Q : Measure (Sample 3 S)} {f Ψ : Sample 3 S → (Fin 3 → ℤ) → ℝ}
    {K : ℝ} (hΨ : Integrable (fun x => Ψ x 0) Q)
    (hm : AEStronglyMeasurable (fun x => f x 0) Q)
    (hb : ∀ᵐ x ∂Q, f x 0 ^ 2 ≤ K * Ψ x 0)
    (hs : ∀ a, ∀ᵐ x ∂Q, ∀ z, f (shiftSample a x) z = f x (z + a)) :
    LatStat Q f ∧ ∫ x, f x 0 ^ 2 ∂Q ≤ K * ∫ x, Ψ x 0 ∂Q := by
  have h1 : Integrable (fun x => f x 0 ^ 2) Q := by
    refine Integrable.mono' (hΨ.const_mul K) (hm.pow 2) (hb.mono fun x hx => ?_)
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨⟨(memLp_two_iff_integrable_sq hm).2 h1, hs⟩, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae h1 (hΨ.const_mul K) hb

end HDHC.T4
