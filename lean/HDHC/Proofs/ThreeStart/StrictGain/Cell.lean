module

public import HDHC.Defs.ThreeStart.Basic
public import HDHC.Defs.SanityLinear
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Proofs.Network.PriceValues

/-!
# The flux defect of one cell

Step 1 of the proof of `StrictGain.Stmt`: the flux defect and the energy do not see constants, and
`|F_C(v)|² ≤ C τ² U M E_C(v)` for a regular cell map.
-/

public section

open Matrix

namespace HDHC.StrictGain

variable {d n : ℕ}

/-! ## Constants -/

theorem sum_normal (i : Fin d) : ∑ a : Terminal d n, contactArea d n * a.normal i = 0 := by
  let e : Terminal d n ≃ Terminal d n :=
    ⟨Terminal.opposite, Terminal.opposite, Terminal.opposite_opposite, Terminal.opposite_opposite⟩
  have h : ∀ a : Terminal d n, contactArea d n * (e a).normal i =
      -(contactArea d n * a.normal i) := by
    intro a
    have h1 : (e a).normal = -a.normal := by
      change (Pi.single a.dir a.opposite.sign : Vec d) = -(Pi.single a.dir a.sign : Vec d)
      have h2 : a.opposite.sign = -a.sign := by
        cases hp : a.positive <;> simp [Terminal.sign, Terminal.opposite, hp]
      rw [h2, Pi.single_neg]
    rw [h1, Pi.neg_apply, mul_neg]
  have h3 := Equiv.sum_comp e (fun a => contactArea d n * a.normal i)
  simp only [h, Finset.sum_neg_distrib] at h3
  linarith

theorem cellSlope_add_const {v w : Terminal d n → ℝ} {c : ℝ} (h : ∀ a, w a = v a + c) :
    cellSlope w = cellSlope v := by
  funext i
  simp only [cellSlope, h, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_normal,
    zero_mul, add_zero]

theorem mulVec_add_const {A : CellMap d n} (hA : IsNetwork A) {v w : Terminal d n → ℝ} {c : ℝ}
    (h : ∀ a, w a = v a + c) : A *ᵥ w = A *ᵥ v := by
  funext x
  simp only [mulVec, dotProduct, h, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    hA.row_sum, zero_mul, add_zero]

theorem energy_add_const {A : CellMap d n} (hA : IsNetwork A) {v w : Terminal d n → ℝ} {c : ℝ}
    (h : ∀ a, w a = v a + c) : energy A w = energy A v := by
  rw [hA.energy_eq, hA.energy_eq]
  simp only [h, add_sub_add_right_eq_sub]

theorem fluxDefect_add_const (U : ℝ) (D₀ : Mat d) {A : CellMap d n} (hA : IsNetwork A)
    {v w : Terminal d n → ℝ} {c : ℝ} (h : ∀ a, w a = v a + c) :
    fluxDefect U D₀ A w = fluxDefect U D₀ A v := by
  rw [fluxDefect, fluxDefect, cellSlope_add_const h, physMap, smul_mulVec, smul_mulVec,
    mulVec_add_const hA h]

/-! ## Linearity and the energy of a sum -/

theorem cellMoment_add (g h : Terminal d n → ℝ) :
    cellMoment (g + h) = cellMoment g + cellMoment h := by
  funext i
  simp only [cellMoment, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem cellSlope_add (v w : Terminal d n → ℝ) :
    cellSlope (v + w) = cellSlope v + cellSlope w := by
  funext i
  simp only [cellSlope, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem fluxDefect_add (U : ℝ) (D₀ : Mat d) (A : CellMap d n) (v w : Terminal d n → ℝ) :
    fluxDefect U D₀ A (v + w) = fluxDefect U D₀ A v + fluxDefect U D₀ A w := by
  rw [fluxDefect, fluxDefect, fluxDefect, mulVec_add, cellMoment_add, cellSlope_add, mulVec_add]
  abel

theorem energy_add_le {A : CellMap d n} (hA : IsNetwork A) (v w : Terminal d n → ℝ) :
    energy A (v + w) ≤ 2 * energy A v + 2 * energy A w := by
  have h : ∀ x y, -A x y * ‖(v + w) x - (v + w) y‖ ^ 2 ≤
      2 * (-A x y * ‖v x - v y‖ ^ 2) + 2 * (-A x y * ‖w x - w y‖ ^ 2) := by
    intro x y
    rcases eq_or_ne x y with rfl | hxy
    · simp
    have h0 : 0 ≤ -A x y := neg_nonneg.2 (hA.offDiag_nonpos x y hxy)
    have h1 : ‖(v + w) x - (v + w) y‖ ^ 2 ≤
        2 * ‖v x - v y‖ ^ 2 + 2 * ‖w x - w y‖ ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs, Pi.add_apply]
      nlinarith [sq_nonneg (v x - v y - (w x - w y))]
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  have h2 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h x y
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  rw [hA.energy_eq, hA.energy_eq, hA.energy_eq]
  linarith

/-! ## The sizes of the slope, the current and the flux defect -/

theorem vecNormSq_le_of_forall {x : Vec d} {b : ℝ} (h : ∀ i, x i ^ 2 ≤ b) :
    vecNormSq x ≤ d * b := by
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  simp only [sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  exact h1

theorem cellSlope_sq_le (hd : 1 ≤ d) {U M : ℝ} {A : CellMap d n}
    (hA : ∀ v : Terminal d n → ℝ, areaNormSq (fun x => v x - areaMean v) ≤ M * U * energy A v)
    (v : Terminal d n → ℝ) :
    vecNormSq (cellSlope v) ≤ 2 * d ^ 2 * (M * U * energy A v) := by
  set w : Terminal d n → ℝ := fun x => v x - areaMean v with hw
  have h1 : cellSlope w = cellSlope v :=
    cellSlope_add_const (v := v) (c := -areaMean v) fun a => by simp [hw, sub_eq_add_neg]
  have h2 : ∀ i, cellSlope v i ^ 2 ≤ 2 * d * (M * U * energy A v) := by
    intro i
    have hω := contactArea_pos d n
    have h3 : (∑ a : Terminal d n, contactArea d n * a.normal i * w a) ^ 2 ≤
        (∑ _a : Terminal d n, contactArea d n) * ∑ a, contactArea d n * ‖w a‖ ^ 2 := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => hω.le)
        (fun _ _ => by positivity) fun a _ => ?_
      have h4 : a.normal i ^ 2 ≤ 1 := by
        simp only [Terminal.normal, Pi.single_apply]
        split_ifs
        · cases hp : a.positive <;> simp [Terminal.sign, hp]
        · norm_num
      rw [Real.norm_eq_abs, sq_abs]
      have h5 : 0 ≤ (contactArea d n * w a) ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left h4 h5]
    rw [sum_contactArea] at h3
    rw [← h1]
    exact h3.trans (mul_le_mul_of_nonneg_left (hA v) (by positivity))
  exact (vecNormSq_le_of_forall h2).trans_eq (by ring)

theorem cellMoment_sq_le {U M : ℝ} (hU : 0 ≤ U) {A : CellMap d n} (hA : IsNetwork A)
    (hi : IsIrreducible A)
    (hv : ∀ (ℓ : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b → price A ℓ 0 ≤ M * b ^ 2)
    (v : Terminal d n → ℝ) :
    vecNormSq (cellMoment (physMap U A *ᵥ v)) ≤ d * (2 * U * M * energy A v) := by
  refine vecNormSq_le_of_forall fun i => ?_
  have hz : IsZeroTotal (A *ᵥ v) := by
    simp only [IsZeroTotal, mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hA.col_sum]
  have hlip : HasLipBound (fun a : Terminal d n => a.point i) 1 := by
    intro x y
    rw [one_mul, eucDist, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have h1 := Finset.single_le_sum (f := fun j => (x.point - y.point) j * (x.point - y.point) j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [sq]
    exact h1
  have h1 := (PriceDuality.proof _ A hA hi v (A *ᵥ v) hz).2.2.2 (fun a => a.point i) 0
    (by simp [IsZeroTotal])
  have h2 : price A v (A *ᵥ v) = 2 * energy A v := ((PriceValues.proof _ A hA hi).1 v).1
  have h3 : price A (fun a => a.point i) 0 ≤ M := by
    simpa using hv _ 1 zero_le_one hlip
  have h4 : pairPairing v (A *ᵥ v) (fun a => a.point i) 0 =
      ∑ a, a.point i * (A *ᵥ v) a := by
    rw [pairPairing, dotProduct_zero, zero_add]
    exact dotProduct_comm _ _
  rw [h2, h4] at h1
  have h5 : cellMoment (physMap U A *ᵥ v) i = √U * ∑ a, a.point i * (A *ᵥ v) a := by
    simp only [cellMoment, physMap, smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h6 : (∑ a, a.point i * (A *ᵥ v) a) ^ 2 ≤ 2 * energy A v * M :=
    h1.trans (mul_le_mul_of_nonneg_left h3
      (mul_nonneg zero_le_two (hA.energy_nonneg v)))
  rw [h5, mul_pow, Real.sq_sqrt hU]
  exact (mul_le_mul_of_nonneg_left h6 hU).trans_eq (by ring)

theorem vecNormSq_sub_le (x y : Vec d) :
    vecNormSq (x - y) ≤ 2 * vecNormSq x + 2 * vecNormSq y := by
  simp only [vecNormSq, vecDot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i + y i)]

/-- Step 1: `|F_C(v)|² ≤ 156 τ² U M E_C(v)`. -/
theorem fluxDefect_sq_le {U M c τ : ℝ} (hU : 0 ≤ U) (hτ : 1 ≤ τ) {A : CellMap 3 n}
    (hA : IsNetwork A) (hi : IsIrreducible A) (hb : HasCellBounds U c M A) (D₀ : Mat 3)
    (hD : ∀ x, vecNormSq (D₀ *ᵥ x) ≤ 4 * τ ^ 2 * vecNormSq x) {M' : ℝ} (hM : M ≤ M')
    (hM0 : 0 ≤ M') (v : Terminal 3 n → ℝ) :
    vecNormSq (fluxDefect U D₀ A v) ≤ 156 * τ ^ 2 * U * M' * energy A v := by
  have hE : 0 ≤ energy A v := hA.energy_nonneg v
  have hg : vecNormSq (cellSlope v) ≤ 18 * (M' * U * energy A v) := by
    refine (cellSlope_sq_le (d := 3) (by norm_num) (U := U) (M := M') (A := A) (fun w => ?_)
      v).trans_eq (by norm_num)
    exact (hb.mean w).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hU)
      (hA.energy_nonneg w))
  have hj : vecNormSq (cellMoment (physMap U A *ᵥ v)) ≤ 6 * U * M' * energy A v := by
    refine (cellMoment_sq_le (M := M') hU hA hi (fun ℓ b hb0 hℓ => ?_) v).trans_eq
      (by norm_num; ring)
    exact (hb.voltage ℓ b hb0 hℓ).trans (mul_le_mul_of_nonneg_right hM (sq_nonneg b))
  have h1 := vecNormSq_sub_le (cellMoment (physMap U A *ᵥ v)) (D₀ *ᵥ cellSlope v)
  have h2 := (hD (cellSlope v)).trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have h3 : 0 ≤ U * M' * energy A v := mul_nonneg (mul_nonneg hU hM0) hE
  have h4 : 1 ≤ τ ^ 2 := one_le_pow₀ hτ
  rw [fluxDefect]
  nlinarith [mul_le_mul_of_nonneg_right h4 h3]

/-! ## The size of the matrices -/

theorem vecNormSq_mulVec_posDef_le {T : Mat d} (hT : T.PosDef) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ a : Vec d, a ⬝ᵥ T *ᵥ a ≤ τ * vecNormSq a) (a : Vec d) :
    vecNormSq (T *ᵥ a) ≤ τ ^ 2 * vecNormSq a := by
  set b := T *ᵥ a with hb
  have hsym : Tᵀ = T := by simpa using hT.isHermitian.eq
  have hpos : ∀ x : Vec d, 0 ≤ x ⬝ᵥ T *ᵥ x := fun x => by
    simpa using hT.posSemidef.dotProduct_mulVec_nonneg x
  have hab : a ⬝ᵥ T *ᵥ b = b ⬝ᵥ b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, ← hb]
  have hq : ∀ t : ℝ, 0 ≤ (b ⬝ᵥ T *ᵥ b) * (t * t) + 2 * (b ⬝ᵥ b) * t + a ⬝ᵥ T *ᵥ a := by
    intro t
    have h1 := hpos (a + t • b)
    rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hab, ← hb] at h1
    simp only [smul_eq_mul] at h1
    linear_combination h1
  have h2 := discrim_le_zero hq
  rw [discrim] at h2
  have hbb : vecNormSq b = b ⬝ᵥ b := rfl
  have h3 : (b ⬝ᵥ b) ^ 2 ≤ (τ * (b ⬝ᵥ b)) * (τ * vecNormSq a) := by
    have h4 : (b ⬝ᵥ b) ^ 2 ≤ (b ⬝ᵥ T *ᵥ b) * (a ⬝ᵥ T *ᵥ a) := by nlinarith
    refine h4.trans (mul_le_mul (h b) (h a) (hpos a) ?_)
    exact mul_nonneg hτ (vecNormSq_nonneg b)
  rcases eq_or_lt_of_le (vecNormSq_nonneg b) with h5 | h5
  · rw [← h5]
    exact mul_nonneg (sq_nonneg τ) (vecNormSq_nonneg a)
  · rw [hbb] at h5 ⊢
    nlinarith

/-- `|D₀ a|² , |D₀ᵀ a|² ≤ 4 τ² |a|²` for `D₀ = T + K`. -/
theorem vecNormSq_D_le {T Km : Mat d} (hT : T.PosDef) (hK : Kmᵀ = -Km) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ a : Vec d, a ⬝ᵥ T *ᵥ a ≤ τ * vecNormSq a ∧ vecNormSq (Km *ᵥ a) ≤ τ ^ 2 * vecNormSq a)
    (a : Vec d) :
    vecNormSq ((T + Km) *ᵥ a) ≤ 4 * τ ^ 2 * vecNormSq a ∧
      vecNormSq ((T + Km)ᵀ *ᵥ a) ≤ 4 * τ ^ 2 * vecNormSq a := by
  have h1 := vecNormSq_mulVec_posDef_le hT hτ (fun x => (h x).1) a
  have h2 := (h a).2
  have hsym : Tᵀ = T := by simpa using hT.isHermitian.eq
  have key : ∀ y : Vec d, vecNormSq y = vecNormSq (Km *ᵥ a) →
      vecNormSq (T *ᵥ a - y) ≤ 4 * τ ^ 2 * vecNormSq a := by
    intro y hy
    have h3 := vecNormSq_sub_le (T *ᵥ a) y
    linarith
  constructor
  · have h3 := key (-(Km *ᵥ a)) (by simp [vecNormSq, vecDot])
    rwa [sub_neg_eq_add, ← add_mulVec] at h3
  · have h3 : (T + Km)ᵀ = T - Km := by rw [transpose_add, hsym, hK, ← sub_eq_add_neg]
    rw [h3, sub_mulVec]
    exact key _ rfl

end HDHC.StrictGain
