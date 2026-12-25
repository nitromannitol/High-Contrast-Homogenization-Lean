module

public import HDHC.Proofs.Compact.SmoothedGradient.Cells
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Proofs.Network.PriceValues
public import HDHC.Defs.Walk.Companion

/-!
# The pairing of a loaded solution with a corrected flat current

Helper for `SmoothedGradient.Stmt`: if `(y, h)` is a correction supported in the cells `N` and `v`
solves the equation with a load there, then `Σ_C ⟨v, flat⟩` is bounded by the energy of `v` with its
loads and the cost of the correction. The statement is deterministic.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK10

variable {d n : ℕ}

/-! ## One cell -/

section Cell

variable {A : CellMap d n}

theorem isZeroTotal_mulVec (hn : IsNetwork A) (v : Terminal d n → ℝ) : IsZeroTotal (A *ᵥ v) := by
  change ∑ a, ∑ b, A a b * v b = 0
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.sum_mul, hn.col_sum b, zero_mul]

theorem isZeroTotal_smul' {h : Terminal d n → ℝ} (hh : IsZeroTotal h) (s : ℝ) :
    IsZeroTotal (s • h) := by
  change ∑ a, s * h a = 0
  rw [← Finset.mul_sum, show ∑ a, h a = 0 from hh, mul_zero]

theorem isZeroTotal_add' {h k : Terminal d n → ℝ} (hh : IsZeroTotal h) (hk : IsZeroTotal k) :
    IsZeroTotal (h + k) := by
  change ∑ a, (h a + k a) = 0
  rw [Finset.sum_add_distrib, show ∑ a, h a = 0 from hh, show ∑ a, k a = 0 from hk, add_zero]

theorem unitPrice_nonneg (hn : IsNetwork A) (hi : IsIrreducible A) (U : ℝ) (f : Terminal d n → ℝ)
    {h : Terminal d n → ℝ} (hh : IsZeroTotal h) : 0 ≤ unitPrice U A f h :=
  ((PriceDuality.proof _ A hn hi) f _ (isZeroTotal_smul' hh _)).1

theorem energy_le_unitPrice (hn : IsNetwork A) (hi : IsIrreducible A) (U : ℝ)
    (f : Terminal d n → ℝ) {h : Terminal d n → ℝ} (hh : IsZeroTotal h) :
    energy A f ≤ unitPrice U A f h :=
  (((PriceValues.proof _ A hn hi).1 f).2.2).2 ⟨_, isZeroTotal_smul' hh _, rfl⟩

theorem unitPrice_solution (hn : IsNetwork A) (hi : IsIrreducible A) {U : ℝ} (hU : 0 < U)
    (v : Terminal d n → ℝ) : unitPrice U A v (√U • (A *ᵥ v)) = 2 * energy A v := by
  rw [unitPrice, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 hU).ne', one_smul]
  exact (((PriceValues.proof _ A hn hi).1 v).1)

theorem abs_pairPairing_le (hn : IsNetwork A) (hi : IsIrreducible A) {U : ℝ} (hU : 0 < U)
    (f f' : Terminal d n → ℝ) {h h' : Terminal d n → ℝ} (hh : IsZeroTotal h)
    (hh' : IsZeroTotal h') :
    |pairPairing f h f' h'| ≤ √U * √(unitPrice U A f h * unitPrice U A f' h') := by
  have hs : 0 < √U := Real.sqrt_pos.2 hU
  have h1 := ((PriceDuality.proof _ A hn hi) f _ (isZeroTotal_smul' hh (√U)⁻¹)).2.2.2 f' _
    (isZeroTotal_smul' hh' (√U)⁻¹)
  have h2 : pairPairing f ((√U)⁻¹ • h) f' ((√U)⁻¹ • h') =
      (√U)⁻¹ * pairPairing f h f' h' := by
    simp only [pairPairing, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  have h3 := Real.abs_le_sqrt h1
  rw [h2, abs_mul, abs_of_pos (inv_pos.2 hs), inv_mul_eq_div, div_le_iff₀ hs, mul_comm] at h3
  exact h3

end Cell

/-! ## The sum over the cells -/

/-- The number `E_C(v) + Q_U(l, k) + t Σ m f²` of one cell. -/
noncomputable def cellData (U t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m v f : Contact d n → ℝ)
    (l k : (Fin d → ℤ) → Terminal d n → ℝ) (z : Fin d → ℤ) : ℝ :=
  cellE A z v + unitPrice U (A z)ᵀ (l z) (k z) + t * ∑ a, m (glue z a) * f (glue z a) ^ 2

theorem cellE_nonneg {A : (Fin d → ℤ) → CellMap d n} (hn : ∀ z, IsNetwork (A z))
    (z : Fin d → ℤ) (v : Contact d n → ℝ) : 0 ≤ cellE A z v :=
  (hn z).energy_nonneg _

theorem cellData_nonneg {U t : ℝ} {A : (Fin d → ℤ) → CellMap d n} (hn : ∀ z, IsNetwork (A z))
    (hi : ∀ z, IsIrreducible (A z)) (ht : 0 ≤ t) {m v f : Contact d n → ℝ} (hm : ∀ x, 0 ≤ m x)
    {l k : (Fin d → ℤ) → Terminal d n → ℝ} (hk : ∀ z, IsZeroTotal (k z)) (z : Fin d → ℤ) :
    0 ≤ cellData U t A m v f l k z := by
  have h1 := cellE_nonneg hn z v
  have h2 := unitPrice_nonneg (hn z).transpose (hi z).transpose U (l z) (hk z)
  have h3 : 0 ≤ ∑ a, m (glue z a) * f (glue z a) ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hm _) (sq_nonneg _)
  have h4 := mul_nonneg ht h3
  unfold cellData
  linarith

/-- The pairing of a loaded solution `v` with the flat currents of `c`, corrected by `(y, h)`. -/
theorem sq_flatPairing_le {U t : ℝ} (hU : 0 < U) (ht : 0 < t)
    {A : (Fin d → ℤ) → CellMap d n} (hn : ∀ z, IsNetwork (A z))
    (hi : ∀ z, IsIrreducible (A z)) {m v f : Contact d n → ℝ} (hm : ∀ x, 0 ≤ m x)
    {l k : (Fin d → ℤ) → Terminal d n → ℝ} {O : Set (Vec d)} (hsol : SolvesLoaded U A m v f l k O)
    {N : Finset (Fin d → ℤ)} (hN : ∀ z ∈ N, z ∈ cellsMeeting O) {y : Contact d n → ℝ}
    {h : (Fin d → ℤ) → Terminal d n → ℝ} (hh : IsCorrection (N : Set (Fin d → ℤ)) y h)
    (c : (Fin d → ℤ) → Vec d) :
    (∑ z ∈ N, ∑ a, v (glue z a) * flatCurrent (c z) a) ^ 2 ≤
      16 * U * (∑ z ∈ N, cellData U t A m v f l k z) *
        (∑ z ∈ N, unitPrice U (A z) (cellVolt y z) (flatCurrent (c z) + h z) +
          t⁻¹ * ∑ z ∈ N, faceSum z (fun x => m x * y x ^ 2)) := by
  classical
  have hsU : 0 < √U := Real.sqrt_pos.2 hU
  set E : (Fin d → ℤ) → ℝ := fun z => cellE A z v with hE
  set L : (Fin d → ℤ) → ℝ := fun z => unitPrice U (A z)ᵀ (l z) (k z) with hL
  set F : (Fin d → ℤ) → ℝ := fun z => ∑ a, m (glue z a) * f (glue z a) ^ 2 with hF
  set P : (Fin d → ℤ) → ℝ :=
    fun z => unitPrice U (A z) (cellVolt y z) (flatCurrent (c z) + h z) with hP
  set T : (Fin d → ℤ) → ℝ := fun z => faceSum z (fun x => m x * y x ^ 2) with hT
  have hcur : ∀ z, IsZeroTotal (flatCurrent (n := n) (c z) + h z) := fun z =>
    isZeroTotal_add' (sum_flatCurrent _) (hh.isCurrentField.1 z)
  have hE0 : ∀ z, 0 ≤ E z := fun z => cellE_nonneg hn z v
  have hL0 : ∀ z, 0 ≤ L z := fun z =>
    unitPrice_nonneg (hn z).transpose (hi z).transpose U (l z) (hsol.1 z)
  have hF0 : ∀ z, 0 ≤ F z := fun z =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hm _) (sq_nonneg _)
  have hP0 : ∀ z, 0 ≤ P z := fun z => unitPrice_nonneg (hn z) (hi z) U _ (hcur z)
  have hT0 : ∀ z, 0 ≤ T z := fun z =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hm _) (sq_nonneg _)
  set g : (Fin d → ℤ) → Terminal d n → ℝ := fun z => A z *ᵥ l z + (√U)⁻¹ • k z with hg
  set B : (Fin d → ℤ) → ℝ := fun z => ∑ a, y (glue z a) * g z a with hB
  set X : (Fin d → ℤ) → ℝ := fun z => pairPairing (cellVolt v z) (√U • (A z *ᵥ cellVolt v z))
    (cellVolt y z) (flatCurrent (c z) + h z) with hX
  set img : Finset (Contact d n) :=
    (N ×ˢ Finset.univ).image (fun p : (Fin d → ℤ) × Terminal d n => glue p.1 p.2) with himg
  have hy0 : ∀ z a, y (glue z a) ≠ 0 → z ∈ N := by
    intro z a hy
    by_contra hz
    exact hy (congrFun (hh.volt_eq_zero z (by simpa using hz)) a)
  -- the two exchanges of sums
  have hvh : ∑ z ∈ N, ∑ a, v (glue z a) * h z a = 0 := by
    rw [sum_glue_exchange N v h]
    · exact Finset.sum_eq_zero fun x _ => by rw [hh.isCurrentField.2 x, mul_zero]
    · intro z a _ hne
      by_contra hz
      exact hne (congrFun (hh.current_eq_zero z (by simpa using hz)) a)
  have hex : ∀ G : (Fin d → ℤ) → Terminal d n → ℝ,
      ∑ z ∈ N, ∑ a, y (glue z a) * G z a = ∑ x ∈ img, y x * glueSum G x :=
    fun G => sum_glue_exchange N y G fun z a hy _ => hy0 z a hy
  have hyAv : ∑ z ∈ N, ∑ a, y (glue z a) * (A z *ᵥ cellVolt v z) a =
      (∑ z ∈ N, B z) + ∑ x ∈ img, y x * (m x * f x) := by
    rw [hex]
    simp only [hB]
    rw [hex, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨⟨z, a⟩, hp, rfl⟩ := Finset.mem_image.1 hx
    have hz := (Finset.mem_product.1 hp).1
    rw [← W3.op_globalNet hn, hsol.2 z (hN z hz) a, mul_add]
  -- the identity
  have hid : ∑ z ∈ N, ∑ a, v (glue z a) * flatCurrent (c z) a =
      (∑ z ∈ N, X z) - √U * ((∑ z ∈ N, B z) + ∑ x ∈ img, y x * (m x * f x)) := by
    have h1 : ∀ z, X z = (∑ a, v (glue z a) * flatCurrent (c z) a) +
        (∑ a, v (glue z a) * h z a) +
        √U * ∑ a, y (glue z a) * (A z *ᵥ cellVolt v z) a := by
      intro z
      simp only [hX, pairPairing, dotProduct, cellVolt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_add_distrib, Finset.sum_add_distrib, hvh,
      ← Finset.mul_sum, hyAv]
    ring
  -- the three bounds
  have hXb : ∀ z, |X z| ≤ √U * (√(2 * E z) * √(P z)) := by
    intro z
    have h1 := abs_pairPairing_le (hn z) (hi z) hU (cellVolt v z) (cellVolt y z)
      (isZeroTotal_smul' (isZeroTotal_mulVec (hn z) (cellVolt v z)) (√U)) (hcur z)
    rw [unitPrice_solution (hn z) (hi z) hU] at h1
    rw [← Real.sqrt_mul (mul_nonneg two_pos.le (hE0 z))]
    exact h1
  have hBb : ∀ z, |B z| ≤ √(P z) * √(2 * L z) := by
    intro z
    have hnT := (hn z).transpose
    have hiT := (hi z).transpose
    have h1 := abs_pairPairing_le hnT hiT hU (cellVolt y z) (l z)
      (isZeroTotal_smul' (isZeroTotal_mulVec hnT (cellVolt y z)) (√U)) (hsol.1 z)
    rw [unitPrice_solution hnT hiT hU, energy_transpose] at h1
    have h2 : pairPairing (cellVolt y z) (√U • ((A z)ᵀ *ᵥ cellVolt y z)) (l z) (k z) =
        √U * B z := by
      have h3 : ((A z)ᵀ *ᵥ cellVolt y z) ⬝ᵥ l z = cellVolt y z ⬝ᵥ (A z *ᵥ l z) := by
        rw [mulVec_transpose, ← dotProduct_mulVec]
      have h4 : B z = cellVolt y z ⬝ᵥ (A z *ᵥ l z) + (√U)⁻¹ * (cellVolt y z ⬝ᵥ k z) := by
        rw [← smul_eq_mul, ← dotProduct_smul, ← dotProduct_add]
        rfl
      rw [pairPairing, smul_dotProduct, smul_eq_mul, h3, h4, mul_add, ← mul_assoc,
        mul_inv_cancel₀ hsU.ne', one_mul, add_comm]
    rw [h2, abs_mul, abs_of_pos hsU] at h1
    have h5 := le_of_mul_le_mul_left h1 hsU
    have h6 : energy (A z) (cellVolt y z) ≤ P z := energy_le_unitPrice (hn z) (hi z) U _ (hcur z)
    refine h5.trans ?_
    rw [← Real.sqrt_mul (hP0 z)]
    refine Real.sqrt_le_sqrt ?_
    have h7 := mul_le_mul_of_nonneg_right h6 (mul_nonneg two_pos.le (hL0 z))
    change 2 * energy (A z) (cellVolt y z) * L z ≤ P z * (2 * L z)
    linarith
  have hMF : |∑ x ∈ img, y x * (m x * f x)| ≤ √(∑ z ∈ N, T z) * √(∑ z ∈ N, F z) := by
    have h1 : (∑ x ∈ img, y x * (m x * f x)) ^ 2 ≤
        (∑ x ∈ img, m x * y x ^ 2) * ∑ x ∈ img, m x * f x ^ 2 := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => ?_) (fun x _ => ?_)
        fun x _ => le_of_eq ?_
      · exact mul_nonneg (hm x) (sq_nonneg _)
      · exact mul_nonneg (hm x) (sq_nonneg _)
      · ring
    have h2 : ∑ x ∈ img, m x * y x ^ 2 ≤ ∑ z ∈ N, T z := by
      have h3 : ∑ z ∈ N, T z = ∑ x ∈ N ×ˢ (Finset.univ : Finset (FacePlace d n)),
          m x * y x ^ 2 := by
        rw [Finset.sum_product]
        rfl
      rw [h3, ← Finset.sum_filter_of_ne (p := fun x : Contact d n => x.1 ∈ N)]
      · refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
          fun x _ _ => mul_nonneg (hm x) (sq_nonneg _)
        exact Finset.mem_product.2 ⟨(Finset.mem_filter.1 hx).2, Finset.mem_univ _⟩
      · intro x _ hx
        have hyx : y x ≠ 0 := fun h0 => hx (by rw [h0]; ring)
        rw [← W3.glue_posTerm x] at hyx
        exact hy0 _ _ hyx
    have h4 : ∑ x ∈ img, m x * f x ^ 2 ≤ ∑ z ∈ N, F z := by
      refine (Finset.sum_image_le_of_nonneg fun x _ => mul_nonneg (hm x) (sq_nonneg _)).trans ?_
      rw [Finset.sum_product]
    have h5 := Real.abs_le_sqrt (h1.trans (mul_le_mul h2 h4
      (Finset.sum_nonneg fun x _ => mul_nonneg (hm x) (sq_nonneg _))
      (Finset.sum_nonneg fun z _ => hT0 z)))
    rwa [Real.sqrt_mul (Finset.sum_nonneg fun z _ => hT0 z)] at h5
  -- the sum
  set H := ∑ z ∈ N, cellData U t A m v f l k z with hH
  set M := ∑ z ∈ N, P z + t⁻¹ * ∑ z ∈ N, T z with hM
  have hHsum : H = (∑ z ∈ N, E z) + (∑ z ∈ N, L z) + t * ∑ z ∈ N, F z := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rfl
  have hsE : 0 ≤ ∑ z ∈ N, E z := Finset.sum_nonneg fun z _ => hE0 z
  have hsL : 0 ≤ ∑ z ∈ N, L z := Finset.sum_nonneg fun z _ => hL0 z
  have hsF : 0 ≤ ∑ z ∈ N, F z := Finset.sum_nonneg fun z _ => hF0 z
  have hsP : 0 ≤ ∑ z ∈ N, P z := Finset.sum_nonneg fun z _ => hP0 z
  have hsT : 0 ≤ ∑ z ∈ N, T z := Finset.sum_nonneg fun z _ => hT0 z
  have htF : 0 ≤ t * ∑ z ∈ N, F z := mul_nonneg ht.le hsF
  have htT : 0 ≤ t⁻¹ * ∑ z ∈ N, T z := mul_nonneg (inv_nonneg.2 ht.le) hsT
  have hH0 : 0 ≤ H := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hEH : ∑ z ∈ N, 2 * E z ≤ 2 * H := by
    rw [← Finset.mul_sum]; linarith
  have hLH : ∑ z ∈ N, 2 * L z ≤ 2 * H := by
    rw [← Finset.mul_sum]; linarith
  have hPM : ∑ z ∈ N, P z ≤ M := by linarith
  have h1 : |∑ z ∈ N, X z| ≤ √U * (√(2 * H) * √M) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z _ => hXb z).trans ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hsU.le
    refine (Real.sum_sqrt_mul_sqrt_le N (fun z => mul_nonneg two_pos.le (hE0 z)) hP0).trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt hEH) (Real.sqrt_le_sqrt hPM) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have h2 : |∑ z ∈ N, B z| ≤ √M * √(2 * H) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z _ => hBb z).trans ?_)
    refine (Real.sum_sqrt_mul_sqrt_le N hP0 fun z => mul_nonneg two_pos.le (hL0 z)).trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt hPM) (Real.sqrt_le_sqrt hLH) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have h3 : |∑ x ∈ img, y x * (m x * f x)| ≤ √M * √H := by
    refine hMF.trans ?_
    have h4 : √(∑ z ∈ N, T z) * √(∑ z ∈ N, F z) =
        √(t⁻¹ * ∑ z ∈ N, T z) * √(t * ∑ z ∈ N, F z) := by
      rw [← Real.sqrt_mul hsT, ← Real.sqrt_mul htT]
      congr 1
      field_simp
    rw [h4]
    exact mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hmain : |∑ z ∈ N, ∑ a, v (glue z a) * flatCurrent (c z) a| ≤ 4 * (√U * (√H * √M)) := by
    rw [hid]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hsU]
    have h4 := (abs_add_le (∑ z ∈ N, B z) (∑ x ∈ img, y x * (m x * f x))).trans (add_le_add h2 h3)
    have h5 := add_le_add h1 (mul_le_mul_of_nonneg_left h4 hsU.le)
    refine h5.trans ?_
    have h6 : √(2 * H) ≤ 3 / 2 * √H := by
      rw [Real.sqrt_mul two_pos.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have h7 : 0 ≤ √U * √M := mul_nonneg hsU.le (Real.sqrt_nonneg _)
    have h8 := mul_le_mul_of_nonneg_left h6 h7
    have h9 : 0 ≤ √U * (√H * √M) :=
      mul_nonneg hsU.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    linear_combination 2 * h8 + 0 * h9
  have h4 := pow_le_pow_left₀ (abs_nonneg _) hmain 2
  rw [sq_abs] at h4
  refine h4.trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hU.le, Real.sq_sqrt hH0, Real.sq_sqrt hM0]
  ring

end HDHC.CompactK10
