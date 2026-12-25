module

public import HDHC.Proofs.Three.UnitTestVariance.Geometry
public import HDHC.Proofs.Three.UnitTestVariance.Numbers

/-!
# The box of the data

Helpers for node AC18d(2). The cells of the data lie in a box about the cell of the centre, of side
polynomial in `T = (2KU)^M`, and every start from which a path reaches them without leaving its
ellipsoid lies in this box.
-/

public section

open Matrix
open scoped ENNReal

namespace HDHC.H5

open HDHC.CompactK2

variable {d n : ℕ}

theorem mem_box_of_latticeSize_le {z z₀ : Fin d → ℤ} {D : ℕ} (h : latticeSize (z - z₀) ≤ D) :
    z ∈ Finset.Icc (fun i => z₀ i - (D : ℤ)) fun i => z₀ i + (D : ℤ) := by
  have h1 : ∀ i, (z i - z₀ i).natAbs ≤ D := fun i =>
    (Finset.le_sup (f := fun i => ((z - z₀) i).natAbs) (Finset.mem_univ i)).trans h
  refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
  · have := h1 i
    change z₀ i - (D : ℤ) ≤ z i
    omega
  · have := h1 i
    change z i ≤ z₀ i + (D : ℤ)
    omega

/-- The finite set of the cells with a nonzero weight. -/
theorem exists_support (ψ : (Fin d → ℤ) → ℝ) (x₀ : Vec d) {B : ℝ}
    (hψ : ∀ z, ψ z ≠ 0 → eLen (x₀ - intVec z) ≤ B) :
    ∃ Sp : Finset (Fin d → ℤ), (∀ z, ψ z ≠ 0 → z ∈ Sp) ∧ (∀ z ∈ Sp, ψ z ≠ 0) ∧
      ∀ z ∈ Sp, latticeSize (z - fun i => ⌊x₀ i⌋) ≤ ⌈B⌉₊ + 2 := by
  classical
  set R : ℕ := ⌈B⌉₊ + 2 with hR
  set z₀ : Fin d → ℤ := fun i => ⌊x₀ i⌋ with hz₀
  have h1 : ∀ z, ψ z ≠ 0 → latticeSize (z - z₀) ≤ R := by
    intro z hz
    refine Finset.sup_le fun i _ => ?_
    have h3 := abs_cell_sub_floor_le (x₀ := x₀) (x := intVec z) (z := z) (r := 0) (hψ z hz)
      (fun i => by simp [intVec]) i
    have h4 : (((z i - z₀ i).natAbs : ℕ) : ℝ) ≤ (R : ℝ) := by
      have h5 := Nat.le_ceil B
      refine h3.trans ?_
      rw [hR]
      push_cast
      linarith
    change (z i - z₀ i).natAbs ≤ R
    exact_mod_cast h4
  refine ⟨(Finset.Icc (fun i => z₀ i - R) fun i => z₀ i + R).filter fun z => ψ z ≠ 0,
    fun z hz => ?_, fun z hz => (Finset.mem_filter.1 hz).2,
    fun z hz => h1 z (Finset.mem_filter.1 hz).2⟩
  exact Finset.mem_filter.2 ⟨mem_box_of_latticeSize_le (h1 z hz), hz⟩

/-- A power of `T ≥ 2` dominates a small integer. -/
theorem natCast_le_rpow_self {T : ℝ} (hT : 2 ≤ T) (m : ℕ) : (m : ℝ) ≤ T ^ (m : ℝ) := by
  rw [Real.rpow_natCast]
  have h1 : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have h2 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast h1
  exact h2.trans (pow_le_pow_left₀ zero_le_two hT m)

theorem eight_mul_rpow_le {T a b : ℝ} (hT : 2 ≤ T) (h : a + 3 ≤ b) : 8 * T ^ a ≤ T ^ b := by
  have hT0 : 0 < T := by linarith
  have h8 : (8 : ℝ) ≤ T ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    refine le_trans (le_of_eq (by norm_num : (8 : ℝ) = 2 ^ 3)) ?_
    exact pow_le_pow_left₀ zero_le_two hT 3
  refine (mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hT0.le _)).trans ?_
  rw [← Real.rpow_add hT0]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- The radius of the support is less than half of the radius of the box. -/
theorem support_radius_le {T κ U l Cb K1 : ℝ} {D : ℕ} (hT : 2 ≤ T) (hκ0 : 0 ≤ κ)
    (hκT : κ ≤ T ^ Cb) (hCb : 0 ≤ Cb) (hU : 1 ≤ U) (hUT : U ≤ T) (hl0 : 0 ≤ l) (hlT : l ≤ T)
    (hK1 : Cb + 5 ≤ K1) (hD : T ^ K1 ≤ D) : 2 * (⌈κ * √U * l⌉₊ + 2 + 1) ≤ D := by
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hsqrtU : √U ≤ T := by
    refine le_trans ?_ hUT
    rw [Real.sqrt_le_left (by linarith)]
    exact le_self_pow₀ hU two_ne_zero
  have h1 : κ * √U * l ≤ T ^ (Cb + 2) := by
    have h2 : κ * √U * l ≤ T ^ Cb * T * T :=
      mul_le_mul (mul_le_mul hκT hsqrtU (Real.sqrt_nonneg _) (Real.rpow_nonneg hT0.le _)) hlT hl0
        (mul_nonneg (Real.rpow_nonneg hT0.le _) hT0.le)
    refine h2.trans (le_of_eq ?_)
    rw [mul_assoc, ← sq, Real.rpow_add hT0, show (2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
  have h3 : (1 : ℝ) ≤ T ^ (Cb + 2) := Real.one_le_rpow hT1 (by linarith)
  have h5 := Nat.ceil_lt_add_one (show 0 ≤ κ * √U * l by positivity)
  have h4 : (4 : ℝ) ≤ T ^ (Cb + 2) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hT1 (show (2 : ℝ) ≤ Cb + 2 by linarith))
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    exact le_trans (le_of_eq (by norm_num)) (pow_le_pow_left₀ zero_le_two (by exact_mod_cast hT) 2)
  have h7 := eight_mul_rpow_le (a := Cb + 2) (b := K1) hT (by linarith)
  have h6 : 2 * ((⌈κ * √U * l⌉₊ : ℝ) + 2 + 1) ≤ (D : ℝ) := by
    refine le_trans ?_ hD
    linarith
  exact_mod_cast h6

/-- A start near the centre lies in the box. -/
theorem latticeSize_le_box {T κ U t δ' Cb K1 ρ : ℝ} {D : ℕ} (hT : 2 ≤ T) (hκ0 : 0 ≤ κ)
    (hκT : κ ≤ T ^ Cb) (hCb : 0 ≤ Cb) (hU : 1 ≤ U) (ht : 1 ≤ t) (htT : t ≤ T) (hδ' : δ' ≤ 1)
    (hρ : ρ = T ^ δ' * √(t / U)) (hK1 : K1 = 2 * Cb + 2 * d + 10) (hD : T ^ K1 ≤ D)
    {x₀ : Vec d} {y : Contact d n}
    (h : eLen (y.point - x₀) ≤ κ * √U * ((2 * d + 2) * κ * ρ)) :
    latticeSize (y.1 - fun i => ⌊x₀ i⌋) ≤ D := by
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hU0 : 0 < U := by linarith
  have ht0 : 0 < t := by linarith
  have h2' : κ * √U * ((2 * d + 2) * κ * ρ) ≤ T ^ (2 * Cb + 2 * d + 4) := by
    have h3' : √U * √(t / U) = √t := by
      rw [← Real.sqrt_mul hU0.le, mul_div_cancel₀ _ hU0.ne']
    have h4' : √t ≤ T := by
      refine le_trans ?_ htT
      rw [Real.sqrt_le_left ht0.le]
      exact le_self_pow₀ ht two_ne_zero
    have h5' : κ * √U * ((2 * d + 2) * κ * ρ) =
        ((2 * d + 2 : ℕ) : ℝ) * (κ * κ) * (T ^ δ' * √t) := by
      rw [hρ, ← h3']
      push_cast
      ring
    have h6' : T ^ δ' ≤ T :=
      (Real.rpow_le_rpow_of_exponent_le hT1 hδ').trans_eq (Real.rpow_one T)
    rw [h5']
    have h7' : ((2 * d + 2 : ℕ) : ℝ) * (κ * κ) * (T ^ δ' * √t) ≤
        T ^ ((2 * d + 2 : ℕ) : ℝ) * (T ^ Cb * T ^ Cb) * (T * T) :=
      mul_le_mul (mul_le_mul (natCast_le_rpow_self hT _)
        (mul_le_mul hκT hκT hκ0 (Real.rpow_nonneg hT0.le _))
        (mul_nonneg hκ0 hκ0) (Real.rpow_nonneg hT0.le _))
        (mul_le_mul h6' h4' (Real.sqrt_nonneg _) hT0.le)
        (mul_nonneg (Real.rpow_nonneg hT0.le _) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.rpow_nonneg hT0.le _)
          (mul_nonneg (Real.rpow_nonneg hT0.le _) (Real.rpow_nonneg hT0.le _)))
    refine h7'.trans (le_of_eq ?_)
    have h8' : T * T = T ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]
    rw [h8', ← Real.rpow_add hT0, ← Real.rpow_add hT0, ← Real.rpow_add hT0]
    congr 1
    push_cast
    ring
  have h9' : T ^ (2 * Cb + 2 * d + 4) + 2 ≤ T ^ K1 := by
    have h10' : (1 : ℝ) ≤ T ^ (2 * Cb + 2 * d + 4) := Real.one_le_rpow hT1 (by positivity)
    have h11' := eight_mul_rpow_le (a := 2 * Cb + 2 * d + 4) (b := K1) hT (by linarith)
    linarith
  refine Finset.sup_le fun i _ => ?_
  have h3 := abs_cell_sub_floor_le (x₀ := x₀) (x := y.point) (z := y.1) (r := 1 / 2)
    (B := T ^ (2 * Cb + 2 * d + 4)) (by rw [eLen_sub_comm]; exact h.trans h2')
    (fun i => abs_point_sub_cell y i) i
  have h4 : (((y.1 i - ⌊x₀ i⌋).natAbs : ℕ) : ℝ) ≤ D := by
    refine le_trans (h3.trans ?_) (h9'.trans hD)
    linarith
  change (y.1 i - ⌊x₀ i⌋).natAbs ≤ D
  exact_mod_cast h4

end HDHC.H5
