module

public import HDHC.Proofs.Compact.SmoothedGradient.Geometry
public import HDHC.Proofs.Compact.StationaryOscillation.Sample

/-!
# The regions of the stationary average

Helper for `StationaryOscillation.Stmt`: the region about a point, the translates it contains, and
the cells that its enlargement meets.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK10

open CompactK2

variable {d : ℕ}

theorem card_box_eq (k : ℕ) (z : Fin d → ℤ) : (latticeBox k z).card = (2 * k + 1) ^ d := by
  rw [latticeBox, Pi.card_Icc]
  refine (Finset.prod_congr rfl (g := fun _ => 2 * k + 1) fun i _ => ?_).trans (by simp)
  rw [Int.card_Icc]
  omega

theorem eLen_le_sqrt_mul {v : Vec d} {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, |v i| ≤ a) :
    eLen v ≤ √d * a := by
  rw [eLen_le_iff (mul_nonneg (Real.sqrt_nonneg _) ha), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg d)]
  have h2 : ∀ i, v i * v i ≤ a ^ 2 := by
    intro i
    have h3 := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    rwa [sq_abs, sq (v i)] at h3
  change ∑ i, v i * v i ≤ (d : ℝ) * a ^ 2
  refine (Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem mem_ball_iff {σ : ℝ} (hσ : 0 < σ) (a x : Vec d) :
    x ∈ ellipsoid a (σ • (1 : Mat d)) ↔ eLen (x - a) < σ := by
  have h1 : (1 : Mat d).det ≠ 0 := by rw [det_one]; exact one_ne_zero
  rw [mem_ellipsoid_smul_iff h1 hσ, inv_one, one_mulVec]

theorem isOpen_ball {σ : ℝ} (hσ : 0 < σ) (a : Vec d) :
    IsOpen (ellipsoid a (σ • (1 : Mat d))) := by
  have h : ellipsoid a (σ • (1 : Mat d)) = {x | vecNormSq (x - a) < σ ^ 2} := by
    ext x
    rw [mem_ball_iff hσ, eLen_lt_iff hσ.le]
    rfl
  rw [h]
  refine isOpen_lt ?_ continuous_const
  change Continuous fun x : Vec d => ∑ i, (x - a) i * (x - a) i
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_id.sub continuous_const)).mul
      ((continuous_apply i).comp (continuous_id.sub continuous_const))

/-- A translate by a lattice vector of the box of radius `R` lies in the region. -/
theorem shift_mem_ball {R : ℕ} {k : Fin d → ℤ} (hk : k ∈ latticeBox R (0 : Fin d → ℤ))
    (y : Vec d) : intVec k + y ∈ ellipsoid y ((√d * R + 1) • (1 : Mat d)) := by
  have hσ : (0 : ℝ) < √d * R + 1 := by positivity
  rw [mem_ball_iff hσ, add_sub_cancel_right]
  have h1 := Finset.mem_Icc.1 hk
  have h2 : ∀ i, |intVec k i| ≤ (R : ℝ) := by
    intro i
    have h3 := h1.1 i
    have h4 := h1.2 i
    simp only [Pi.zero_apply, zero_sub, zero_add] at h3 h4
    have h5 : |k i| ≤ (R : ℤ) := abs_le.2 ⟨h3, h4⟩
    change |(k i : ℝ)| ≤ (R : ℝ)
    exact_mod_cast h5
  exact lt_of_le_of_lt (eLen_le_sqrt_mul (Nat.cast_nonneg R) h2) (lt_add_one _)

theorem ball_subset {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {y : Vec d} (h : eLen y + σ ≤ τ) :
    ellipsoid y (σ • (1 : Mat d)) ⊆ ellipsoid 0 (τ • (1 : Mat d)) := by
  intro x hx
  rw [mem_ball_iff hσ] at hx
  rw [mem_ball_iff hτ, sub_zero]
  have h1 := eLen_add_le (x - y) y
  rw [sub_add_cancel] at h1
  linarith

/-- The cells that meet the enlargement of the region lie in a box about the cell of `y`. -/
theorem cellsMeeting_ball_subset {L : Mat d} {σ q Λ : ℝ} (hσ : 0 < σ) (hq : 0 < q)
    (hL : ∀ w : Vec d, eLen (L *ᵥ w) ≤ Λ * eLen w) (hΛ : 0 ≤ Λ) {y : Vec d} {mm : ℕ}
    (hmm : σ + q * Λ + 2 ≤ mm) :
    cellsMeeting (enlarge (ellipsoid y (σ • (1 : Mat d))) (q • L)) ⊆
      ↑(latticeBox mm (cellIndex y)) := by
  rintro u ⟨p, hp, a, ha, w, hw, h⟩
  rw [mem_ball_iff hσ] at ha
  have hw1 : eLen w < 1 := by
    rw [eLen_lt_iff zero_le_one, one_pow]
    exact hw
  have h1 : eLen (intVec u + p - a) ≤ q * Λ := by
    rw [h, add_sub_cancel_left, smul_mulVec, eLen_smul, abs_of_pos hq]
    exact mul_le_mul_of_nonneg_left ((hL w).trans (mul_le_of_le_one_right hΛ hw1.le)) hq.le
  have h2 : eLen (intVec u + p - y) ≤ q * Λ + σ := by
    have h3 := eLen_add_le (intVec u + p - a) (a - y)
    rw [sub_add_sub_cancel] at h3
    linarith
  have h4 : ∀ i, |intVec u i - y i| ≤ q * Λ + σ + 1 := by
    intro i
    have h5 := (abs_apply_le_eLen _ i).trans h2
    have h6 := hp i
    rw [Pi.sub_apply, Pi.add_apply] at h5
    have h7 := abs_le.1 h5
    have h8 := abs_le.1 h6
    rw [abs_le]
    constructor <;> linarith only [h7.1, h7.2, h8.1, h8.2]
  have h9 := cellIndex_mem_latticeBox (y' := intVec u) h4 (J := mm) (by linarith only [hmm])
  rwa [cellIndex_intVec] at h9

/-- The cells of a box of radius `mm + 1` are few compared with the translates. -/
theorem card_ratio_le {mm R : ℕ} {a : ℕ} (ha : 3 ≤ a) (h : mm ≤ a * R)
    (c : Fin d → ℤ) :
    (latticeBox (mm + 1) c).card ≤ a ^ d * (latticeBox R (0 : Fin d → ℤ)).card := by
  rw [card_box_eq, card_box_eq, ← mul_pow]
  refine Nat.pow_le_pow_left ?_ d
  have h1 : a * (2 * R + 1) = 2 * (a * R) + a := by ring
  omega

end HDHC.CompactK10
