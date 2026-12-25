module

public import HDHC.Defs.Cube.Basic
public import HDHC.Defs.SanityLinear
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Averaging over the tiles of a paving

Step 5 of the proof of `StrictGain.Stmt`. The weights are replaced by their means on the cubes of
side `s` of a paving; the error in `ℓ¹` is at most `3^d s` times the sum of the differences.
-/

public section

open scoped ENNReal

namespace HDHC.StrictGain

variable {d : ℕ}

/-- The tile of side `s` that contains the cell `y`. -/
@[expose] def tile (s : ℕ) (y : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  cubeCells (fun i => (s : ℤ) * (y i / s)) s

theorem mem_tile {s : ℕ} (hs : 0 < s) (y z : Fin d → ℤ) :
    z ∈ tile s y ↔ ∀ i, z i / (s : ℤ) = y i / s := by
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  simp only [tile, cubeCells, Fintype.mem_piFinset, Finset.mem_Ico]
  refine forall_congr' fun i => ?_
  have h : ∀ q : ℤ, ((s : ℤ) * q ≤ z i ∧ z i < (s : ℤ) * q + s) ↔ z i / (s : ℤ) = q := by
    intro q
    have h1 := Int.le_ediv_iff_mul_le (a := q) (b := z i) hs'
    have h2 := Int.ediv_lt_iff_lt_mul (a := z i) (b := q + 1) hs'
    have h3 : z i / (s : ℤ) = q ↔ q ≤ z i / (s : ℤ) ∧ z i / (s : ℤ) < q + 1 := by omega
    rw [h3, h1, h2, add_mul, one_mul, mul_comm q]
  exact h _

theorem tile_comm {s : ℕ} (hs : 0 < s) (y z : Fin d → ℤ) : z ∈ tile s y ↔ y ∈ tile s z := by
  rw [mem_tile hs, mem_tile hs]
  exact forall_congr' fun i => eq_comm

theorem self_mem_tile {s : ℕ} (hs : 0 < s) (y : Fin d → ℤ) : y ∈ tile s y :=
  (mem_tile hs y y).2 fun _ => rfl

theorem card_cubeCells (z₀ : Fin d → ℤ) (s : ℕ) : (cubeCells z₀ s).card = s ^ d := by
  simp [cubeCells]

theorem card_tile (s : ℕ) (y : Fin d → ℤ) : (tile s y).card = s ^ d :=
  card_cubeCells _ _

/-- A sum against the tile means of the weights is the sum of the weights against the tile means. -/
theorem sum_tileMean_smul {s : ℕ} (hs : 0 < s) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (θ : (Fin d → ℤ) → ℝ) (S : Finset (Fin d → ℤ)) (hθ : ∀ z ∉ S, θ z = 0)
    (F : (Fin d → ℤ) → V) :
    ∑ z ∈ S.biUnion (tile s), (((s : ℝ) ^ d)⁻¹ * ∑ y ∈ tile s z, θ y) • F z =
      ∑ y ∈ S, θ y • (((s : ℝ) ^ d)⁻¹ • ∑ z ∈ tile s y, F z) := by
  have h1 : ∀ z, ∑ y ∈ tile s z, θ y = ∑ y ∈ S, if y ∈ tile s z then θ y else 0 := by
    intro z
    rw [Finset.sum_ite_mem, Finset.inter_comm]
    refine (Finset.sum_subset Finset.inter_subset_left fun y hy hy' => hθ y fun h => ?_).symm
    exact hy' (Finset.mem_inter.2 ⟨hy, h⟩)
  have h2 : ∀ y ∈ S, ∑ z ∈ tile s y, F z =
      ∑ z ∈ S.biUnion (tile s), if y ∈ tile s z then F z else 0 := by
    intro y hy
    simp only [← tile_comm hs y]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2]
    exact Finset.subset_biUnion_of_mem (tile s) hy
  calc ∑ z ∈ S.biUnion (tile s), (((s : ℝ) ^ d)⁻¹ * ∑ y ∈ tile s z, θ y) • F z
      = ∑ z ∈ S.biUnion (tile s), ∑ y ∈ S,
          θ y • ((s : ℝ) ^ d)⁻¹ • if y ∈ tile s z then F z else 0 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [h1, Finset.mul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs
        · rw [smul_smul, mul_comm]
        · simp
    _ = ∑ y ∈ S, θ y • (((s : ℝ) ^ d)⁻¹ • ∑ z ∈ tile s y, F z) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [h2 y hy, Finset.smul_sum, Finset.smul_sum]

/-! ## Translations -/

/-- `Σ_z |θ(z + h) - θ(z)|`. -/
@[expose] noncomputable def shiftDiff (θ : (Fin d → ℤ) → ℝ) (h : Fin d → ℤ) : ℝ :=
  ∑' z, |θ (z + h) - θ z|

theorem summable_shiftDiff {θ : (Fin d → ℤ) → ℝ} (hθ : θ.support.Finite) (h : Fin d → ℤ) :
    Summable fun z => |θ (z + h) - θ z| := by
  have h1 : Summable θ := summable_of_hasFiniteSupport hθ
  exact ((h1.comp_injective (Equiv.addRight h).injective).sub h1).abs

theorem shiftDiff_add_le {θ : (Fin d → ℤ) → ℝ} (hθ : θ.support.Finite) (h h' : Fin d → ℤ) :
    shiftDiff θ (h + h') ≤ shiftDiff θ h + shiftDiff θ h' := by
  have h1 : shiftDiff θ h = ∑' z, |θ (z + (h + h')) - θ (z + h')| := by
    rw [shiftDiff, ← (Equiv.addRight h').tsum_eq (fun z => |θ (z + h) - θ z|)]
    refine tsum_congr fun z => ?_
    simp only [Equiv.coe_addRight]
    rw [add_assoc, add_comm h' h]
  have h2 : Summable fun z => |θ (z + (h + h')) - θ (z + h')| := by
    refine ((summable_shiftDiff hθ h).comp_injective (Equiv.addRight h').injective).congr
      fun z => ?_
    simp only [Function.comp_apply, Equiv.coe_addRight]
    rw [add_assoc, add_comm h' h]
  rw [h1, shiftDiff, shiftDiff, ← h2.tsum_add (summable_shiftDiff hθ h')]
  refine (summable_shiftDiff hθ _).tsum_le_tsum (fun z => ?_)
    (h2.add (summable_shiftDiff hθ h'))
  exact abs_sub_le _ _ _

theorem shiftDiff_zero (θ : (Fin d → ℤ) → ℝ) : shiftDiff θ 0 = 0 := by
  simp [shiftDiff]

theorem shiftDiff_neg (θ : (Fin d → ℤ) → ℝ) (h : Fin d → ℤ) :
    shiftDiff θ (-h) = shiftDiff θ h := by
  rw [shiftDiff, shiftDiff, ← (Equiv.addRight h).tsum_eq (fun z => |θ (z + -h) - θ z|)]
  refine tsum_congr fun z => ?_
  simp only [Equiv.coe_addRight, add_neg_cancel_right]
  exact abs_sub_comm _ _

theorem shiftDiff_nsmul_le {θ : (Fin d → ℤ) → ℝ} (hθ : θ.support.Finite) (n : ℕ)
    (h : Fin d → ℤ) : shiftDiff θ (n • h) ≤ n * shiftDiff θ h := by
  induction n with
  | zero => simp [shiftDiff_zero]
  | succ n ih =>
    rw [succ_nsmul]
    refine (shiftDiff_add_le hθ _ _).trans ?_
    push_cast
    linarith

theorem shiftDiff_sum_le {θ : (Fin d → ℤ) → ℝ} (hθ : θ.support.Finite) {ι : Type*}
    (s : Finset ι) (f : ι → Fin d → ℤ) :
    shiftDiff θ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, shiftDiff θ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [shiftDiff_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (shiftDiff_add_le hθ _ _).trans (add_le_add le_rfl ih)

/-- A translation by at most `s` in every coordinate costs at most `s` times the differences. -/
theorem shiftDiff_le {θ : (Fin d → ℤ) → ℝ} (hθ : θ.support.Finite) {s : ℕ} (h : Fin d → ℤ)
    (hh : ∀ i, (h i).natAbs ≤ s) :
    shiftDiff θ h ≤ s * ∑ i, shiftDiff θ (Pi.single i 1) := by
  have h1 : ∀ i, shiftDiff θ (Pi.single i (h i)) ≤ s * shiftDiff θ (Pi.single i 1) := by
    intro i
    have h2 : shiftDiff θ (Pi.single i (h i)) =
        shiftDiff θ ((h i).natAbs • Pi.single i 1) := by
      have h3 : (h i).natAbs • (Pi.single i 1 : Fin d → ℤ) = Pi.single i ((h i).natAbs : ℤ) := by
        rw [← Pi.single_smul, nsmul_eq_mul, mul_one]
      rw [h3]
      rcases Int.natAbs_eq (h i) with h4 | h4
      · rw [← h4]
      · conv_lhs => rw [h4]
        rw [Pi.single_neg, shiftDiff_neg]
    rw [h2]
    refine (shiftDiff_nsmul_le hθ _ _).trans (mul_le_mul_of_nonneg_right ?_
      (tsum_nonneg fun _ => abs_nonneg _))
    exact_mod_cast hh i
  have h5 := shiftDiff_sum_le hθ Finset.univ fun i => Pi.single i (h i)
  rw [Finset.univ_sum_single h] at h5
  refine h5.trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h1 i

/-- The error of the tile means in `ℓ¹`. -/
theorem sum_abs_sub_tileMean_le {s : ℕ} (hs : 0 < s) {θ : (Fin d → ℤ) → ℝ}
    (hθ : θ.support.Finite) (S : Finset (Fin d → ℤ)) {D : ℝ}
    (hD : ∑ i, shiftDiff θ (Pi.single i 1) ≤ D) :
    ∑ z ∈ S, |θ z - ((s : ℝ) ^ d)⁻¹ * ∑ y ∈ tile s z, θ y| ≤ 3 ^ d * s * D := by
  have hD0 : 0 ≤ D :=
    le_trans (Finset.sum_nonneg fun i _ => tsum_nonneg fun _ => abs_nonneg _) hD
  set H : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(s : ℤ)) s with hH
  have hsd : (0 : ℝ) < (s : ℝ) ^ d := by positivity
  have h1 : ∀ z, |θ z - ((s : ℝ) ^ d)⁻¹ * ∑ y ∈ tile s z, θ y| ≤
      ((s : ℝ) ^ d)⁻¹ * ∑ h ∈ H, |θ (z + h) - θ z| := by
    intro z
    have h2 : θ z - ((s : ℝ) ^ d)⁻¹ * ∑ y ∈ tile s z, θ y =
        ((s : ℝ) ^ d)⁻¹ * ∑ y ∈ tile s z, (θ z - θ y) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_tile, nsmul_eq_mul, mul_sub,
        Nat.cast_pow, inv_mul_cancel_left₀ hsd.ne']
    rw [h2, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    have h3 : tile s z ⊆ H.image (z + ·) := by
      intro y hy
      refine Finset.mem_image.2 ⟨y - z, ?_, by abel⟩
      rw [hH, Fintype.mem_piFinset]
      intro i
      have h4 := (Fintype.mem_piFinset.1 hy) i
      have h5 := (Fintype.mem_piFinset.1 (self_mem_tile hs z)) i
      rw [Finset.mem_Ico] at h4 h5
      rw [Finset.mem_Icc, Pi.sub_apply]
      omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg h3 fun _ _ _ => abs_nonneg _).trans_eq ?_
    rw [Finset.sum_image fun a _ b _ h => add_left_cancel h]
    exact Finset.sum_congr rfl fun h _ => abs_sub_comm _ _
  have h6 : ∀ h ∈ H, ∑ z ∈ S, |θ (z + h) - θ z| ≤ s * D := by
    intro h hh
    refine ((summable_shiftDiff hθ h).sum_le_tsum S fun _ _ => abs_nonneg _).trans ?_
    refine (shiftDiff_le hθ (s := s) h fun i => ?_).trans
      (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg s))
    have h7 := Fintype.mem_piFinset.1 hh i
    rw [Finset.mem_Icc] at h7
    omega
  have hcard : (H.card : ℝ) ≤ (3 * s) ^ d := by
    have h8 : H.card = (2 * s + 1) ^ d := by
      rw [hH, Fintype.card_piFinset]
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      omega
    rw [h8]
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  calc ∑ z ∈ S, |θ z - ((s : ℝ) ^ d)⁻¹ * ∑ y ∈ tile s z, θ y|
      ≤ ∑ z ∈ S, ((s : ℝ) ^ d)⁻¹ * ∑ h ∈ H, |θ (z + h) - θ z| :=
        Finset.sum_le_sum fun z _ => h1 z
    _ = ((s : ℝ) ^ d)⁻¹ * ∑ h ∈ H, ∑ z ∈ S, |θ (z + h) - θ z| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ((s : ℝ) ^ d)⁻¹ * ((3 * s) ^ d * (s * D)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Finset.sum_le_sum h6).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (Nat.cast_nonneg s) hD0)
    _ = 3 ^ d * s * D := by
        rw [mul_pow]
        field_simp

/-! ## Cauchy-Schwarz for a weighted sum of vectors -/

theorem vecNormSq_sum_smul_le {ι : Type*} (s : Finset ι) (α : ι → ℝ) (F : ι → Vec d) :
    vecNormSq (∑ z ∈ s, α z • F z) ≤
      (∑ z ∈ s, |α z|) * ∑ z ∈ s, |α z| * vecNormSq (F z) := by
  have h : ∀ i, (∑ z ∈ s, α z • F z) i ^ 2 ≤
      (∑ z ∈ s, |α z|) * ∑ z ∈ s, |α z| * F z i ^ 2 := by
    intro i
    rw [Finset.sum_apply]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => abs_nonneg _)
      (fun _ _ => by positivity) fun z _ => le_of_eq ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← sq_abs (α z)]
    ring
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  simp only [sq] at h1
  refine h1.trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
  rw [← Finset.mul_sum]
  rfl

end HDHC.StrictGain
