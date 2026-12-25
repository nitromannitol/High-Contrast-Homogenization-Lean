module

public import HDHC.Defs.Network.Facts
public import HDHC.Defs.Walk.Space

/-!
# The faces of a cell

Helper for the estimates on cells and plates: a face has area one, sums over the terminals of a cell
are sums over its faces, and two neighboring cells share a face.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace WalkW5

variable {d n : ℕ}

/-- The squares of one face of the direction `i`. -/
abbrev FaceIdx (d n : ℕ) (i : Fin d) := {j : Fin d // j ≠ i} → Fin (3 ^ n)

/-- A face of a unit cell has area one. -/
theorem sum_faceArea (i : Fin d) : ∑ _s : FaceIdx d n i, contactArea d n = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, contactArea, mesh]
  simp only [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_unique]
  push_cast
  rw [inv_pow, mul_inv_cancel₀]
  positivity

/-- A sum over the terminals of a cell is the sum over the directions and the two faces. -/
theorem sum_terminal {M : Type*} [AddCommMonoid M] (f : Terminal d n → M) :
    ∑ a, f a = ∑ i : Fin d, ∑ b : Bool, ∑ s : FaceIdx d n i, f ⟨i, b, s⟩ := by
  rw [← (Terminal.equivSigma d n).symm.sum_comp f, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_prod_type]; rfl

/-- The sum over one face is at most the sum over all terminals of the cell. -/
theorem sum_face_le (i : Fin d) (b : Bool) {f : Terminal d n → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ s : FaceIdx d n i, f ⟨i, b, s⟩ ≤ ∑ a, f a := by
  rw [sum_terminal f]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun i => ∑ b : Bool, ∑ s : FaceIdx d n i, f ⟨i, b, s⟩)
    (fun j _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf _)
    (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun b : Bool => ∑ s : FaceIdx d n i, f ⟨i, b, s⟩)
    (fun _ _ => Finset.sum_nonneg fun _ _ => hf _) (Finset.mem_univ b)

/-- A terminal of the positive face of `z` is a terminal of the negative face of the neighbor. -/
theorem glue_neighbor (z : Fin d → ℤ) (i : Fin d) (s : FaceIdx d n i) :
    glue (z + Pi.single i 1) ⟨i, false, s⟩ = glue z ⟨i, true, s⟩ := by
  simp [glue]

/-- The mean of a function over one face differs from `b` by at most the area norm of the
difference. -/
theorem sq_faceMean_sub_le (i : Fin d) (p : Bool) (f : Terminal d n → ℝ) (b : ℝ) :
    (∑ s : FaceIdx d n i, contactArea d n * f ⟨i, p, s⟩ - b) ^ 2 ≤
      areaNormSq (fun a => f a - b) := by
  have hω := contactArea_pos d n
  have h1 : ∑ s : FaceIdx d n i, contactArea d n * f ⟨i, p, s⟩ - b =
      ∑ s : FaceIdx d n i, contactArea d n * (f ⟨i, p, s⟩ - b) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_faceArea, one_mul]
  have h2 : (∑ s : FaceIdx d n i, contactArea d n * (f ⟨i, p, s⟩ - b)) ^ 2 ≤
      (∑ _s : FaceIdx d n i, contactArea d n) *
        ∑ s : FaceIdx d n i, contactArea d n * (f ⟨i, p, s⟩ - b) ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => hω.le)
      (fun _ _ => mul_nonneg hω.le (sq_nonneg _)) fun _ _ => le_of_eq (by ring)
  rw [sum_faceArea, one_mul] at h2
  rw [h1]
  refine h2.trans ?_
  simp only [areaNormSq, Real.norm_eq_abs, sq_abs]
  exact sum_face_le i p (f := fun a => contactArea d n * (f a - b) ^ 2)
    fun _ => mul_nonneg hω.le (sq_nonneg _)

/-- The area means of two neighboring cells. -/
theorem sq_areaMean_sub_neighbor_le (v : Contact d n → ℝ) (z : Fin d → ℤ) (i : Fin d) (b b' : ℝ) :
    (b - b') ^ 2 ≤ 2 * areaNormSq (fun a => cellVolt v z a - b) +
      2 * areaNormSq (fun a => cellVolt v (z + Pi.single i 1) a - b') := by
  have h1 := sq_faceMean_sub_le i true (cellVolt v z) b
  have h2 := sq_faceMean_sub_le i false (cellVolt v (z + Pi.single i 1)) b'
  have h3 : ∑ s : FaceIdx d n i, contactArea d n * cellVolt v (z + Pi.single i 1) ⟨i, false, s⟩ =
      ∑ s : FaceIdx d n i, contactArea d n * cellVolt v z ⟨i, true, s⟩ :=
    Finset.sum_congr rfl fun s _ => by rw [cellVolt, cellVolt, glue_neighbor]
  rw [h3] at h2
  set μ := ∑ s : FaceIdx d n i, contactArea d n * cellVolt v z ⟨i, true, s⟩
  nlinarith [sq_nonneg ((μ - b) + (μ - b'))]

end WalkW5

end HDHC
