module

public import HDHC.Proofs.Walk.AreaOscillation.Faces
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Interval.Finset.Defs

/-!
# The area norm on a cube with a zero face

Helper for (5.7)-ext (Lemma (5.7)-ext, the rows of cells): if a voltage vanishes on one exterior
face of a cube of `s^d` cells, then its area norm on the cube is at most `(2 + 20 d s²)` times the
sum over the cells of the area norm of its oscillation.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace WalkW5

variable {d n : ℕ}

theorem areaNormSq_le_oscillation (f : Terminal d n → ℝ) (b : ℝ) :
    areaNormSq f ≤ 2 * areaNormSq (fun a => f a - b) + 4 * d * b ^ 2 := by
  have h : areaNormSq f ≤ ∑ a : Terminal d n,
      (2 * (contactArea d n * ‖f a - b‖ ^ 2) + contactArea d n * (2 * b ^ 2)) := by
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [Real.norm_eq_abs, sq_abs]
    have h1 : f a ^ 2 ≤ 2 * (f a - b) ^ 2 + 2 * b ^ 2 := by
      nlinarith [sq_nonneg (f a - 2 * b)]
    have h2 := mul_le_mul_of_nonneg_left h1 (contactArea_pos d n).le
    linear_combination h2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_contactArea] at h
  refine h.trans (le_of_eq ?_)
  change 2 * areaNormSq (fun a => f a - b) + 2 * ↑d * (2 * b ^ 2) = _
  ring

/-- The cube of the `s^d` cells `lo + {0, …, s-1}^d`, row by row in the direction `i₀`: if the mean
on the first face of each row is zero, the area means are controlled by the oscillations. -/
theorem sum_areaNormSq_le_of_face_zero (i₀ : Fin d) (lo : Fin d → ℤ) (s : ℕ) (v : Contact d n → ℝ)
    (h0 : ∀ z ∈ Finset.Icc lo (fun i => lo i + s - 1), z i₀ = lo i₀ →
      ∀ t : FaceIdx d n i₀, v (glue z ⟨i₀, false, t⟩) = 0) :
    ∑ z ∈ Finset.Icc lo (fun i => lo i + s - 1), areaNormSq (cellVolt v z) ≤
      (2 + 20 * d * (s : ℝ) ^ 2) * ∑ z ∈ Finset.Icc lo (fun i => lo i + s - 1),
        areaNormSq (fun a => cellVolt v z a - areaMean (cellVolt v z)) := by
  set Q := Finset.Icc lo (fun i => lo i + (s : ℤ) - 1) with hQ
  set μ : (Fin d → ℤ) → ℝ := fun z => areaMean (cellVolt v z) with hμ
  set δ : (Fin d → ℤ) → ℝ := fun z => areaNormSq (fun a => cellVolt v z a - μ z) with hδ
  have hδ0 : ∀ z, 0 ≤ δ z := fun z => areaNormSq_nonneg _
  set r : (Fin d → ℤ) → ℕ → Fin d → ℤ := fun z j => Function.update z i₀ (lo i₀ + j) with hr
  have hmem : ∀ w : Fin d → ℤ, w ∈ Q ↔ ∀ i, lo i ≤ w i ∧ w i ≤ lo i + s - 1 := fun w => by
    rw [hQ, Finset.mem_Icc]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  have hrQ : ∀ z ∈ Q, ∀ j < s, r z j ∈ Q := by
    intro z hz j hj
    rw [hmem] at hz ⊢
    intro i
    rcases eq_or_ne i i₀ with rfl | hi
    · simp only [hr, Function.update_self]
      omega
    · simp only [hr, Function.update_of_ne hi]
      exact hz i
  have hrsucc : ∀ z j, r z (j + 1) = r z j + Pi.single i₀ 1 := by
    intro z j
    funext i
    rcases eq_or_ne i i₀ with rfl | hi
    · simp only [hr, Function.update_self, Pi.add_apply, Pi.single_eq_same]
      push_cast
      ring
    · simp [hr, hi]
  set R : (Fin d → ℤ) → ℝ := fun z => ∑ j ∈ Finset.range s, δ (r z j) with hR
  have hR0 : ∀ z, 0 ≤ R z := fun z => Finset.sum_nonneg fun j _ => hδ0 _
  have hcell : ∀ z ∈ Q, μ z ^ 2 ≤ 5 * s * R z := by
    intro z hz
    have hz' := (hmem z).1 hz i₀
    obtain ⟨t, ht⟩ : ∃ t : ℕ, z i₀ = lo i₀ + t := ⟨(z i₀ - lo i₀).toNat, by omega⟩
    have hts : t < s := by omega
    have hrz : r z t = z := by
      rw [hr]
      simp only [← ht, Function.update_eq_self]
    set m : ℕ → ℝ := fun j => μ (r z j) with hm
    set e : ℕ → ℝ := fun j => if j = 0 then √(δ (r z 0)) else |m j - m (j - 1)| with he
    have hbase : |m 0| ≤ √(δ (r z 0)) := by
      refine Real.abs_le_sqrt ?_
      have h1 := sq_faceMean_sub_le i₀ false (cellVolt v (r z 0)) (m 0)
      have h2 : ∑ t : FaceIdx d n i₀, contactArea d n * cellVolt v (r z 0) ⟨i₀, false, t⟩ = 0 := by
        refine Finset.sum_eq_zero fun t' _ => ?_
        rw [cellVolt, h0 (r z 0) (hrQ z hz 0 (by omega)) (by simp [hr]) t', mul_zero]
      rw [h2, zero_sub, neg_sq] at h1
      exact h1
    have htel : |m t| ≤ ∑ j ∈ Finset.range (t + 1), e j := by
      have h1 : ∑ j ∈ Finset.range t, (m (j + 1) - m j) = m t - m 0 := Finset.sum_range_sub m t
      have h2 : m t = m 0 + ∑ j ∈ Finset.range t, (m (j + 1) - m j) := by rw [h1]; ring
      rw [Finset.sum_range_succ', h2]
      refine (abs_add_le _ _).trans ?_
      rw [add_comm (∑ j ∈ Finset.range t, e (j + 1))]
      refine add_le_add (by simpa [he] using hbase) ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => le_of_eq ?_))
      simp [he]
    have hsq : ∑ j ∈ Finset.range (t + 1), e j ^ 2 ≤ 5 * R z := by
      rw [Finset.sum_range_succ']
      have h1 : ∀ j ∈ Finset.range t,
          e (j + 1) ^ 2 ≤ 2 * δ (r z j) + 2 * δ (r z (j + 1)) := by
        intro j _
        have h2 := sq_areaMean_sub_neighbor_le v (r z j) i₀ (m j) (m (j + 1))
        rw [← hrsucc] at h2
        have h3 : e (j + 1) ^ 2 = (m j - m (j + 1)) ^ 2 := by
          simp only [he, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
            Nat.add_sub_cancel, sq_abs]
          ring
        rw [h3]
        exact h2
      have h4 : e 0 ^ 2 = δ (r z 0) := by simp [he, Real.sq_sqrt (hδ0 _)]
      have h5 : ∑ j ∈ Finset.range t, δ (r z j) ≤ R z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hts.le)
          fun j _ _ => hδ0 _
      have h6 : ∑ j ∈ Finset.range t, δ (r z (j + 1)) + δ (r z 0) ≤ R z := by
        rw [← Finset.sum_range_succ' (fun j => δ (r z j))]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hts)
          fun j _ _ => hδ0 _
      have h7 := Finset.sum_le_sum h1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h7
      have h8 := hδ0 (r z 0)
      have h9 := hR0 z
      linarith
    have h1 := pow_le_pow_left₀ (abs_nonneg _) htel 2
    rw [sq_abs, hm] at h1
    simp only [hrz] at h1
    refine h1.trans (sq_sum_le_card_mul_sum_sq.trans ?_)
    rw [Finset.card_range]
    have h2 : ((t + 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast hts
    refine (mul_le_mul h2 hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
  -- each cell is in `s` of the rows
  have hrows : ∑ z ∈ Q, R z = s * ∑ z ∈ Q, δ z := by
    set f : (Fin d → ℤ) × ℕ → (Fin d → ℤ) × ℕ := fun p => (r p.1 p.2, (p.1 i₀ - lo i₀).toNat)
      with hf
    have hfmem : ∀ p ∈ Q ×ˢ Finset.range s, f p ∈ Q ×ˢ Finset.range s := by
      intro p hp
      rw [Finset.mem_product, Finset.mem_range] at hp ⊢
      have := (hmem p.1).1 hp.1 i₀
      exact ⟨hrQ _ hp.1 _ hp.2, by change (p.1 i₀ - lo i₀).toNat < s; omega⟩
    have hff : ∀ p ∈ Q ×ˢ Finset.range s, f (f p) = p := by
      intro p hp
      rw [Finset.mem_product, Finset.mem_range] at hp
      have h1 := (hmem p.1).1 hp.1 i₀
      obtain ⟨z, j⟩ := p
      simp only at h1 hp
      refine Prod.ext ?_ ?_
      · change Function.update (Function.update z i₀ (lo i₀ + j)) i₀
          (lo i₀ + ((z i₀ - lo i₀).toNat : ℤ)) = z
        rw [Function.update_idem, show lo i₀ + ((z i₀ - lo i₀).toNat : ℤ) = z i₀ by omega,
          Function.update_eq_self]
      · change (Function.update z i₀ (lo i₀ + (j : ℤ)) i₀ - lo i₀).toNat = j
        rw [Function.update_self]
        omega
    have h1 : ∑ p ∈ Q ×ˢ Finset.range s, δ (f p).1 = ∑ p ∈ Q ×ˢ Finset.range s, δ p.1 :=
      Finset.sum_nbij' f f hfmem hfmem hff hff fun p _ => rfl
    rw [Finset.sum_product, Finset.sum_product] at h1
    refine h1.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by simp
  have h1 : ∀ z ∈ Q, areaNormSq (cellVolt v z) ≤ 2 * δ z + 4 * d * (5 * s * R z) := by
    intro z hz
    refine (areaNormSq_le_oscillation _ (μ z)).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left (hcell z hz) (by positivity)
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hrows]
  ring

end WalkW5

end HDHC
