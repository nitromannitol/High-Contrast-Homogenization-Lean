module

public import HDHC.Defs.Walk.Environment
public import HDHC.Defs.Network.Facts

/-!
# The two cells of a terminal

Helpers of packet W7: a contact of a positive face is the terminal of exactly two cells, so
`glueSum` has two terms; the sum over the terminals of one cell splits into the positive and the
negative faces; a rate of a network is at most the diagonal entry.
-/

public section

open Matrix

namespace HDHC.WalkW7

variable {d n : ℕ}

theorem glue_positive (z : Fin d → ℤ) (s : FacePlace d n) :
    glue z ⟨s.1, true, s.2⟩ = (z, s) := rfl

theorem glue_negative (z : Fin d → ℤ) (s : FacePlace d n) :
    glue z ⟨s.1, false, s.2⟩ = (z - Pi.single s.1 1, s) := rfl

theorem shiftContact_glue (a z : Fin d → ℤ) (c : Terminal d n) :
    shiftContact a (glue z c) = glue (z + a) c := by
  obtain ⟨i, p, t⟩ := c
  cases p
  · exact Prod.ext (by simp [shiftContact, glue, sub_add_eq_add_sub]) rfl
  · rfl

theorem glue_eq_iff (z w : Fin d → ℤ) (a : Terminal d n) (s : FacePlace d n) :
    glue z a = (w, s) ↔
      (a = ⟨s.1, true, s.2⟩ ∧ z = w) ∨ (a = ⟨s.1, false, s.2⟩ ∧ z = w + Pi.single s.1 1) := by
  obtain ⟨j, p, t⟩ := a
  obtain ⟨i, t'⟩ := s
  constructor
  · intro h
    have h2 := congrArg Prod.snd h
    have h1 := congrArg Prod.fst h
    cases p
    · obtain ⟨rfl, ht⟩ := Sigma.mk.inj_iff.1 h2
      obtain rfl := eq_of_heq ht
      exact .inr ⟨rfl, by simp [← show z - Pi.single j 1 = w from h1]⟩
    · obtain ⟨rfl, ht⟩ := Sigma.mk.inj_iff.1 h2
      obtain rfl := eq_of_heq ht
      exact .inl ⟨rfl, h1⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩) <;> cases h
    · rfl
    · exact Prod.ext (by simp [glue]) rfl

/-- `Σ_{C ∋ x} f_C(x)` has the two terms of the cells that contain `x`. -/
theorem glueSum_eq_add (f : (Fin d → ℤ) → Terminal d n → ℝ) (w : Fin d → ℤ) (s : FacePlace d n) :
    glueSum f (w, s) = f w ⟨s.1, true, s.2⟩ + f (w + Pi.single s.1 1) ⟨s.1, false, s.2⟩ := by
  classical
  have hne : w ≠ w + Pi.single s.1 1 := fun h => by
    have := congrFun h s.1
    simp at this
  have h1 : ∀ z, (∑ a, if glue z a = (w, s) then f z a else 0) =
      (if z = w then f w ⟨s.1, true, s.2⟩ else 0) +
        if z = w + Pi.single s.1 1 then f (w + Pi.single s.1 1) ⟨s.1, false, s.2⟩ else 0 := by
    intro z
    by_cases hz : z = w
    · subst hz
      rw [Finset.sum_eq_single (⟨s.1, true, s.2⟩ : Terminal d n)]
      · simp [glue_positive, hne]
      · intro a _ ha
        refine ite_eq_right fun h => ?_
        rcases (glue_eq_iff _ _ _ _).1 h with ⟨h, -⟩ | ⟨-, h⟩
        exacts [ha h, hne h]
      · simp
    by_cases hz' : z = w + Pi.single s.1 1
    · subst hz'
      rw [Finset.sum_eq_single (⟨s.1, false, s.2⟩ : Terminal d n)]
      · have : glue (w + Pi.single s.1 1) (⟨s.1, false, s.2⟩ : Terminal d n) = (w, s) :=
          (glue_eq_iff _ _ _ _).2 (.inr ⟨rfl, rfl⟩)
        simp [this, hne.symm]
      · intro a _ ha
        refine ite_eq_right fun h => ?_
        rcases (glue_eq_iff _ _ _ _).1 h with ⟨-, h⟩ | ⟨h, -⟩
        exacts [hne h.symm, ha h]
      · simp
    · rw [ite_eq_right hz, ite_eq_right hz', add_zero]
      refine Finset.sum_eq_zero fun a _ => ite_eq_right fun h => ?_
      rcases (glue_eq_iff _ _ _ _).1 h with ⟨-, h⟩ | ⟨-, h⟩
      exacts [hz h, hz' h]
  rw [glueSum, tsum_congr h1, Summable.tsum_add, tsum_ite_eq, tsum_ite_eq]
  · exact (hasSum_ite_eq _ _).summable
  · exact (hasSum_ite_eq _ _).summable

/-- The terminals of a cell are the positive and the negative faces. -/
theorem sum_terminal (F : Terminal d n → ℝ) :
    ∑ a, F a = ∑ s : FacePlace d n, (F ⟨s.1, true, s.2⟩ + F ⟨s.1, false, s.2⟩) := by
  let e : FacePlace d n × Bool ≃ Terminal d n :=
    { toFun := fun p => ⟨p.1.1, p.2, p.1.2⟩
      invFun := fun a => (⟨a.dir, a.idx⟩, a.positive)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.sum_comp F, Fintype.sum_prod_type]
  simp [e]

/-- A rate of a network is at most the diagonal entry of its row. -/
theorem abs_entry_le_of_diag_le {A : CellMap d n} (hA : IsNetwork A) {B : ℝ} (hB : ∀ a, A a a ≤ B)
    (a b : Terminal d n) : |A a b| ≤ B := by
  classical
  have h1 : A a a + ∑ c ∈ Finset.univ.erase a, A a c = 0 := by
    rw [Finset.add_sum_erase _ (A a) (Finset.mem_univ a), hA.row_sum]
  have h2 : ∀ c ∈ Finset.univ.erase a, 0 ≤ -A a c := fun c hc =>
    neg_nonneg.2 (hA.offDiag_nonpos a c (Finset.ne_of_mem_erase hc).symm)
  have h3 : A a a = ∑ c ∈ Finset.univ.erase a, -A a c := by
    rw [Finset.sum_neg_distrib]; linarith
  by_cases hab : a = b
  · subst hab
    rw [abs_of_nonneg (h3 ▸ Finset.sum_nonneg h2)]
    exact hB a
  · have hb : b ∈ Finset.univ.erase a := by simp [Ne.symm hab]
    rw [abs_of_nonpos (hA.offDiag_nonpos a b hab)]
    exact ((Finset.single_le_sum h2 hb).trans h3.ge).trans (hB a)

end HDHC.WalkW7
