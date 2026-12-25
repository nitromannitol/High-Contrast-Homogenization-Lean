module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Farkas' lemma for finitely many generators

Helper for `CyclicPotential.Stmt`: a vector of a real vector space is in the cone of finitely many
generators, or a linear form separates it from them. The proof is by induction on the number of
generators; no topology is used.
-/

public section

namespace HDHC.N1

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem farkas_fin : ∀ (n : ℕ) (a : Fin n → V) (x : V),
    (∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • a i) ∨
    ∃ f : V →ₗ[ℝ] ℝ, (∀ i, 0 ≤ f (a i)) ∧ f x < 0 := by
  intro n
  induction n with
  | zero =>
    intro a x
    by_cases hx : x = 0
    · exact Or.inl ⟨0, by simp, by simp [hx]⟩
    · right
      have : ¬ ∀ f : Module.Dual ℝ V, f x = 0 := fun h =>
        hx ((Module.forall_dual_apply_eq_zero_iff ℝ x).1 h)
      obtain ⟨f, hf⟩ := not_forall.1 this
      rcases lt_or_gt_of_ne hf with h | h
      · exact ⟨f, fun i => i.elim0, h⟩
      · exact ⟨-f, fun i => i.elim0, by simpa using h⟩
  | succ n ih =>
    intro a x
    rcases ih (fun i => a i.castSucc) x with ⟨c, hc, h⟩ | ⟨f, hf, hfx⟩
    · refine Or.inl ⟨Fin.snoc c 0, fun i => ?_, by simp [Fin.sum_univ_castSucc, ← h]⟩
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hc]
    obtain ⟨e, he⟩ : ∃ e, e = a (Fin.last n) := ⟨_, rfl⟩
    by_cases hl : 0 ≤ f e
    · exact Or.inr ⟨f, fun i => Fin.lastCases (he ▸ hl) hf i, hfx⟩
    rw [not_le] at hl
    obtain ⟨p, hp⟩ : ∃ p : V →ₗ[ℝ] V, ∀ v, p v = v - (f v * (f e)⁻¹) • e :=
      ⟨LinearMap.id - (LinearMap.toSpanSingleton ℝ V ((f e)⁻¹ • e)).comp f,
        fun v => by simp [smul_smul]⟩
    rcases ih (fun i => p (a i.castSucc)) (p x) with ⟨c, hc, h⟩ | ⟨g, hg, hgx⟩
    · left
      refine ⟨Fin.snoc c (f x * (f e)⁻¹ - ∑ i, c i * (f (a i.castSucc) * (f e)⁻¹)),
        fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
          have h1 : 0 ≤ f x * (f e)⁻¹ :=
            mul_nonneg_of_nonpos_of_nonpos hfx.le (inv_nonpos.2 hl.le)
          have h2 : ∑ i, c i * (f (a i.castSucc) * (f e)⁻¹) ≤ 0 := Finset.sum_nonpos fun i _ =>
            mul_nonpos_of_nonneg_of_nonpos (hc i)
              (mul_nonpos_of_nonneg_of_nonpos (hf i) (inv_nonpos.2 hl.le))
          linarith
        · simp [hc]
      · simp only [hp, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul] at h
        simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, ← he, sub_smul]
        rw [sub_eq_iff_eq_add] at h
        exact h.trans (by abel)
    · refine Or.inr ⟨g.comp p, fun i => ?_, hgx⟩
      refine Fin.lastCases ?_ (fun j => hg j) i
      simp [hp, ← he, hl.ne]

/-- Farkas' lemma for a finite family of generators `a`: either `x` is a combination of them with
nonnegative coefficients, or a linear form is nonnegative on them and negative at `x`. -/
theorem farkas {ι : Type*} [Fintype ι] (a : ι → V) (x : V) :
    (∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • a i) ∨
    ∃ f : V →ₗ[ℝ] ℝ, (∀ i, 0 ≤ f (a i)) ∧ f x < 0 := by
  obtain e := Fintype.equivFin ι
  rcases farkas_fin _ (a ∘ e.symm) x with ⟨c, hc, h⟩ | ⟨f, hf, h⟩
  · exact Or.inl ⟨c ∘ e, fun i => hc _, by rw [h, ← e.sum_comp]; simp⟩
  · exact Or.inr ⟨f, fun i => by simpa using hf (e i), h⟩

/-- A linear form on a finite product of lines, evaluated through the unit vectors. -/
theorem sum_apply_single_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) →ₗ[ℝ] ℝ)
    (v : ι → ℝ) : ∑ i, f (Pi.single i 1) * v i = f v := by
  conv_rhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Pi.single i (v i) = v i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul, mul_comm]

end HDHC.N1
