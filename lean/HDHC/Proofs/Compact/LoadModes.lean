module

public import HDHC.Statements.Compact.LocalMinimizer

/-!
# The corrections of the modes from the local minimizer

The local minimizers satisfy the four hypotheses of `GeneralLoads` on its given corrections, for
every sample.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- For the finite regions `Z k` and data `D k ν` that are bounded in `ν` there are corrections with
the properties that `GeneralLoads` asks for: measurable, supported in `Z k`, bounded in `ν`, and
functions of the networks in `Z k`. For irreducible networks each is the minimizer of D7. -/
theorem exists_loadModes (hmin : LocalMinimizer.Stmt) {d n : ℕ} {S ι : Type*} [MeasurableSpace S]
    (hd : 1 ≤ d) (F : Level d n S) (hU : 0 < F.U) (hF : ∀ a b, Measurable fun s => F.net s a b)
    {s : ℝ} (hs : 0 < s) (Z : (Fin d → ℤ) → Finset (Fin d → ℤ))
    (D : (Fin d → ℤ) → ι → (Fin d → ℤ) → BlockVec d)
    (hD : ∀ k, ∃ M : ℝ, ∀ ν, ∀ z ∈ Z k, ‖D k ν z‖ ≤ M) :
    ∃ (y : (Fin d → ℤ) → ι → Sample d S → Contact d n → ℝ)
      (j : (Fin d → ℤ) → ι → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
      (∀ k ν y', Measurable fun x => y k ν x y') ∧ (∀ k ν z a, Measurable fun x => j k ν x z a) ∧
      (∀ k ν x, IsCorrection (Z k : Set (Fin d → ℤ)) (y k ν x) (j k ν x)) ∧
      (∀ k x, ∃ M : ℝ, ∀ ν, (∀ y', |y k ν x y'| ≤ M) ∧ ∀ z a, |j k ν x z a| ≤ M) ∧
      (∀ k ν (x x' : Sample d S), (∀ z ∈ Z k, F.net (x z) = F.net (x' z)) →
        y k ν x = y k ν x' ∧ j k ν x = j k ν x') ∧
      ∀ k ν x, (∀ z ∈ Z k, IsNetwork (F.field x z) ∧ IsIrreducible (F.field x z)) →
        ∀ y' j', IsCorrection (Z k : Set (Fin d → ℤ)) y' j' →
          regionCost (Z k) F.U s (F.field x) (fun z => D k ν z) (y k ν x) (j k ν x) ≤
            regionCost (Z k) F.U s (F.field x) (fun z => D k ν z) y' j' := by
  choose y j q hy hj _ hcor hopt _ using fun k => hmin d n (Z k) F.U s hd hU hs
  let A : (k : Fin d → ℤ) → Sample d S → Z k → CellMap d n := fun k x z => F.field x z
  have hA : ∀ k ν, Measurable fun x => (A k x, fun z : Z k => D k ν z) := by
    intro k ν
    refine Measurable.prodMk (Measurable.of_eval fun z => ?_) measurable_const
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    exact ((hF a b).comp (measurable_pi_apply (z : Fin d → ℤ))).const_mul _
  refine ⟨fun k ν x => y k (A k x) fun z => D k ν z, fun k ν x => j k (A k x) fun z => D k ν z,
    fun k ν a => (hy k a).comp (hA k ν), fun k ν z a => (hj k z a).comp (hA k ν),
    fun k ν x => hcor k _ _, fun k x => ?_, fun k ν x x' h => ?_, fun k ν x h y' j' hc => ?_⟩
  · obtain ⟨M, hM⟩ := hD k
    have hM' : ∀ ν, ‖fun z : Z k => D k ν z‖ ≤ max M 0 := fun ν =>
      (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun z =>
        (hM ν z z.2).trans (le_max_left _ _)
    have hlin : ∀ f : (Z k → BlockVec d) →ₗ[ℝ] ℝ, ∃ c, 0 ≤ c ∧
        ∀ ν, |f fun z => D k ν z| ≤ c := fun f => by
      let g := LinearMap.toContinuousLinearMap f
      refine ⟨‖g‖ * max M 0, by positivity, fun ν => ?_⟩
      exact (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM' ν) (norm_nonneg _))
    choose c₁ hc₁ h₁ using fun a : ↥(Z k) × Terminal d n =>
      hlin ((LinearMap.proj (glue (a.1 : Fin d → ℤ) a.2)).comp (y k (A k x)))
    choose c₂ hc₂ h₂ using fun a : ↥(Z k) × Terminal d n =>
      hlin ((LinearMap.proj a.2).comp ((LinearMap.proj (a.1 : Fin d → ℤ)).comp (j k (A k x))))
    have hs₁ : 0 ≤ ∑ a, c₁ a := Finset.sum_nonneg fun a _ => hc₁ a
    have hs₂ : 0 ≤ ∑ a, c₂ a := Finset.sum_nonneg fun a _ => hc₂ a
    refine ⟨∑ a, c₁ a + ∑ a, c₂ a, fun ν => ⟨fun a => ?_, fun z a => ?_⟩⟩
    · obtain ⟨z, b, rfl⟩ : ∃ z b, glue z b = a := by
        exact ⟨a.1, ⟨a.2.1, true, a.2.2⟩, by simp [glue]⟩
      by_cases hz : z ∈ Z k
      · have h := h₁ ⟨⟨z, hz⟩, b⟩ ν
        have h' := Finset.single_le_sum (fun a _ => hc₁ a) (Finset.mem_univ (⟨⟨z, hz⟩, b⟩))
        exact (h.trans h').trans (by linarith)
      · have h := congrFun ((hcor k (A k x) fun z => D k ν z).volt_eq_zero z (by simpa using hz)) b
        simp only [cellVolt, Pi.zero_apply] at h
        beta_reduce
        rw [h, abs_zero]
        linarith
    · by_cases hz : z ∈ Z k
      · have h := h₂ ⟨⟨z, hz⟩, a⟩ ν
        have h' := Finset.single_le_sum (fun a _ => hc₂ a) (Finset.mem_univ (⟨⟨z, hz⟩, a⟩))
        exact (h.trans h').trans (by linarith)
      · beta_reduce
        rw [(hcor k (A k x) fun z => D k ν z).current_eq_zero z (by simpa using hz)]
        simp only [Pi.zero_apply, abs_zero]
        linarith
  · have : A k x = A k x' := funext fun z => by simp only [A, Level.field, h z z.2]
    simp only [this, and_self]
  · obtain ⟨h1, h2⟩ := hopt k (F.field x) h fun z => D k ν z
    exact h1.trans_le (h2 y' j' hc).1

end HDHC
