module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# The solution of a coercive problem depends measurably on the form

Helper for `HDHC.RobinMeasurable.Stmt`. Let `B_ω` be bounded coercive forms on a separable Hilbert
space whose values are measurable in `ω`, and `B_ω(u_ω, ·) = ℓ`. Then `F(u_ω)` is measurable for
every continuous `F`. The first point of a dense sequence that solves the equation up to an error
`1/k` is a measurable function of `ω`, and it converges to `u_ω`.
-/

public section

open Filter Topology TopologicalSpace

namespace HDHC.C3

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [SeparableSpace H]

theorem measurable_comp_solution (B : Ω → H →L[ℝ] H →L[ℝ] ℝ)
    (hB : ∀ v w, Measurable fun ω => B ω v w) (hco : ∀ ω, IsCoercive (B ω)) (ℓ : H →L[ℝ] ℝ)
    (u : Ω → H) (hu : ∀ ω w, B ω (u ω) w = ℓ w) (F : H → ℝ) (hF : Continuous F) :
    Measurable fun ω => F (u ω) := by
  classical
  have : Nonempty H := ⟨0⟩
  set e := denseSeq H with he
  have hd : DenseRange e := denseRange_denseSeq H
  set P : ℕ → Ω → ℕ → Prop := fun k ω i =>
    ∀ j, |B ω (e i) (e j) - ℓ (e j)| ≤ ‖e j‖ / (k + 1) with hP
  have hex : ∀ k ω, ∃ i, P k ω i := by
    intro k ω
    have hpos : (0 : ℝ) < 1 / ((k + 1) * (‖B ω‖ + 1)) := by positivity
    obtain ⟨i, hi⟩ := hd.exists_dist_lt (u ω) hpos
    refine ⟨i, fun j => ?_⟩
    rw [← hu ω (e j), ← sub_apply, ← map_sub, ← Real.norm_eq_abs]
    refine ((B ω).le_opNorm₂ _ _).trans ?_
    rw [dist_comm, dist_eq_norm] at hi
    have h1 : ‖B ω‖ * ‖e i - u ω‖ ≤ 1 / (k + 1) := by
      refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) hi.le (norm_nonneg _)
        (by positivity)).trans_eq ?_
      field_simp
    refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq ?_
    ring
  have hmeas : ∀ k, Measurable fun ω => Nat.find (hex k ω) := by
    intro k
    refine measurable_find (hex k) fun i => ?_
    have hset : {ω | P k ω i} =
        ⋂ j, {ω | |B ω (e i) (e j) - ℓ (e j)| ≤ ‖e j‖ / (k + 1)} := by
      ext ω
      simp only [hP, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hset]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le (((hB _ _).sub_const _).norm) measurable_const
  have hlim : ∀ ω, Tendsto (fun k => e (Nat.find (hex k ω))) atTop (𝓝 (u ω)) := by
    intro ω
    obtain ⟨c, hc, hcoer⟩ := hco ω
    have hbound : ∀ k : ℕ, ‖e (Nat.find (hex k ω)) - u ω‖ ≤ c⁻¹ * (1 / (k + 1)) := by
      intro k
      set x := e (Nat.find (hex k ω)) with hx
      have hall : ∀ w, |B ω x w - ℓ w| ≤ ‖w‖ / (k + 1) := by
        intro w
        refine hd.induction_on w (isClosed_le ?_ (continuous_norm.div_const _))
          fun j => Nat.find_spec (hex k ω) j
        exact ((B ω x).continuous.sub ℓ.continuous).abs
      set v := x - u ω with hv
      have h1 : c * ‖v‖ * ‖v‖ ≤ ‖v‖ / (k + 1) := by
        have h2 : B ω v v = B ω x v - ℓ v := by
          rw [← hu ω v, ← sub_apply, ← map_sub]
        exact (hcoer v).trans (h2 ▸ (le_abs_self _).trans (hall v))
      rcases (norm_nonneg v).eq_or_lt with h0 | h0
      · rw [← h0]
        positivity
      have h3 : c * ‖v‖ ≤ 1 / (k + 1) := by
        refine le_of_mul_le_mul_right (h1.trans_eq ?_) h0
        ring
      rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
      exact h3
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c⁻¹
  refine measurable_of_tendsto_metrizable
    (f := fun k ω => F (e (Nat.find (hex k ω)))) (fun k => ?_) ?_
  · exact (measurable_from_nat (f := fun i => F (e i))).comp (hmeas k)
  · rw [tendsto_pi_nhds]
    exact fun ω => (hF.tendsto _).comp (hlim ω)

end HDHC.C3
