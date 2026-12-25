module

public import HDHC.Proofs.Cell.TraceExists.Smooth
public import HDHC.Proofs.Cell.TraceExists.Inequality
public import HDHC.Proofs.Cell.TraceExists.L2

/-!
# The trace as the limit of the restrictions of smooth functions

Used for the target `HDHC.TraceExists.Stmt`. If smooth `φ_n → u` in `H¹(O)`, the restrictions of
`φ_n` to `∂O` converge in `L²(∂O)`, and the limit is a trace of `u` with `∫_{∂O} g² ≤ (3d/s) ∫_O u²
+ s ∫_O |∇u|²`.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace HDHC.TraceBasic

variable {d : ℕ}

/-- The sides of a nondegenerate box are bounded below. -/
theorem exists_le_side {O : Box d} (hO : O.IsNondegenerate) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, r ≤ O.hi i - O.lo i := by
  have hne : (insert (1 : ℝ) (Finset.univ.image fun i => O.hi i - O.lo i)).Nonempty :=
    Finset.insert_nonempty _ _
  refine ⟨_, (Finset.lt_inf'_iff hne (f := id)).2 fun x hx => ?_, fun i =>
    Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact one_pos
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact sub_pos.2 (hO i)

private theorem dist_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) ^ 2 = ∫ x, (f x - g x) ^ 2 ∂μ := by
  rw [dist_eq_norm, ← MemLp.toLp_sub hf hg, ← integral_sq_eq_norm_sq]
  rfl

theorem integral_vecNormSq_grad {O : Box d} (u : H1Function O.toSet) :
    ∫ x in O.toSet, vecNormSq (u.grad x) = ∑ i, ∫ x in O.toSet, u.grad x i ^ 2 := by
  have h : ∀ i, Integrable (fun x => u.grad x i ^ 2) (volume.restrict O.toSet) := by
    intro i
    simp only [sq]
    exact (u.gradMemL2 i).integrable_mul (u.gradMemL2 i)
  rw [← integral_finsetSum _ fun i _ => h i]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [vecNormSq, vecDot, sq]

/-- The restrictions of smooth approximations of `u` to the boundary converge, and the limit is a
trace of `u`. -/
theorem exists_trace_limit {O : Box d} (hO : O.IsNondegenerate) (u : H1Function O.toSet)
    {φ : ℕ → Vec d → ℝ} (hφ : ∀ n, ContDiff ℝ ∞ (φ n))
    (h0 : Tendsto (fun n => eLpNorm (fun x => φ n x - u.toFun x) 2 (volume.restrict O.toSet))
      atTop (𝓝 0))
    (h1 : ∀ i, Tendsto (fun n => eLpNorm (fun x => (fderiv ℝ (φ n) x) (Pi.single i 1) - u.grad x i)
      2 (volume.restrict O.toSet)) atTop (𝓝 0)) :
    ∃ g : Vec d → ℝ, IsTrace O u g ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - g x) 2 O.surface) atTop (𝓝 0) ∧
      ∀ s : ℝ, 0 < s → (∀ i, s ≤ O.hi i - O.lo i) →
        ∫ x, g x ^ 2 ∂O.surface ≤
          3 * d / s * (∫ x in O.toSet, u.toFun x ^ 2) +
            s * ∫ x in O.toSet, vecNormSq (u.grad x) := by
  have hDc : ∀ n i, Continuous fun x => (fderiv ℝ (φ n) x) (Pi.single i 1) := fun n i =>
    ((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hS : ∀ n, MemLp (φ n) 2 O.surface := fun n =>
    Box.memLp_surface_of_continuous hO (hφ n).continuous
  have hV : ∀ n, MemLp (φ n) 2 (volume.restrict O.toSet) := fun n =>
    O.memLp_of_continuous (hφ n).continuous
  have hW : ∀ n i, MemLp (fun x => (fderiv ℝ (φ n) x) (Pi.single i 1)) 2
      (volume.restrict O.toSet) := fun n i => O.memLp_of_continuous (hDc n i)
  obtain ⟨r, hr, hrl⟩ := exists_le_side hO
  -- the restrictions are a Cauchy sequence in `L²(∂O)`
  have hcau : CauchySeq fun n => (hS n).toLp (φ n) := by
    have hA := (tendsto_toLp hV u.memL2 h0).cauchySeq
    have hB := fun i => (tendsto_toLp (fun n => hW n i) (u.gradMemL2 i) (h1 i)).cauchySeq
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hA ⊢
    have hB' := fun i => cauchySeq_iff_tendsto_dist_atTop_0.1 (hB i)
    have hlim : Tendsto (fun p : ℕ × ℕ => Real.sqrt
        (3 * d / r * dist ((hV p.1).toLp _) ((hV p.2).toLp _) ^ 2 +
          r * ∑ i, dist ((hW p.1 i).toLp _) ((hW p.2 i).toLp _) ^ 2)) atTop (𝓝 0) := by
      have h := ((hA.pow 2).const_mul (3 * d / r)).add
        ((tendsto_finsetSum Finset.univ fun i _ => (hB' i).pow 2).const_mul r)
      simpa using h.sqrt
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hlim
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_toLp_sq]
    refine (smooth_surface_sq_le hO ((hφ p.1).sub (hφ p.2)) hr hrl).trans_eq ?_
    congr 1
    · rw [dist_toLp_sq]
    · have hd : ∀ x i, (fderiv ℝ (fun y => φ p.1 y - φ p.2 y) x) (Pi.single i 1) =
          (fderiv ℝ (φ p.1) x) (Pi.single i 1) - (fderiv ℝ (φ p.2) x) (Pi.single i 1) := by
        intro x i
        rw [fderiv_fun_sub ((hφ p.1).differentiable (by simp) x)
          ((hφ p.2).differentiable (by simp) x)]
        rfl
      simp only [hd, dist_toLp_sq]
      congr 1
      refine integral_finsetSum _ fun i _ => ?_
      have h := (hW p.1 i).sub (hW p.2 i)
      simp only [sq]
      exact h.integrable_mul h
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcau
  have hGm : MemLp (G : Vec d → ℝ) 2 O.surface := Lp.memLp G
  have h2 : Tendsto (fun n => eLpNorm (fun x => φ n x - G x) 2 O.surface) atTop (𝓝 0) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' φ hS _ hGm).1 ?_
    rwa [Lp.toLp_coeFn]
  refine ⟨G, ⟨hGm, fun Φ hΦ => ?_⟩, h2, fun s hs hsl => ?_⟩
  · have hdiv : Continuous (divergence Φ) := by
      unfold divergence
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp
        ((hΦ.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hdm := O.memLp_of_continuous hdiv
    have hΦm : ∀ i, MemLp (fun x => Φ x i) 2 (volume.restrict O.toSet) := fun i =>
      O.memLp_of_continuous ((continuous_apply i).comp hΦ.continuous)
    have hN := Box.memLp_normal hO hΦ.continuous
    have hsplit : ∀ (w : Vec d → ℝ) (D : Vec d → Vec d),
        MemLp w 2 (volume.restrict O.toSet) →
        (∀ i, MemLp (fun x => D x i) 2 (volume.restrict O.toSet)) →
        ∫ x in O.toSet, (w x * divergence Φ x + vecDot (D x) (Φ x)) =
          (∫ x in O.toSet, w x * divergence Φ x) + ∑ i, ∫ x in O.toSet, D x i * Φ x i := by
      intro w D hw hD
      have hi : ∀ i, Integrable (fun x => D x i * Φ x i) (volume.restrict O.toSet) := fun i =>
        (hD i).integrable_mul (hΦm i)
      rw [← integral_finsetSum _ fun i _ => hi i]
      exact integral_add (hw.integrable_mul hdm) (integrable_finsetSum _ fun i _ => hi i)
    have hL : Tendsto (fun n => ∫ x, φ n x * vecDot (Φ x) (O.outerNormal x) ∂O.surface) atTop
        (𝓝 (∫ x in O.toSet, (u.toFun x * divergence Φ x + vecDot (u.grad x) (Φ x)))) := by
      have hn : ∀ n, ∫ x, φ n x * vecDot (Φ x) (O.outerNormal x) ∂O.surface =
          (∫ x in O.toSet, φ n x * divergence Φ x) +
            ∑ i, ∫ x in O.toSet, (fderiv ℝ (φ n) x) (Pi.single i 1) * Φ x i := by
        intro n
        rw [← (isTrace_ofSmooth hO (hφ n)).green Φ hΦ]
        exact hsplit (φ n) (fun x i => (fderiv ℝ (φ n) x) (Pi.single i 1)) (hV n) (hW n)
      simp only [hn]
      rw [hsplit u.toFun u.grad u.memL2 u.gradMemL2]
      exact (tendsto_integral_mul hV u.memL2 hdm h0).add (tendsto_finsetSum _ fun i _ =>
        tendsto_integral_mul (fun n => hW n i) (u.gradMemL2 i) (hΦm i) (h1 i))
    exact tendsto_nhds_unique hL (tendsto_integral_mul hS hGm hN h2)
  · have hsm : ∀ n, ∫ x, φ n x ^ 2 ∂O.surface ≤
        3 * d / s * (∫ x in O.toSet, φ n x ^ 2) +
          s * ∑ i, ∫ x in O.toSet, (fderiv ℝ (φ n) x) (Pi.single i 1) ^ 2 := by
      intro n
      refine (smooth_surface_sq_le hO (hφ n) hs hsl).trans_eq ?_
      congr 2
      refine integral_finsetSum _ fun i _ => ?_
      simp only [sq]
      exact (hW n i).integrable_mul (hW n i)
    rw [integral_vecNormSq_grad]
    exact le_of_tendsto_of_tendsto' (tendsto_integral_sq hS hGm h2)
      (((tendsto_integral_sq hV u.memL2 h0).const_mul _).add
        ((tendsto_finsetSum _ fun i _ =>
          tendsto_integral_sq (fun n => hW n i) (u.gradMemL2 i) (h1 i)).const_mul s)) hsm

end HDHC.TraceBasic
