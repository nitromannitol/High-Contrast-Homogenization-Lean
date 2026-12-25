module

public import HDHC.Proofs.Cell.MeshDomination.Approx

/-!
# Smooth approximation of compatible pairs on a cube

Helpers for `MeshLimit.Stmt`, Lemma `c:smooth` (a): a pair `(∇w, α)` with `w ∈ H¹(Q)` and `div α =
0` in `Q` is an `L²(Q)` limit of pairs of smooth functions with divergence free fields.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace HDHC.MeshLimit

open MeshDomination

variable {d : ℕ}

/-- The test function of the smoothing at a point of the closed cube is supported in the cube. -/
theorem isLocalTest_smoothTest (Q : Cube d) (hQ : 0 < Q.side) (n : ℕ) {x : Vec d}
    (hx : ∀ i, |x i - Q.center i| ≤ Q.side / 2) :
    IsLocalTest Q.toSet
      (smoothTest Q.center (shrink n) (shrinkRadius (Q.side / 2) n) x) := by
  have hr : 0 < Q.side / 2 := by positivity
  have hθ := shrink_pos n
  have ha := shrinkRadius_pos hr n
  set K : Set (Vec d) := Set.univ.pi fun i =>
    Set.Icc (Q.center i - shrink n * (Q.side / 2 + shrinkRadius (Q.side / 2) n))
      (Q.center i + shrink n * (Q.side / 2 + shrinkRadius (Q.side / 2) n)) with hK
  have hsupp : Function.support
      (smoothTest Q.center (shrink n) (shrinkRadius (Q.side / 2) n) x) ⊆ K := by
    intro z hz i _
    have h1 := (abs_le_of_smoothTest_ne_zero Q.center hθ ha hz i).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hx i) le_rfl) hθ.le)
    rw [abs_sub_le_iff] at h1
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  have hKQ : K ⊆ Q.toSet := by
    intro z hz
    rw [mem_toSet_iff_abs]
    intro i
    have h1 := hz i (Set.mem_univ i)
    have h2 : shrink n * (Q.side / 2 + shrinkRadius (Q.side / 2) n) < Q.side / 2 := by
      have h3 := mul_pos hr (mul_pos (sub_pos.2 (shrink_lt_one n))
        (show 0 < 4 - shrink n by linarith [shrink_lt_one n]))
      unfold shrinkRadius
      nlinarith
    rw [abs_sub_lt_iff]
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  refine ⟨contDiff_smoothTest _ _ _ _, HasCompactSupport.of_support_subset_isCompact hKc hsupp,
    ?_⟩
  exact (closure_minimal hsupp hKc.isClosed).trans hKQ

/-- **Compatible pairs.** Let `w ∈ H¹(Q)` and let `α ∈ L²(Q)` be orthogonal to the gradients of
the test functions. Then there are smooth `w_n` and smooth `m_n` with `div m_n = 0` in `Q`, such
that `∇w_n → ∇w` and `m_n → α` in `L²(Q)`. -/
theorem exists_compatible_approx (Q : Cube d) (hQ : 0 < Q.side) (w : H1Function Q.toSet)
    {α : Vec d → Vec d} (hα : MemLp α 2 (volume.restrict Q.toSet))
    (hdiv : ∀ ψ : Vec d → ℝ, IsLocalTest Q.toSet ψ →
      ∫ z in Q.toSet, vecDot (α z) (smoothGrad ψ z) = 0) :
    ∃ (wn : ℕ → Vec d → ℝ) (m : ℕ → Vec d → Vec d),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (wn n)) ∧ (∀ n, ContDiff ℝ (⊤ : ℕ∞) (m n)) ∧
      (∀ n, ∀ x ∈ Q.toSet, divergence (m n) x = 0) ∧
      (∀ i, Tendsto (fun n => eLpNorm (fun x => smoothGrad (wn n) x i - w.grad x i) 2
        (volume.restrict Q.toSet)) atTop (𝓝 0)) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => m n x i - α x i) 2
        (volume.restrict Q.toSet)) atTop (𝓝 0) := by
  have hr : 0 < Q.side / 2 := by positivity
  have ha := shrinkRadius_pos hr
  have hind : ∀ f : Vec d → ℝ, MemLp f 2 (volume.restrict Q.toSet) →
      MemLp (Q.toSet.indicator f) 2 volume := fun f hf =>
    (memLp_indicator_iff_restrict Q.measurableSet).2 hf
  set gw := Q.toSet.indicator w.toFun with hgw
  set gd : Fin d → Vec d → ℝ := fun i => Q.toSet.indicator fun x => w.grad x i with hgd
  set ga : Fin d → Vec d → ℝ := fun i => Q.toSet.indicator fun x => α x i with hga
  have hgwm : MemLp gw 2 volume := hind _ w.memL2
  have hgdm : ∀ i, MemLp (gd i) 2 volume := fun i => hind _ (w.gradMemL2 i)
  have hgam : ∀ i, MemLp (ga i) 2 volume := fun i => hind _ (memLp_pi_iff.1 hα i)
  set wn : ℕ → Vec d → ℝ := fun n =>
    smoothing Q.center (shrink n) (shrinkRadius (Q.side / 2) n) gw with hwn
  set m : ℕ → Vec d → Vec d := fun n x i =>
    smoothing Q.center (shrink n) (shrinkRadius (Q.side / 2) n) (ga i) x with hm
  have hclosed : ∀ x ∈ Q.toSet, ∀ i, |x i - Q.center i| ≤ Q.side / 2 := fun x hx i =>
    ((mem_toSet_iff_abs Q x).1 hx i).le
  -- the convergence of the smoothings, on the cube
  have hconv : ∀ g : Vec d → ℝ, MemLp g 2 volume → Tendsto (fun n => eLpNorm
      (smoothing Q.center (shrink n) (shrinkRadius (Q.side / 2) n) g - g) 2 volume) atTop
      (𝓝 0) := fun g hg =>
    tendsto_eLpNorm_smoothing_sub hg Q.center shrink_pos tendsto_shrink ha
      (tendsto_shrinkRadius _)
  refine ⟨wn, m, fun n => contDiff_smoothing _ (shrink_pos n) (ha n) hgwm,
    fun n => contDiff_pi.2 fun i => contDiff_smoothing _ (shrink_pos n) (ha n) (hgam i),
    fun n x hx => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hm]
    dsimp only
    rw [divergence_smoothing _ (shrink_pos n) (ha n) hgam]
    have hψ := isLocalTest_smoothTest Q hQ n (hclosed x hx)
    set ψ := smoothTest Q.center (shrink n) (shrinkRadius (Q.side / 2) n) x
    have h0 : ∫ z, ∑ i, ga i z * fderiv ℝ ψ z (Pi.single i 1) = 0 := by
      have h1 : (fun z => ∑ i, ga i z * fderiv ℝ ψ z (Pi.single i 1)) =
          Q.toSet.indicator fun z => vecDot (α z) (smoothGrad ψ z) := by
        funext z
        by_cases hz : z ∈ Q.toSet
        · simp only [hga, Set.indicator_of_mem hz, vecDot, smoothGrad]
        · simp only [hga, Set.indicator_of_notMem hz, zero_mul, Finset.sum_const_zero]
      rw [h1, integral_indicator Q.measurableSet]
      exact hdiv ψ hψ
    rw [h0, mul_zero, neg_zero]
  · -- the gradient of the smoothing of `w` on the cube
    have hgrad : ∀ n, ∀ x ∈ Q.toSet, smoothGrad (wn n) x i =
        shrink n * smoothing Q.center (shrink n) (shrinkRadius (Q.side / 2) n) (gd i) x := by
      intro n x hx
      have hψ := isLocalTest_smoothTest Q hQ n (hclosed x hx)
      change fderiv ℝ (smoothing Q.center (shrink n) (shrinkRadius (Q.side / 2) n) gw) x
        (Pi.single i 1) = _
      rw [fderiv_smoothing_eq_integral_test _ (shrink_pos n) (ha n) hgwm,
        smoothing_eq_integral_test _ (shrink_pos n)]
      set ψ := smoothTest Q.center (shrink n) (shrinkRadius (Q.side / 2) n) x
      have h1 : ∫ z, gw z * fderiv ℝ ψ z (Pi.single i 1) =
          ∫ z in Q.toSet, w.toFun z * fderiv ℝ ψ z (Pi.single i 1) := by
        rw [← integral_indicator Q.measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [hgw, Set.indicator_mul_left]
      have h2 : ∫ z, gd i z * ψ z = ∫ z in Q.toSet, w.grad z i * ψ z := by
        rw [← integral_indicator Q.measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [hgd, Set.indicator_mul_left]
      rw [h1, h2, w.hasWeakGradient i ψ hψ.contDiff hψ.hasCompactSupport hψ.tsupport_subset]
      ring
    have h1 := hconv _ (hgdm i)
    have h2 : Tendsto (fun n => ‖shrink n - 1‖ₑ * eLpNorm (gd i) 2 volume) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n => ‖shrink n - 1‖ₑ) atTop (𝓝 0) := by
        have h4 := (tendsto_shrink.sub_const 1).enorm
        rwa [sub_self, enorm_zero] at h4
      have h5 := ENNReal.Tendsto.mul_const h3 (Or.inr (hgdm i).eLpNorm_ne_top)
      rwa [zero_mul] at h5
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    set S := smoothing Q.center (shrink n) (shrinkRadius (Q.side / 2) n) (gd i) with hS
    have hSm : AEStronglyMeasurable (S - gd i) volume :=
      (contDiff_smoothing _ (shrink_pos n) (ha n) (hgdm i)).continuous.aestronglyMeasurable.sub
        (hgdm i).aestronglyMeasurable
    have h6 : (fun x => smoothGrad (wn n) x i - w.grad x i) =ᵐ[volume.restrict Q.toSet]
        shrink n • (S - gd i) + (shrink n - 1) • gd i := by
      filter_upwards [ae_restrict_mem Q.measurableSet] with x hx
      rw [hgrad n x hx]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hgd,
        Set.indicator_of_mem hx]
      ring
    rw [eLpNorm_congr_ae h6]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · rw [eLpNorm_const_smul]
      refine mul_le_of_le_one_left zero_le ?_
      rw [Real.enorm_of_nonneg (shrink_pos n).le]
      exact ENNReal.ofReal_le_one.2 (shrink_lt_one n).le
    · rw [eLpNorm_const_smul]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv _ (hgam i))
      (fun _ => zero_le) fun n => ?_
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem Q.measurableSet] with x hx
    simp only [hm, Pi.sub_apply, hga, Set.indicator_of_mem hx]

end HDHC.MeshLimit
