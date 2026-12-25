module

public import HDHC.Bridge.Response
public import HDHC.Proofs.Cell.MeshDomination.Energy
public import HDHC.Proofs.Cell.MeshDomination.Smoothing

/-!
# Smooth competitors for `A(Q)`

Helpers for `MeshDomination.Stmt` and `MeshLimit.Stmt`, Lemma `c:smooth` (b) and the upper bound of
Proposition `c:l2.2`: a solenoidal field with zero normal trace on a cube is an `L²` limit of smooth
divergence free fields that vanish outside the cube, and so the energy of the minimizer of `A(Q)[b]`
is a limit of energies of smooth pairs with compactly supported perturbations of the load.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace HDHC.MeshDomination

noncomputable section

variable {d : ℕ}

/-- The gradient of a differentiable function, in coordinates. -/
@[expose] def smoothGrad (u : Vec d → ℝ) (x : Vec d) : Vec d :=
  fun i => fderiv ℝ u x (Pi.single i 1)

theorem continuous_smoothGrad {u : Vec d → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    Continuous (smoothGrad u) :=
  continuous_pi fun _ => (hu.continuous_fderiv (by simp)).clm_apply continuous_const

theorem divergence_eq_sum_fderiv {m : Vec d → Vec d} {x : Vec d}
    (hm : DifferentiableAt ℝ m x) :
    divergence m x = ∑ i, fderiv ℝ (fun y => m y i) x (Pi.single i 1) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (hasFDerivAt_pi'.1 hm.hasFDerivAt) i
  rw [h.fderiv]
  rfl

/-- The factors `1 - 1/(n+2)`. -/
def shrink (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

theorem shrink_pos (n : ℕ) : 0 < shrink n := by
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold shrink
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

theorem shrink_lt_one (n : ℕ) : shrink n < 1 :=
  sub_lt_self _ (by positivity)

theorem tendsto_shrink : Tendsto shrink atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 := h.const_sub 1
  rw [sub_zero] at h2
  exact h2

/-- The radius of the mollification for the cube of half side `r`. -/
@[expose] def shrinkRadius (r : ℝ) (n : ℕ) : ℝ := r * (1 - shrink n) / 4

theorem shrinkRadius_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < shrinkRadius r n :=
  div_pos (mul_pos hr (sub_pos.2 (shrink_lt_one n))) (by norm_num)

theorem tendsto_shrinkRadius (r : ℝ) : Tendsto (shrinkRadius r) atTop (𝓝 0) := by
  have h := ((tendsto_shrink.const_sub 1).const_mul r).div_const 4
  rw [sub_self, mul_zero, zero_div] at h
  exact h

theorem mem_toSet_iff_abs (Q : Cube d) (x : Vec d) :
    x ∈ Q.toSet ↔ ∀ i, |x i - Q.center i| < Q.side / 2 := by
  change (∀ i, _) ↔ _
  refine forall_congr' fun i => ?_
  rw [abs_sub_lt_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The smoothing with factor `shrink n⁻¹` of a function that vanishes outside `Q` vanishes
outside `Q`. -/
theorem smoothing_inv_eq_zero (Q : Cube d) (hQ : 0 < Q.side) (n : ℕ) {g : Vec d → ℝ}
    (hg : ∀ y, y ∉ Q.toSet → g y = 0) {x : Vec d} (hx : x ∉ Q.toSet) :
    smoothing Q.center (shrink n)⁻¹ (shrinkRadius (Q.side / 2) n) g x = 0 := by
  rw [smoothing_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  rw [Pi.zero_apply]
  by_contra h
  obtain ⟨hk, hgy⟩ := mul_ne_zero_iff.1 h
  have hr : 0 < Q.side / 2 := by positivity
  have hmem : dilate Q.center (shrink n)⁻¹ y ∈ Q.toSet := by
    by_contra h'
    exact hgy (hg _ h')
  rw [mem_toSet_iff_abs] at hmem hx
  refine hx fun i => ?_
  have h1 := hmem i
  simp only [dilate_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    add_sub_cancel_left] at h1
  rw [abs_mul, abs_of_pos (inv_pos.2 (shrink_pos n)), inv_mul_lt_iff₀ (shrink_pos n)] at h1
  have h2 := abs_le_of_smoothKernel_ne_zero (shrinkRadius_pos hr n) hk i
  rw [Pi.sub_apply] at h2
  have h3 : |x i - Q.center i| ≤ |x i - y i| + |y i - Q.center i| := abs_sub_le _ _ _
  have h4 : shrinkRadius (Q.side / 2) n + shrink n * (Q.side / 2) < Q.side / 2 := by
    unfold shrinkRadius
    nlinarith [shrink_lt_one n, mul_pos hr (sub_pos.2 (shrink_lt_one n))]
  linarith

theorem hasCompactSupport_smoothTest (c : Vec d) {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a)
    (x : Vec d) : HasCompactSupport (smoothTest c κ a x) := by
  refine HasCompactSupport.intro
    (K := Set.univ.pi fun i => Set.Icc (c i - κ * (|x i - c i| + a))
      (c i + κ * (|x i - c i| + a)))
    (isCompact_univ_pi fun _ => isCompact_Icc) fun z hz => ?_
  by_contra h
  refine hz fun i _ => ?_
  have h1 := abs_sub_le_iff.1 (abs_le_of_smoothTest_ne_zero c hκ ha h i)
  exact ⟨by linarith [h1.2], by linarith [h1.1]⟩

/-- The divergence of the smoothing of a field, as an integral of the field against the gradient of
one test function. -/
theorem divergence_smoothing (c : Vec d) {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a)
    {g : Fin d → Vec d → ℝ} (hg : ∀ i, MemLp (g i) 2 volume) (x : Vec d) :
    divergence (fun y i => smoothing c κ a (g i) y) x =
      -((κ ^ d)⁻¹ * κ *
        ∫ z, ∑ i, g i z * fderiv ℝ (smoothTest c κ a x) z (Pi.single i 1)) := by
  have hdiff : DifferentiableAt ℝ (fun y i => smoothing c κ a (g i) y) x :=
    differentiableAt_pi.2 fun i => (contDiff_smoothing c hκ ha (hg i)).differentiable
      (by simp) x
  have hint : ∀ i, Integrable (fun z => g i z *
      fderiv ℝ (smoothTest c κ a x) z (Pi.single i 1)) volume := by
    intro i
    have h1 : Continuous fun z => fderiv ℝ (smoothTest c κ a x) z (Pi.single i 1) :=
      ((contDiff_smoothTest c κ a x).continuous_fderiv (by simp)).clm_apply continuous_const
    have h2 : HasCompactSupport fun z => fderiv ℝ (smoothTest c κ a x) z (Pi.single i 1) :=
      (hasCompactSupport_smoothTest c hκ ha x).fderiv_apply ℝ _
    have h3 : MemLp (fun z => fderiv ℝ (smoothTest c κ a x) z (Pi.single i 1)) 2 volume :=
      h1.memLp_of_hasCompactSupport h2
    exact (hg i).integrable_mul h3
  rw [divergence_eq_sum_fderiv hdiff]
  simp only [fderiv_smoothing_eq_integral_test c hκ ha (hg _)]
  rw [integral_finsetSum _ fun i _ => hint i, Finset.mul_sum, ← Finset.sum_neg_distrib]

/-- **Solenoidal fields with zero normal trace.** They are `L²` limits of smooth divergence free
fields that vanish outside the cube. -/
theorem exists_solenoidal_approx (Q : Cube d) (hQ : 0 < Q.side) {F : Vec d → Vec d}
    (hF : IsSolenoidalZeroNormalTrace Q.toSet F) :
    ∃ m : ℕ → Vec d → Vec d, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (m n)) ∧
      (∀ n x, x ∉ Q.toSet → m n x = 0) ∧ (∀ n x, divergence (m n) x = 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => m n x i - F x i) 2 (volume.restrict Q.toSet))
        atTop (𝓝 0) := by
  set g : Fin d → Vec d → ℝ := fun i => Q.toSet.indicator fun x => F x i with hgdef
  have hg : ∀ i, MemLp (g i) 2 volume := fun i =>
    (memLp_indicator_iff_restrict Q.measurableSet).2 (memLp_pi_iff.1 hF.memL2 i)
  have hr : 0 < Q.side / 2 := by positivity
  have hκ : ∀ n, 0 < (shrink n)⁻¹ := fun n => inv_pos.2 (shrink_pos n)
  have ha := shrinkRadius_pos hr
  set m : ℕ → Vec d → Vec d := fun n x i =>
    smoothing Q.center (shrink n)⁻¹ (shrinkRadius (Q.side / 2) n) (g i) x with hmdef
  refine ⟨m, fun n => contDiff_pi.2 fun i => contDiff_smoothing _ (hκ n) (ha n) (hg i),
    fun n x hx => ?_, fun n x => ?_, fun i => ?_⟩
  · funext i
    exact smoothing_inv_eq_zero Q hQ n (fun y hy => Set.indicator_of_notMem hy _) hx
  · rw [hmdef]
    dsimp only
    rw [divergence_smoothing _ (hκ n) (ha n) hg]
    set ψ := smoothTest Q.center (shrink n)⁻¹ (shrinkRadius (Q.side / 2) n) x with hψ
    have hψc : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_smoothTest _ _ _ _
    have hQnd : Q.toBox.IsNondegenerate := fun i => by
      change Q.center i - Q.side / 2 < Q.center i + Q.side / 2
      linarith
    have h0 : ∫ z, ∑ i, g i z * fderiv ℝ ψ z (Pi.single i 1) = 0 := by
      have h1 : (fun z => ∑ i, g i z * fderiv ℝ ψ z (Pi.single i 1)) =
          Q.toSet.indicator fun z => vecDot (F z) (smoothGrad ψ z) := by
        funext z
        by_cases hz : z ∈ Q.toSet
        · simp only [hgdef, Set.indicator_of_mem hz, vecDot, smoothGrad]
        · simp only [hgdef, Set.indicator_of_notMem hz, zero_mul, Finset.sum_const_zero]
      rw [h1, integral_indicator Q.measurableSet]
      exact hF.orthogonal (H1Function.ofSmooth hQnd hψc)
    rw [h0, mul_zero, neg_zero]
  · have h := tendsto_eLpNorm_smoothing_sub (hg i) Q.center hκ
      (by simpa using tendsto_shrink.inv₀ one_ne_zero) ha (tendsto_shrinkRadius _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) fun n => ?_
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem Q.measurableSet] with x hx
    simp only [hmdef, Pi.sub_apply, hgdef, Set.indicator_of_mem hx]

/-- **Smooth competitors.** The energy of the minimizer of `A(Q)[b]` is the limit of the energies
of the pairs `(p + ∇φ, q + m)` with smooth `φ` and smooth divergence free `m` that vanish outside
the cube. -/
theorem exists_competitor_approx (a : CoeffSpace d) (Q : Cube d) (hQ : 0 < Q.side)
    (b : BlockVec d) :
    ∃ (φ : ℕ → Vec d → ℝ) (m : ℕ → Vec d → Vec d),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧ (∀ n, ContDiff ℝ (⊤ : ℕ∞) (m n)) ∧
      (∀ n x, x ∉ Q.toSet → φ n x = 0) ∧ (∀ n x, x ∉ Q.toSet → m n x = 0) ∧
      (∀ n x, divergence (m n) x = 0) ∧
      Tendsto (fun n => ∫ x in Q.toSet,
          pairEnergy (a.field x) (b.1 + smoothGrad (φ n) x, b.2 + m n x)) atTop
        (𝓝 ((volume Q.toSet).toReal * responseForm Q.toSet a.field b)) := by
  obtain ⟨u, F, hF, hmin, -, -⟩ := exists_responseMinimizer a Q hQ b
  obtain ⟨m, hm, hm0, hmdiv, hmF⟩ := exists_solenoidal_approx Q hQ hF
  have hQnd : Q.toBox.IsNondegenerate := fun i => by
    change Q.center i - Q.side / 2 < Q.center i + Q.side / 2
    linarith
  have ha : IsEllipticOn Q.toBox.toSet a.field := by
    refine ⟨fun i j => ?_, ?_⟩
    · have h : Continuous fun A : Mat d => A i j := continuous_id.matrix_elem i j
      exact (h.comp_aestronglyMeasurable a.1.aestronglyMeasurable).restrict
    · obtain ⟨lam, Lam, -, -, h⟩ := a.exists_elliptic Q
      exact ⟨lam, Lam, h⟩
  have hfin : IsFiniteMeasure (volume.restrict Q.toSet) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Q.volume_ne_top.lt_top⟩
  have hmem : ∀ (G H : Vec d → Vec d), MemLp G 2 (volume.restrict Q.toSet) →
      MemLp H 2 (volume.restrict Q.toSet) →
      MemLp (fun x => (b.1 + G x, b.2 + H x)) 2 (volume.restrict Q.toSet) := fun G H hG hH =>
    memLp_prodMk (memLp_const_add Q.volume_ne_top hG b.1)
      (memLp_const_add Q.volume_ne_top hH b.2)
  have hφ2 : ∀ n, MemLp (smoothGrad (u.approx n)) 2 (volume.restrict Q.toSet) := fun n =>
    (H1Function.ofSmooth hQnd (u.approx_smooth n)).memLp_grad
  have hm2 : ∀ n, MemLp (m n) 2 (volume.restrict Q.toSet) := fun n =>
    memLp_pi_iff.2 fun i => Q.toBox.memLp_of_continuous
      ((continuous_apply i).comp (hm n).continuous)
  refine ⟨u.approx, m, u.approx_smooth, hm, fun n x hx => ?_, hm0, hmdiv, ?_⟩
  · exact image_eq_zero_of_notMem_tsupport fun h => hx (u.approx_support_subset n h)
  have hlim := tendsto_setIntegral_pairEnergy hQnd ha
    (hmem _ _ u.toH1Function.memLp_grad hF.memL2) (fun n => hmem _ _ (hφ2 n) (hm2 n))
    (fun i => by
      refine (u.tendsto_approx_grad i).congr fun n => ?_
      refine congrArg (fun f => eLpNorm f 2 (volume.restrict Q.toSet)) (funext fun x => ?_)
      simp only [Pi.add_apply, smoothGrad, add_sub_add_left_eq_sub])
    (fun i => by
      refine (hmF i).congr fun n => ?_
      refine congrArg (fun f => eLpNorm f 2 (volume.restrict Q.toSet)) (funext fun x => ?_)
      simp only [Pi.add_apply, add_sub_add_left_eq_sub])
  have hvol : (volume Q.toSet).toReal ≠ 0 := by
    have h1 : (volume Q.toSet).toReal = Q.side ^ d := by
      rw [Q.volume_toSet, ENNReal.toReal_pow, ENNReal.toReal_ofReal hQ.le]
    rw [h1]
    exact (pow_pos hQ d).ne'
  rw [← hmin, volumeAverage, mul_inv_cancel_left₀ hvol]
  exact hlim

end

end HDHC.MeshDomination
