import HDHC.Bridge.Response
import HDHC.Defs.SanityField
import HDHCPlane.Defs.Basic
import HDHCPlane.Proofs.Cube.PairBound.Solution
import Homogenization.Sobolev.H1.Algebra.Membership
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The classical Caccioppoli inequality on a cube

Helper of `LocalProjection.Stmt`.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace HDHC.Plane.P9

/-- The entries of a field are essentially bounded on a bounded set. -/
theorem memLp_top_entry (a : CoeffSpace 2) {V : Set (Vec 2)} (hV : Bornology.IsBounded V)
    (hVm : MeasurableSet V) (i j : Fin 2) :
    MemLp (fun x => a.field x i j) ∞ (volume.restrict V) := by
  obtain ⟨R, hR⟩ := hV.subset_ball (0 : Vec 2)
  obtain ⟨lam, Lam, -, -, hell⟩ := a.2 (max R 1) (lt_max_of_lt_right one_pos)
  refine memLp_top_of_bound ?_ Lam ?_
  · exact ((continuous_id.matrix_elem i j).comp_aestronglyMeasurable
      a.1.aestronglyMeasurable).restrict
  · filter_upwards [ae_restrict_of_ae hell, ae_restrict_mem hVm] with x hx hxV
    exact IsEllipticMatrix.abs_entry_le
      (hx (Metric.ball_subset_ball (le_max_left _ _) (hR hxV))) i j

/-- The flux of a square integrable gradient is square integrable on a bounded set. -/
theorem memLp_flux (a : CoeffSpace 2) {V : Set (Vec 2)} (hV : Bornology.IsBounded V)
    (hVm : MeasurableSet V) {g : Vec 2 → Vec 2}
    (hg : ∀ j, MemLp (fun x => g x j) 2 (volume.restrict V)) (i : Fin 2) :
    MemLp (fun x => matVecMul (a.field x) (g x) i) 2 (volume.restrict V) := by
  have h : ∀ j : Fin 2, MemLp (fun x => a.field x i j * g x j) 2 (volume.restrict V) :=
    fun j => (memLp_top_entry a hV hVm i j).fun_mul (hg j)
  exact memLp_finsetSum _ fun j _ => h j

/-- The pointwise inequality of the Caccioppoli argument: `z` is the cutoff, `d` its gradient,
`g` the gradient of the solution and `u` its value. -/
theorem caccioppoli_pointwise {lam Lam M : ℝ} {A : Mat 2} (hA : IsEllipticMatrix lam Lam A)
    {g d : Vec 2} {z u : ℝ} (hd : ∀ i, |d i| ≤ M) :
    lam / 2 * (z ^ 2 * vecNormSq g) ≤
      vecDot (matVecMul A g) (fun i => z ^ 2 * g i + u * (2 * z * d i)) +
        32 * Lam ^ 2 * M ^ 2 / lam * u ^ 2 := by
  have hlam : 0 < lam := hA.1
  have hLam : 0 ≤ Lam := hlam.le.trans hA.2.1
  have hM : 0 ≤ M := (abs_nonneg _).trans (hd 0)
  have hN : vecNormSq g = g 0 ^ 2 + g 1 ^ 2 := by
    simp [vecNormSq, vecDot, Fin.sum_univ_two, sq]
  have h1 : lam * vecNormSq g ≤ vecDot (matVecMul A g) g := by
    refine (hA.2.2.1 g).trans (le_of_eq ?_)
    simp only [vecDot]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  set S : ℝ := |g 0| + |g 1| with hS
  have hS0 : 0 ≤ S := by positivity
  have h2 : |vecDot (matVecMul A g) d| ≤ 2 * Lam * M * S := by
    have h3 : ∀ i, |matVecMul A g i| ≤ Lam * S := by
      intro i
      have e : matVecMul A g i = A i 0 * g 0 + A i 1 * g 1 := by
        simp [matVecMul, Fin.sum_univ_two]
      rw [e, hS, mul_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
        exact mul_le_mul_of_nonneg_right (hA.abs_entry_le _ _) (abs_nonneg _)
    have h4 : ∀ i, |matVecMul A g i * d i| ≤ Lam * S * M := by
      intro i
      rw [abs_mul]
      exact mul_le_mul (h3 i) (hd i) (abs_nonneg _) (mul_nonneg hLam hS0)
    simp only [vecDot, Fin.sum_univ_two]
    refine (abs_add_le _ _).trans ((add_le_add (h4 0) (h4 1)).trans (le_of_eq ?_))
    ring
  have e : vecDot (matVecMul A g) (fun i => z ^ 2 * g i + u * (2 * z * d i)) =
      z ^ 2 * vecDot (matVecMul A g) g + 2 * z * u * vecDot (matVecMul A g) d := by
    simp only [vecDot, Fin.sum_univ_two]
    ring
  have h5 : |2 * z * u * vecDot (matVecMul A g) d| ≤ 4 * Lam * M * (|z| * S) * |u| := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    refine le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) (le_of_eq (by ring))
  have h6 : S ^ 2 ≤ 2 * vecNormSq g := by
    rw [hN, hS]
    nlinarith [sq_nonneg (|g 0| - |g 1|), sq_abs (g 0), sq_abs (g 1)]
  have h7 : 4 * Lam * M * (|z| * S) * |u| ≤
      lam / 4 * (|z| * S) ^ 2 + 32 * Lam ^ 2 * M ^ 2 / lam * |u| ^ 2 := by
    rw [← sub_nonneg]
    have : lam / 4 * (|z| * S) ^ 2 + 32 * Lam ^ 2 * M ^ 2 / lam * |u| ^ 2 -
        4 * Lam * M * (|z| * S) * |u| =
        ((lam * (|z| * S) - 8 * Lam * M * |u|) ^ 2 + (8 * Lam * M * |u|) ^ 2) / (4 * lam) := by
      field_simp
      ring
    rw [this]
    positivity
  have h8 : (|z| * S) ^ 2 ≤ z ^ 2 * (2 * vecNormSq g) := by
    rw [mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
  have h9 := mul_le_mul_of_nonneg_left h8 (show (0 : ℝ) ≤ lam / 4 by positivity)
  have h10 := mul_le_mul_of_nonneg_left h1 (sq_nonneg z)
  rw [sq_abs] at h7
  rw [e]
  have h11 := (abs_le.1 h5).1
  nlinarith

/-- Caccioppoli with an explicit cutoff `ζ`. -/
theorem integral_cutoff_grad_le (a : CoeffSpace 2) {V : Set (Vec 2)}
    (hV : Homogenization.IsOpenBoundedConvexDomain V) (hVb : Bornology.IsBounded V)
    {lam Lam M : ℝ} (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volume.restrict V, IsEllipticMatrix lam Lam (a.field x))
    (w : H1Function V) (hw : IsWeakSol a.field V w.grad) {ζ : Vec 2 → ℝ}
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) (hζs : tsupport ζ ⊆ V)
    (hd : ∀ x i, |fderiv ℝ ζ x (Pi.single i 1)| ≤ M) :
    ∫ x in V, ζ x ^ 2 * vecNormSq (w.grad x) ≤
      64 * Lam ^ 2 * M ^ 2 / lam ^ 2 * ∫ x in V, w.toFun x ^ 2 := by
  have hVm : MeasurableSet V := hV.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict V) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hVb.measure_lt_top⟩
  set φ : Vec 2 → ℝ := fun x => ζ x ^ 2 with hφdef
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hζ.pow 2
  have hφc : HasCompactSupport φ := hζc.comp_left (g := fun t : ℝ => t ^ 2) (zero_pow two_ne_zero)
  have hφs : tsupport φ ⊆ V := by
    refine subset_trans (closure_mono fun x hx => ?_) hζs
    exact fun h => hx (by simp [hφdef, h])
  have hdφ : ∀ x i, (fderiv ℝ φ x) (Homogenization.basisVec i) =
      2 * ζ x * fderiv ℝ ζ x (Pi.single i 1) := by
    intro x i
    have h1 := (hζ.differentiable (by simp) x).hasFDerivAt.pow 2
    rw [hφdef, h1.fderiv]
    change (2 • ζ x ^ (2 - 1)) • fderiv ℝ ζ x (Pi.single i 1) = _
    simp
  obtain ⟨v, hv⟩ := Homogenization.memH10_mul_of_contDiff_hasCompactSupport hV hφ hφc hφs
    w.toLib.memH1
  set v' := w.toLib.mulContDiffHasCompactSupport hφ hφc with hv'
  have hgrad : ∀ i : Fin 2, (fun x => v.toH1Function.grad x i) =ᵐ[volume.restrict V]
      fun x => v'.grad x i := by
    intro i
    have h1 : IntegrableOn (fun x => v.toH1Function.grad x i) V :=
      (v.toH1Function.gradMemL2 i).integrable one_le_two
    have h2 : IntegrableOn (fun x => v'.grad x i) V := (v'.gradMemL2 i).integrable one_le_two
    refine Homogenization.HasWeakPartialDerivOn.ae_eq hV.isOpen h1.locallyIntegrableOn
      h2.locallyIntegrableOn (v.toH1Function.hasWeakGradient i) ?_
    have e : v.toH1Function.toFun = v'.toFun := by
      rw [hv, hv', Homogenization.H1Function.mulContDiffHasCompactSupport_toFun]
    rw [e]
    exact v'.hasWeakGradient i
  have hF : MemLp (fun x => matVecMul (a.field x) (w.grad x)) 2 (volume.restrict V) :=
    MemLp.of_eval fun i => memLp_flux a hVb hVm w.gradMemL2 i
  have h0 := P2.setIntegral_vecDot_H10_grad_eq_zero hF hw v
  have hGv : ∀ᵐ x ∂volume.restrict V, v.toH1Function.grad x =
      fun i => ζ x ^ 2 * w.grad x i + w.toFun x * (2 * ζ x * fderiv ℝ ζ x (Pi.single i 1)) := by
    filter_upwards [ae_all_iff.2 hgrad] with x hx
    funext i
    rw [hx i, hv', Homogenization.H1Function.mulContDiffHasCompactSupport_grad]
    change φ x * w.grad x i + w.toFun x * (fderiv ℝ φ x) (Homogenization.basisVec i) = _
    rw [hdφ]
  have hint : Integrable (fun x => vecDot (matVecMul (a.field x) (w.grad x))
      (v.toH1Function.grad x)) (volume.restrict V) :=
    P2.integrable_vecDot_of_memLp hF (MemLp.of_eval v.toH1Function.gradMemL2)
  have hu2 : Integrable (fun x => w.toFun x ^ 2) (volume.restrict V) := w.memL2.integrable_sq
  have hg2 : Integrable (fun x => vecNormSq (w.grad x)) (volume.restrict V) :=
    P2.integrable_vecDot_of_memLp (MemLp.of_eval w.gradMemL2) (MemLp.of_eval w.gradMemL2)
  have hzg : Integrable (fun x => ζ x ^ 2 * vecNormSq (w.grad x)) (volume.restrict V) := by
    obtain ⟨B, hB⟩ := hφc.exists_bound_of_continuous hφ.continuous
    exact hg2.bdd_mul (c := B) hφ.continuous.aestronglyMeasurable (ae_of_all _ fun x => hB x)
  have hmono : ∫ x in V, lam / 2 * (ζ x ^ 2 * vecNormSq (w.grad x)) ≤
      ∫ x in V, (vecDot (matVecMul (a.field x) (w.grad x)) (v.toH1Function.grad x) +
        32 * Lam ^ 2 * M ^ 2 / lam * w.toFun x ^ 2) := by
    refine integral_mono_ae (hzg.const_mul _) (hint.add (hu2.const_mul _)) ?_
    filter_upwards [hell, hGv] with x hx hxv
    rw [hxv]
    exact caccioppoli_pointwise hx (hd x)
  rw [integral_add hint (hu2.const_mul _), h0, zero_add, integral_const_mul,
    integral_const_mul] at hmono
  have h2 : (0 : ℝ) < 2 / lam := by positivity
  have h3 := mul_le_mul_of_nonneg_left hmono h2.le
  have e1 : 2 / lam * (lam / 2 * ∫ x in V, ζ x ^ 2 * vecNormSq (w.grad x)) =
      ∫ x in V, ζ x ^ 2 * vecNormSq (w.grad x) := by
    field_simp
  have e2 : 2 / lam * (32 * Lam ^ 2 * M ^ 2 / lam * ∫ x in V, w.toFun x ^ 2) =
      64 * Lam ^ 2 * M ^ 2 / lam ^ 2 * ∫ x in V, w.toFun x ^ 2 := by
    field_simp
    ring
  rwa [e1, e2] at h3

/-! ## Concentric cubes -/

/-- The closed cube with the center of `Q` and the side `θ` times that of `Q`. -/
def closedShrink (Q : Cube 2) (θ : ℝ) : Set (Vec 2) :=
  univ.pi fun i => Icc (Q.center i - θ * Q.side / 2) (Q.center i + θ * Q.side / 2)

theorem isCompact_closedShrink (Q : Cube 2) (θ : ℝ) : IsCompact (closedShrink Q θ) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem closedShrink_subset {Q : Cube 2} (hQ : 0 < Q.side) {θ θ' : ℝ} (h : θ < θ') :
    closedShrink Q θ ⊆ (⟨Q.center, θ' * Q.side⟩ : Cube 2).toSet := by
  intro x hx i
  have h1 := hx i (mem_univ i)
  have h2 := mul_lt_mul_of_pos_right h hQ
  change Q.center i - θ' * Q.side / 2 < x i ∧ x i < Q.center i + θ' * Q.side / 2
  constructor <;> linarith [h1.1, h1.2]

theorem toSet_shrink_subset (Q : Cube 2) (θ : ℝ) :
    (⟨Q.center, θ * Q.side⟩ : Cube 2).toSet ⊆ closedShrink Q θ := fun _ hx i _ =>
  ⟨(hx i).1.le, (hx i).2.le⟩

theorem closedShrink_subset_toSet {Q : Cube 2} (hQ : 0 < Q.side) {θ : ℝ} (h : θ < 1) :
    closedShrink Q θ ⊆ Q.toSet := by
  have := closedShrink_subset hQ h
  rwa [one_mul] at this

/-- Every compact subset of an open cube is in a closed concentric cube of smaller side. -/
theorem exists_subset_closedShrink {Q : Cube 2} (hQ : 0 < Q.side) {K : Set (Vec 2)}
    (hK : IsCompact K) (hKQ : K ⊆ Q.toSet) : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ K ⊆ closedShrink Q θ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 2, by norm_num, by norm_num, empty_subset _⟩
  have hc : Continuous fun x : Vec 2 => max |x 0 - Q.center 0| |x 1 - Q.center 1| := by
    fun_prop
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
  set m := max |z 0 - Q.center 0| |z 1 - Q.center 1| with hm
  have hm2 : m < Q.side / 2 := by
    refine max_lt ?_ ?_ <;> rw [abs_lt]
    · have := hKQ hz 0
      constructor <;> linarith [this.1, this.2]
    · have := hKQ hz 1
      constructor <;> linarith [this.1, this.2]
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨(2 * m / Q.side + 1) / 2, by positivity, ?_, fun x hx i _ => ?_⟩
  · have : 2 * m / Q.side < 1 := by
      rw [div_lt_one hQ]
      linarith
    linarith
  have e : (2 * m / Q.side + 1) / 2 * Q.side = m + Q.side / 2 := by
    field_simp
  have h1 : |x i - Q.center i| ≤ m := by
    have h2 : max |x 0 - Q.center 0| |x 1 - Q.center 1| ≤ m := hmax hx
    fin_cases i
    · exact (le_max_left _ _).trans h2
    · exact (le_max_right _ _).trans h2
  have h3 := abs_le.1 h1
  rw [e]
  constructor <;> linarith [h3.1, h3.2]

/-- **Caccioppoli.** For a compact `K` in the open cube `Q` there are an intermediate cube `V`,
with compact closure in `Q`, and `C` with `∫_K |∇w|² ≤ C ∫_V w²` for all solutions `w` in `V`. -/
theorem exists_caccioppoli (a : CoeffSpace 2) {Q : Cube 2} (hQ : 0 < Q.side) {K : Set (Vec 2)}
    (hK : IsCompact K) (hKQ : K ⊆ Q.toSet) :
    ∃ (V L : Set (Vec 2)) (C : ℝ), IsOpen V ∧ IsCompact L ∧ K ⊆ V ∧ V ⊆ L ∧ L ⊆ Q.toSet ∧
      0 ≤ C ∧ ∀ w : H1Function V, IsWeakSol a.field V w.grad →
        ∫ x in K, vecNormSq (w.grad x) ≤ C * ∫ x in V, w.toFun x ^ 2 := by
  obtain ⟨θ, hθ0, hθ1, hKθ⟩ := exists_subset_closedShrink hQ hK hKQ
  set θ₁ : ℝ := (2 * θ + 1) / 3 with hθ₁
  set θ₂ : ℝ := (θ + 2) / 3 with hθ₂
  have h01 : θ < θ₁ := by rw [hθ₁]; linarith
  have h12 : θ₁ < θ₂ := by rw [hθ₁, hθ₂]; linarith
  have h2 : θ₂ < 1 := by rw [hθ₂]; linarith
  set W : Cube 2 := ⟨Q.center, θ₁ * Q.side⟩ with hW
  set V : Cube 2 := ⟨Q.center, θ₂ * Q.side⟩ with hVdef
  have hV0 : 0 < V.side := mul_pos (by linarith) hQ
  have hdom : Homogenization.IsOpenBoundedConvexDomain V.toSet := (V.domain hV0).isDomain
  have hdisj : Disjoint W.toSetᶜ (closedShrink Q θ) :=
    disjoint_compl_left_iff_subset.2 (closedShrink_subset hQ h01)
  obtain ⟨ζ, hζ, hrange, h0, h1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    W.isOpen.isClosed_compl (isCompact_closedShrink Q θ).isClosed hdisj
  have hsupp : Function.support ζ ⊆ W.toSet := by
    intro x hx
    by_contra hcon
    exact hx ((h0 x).1 hcon)
  have htsupp : tsupport ζ ⊆ closedShrink Q θ₁ :=
    closure_minimal (hsupp.trans (toSet_shrink_subset Q θ₁))
      (isCompact_closedShrink Q θ₁).isClosed
  have hζc : HasCompactSupport ζ :=
    (isCompact_closedShrink Q θ₁).of_isClosed_subset (isClosed_tsupport ζ) htsupp
  have hζs : tsupport ζ ⊆ V.toSet := htsupp.trans (closedShrink_subset hQ h12)
  have hζ' : ContDiff ℝ (⊤ : ℕ∞) ζ := hζ
  obtain ⟨M, hM⟩ := (hζc.fderiv ℝ).exists_bound_of_continuous
    (hζ'.continuous_fderiv (by simp))
  have hd : ∀ x (i : Fin 2), |fderiv ℝ ζ x (Pi.single i 1)| ≤ M := by
    intro x i
    have h3 := (fderiv ℝ ζ x).le_opNorm (Pi.single i 1)
    rw [Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h3
    exact h3.trans (hM x)
  obtain ⟨lam, Lam, hlam, -, hell⟩ := a.exists_elliptic V
  refine ⟨V.toSet, closedShrink Q θ₂, 64 * Lam ^ 2 * M ^ 2 / lam ^ 2, V.isOpen,
    isCompact_closedShrink Q θ₂, ?_, toSet_shrink_subset Q θ₂, closedShrink_subset_toSet hQ h2,
    by positivity, fun w hw => ?_⟩
  · exact hKθ.trans (closedShrink_subset hQ (h01.trans h12))
  have hKV : K ⊆ V.toSet := hKθ.trans (closedShrink_subset hQ (h01.trans h12))
  have h3 := integral_cutoff_grad_le a hdom V.isBounded hlam hell w hw hζ' hζc hζs hd
  refine le_trans ?_ h3
  have hg2 : Integrable (fun x => vecNormSq (w.grad x)) (volume.restrict V.toSet) :=
    P2.integrable_vecDot_of_memLp (MemLp.of_eval w.gradMemL2) (MemLp.of_eval w.gradMemL2)
  have hzg : Integrable (fun x => ζ x ^ 2 * vecNormSq (w.grad x)) (volume.restrict V.toSet) := by
    refine hg2.bdd_mul (c := 1) (hζ'.continuous.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have h4 := hrange (mem_range_self x)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ h4.1 h4.2
  have e : ∫ x in K, vecNormSq (w.grad x) = ∫ x in K, ζ x ^ 2 * vecNormSq (w.grad x) := by
    refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
    rw [(h1 x).1 (hKθ hx), one_pow, one_mul]
  rw [e]
  exact setIntegral_mono_set hzg
    (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _)) hKV.eventuallyLE

end HDHC.Plane.P9
