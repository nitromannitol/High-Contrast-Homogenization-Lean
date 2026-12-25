module

public import HDHC.Proofs.Cell.BoxPoincare.Grid
public import HDHC.Proofs.Cell.BoxPoincare.Limits
public import HDHC.Statements.Cell.TraceExists
public import Homogenization.Sobolev.MatchedPair.ScaledPoincare

/-!
# Poincaré, face means and traces on one cube

Helper file of `HDHC.BoxPoincare.proof_of`: the Poincaré inequality on a cube (library), Green's
formula with an affine weight, the identity for the means on two neighboring cubes, and the
trace-Poincaré inequality on a face of a cube that lies on the boundary of the box.
-/

public section

open MeasureTheory Filter Topology

namespace HDHC

namespace BoxPoincare

variable {d : ℕ}

theorem cube_nondegenerate {Q : Cube d} (hQ : 0 < Q.side) : Q.toBox.IsNondegenerate := fun i => by
  simp only [Cube.toBox]; linarith

theorem volume_real_cube {Q : Cube d} (hQ : 0 < Q.side) :
    volume.real Q.toSet = Q.side ^ d := by
  rw [measureReal_def, Q.volume_toSet, ENNReal.toReal_pow, ENNReal.toReal_ofReal hQ.le]

instance isFiniteMeasure_restrict_cube (Q : Cube d) :
    IsFiniteMeasure (volume.restrict Q.toSet) :=
  ⟨by rw [Measure.restrict_apply_univ, ← Cube.toBox_toSet]; exact Q.toBox.volume_ne_top.lt_top⟩

theorem integrableOn_cube_of_continuous (Q : Cube d) {f : Vec d → ℝ} (hf : Continuous f) :
    IntegrableOn f Q.toSet := by
  refine (hf.continuousOn.integrableOn_compact Q.toBox.isCompact_closedSet).mono_set ?_
  rw [← Cube.toBox_toSet]
  exact Q.toBox.toSet_subset_closedSet

/-! ## Poincaré -/

/-- The constant of the Poincaré inequality on cubes. -/
@[expose] noncomputable def poincareConst (d : ℕ) : ℝ :=
  d * Homogenization.unitMeanZeroPoincareConst d ^ 2

theorem poincareConst_nonneg (d : ℕ) : 0 ≤ poincareConst d := by
  unfold poincareConst; positivity

private theorem toReal_eLpNorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← Lp.norm_toLp f hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, sq]

theorem cube_poincare {Q : Cube d} (hQ : 0 < Q.side) (u : H1Function Q.toSet) :
    ∫ x in Q.toSet, (u.toFun x - volumeAverage Q.toSet u.toFun) ^ 2 ≤
      poincareConst d * Q.side ^ 2 * ∫ x in Q.toSet, vecNormSq (u.grad x) := by
  have hset : Q.toSet = Homogenization.axisCube Q.toBox.lo Q.side := by
    ext x
    simp only [Cube.toSet, Homogenization.axisCube, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Ioo, Set.mem_ofPred_eq, Cube.toBox]
    refine forall_congr' fun i => ?_
    have h : Q.center i - Q.side / 2 + Q.side = Q.center i + Q.side / 2 := by ring
    rw [h]
  set c := volumeAverage Q.toSet u.toFun with hc
  have key : ∀ (S : Set (Vec d)) (v : H1Function S) (_ : S = Homogenization.axisCube
      Q.toBox.lo Q.side), (eLpNorm (fun x => v.toFun x - volumeAverage S v.toFun) 2
        (volume.restrict S)).toReal ≤ Homogenization.unitMeanZeroPoincareConst d * Q.side *
          ∑ i, (eLpNorm (fun x => v.grad x i) 2 (volume.restrict S)).toReal := by
    rintro S v rfl
    have h := Homogenization.scaled_meanZero_poincare Q.toBox.lo hQ v.toLib
    refine le_trans (le_of_eq ?_) h
    congr 2
  have h := key Q.toSet u hset
  have hm : MemLp (fun x => u.toFun x - c) 2 (volume.restrict Q.toSet) :=
    u.memL2.sub (memLp_const c)
  set G := ∑ i, (eLpNorm (fun x => u.grad x i) 2 (volume.restrict Q.toSet)).toReal with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hG2 : G ^ 2 ≤ d * ∫ x in Q.toSet, vecNormSq (u.grad x) := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i => (eLpNorm (fun x => u.grad x i) 2 (volume.restrict Q.toSet)).toReal)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    refine h1.trans (le_of_eq ?_)
    have h2 : ∫ x in Q.toSet, vecNormSq (u.grad x) =
        ∑ i, ∫ x in Q.toSet, u.grad x i ^ 2 := by
      rw [← integral_finsetSum]
      · simp only [vecNormSq, vecDot, sq]
      · exact fun i _ => (u.gradMemL2 i).integrable_sq
    rw [h2]
    congr 1
    exact Finset.sum_congr rfl fun i _ => toReal_eLpNorm_sq (u.gradMemL2 i)
  rw [← toReal_eLpNorm_sq hm]
  calc (eLpNorm (fun x => u.toFun x - c) 2 (volume.restrict Q.toSet)).toReal ^ 2
      ≤ (Homogenization.unitMeanZeroPoincareConst d * Q.side * G) ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg h 2
    _ = Homogenization.unitMeanZeroPoincareConst d ^ 2 * Q.side ^ 2 * G ^ 2 := by ring
    _ ≤ Homogenization.unitMeanZeroPoincareConst d ^ 2 * Q.side ^ 2 *
          (d * ∫ x in Q.toSet, vecNormSq (u.grad x)) :=
        mul_le_mul_of_nonneg_left hG2 (by positivity)
    _ = _ := by unfold poincareConst; ring

/-! ## Green's formula with an affine weight -/

/-- The affine weight that vanishes on the face of `Q` opposite to `(i, s)`. -/
@[expose] noncomputable def faceWeight (Q : Cube d) (i : Fin d) (s : Bool) (x : Vec d) : ℝ :=
  x i - (if s then Q.toBox.lo i else Q.toBox.hi i)

theorem continuous_faceWeight (Q : Cube d) (i : Fin d) (s : Bool) :
    Continuous (faceWeight Q i s) := (continuous_apply i).sub continuous_const

theorem abs_faceWeight_le {Q : Cube d} (i : Fin d) (s : Bool) {x : Vec d} (hx : x ∈ Q.toSet) :
    |faceWeight Q i s x| ≤ Q.side := by
  have h := hx i
  unfold faceWeight
  rw [abs_le]
  cases s <;> simp only [Cube.toBox, Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

theorem side_mul_integral_boxFace {Q : Cube d} (hQ : 0 < Q.side) (i : Fin d) (s : Bool)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    Q.side * ∫ x, ψ x ∂boxFace Q.toBox i s =
      ∫ x in Q.toSet, (ψ x + faceWeight Q i s x * fderiv ℝ ψ x (Pi.single i 1)) := by
  set t : ℝ := if s then Q.toBox.lo i else Q.toBox.hi i with ht
  set F : Vec d → ℝ := fun x => (x i - t) * ψ x with hF
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hFd : ∀ x, HasFDerivAt F ((x i - t) • fderiv ℝ ψ x +
      ψ x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x := fun x =>
    ((hasFDerivAt_apply (𝕜 := ℝ) i x).sub_const t).mul (hψd x).hasFDerivAt
  have hderiv : ∀ x, fderiv ℝ F x (Pi.single i 1) =
      ψ x + faceWeight Q i s x * fderiv ℝ ψ x (Pi.single i 1) := fun x => by
    rw [(hFd x).fderiv]
    simp [faceWeight, ← ht, add_comm]
  have hcont : Continuous fun x => ψ x + faceWeight Q i s x * fderiv ℝ ψ x (Pi.single i 1) :=
    hψ.continuous.add ((continuous_faceWeight Q i s).mul
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const))
  have h := integral_partialDeriv (cube_nondegenerate hQ) i (F := F)
    (((continuous_apply i).sub continuous_const).mul hψ.continuous).continuousOn
    (fun x _ => (hFd x).differentiableAt)
    (by simp only [hderiv]; rw [Cube.toBox_toSet]; exact integrableOn_cube_of_continuous Q hcont)
  simp only [hderiv] at h
  rw [Cube.toBox_toSet] at h
  rw [h]
  have hface : ∀ τ : ℝ, ∫ x, F x ∂Q.toBox.faceMeasure i τ =
      (τ - t) * ∫ x, ψ x ∂Q.toBox.faceMeasure i τ := fun τ => by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Q.toBox.ae_faceMeasure i τ] with x hx
    simp only [hF, hx.1]
  rw [hface, hface]
  have hlen : Q.toBox.hi i - Q.toBox.lo i = Q.side := by simp only [Cube.toBox]; ring
  unfold boxFace
  cases s <;> simp only [ht, Bool.false_eq_true, ↓reduceIte, sub_self, zero_mul, sub_zero,
    zero_sub]
  · rw [← neg_mul, neg_sub, hlen]
  · rw [hlen]

/-- A smooth function on a face of a cube. -/
theorem side_mul_integral_boxFace_sq_le {Q : Cube d} (hQ : 0 < Q.side) (i : Fin d) (s : Bool)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ 1 φ) (κ : ℝ) :
    Q.side * ∫ x, (φ x - κ) ^ 2 ∂boxFace Q.toBox i s ≤
      2 * (∫ x in Q.toSet, (φ x - κ) ^ 2) +
        Q.side ^ 2 * ∫ x in Q.toSet, fderiv ℝ φ x (Pi.single i 1) ^ 2 := by
  have hψ : ContDiff ℝ 1 fun x => (φ x - κ) ^ 2 := (hφ.sub contDiff_const).pow 2
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hder : ∀ x, fderiv ℝ (fun x => (φ x - κ) ^ 2) x (Pi.single i 1) =
      2 * (φ x - κ) * fderiv ℝ φ x (Pi.single i 1) := fun x => by
    have h := (((hφd x).hasFDerivAt.sub_const κ).pow 2).fderiv
    rw [h]
    simp
  have hcφ : Continuous fun x => (φ x - κ) ^ 2 := hψ.continuous
  have hcd : Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 := (integrableOn_cube_of_continuous Q hcφ).const_mul 2
  have i2 := (integrableOn_cube_of_continuous Q (hcd.pow 2)).const_mul (Q.side ^ 2)
  rw [side_mul_integral_boxFace hQ i s hψ, ← integral_const_mul, ← integral_const_mul]
  refine le_trans ?_ (le_of_eq (integral_add i1 i2))
  refine setIntegral_mono_on ?_ (i1.add i2) (Cube.isOpen Q).measurableSet fun x hx => ?_
  · simp only [hder]
    refine integrableOn_cube_of_continuous Q (hcφ.add ((continuous_faceWeight Q i s).mul ?_))
    exact (continuous_const.mul (hφ.continuous.sub continuous_const)).mul hcd
  · rw [hder]
    have h1 := abs_faceWeight_le i s hx
    have h2 : faceWeight Q i s x ^ 2 ≤ Q.side ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (fderiv ℝ φ x (Pi.single i 1)))
    nlinarith only [h3, sq_nonneg (φ x - κ - faceWeight Q i s x * fderiv ℝ φ x (Pi.single i 1))]

/-! ## Neighboring cubes -/

private theorem boxFace_neighbor {Q Q' : Cube d} {i : Fin d} (hside : Q'.side = Q.side)
    (hc : ∀ k, Q'.center k = Q.center k + if k = i then Q.side else 0) :
    boxFace Q'.toBox i false = boxFace Q.toBox i true := by
  have h1 : Q'.toBox.lo i = Q.toBox.hi i := by
    simp only [Cube.toBox, hc i, hside, ↓reduceIte]; ring
  have h2 : Q'.toBox.faceBase i = Q.toBox.faceBase i := by
    unfold Box.faceBase
    refine Set.pi_congr rfl fun k _ => ?_
    have hk : (k : Fin d) ≠ i := k.2
    simp only [Cube.toBox, hc, hk, ↓reduceIte, add_zero, hside]
  unfold boxFace Box.faceMeasure
  simp only [Bool.false_eq_true, ↓reduceIte, h1, h2]

/-- The difference of the integrals of `u` over two neighboring cubes of the same side. -/
theorem neighbor_identity {O : Box d} (hO : O.IsNondegenerate) (u : H1Function O.toSet)
    {Q Q' : Cube d} (hQ : 0 < Q.side) {i : Fin d} (hside : Q'.side = Q.side)
    (hc : ∀ k, Q'.center k = Q.center k + if k = i then Q.side else 0)
    (hsub : Q.toSet ⊆ O.toSet) (hsub' : Q'.toSet ⊆ O.toSet) :
    (∫ x in Q'.toSet, u.toFun x) - ∫ x in Q.toSet, u.toFun x =
      (∫ x in Q.toSet, faceWeight Q i true x * u.grad x i) -
        ∫ x in Q'.toSet, faceWeight Q' i false x * u.grad x i := by
  obtain ⟨φ, hφ, h0, h1⟩ := exists_smooth_approx hO u
  have hQ' : 0 < Q'.side := hside ▸ hQ
  have hφ1 : ∀ n, ContDiff ℝ 1 (φ n) := fun n => (hφ n).of_le (by exact_mod_cast le_top)
  have hcd : ∀ n, Continuous fun x => fderiv ℝ (φ n) x (Pi.single i 1) := fun n =>
    ((hφ1 n).continuous_fderiv (by simp)).clm_apply continuous_const
  have key : ∀ (R : Cube d), 0 < R.side → R.toSet ⊆ O.toSet → ∀ s : Bool,
      Tendsto (fun n => ∫ x in R.toSet,
        (φ n x + faceWeight R i s x * fderiv ℝ (φ n) x (Pi.single i 1))) atTop
        (𝓝 ((∫ x in R.toSet, u.toFun x) + ∫ x in R.toSet, faceWeight R i s x * u.grad x i)) := by
    intro R _ hR s
    have hle : volume.restrict R.toSet ≤ volume.restrict O.toSet := Measure.restrict_mono hR le_rfl
    have hw : MemLp (faceWeight R i s) 2 (volume.restrict R.toSet) := by
      rw [← Cube.toBox_toSet]
      exact R.toBox.memLp_of_continuous (continuous_faceWeight R i s)
    have hφm : ∀ n, MemLp (φ n) 2 (volume.restrict R.toSet) := fun n => by
      rw [← Cube.toBox_toSet]; exact R.toBox.memLp_of_continuous (hφ1 n).continuous
    have hdm : ∀ n, MemLp (fun x => fderiv ℝ (φ n) x (Pi.single i 1)) 2
        (volume.restrict R.toSet) := fun n => by
      rw [← Cube.toBox_toSet]; exact R.toBox.memLp_of_continuous (hcd n)
    have t0 := tendsto_integral_mul_of_L2 (μ := volume.restrict R.toSet) hφm
      (u.memL2.mono_measure hle)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le)
        fun n => eLpNorm_mono_measure _ hle) (memLp_const (1 : ℝ))
    have t1 := tendsto_integral_mul_of_L2 (μ := volume.restrict R.toSet) hdm
      ((u.gradMemL2 i).mono_measure hle)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1 i) (fun _ => bot_le)
        fun n => eLpNorm_mono_measure _ hle) hw
    simp only [mul_one] at t0
    have t2 := t0.add t1
    have e : (∫ x in R.toSet, u.grad x i * faceWeight R i s x) =
        ∫ x in R.toSet, faceWeight R i s x * u.grad x i := by
      simp only [mul_comm]
    rw [e] at t2
    refine t2.congr fun n => ?_
    rw [integral_add (integrableOn_cube_of_continuous R (hφ1 n).continuous)
      (integrableOn_cube_of_continuous R (f := fun x => faceWeight R i s x *
        fderiv ℝ (φ n) x (Pi.single i 1)) ((continuous_faceWeight R i s).mul (hcd n)))]
    simp only [mul_comm]
  have a := key Q hQ hsub true
  have b := key Q' hQ' hsub' false
  have hab : ∀ n, (∫ x in Q.toSet,
      (φ n x + faceWeight Q i true x * fderiv ℝ (φ n) x (Pi.single i 1))) =
      ∫ x in Q'.toSet,
        (φ n x + faceWeight Q' i false x * fderiv ℝ (φ n) x (Pi.single i 1)) := fun n => by
    rw [← side_mul_integral_boxFace hQ i true (hφ1 n),
      ← side_mul_integral_boxFace hQ' i false (hφ1 n), boxFace_neighbor hside hc, hside]
  have h := tendsto_nhds_unique (a.congr hab) b
  linarith

/-! ## The trace on a face -/

/-- On a face of a cube `Q ⊆ O` that lies on `∂O`, the trace of `u ∈ H¹(O)` is close to the mean of
`u` on `Q`. -/
theorem trace_poincare (hT : TraceExists.Stmt) {O : Box d} (hO : O.IsNondegenerate)
    {u : H1Function O.toSet} {g : Vec d → ℝ} (hg : IsTrace O u g) {Q : Cube d} (hQ : 0 < Q.side)
    (hsub : Q.toSet ⊆ O.toSet) {i : Fin d} {s : Bool} (hface : boxFace Q.toBox i s ≤ O.surface) :
    ∫ x, (g x - volumeAverage Q.toSet u.toFun) ^ 2 ∂boxFace Q.toBox i s ≤
      (2 * poincareConst d + 1) * Q.side * ∫ x in Q.toSet, vecNormSq (u.grad x) := by
  obtain ⟨φ, hφ, h0, h1⟩ := exists_smooth_approx hO u
  have hφ1 : ∀ n, ContDiff ℝ 1 (φ n) := fun n => (hφ n).of_le (by exact_mod_cast le_top)
  have hcd : ∀ n i, Continuous fun x => fderiv ℝ (φ n) x (Pi.single i 1) := fun n i =>
    ((hφ1 n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hle : volume.restrict Q.toSet ≤ volume.restrict O.toSet := Measure.restrict_mono hsub le_rfl
  have hQle : ∀ {f : ℕ → Vec d → ℝ}, Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict O.toSet))
      atTop (𝓝 0) → Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict Q.toSet)) atTop (𝓝 0) :=
    fun h => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      fun n => eLpNorm_mono_measure _ hle
  have hφm : ∀ (R : Box d) n, MemLp (φ n) 2 (volume.restrict R.toSet) := fun R n =>
    R.memLp_of_continuous (hφ1 n).continuous
  have hφQ : ∀ n, MemLp (φ n) 2 (volume.restrict Q.toSet) := fun n => by
    rw [← Cube.toBox_toSet]; exact hφm _ n
  -- the traces of the approximations converge
  obtain ⟨c, hc⟩ := (hT d O hO).2
  set w : ℕ → H1Function O.toSet := fun n => (H1Function.ofSmooth hO (hφ n)).comb u (-1) with hw
  have hwfun : ∀ n x, (w n).toFun x = φ n x - u.toFun x := fun n x => by
    change φ n x + -1 * u.toFun x = _
    ring
  have hwgrad : ∀ n x i, (w n).grad x i = fderiv ℝ (φ n) x (Pi.single i 1) - u.grad x i := by
    intro n x i
    change fderiv ℝ (φ n) x (Pi.single i 1) + -1 * u.grad x i = _
    ring
  have htr : ∀ n, IsTrace O (w n) (fun x => φ n x - g x) := fun n => by
    have h := (isTrace_ofSmooth hO (hφ n)).comb hO hg (-1)
    simpa only [neg_one_mul, ← sub_eq_add_neg] using h
  have hzero : ∀ {f : ℕ → Vec d → ℝ} (hf : ∀ n, MemLp (f n) 2 (volume.restrict O.toSet)),
      Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict O.toSet)) atTop (𝓝 0) →
        Tendsto (fun n => ∫ x in O.toSet, f n x ^ 2) atTop (𝓝 0) := by
    intro f hf h
    have := tendsto_integral_sq_of_L2 (μ := volume.restrict O.toSet) hf
      (MemLp.zero : MemLp (0 : Vec d → ℝ) 2 _) (by simpa using h)
    simpa using this
  have hA : Tendsto (fun n => ∫ x in O.toSet, (w n).toFun x ^ 2) atTop (𝓝 0) :=
    hzero (fun n => (w n).memL2) (h0.congr fun n =>
      congrArg (fun f => eLpNorm f 2 (volume.restrict O.toSet)) (funext fun x => (hwfun n x).symm))
  have hB : Tendsto (fun n => ∫ x in O.toSet, vecNormSq ((w n).grad x)) atTop (𝓝 0) := by
    have h2 : ∀ n, (∫ x in O.toSet, vecNormSq ((w n).grad x)) =
        ∑ j, ∫ x in O.toSet, (w n).grad x j ^ 2 := fun n => by
      rw [← integral_finsetSum]
      · simp only [vecNormSq, vecDot, sq]
      · exact fun j _ => ((w n).gradMemL2 j).integrable_sq
    have h3 := tendsto_finsetSum Finset.univ fun j _ =>
      hzero (fun n => (w n).gradMemL2 j) ((h1 j).congr fun n =>
        congrArg (fun f => eLpNorm f 2 (volume.restrict O.toSet))
          (funext fun x => (hwgrad n x j).symm))
    rw [Finset.sum_const_zero] at h3
    simpa only [h2] using h3
  have hsurf : Tendsto (fun n => eLpNorm (fun x => φ n x - g x) 2 O.surface) atTop (𝓝 0) := by
    have hm : ∀ n, MemLp (fun x => φ n x - g x) 2 O.surface := fun n => (htr n).memL2
    have hsq : Tendsto (fun n => ∫ x, (φ n x - g x) ^ 2 ∂O.surface) atTop (𝓝 0) := by
      have h2 := (hA.add hB).const_mul c
      rw [add_zero, mul_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
        (fun n => integral_nonneg fun _ => sq_nonneg _) fun n => ?_
      have := hc (w n) _ (htr n) 1 one_pos le_rfl
      simpa only [inv_one, one_mul] using this
    have h3 := (hsq.sqrt)
    rw [Real.sqrt_zero] at h3
    have h4 := ENNReal.tendsto_ofReal h3
    rw [ENNReal.ofReal_zero] at h4
    refine h4.congr fun n => ?_
    have h5 : (eLpNorm (fun x => φ n x - g x) 2 O.surface).toReal =
        √(∫ x, (φ n x - g x) ^ 2 ∂O.surface) := by
      rw [← toReal_eLpNorm_sq (hm n), Real.sqrt_sq ENNReal.toReal_nonneg]
    rw [← h5, ENNReal.ofReal_toReal (hm n).eLpNorm_ne_top]
  -- the means converge
  set mn : ℕ → ℝ := fun n => volumeAverage Q.toSet (φ n) with hmn
  set m := volumeAverage Q.toSet u.toFun with hm
  have hmean : Tendsto mn atTop (𝓝 m) := by
    have t0 := tendsto_integral_mul_of_L2 (μ := volume.restrict Q.toSet) hφQ
      (u.memL2.mono_measure hle) (hQle h0) (memLp_const (1 : ℝ))
    simp only [mul_one] at t0
    exact t0.const_mul _
  -- the inequality for the approximations
  have hsmooth : ∀ n, ∫ x, (φ n x - mn n) ^ 2 ∂boxFace Q.toBox i s ≤
      (2 * poincareConst d + 1) * Q.side *
        ∫ x in Q.toSet, vecNormSq (fun j => fderiv ℝ (φ n) x (Pi.single j 1)) := by
    intro n
    set v : H1Function Q.toSet := H1Function.ofSmooth (cube_nondegenerate hQ) (hφ n)
    have hP : ∫ x in Q.toSet, (φ n x - mn n) ^ 2 ≤ poincareConst d * Q.side ^ 2 *
        ∫ x in Q.toSet, vecNormSq (fun j => fderiv ℝ (φ n) x (Pi.single j 1)) :=
      cube_poincare hQ v
    have hF := side_mul_integral_boxFace_sq_le hQ i s (hφ1 n) (mn n)
    set D := ∫ x in Q.toSet, vecNormSq (fun j => fderiv ℝ (φ n) x (Pi.single j 1))
    have hD : ∫ x in Q.toSet, fderiv ℝ (φ n) x (Pi.single i 1) ^ 2 ≤ D := by
      have hcont : Continuous fun x =>
          vecNormSq (fun j => fderiv ℝ (φ n) x (Pi.single j 1)) :=
        by
          unfold vecNormSq vecDot
          exact continuous_finsetSum _ fun j _ => (hcd n j).mul (hcd n j)
      refine integral_mono (integrableOn_cube_of_continuous Q ((hcd n i).pow 2))
        (integrableOn_cube_of_continuous Q hcont) fun x => ?_
      rw [sq]
      exact Finset.single_le_sum (f := fun j => fderiv ℝ (φ n) x (Pi.single j 1) *
        fderiv ℝ (φ n) x (Pi.single j 1)) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    refine le_of_mul_le_mul_left ?_ hQ
    refine hF.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hD (sq_nonneg Q.side)
    calc _ ≤ 2 * (poincareConst d * Q.side ^ 2 * D) + Q.side ^ 2 * D := by linarith
      _ = _ := by ring
  -- the limit
  have hL : Tendsto (fun n => ∫ x, (φ n x - mn n) ^ 2 ∂boxFace Q.toBox i s) atTop
      (𝓝 (∫ x, (g x - m) ^ 2 ∂boxFace Q.toBox i s)) := by
    have hφf : ∀ n, MemLp (φ n) 2 (boxFace Q.toBox i s) := fun n =>
      (Box.memLp_surface_of_continuous hO (hφ1 n).continuous).mono_measure hface
    have hgf : MemLp g 2 (boxFace Q.toBox i s) := hg.memL2.mono_measure hface
    refine tendsto_integral_sq_of_L2 (fun n => (hφf n).sub (memLp_const (mn n)))
      (hgf.sub (memLp_const m)) (tendsto_eLpNorm_sub_const hφf hgf ?_ hmean)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsurf (fun _ => bot_le)
      fun n => eLpNorm_mono_measure _ hface
  have hR : Tendsto (fun n => ∫ x in Q.toSet,
      vecNormSq (fun j => fderiv ℝ (φ n) x (Pi.single j 1))) atTop
      (𝓝 (∫ x in Q.toSet, vecNormSq (u.grad x))) := by
    have h2 : ∀ n, (∫ x in Q.toSet, vecNormSq (fun j => fderiv ℝ (φ n) x (Pi.single j 1))) =
        ∑ j, ∫ x in Q.toSet, fderiv ℝ (φ n) x (Pi.single j 1) ^ 2 := fun n => by
      rw [← integral_finsetSum]
      · simp only [vecNormSq, vecDot, sq]
      · exact fun j _ => integrableOn_cube_of_continuous Q ((hcd n j).pow 2)
    have h3 : (∫ x in Q.toSet, vecNormSq (u.grad x)) =
        ∑ j, ∫ x in Q.toSet, u.grad x j ^ 2 := by
      rw [← integral_finsetSum]
      · simp only [vecNormSq, vecDot, sq]
      · exact fun j _ => ((u.gradMemL2 j).mono_measure hle).integrable_sq
    rw [h3]
    simp only [h2]
    refine tendsto_finsetSum _ fun j _ => ?_
    refine tendsto_integral_sq_of_L2 (fun n => ?_) ((u.gradMemL2 j).mono_measure hle)
      (hQle (h1 j))
    rw [← Cube.toBox_toSet]
    exact Q.toBox.memLp_of_continuous (hcd n j)
  exact le_of_tendsto_of_tendsto' hL (hR.const_mul _) hsmooth

end BoxPoincare

end HDHC
