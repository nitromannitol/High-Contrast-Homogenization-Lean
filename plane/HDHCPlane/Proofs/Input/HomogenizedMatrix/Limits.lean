import HDHCPlane.Proofs.Cube.ProductCube
import HDHCPlane.Proofs.Input.HomogenizedMatrix.Weak
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.QuantCutoffLowerH1
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The limits of `l:abar`

Helper of `HomogenizedMatrix.Stmt`: a cutoff `η` of the unit square, the averages of `η_T` times the
gradient and the flux of a corrector over the squares of side `T = 3^k`, and the limit
(e:pl.divcurl), by the product estimate `l:prod`.
-/

open MeasureTheory Filter
open scoped Topology

namespace HDHC.Plane.P5

/-! ## The cutoff -/

/-- A smooth cutoff of the unit square which is one on the middle ninth. -/
structure Cutoff where
  η : Vec 2 → ℝ
  N : ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) η
  nonneg : ∀ x, 0 ≤ η x
  le_one : ∀ x, η x ≤ 1
  support : tsupport η ⊆ Metric.closedBall 0 (1 / 3)
  eq_one : ∀ x : Vec 2, ‖x‖ ≤ 1 / 6 → η x = 1
  one_le_N : 1 ≤ N
  deriv_le : ∀ (k : Fin 2) x, |fderiv ℝ η x (Pi.single k 1)| ≤ N
  deriv_lip : ∀ (k : Fin 2) x y,
    |fderiv ℝ η x (Pi.single k 1) - fderiv ℝ η y (Pi.single k 1)| ≤ N * ‖x - y‖

theorem nonempty_cutoff : Nonempty Cutoff := by
  let f : ContDiffBump (0 : Vec 2) := ⟨1 / 6, 1 / 3, by norm_num, by norm_num⟩
  have hs : ContDiff ℝ (⊤ : ℕ∞) f := f.contDiff
  have hc : HasCompactSupport f := f.hasCompactSupport
  have hd : ∀ k : Fin 2, ContDiff ℝ (⊤ : ℕ∞) fun x => fderiv ℝ f x (Pi.single k 1) := fun k =>
    (hs.fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_top)).clm_apply contDiff_const
  have hdc : ∀ k : Fin 2, HasCompactSupport fun x => fderiv ℝ f x (Pi.single k 1) := fun k =>
    hc.fderiv_apply ℝ (Pi.single k 1)
  have h1 : ∀ k : Fin 2, ∃ M : ℝ, ∀ x, ‖fderiv ℝ f x (Pi.single k 1)‖ ≤ M := fun k =>
    (hd k).continuous.bounded_above_of_compact_support (hdc k)
  have h2 : ∀ k : Fin 2, ∃ M : ℝ, ∀ x,
      ‖fderiv ℝ (fun y => fderiv ℝ f y (Pi.single k 1)) x‖ ≤ M := fun k =>
    ((hd k).continuous_fderiv (by simp)).bounded_above_of_compact_support ((hdc k).fderiv ℝ)
  choose M₁ h1 using h1
  choose M₂ h2 using h2
  set N : ℝ := max 1 (max (max (M₁ 0) (M₁ 1)) (max (M₂ 0) (M₂ 1))) with hN
  have hN1 : ∀ k, M₁ k ≤ N := by
    intro k
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    fin_cases k
    exacts [le_max_left _ _, le_max_right _ _]
  have hN2 : ∀ k, M₂ k ≤ N := by
    intro k
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    fin_cases k
    exacts [le_max_left _ _, le_max_right _ _]
  refine ⟨⟨f, N, hs, fun _ => f.nonneg, fun _ => f.le_one, ?_, fun x hx => ?_,
    le_max_left _ _, fun k x => ?_, fun k x y => ?_⟩⟩
  · rw [f.tsupport_eq]
  · exact f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx)
  · exact (h1 k x).trans (hN1 k)
  · rw [← Real.norm_eq_abs]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => ((hd k).differentiable (by simp)).differentiableAt)
      (fun z _ => (h2 k z).trans (hN2 k)) (Set.mem_univ y) (Set.mem_univ x)

namespace Cutoff

variable (c : Cutoff)

/-- `η_T(x) = η(x / T)`. -/
noncomputable def at_ (T : ℝ) (x : Vec 2) : ℝ := c.η (T⁻¹ • x)

/-- `∫ η`. -/
noncomputable def mass : ℝ := ∫ x, c.η x

theorem contDiff_at (T : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (c.at_ T) :=
  c.smooth.comp (contDiff_id.const_smul T⁻¹)

theorem tsupport_at {T : ℝ} (hT : 0 < T) :
    tsupport (c.at_ T) ⊆ Metric.closedBall 0 (T / 3) := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  have h : T⁻¹ • x ∈ tsupport c.η := subset_tsupport _ hx
  have h1 := c.support h
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hT.le,
    inv_mul_le_iff₀ hT] at h1
  rw [mem_closedBall_zero_iff]
  linarith

theorem closedBall_subset_square {T : ℝ} (hT : 0 < T) :
    Metric.closedBall (0 : Vec 2) (T / 3) ⊆ (square T).toSet := by
  intro x hx
  rw [mem_square]
  intro i
  have h := (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.1 hx)
  rw [Real.norm_eq_abs] at h
  linarith

theorem hasCompactSupport_at {T : ℝ} (hT : 0 < T) : HasCompactSupport (c.at_ T) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Vec 2) (T / 3)) (isClosed_tsupport _)
    (c.tsupport_at hT)

theorem isLocalTest_at {T : ℝ} (hT : 0 < T) {U : Set (Vec 2)} (hU : (square T).toSet ⊆ U) :
    IsLocalTest U (c.at_ T) :=
  ⟨c.contDiff_at T, c.hasCompactSupport_at hT,
    (c.tsupport_at hT).trans ((closedBall_subset_square hT).trans hU)⟩

theorem at_eq_zero {T : ℝ} (hT : 0 < T) {x : Vec 2} (hx : x ∉ (square T).toSet) :
    c.at_ T x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h =>
    hx (closedBall_subset_square hT (c.tsupport_at hT h))

theorem fderiv_at (T : ℝ) (x v : Vec 2) :
    fderiv ℝ (c.at_ T) x v = T⁻¹ * fderiv ℝ c.η (T⁻¹ • x) v := by
  have h1 : HasFDerivAt (fun x : Vec 2 => T⁻¹ • x) (T⁻¹ • ContinuousLinearMap.id ℝ (Vec 2)) x :=
    (hasFDerivAt_id x).const_smul T⁻¹
  have h2 := (c.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x h1
  have h3 : HasFDerivAt (c.at_ T)
      ((fderiv ℝ c.η (T⁻¹ • x)).comp (T⁻¹ • ContinuousLinearMap.id ℝ (Vec 2))) x := h2
  rw [h3.fderiv]
  simp

theorem setIntegral_at {T : ℝ} (hT : 0 < T) :
    ∫ x in (square T).toSet, c.at_ T x = T ^ 2 * c.mass := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => c.at_eq_zero hT hx, mass]
  unfold at_
  rw [Measure.integral_comp_inv_smul_of_nonneg volume c.η hT.le, Module.finrank_fin_fun,
    smul_eq_mul]

theorem volumeAverage_at {T : ℝ} (hT : 0 < T) :
    volumeAverage (square T).toSet (c.at_ T) = c.mass := by
  rw [volumeAverage, c.setIntegral_at hT, volume_square hT.le,
    inv_mul_cancel_left₀ (pow_ne_zero _ hT.ne')]

theorem integrable_eta : Integrable c.η :=
  c.smooth.continuous.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Vec 2) (1 / 3))
      (isClosed_tsupport _) c.support)

theorem mass_le_one : c.mass ≤ 1 := by
  have h1 : (1 : ℝ) ≤ 1 := le_rfl
  have h := c.setIntegral_at (one_pos)
  have e : c.at_ 1 = c.η := by
    funext x
    simp [at_]
  rw [e, one_pow, one_mul] at h
  rw [← h]
  refine (integral_mono c.integrable_eta.integrableOn
    (integrableOn_const (square 1).volume_ne_top) fun x => c.le_one x).trans (le_of_eq ?_)
  rw [setIntegral_const, measureReal_def, volume_square zero_le_one]
  simp

theorem ninth_le_mass : 1 / 9 ≤ c.mass := by
  have h : ∫ x in (square (1 / 3)).toSet, c.η x = 1 / 9 := by
    have e : ∫ x in (square (1 / 3)).toSet, c.η x =
        ∫ _ in (square (1 / 3)).toSet, (1 : ℝ) := by
      refine setIntegral_congr_fun (Cube.measurableSet _) fun x hx => c.eq_one x ?_
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      have h1 := mem_square.1 hx i
      rw [Real.norm_eq_abs]
      linarith
    rw [e, setIntegral_const, measureReal_def, volume_square (by norm_num)]
    norm_num
  rw [← h]
  exact setIntegral_le_integral c.integrable_eta (Eventually.of_forall c.nonneg)

/-! ## Norms of `η_T` -/

theorem intNorm_at_le {T : ℝ} (hT : 0 < T) {U : Set (Vec 2)} (hU : volume U ≠ ⊤)
    (hsub : (square T).toSet ⊆ U) : intNorm U (c.at_ T) ≤ T := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU
  have h0 : ∀ x ∉ (square T).toSet, c.at_ T x ^ 2 = 0 := fun x hx => by
    rw [c.at_eq_zero hT hx, zero_pow two_ne_zero]
  have e : ∫ x in U, c.at_ T x ^ 2 = ∫ x in (square T).toSet, c.at_ T x ^ 2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0 x fun h => hx (hsub h)]
  refine (Real.sqrt_le_left hT.le).2 ?_
  rw [e]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (integrableOn_const (square T).volume_ne_top (C := (1 : ℝ)))
    (Eventually.of_forall fun x => ?_)).trans (le_of_eq ?_)
  · exact pow_le_one₀ (c.nonneg _) (c.le_one _)
  · rw [setIntegral_const, measureReal_def, volume_square hT.le, smul_eq_mul, mul_one]

theorem vecNormSq_grad_at_le (T : ℝ) (x : Vec 2) :
    vecNormSq (fun k => fderiv ℝ (c.at_ T) x (Pi.single k 1)) ≤ 2 * (c.N / T) ^ 2 := by
  have h : ∀ k : Fin 2, (fderiv ℝ (c.at_ T) x (Pi.single k 1)) ^ 2 ≤ (c.N / T) ^ 2 := by
    intro k
    rw [fderiv_at, div_eq_inv_mul, mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h1 := abs_le.1 (c.deriv_le k (T⁻¹ • x))
    exact sq_le_sq' h1.1 h1.2
  have h0 := h 0
  have h1 := h 1
  simp only [vecNormSq, vecDot, Fin.sum_univ_two, ← sq]
  linarith

theorem grad_at_eq_zero {T : ℝ} (hT : 0 < T) {x : Vec 2} (hx : x ∉ (square T).toSet) :
    fderiv ℝ (c.at_ T) x = 0 :=
  fderiv_of_notMem_tsupport ℝ fun h =>
    hx (closedBall_subset_square hT (c.tsupport_at hT h))

theorem intNormVec_at_le {T : ℝ} (hT : 0 < T) {U : Set (Vec 2)} (hU : volume U ≠ ⊤)
    (hsub : (square T).toSet ⊆ U) :
    intNormVec U (fun x k => fderiv ℝ (c.at_ T) x (Pi.single k 1)) ≤ 2 * c.N := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU
  have hN : 0 ≤ c.N := zero_le_one.trans c.one_le_N
  set F : Vec 2 → ℝ := fun x => vecNormSq fun k => fderiv ℝ (c.at_ T) x (Pi.single k 1) with hF
  have h0 : ∀ x ∉ (square T).toSet, F x = 0 := fun x hx => by
    simp [hF, c.grad_at_eq_zero hT hx, vecNormSq, vecDot]
  have e : ∫ x in U, F x = ∫ x in (square T).toSet, F x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0 x fun h => hx (hsub h)]
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  change ∫ x in U, F x ≤ _
  rw [e]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => vecNormSq_nonneg _)
    (integrableOn_const (square T).volume_ne_top (C := 2 * (c.N / T) ^ 2))
    (Eventually.of_forall fun x => c.vecNormSq_grad_at_le T x)).trans ?_
  rw [setIntegral_const, measureReal_def, volume_square hT.le, smul_eq_mul]
  have e2 : T ^ 2 * (2 * (c.N / T) ^ 2) = 2 * c.N ^ 2 := by
    field_simp
  rw [e2]
  nlinarith [sq_nonneg c.N]

end Cutoff

/-! ## The data of a family of correctors on the squares -/

/-- What is used of the correctors `φ_e` of the field `𝐛`, with the matrix `b̄`, on the squares of
side `T = 3^k`. -/
structure Family (c : Cutoff) (b : CoeffSpace 2) (bbar : Mat 2) (φ : Potential) : Prop where
  isH1Loc : ∀ i, IsH1Loc Set.univ (φ.val i) (φ.grad i)
  sol : ∀ e : Vec 2, IsWeakSol b.field Set.univ fun x => e + φ.gradAt e x
  bounded : ∀ e : Vec 2, ∃ B : ℝ, ∀ᶠ k : ℕ in atTop,
    energyNorm b.field (square (3 ^ k)).toSet (fun x => e + φ.gradAt e x) ≤ B
  sublinear : ∀ e : Vec 2, Tendsto
    (fun k : ℕ => ((3 : ℝ) ^ k)⁻¹ * oscNorm (square (3 ^ k)).toSet (φ.valAt e)) atTop (𝓝 0)
  grad_tendsto : ∀ e η₀ : Vec 2, Tendsto (fun k : ℕ => volumeAverage (square (3 ^ k)).toSet
    fun x => c.at_ (3 ^ k) x * vecDot η₀ (φ.gradAt e x)) atTop (𝓝 0)
  flux_tendsto : ∀ e η₀ : Vec 2, Tendsto (fun k : ℕ => volumeAverage (square (3 ^ k)).toSet
    fun x => c.at_ (3 ^ k) x *
      vecDot η₀ (matVecMul (b.field x) (e + φ.gradAt e x) - matVecMul bbar e)) atTop (𝓝 0)

theorem tendsto_three_pow : Tendsto (fun k : ℕ => (3 : ℝ) ^ k) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

/-- The weak estimate gives the two limits. -/
theorem tendsto_of_weak (c : Cutoff) {X κ K Λ : ℝ} {q : Mat 2} (hq : IsShape q Λ) (hκ : 0 < κ)
    (hX : 0 < X) (hK : 0 ≤ K) {F : Vec 2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ r : ℝ, X ≤ r → ∀ ψ : H10Function (ellipse q 0 r),
      |∫ x in ellipse q 0 r, ψ.toFun x * F x| ≤
        K * (X / r) ^ κ * r * M *
          (intNorm (ellipse q 0 r) ψ.toFun + r * intNormVec (ellipse q 0 r) ψ.grad)) :
    Tendsto (fun k : ℕ => volumeAverage (square (3 ^ k)).toSet
      fun x => c.at_ (3 ^ k) x * F x) atTop (𝓝 0) := by
  have hN : 0 ≤ c.N := zero_le_one.trans c.one_le_N
  have h1 : Tendsto (fun k : ℕ => K * M * (1 + 2 * c.N) * (X / 3 ^ k) ^ κ) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ => X / (3 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_three_pow
    have h3 := (h2.rpow_const (Or.inr hκ.le)).const_mul (K * M * (1 + 2 * c.N))
    rwa [Real.zero_rpow hκ.ne', mul_zero] at h3
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [tendsto_three_pow.eventually_ge_atTop X] with k hk
  set T : ℝ := 3 ^ k with hT
  have hT0 : 0 < T := pow_pos three_pos _
  have hsub : (square T).toSet ⊆ ellipse q 0 T := square_subset_ellipse hq hT0
  obtain ⟨hdom, hbd⟩ := ellipse_isDomain hq T
  have hfin : volume (ellipse q 0 T) ≠ ⊤ := hbd.measure_lt_top.ne
  have h2 := h T hk (h10OfTest (c.isLocalTest_at hT0 hsub))
  change |∫ x in ellipse q 0 T, c.at_ T x * F x| ≤ K * (X / T) ^ κ * T * M *
    (intNorm (ellipse q 0 T) (c.at_ T) + T * intNormVec (ellipse q 0 T)
      (fun x k => fderiv ℝ (c.at_ T) x (Pi.single k 1))) at h2
  have h0 : ∀ x ∉ (square T).toSet, c.at_ T x * F x = 0 := fun x hx => by
    rw [c.at_eq_zero hT0 hx, zero_mul]
  have e : ∫ x in ellipse q 0 T, c.at_ T x * F x =
      ∫ x in (square T).toSet, c.at_ T x * F x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0 x fun h => hx (hsub h)]
  rw [e] at h2
  have h3 := c.intNorm_at_le hT0 hfin hsub
  have h4 := c.intNormVec_at_le hT0 hfin hsub
  have hξ : 0 ≤ (X / T) ^ κ := Real.rpow_nonneg (div_nonneg hX.le hT0.le) _
  have h5 : |∫ x in (square T).toSet, c.at_ T x * F x| ≤
      K * (X / T) ^ κ * T * M * ((1 + 2 * c.N) * T) := by
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := mul_le_mul_of_nonneg_left h4 hT0.le
    linarith
  rw [Real.norm_eq_abs, volumeAverage, volume_square hT0.le, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (T ^ 2)⁻¹), inv_mul_le_iff₀ (by positivity)]
  exact h5.trans (le_of_eq (by ring))

/-! ## The div-curl limit -/

/-- The integration by parts: `∫ η_T ∇(φ - c₀) · J = - ∫ (φ - c₀) ∇η_T · J` for a field `J`
without divergence. -/
theorem integral_cutoff_grad_eq (c : Cutoff) {T c₀ : ℝ} (hT : 0 < T)
    (w : Homogenization.H1Function (square T).toSet) {J : Vec 2 → Vec 2}
    (hJ : MemLp J 2 (volume.restrict (square T).toSet))
    (hdiv : ∀ ψ : Vec 2 → ℝ, IsLocalTest (square T).toSet ψ →
      ∫ x in (square T).toSet, vecDot (J x) (grad ψ x) = 0)
    (hc₀ : MemLp (fun x => w.toFun x - c₀) 2 (volume.restrict (square T).toSet))
    (v : Homogenization.H1Function (square T).toSet) (hv : v.toFun = fun x => w.toFun x - c₀)
    (hdv : v.grad = w.grad) :
    ∫ x in (square T).toSet, c.at_ T x * vecDot (w.grad x) (J x) =
      -∑ k : Fin 2, ∫ x in (square T).toSet,
        fderiv ℝ (c.at_ T) x (Pi.single k 1) * (w.toFun x - c₀) * J x k := by
  have hdom : Homogenization.IsOpenBoundedConvexDomain (square T).toSet := square_isDomain hT
  have htest : IsLocalTest (square T).toSet (c.at_ T) := c.isLocalTest_at hT subset_rfl
  set z := v.mulContDiffHasCompactSupportToH10 hdom htest.contDiff htest.hasCompactSupport
    htest.tsupport_subset with hz
  have h0 := P2.setIntegral_vecDot_H10_grad_eq_zero hJ hdiv z
  have hg := Homogenization.WeakPoissonEquationOn.mulContDiffHasCompactSupportToH10_grad_ae v
    hdom htest.contDiff htest.hasCompactSupport htest.tsupport_subset
  have e : (fun x => vecDot (J x) (z.toH1Function.grad x)) =ᵐ[volume.restrict (square T).toSet]
      fun x => c.at_ T x * vecDot (w.grad x) (J x) +
        ∑ k : Fin 2, fderiv ℝ (c.at_ T) x (Pi.single k 1) * (w.toFun x - c₀) * J x k := by
    filter_upwards [hg] with x hx
    rw [hz, hx, hv, hdv]
    have e1 : ∀ k : Fin 2, Homogenization.basisVec k = (Pi.single k 1 : Vec 2) := by
      intro k
      funext j
      simp [Homogenization.basisVec, Pi.single_apply]
    simp only [vecDot, Fin.sum_univ_two, e1]
    ring
  have hbdd : ∀ {g : Vec 2 → ℝ}, Continuous g → HasCompactSupport g →
      ∀ {f : Vec 2 → ℝ}, Integrable f (volume.restrict (square T).toSet) →
      Integrable (fun x => g x * f x) (volume.restrict (square T).toSet) := by
    intro g hg hgc f hf
    obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hgc
    exact hf.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hM)
  have i1 : Integrable (fun x => c.at_ T x * vecDot (w.grad x) (J x))
      (volume.restrict (square T).toSet) := by
    refine hbdd htest.contDiff.continuous htest.hasCompactSupport ?_
    have hw : MemLp w.grad 2 (volume.restrict (square T).toSet) := MemLp.of_eval w.gradMemL2
    exact P2.integrable_vecDot_of_memLp hw hJ
  have i2 : ∀ k : Fin 2, Integrable
      (fun x => fderiv ℝ (c.at_ T) x (Pi.single k 1) * (w.toFun x - c₀) * J x k)
      (volume.restrict (square T).toSet) := by
    intro k
    have h1 : Integrable (fun x => (w.toFun x - c₀) * J x k) (volume.restrict (square T).toSet) :=
      hc₀.integrable_mul (hJ.eval k)
    refine (hbdd ((htest.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
      (htest.hasCompactSupport.fderiv_apply ℝ (Pi.single k 1)) h1).congr
      (Eventually.of_forall fun x => ?_)
    ring
  have hsum := integrable_finsetSum (μ := volume.restrict (square T).toSet)
    (Finset.univ : Finset (Fin 2)) fun k _ => i2 k
  rw [integral_congr_ae e, integral_add i1 hsum, integral_finsetSum _ fun k _ => i2 k] at h0
  linarith

end HDHC.Plane.P5
