module

public import HDHC.Statements.Compact.KernelDerivative
public import HDHC.Proofs.Compact.SmoothedGradient.Geometry
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The derivatives of the mean of the cell step function

Helpers for `SmoothedGradient.Stmt`: the mean of `b` is smooth, a component of `∂^α_{rA} A ∇P b` is
`-∫ b ∂_{Ae} Ψ` for a rescaled derivative `Ψ` of the bump, and the bounds for `Ψ`. The identity
`∂_L^α P^χ_L = P^{∂^α χ}_L` is `KernelDerivative`, taken as a hypothesis.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.CompactK10

open CompactK2

variable {d n : ℕ}

/-! ## The cell step function -/

theorem measurable_cellStep (v : Contact d n → ℝ) : Measurable (cellStep v) := by
  have h1 : Measurable (cellIndex (d := d)) :=
    Measurable.of_eval fun i =>
      (show Measurable fun y : Vec d => y i + 1 / 2 from
        (measurable_pi_apply i).add_const _).floor
  exact (measurable_of_countable fun z => areaMean (cellVolt v z)).comp h1

theorem locallyIntegrable_cellStep (v : Contact d n → ℝ) : LocallyIntegrable (cellStep v) := by
  rw [MeasureTheory.locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hfin : (cellIndex '' K).Finite := by
    have h1 : cellIndex '' K ⊆ Set.pi Set.univ fun _ : Fin d =>
        Set.Icc ⌊-R + 1 / 2⌋ ⌊R + 1 / 2⌋ := by
      rintro z ⟨y, hy, rfl⟩ i _
      have h3 := mem_closedBall_zero_iff.1 (hR hy)
      have h4 := abs_le.1 ((norm_le_pi_norm y i).trans h3)
      exact ⟨Int.floor_mono (by linarith [h4.1]), Int.floor_mono (by linarith [h4.2])⟩
    exact (Set.Finite.pi fun _ => Set.finite_Icc _ _).subset h1
  obtain ⟨M, hM⟩ := (hfin.image fun z => |areaMean (cellVolt v z)|).bddAbove
  refine IntegrableOn.of_bound hK.measure_lt_top
    (measurable_cellStep v).aestronglyMeasurable M ?_
  refine (ae_restrict_iff' hK.measurableSet).2 (Filter.Eventually.of_forall fun y hy => ?_)
  exact hM ⟨cellIndex y, ⟨y, hy, rfl⟩, rfl⟩

/-! ## The mean is smooth -/

theorem contDiff_comp_inv_mulVec {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (M : Mat d) :
    ContDiff ℝ ∞ fun w => f (M *ᵥ w) :=
  hf.comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).contDiff

theorem hasCompactSupport_comp_inv_mulVec {f : Vec d → ℝ} (hf : HasCompactSupport f) {L : Mat d}
    (hL : L.det ≠ 0) : HasCompactSupport fun w => f (L⁻¹ *ᵥ w) := by
  have hK : IsCompact ((fun w => L *ᵥ w) '' tsupport f) :=
    hf.isCompact.image (Matrix.mulVecLin L).continuous_of_finiteDimensional
  refine HasCompactSupport.intro hK fun z hz => ?_
  refine image_eq_zero_of_notMem_tsupport fun h => hz ⟨L⁻¹ *ᵥ z, h, ?_⟩
  exact mulVec_inv_mulVec hL z

theorem contDiff_kernelMean {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : HasCompactSupport χ)
    {L : Mat d} (hL : L.det ≠ 0) {g : Vec d → ℝ} (hg : LocallyIntegrable g) :
    ContDiff ℝ ∞ (kernelMean χ L g) := by
  set κ : Vec d → ℝ := fun w => L.det⁻¹ * χ (L⁻¹ *ᵥ w) with hκ
  have h1 : ContDiff ℝ ∞ κ := contDiff_const.mul (contDiff_comp_inv_mulVec hχ L⁻¹)
  have h2 : HasCompactSupport κ := (hasCompactSupport_comp_inv_mulVec hχs hL).mul_left
  have h3 : kernelMean χ L g =
      MeasureTheory.convolution g κ (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext x
    rw [convolution_def, kernelMean]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul, ContinuousLinearMap.mul_apply', hκ, mul_comm (g y)]
  rw [h3]
  exact h2.contDiff_convolution_right _ hg h1

/-! ## Derivatives -/

theorem coordDeriv_one_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (j : Fin k → Fin d) (f : Vec d → V) (x : Vec d) :
    coordDeriv 1 j f x = iteratedFDeriv ℝ k f x fun i => Pi.single (j i) 1 := by
  simp only [coordDeriv, one_mulVec, iteratedFDeriv_comp_add_left, add_zero]

theorem contDiff_coordDeriv_one' {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) {k : ℕ}
    (j : Fin k → Fin d) : ContDiff ℝ ∞ (coordDeriv 1 j χ) := by
  have h : coordDeriv 1 j χ = fun x => iteratedFDeriv ℝ k χ x fun i => Pi.single (j i) 1 :=
    funext fun x => coordDeriv_one_apply j χ x
  rw [h]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Vec d) ℝ
    fun i => Pi.single (j i) 1).contDiff.comp (hχ.iteratedFDeriv_right (i := k) (m := ∞) le_rfl)

theorem coordDeriv_clm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (c : V →L[ℝ] W) (L : Mat d) {k : ℕ}
    (j : Fin k → Fin d) {f : Vec d → V} (hf : ContDiff ℝ ∞ f) (x : Vec d) :
    coordDeriv L j (fun y => c (f y)) x = c (coordDeriv L j f x) := by
  have hg : ContDiff ℝ ∞ fun w : Vec d => f (x + L *ᵥ w) :=
    hf.comp (contDiff_const.add
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin L)).contDiff)
  have h := c.iteratedFDeriv_comp_left (hg.contDiffAt (x := 0)) (i := k)
    (by exact_mod_cast le_top)
  change (iteratedFDeriv ℝ k (c ∘ fun w => f (x + L *ᵥ w)) 0) _ = _
  rw [h]
  rfl

/-- The derivative in the direction `L e` is the last index. -/
theorem coordDeriv_snoc (L : Mat d) {k : ℕ} (j : Fin k → Fin d) (e : Fin d) {g : Vec d → ℝ}
    (hg : ContDiff ℝ ∞ g) (x : Vec d) :
    coordDeriv L (Fin.snoc j e) g x =
      coordDeriv L j (fun y => fderiv ℝ g y (L *ᵥ Pi.single e 1)) x := by
  set M : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (Matrix.mulVecLin L) with hM
  set h : Vec d → ℝ := fun w => g (x + L *ᵥ w) with hh
  have hhd : ContDiff ℝ ∞ h := hg.comp (contDiff_const.add M.contDiff)
  have h1 : (fun w : Vec d => fderiv ℝ g (x + L *ᵥ w) (L *ᵥ Pi.single e 1)) =
      fun w => fderiv ℝ h w (Pi.single e 1) := by
    funext w
    have h2 : HasFDerivAt h ((fderiv ℝ g (x + L *ᵥ w)).comp M) w := by
      have h3 : HasFDerivAt (fun w => x + L *ᵥ w) M w := M.hasFDerivAt.const_add x
      exact ((hg.differentiable (by simp)) _).hasFDerivAt.comp w h3
    rw [h2.fderiv]
    rfl
  have h4 : (fun i => Pi.single (M := fun _ : Fin d => ℝ)
    (Fin.snoc (α := fun _ => Fin d) j e i) 1) =
      (Fin.snoc (α := fun _ => Vec d) (fun i => Pi.single (j i) 1) (Pi.single e 1) :
        Fin (k + 1) → Vec d) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]
    | cast i => simp only [Fin.snoc_castSucc]
  unfold coordDeriv
  rw [h1, h4, iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last,
    iteratedFDeriv_clm_apply_const_apply (n := ∞) (hhd.fderiv_right (by simp))
      (by exact_mod_cast le_top)]

/-- A directional derivative commutes with the iterated derivatives. -/
theorem iteratedFDeriv_fderiv_apply_comm (m : ℕ) {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f)
    (v : Vec d) (u : Fin m → Vec d) (x : Vec d) :
    iteratedFDeriv ℝ m (fun y => fderiv ℝ f y v) x u =
      fderiv ℝ (fun y => iteratedFDeriv ℝ m f y u) x v := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hdv : ContDiff ℝ ∞ fun y => fderiv ℝ f y v :=
      (hf.fderiv_right (by simp)).clm_apply contDiff_const
    have key : ∀ (F : Vec d → ℝ), ContDiff ℝ ∞ F → ∀ (y : Vec d),
        iteratedFDeriv ℝ (m + 1) F y u =
          fderiv ℝ (fun z => iteratedFDeriv ℝ m F z (Fin.tail u)) y (u 0) := by
      intro F hF y
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m F) y :=
        (hF.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top m)) y
      rw [iteratedFDeriv_succ_apply_left, fderiv_continuousMultilinear_apply_const_apply hd]
    set g : Vec d → ℝ := fun z => iteratedFDeriv ℝ m f z (Fin.tail u) with hg
    have hgd : ContDiff ℝ ∞ g :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Vec d) ℝ (Fin.tail u)).contDiff.comp
        (hf.iteratedFDeriv_right (i := m) (m := ∞) le_rfl)
    have h1 : (fun z => iteratedFDeriv ℝ m (fun y => fderiv ℝ f y v) z (Fin.tail u)) =
        fun z => fderiv ℝ g z v := funext fun z => ih (Fin.tail u) z
    have h2 : (fun y => iteratedFDeriv ℝ (m + 1) f y u) = fun y => fderiv ℝ g y (u 0) :=
      funext fun y => key f hf y
    rw [key _ hdv, h1, h2]
    have h3 : ∀ a b : Vec d,
      fderiv ℝ (fun z => fderiv ℝ g z a) x b = fderiv ℝ (fderiv ℝ g) x b a := by
      intro a b
      have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
        ((hgd.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
      rw [fderiv_clm_apply hd (differentiableAt_const a)]
      simp
    rw [h3, h3]
    exact ((hgd.contDiffAt (x := x)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)) (u 0) v

/-- `∂_e ∂^j χ` is the derivative of `χ` with the indices `(j, e)`. -/
theorem coordDeriv_one_snoc {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) {k : ℕ} (j : Fin k → Fin d)
    (e : Fin d) (u : Vec d) :
    coordDeriv 1 (Fin.snoc j e) χ u = fderiv ℝ (coordDeriv 1 j χ) u (Pi.single e 1) := by
  have h : coordDeriv 1 j χ = fun x => iteratedFDeriv ℝ k χ x fun i => Pi.single (j i) 1 :=
    funext fun x => coordDeriv_one_apply j χ x
  rw [coordDeriv_snoc 1 j e hχ, coordDeriv_one_apply, one_mulVec,
    iteratedFDeriv_fderiv_apply_comm k hχ, h]

/-- `∂_L^α P^χ_L b = P^{∂^α χ}_L b` for the scalar step function `b`. -/
theorem coordDeriv_kernelMean_scalar (hK : KernelDerivative.Stmt) (hd : 1 ≤ d) {χ : Vec d → ℝ}
    (hχ : IsBump χ) (hχs : HasCompactSupport χ) {L : Mat d} (hL : L.PosDef) {g : Vec d → ℝ}
    (hg : LocallyIntegrable g) {k : ℕ} (j : Fin k → Fin d) (x : Vec d) :
    coordDeriv L j (kernelMean χ L g) x = kernelMean (coordDeriv 1 j χ) L g x := by
  set i₀ : Fin d := ⟨0, hd⟩
  set e₀ : Vec d := Pi.single i₀ 1 with he₀
  have hmean : ∀ φ : Vec d → ℝ, kernelMean φ L (fun y => g y • e₀) =
      fun x => kernelMean φ L g x • e₀ := by
    intro φ
    funext x
    simp only [kernelMean, smul_smul, smul_eq_mul]
    rw [integral_smul_const]
  have hge : LocallyIntegrable fun y => g y • e₀ := by
    rw [MeasureTheory.locallyIntegrable_iff]
    exact fun K hK => (hg.integrableOn_isCompact hK).smul_const e₀
  have h := (hK d χ hd hχ.contDiff hχs hχ.support).1 L _ hL hge k j x
  rw [hmean, hmean] at h
  have h1 := coordDeriv_clm (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₀) L j
    (contDiff_kernelMean hχ.contDiff hχs hL.det_pos.ne' hg) x
  change coordDeriv L j (fun y => kernelMean χ L g y • e₀) x =
    coordDeriv L j (kernelMean χ L g) x • e₀ at h1
  rw [h1] at h
  have h2 := congrFun h i₀
  simpa [he₀] using h2

/-! ## The test function -/

/-- `Ψ(y) = (det L)⁻¹ φ(L⁻¹(x - y))`. -/
noncomputable def testFun (φ : Vec d → ℝ) (L : Mat d) (x y : Vec d) : ℝ :=
  L.det⁻¹ * φ (L⁻¹ *ᵥ (x - y))

theorem contDiff_testFun {φ : Vec d → ℝ} (hφ : ContDiff ℝ ∞ φ) (L : Mat d) (x : Vec d) :
    ContDiff ℝ ∞ (testFun φ L x) :=
  contDiff_const.mul ((contDiff_comp_inv_mulVec hφ L⁻¹).comp (contDiff_const.sub contDiff_id))

theorem tsupport_testFun_subset {φ : Vec d → ℝ} (hφ : tsupport φ ⊆ ellipsoid 0 1) {L : Mat d}
    (hL : L.det ≠ 0) (x : Vec d) :
    tsupport (testFun φ L x) ⊆ ellipsoid x ((1 : ℝ) • L) := by
  intro y hy
  have h1 : L⁻¹ *ᵥ (x - y) ∈ tsupport φ := by
    have hc : Continuous fun y : Vec d => L⁻¹ *ᵥ (x - y) :=
      (Matrix.mulVecLin L⁻¹).continuous_of_finiteDimensional.comp
        (continuous_const.sub continuous_id)
    have h2 : tsupport (testFun φ L x) ⊆ (fun y => L⁻¹ *ᵥ (x - y)) ⁻¹' tsupport φ := by
      refine closure_minimal (fun z hz => ?_) ((isClosed_tsupport _).preimage hc)
      exact subset_tsupport φ (right_ne_zero_of_mul hz)
    exact h2 hy
  obtain ⟨w, hw, h⟩ := hφ h1
  rw [one_mulVec, zero_add] at h
  rw [mem_ellipsoid_smul_iff hL one_pos, ← neg_sub, mulVec_neg, eLen_neg, h,
    eLen_lt_iff zero_le_one, one_pow]
  exact hw

theorem hasCompactSupport_testFun {φ : Vec d → ℝ} (hφ : tsupport φ ⊆ ellipsoid 0 1) {L : Mat d}
    (hL : L.det ≠ 0) (x : Vec d) : HasCompactSupport (testFun φ L x) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
    ((isBounded_ellipsoid x _).subset (tsupport_testFun_subset hφ hL x))

theorem fderiv_testFun {φ : Vec d → ℝ} (hφ : ContDiff ℝ ∞ φ) (L : Mat d) (x y w : Vec d) :
    fderiv ℝ (testFun φ L x) y w =
      -(L.det⁻¹ * fderiv ℝ φ (L⁻¹ *ᵥ (x - y)) (L⁻¹ *ᵥ w)) := by
  set M : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (Matrix.mulVecLin L⁻¹) with hM
  have h1 : HasFDerivAt (fun y => L⁻¹ *ᵥ (x - y)) (M.comp (-ContinuousLinearMap.id ℝ (Vec d))) y :=
    M.hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
  have h2 := (((hφ.differentiable (by simp)) _).hasFDerivAt.comp y h1).const_mul L.det⁻¹
  have h3 : HasFDerivAt (testFun φ L x) _ y := h2
  rw [h3.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    _root_.neg_apply, ContinuousLinearMap.id_apply, smul_eq_mul, map_neg, mul_neg]
  rfl

theorem abs_testFun_sub_le {φ : Vec d → ℝ} (hφ : ContDiff ℝ ∞ φ) {M : ℝ}
    (hM : ∀ u, ‖fderiv ℝ φ u‖ ≤ M) {L : Mat d} (hL : 0 < L.det) {ρ : ℝ} (hρ : 0 < ρ)
    (hLρ : HasRadiusGE L ρ) (x y z : Vec d) :
    |testFun φ L x y - testFun φ L x z| ≤ L.det⁻¹ * (M * (eLen (y - z) / ρ)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
    (fun u _ => (hφ.differentiable (by simp)) u) (fun u _ => hM u) convex_univ
    (Set.mem_univ (L⁻¹ *ᵥ (x - z))) (Set.mem_univ (L⁻¹ *ᵥ (x - y)))
  rw [testFun, testFun, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hL)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hL.le)
  rw [Real.norm_eq_abs] at hlip
  refine hlip.trans (mul_le_mul_of_nonneg_left ?_ hM0)
  have h1 : L⁻¹ *ᵥ (x - y) - L⁻¹ *ᵥ (x - z) = -(L⁻¹ *ᵥ (y - z)) := by
    rw [← mulVec_sub, ← mulVec_neg]; congr 1; abel
  rw [h1, norm_neg]
  exact (norm_le_eLen _).trans (eLen_inv_mulVec_le_div hρ hLρ hL.ne' _)

theorem continuous_coordDeriv (L : Mat d) {i : ℕ} (j : Fin i → Fin d) {f : Vec d → ℝ}
    (hf : ContDiff ℝ ∞ f) : Continuous (coordDeriv L j f) := by
  set M : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (Matrix.mulVecLin L) with hM
  have h1 : coordDeriv L j f = fun y =>
      iteratedFDeriv ℝ i f y fun q => L *ᵥ Pi.single (j q) 1 := by
    funext y
    have h2 := M.iteratedFDeriv_comp_right (f := fun q => f (y + q))
      (hf.comp (contDiff_const.add contDiff_id)) (0 : Vec d) (i := i) (by exact_mod_cast le_top)
    have h3 : coordDeriv L j f y = iteratedFDeriv ℝ i ((fun q => f (y + q)) ∘ M) 0
        (fun q => Pi.single (j q) 1) := rfl
    rw [h3, h2, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_comp_add_left, map_zero, add_zero]
    rfl
  rw [h1]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => Vec d) ℝ
    fun q => L *ᵥ Pi.single (j q) 1).continuous.comp
      (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top))

/-- The derivatives of `Ψ` in the coordinates `s L`, `s ≤ 1`, are bounded by those of `φ`. -/
theorem abs_coordDeriv_testFun_le {φ : Vec d → ℝ} (hφ : ContDiff ℝ ∞ φ) {L : Mat d}
    (hL : 0 < L.det) {s M : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {i : ℕ} (j : Fin i → Fin d)
    (hM : ∀ u, ‖iteratedFDeriv ℝ i φ u‖ ≤ M) (x y : Vec d) :
    |coordDeriv (s • L) j (testFun φ L x) y| ≤ L.det⁻¹ * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set u₀ := L⁻¹ *ᵥ (x - y) with hu₀
  have h1 : (fun w : Vec d => testFun φ L x (y + (s • L) *ᵥ w)) =
      L.det⁻¹ • fun w : Vec d => (fun v => φ (u₀ + v))
        ((ContinuousLinearMap.lsmul ℝ ℝ (-s) : Vec d →L[ℝ] Vec d) w) := by
    funext w
    have h2 : L⁻¹ *ᵥ (x - (y + (s • L) *ᵥ w)) = u₀ + (-s) • w := by
      rw [hu₀, ← sub_sub, mulVec_sub, smul_mulVec, mulVec_smul,
        inv_mulVec_mulVec hL.ne', neg_smul, sub_eq_add_neg]
    simp only [testFun, h2, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.lsmul_apply]
  have h3 : ContDiff ℝ ∞ fun v => φ (u₀ + v) := hφ.comp (contDiff_const.add contDiff_id)
  have h6 : ContDiffAt ℝ i (fun w : Vec d => (fun v => φ (u₀ + v))
      ((ContinuousLinearMap.lsmul ℝ ℝ (-s) : Vec d →L[ℝ] Vec d) w)) 0 :=
    (h3.comp (ContinuousLinearMap.contDiff _)).contDiffAt.of_le (by exact_mod_cast le_top)
  unfold coordDeriv
  rw [h1, iteratedFDeriv_const_smul_apply h6, _root_.smul_apply, smul_eq_mul,
    abs_mul, abs_of_pos (inv_pos.2 hL)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hL.le)
  have h4 := (ContinuousLinearMap.lsmul ℝ ℝ (-s) : Vec d →L[ℝ] Vec d).iteratedFDeriv_comp_right
    h3 (0 : Vec d) (i := i) (by exact_mod_cast le_top)
  change |(iteratedFDeriv ℝ i ((fun v => φ (u₀ + v)) ∘
    (ContinuousLinearMap.lsmul ℝ ℝ (-s) : Vec d →L[ℝ] Vec d)) 0) _| ≤ M
  rw [h4, ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left,
    ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have h5 : ∏ k : Fin i, ‖(ContinuousLinearMap.lsmul ℝ ℝ (-s) : Vec d →L[ℝ] Vec d)
      (Pi.single (j k) 1)‖ ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => ?_
    rw [ContinuousLinearMap.lsmul_apply, norm_smul, norm_neg, Real.norm_of_nonneg hs,
      Pi.norm_single, norm_one, mul_one]
    exact hs1
  refine (mul_le_mul (hM _) h5 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM0).trans ?_
  rw [mul_one]

/-! ## A component of `∂^α_{rA} A ∇P b` -/

theorem coordDeriv_one_eq {χ : Vec d → ℝ} {k : ℕ} (j : Fin k → Fin d) :
    coordDeriv 1 j χ = fun x => iteratedFDeriv ℝ k χ x fun i => Pi.single (j i) 1 :=
  funext fun x => coordDeriv_one_apply j χ x

theorem tsupport_coordDeriv_one_subset {χ : Vec d → ℝ} {k : ℕ} (j : Fin k → Fin d) :
    tsupport (coordDeriv 1 j χ) ⊆ tsupport χ := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport χ)
  refine support_iteratedFDeriv_subset (𝕜 := ℝ) (f := χ) k (fun h => hx ?_ : x ∈ Function.support _)
  rw [coordDeriv_one_apply, h]
  rfl

/-- The finitely many derivatives of the bump that are used are bounded. -/
theorem exists_bound_coordDeriv {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : HasCompactSupport χ)
    (k h : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ i ≤ k, ∀ j : Fin i → Fin d, ∀ i' ≤ h, ∀ u,
      ‖iteratedFDeriv ℝ i' (coordDeriv 1 j χ) u‖ ≤ M := by
  have h1 : ∀ (i : ℕ) (j : Fin i → Fin d) (i' : ℕ), ∃ M : ℝ, 0 ≤ M ∧
      ∀ u, ‖iteratedFDeriv ℝ i' (coordDeriv 1 j χ) u‖ ≤ M := by
    intro i j i'
    have hs : HasCompactSupport (coordDeriv 1 j χ) :=
      hχs.of_isClosed_subset (isClosed_tsupport _) (tsupport_coordDeriv_one_subset j)
    obtain ⟨M, hM⟩ := ((contDiff_coordDeriv_one' hχ j).continuous_iteratedFDeriv
      (m := i') (by exact_mod_cast le_top)).bounded_above_of_compact_support (hs.iteratedFDeriv i')
    exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩
  choose B hB0 hB using h1
  refine ⟨∑ i ∈ Finset.range (k + 1), ∑ j : Fin i → Fin d, ∑ i' ∈ Finset.range (h + 1), B i j i',
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun i' _ => hB0 i j i', fun i hi j i' hi' u => (hB i j i' u).trans ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun i' _ => hB0 i j i') (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun i' _ => hB0 i j i')
    (Finset.mem_univ j))
  exact Finset.single_le_sum (fun i' _ => hB0 i j i') (Finset.mem_range.2 (Nat.lt_succ_of_le hi'))

/-- `(∂^α_{rA} A ∇P b)_e = -∫ b ∂_{Ae} Ψ`, with `Ψ` the rescaled `∂^α χ`. -/
theorem coordDeriv_smoothed (hK : KernelDerivative.Stmt) (hd : 1 ≤ d) {χ : Vec d → ℝ}
    (hχ : IsBump χ) (hχs : HasCompactSupport χ) {A : Mat d} (hAs : Aᵀ = A) {r : ℝ} (hr : r ≠ 0)
    (hL : (r • A).PosDef) (v : Contact d n → ℝ) {k : ℕ} (j : Fin k → Fin d) (y : Vec d)
    (e : Fin d) :
    coordDeriv (r • A) j
        (fun y' => A *ᵥ vecGrad (kernelMean χ (r • A) (cellStep v)) y') y e =
      -∫ y', cellStep v y' *
        fderiv ℝ (testFun (coordDeriv 1 j χ) (r • A) y) y' (A *ᵥ Pi.single e 1) := by
  have hdet : (r • A).det ≠ 0 := hL.det_pos.ne'
  have hb := locallyIntegrable_cellStep v
  set P := kernelMean χ (r • A) (cellStep v) with hPdef
  have hP : ContDiff ℝ ∞ P := contDiff_kernelMean hχ.contDiff hχs hdet hb
  set L := r • A with hLdef
  set w := A *ᵥ (Pi.single e 1 : Vec d) with hw
  have hLw : L *ᵥ (Pi.single e 1 : Vec d) = r • w := by rw [hLdef, smul_mulVec]
  have hcomp : ∀ g : Vec d, (A *ᵥ g) e = ∑ i, g i * w i := by
    intro g
    rw [hw]
    change ∑ i, A e i * g i = ∑ i, g i * (A *ᵥ (Pi.single e 1 : Vec d)) i
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : A e i = A i e := by
      conv_rhs => rw [← hAs]
      rfl
    rw [mulVec_single_one, Matrix.col_apply, h1, mul_comm]
  have hgrad : ∀ y', (A *ᵥ vecGrad P y') e = r⁻¹ * fderiv ℝ P y' (L *ᵥ Pi.single e 1) := by
    intro y'
    rw [hcomp, hLw, map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
    conv_rhs => rw [show w = ∑ i, w i • (Pi.single i 1 : Vec d) by
      funext q
      simp [Finset.sum_apply, Pi.single_apply], map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  have hPd : ContDiff ℝ ∞ fun y' => fderiv ℝ P y' (L *ᵥ Pi.single e 1) :=
    (hP.fderiv_right (by simp)).clm_apply contDiff_const
  have hvec : ContDiff ℝ ∞ fun y' => A *ᵥ vecGrad P y' := by
    refine contDiff_pi.2 fun i => ?_
    have h1 : (fun y' => (A *ᵥ vecGrad P y') i) =
        fun y' => ∑ q, A i q * fderiv ℝ P y' (Pi.single q 1) := rfl
    rw [h1]
    exact ContDiff.sum fun q _ =>
      contDiff_const.mul ((hP.fderiv_right (by simp)).clm_apply contDiff_const)
  have h1 := coordDeriv_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) e) L j
    hvec y
  simp only [ContinuousLinearMap.proj_apply] at h1
  rw [← h1]
  simp only [hgrad]
  have h2 := coordDeriv_clm (ContinuousLinearMap.mul ℝ ℝ r⁻¹) L j hPd y
  simp only [ContinuousLinearMap.mul_apply'] at h2
  rw [h2, ← coordDeriv_snoc L j e hP, hPdef,
    coordDeriv_kernelMean_scalar hK hd hχ hχs hL hb (Fin.snoc j e) y]
  unfold kernelMean
  rw [← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y' => ?_)
  have h3 : L⁻¹ *ᵥ w = r⁻¹ • Pi.single e 1 := by
    have h4 : w = L *ᵥ (r⁻¹ • Pi.single e 1) := by
      rw [mulVec_smul, hLw, smul_smul, inv_mul_cancel₀ hr, one_smul]
    rw [h4, inv_mulVec_mulVec hdet]
  simp only [smul_eq_mul]
  rw [coordDeriv_one_snoc hχ.contDiff, fderiv_testFun (contDiff_coordDeriv_one' hχ.contDiff j), h3,
    map_smul, smul_eq_mul]
  ring

end HDHC.CompactK10
