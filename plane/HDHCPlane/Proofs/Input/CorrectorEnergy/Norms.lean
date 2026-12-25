import HDHCPlane.Proofs.Cube.Caccioppoli.Translate
import HDHCPlane.Proofs.Cube.DualCube.Multiscale
import HDHCPlane.Proofs.Cube.EllipseFacts
import HDHCPlane.Defs.Data

/-!
# Norms, test functions and ellipses for `l:energy` and `l:abar`

Shared helpers of `CorrectorEnergy.Stmt` and `HomogenizedMatrix.Stmt`: the norms `‖·‖_U` on a subset
of a larger set, the energy norm and the norm of the pair, the functions `e · x + φ_e` in `H¹`, test
functions in `H¹₀`, and the ellipses between two squares.
-/

open MeasureTheory

namespace HDHC.Plane.P5

theorem vecLen_nonneg (x : Vec 2) : 0 ≤ vecLen x := Real.sqrt_nonneg _

/-! ## Averages of nonnegative functions on a subset -/

theorem volumeAverage_nonneg {U : Set (Vec 2)} {g : Vec 2 → ℝ}
    (h : ∀ᵐ x ∂volume.restrict U, 0 ≤ g x) : 0 ≤ volumeAverage U g :=
  mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg_of_ae h)

theorem volumeAverage_le_of_subset {U V : Set (Vec 2)} {g : Vec 2 → ℝ} {K : ℝ}
    (hg : IntegrableOn g V) (h0 : ∀ᵐ x ∂volume.restrict V, 0 ≤ g x) (hUV : U ⊆ V)
    (hVtop : volume V ≠ ⊤) (hU : 0 < (volume U).toReal)
    (hK : (volume V).toReal ≤ K ^ 2 * (volume U).toReal) :
    volumeAverage U g ≤ K ^ 2 * volumeAverage V g := by
  have h1 : ∫ x in U, g x ≤ ∫ x in V, g x := setIntegral_mono_set hg h0 hUV.eventuallyLE
  have h2 : 0 ≤ ∫ x in V, g x := integral_nonneg_of_ae h0
  have hV : 0 < (volume V).toReal :=
    hU.trans_le (ENNReal.toReal_mono hVtop (measure_mono hUV))
  unfold volumeAverage
  rw [inv_mul_le_iff₀ hU]
  refine h1.trans ?_
  have h3 : ∫ x in V, g x = (volume V).toReal * ((volume V).toReal⁻¹ * ∫ x in V, g x) := by
    rw [mul_inv_cancel_left₀ hV.ne']
  refine h3.le.trans ?_
  have h4 : 0 ≤ (volume V).toReal⁻¹ * ∫ x in V, g x := mul_nonneg (by positivity) h2
  refine (mul_le_mul_of_nonneg_right hK h4).trans (le_of_eq ?_)
  ring

/-! ## The norm `‖f‖_U` -/

theorem l2Norm_nonneg (U : Set (Vec 2)) (f : Vec 2 → ℝ) : 0 ≤ l2Norm U f := Real.sqrt_nonneg _

theorem l2Norm_sq (U : Set (Vec 2)) (f : Vec 2 → ℝ) :
    l2Norm U f ^ 2 = volumeAverage U fun x => f x ^ 2 :=
  Real.sq_sqrt (volumeAverage_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _))

theorem l2Norm_eq {U : Set (Vec 2)} {f : Vec 2 → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
    l2Norm U f = √((volume U).toReal⁻¹) * (eLpNorm f 2 (volume.restrict U)).toReal := by
  rw [P3.toReal_eLpNorm_two hf, l2Norm, volumeAverage,
    Real.sqrt_mul (inv_nonneg.2 ENNReal.toReal_nonneg)]

theorem l2Norm_add_le {U : Set (Vec 2)} {f g : Vec 2 → ℝ} (hf : MemLp f 2 (volume.restrict U))
    (hg : MemLp g 2 (volume.restrict U)) :
    l2Norm U (fun x => f x + g x) ≤ l2Norm U f + l2Norm U g := by
  have hfg : MemLp (fun x => f x + g x) 2 (volume.restrict U) := hf.add hg
  rw [l2Norm_eq hfg, l2Norm_eq hf, l2Norm_eq hg, ← mul_add,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ?_ ?_) (Real.sqrt_nonneg _)
  · exact ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩
  · exact eLpNorm_add_le (p := 2) (by norm_num)

theorem l2Norm_le_of_abs_le {U : Set (Vec 2)} (hU : MeasurableSet U) (hfin : volume U ≠ ⊤)
    {f : Vec 2 → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ x ∈ U, |f x| ≤ B) : l2Norm U f ≤ B := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hfin
  refine (Real.sqrt_le_left hB).2 ?_
  rcases eq_or_ne (volume U).toReal 0 with h0 | h0
  · simp [volumeAverage, h0, sq_nonneg]
  have h1 : ∫ x in U, f x ^ 2 ≤ ∫ _ in U, B ^ 2 := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (integrable_const _) ?_
    filter_upwards [ae_restrict_mem hU] with x hx
    exact sq_le_sq' (abs_le.1 (h x hx)).1 (abs_le.1 (h x hx)).2
  rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, measureReal_def] at h1
  unfold volumeAverage
  rwa [inv_mul_le_iff₀ (lt_of_le_of_ne ENNReal.toReal_nonneg h0.symm)]

/-- `|f| ≤ B + |g|` pointwise gives `‖f‖_U ≤ ‖g‖_U + B`. -/
theorem l2Norm_le_add_const {U : Set (Vec 2)} (hU : MeasurableSet U) (hfin : volume U ≠ ⊤)
    {f g h : Vec 2 → ℝ} {B : ℝ} (hB : 0 ≤ B) (hg : MemLp g 2 (volume.restrict U))
    (hh : MemLp h 2 (volume.restrict U)) (hfg : ∀ x, f x = g x + h x)
    (hb : ∀ x ∈ U, |h x| ≤ B) : l2Norm U f ≤ l2Norm U g + B := by
  have e : f = fun x => g x + h x := funext hfg
  rw [e]
  exact (l2Norm_add_le hg hh).trans (add_le_add le_rfl (l2Norm_le_of_abs_le hU hfin hB hb))

theorem l2Norm_le_of_subset {U V : Set (Vec 2)} {f : Vec 2 → ℝ} {K : ℝ}
    (hf : MemLp f 2 (volume.restrict V)) (hUV : U ⊆ V) (hVtop : volume V ≠ ⊤)
    (hU : 0 < (volume U).toReal)
    (hK0 : 0 ≤ K) (hK : (volume V).toReal ≤ K ^ 2 * (volume U).toReal) :
    l2Norm U f ≤ K * l2Norm V f := by
  have h := volumeAverage_le_of_subset (U := U) (V := V) hf.integrable_sq
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) hUV hVtop hU hK
  rw [← l2Norm_sq, ← l2Norm_sq, ← mul_pow] at h
  exact (sq_le_sq₀ (l2Norm_nonneg _ _) (mul_nonneg hK0 (l2Norm_nonneg _ _))).1 h

/-- The average of `|f|` is at most `‖f‖_U`. -/
theorem volumeAverage_abs_le_l2Norm {U : Set (Vec 2)} (hfin : volume U ≠ ⊤) {f : Vec 2 → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) : volumeAverage U (fun x => |f x|) ≤ l2Norm U f := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hfin
  refine Real.le_sqrt_of_sq_le ?_
  rcases eq_or_ne (volume U).toReal 0 with h0 | h0
  · simp [volumeAverage, h0]
  have hV : 0 < (volume U).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg h0.symm
  have h1 : Integrable (fun x => |f x|) (volume.restrict U) := (hf.integrable one_le_two).abs
  set m := volumeAverage U fun x => |f x| with hm
  have hfm : ∫ x in U, |f x| = (volume U).toReal * m := by
    rw [hm, volumeAverage, mul_inv_cancel_left₀ h0]
  have h2 : 0 ≤ ∫ x in U, (f x ^ 2 - 2 * m * |f x| + m ^ 2) := by
    refine integral_nonneg fun x => ?_
    have : f x ^ 2 - 2 * m * |f x| + m ^ 2 = (|f x| - m) ^ 2 := by
      rw [← sq_abs (f x)]
      ring
    simp only [Pi.zero_apply, this]
    positivity
  have h3 : Integrable (fun x => f x ^ 2 - 2 * m * |f x|) (volume.restrict U) :=
    hf.integrable_sq.sub (h1.const_mul _)
  rw [integral_add h3 (integrable_const _), integral_sub hf.integrable_sq (h1.const_mul _),
    integral_const_mul, integral_const, hfm, measureReal_restrict_apply_univ, smul_eq_mul,
    measureReal_def] at h2
  unfold volumeAverage
  rw [le_inv_mul_iff₀ hV]
  nlinarith

theorem oscNorm_le_l2Norm_sub {U : Set (Vec 2)} (hfin : volume U ≠ ⊤) {f : Vec 2 → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (c : ℝ) :
    oscNorm U f ≤ l2Norm U fun x => f x - c :=
  Real.sqrt_le_sqrt (P2.integralAverage_sq_sub_le hfin hf c)

/-! ## The energy norm -/

/-- On a subset of a cube the energy density of a square integrable field is integrable and
nonnegative, and the norm of the pair is `√2` times the energy norm. -/
theorem energy_facts (a : CoeffSpace 2) (Q : Cube 2) (hQ : 0 < Q.side) {U : Set (Vec 2)}
    (hU : MeasurableSet U) (hUQ : U ⊆ Q.toSet) {g : Vec 2 → Vec 2}
    (hg : MemLp g 2 (volume.restrict U)) :
    IntegrableOn (fun x => vecDot (g x) (matVecMul (symmPart (a.field x)) (g x))) U ∧
      (∀ᵐ x ∂volume.restrict U,
        0 ≤ vecDot (g x) (matVecMul (symmPart (a.field x)) (g x))) ∧
      pairNorm a.field U (solPair a.field g) = √2 * energyNorm a.field U g := by
  obtain ⟨_, hint, _⟩ := P3.energy_of_subset_cube a Q hQ hU hUQ hg
  obtain ⟨A, hA⟩ := a.exists_coeffOn Q hQ
  have hell : ∀ᵐ x ∂volume.restrict U, IsEllipticMatrix A.lam A.Lam (a.field x) := by
    have h : ∀ᵐ x ∂volume.restrict Q.toSet, IsEllipticMatrix A.lam A.Lam (a.field x) := by
      rw [← hA]
      exact A.aeElliptic
    exact ae_restrict_of_ae_restrict_of_subset hUQ h
  have he : (fun x => pairEnergy (a.field x) (solPair a.field g x)) =ᵐ[volume.restrict U]
      fun x => 2 * vecDot (g x) (matVecMul (symmPart (a.field x)) (g x)) := by
    filter_upwards [hell] with x hx
    exact P2.pairEnergy_self_flux hx _
  have hnn : ∀ᵐ x ∂volume.restrict U,
      0 ≤ vecDot (g x) (matVecMul (symmPart (a.field x)) (g x)) := by
    filter_upwards [hell] with x hx
    exact P2.vecDot_symmPart_nonneg hx _
  refine ⟨?_, hnn, ?_⟩
  · refine (hint.const_mul 2⁻¹).congr ?_
    filter_upwards [he] with x hx
    rw [hx, inv_mul_cancel_left₀ two_ne_zero]
  · have h1 : volumeAverage U (fun x => pairEnergy (a.field x) (solPair a.field g x)) =
        2 * volumeAverage U fun x => vecDot (g x) (matVecMul (symmPart (a.field x)) (g x)) := by
      unfold volumeAverage
      rw [integral_congr_ae he, integral_const_mul]
      ring
    rw [pairNorm, h1, Real.sqrt_mul zero_le_two]
    rfl

theorem energyNorm_nonneg (A : CoeffField 2) (U : Set (Vec 2)) (g : Vec 2 → Vec 2) :
    0 ≤ energyNorm A U g := Real.sqrt_nonneg _

theorem energyNorm_le_of_subset (a : CoeffSpace 2) (Q : Cube 2) (hQ : 0 < Q.side)
    {U V : Set (Vec 2)} (hV : MeasurableSet V) (hVQ : V ⊆ Q.toSet) {g : Vec 2 → Vec 2}
    (hg : MemLp g 2 (volume.restrict V)) {K : ℝ} (hUV : U ⊆ V) (hU : 0 < (volume U).toReal)
    (hK0 : 0 ≤ K) (hK : (volume V).toReal ≤ K ^ 2 * (volume U).toReal) :
    energyNorm a.field U g ≤ K * energyNorm a.field V g := by
  obtain ⟨hint, hnn, _⟩ := energy_facts a Q hQ hV hVQ hg
  have hVtop : volume V ≠ ⊤ :=
    ne_top_of_le_ne_top Q.volume_ne_top (measure_mono hVQ)
  have h := volumeAverage_le_of_subset hint hnn hUV hVtop hU hK
  refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0]
  rfl

/-! ## The functions `e · x + φ_e` -/

/-- A function of `H¹_loc(ℝ²)` on a bounded open set. -/
def h1OfLoc {U : Set (Vec 2)} (hU : IsOpen U) (hb : Bornology.IsBounded U) {u : Vec 2 → ℝ}
    {g : Vec 2 → Vec 2} (h : IsH1Loc Set.univ u g) : H1Function U where
  toFun := u
  grad := g
  memL2 := (h.memL2 _ hb.isCompact_closure (Set.subset_univ _)).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)
  gradMemL2 i := ((h.gradMemL2 _ hb.isCompact_closure (Set.subset_univ _)).eval i).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)
  hasWeakGradient i := Homogenization.HasWeakPartialDerivOn.restrict hU (Set.subset_univ U)
    (h.hasWeakGradient i)

/-- `x ↦ e · x` as a continuous linear map. -/
def dotCLM (e : Vec 2) : Vec 2 →L[ℝ] ℝ :=
  e 0 • ContinuousLinearMap.proj 0 + e 1 • ContinuousLinearMap.proj 1

theorem dotCLM_apply (e x : Vec 2) : dotCLM e x = vecDot e x := by
  simp [dotCLM, vecDot, Fin.sum_univ_two]

/-- `u = e · x + φ_e` with gradient `e + ∇φ_e`, on a bounded open convex set. -/
theorem exists_affineAdd {U : Set (Vec 2)} (hU : Homogenization.IsOpenBoundedConvexDomain U)
    (hb : Bornology.IsBounded U) {φ : Potential}
    (hφ : ∀ i, IsH1Loc Set.univ (φ.val i) (φ.grad i)) (e : Vec 2) :
    ∃ u : H1Function U, u.toFun = (fun x => vecDot e x + φ.valAt e x) ∧
      u.grad = fun x => e + φ.gradAt e x := by
  have hc : ContDiff ℝ 1 fun x => dotCLM e x := (dotCLM e).contDiff
  let w : Fin 2 → Homogenization.H1Function U := fun i =>
    (h1OfLoc hU.1 hb (hφ i)).toLib
  refine ⟨H1Function.ofLib (Homogenization.H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU hc +
    (e 0 • w 0 + e 1 • w 1)), ?_, ?_⟩
  · funext x
    change dotCLM e x + (e 0 * φ.val 0 x + e 1 * φ.val 1 x) = _
    rw [dotCLM_apply, Potential.valAt, Fin.sum_univ_two]
  · funext x
    change (fun i => (fderiv ℝ (fun x => dotCLM e x) x) (Homogenization.basisVec i)) +
      (e 0 • φ.grad 0 x + e 1 • φ.grad 1 x) = _
    rw [Potential.gradAt, Fin.sum_univ_two]
    congr 1
    funext i
    rw [show (fun x => dotCLM e x) = dotCLM e from rfl, (dotCLM e).fderiv, dotCLM_apply]
    fin_cases i <;> simp [vecDot, Homogenization.basisVec, Fin.sum_univ_two]

/-- `φ_e` and `e + ∇φ_e` are square integrable on bounded open convex sets. -/
theorem memLp_potential {U : Set (Vec 2)} (hU : Homogenization.IsOpenBoundedConvexDomain U)
    (hb : Bornology.IsBounded U) {φ : Potential}
    (hφ : ∀ i, IsH1Loc Set.univ (φ.val i) (φ.grad i)) (e : Vec 2) :
    MemLp (φ.valAt e) 2 (volume.restrict U) ∧
      MemLp (fun x => e + φ.gradAt e x) 2 (volume.restrict U) := by
  obtain ⟨u, hu, hg⟩ := exists_affineAdd hU hb hφ e
  refine ⟨?_, hg ▸ u.memLp_grad⟩
  have h : ∀ i, MemLp (φ.val i) 2 (volume.restrict U) := fun i => (h1OfLoc hU.1 hb (hφ i)).memL2
  have e1 : φ.valAt e = fun x => e 0 * φ.val 0 x + e 1 * φ.val 1 x := by
    funext x
    rw [Potential.valAt, Fin.sum_univ_two]
  rw [e1]
  exact ((h 0).const_mul _).add ((h 1).const_mul _)

/-! ## Test functions -/

/-- A smooth function of compact support in `U` as an element of `H¹₀(U)`. -/
noncomputable def h10OfTest {U : Set (Vec 2)} {ψ : Vec 2 → ℝ} (hψ : IsLocalTest U ψ) :
    H10Function U where
  toFun := ψ
  grad x i := (fderiv ℝ ψ x) (Pi.single i 1)
  memL2 := (hψ.contDiff.continuous.memLp_of_hasCompactSupport hψ.hasCompactSupport).restrict U
  gradMemL2 i := ((((hψ.contDiff.continuous_fderiv (by simp)).clm_apply
    continuous_const).memLp_of_hasCompactSupport
      (hψ.hasCompactSupport.fderiv_apply ℝ (Pi.single i 1))).restrict U)
  hasWeakGradient _ :=
    Homogenization.HasWeakPartialDerivOn.of_contDiff (hψ.contDiff.of_le (by simp))
  approx _ := ψ
  approx_smooth _ := hψ.contDiff
  approx_hasCompactSupport _ := hψ.hasCompactSupport
  approx_support_subset _ := hψ.tsupport_subset
  tendsto_approx := by
    have h : (fun x => ψ x - ψ x) = (0 : Vec 2 → ℝ) := funext fun _ => sub_self _
    simp only [h, eLpNorm_zero]
    exact tendsto_const_nhds
  tendsto_approx_grad i := by
    have h : (fun x => (fderiv ℝ ψ x) (Pi.single i 1) - (fderiv ℝ ψ x) (Pi.single i 1)) =
        (0 : Vec 2 → ℝ) := funext fun _ => sub_self _
    simp only [h, eLpNorm_zero]
    exact tendsto_const_nhds

/-! ## Squares and ellipses -/

/-- The open square of side `h` about the origin. -/
def square (h : ℝ) : Cube 2 := ⟨0, h⟩

theorem mem_square {h : ℝ} {x : Vec 2} : x ∈ (square h).toSet ↔ ∀ i, |x i| < h / 2 := by
  refine forall_congr' fun i => ?_
  simp only [square, Pi.zero_apply, zero_sub, zero_add, abs_lt]

theorem latticeCube_zero (i : ℤ) : latticeCube (0 : Fin 2 → ℤ) i = square ((3 : ℝ) ^ i) := by
  have h : intVec (0 : Fin 2 → ℤ) = 0 := by
    funext k
    simp [intVec]
  rw [latticeCube, square, h]

theorem volume_square {h : ℝ} (hh : 0 ≤ h) : (volume (square h).toSet).toReal = h ^ 2 := by
  rw [Cube.volume_toSet, ENNReal.toReal_pow]
  exact congrArg (· ^ 2) (ENNReal.toReal_ofReal hh)

theorem square_isDomain {h : ℝ} (hh : 0 < h) :
    Homogenization.IsOpenBoundedConvexDomain (square h).toSet :=
  ((square h).domain hh).isDomain

theorem square_mono {h h' : ℝ} (hh : h ≤ h') : (square h).toSet ⊆ (square h').toSet := by
  intro x hx
  rw [mem_square] at hx ⊢
  exact fun i => (hx i).trans_le (by linarith)

/-- The square of side `r` lies in `E_r`, as `|𝐪⁻¹ x| ≤ |x|`. -/
theorem square_subset_ellipse {q : Mat 2} {Λ r : ℝ} (hq : IsShape q Λ) (hr : 0 < r) :
    (square r).toSet ⊆ ellipse q 0 r := by
  intro x hx
  rw [mem_square] at hx
  rw [P3.mem_ellipse_iff q 0 x hr.le, sub_zero]
  refine (P3.norm_inv_mulVec_le hq x).trans_lt ?_
  rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero, norm_toLp_sq]
  have h : ∀ i, x i * x i < (r / 2) * (r / 2) := fun i => by
    rw [← abs_mul_abs_self (x i)]
    exact mul_self_lt_mul_self (abs_nonneg _) (hx i)
  have h0 := h 0
  have h1 := h 1
  have hr2 : 0 < r * r := mul_pos hr hr
  simp only [vecNormSq, vecDot, Fin.sum_univ_two]
  linarith

theorem ellipse_subset_square {q : Mat 2} {Λ r h : ℝ} (hq : IsShape q Λ) (hΛ : 0 ≤ Λ)
    (hr : 0 ≤ r) (hh : 2 * Λ * r < h) : ellipse q 0 r ⊆ (square h).toSet := by
  intro x hx
  rw [mem_square]
  intro i
  have h1 := P3.abs_sub_le_of_mem_ellipse hq hΛ hr hx i
  rw [Pi.zero_apply, sub_zero] at h1
  linarith

theorem ellipse_isDomain {q : Mat 2} {Λ : ℝ} (hq : IsShape q Λ) (r : ℝ) :
    Homogenization.IsOpenBoundedConvexDomain (ellipse q 0 r) ∧
      Bornology.IsBounded (ellipse q 0 r) := by
  have hb := P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hq) 0 r
  exact ⟨⟨P1.isOpen_ellipse _ _ _, Homogenization.Bornology.IsBounded.isBoundedDomain hb,
    P1.convex_ellipse _ _⟩, hb⟩

theorem volume_ellipse_le {q : Mat 2} {Λ r : ℝ} (hq : IsShape q Λ) (hΛ : 1 ≤ Λ) (hr : 0 < r) :
    (volume (ellipse q 0 r)).toReal ≤ (3 * Λ * r) ^ 2 := by
  have h : 2 * Λ * r < 3 * Λ * r := by
    have : 0 < Λ * r := mul_pos (one_pos.trans_le hΛ) hr
    linarith
  have h0 : 0 ≤ 3 * Λ * r := by positivity
  rw [← volume_square h0]
  exact ENNReal.toReal_mono (square _).volume_ne_top
    (measure_mono (ellipse_subset_square hq (zero_le_one.trans hΛ) hr.le h))

theorem le_volume_ellipse {q : Mat 2} {Λ r : ℝ} (hq : IsShape q Λ) (hr : 0 < r) :
    r ^ 2 ≤ (volume (ellipse q 0 r)).toReal := by
  rw [← volume_square hr.le]
  exact ENNReal.toReal_mono (ellipse_isDomain hq r).2.measure_lt_top.ne
    (measure_mono (square_subset_ellipse hq hr))

end HDHC.Plane.P5
