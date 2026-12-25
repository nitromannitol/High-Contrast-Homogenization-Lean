module

public import HDHC.Proofs.Three.GridHitting.Current
public import HDHC.Proofs.Compact.PreliminaryMoments.Patches
public import HDHC.Proofs.Compact.EllipsoidCells
public import HDHC.Proofs.Exterior.TrialParts

/-!
# The load `(∇g, K ∇g)` of the cutoff

Helpers for `GridHitting.Stmt`: the cutoff `g(u) = g₀(M(u - x₀))`, the load `b = (∇g, K ∇g)` and the
sum of its integrals over the patches.
-/

public section

open MeasureTheory Matrix Set
open scoped ContDiff ENNReal

namespace HDHC.GridHit

variable {d n : ℕ}

/-- The cutoff in the coordinates `M(u - x₀)`. -/
@[expose] noncomputable def gAt (M : Mat d) (x₀ : Vec d) (u : Vec d) : ℝ := cut (M *ᵥ (u - x₀))

/-- The load `(∇g, K ∇g)`. -/
@[expose] noncomputable def loadB (M K : Mat d) (x₀ : Vec d) (u : Vec d) : BlockVec d :=
  (vgrad (gAt M x₀) u, K *ᵥ vgrad (gAt M x₀) u)

theorem contDiff_affine (M : Mat d) (x₀ : Vec d) : ContDiff ℝ ∞ fun u : Vec d => M *ᵥ (u - x₀) :=
  (M.mulVecLin.toContinuousLinearMap.contDiff).comp (contDiff_id.sub contDiff_const)

theorem contDiff_gAt (M : Mat d) (x₀ : Vec d) : ContDiff ℝ ∞ (gAt M x₀) :=
  contDiff_cut.comp (contDiff_affine M x₀)

theorem dir_affine {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (M : Mat d) (x₀ a : Vec d) :
    dir a (fun u => f (M *ᵥ (u - x₀))) = fun u => dir (M *ᵥ a) f (M *ᵥ (u - x₀)) := by
  funext u
  have h : HasFDerivAt (fun u : Vec d => M *ᵥ (u - x₀)) M.mulVecLin.toContinuousLinearMap u := by
    have := (M.mulVecLin.toContinuousLinearMap.hasFDerivAt
      (x := u - x₀)).comp u ((hasFDerivAt_id u).sub_const x₀)
    rwa [ContinuousLinearMap.comp_id] at this
  have h2 := (hf.differentiable (by simp) (M *ᵥ (u - x₀))).hasFDerivAt.comp u h
  change fderiv ℝ (f ∘ fun u => M *ᵥ (u - x₀)) u a = _
  rw [h2.fderiv]
  rfl

theorem dir_dir_gAt (M : Mat d) (x₀ a b u : Vec d) :
    dir a (dir b (gAt M x₀)) u = dir (M *ᵥ a) (dir (M *ᵥ b) cut) (M *ᵥ (u - x₀)) := by
  unfold gAt
  rw [dir_affine contDiff_cut, dir_affine (contDiff_dir contDiff_cut _)]

theorem dir_dir_dir_gAt (M : Mat d) (x₀ a b c u : Vec d) :
    dir a (dir b (dir c (gAt M x₀))) u =
      dir (M *ᵥ a) (dir (M *ᵥ b) (dir (M *ᵥ c) cut)) (M *ᵥ (u - x₀)) := by
  unfold gAt
  rw [dir_affine contDiff_cut, dir_affine (contDiff_dir contDiff_cut _),
    dir_affine (contDiff_dir (contDiff_dir contDiff_cut _) _)]

theorem vgrad_gAt (M : Mat d) (hM : Mᵀ = M) (x₀ u : Vec d) :
    vgrad (gAt M x₀) u = M *ᵥ cutGrad (M *ᵥ (u - x₀)) := by
  funext j
  change dir (Pi.single j 1) (gAt M x₀) u = _
  unfold gAt
  rw [dir_affine contDiff_cut]
  change dir (M *ᵥ Pi.single j 1) cut _ = _
  rw [dir_eq_sum]
  change _ = ∑ i, M j i * cutGrad (M *ᵥ (u - x₀)) i
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : M i j = M j i := by
    have := congrFun (congrFun hM j) i
    simpa using this
  rw [mulVec_single_one, col_apply, h]
  rfl

/-- The closed annulus `{4 ≤ |M(u - x₀)|² ≤ 9}`. -/
def annulus (M : Mat d) (x₀ : Vec d) : Set (Vec d) :=
  {u | 4 ≤ vecNormSq (M *ᵥ (u - x₀)) ∧ vecNormSq (M *ᵥ (u - x₀)) ≤ 9}

theorem mem_annulus {M : Mat d} {x₀ u : Vec d} :
    u ∈ annulus M x₀ ↔ 4 ≤ vecNormSq (M *ᵥ (u - x₀)) ∧ vecNormSq (M *ᵥ (u - x₀)) ≤ 9 := Iff.rfl

theorem isClosed_annulus (M : Mat d) (x₀ : Vec d) : IsClosed (annulus M x₀) := by
  have hc : Continuous fun u : Vec d => vecNormSq (M *ᵥ (u - x₀)) :=
    contDiff_vecNormSq.continuous.comp (contDiff_affine M x₀).continuous
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

theorem isCompact_annulus (M : Mat d) (hM : IsUnit M.det) (x₀ : Vec d) :
    IsCompact (annulus M x₀) := by
  have hc : Continuous fun w : Vec d => x₀ + M⁻¹ *ᵥ w :=
    continuous_const.add M⁻¹.mulVecLin.toContinuousLinearMap.continuous
  refine ((isCompact_closedBall (0 : Vec d) 3).image hc).of_isClosed_subset
    (isClosed_annulus M x₀) fun u hu => ⟨M *ᵥ (u - x₀), ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    exact fun i => abs_apply_le_of_sq (by norm_num) (hu.2.trans (by norm_num)) i
  · change x₀ + M⁻¹ *ᵥ (M *ᵥ (u - x₀)) = u
    rw [mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec, add_sub_cancel]

theorem support_loadB_subset (M K : Mat d) (hM : Mᵀ = M) (x₀ : Vec d) :
    Function.support (loadB M K x₀) ⊆ annulus M x₀ := by
  intro u hu
  by_contra h
  refine hu ?_
  rw [mem_annulus, not_and_or, not_le, not_le] at h
  have h0 : vgrad (gAt M x₀) u = 0 := by
    rw [vgrad_gAt M hM, cutGrad_eq_zero h, mulVec_zero]
  simp [loadB, h0]

theorem tsupport_loadB_subset (M K : Mat d) (hM : Mᵀ = M) (x₀ : Vec d) :
    tsupport (loadB M K x₀) ⊆ annulus M x₀ :=
  closure_minimal (support_loadB_subset M K hM x₀) (isClosed_annulus M x₀)

/-- The linear map `p ↦ (M p, K M p)`. -/
private noncomputable def pairMap (M K : Mat d) : Vec d →L[ℝ] BlockVec d :=
  (M.mulVecLin.toContinuousLinearMap).prod ((K * M).mulVecLin.toContinuousLinearMap)

private theorem loadB_eq (M K : Mat d) (hM : Mᵀ = M) (x₀ u : Vec d) :
    loadB M K x₀ u = pairMap M K (cutGrad (M *ᵥ (u - x₀))) := by
  have h : pairMap M K (cutGrad (M *ᵥ (u - x₀))) =
      (M *ᵥ cutGrad (M *ᵥ (u - x₀)), (K * M) *ᵥ cutGrad (M *ᵥ (u - x₀))) := rfl
  rw [h, ← mulVec_mulVec, loadB, vgrad_gAt M hM]

theorem isLoadField_loadB (M K : Mat d) (hM : Mᵀ = M) (hdet : IsUnit M.det) (x₀ : Vec d)
    (h : ℕ) : IsLoadField h (loadB M K x₀) := by
  constructor
  · have e : loadB M K x₀ = fun u => pairMap M K (cutGrad (M *ᵥ (u - x₀))) := by
      funext u
      exact loadB_eq M K hM x₀ u
    rw [e]
    exact ((pairMap M K).contDiff.comp
      (contDiff_cutGrad.comp (contDiff_affine M x₀))).of_le (by exact_mod_cast le_top)
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_annulus M hdet x₀)
      (support_loadB_subset M K hM x₀)

/-- The derivatives of the load in the coordinates `L` with `M L = s`. -/
theorem coordDeriv_loadB (M K L : Mat d) (hM : Mᵀ = M) (x₀ x : Vec d) {s : ℝ}
    (hML : M * L = s • 1) {k : ℕ} (j : Fin k → Fin d) :
    coordDeriv L j (loadB M K x₀) x =
      (M *ᵥ (s ^ k • iteratedFDeriv ℝ k cutGrad (M *ᵥ (x - x₀)) fun i => Pi.single (j i) 1),
        K *ᵥ (M *ᵥ (s ^ k • iteratedFDeriv ℝ k cutGrad (M *ᵥ (x - x₀))
          fun i => Pi.single (j i) 1))) := by
  set c : Vec d := M *ᵥ (x - x₀) with hc
  have e : (fun w : Vec d => loadB M K x₀ (x + L *ᵥ w)) =
      pairMap M K ∘ fun w => cutGrad (c + s • w) := by
    funext w
    have h : M *ᵥ (x + L *ᵥ w - x₀) = c + s • w := by
      rw [add_sub_right_comm, mulVec_add, mulVec_mulVec, hML, smul_mulVec, one_mulVec]
    rw [Function.comp_apply, loadB_eq M K hM, h]
  have h1 : ContDiff ℝ ∞ fun w : Vec d => cutGrad (c + w) :=
    contDiff_cutGrad.comp (contDiff_const.add contDiff_id)
  have h2 : ContDiff ℝ ∞ fun w : Vec d => cutGrad (c + s • w) :=
    h1.comp (contDiff_id.const_smul s)
  have h3 : iteratedFDeriv ℝ k (fun w : Vec d => cutGrad (c + s • w)) 0 =
      s ^ k • iteratedFDeriv ℝ k cutGrad c := by
    have h4 := iteratedFDeriv_comp_const_smul (i := k) (f := fun w : Vec d => cutGrad (c + w))
      s (h1.of_le (by exact_mod_cast le_top))
    have h5 := congrFun h4 0
    rw [h5, smul_zero, iteratedFDeriv_comp_add_left, add_zero]
  unfold coordDeriv
  rw [e, (pairMap M K).iteratedFDeriv_comp_left h2.contDiffAt (by exact_mod_cast le_top), h3]
  change pairMap M K (s ^ k • iteratedFDeriv ℝ k cutGrad c fun i => Pi.single (j i) 1) = _
  rw [mulVec_mulVec _ K M]
  rfl

/-! ## The level form and the patches -/

variable {S : Type} [MeasurableSpace S] {V : CellEnv d S} {G : Level d n S} {c : ℝ}

theorem transpose_inv_smul_A (hG : IsLevel V c G) (r : ℝ) : (r⁻¹ • G.A⁻¹)ᵀ = r⁻¹ • G.A⁻¹ := by
  have h : G.Aᵀ = G.A := by
    have := hG.posDef_A.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [transpose_smul, transpose_nonsing_inv, h]

theorem isUnit_det_inv_smul_A (hG : IsLevel V c G) {r : ℝ} (hr : r ≠ 0) :
    IsUnit (r⁻¹ • G.A⁻¹).det := by
  have hA : IsUnit G.A.det := (isUnit_iff_isUnit_det _).1 hG.posDef_A.isUnit
  rw [det_smul]
  exact ((isUnit_iff_ne_zero.2 (inv_ne_zero hr)).pow _).mul (isUnit_nonsing_inv_det _ hA)

theorem inv_smul_A_mul (hG : IsLevel V c G) (r t : ℝ) :
    (r⁻¹ • G.A⁻¹) * (t • G.A) = (t / r) • 1 := by
  have hA : IsUnit G.A.det := (isUnit_iff_isUnit_det _).1 hG.posDef_A.isUnit
  rw [smul_mul_assoc, mul_smul_comm, nonsing_inv_mul _ hA, smul_smul, mul_comm, div_eq_mul_inv]

/-- `𝒢(M p, K M p) = |p|² / (r² U)`. -/
theorem form_pair (hG : IsLevel V c G) (r : ℝ) (p : Vec d) :
    G.form ((r⁻¹ • G.A⁻¹) *ᵥ p, G.Km *ᵥ ((r⁻¹ • G.A⁻¹) *ᵥ p)) = vecNormSq p / (r ^ 2 * G.U) := by
  have hA : IsUnit G.A.det := (isUnit_iff_isUnit_det _).1 hG.posDef_A.isUnit
  have hU : 0 < G.U := by linarith [hG.one_le]
  set q := (r⁻¹ • G.A⁻¹) *ᵥ p with hq
  have h1 : G.A *ᵥ q = r⁻¹ • p := by
    rw [hq, smul_mulVec, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]
  have h2 := hG.vecNormSq_A q
  rw [h1] at h2
  have h3 : vecNormSq (r⁻¹ • p) = (r ^ 2)⁻¹ * vecNormSq p := by
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [← inv_pow]; ring
  rw [h3] at h2
  have h4 : meanForm G.T G.Km q (G.Km *ᵥ q) = q ⬝ᵥ G.T *ᵥ q := by
    simp [meanForm, sub_self]
  have hs : √G.U * √G.U = G.U := Real.mul_self_sqrt hU.le
  have hs0 : 0 < √G.U := Real.sqrt_pos.2 hU
  change meanForm G.T G.Km q (G.Km *ᵥ q) / √G.U = _
  rw [h4, div_mul_eq_div_div, div_eq_inv_mul (vecNormSq p), h2, ← hs, Real.sqrt_mul_self hs0.le]
  field_simp

private theorem vecNormSq_le_norm (p : Vec d) : vecNormSq p ≤ d * ‖p‖ ^ 2 := by
  have e : (d : ℝ) * ‖p‖ ^ 2 = ∑ _i : Fin d, ‖p‖ ^ 2 := by simp
  rw [e]
  change ∑ i, p i * p i ≤ _
  refine Finset.sum_le_sum fun i _ => ?_
  have h := norm_le_pi_norm p i
  rw [Real.norm_eq_abs] at h
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The patch integrals of the load: a finite set `T` of patches outside which they vanish, and a
bound for their sum over `T`. -/
theorem exists_patch_bound (d h : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (V : CellEnv d S) (G : Level d n S) (c : ℝ),
      IsLevel V c G → ∀ (r R : ℝ) (x₀ : Vec d), 0 < r → 0 < R → R ≤ r →
      ∃ T : Finset (Fin d → ℤ),
        (∀ k ∉ T, Disjoint (patch (R • G.A) k) (tsupport (loadB (r⁻¹ • G.A⁻¹) G.Km x₀))) ∧
        (∀ k ∉ T, patchIntegral G.form (R • G.A) h (loadB (r⁻¹ • G.A⁻¹) G.Km x₀) k = 0) ∧
        ∑ k ∈ T, patchIntegral G.form (R • G.A) h (loadB (r⁻¹ • G.A⁻¹) G.Km x₀) k ≤
          ENNReal.ofReal (C * (r ^ d * G.A.det / (r ^ 2 * G.U))) := by
  obtain ⟨Mb, hMb0, hMb⟩ := exists_cutGrad_bounds d
  set Mm : ℝ := ∑ i ∈ Finset.range (h + 1), Mb i with hMm
  set v : ℝ := (volume (eucBall d)).toReal with hv
  set N : ℝ := ∑ i ∈ Finset.range (h + 1), (d : ℝ) ^ i with hN
  set Cp : ℝ := (2 / patchMesh d) ^ d * 4 ^ d * v * (4 ^ d * v) with hCp
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hmesh : 0 ≤ patchMesh d := by
    unfold patchMesh
    positivity
  have hCp0 : 0 ≤ Cp := by
    rw [hCp]
    positivity
  have hMm0 : 0 ≤ Mm := Finset.sum_nonneg fun i _ => hMb0 i
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨N * (d * Mm ^ 2) * Cp, mul_nonneg (mul_nonneg hN0
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) hCp0,
    fun n S _ V G c hG r R x₀ hr hR hRr => ?_⟩
  have hU : 0 < G.U := by linarith [hG.one_le]
  set M : Mat d := r⁻¹ • G.A⁻¹ with hM
  have hMs : Mᵀ = M := transpose_inv_smul_A hG r
  set b := loadB M G.Km x₀ with hb
  set L : Mat d := R • G.A with hL
  set P : Mat d := (4 * r) • G.A with hP
  have hdet : 0 < G.A.det := hG.posDef_A.det_pos
  have hLdet : L.det ≠ 0 := by
    rw [hL, det_smul]
    exact mul_ne_zero (pow_ne_zero _ hR.ne') hdet.ne'
  have hML : M * L = (R / r) • 1 := inv_smul_A_mul hG r R
  have hsub : tsupport b ⊆ ellipsoid x₀ P := by
    intro u hu
    have h9 := (tsupport_loadB_subset M G.Km hMs x₀ hu).2
    have hA : IsUnit G.A.det := (isUnit_iff_isUnit_det _).1 hG.posDef_A.isUnit
    set w : Vec d := M *ᵥ (u - x₀) with hw
    refine ⟨(4 : ℝ)⁻¹ • w, ?_, ?_⟩
    · have e : vecNormSq ((4 : ℝ)⁻¹ • w) = 16⁻¹ * vecNormSq w := by
        simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]
      linarith
    · have e : P *ᵥ ((4 : ℝ)⁻¹ • w) = u - x₀ := by
        rw [hw, hM, hP, smul_mulVec, smul_mulVec, mulVec_smul, mulVec_smul,
          mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec, smul_smul, smul_smul]
        have : 4 * r * 4⁻¹ * r⁻¹ = 1 := by field_simp
        rw [this, one_smul]
      rw [e, add_sub_cancel]
  have hPM : P * ((R / (4 * r)) • (1 : Mat d)) = L := by
    rw [hP, hL, mul_smul_comm, mul_one, smul_smul]
    congr 1
    field_simp
  obtain ⟨T, hT, -, hcard⟩ := LocalMin.exists_patches hd hPM (m := 1) (Γ := 1) le_rfl le_rfl
    (fun w => by
      have hs0 : 0 ≤ R / (4 * r) := by positivity
      have hs1 : R / (4 * r) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have e : vecNormSq (((R / (4 * r)) • (1 : Mat d)) *ᵥ w) =
          (R / (4 * r)) ^ 2 * vecNormSq w := by
        rw [smul_mulVec, one_mulVec]
        simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs0]
      exact mul_le_mul_of_nonneg_right hs1 (Real.sqrt_nonneg _))
    hLdet x₀ hsub
  refine ⟨T, hT, fun k hk => LocalMin.patchIntegral_eq_zero G hLdet (hT k hk), ?_⟩
  set B : ℝ := d * Mm ^ 2 / (r ^ 2 * G.U) with hB
  have hform : ∀ i ≤ h, ∀ (j : Fin i → Fin d) x, G.form (coordDeriv L j b x) ≤ B := by
    intro i hi j x
    set p : Vec d := (R / r) ^ i •
      iteratedFDeriv ℝ i cutGrad (M *ᵥ (x - x₀)) fun a => Pi.single (j a) 1 with hp
    have hpn : ‖p‖ ≤ Mm := by
      have hs0 : 0 ≤ R / r := by positivity
      have hs1 : R / r ≤ 1 := (div_le_one hr).2 hRr
      rw [hp, norm_smul, Real.norm_of_nonneg (pow_nonneg hs0 _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs0 hs1)).trans ?_
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      have h1 : ∏ a : Fin i, ‖(Pi.single (j a) 1 : Vec d)‖ = 1 :=
        Finset.prod_eq_one fun a _ => by rw [Pi.norm_single, norm_one]
      rw [h1, mul_one]
      exact (hMb i _).trans (Finset.single_le_sum (f := Mb) (fun a _ => hMb0 a)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
    rw [hb, coordDeriv_loadB M G.Km L hMs x₀ x hML, ← hp, hM, form_pair hG, hB]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (vecNormSq_le_norm p).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hpn 2) (Nat.cast_nonneg _))
  have hB0 : 0 ≤ B := by
    rw [hB]
    positivity
  have h1 : ∀ k, patchIntegral G.form L h b k ≤
      ENNReal.ofReal (N * B) *
        (ENNReal.ofReal |((2 : ℝ) • L).det| * volume {w : Vec d | vecNormSq w < 1}) := by
    intro k
    have hvol : volume (patch L k) =
        ENNReal.ofReal |((2 : ℝ) • L).det| * volume {w : Vec d | vecNormSq w < 1} :=
      volume_ellipsoid _ _
    rw [← hvol, hN, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
      fun i _ => mul_nonneg (by positivity) hB0, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ h := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    refine (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal B * volume (patch L k))
      fun j _ => ?_).trans_eq ?_
    · refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hform i hi' j x)).trans_eq ?_
      rw [setLIntegral_const]
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_natCast, mul_assoc, Nat.cast_pow]
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
  refine (mul_le_mul_right hcard _).trans_eq ?_
  have hPv : volume (ellipsoid x₀ P) = ENNReal.ofReal ((4 * r) ^ d * G.A.det * v) := by
    have h2 : volume (eucBall d) = ENNReal.ofReal v := by
      rw [hv, ENNReal.ofReal_toReal volume_eucBall_lt_top.ne]
    rw [volume_ellipsoid, hP, det_smul, Fintype.card_fin, h2,
      abs_of_nonneg (mul_nonneg (by positivity) hdet.le),
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hdet.le)]
  have h3 : (volume {w : Vec d | vecNormSq w < 1}).toReal = v := rfl
  have h4 : (0 : ℝ) ≤ (2 / patchMesh d) ^ d * (4 * 1) ^ d * v := by positivity
  rw [hPv, h3, ← ENNReal.ofReal_mul h4, ← ENNReal.ofReal_mul (mul_nonneg hN0 hB0)]
  congr 1
  rw [hCp, hB, mul_pow]
  ring

end HDHC.GridHit
