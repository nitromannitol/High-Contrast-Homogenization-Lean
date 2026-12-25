import HDHCAudit.Vocabulary
import HDHC.Proofs.Cell.MeshDomination.Approx
import HDHC.Proofs.Cube.BlockForm
import HDHC.Defs.SanityUnit

/-!
# Dictionary: the variational matrix

On every cube of positive side, `energy` is `HDHC.responseForm` and `coarse` is
`HDHC.responseMatrix`, for a sample and a class that agree almost everywhere. The competitors of the
vocabulary are smooth and compactly supported in the cube; those of `HDHC` are in `H¹₀` and `L²`.
The two infima agree because the minimizing pair of `HDHC` is a limit of smooth pairs.
-/

open MeasureTheory Filter
open scoped Topology ContDiff Matrix

namespace HDHCAudit

variable {d : ℕ}

/-! ## Loads and cubes -/

/-- The load `(p, q)` of `HDHC` with the coordinates `b`. -/
def toLoad (b : Fin d ⊕ Fin d → ℝ) : HDHC.BlockVec d :=
  (fun i => b (Sum.inl i), fun i => b (Sum.inr i))

/-- The cube of `HDHC` with the same points. -/
def toCube (c : Space d) (r : ℝ) : HDHC.Cube d := ⟨c.ofLp, r⟩

theorem preimage_cube (c : Space d) (r : ℝ) :
    WithLp.toLp 2 ⁻¹' cube c r = (toCube c r).toSet := by
  ext x
  rw [HDHC.MeshDomination.mem_toSet_iff_abs]
  rfl

theorem setAverage_cube (c : Space d) (r : ℝ) (f : Space d → ℝ) :
    ⨍ x in cube c r, f x =
      HDHC.volumeAverage (toCube c r).toSet fun y => f (WithLp.toLp 2 y) := by
  have h := PiLp.volume_preserving_toLp (Fin d)
  have he : MeasurableEmbedding (WithLp.toLp 2 : (Fin d → ℝ) → Space d) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  rw [setAverage_eq, HDHC.volumeAverage, ← preimage_cube, h.setIntegral_preimage_emb he,
    measureReal_def, h.measure_preimage_emb he, smul_eq_mul]

theorem density_eq (A : Mat d) (g j : Fin d → ℝ) :
    density A g j = HDHC.pairEnergy A (g, j) := by
  have hs : symPart A = HDHC.symmPart A := by
    ext i k
    simp only [symPart, HDHC.symmPart, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul]
    ring
  have hk : skewPart A = HDHC.skewPart A := by
    ext i k
    simp only [skewPart, HDHC.skewPart, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.transpose_apply, smul_eq_mul]
    ring
  rw [density, hs, hk]
  rfl

theorem blockForm_toLoad (E : HDHC.BlockMat d) (v : Fin d ⊕ Fin d → ℝ) :
    HDHC.blockForm E (toLoad v) = v ⬝ᵥ Matrix.of (HDHC.blockMatEntry E) *ᵥ v := by
  have h : HDHC.blockCoordOf (toLoad v) = v := by
    funext α
    cases α <;> rfl
  simp only [HDHC.blockForm_eq_sum, h, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Finset.mul_sum]

/-! ## Smooth competitors -/

/-- The energies of the smooth competitors with compact support in `U`, in coordinates. -/
def smoothEnergies (U : Set (HDHC.Vec d)) (a : HDHC.CoeffField d) (b : HDHC.BlockVec d) :
    Set ℝ :=
  {m | ∃ (φ : HDHC.Vec d → ℝ) (F : HDHC.Vec d → HDHC.Vec d), HDHC.IsLocalTest U φ ∧
    (∀ i, HDHC.IsLocalTest U fun x => F x i) ∧
    (∀ x, ∑ i, fderiv ℝ (fun y => F y i) x (Pi.single i 1) = 0) ∧
    m = HDHC.volumeAverage U fun x => HDHC.pairEnergy (a x)
      (b.1 + (fun i => fderiv ℝ φ x (Pi.single i 1)), b.2 + F x)}

private abbrev coords (d : ℕ) : Space d ≃L[ℝ] (Fin d → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ

private theorem isLocalTest_of_space {c : Space d} {r : ℝ} {g : Space d → ℝ}
    (h1 : ContDiff ℝ ∞ g) (h2 : HasCompactSupport g) (h3 : tsupport g ⊆ cube c r) :
    HDHC.IsLocalTest (toCube c r).toSet fun y => g (WithLp.toLp 2 y) where
  contDiff := h1.comp (coords d).symm.contDiff
  hasCompactSupport := h2.comp_homeomorph (coords d).symm.toHomeomorph
  tsupport_subset := by
    rw [← preimage_cube]
    exact (tsupport_comp_eq_preimage g (coords d).symm.toHomeomorph).trans_subset
      (Set.preimage_mono h3)

private theorem fderiv_of_space (g : Space d → ℝ) (y : Fin d → ℝ) (i : Fin d) :
    fderiv ℝ (fun y => g (WithLp.toLp 2 y)) y (Pi.single i 1) =
      fderiv ℝ g (WithLp.toLp 2 y) (EuclideanSpace.single i 1) :=
  DFunLike.congr_fun ((coords d).symm.comp_right_fderiv (f := g) (x := y)) (Pi.single i 1)

private theorem fderiv_to_space (g : (Fin d → ℝ) → ℝ) (x : Space d) (i : Fin d) :
    fderiv ℝ (fun x : Space d => g x.ofLp) x (EuclideanSpace.single i 1) =
      fderiv ℝ g x.ofLp (Pi.single i 1) :=
  DFunLike.congr_fun ((coords d).comp_right_fderiv (f := g) (x := x))
    (EuclideanSpace.single i 1)

private theorem tsupport_pi_subset (G : (Fin d → ℝ) → Fin d → ℝ) :
    tsupport G ⊆ ⋃ i, tsupport fun x => G x i := by
  refine closure_minimal (fun x hx => ?_) (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact Set.mem_iUnion.2 ⟨i, subset_tsupport _ hi⟩

/-- The energies of the vocabulary are those of the smooth competitors of `HDHC`. -/
theorem energy_eq_sInf_smooth (c : Space d) (r : ℝ) (a : Sample d) (A : HDHC.CoeffSpace d)
    (hA : ∀ᵐ y : HDHC.Vec d, A.field y = a.1 (WithLp.toLp 2 y)) (b : Fin d ⊕ Fin d → ℝ) :
    energy (cube c r) a b = sInf (smoothEnergies (toCube c r).toSet A.field (toLoad b)) := by
  -- the two averages of one pair
  have hval : ∀ (g j : Space d → Fin d → ℝ) (g' j' : (Fin d → ℝ) → Fin d → ℝ),
      (∀ y, g (WithLp.toLp 2 y) = g' y) → (∀ y, j (WithLp.toLp 2 y) = j' y) →
      ⨍ x in cube c r, density (a.1 x) (g x) (j x) =
        HDHC.volumeAverage (toCube c r).toSet fun y =>
          HDHC.pairEnergy (A.field y) (g' y, j' y) := by
    intro g j g' j' hg hj
    rw [setAverage_cube]
    refine HDHC.volumeAverage_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hA] with y hy
    rw [density_eq, hg, hj, hy]
  unfold energy
  congr 1
  ext e
  constructor
  · rintro ⟨u, F, ⟨hu1, hu2, hu3⟩, ⟨hF1, hF2, hF3, hdiv⟩, rfl⟩
    have hF : ∀ i, HDHC.IsLocalTest (toCube c r).toSet fun y => F (WithLp.toLp 2 y) i := fun i =>
      isLocalTest_of_space (g := fun x => F x i) (contDiff_pi.1 hF1 i)
        (hF2.comp_left (g := fun v : Fin d → ℝ => v i) rfl)
        ((tsupport_comp_subset (g := fun v : Fin d → ℝ => v i) rfl F).trans hF3)
    refine ⟨_, fun y => F (WithLp.toLp 2 y), isLocalTest_of_space hu1 hu2 hu3, hF,
      fun y => ?_, hval _ _ _ _ (fun y => ?_) (fun y => ?_)⟩
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hdiv (WithLp.toLp 2 y))
      rw [fderiv_of_space (fun x => F x i),
        fderiv_apply (hF1.differentiable (by simp) _) i]
      rfl
    · funext i
      simp only [toLoad, Pi.add_apply, fderiv_of_space]
    · rfl
  · rintro ⟨φ, G, hφ, hG, hdiv, rfl⟩
    have hG1 : ContDiff ℝ ∞ G := contDiff_pi.2 fun i => (hG i).contDiff
    have hGs : tsupport G ⊆ (toCube c r).toSet :=
      (tsupport_pi_subset G).trans (Set.iUnion_subset fun i => (hG i).tsupport_subset)
    have hGc : HasCompactSupport G :=
      (isCompact_iUnion fun i => (hG i).hasCompactSupport.isCompact).of_isClosed_subset
        (isClosed_tsupport _) (tsupport_pi_subset G)
    have hsub : ∀ {s : Set (Fin d → ℝ)}, s ⊆ (toCube c r).toSet →
        (coords d).toHomeomorph ⁻¹' s ⊆ cube c r := by
      intro s hs x hx
      have h := hs hx
      rw [← preimage_cube] at h
      exact h
    refine ⟨fun x => φ x.ofLp, fun x => G x.ofLp,
      ⟨hφ.contDiff.comp (coords d).contDiff,
        hφ.hasCompactSupport.comp_homeomorph (coords d).toHomeomorph,
        (tsupport_comp_eq_preimage φ (coords d).toHomeomorph).trans_subset
          (hsub hφ.tsupport_subset)⟩,
      ⟨hG1.comp (coords d).contDiff, hGc.comp_homeomorph (coords d).toHomeomorph,
        (tsupport_comp_eq_preimage G (coords d).toHomeomorph).trans_subset (hsub hGs),
        fun x => ?_⟩, (hval _ _ _ _ (fun y => ?_) (fun y => ?_)).symm⟩
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hdiv x.ofLp)
      have hd : DifferentiableAt ℝ (fun x : Space d => G x.ofLp) x :=
        (hG1.comp (coords d).contDiff).differentiable (by simp) _
      rw [← fderiv_to_space (fun y => G y i) x i, fderiv_apply hd i]
      rfl
    · funext i
      simp only [toLoad, Pi.add_apply, fderiv_to_space]
    · rfl

/-! ## The infimum over the smooth competitors -/

private theorem contDiff_dilate (c : HDHC.Vec d) (κ : ℝ) :
    ContDiff ℝ ∞ (HDHC.MeshDomination.dilate c κ) := by
  have h : ContDiff ℝ ∞ fun y : HDHC.Vec d => c + κ • (y - c) :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul _)
  exact h

private theorem tendsto_eLpNorm_comp_dilate (Q : HDHC.Cube d) (hQ : 0 < Q.side)
    {g : HDHC.Vec d → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun k => eLpNorm (fun x => g (HDHC.MeshDomination.dilate Q.center
        (HDHC.MeshDomination.shrink k)⁻¹ x) - g x) 2 (volume.restrict Q.toSet)) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict Q.toSet) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Q.volume_ne_top.lt_top⟩
  have hκ : Tendsto (fun k => |(HDHC.MeshDomination.shrink k)⁻¹ - 1| * (Q.side / 2)) atTop
      (𝓝 0) := by
    have h := (((HDHC.MeshDomination.tendsto_shrink.inv₀ one_ne_zero).sub_const 1).abs).mul_const
      (Q.side / 2)
    simpa using h
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  -- a bound for the function that gives the bound `ε` for the norm
  set μ := volume.restrict Q.toSet with hμ
  have hM : μ Set.univ ^ (2 : ENNReal).toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  have h0 : Tendsto (fun δ : ℝ => μ Set.univ ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal δ)
      (𝓝 0) (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ))))
      (Or.inr hM)
    simpa using h
  obtain ⟨δ, hδε, hδ⟩ := (((h0.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuous_iff.1
    (hgc.uniformContinuous_of_continuous hg) δ hδ
  filter_upwards [hκ.eventually (gt_mem_nhds hη)] with k hk
  refine (eLpNorm_le_of_ae_bound (C := δ)
    ((hg.comp (contDiff_dilate _ _).continuous).sub hg).aestronglyMeasurable ?_).trans hδε.le
  filter_upwards [ae_restrict_mem Q.measurableSet] with x hx
  simp only [Pi.sub_apply, Function.comp_apply]
  rw [← dist_eq_norm]
  refine (huc ?_).le
  refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun i => ?_) hk
  have h1 := (HDHC.MeshDomination.mem_toSet_iff_abs Q x).1 hx i
  have h2 : HDHC.MeshDomination.dilate Q.center (HDHC.MeshDomination.shrink k)⁻¹ x i - x i =
      ((HDHC.MeshDomination.shrink k)⁻¹ - 1) * (x i - Q.center i) := by
    simp only [HDHC.MeshDomination.dilate_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    ring
  rw [Real.dist_eq, h2, abs_mul]
  exact mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)

/-- A smooth function that vanishes outside the cube, after one dilation, has compact support in
the cube. -/
private theorem isLocalTest_comp_dilate (Q : HDHC.Cube d) (hQ : 0 < Q.side) (k : ℕ)
    {g : HDHC.Vec d → ℝ} (hg : ContDiff ℝ ∞ g) (h0 : ∀ x, x ∉ Q.toSet → g x = 0) :
    HDHC.IsLocalTest Q.toSet fun x => g (HDHC.MeshDomination.dilate Q.center
      (HDHC.MeshDomination.shrink k)⁻¹ x) := by
  have ht := HDHC.MeshDomination.shrink_pos k
  have ht1 := HDHC.MeshDomination.shrink_lt_one k
  set t := HDHC.MeshDomination.shrink k with htdef
  set K : Set (HDHC.Vec d) := Set.univ.pi fun i =>
    Set.Icc (Q.center i - t * (Q.side / 2)) (Q.center i + t * (Q.side / 2)) with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : tsupport (fun x => g (HDHC.MeshDomination.dilate Q.center t⁻¹ x)) ⊆ K := by
    refine closure_minimal (fun x hx => ?_) hKc.isClosed
    have hmem : HDHC.MeshDomination.dilate Q.center t⁻¹ x ∈ Q.toSet := by
      by_contra h
      exact hx (h0 _ h)
    rw [HDHC.MeshDomination.mem_toSet_iff_abs] at hmem
    intro i _
    have h1 := hmem i
    simp only [HDHC.MeshDomination.dilate_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, add_sub_cancel_left] at h1
    rw [abs_mul, abs_of_pos (inv_pos.2 ht), inv_mul_lt_iff₀ ht] at h1
    have h2 := abs_le.1 h1.le
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  refine ⟨hg.comp (contDiff_dilate _ _), hKc.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans fun x hx => ?_⟩
  rw [HDHC.MeshDomination.mem_toSet_iff_abs]
  intro i
  have h := hx i (Set.mem_univ i)
  have h1 : t * (Q.side / 2) < Q.side / 2 := mul_lt_of_lt_one_left (by positivity) ht1
  exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩) h1

private theorem hasFDerivAt_comp_dilate {g : HDHC.Vec d → ℝ} (hg : Differentiable ℝ g)
    (c : HDHC.Vec d) (κ : ℝ) (x : HDHC.Vec d) :
    HasFDerivAt (fun y => g (HDHC.MeshDomination.dilate c κ y))
      (κ • fderiv ℝ g (HDHC.MeshDomination.dilate c κ x)) x := by
  have h : HasFDerivAt (HDHC.MeshDomination.dilate c κ)
      (κ • ContinuousLinearMap.id ℝ (HDHC.Vec d)) x :=
    (((hasFDerivAt_id x).sub_const c).const_smul κ).const_add c
  refine ((hg _).hasFDerivAt.comp x h).congr_fderiv ?_
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]

/-- The infimum over the smooth competitors with compact support is `A(Q)[b]`. -/
theorem sInf_smoothEnergies (A : HDHC.CoeffSpace d) (Q : HDHC.Cube d) (hQ : 0 < Q.side)
    (b : HDHC.BlockVec d) :
    sInf (smoothEnergies Q.toSet A.field b) = HDHC.responseForm Q.toSet A.field b := by
  obtain ⟨lam, Lam, -, -, hell⟩ := A.exists_elliptic Q
  have hbdd : BddBelow (HDHC.competitorEnergies Q.toSet A.field b) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, F, -, rfl⟩
    exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg_of_ae (hell.mono fun x hx => HDHC.pairEnergy_nonneg hx _))
  have hsub : smoothEnergies Q.toSet A.field b ⊆ HDHC.competitorEnergies Q.toSet A.field b := by
    rintro _ ⟨φ, F, hφ, hF, hdiv, rfl⟩
    exact HDHC.smooth_mem_competitorEnergies A.field b hφ hF hdiv
  have hne : (smoothEnergies Q.toSet A.field b).Nonempty := by
    refine ⟨_, fun _ => 0, fun _ => 0, HDHC.isLocalTest_zero _,
      fun _ => HDHC.isLocalTest_zero _, fun x => ?_, rfl⟩
    simp
  refine le_antisymm ?_ (csInf_le_csInf hbdd hne hsub)
  obtain ⟨φ, m, hφ, hm, hφ0, hm0, hmdiv, hlim⟩ :=
    HDHC.MeshDomination.exists_competitor_approx A Q hQ b
  have hV : (volume Q.toSet).toReal ≠ 0 := by
    rw [Q.volume_toSet, ENNReal.toReal_pow, ENNReal.toReal_ofReal hQ.le]
    exact (pow_pos hQ d).ne'
  have hQnd : Q.toBox.IsNondegenerate := fun i => by
    change Q.center i - Q.side / 2 < Q.center i + Q.side / 2
    linarith
  have ha : HDHC.IsEllipticOn Q.toBox.toSet A.field := by
    refine ⟨fun i j => ?_, lam, Lam, hell⟩
    have h : Continuous fun M : HDHC.Mat d => M i j := continuous_id.matrix_elem i j
    exact (h.comp_aestronglyMeasurable A.1.aestronglyMeasurable).restrict
  -- the smooth pair number `n` and its energy
  set X : ℕ → HDHC.Vec d → HDHC.BlockVec d := fun n x =>
    (b.1 + HDHC.MeshDomination.smoothGrad (φ n) x, b.2 + m n x) with hX
  have hstep : ∀ n, sInf (smoothEnergies Q.toSet A.field b) ≤
      (volume Q.toSet).toReal⁻¹ * ∫ x in Q.toSet, HDHC.pairEnergy (A.field x) (X n x) := by
    intro n
    set D : ℕ → HDHC.Vec d → HDHC.Vec d := fun k =>
      HDHC.MeshDomination.dilate Q.center (HDHC.MeshDomination.shrink k)⁻¹ with hD
    have hDc : ∀ k, Continuous (D k) := fun k => (contDiff_dilate _ _).continuous
    have hgc : ∀ i, Continuous fun x => HDHC.MeshDomination.smoothGrad (φ n) x i := fun i =>
      (continuous_apply i).comp (HDHC.MeshDomination.continuous_smoothGrad (hφ n))
    have hmc : ∀ i, Continuous fun x => m n x i := fun i =>
      (continuous_apply i).comp (hm n).continuous
    have hcs : ∀ g : HDHC.Vec d → ℝ, (∀ x, x ∉ Q.toSet → g x = 0) → HasCompactSupport g := by
      intro g hg
      refine HasCompactSupport.intro (K := closure Q.toSet) Q.isBounded.isCompact_closure
        fun x hx => hg x fun h => hx (subset_closure h)
    have hφc : HasCompactSupport (φ n) := hcs _ (hφ0 n)
    have hgs : ∀ i, HasCompactSupport fun x => HDHC.MeshDomination.smoothGrad (φ n) x i :=
      fun i => hφc.fderiv_apply ℝ _
    have hms : ∀ i, HasCompactSupport fun x => m n x i := fun i =>
      hcs _ fun x hx => congrFun (hm0 n x hx) i
    have hL : ∀ (G H : HDHC.Vec d → HDHC.Vec d), (∀ i, Continuous fun x => G x i) →
        (∀ i, Continuous fun x => H x i) →
        MemLp (fun x => (b.1 + G x, b.2 + H x)) 2 (volume.restrict Q.toSet) :=
      fun G H hG hH => HDHC.memLp_prodMk
        (HDHC.memLp_const_add Q.volume_ne_top
          (memLp_pi_iff.2 fun i => Q.toBox.memLp_of_continuous (hG i)) b.1)
        (HDHC.memLp_const_add Q.volume_ne_top
          (memLp_pi_iff.2 fun i => Q.toBox.memLp_of_continuous (hH i)) b.2)
    have hconv := HDHC.MeshDomination.tendsto_setIntegral_pairEnergy hQnd ha (hL _ _ hgc hmc)
      (Y := fun k x => X n (D k x))
      (fun k => hL _ _ (fun i => (hgc i).comp (hDc k)) fun i => (hmc i).comp (hDc k))
      (fun i => by
        refine (tendsto_eLpNorm_comp_dilate Q hQ (hgc i) (hgs i)).congr fun k => ?_
        refine congrArg (fun f => eLpNorm f 2 (volume.restrict Q.toSet)) (funext fun x => ?_)
        simp only [hX, hD, Pi.add_apply, add_sub_add_left_eq_sub])
      (fun i => by
        refine (tendsto_eLpNorm_comp_dilate Q hQ (hmc i) (hms i)).congr fun k => ?_
        refine congrArg (fun f => eLpNorm f 2 (volume.restrict Q.toSet)) (funext fun x => ?_)
        simp only [hX, hD, Pi.add_apply, add_sub_add_left_eq_sub])
    refine ge_of_tendsto' (hconv.const_mul _) fun k => csInf_le (hbdd.mono hsub) ?_
    have hκ : (HDHC.MeshDomination.shrink k)⁻¹ ≠ 0 :=
      (inv_pos.2 (HDHC.MeshDomination.shrink_pos k)).ne'
    -- the dilated pair is a smooth competitor
    refine ⟨fun x => (HDHC.MeshDomination.shrink k) * φ n (D k x), fun x => m n (D k x),
      ?_, fun i => isLocalTest_comp_dilate Q hQ k (contDiff_pi.1 (hm n) i)
        (fun x hx => congrFun (hm0 n x hx) i), fun x => ?_, ?_⟩
    · have h := isLocalTest_comp_dilate Q hQ k (hφ n) (hφ0 n)
      exact ⟨contDiff_const.mul h.contDiff, h.hasCompactSupport.mul_left,
        (tsupport_mul_subset_right (f := fun _ => HDHC.MeshDomination.shrink k)).trans
          h.tsupport_subset⟩
    · have hmd : ∀ i, Differentiable ℝ fun y => m n y i := fun i =>
        (contDiff_pi.1 (hm n) i).differentiable (by simp)
      have h0 : ∑ i, fderiv ℝ (fun y => m n y i) (D k x) (Pi.single i 1) = 0 := by
        rw [← HDHC.MeshDomination.divergence_eq_sum_fderiv
          ((hm n).differentiable (by simp) _)]
        exact hmdiv n _
      have h1 : ∀ i, fderiv ℝ (fun y => m n (D k y) i) x (Pi.single i 1) =
          (HDHC.MeshDomination.shrink k)⁻¹ *
            fderiv ℝ (fun y => m n y i) (D k x) (Pi.single i 1) := fun i => by
        rw [(hasFDerivAt_comp_dilate (hmd i) Q.center _ x).fderiv]
        rfl
      simp only [h1, ← Finset.mul_sum, h0, mul_zero]
    · refine congrArg (HDHC.volumeAverage Q.toSet) (funext fun x => ?_)
      have h1 : ∀ i, fderiv ℝ (fun y => (HDHC.MeshDomination.shrink k) * φ n (D k y)) x
          (Pi.single i 1) = HDHC.MeshDomination.smoothGrad (φ n) (D k x) i := fun i => by
        rw [((hasFDerivAt_comp_dilate ((hφ n).differentiable (by simp)) Q.center _ x).const_mul
          (HDHC.MeshDomination.shrink k)).fderiv, smul_smul,
          mul_inv_cancel₀ (HDHC.MeshDomination.shrink_pos k).ne', one_smul]
        rfl
      simp only [hX, h1]
  have h := hlim.const_mul (volume Q.toSet).toReal⁻¹
  rw [inv_mul_cancel_left₀ hV] at h
  exact ge_of_tendsto' h hstep

/-! ## The dictionary -/

/-- `b · A(Q) b`: the two infima agree on every cube of positive side. -/
theorem energy_eq (c : Space d) {r : ℝ} (hr : 0 < r) (a : Sample d) (A : HDHC.CoeffSpace d)
    (hA : ∀ᵐ y : HDHC.Vec d, A.field y = a.1 (WithLp.toLp 2 y)) (b : Fin d ⊕ Fin d → ℝ) :
    energy (cube c r) a b = HDHC.responseForm (toCube c r).toSet A.field (toLoad b) := by
  rw [energy_eq_sInf_smooth c r a A hA, sInf_smoothEnergies A (toCube c r) hr]

/-- The energy is the quadratic form of the matrix `A(Q)` of `HDHC`. -/
theorem energy_eq_dotProduct (c : Space d) {r : ℝ} (hr : 0 < r) (a : Sample d)
    (A : HDHC.CoeffSpace d) (hA : ∀ᵐ y : HDHC.Vec d, A.field y = a.1 (WithLp.toLp 2 y))
    (b : Fin d ⊕ Fin d → ℝ) :
    energy (cube c r) a b = b ⬝ᵥ
      Matrix.of (HDHC.blockMatEntry (HDHC.responseMatrix (toCube c r).toSet A.field)) *ᵥ b := by
  rw [energy_eq c hr a A hA, ← HDHC.blockForm_responseMatrix A (toCube c r) hr, blockForm_toLoad]

/-- `A(Q)`, entry by entry. -/
theorem coarse_apply (c : Space d) {r : ℝ} (hr : 0 < r) (a : Sample d) (A : HDHC.CoeffSpace d)
    (hA : ∀ᵐ y : HDHC.Vec d, A.field y = a.1 (WithLp.toLp 2 y)) (α β : Fin d ⊕ Fin d) :
    coarse (cube c r) a α β =
      HDHC.blockMatEntry (HDHC.responseMatrix (toCube c r).toSet A.field) α β := by
  have hs : HDHC.IsSymmetricBlockMat (HDHC.responseMatrix (toCube c r).toSet A.field) :=
    HDHC.isSymmetricBlockMat_responseMatrix A (toCube c r) hr
  simp only [coarse, Matrix.of_apply, energy_eq_dotProduct c hr a A hA, Matrix.mulVec_add,
    Matrix.mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply]
  rw [hs β α]
  ring

end HDHCAudit
