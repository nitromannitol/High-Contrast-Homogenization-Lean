module

public import HDHC.Defs.Assumptions
public import HDHC.Defs.SanityLinear
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Checks of the coefficient space

Integer translations are measurable, so that (P1) is not void; points are measurable, so that the
point mass at a field is a law in the usual sense; and the point mass at a field with period one
satisfies (P1) and (P2).
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

variable {d : ℕ}

/-! ## Translations -/

theorem coeffPairing_translateCoeff (z : Fin d → ℤ) (e e' : Vec d) (φ : Vec d → ℝ)
    (a : CoeffSpace d) :
    coeffPairing e e' φ (translateCoeff z a) = coeffPairing e e' (fun y => φ (y - intVec z)) a := by
  have hcomp := (measurePreserving_add_right (volume : Measure (Vec d)) (intVec z)).integral_comp
    (Homeomorph.addRight (intVec z)).measurableEmbedding
    (fun y => vecDot e' (matVecMul (a.field y) e) * φ (y - intVec z))
  rw [coeffPairing, coeffPairing, ← hcomp]
  refine integral_congr_ae ?_
  filter_upwards [translateField_ae z a.1] with x hx
  rw [show (translateCoeff z a).field x = translateField z a.1 x from rfl, hx,
    add_sub_cancel_right]
  rfl

theorem IsLocalTest.comp_sub {φ : Vec d → ℝ} (hφ : IsLocalTest Set.univ φ) (v : Vec d) :
    IsLocalTest Set.univ fun y => φ (y - v) where
  contDiff := hφ.contDiff.comp (contDiff_id.sub contDiff_const)
  hasCompactSupport := hφ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight v)
  tsupport_subset := Set.subset_univ _

theorem measurable_coeffPairing (e e' : Vec d) {φ : Vec d → ℝ} (hφ : IsLocalTest Set.univ φ) :
    Measurable (coeffPairing e e' φ) := fun t ht =>
  MeasurableSpace.measurableSet_generateFrom ⟨e, e', φ, hφ, t, ht, rfl⟩

/-- The translation by an integer vector is measurable. -/
theorem measurable_translateCoeff (z : Fin d → ℤ) : Measurable (translateCoeff (d := d) z) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨e, e', φ, hφ, t, ht, rfl⟩
  have h : translateCoeff z ⁻¹' (coeffPairing e e' φ ⁻¹' t) =
      coeffPairing e e' (fun y => φ (y - intVec z)) ⁻¹' t := by
    ext a
    simp only [Set.mem_preimage, coeffPairing_translateCoeff]
  rw [h]
  exact measurable_coeffPairing e e' (hφ.comp_sub _) ht

theorem coeffSigma_le (U : Set (Vec d)) : coeffSigma d U ≤ instMeasurableSpaceCoeffSpace d := by
  refine MeasurableSpace.generateFrom_mono ?_
  rintro s ⟨e, e', φ, hφ, t, ht, rfl⟩
  exact ⟨e, e', φ, ⟨hφ.contDiff, hφ.hasCompactSupport, Set.subset_univ _⟩, t, ht, rfl⟩

/-! ## Point masses -/

/-- The point mass at a field of period one satisfies (P1). -/
theorem isStationaryLaw_dirac {a : CoeffSpace d} (ha : ∀ z, translateCoeff z a = a) :
    IsStationaryLaw (Measure.dirac a) := fun z => by
  rw [Measure.map_dirac' (measurable_translateCoeff z), ha]

/-- A point mass satisfies (P2). -/
theorem isUnitRangeLaw_dirac (a : CoeffSpace d) : IsUnitRangeLaw (Measure.dirac a) := by
  intro U V _ _ _
  rw [ProbabilityTheory.Indep_iff]
  intro s t hs ht
  have hs' := coeffSigma_le U s hs
  have ht' := coeffSigma_le V t ht
  rw [Measure.dirac_apply' a (hs'.inter ht'), Measure.dirac_apply' a hs',
    Measure.dirac_apply' a ht']
  by_cases h1 : a ∈ s <;> by_cases h2 : a ∈ t <;> simp [h1, h2]

/-! ## Points are measurable -/

theorem vecDot_sq_le (x y : Vec d) : vecDot x y ^ 2 ≤ vecNormSq x * vecNormSq y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simpa [vecNormSq, vecDot, sq] using h

/-- An elliptic matrix has entries at most `Λ` in absolute value. -/
theorem IsEllipticMatrix.abs_entry_le {lam Lam : ℝ} {A : Mat d} (hA : IsEllipticMatrix lam Lam A)
    (i j : Fin d) : |A i j| ≤ Lam := by
  obtain ⟨hlam, hle, h1, h2⟩ := hA
  have hLam : 0 < Lam := hlam.trans_le hle
  have hdet : IsUnit A.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have h3 := h1 (x - y)
    rw [matVecMul_eq_mulVec, Matrix.mulVec_sub, sub_eq_zero.2 hxy, vecDot_eq_dotProduct,
      dotProduct_zero] at h3
    have h4 : vecNormSq (x - y) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h3 hlam) (vecNormSq_nonneg _)
    exact sub_eq_zero.1 (vecNormSq_eq_zero.1 h4)
  set e : Vec d := Pi.single j 1 with he
  have h3 := h2 (A *ᵥ e)
  rw [matVecMul_eq_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec] at h3
  have h4 := vecDot_sq_le (A *ᵥ e) e
  have h5 : vecNormSq e = 1 := by simp [he, vecNormSq, vecDot_eq_dotProduct]
  rw [h5, mul_one] at h4
  set N := vecNormSq (A *ᵥ e) with hN
  have hN0 : 0 ≤ N := vecNormSq_nonneg _
  have h6 : N ≤ Lam ^ 2 := by
    have h7 : N ≤ Lam * vecDot (A *ᵥ e) e := by
      rw [inv_mul_le_iff₀ hLam] at h3; exact h3
    by_contra hcon
    push Not at hcon
    have h8 : N ^ 2 ≤ Lam ^ 2 * N := by
      calc N ^ 2 ≤ (Lam * vecDot (A *ᵥ e) e) ^ 2 := by gcongr
        _ = Lam ^ 2 * vecDot (A *ᵥ e) e ^ 2 := by ring
        _ ≤ Lam ^ 2 * N := by gcongr
    have h9 : 0 < N := lt_trans (by positivity) hcon
    nlinarith
  have h7 : A i j ^ 2 ≤ N := by
    have h8 : (A *ᵥ e) i = A i j := by simp [he]
    rw [← h8, hN, vecNormSq, vecDot, sq]
    exact Finset.single_le_sum (f := fun i => (A *ᵥ e) i * (A *ᵥ e) i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq (h7.trans h6) hLam.le

theorem CoeffSpace.locallyIntegrable_entry (a : CoeffSpace d) (i j : Fin d) :
    LocallyIntegrable (fun x => a.field x i j) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Vec d)
  obtain ⟨lam, Lam, _, _, h⟩ := a.2 (max R 1) (by positivity)
  have hm : AEStronglyMeasurable (fun x => a.field x i j) volume :=
    (continuous_id.matrix_elem i j).comp_aestronglyMeasurable a.1.aestronglyMeasurable
  refine Measure.integrableOn_of_bounded (M := Lam) hK.measure_lt_top.ne hm ?_
  rw [ae_restrict_iff' hK.measurableSet]
  filter_upwards [h] with x hx hxK
  exact (hx (Metric.ball_subset_ball (le_max_left _ _) (hR hxK))).abs_entry_le i j

/-- Smooth functions supported in the ball of radius `n`, as functions on this ball. -/
def testSet (d n : ℕ) : Set C(Metric.closedBall (0 : Vec d) n, ℝ) :=
  {ψ | ∃ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ tsupport φ ⊆ Metric.closedBall 0 n ∧
    ∀ x, ψ x = φ x}

/-- There are countably many tests such that a locally integrable function whose integrals against
them vanish is zero almost everywhere. -/
theorem exists_countable_tests (d : ℕ) : ∃ T : Set (Vec d → ℝ), T.Countable ∧
    (∀ φ ∈ T, IsLocalTest Set.univ φ) ∧ ∀ f : Vec d → ℝ, LocallyIntegrable f volume →
      (∀ φ ∈ T, ∫ x, f x * φ x = 0) → f =ᵐ[volume] 0 := by
  have hc : ∀ n : ℕ, ∃ c ⊆ testSet d n, c.Countable ∧ testSet d n ⊆ closure c := fun n =>
    (TopologicalSpace.IsSeparable.of_separableSpace (testSet d n)).exists_countable_dense_subset
  choose c hcs hcc hcd using hc
  choose! ext hext using fun n ψ (h : ψ ∈ testSet d n) => h
  have hball : ∀ n : ℕ, IsCompact (Metric.closedBall (0 : Vec d) n) := fun n =>
    isCompact_closedBall _ _
  refine ⟨⋃ n, ext n '' c n, Set.countable_iUnion fun n => (hcc n).image _, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨n, ψ, hψ, rfl⟩ := Set.mem_iUnion.1 hφ
    obtain ⟨h1, h2, _⟩ := hext n ψ (hcs n hψ)
    exact ⟨h1, (hball n).of_isClosed_subset (isClosed_tsupport _) h2, Set.subset_univ _⟩
  · intro f hf hT
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hf fun φ hφ hφc => ?_
    obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : Vec d)
    obtain ⟨n, hn⟩ := exists_nat_ge R
    have hφn : tsupport φ ⊆ Metric.closedBall 0 n :=
      hR.trans (Metric.closedBall_subset_closedBall hn)
    set B := Metric.closedBall (0 : Vec d) n with hB
    let ψ : C(B, ℝ) := ⟨fun x => φ x, hφ.continuous.comp continuous_subtype_val⟩
    have hψ : ψ ∈ testSet d n := ⟨φ, hφ, hφn, fun _ => rfl⟩
    have hfB : IntegrableOn f B volume := hf.integrableOn_isCompact (hball n)
    set I := ∫ x in B, |f x| with hI
    have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
    have hint : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → tsupport χ ⊆ B →
        Integrable (fun x => f x * χ x) volume := fun χ h1 h2 => by
      have h := hf.integrable_smul_right_of_hasCompactSupport h1.continuous
        ((hball n).of_isClosed_subset (isClosed_tsupport _) h2)
      simpa only [smul_eq_mul] using h
    have hsmall : ∀ δ > 0, |∫ x, f x * φ x| ≤ δ * I := by
      intro δ hδ
      obtain ⟨ψ', hψ', hdist⟩ := Metric.mem_closure_iff.1 (hcd n hψ) δ hδ
      obtain ⟨h1, h2, h3⟩ := hext n ψ' (hcs n hψ')
      have h4 := hT _ (Set.mem_iUnion.2 ⟨n, ψ', hψ', rfl⟩)
      have hzero : ∀ x, x ∉ B → f x * φ x - f x * ext n ψ' x = 0 := fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφn h),
          image_eq_zero_of_notMem_tsupport fun h => hx (h2 h)]
        ring
      calc |∫ x, f x * φ x| = |∫ x, (f x * φ x - f x * ext n ψ' x)| := by
            rw [integral_sub (hint φ hφ hφn) (hint _ h1 h2), h4, sub_zero]
        _ = |∫ x in B, (f x * φ x - f x * ext n ψ' x)| := by
            rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
        _ ≤ ∫ x in B, δ * |f x| := by
            rw [← Real.norm_eq_abs]
            refine norm_integral_le_of_norm_le (hfB.abs.const_mul δ) ?_
            refine (ae_restrict_iff' (hball n).measurableSet).2 (Filter.Eventually.of_forall ?_)
            intro x hx
            have h5 := (ContinuousMap.dist_apply_le_dist (f := ψ) (g := ψ') ⟨x, hx⟩).trans hdist.le
            rw [h3, Real.dist_eq] at h5
            rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
        _ = δ * I := integral_const_mul _ _
    have h0 : ∫ x, f x * φ x = 0 := by
      rw [← abs_nonpos_iff]
      refine le_of_forall_pos_le_add fun η hη => ?_
      have h := hsmall (η / (I + 1)) (by positivity)
      have h6 : η / (I + 1) * I ≤ η := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    simpa [mul_comm] using h0

/-- A field is determined by its integrals against the tests `T`. -/
theorem CoeffSpace.eq_of_coeffPairing_eq {T : Set (Vec d → ℝ)}
    (hT : ∀ φ ∈ T, IsLocalTest Set.univ φ)
    (hsep : ∀ f : Vec d → ℝ, LocallyIntegrable f volume →
      (∀ φ ∈ T, ∫ x, f x * φ x = 0) → f =ᵐ[volume] 0) {a b : CoeffSpace d}
    (h : ∀ φ ∈ T, ∀ i j : Fin d, coeffPairing (Pi.single j 1) (Pi.single i 1) φ b =
      coeffPairing (Pi.single j 1) (Pi.single i 1) φ a) : b = a := by
  have hi : ∀ (c : CoeffSpace d) (i j : Fin d), ∀ φ ∈ T,
      Integrable (fun x => c.field x i j * φ x) volume := fun c i j φ hφ => by
    have h := (c.locallyIntegrable_entry i j).integrable_smul_right_of_hasCompactSupport
      (hT φ hφ).contDiff.continuous (hT φ hφ).hasCompactSupport
    simpa only [smul_eq_mul] using h
  have hp : ∀ (c : CoeffSpace d) (i j : Fin d) (φ : Vec d → ℝ),
      coeffPairing (Pi.single j 1) (Pi.single i 1) φ c = ∫ x, c.field x i j * φ x := by
    intro c i j φ
    unfold coeffPairing
    congr 1
    funext x
    rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, Matrix.mulVec_single_one,
      single_one_dotProduct, Matrix.col_apply]
  have hent : ∀ i j, (fun x => b.field x i j - a.field x i j) =ᵐ[volume] 0 := by
    intro i j
    refine hsep _ ((b.locallyIntegrable_entry i j).sub (a.locallyIntegrable_entry i j)) ?_
    intro φ hφ
    have h1 := h φ hφ i j
    rw [hp, hp] at h1
    simp only [sub_mul]
    rw [integral_sub (hi b i j φ hφ) (hi a i j φ hφ), h1, sub_self]
  refine Subtype.ext (AEEqFun.ext ?_)
  have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i j, b.field x i j - a.field x i j = 0 := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact hent i
  filter_upwards [hall] with x hx
  ext i j
  exact sub_eq_zero.1 (hx i j)

/-- Points of the coefficient space are measurable. Hence, under the point mass at a field, a
property holds almost surely exactly when it holds for this field, and every function is
integrable. -/
instance instMeasurableSingletonClassCoeffSpace : MeasurableSingletonClass (CoeffSpace d) := by
  refine ⟨fun a => ?_⟩
  obtain ⟨T, hTc, hT, hsep⟩ := exists_countable_tests d
  have h : ({a} : Set (CoeffSpace d)) = ⋂ φ ∈ T, ⋂ i : Fin d, ⋂ j : Fin d,
      coeffPairing (Pi.single j 1) (Pi.single i 1) φ ⁻¹'
        {coeffPairing (Pi.single j 1) (Pi.single i 1) φ a} := by
    ext b
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun h φ _ i j => by rw [h], fun h => CoeffSpace.eq_of_coeffPairing_eq hT hsep h⟩
  rw [h]
  exact MeasurableSet.biInter hTc fun φ hφ => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j =>
      measurable_coeffPairing _ _ (hT φ hφ) (measurableSet_singleton _)

end HDHC
