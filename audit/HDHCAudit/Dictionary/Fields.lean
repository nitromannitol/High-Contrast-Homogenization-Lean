import HDHCAudit.Dictionary.Contrast
import HDHC.Defs.SanityField
import HDHC.Proofs.Foundation.ResponseMeasurable

/-!
# Dictionary: samples, sigma-fields, laws and the assumptions

A sample of the vocabulary is a field that is defined at every point of `ℝ^d` with its Euclidean
distance. `HDHC.CoeffSpace` consists of classes of fields modulo equality almost everywhere, on
`ℝ^d` with the maximum distance. `Sample.toCoeff` takes a sample to its class.

The sigma-field of the samples in a set is the preimage under `Sample.toCoeff` of the sigma-field
of the classes, so no measurable function of the sample separates two samples of one class. A law
`P` on the samples becomes the law `P.map Sample.toCoeff` on the classes, and the assumptions, the
expectation of `A(Q_L)`, the sample contrast and the length are carried over.
-/

open MeasureTheory Set Matrix
open scoped ENNReal ContDiff

namespace HDHCAudit

variable {d : ℕ}

/-! ## The two norms -/

theorem norm_toLp_le (x : HDHC.Vec d) : ‖(WithLp.toLp 2 x : Space d)‖ ≤ d * ‖x‖ := by
  have h0 : 0 ≤ d * ‖x‖ := by positivity
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left h0]
  refine (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _).trans ?_
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => norm_nonneg _) ?_ 2
  refine (Finset.sum_le_sum fun i _ => norm_le_pi_norm x i).trans ?_
  simp

theorem norm_ofLp_le (y : Space d) : ‖(y.ofLp : HDHC.Vec d)‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le y i

/-! ## Ellipticity and local boundedness -/

private theorem sq_sum_abs_le (ξ : HDHC.Vec d) : (∑ i, |ξ i|) ^ 2 ≤ d * (ξ ⬝ᵥ ξ) := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |ξ i|)
  simpa [dotProduct, sq_abs, ← sq] using h

private theorem abs_mulVec_le {B : Mat d} {N : ℝ} (hB : ∀ i j, |B i j| ≤ N) (ξ : HDHC.Vec d)
    (i : Fin d) : |(B *ᵥ ξ) i| ≤ N * ∑ j, |ξ j| := by
  change |∑ j, B i j * ξ j| ≤ N * ∑ j, |ξ j|
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hB i j) (abs_nonneg _)

private theorem dotProduct_mulVec_le {B : Mat d} {N : ℝ} (hN : 0 ≤ N) (hB : ∀ i j, |B i j| ≤ N)
    (ξ : HDHC.Vec d) : ξ ⬝ᵥ B *ᵥ ξ ≤ N * d * (ξ ⬝ᵥ ξ) := by
  have h : ξ ⬝ᵥ B *ᵥ ξ ≤ (∑ i, |ξ i|) * (N * ∑ j, |ξ j|) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_mulVec_le hB ξ i) (abs_nonneg _)
  calc ξ ⬝ᵥ B *ᵥ ξ ≤ N * (∑ i, |ξ i|) ^ 2 := h.trans_eq (by ring)
    _ ≤ N * (d * (ξ ⬝ᵥ ξ)) := mul_le_mul_of_nonneg_left (sq_sum_abs_le ξ) hN
    _ = N * d * (ξ ⬝ᵥ ξ) := by ring

private theorem mulVec_dotProduct_le {B : Mat d} {N : ℝ} (hB : ∀ i j, |B i j| ≤ N)
    (ξ : HDHC.Vec d) : (B *ᵥ ξ) ⬝ᵥ (B *ᵥ ξ) ≤ (N * d) ^ 2 * (ξ ⬝ᵥ ξ) := by
  have h : ∀ i, (B *ᵥ ξ) i * (B *ᵥ ξ) i ≤ N ^ 2 * (d * (ξ ⬝ᵥ ξ)) := fun i => by
    have h1 := abs_mulVec_le hB ξ i
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow, sq ((B *ᵥ ξ) i)] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (sq_sum_abs_le ξ) (sq_nonneg N))
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem dotProduct_symPart (A : Mat d) (ξ : HDHC.Vec d) :
    ξ ⬝ᵥ symPart A *ᵥ ξ = ξ ⬝ᵥ A *ᵥ ξ := by
  have h : ξ ⬝ᵥ Aᵀ *ᵥ ξ = ξ ⬝ᵥ A *ᵥ ξ := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  rw [symPart, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, h, smul_eq_mul]
  ring

private theorem dotProduct_self_nonneg' (ξ : HDHC.Vec d) : 0 ≤ ξ ⬝ᵥ ξ :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (ξ i)

/-- Bounds for the entries of `A` and of `s⁻¹` give ellipticity constants. -/
theorem isEllipticMatrix_of_bounds {A : Mat d} {N : ℝ} (hN : 1 ≤ N) (hs : (symPart A).PosDef)
    (hA : ∀ i j, |A i j| ≤ N) (hinv : ∀ i j, |(symPart A)⁻¹ i j| ≤ N) :
    HDHC.IsEllipticMatrix (N * (d + 1))⁻¹ ((N * (d + 1)) ^ 3) A := by
  set c : ℝ := N * (d + 1) with hc
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hNd : N * d ≤ c := mul_le_mul_of_nonneg_left (by linarith) hN0
  have hc1 : 1 ≤ c := one_le_mul_of_one_le_of_one_le hN (by simp)
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  have hsym : (symPart A)ᵀ = symPart A := by simpa using hs.isHermitian.eq
  have hdet : IsUnit (symPart A).det := (isUnit_iff_isUnit_det _).1 hs.isUnit
  have low : ∀ ξ : HDHC.Vec d, c⁻¹ * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ A *ᵥ ξ := by
    intro ξ
    set η := (symPart A)⁻¹ *ᵥ ξ with hη
    have hsη : symPart A *ᵥ η = ξ := by
      rw [hη, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    have hηs : η ⬝ᵥ symPart A *ᵥ ξ = ξ ⬝ᵥ ξ := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsym, hsη]
    have hq := hs.posSemidef.dotProduct_mulVec_nonneg (ξ - c⁻¹ • η)
    have hb : η ⬝ᵥ ξ ≤ c * (ξ ⬝ᵥ ξ) := by
      rw [dotProduct_comm]
      exact (dotProduct_mulVec_le hN0 hinv ξ).trans
        (mul_le_mul_of_nonneg_right hNd (dotProduct_self_nonneg' ξ))
    simp only [star_trivial, mulVec_sub, mulVec_smul, hsη, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, hηs, smul_eq_mul] at hq
    rw [← dotProduct_symPart]
    have h2 : c⁻¹ * (c⁻¹ * (η ⬝ᵥ ξ)) ≤ c⁻¹ * (ξ ⬝ᵥ ξ) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hc0.le)
      refine (mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hc0.le)).trans_eq ?_
      rw [inv_mul_cancel_left₀ hc0.ne']
    linarith
  have hAdet : IsUnit A.det := by
    rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
    intro x y hxy
    have h0 : A *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    have h1 := low (x - y)
    rw [h0, dotProduct_zero] at h1
    have h2 : (x - y) ⬝ᵥ (x - y) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 (inv_pos.2 hc0)) (dotProduct_self_nonneg' _)
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h2)
  have hle : c⁻¹ ≤ c ^ 3 := (inv_le_one_of_one_le₀ hc1).trans (one_le_pow₀ hc1)
  refine ⟨inv_pos.2 hc0, hle, low, fun ξ => ?_⟩
  change (c ^ 3)⁻¹ * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ A⁻¹ *ᵥ ξ
  set η := A⁻¹ *ᵥ ξ with hη
  have hAη : A *ᵥ η = ξ := by rw [hη, mulVec_mulVec, mul_nonsing_inv _ hAdet, one_mulVec]
  have h1 : ξ ⬝ᵥ ξ ≤ c ^ 2 * (η ⬝ᵥ η) := by
    have h := mulVec_dotProduct_le hA η
    rw [hAη] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hNd 2) (dotProduct_self_nonneg' η))
  calc (c ^ 3)⁻¹ * (ξ ⬝ᵥ ξ) ≤ (c ^ 3)⁻¹ * (c ^ 2 * (η ⬝ᵥ η)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = c⁻¹ * (η ⬝ᵥ η) := by field_simp
    _ ≤ η ⬝ᵥ A *ᵥ η := low η
    _ = ξ ⬝ᵥ η := by rw [hAη, dotProduct_comm]

/-- An elliptic matrix has a positive definite symmetric part. -/
theorem posDef_symPart_of_elliptic {lam Lam : ℝ} {A : Mat d}
    (h : HDHC.IsEllipticMatrix lam Lam A) : (symPart A).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun ξ hξ => ?_
  · refine IsHermitian.ext fun i j => ?_
    simp [symPart, add_comm]
  · rw [star_trivial, dotProduct_symPart]
    have h0 : 0 < ξ ⬝ᵥ ξ :=
      (dotProduct_self_nonneg' ξ).lt_of_ne' fun h => hξ (dotProduct_self_eq_zero.1 h)
    exact (mul_pos h.1 h0).trans_le (h.2.2.1 ξ)

/-- The entries of `s⁻¹` of an elliptic matrix are at most `λ⁻¹`. -/
theorem abs_inv_symPart_le {lam Lam : ℝ} {A : Mat d} (h : HDHC.IsEllipticMatrix lam Lam A)
    (i j : Fin d) : |(symPart A)⁻¹ i j| ≤ lam⁻¹ := by
  have hdet : IsUnit (symPart A).det :=
    (isUnit_iff_isUnit_det _).1 (posDef_symPart_of_elliptic h).isUnit
  set η : HDHC.Vec d := (symPart A)⁻¹ *ᵥ Pi.single j 1 with hη
  have hij : (symPart A)⁻¹ i j = η i := by rw [hη, mulVec_single_one]; rfl
  have hsη : symPart A *ᵥ η = Pi.single j 1 := by
    rw [hη, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have h1 : lam * (η ⬝ᵥ η) ≤ η j := by
    refine (h.2.2.1 η).trans_eq ?_
    change η ⬝ᵥ A *ᵥ η = η j
    rw [← dotProduct_symPart, hsη, dotProduct_single_one]
  have hle : ∀ k, η k ^ 2 ≤ η ⬝ᵥ η := fun k => by
    rw [sq]
    exact Finset.single_le_sum (f := fun i => η i * η i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  have h0 := dotProduct_self_nonneg' η
  have h2 : (lam * (η ⬝ᵥ η)) ^ 2 ≤ η ⬝ᵥ η :=
    (pow_le_pow_left₀ (mul_nonneg h.1.le h0) h1 2).trans (hle j)
  have h3 : lam ^ 2 * (η ⬝ᵥ η) ≤ 1 := by
    rcases h0.eq_or_lt with h4 | h4
    · rw [← h4, mul_zero]
      exact zero_le_one
    · refine le_of_mul_le_mul_right ?_ h4
      rw [one_mul]
      exact le_trans (le_of_eq (by ring)) h2
  rw [hij]
  refine abs_le_of_sq_le_sq ?_ (inv_nonneg.2 h.1.le)
  refine (hle i).trans ?_
  rw [inv_pow, ← one_div, le_div_iff₀' (pow_pos h.1 2)]
  exact h3

/-! ## A sample and its class -/

theorem ae_elliptic_of_sample (s : Sample d) :
    HDHC.IsAELocallyUniformlyElliptic fun x : HDHC.Vec d => s.1 (WithLp.toLp 2 x) := by
  intro R hR
  obtain ⟨M, hM⟩ := s.2.bounded (d * R)
  have hN : (1 : ℝ) ≤ max M 1 := le_max_right _ _
  have hc1 : 1 ≤ max M 1 * ((d : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hN (by simp)
  refine ⟨(max M 1 * (d + 1))⁻¹, (max M 1 * (d + 1)) ^ 3,
    inv_pos.2 (zero_lt_one.trans_le hc1),
    (inv_le_one_of_one_le₀ hc1).trans (one_le_pow₀ hc1), ?_⟩
  have h := (PiLp.volume_preserving_toLp (Fin d)).quasiMeasurePreserving
  filter_upwards [h.ae s.2.posDef, h.ae hM] with x hpos hb hx
  have hn : ‖(WithLp.toLp 2 x : Space d)‖ ≤ d * R :=
    (norm_toLp_le x).trans
      (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hx).le (by positivity))
  exact isEllipticMatrix_of_bounds hN hpos (fun i j => (hb hn i j).1.trans (le_max_left _ _))
    fun i j => (hb hn i j).2.trans (le_max_left _ _)

theorem stronglyMeasurable_sample (s : Sample d) :
    StronglyMeasurable fun x : HDHC.Vec d => s.1 (WithLp.toLp 2 x) := by
  have h : Measurable fun x : HDHC.Vec d => fun i j => s.1 (WithLp.toLp 2 x) i j :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
      (s.2.measurable i j).comp (PiLp.volume_preserving_toLp (Fin d)).measurable
  have hc : Continuous fun f : Fin d → Fin d → ℝ => (Matrix.of f : Mat d) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  exact hc.comp_stronglyMeasurable h.stronglyMeasurable

private noncomputable def aeFieldOf (s : Sample d) : HDHC.AEField d :=
  AEEqFun.mk (fun x => s.1 (WithLp.toLp 2 x)) (stronglyMeasurable_sample s).aestronglyMeasurable

private theorem coeFn_aeFieldOf (s : Sample d) :
    aeFieldOf s =ᵐ[volume] fun x => s.1 (WithLp.toLp 2 x) :=
  AEEqFun.coeFn_mk _ _

/-- The class of a sample, as an element of the coefficient space. -/
noncomputable def Sample.toCoeff (s : Sample d) : HDHC.CoeffSpace d :=
  ⟨aeFieldOf s, fun R hR => by
    obtain ⟨lam, Lam, h1, h2, h⟩ := ae_elliptic_of_sample s R hR
    refine ⟨lam, Lam, h1, h2, ?_⟩
    filter_upwards [h, coeFn_aeFieldOf s] with x hx hx' hb
    rw [hx']
    exact hx hb⟩

theorem field_toCoeff (s : Sample d) :
    ∀ᵐ x : HDHC.Vec d, (Sample.toCoeff s).field x = s.1 (WithLp.toLp 2 x) :=
  coeFn_aeFieldOf s

theorem measurable_field_entry (a : HDHC.CoeffSpace d) (i j : Fin d) :
    Measurable fun x => a.field x i j :=
  ((continuous_id.matrix_elem i j).comp_stronglyMeasurable a.1.stronglyMeasurable).measurable

theorem isSample_field (a : HDHC.CoeffSpace d) : IsSample fun y : Space d => a.field y.ofLp := by
  have hq := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving
  refine ⟨fun i j => (measurable_field_entry a i j).comp
    (PiLp.volume_preserving_ofLp (Fin d)).measurable, ?_, fun R => ?_⟩
  · have h : ∀ᵐ x : HDHC.Vec d, (symPart (a.field x)).PosDef := by
      have hn : ∀ n : ℕ, ∀ᵐ x : HDHC.Vec d,
          x ∈ Metric.ball (0 : HDHC.Vec d) (n + 1) → (symPart (a.field x)).PosDef := fun n => by
        obtain ⟨lam, Lam, -, -, h⟩ := a.2 (n + 1) (by positivity)
        exact h.mono fun x hx hb => posDef_symPart_of_elliptic (hx hb)
      filter_upwards [ae_all_iff.2 hn] with x hx
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact hx n (mem_ball_zero_iff.2 (hn.trans (lt_add_one _)))
    exact hq.ae h
  · obtain ⟨lam, Lam, -, -, h⟩ := a.2 (|R| + 1) (by positivity)
    refine ⟨max Lam lam⁻¹, (hq.ae h).mono fun y hy hR i j => ?_⟩
    have he := hy (mem_ball_zero_iff.2 (((norm_ofLp_le y).trans hR).trans_lt
      ((le_abs_self R).trans_lt (lt_add_one _))))
    exact ⟨(he.abs_entry_le i j).trans (le_max_left _ _),
      (abs_inv_symPart_le he i j).trans (le_max_right _ _)⟩

/-- A representative of a class, as a sample. -/
noncomputable def toSample (a : HDHC.CoeffSpace d) : Sample d :=
  ⟨fun y => a.field y.ofLp, isSample_field a⟩

theorem toCoeff_toSample (a : HDHC.CoeffSpace d) : Sample.toCoeff (toSample a) = a :=
  Subtype.ext (AEEqFun.ext (coeFn_aeFieldOf (toSample a)))

theorem translate_intVec (z : Fin d → ℤ) (x : HDHC.Vec d) :
    (WithLp.toLp 2 x : Space d) + intPoint z = WithLp.toLp 2 (x + HDHC.intVec z) :=
  (WithLp.toLp_add 2 x (HDHC.intVec z)).symm

theorem toCoeff_translate (z : Fin d → ℤ) (s : Sample d) :
    Sample.toCoeff (translate z s) = HDHC.translateCoeff z (Sample.toCoeff s) := by
  refine Subtype.ext (AEEqFun.ext ?_)
  have h := (measurePreserving_add_right (volume : Measure (HDHC.Vec d))
    (HDHC.intVec z)).quasiMeasurePreserving.tendsto_ae (coeFn_aeFieldOf s)
  filter_upwards [coeFn_aeFieldOf (translate z s), HDHC.translateField_ae z (aeFieldOf s), h]
    with x h1 h2 h3
  refine h1.trans (Eq.trans ?_ (h2.trans h3).symm)
  exact congrArg s.1 (translate_intVec z x)

/-! ## The sigma-fields -/

theorem isLocalTest_comp_toLp {U : Set (HDHC.Vec d)} {ψ : Space d → ℝ} (h1 : ContDiff ℝ ∞ ψ)
    (h2 : HasCompactSupport ψ) (h3 : tsupport ψ ⊆ WithLp.ofLp ⁻¹' U) :
    HDHC.IsLocalTest U fun x => ψ (WithLp.toLp 2 x) := by
  set e := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ
  exact
    { contDiff := h1.comp e.symm.contDiff
      hasCompactSupport := h2.comp_homeomorph e.symm.toHomeomorph
      tsupport_subset :=
        (tsupport_comp_eq_preimage ψ e.symm.toHomeomorph).trans_subset (preimage_mono h3) }

theorem test_comp_ofLp {U : Set (HDHC.Vec d)} {φ : HDHC.Vec d → ℝ} (h : HDHC.IsLocalTest U φ) :
    ContDiff ℝ ∞ (fun y : Space d => φ y.ofLp) ∧
      HasCompactSupport (fun y : Space d => φ y.ofLp) ∧
      tsupport (fun y : Space d => φ y.ofLp) ⊆ WithLp.ofLp ⁻¹' U := by
  set e := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ
  exact ⟨h.contDiff.comp e.contDiff, h.hasCompactSupport.comp_homeomorph e.toHomeomorph,
    (tsupport_comp_eq_preimage φ e.toHomeomorph).trans_subset (preimage_mono h.tsupport_subset)⟩

theorem integrable_entry_mul (s : Sample d) (i j : Fin d) {ψ : Space d → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) : Integrable fun y => s.1 y i j * ψ y := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := s.2.bounded R
  refine Integrable.mono' ((hψ.integrable_of_hasCompactSupport hc).norm.const_mul M)
    ((s.2.measurable i j).aestronglyMeasurable.mul hψ.aestronglyMeasurable) ?_
  filter_upwards [hM] with y hy
  rw [norm_mul, Real.norm_eq_abs (s.1 y i j)]
  by_cases h0 : ψ y = 0
  · simp [h0]
  have hn : ‖y‖ ≤ R := by simpa using hR (subset_tsupport _ h0)
  exact mul_le_mul_of_nonneg_right (hy hn i j).1 (norm_nonneg _)

theorem coeffPairing_toCoeff (s : Sample d) (e e' : HDHC.Vec d) {φ : HDHC.Vec d → ℝ}
    (hφ : HDHC.IsLocalTest univ φ) :
    HDHC.coeffPairing e e' φ (Sample.toCoeff s) =
      ∑ i, ∑ j, e' i * e j * ∫ y : Space d, s.1 y i j * φ y.ofLp := by
  have hψ := test_comp_ofLp hφ
  have hint : ∀ i j, Integrable fun y : Space d => e' i * e j * (s.1 y i j * φ y.ofLp) :=
    fun i j => (integrable_entry_mul s i j hψ.1.continuous hψ.2.1).const_mul _
  have h1 : HDHC.coeffPairing e e' φ (Sample.toCoeff s) =
      ∫ x : HDHC.Vec d, e' ⬝ᵥ s.1 (WithLp.toLp 2 x) *ᵥ e * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [field_toCoeff s] with x hx
    rw [hx]
    rfl
  have he : MeasurableEmbedding (WithLp.ofLp : Space d → HDHC.Vec d) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  have h2 : (∫ x : HDHC.Vec d, e' ⬝ᵥ s.1 (WithLp.toLp 2 x) *ᵥ e * φ x) =
      ∫ y : Space d, ∑ i, ∑ j, e' i * e j * (s.1 y i j * φ y.ofLp) := by
    rw [← (PiLp.volume_preserving_ofLp (Fin d)).integral_comp he]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [WithLp.toLp_ofLp, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- The sigma-field of the samples in a set is that of their classes in the same set. -/
theorem restrictionSigma_eq (U : Set (HDHC.Vec d)) :
    restrictionSigma (WithLp.ofLp ⁻¹' U : Set (Space d)) =
      (HDHC.coeffSigma d U).comap Sample.toCoeff := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ψ => iSup_le fun hψ => iSup_le fun i => iSup_le fun j => ?_
    have hφ := isLocalTest_comp_toLp hψ.1 hψ.2.1 hψ.2.2
    have hg : Measurable[HDHC.coeffSigma d U]
        (HDHC.coeffPairing (Pi.single j 1) (Pi.single i 1) fun x => ψ (WithLp.toLp 2 x)) :=
      fun t ht => MeasurableSpace.measurableSet_generateFrom ⟨_, _, _, hφ, t, ht, rfl⟩
    have hf : (fun s : Sample d => ∫ x, s.1 x i j * ψ x) =
        (HDHC.coeffPairing (Pi.single j 1) (Pi.single i 1) fun x => ψ (WithLp.toLp 2 x)) ∘
          Sample.toCoeff := by
      funext s
      have hu : HDHC.IsLocalTest univ fun x => ψ (WithLp.toLp 2 x) :=
        ⟨hφ.contDiff, hφ.hasCompactSupport, subset_univ _⟩
      rw [Function.comp_apply, coeffPairing_toCoeff s _ _ hu]
      simp [Pi.single_apply]
    rw [hf, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le
  · rw [HDHC.coeffSigma, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨_, ⟨e, e', φ, hφ, t, ht, rfl⟩, rfl⟩
    let _ : MeasurableSpace (Sample d) := restrictionSigma (WithLp.ofLp ⁻¹' U : Set (Space d))
    have hu : HDHC.IsLocalTest univ φ := ⟨hφ.contDiff, hφ.hasCompactSupport, subset_univ _⟩
    have hm : Measurable fun s => HDHC.coeffPairing e e' φ (Sample.toCoeff s) := by
      simp only [coeffPairing_toCoeff _ _ _ hu]
      refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        Measurable.const_mul (Measurable.of_comap_le ?_) _
      exact le_iSup_of_le (fun y : Space d => φ y.ofLp) (le_iSup_of_le (test_comp_ofLp hφ)
        (le_iSup_of_le i (le_iSup_of_le j le_rfl)))
    exact hm ht

theorem sigma_eq_comap :
    (inferInstance : MeasurableSpace (Sample d)) =
      (inferInstance : MeasurableSpace (HDHC.CoeffSpace d)).comap Sample.toCoeff :=
  restrictionSigma_eq (univ : Set (HDHC.Vec d))

theorem measurable_toCoeff : Measurable (Sample.toCoeff (d := d)) :=
  Measurable.of_comap_le sigma_eq_comap.ge

theorem exists_preimage {A : Set (Sample d)} (hA : MeasurableSet A) :
    ∃ B : Set (HDHC.CoeffSpace d), MeasurableSet B ∧ Sample.toCoeff ⁻¹' B = A :=
  sigma_eq_comap.le A hA

theorem measurable_toSample : Measurable (toSample (d := d)) := by
  intro A hA
  obtain ⟨B, hB, rfl⟩ := exists_preimage hA
  convert hB using 1
  ext a
  simp [toCoeff_toSample]

/-- A measurable function of the sample depends only on the class of the sample. -/
theorem apply_toSample_toCoeff {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : Sample d → β} (hf : Measurable f) (s : Sample d) :
    f (toSample (Sample.toCoeff s)) = f s := by
  obtain ⟨B, -, hB⟩ := exists_preimage (hf (measurableSet_singleton (f s)))
  have h1 : Sample.toCoeff s ∈ B := by
    change s ∈ Sample.toCoeff ⁻¹' B
    rw [hB]
    rfl
  have h2 : toSample (Sample.toCoeff s) ∈ Sample.toCoeff ⁻¹' B := by
    change Sample.toCoeff (toSample (Sample.toCoeff s)) ∈ B
    rwa [toCoeff_toSample]
  rw [hB] at h2
  exact h2

/-! ## The law of the classes -/

/-- What holds for the classes of almost all samples holds for almost all classes. -/
theorem ae_map_toCoeff {P : Measure (Sample d)} {p : HDHC.CoeffSpace d → Prop}
    (h : ∀ᵐ s ∂P, p (Sample.toCoeff s)) : ∀ᵐ a ∂P.map Sample.toCoeff, p a := by
  obtain ⟨t, ht, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  obtain ⟨B, hB, hBt⟩ := exists_preimage htm
  refine ae_iff.2 (measure_mono_null (t := B) (fun a ha => ?_) ?_)
  · have h1 : toSample a ∈ t := ht (by simpa [toCoeff_toSample] using ha)
    rw [← hBt] at h1
    simpa [toCoeff_toSample] using h1
  · rw [Measure.map_apply measurable_toCoeff hB, hBt, ht0]

theorem isStationaryLaw_map {P : Measure (Sample d)}
    (h : ∀ z : Fin d → ℤ, MeasurePreserving (translate z) P P) :
    HDHC.IsStationaryLaw (P.map Sample.toCoeff) := fun z => by
  have hc : HDHC.translateCoeff z ∘ Sample.toCoeff = Sample.toCoeff ∘ translate (d := d) z :=
    funext fun s => (toCoeff_translate z s).symm
  rw [Measure.map_map (HDHC.measurable_translateCoeff z) measurable_toCoeff, hc,
    ← Measure.map_map measurable_toCoeff (h z).measurable, (h z).map_eq]

/-- (P2) of the vocabulary implies (P2) of `HDHC`. -/
theorem isUnitRangeLaw_map {P : Measure (Sample d)}
    (h : ∀ U V : Set (Space d), MeasurableSet U → MeasurableSet V →
      (∀ x ∈ U, ∀ y ∈ V, ∃ i, 1 ≤ |x i - y i|) →
        ProbabilityTheory.Indep (restrictionSigma U) (restrictionSigma V) P) :
    HDHC.IsUnitRangeLaw (P.map Sample.toCoeff) := by
  intro U V hU hV hsep
  have hm := (PiLp.volume_preserving_ofLp (Fin d)).measurable
  have hd : ∀ x ∈ (WithLp.ofLp ⁻¹' U : Set (Space d)),
      ∀ y ∈ (WithLp.ofLp ⁻¹' V : Set (Space d)), ∃ i, 1 ≤ |x i - y i| := fun x hx y hy => by
    by_contra h0
    refine (hsep hx hy).not_gt ((pi_norm_lt_iff one_pos).2 fun i => ?_)
    exact not_le.1 fun hi => h0 ⟨i, hi⟩
  have h1 := h _ _ (hU.preimage hm) (hV.preimage hm) hd
  rw [restrictionSigma_eq, restrictionSigma_eq, ProbabilityTheory.Indep_iff] at h1
  rw [ProbabilityTheory.Indep_iff]
  intro s t hs ht
  have hs' := HDHC.coeffSigma_le U s hs
  have ht' := HDHC.coeffSigma_le V t ht
  rw [Measure.map_apply measurable_toCoeff (hs'.inter ht'),
    Measure.map_apply measurable_toCoeff hs', Measure.map_apply measurable_toCoeff ht']
  exact h1 _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩

/-! ## The assumptions -/

theorem blockForm_blockScale_ofMat (c : ℝ) (E : BlockMat d) (b : HDHC.BlockVec d) :
    HDHC.blockForm (HDHC.blockScale c (ofMat E)) b =
      c * (Sum.elim b.1 b.2 ⬝ᵥ E *ᵥ Sum.elim b.1 b.2) := by
  have h : HDHC.blockForm (HDHC.blockScale c (ofMat E)) b =
      HDHC.blockForm (ofMat (c • E)) (toLoad (Sum.elim b.1 b.2)) := rfl
  rw [h, blockForm_ofMat, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem descendant_eq (m : ℤ) (n : ℕ) (w : Fin d → ℤ) :
    toCube (((3 : ℝ) ^ m / 3 ^ n) • intPoint w) ((3 : ℝ) ^ m / 3 ^ n) =
      ⟨fun i => (3 : ℝ) ^ (m - n) * w i, (3 : ℝ) ^ (m - n)⟩ := by
  have h : (3 : ℝ) ^ m / 3 ^ n = 3 ^ (m - n) := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]
  rw [h]
  rfl

/-- The assumptions of the vocabulary give those of `HDHC` for the law of the classes. The scale
is read on a representative. -/
theorem satisfiesP123_map {P : Measure (Sample d)} {E₀ : BlockMat d} {γ K : ℝ} {Ψ : ℝ → ℝ}
    {S : Sample d → ℝ} (h : Assumptions P E₀ γ K Ψ S) :
    HDHC.SatisfiesP123 (P.map Sample.toCoeff) (ofMat E₀) γ K Ψ fun a => S (toSample a) := by
  have := h.isProbability
  have hE := (posDef_iff E₀).1 h.posDef
  have hS : Measurable fun a => S (toSample a) := h.measurable_scale.comp measurable_toSample
  have hprob : IsProbabilityMeasure (P.map Sample.toCoeff) :=
    ⟨by rw [Measure.map_apply measurable_toCoeff .univ, preimage_univ, measure_univ]⟩
  refine ⟨hprob,
    isStationaryLaw_map h.stationary, isUnitRangeLaw_map h.independent,
    ⟨hE.1, hE.2, h.gamma_nonneg, h.gamma_lt_one, h.one_lt_K, ⟨h.monotone, h.one_le, h.growth⟩,
      hS, fun a => h.scale_nonneg _, fun t ht => ?_, ?_⟩⟩
  · have hpre : Sample.toCoeff ⁻¹' {a | t < S (toSample a)} = {s : Sample d | t < S s} := by
      ext s
      simp only [mem_preimage, mem_ofPred_eq,
        apply_toSample_toCoeff h.measurable_scale]
    rw [Measure.real,
      Measure.map_apply measurable_toCoeff (measurableSet_lt measurable_const hS), hpre]
    refine ENNReal.toReal_le_of_le_ofReal ?_ (h.tail t ht)
    exact one_div_nonneg.2 (zero_le_one.trans (h.one_le t ht.le))
  · refine ae_map_toCoeff ?_
    filter_upwards [h.ellipticity] with s hs m hm Q hQ b
    rw [apply_toSample_toCoeff h.measurable_scale] at hm
    obtain ⟨n, w, hw, rfl⟩ := (HDHC.isTriadicDescendant_centeredCube_iff m Q).1 hQ
    have hr : (0 : ℝ) < 3 ^ m / 3 ^ n := by positivity
    have he := hs m hm n w hw (Sum.elim b.1 b.2)
    rw [descendant, energy_eq _ hr s (Sample.toCoeff s) (field_toCoeff s), descendant_eq] at he
    have hratio : (3 : ℝ) ^ m / 3 ^ (m - (n : ℤ)) = 3 ^ n := by
      rw [← zpow_sub₀ (by norm_num), sub_sub_cancel, zpow_natCast]
    rw [HDHC.blockForm_responseMatrix _ _ (by positivity), blockForm_blockScale_ofMat, hratio]
    exact he

theorem Assumptions.satisfiesP123 {P : Measure (Sample d)} {E₀ : BlockMat d} {γ K : ℝ}
    {Ψ : ℝ → ℝ} {S : Sample d → ℝ} (h : Assumptions P E₀ γ K Ψ S) :
    ∃ S' : HDHC.CoeffSpace d → ℝ,
      HDHC.SatisfiesP123 (P.map Sample.toCoeff) (ofMat E₀) γ K Ψ S' :=
  ⟨_, satisfiesP123_map h⟩

/-! ## The expectation, the contrast and the length -/

theorem measurable_entry (Q : HDHC.Cube d) (hQ : 0 < Q.side) (α β : Fin d ⊕ Fin d) :
    Measurable fun a : HDHC.CoeffSpace d =>
      HDHC.blockMatEntry (HDHC.responseMatrix Q.toSet a.field) α β := by
  have : NeZero d := ⟨by rintro rfl; rcases α with i | i <;> exact i.elim0⟩
  exact (HDHC.ResponseMeasurable.proof d Q hQ α β).mono (HDHC.coeffSigma_le _) le_rfl

theorem meanCoarse_eq (P : Measure (Sample d)) {L : ℕ} (hL : 0 < L) :
    meanCoarse P L =
      toMat (HDHC.meanResponse (P.map Sample.toCoeff) (HDHC.centeredCube d L).toSet) := by
  ext α β
  have hr : (0 : ℝ) < L := by exact_mod_cast hL
  have hc : toCube (0 : Space d) L = HDHC.centeredCube d L := rfl
  have hm := (measurable_entry (HDHC.centeredCube d L) hr α β).aestronglyMeasurable
    (μ := P.map Sample.toCoeff)
  change (∫ s, coarse (cube 0 L) s α β ∂P) = HDHC.blockMatEntry (HDHC.blockMatOf fun α β =>
    ∫ a, HDHC.blockMatEntry
      (HDHC.responseMatrix (HDHC.centeredCube d L).toSet a.field) α β ∂P.map Sample.toCoeff) α β
  rw [HDHC.blockMatEntry_blockMatOf, integral_map measurable_toCoeff.aemeasurable hm]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [coarse_apply 0 hr s (Sample.toCoeff s) (field_toCoeff s), hc]

theorem integrable_coarse_iff (P : Measure (Sample d)) {L : ℕ} (hL : 0 < L)
    (α β : Fin d ⊕ Fin d) :
    Integrable (fun s => coarse (cube 0 L) s α β) P ↔
      Integrable (fun a => HDHC.blockMatEntry
        (HDHC.responseMatrix (HDHC.centeredCube d L).toSet a.field) α β)
      (P.map Sample.toCoeff) := by
  have hr : (0 : ℝ) < L := by exact_mod_cast hL
  have hc : toCube (0 : Space d) L = HDHC.centeredCube d L := rfl
  rw [integrable_map_measure
    (measurable_entry (HDHC.centeredCube d L) hr α β).aestronglyMeasurable
    measurable_toCoeff.aemeasurable]
  refine integrable_congr (.of_forall fun s => ?_)
  simp only [Function.comp_apply, coarse_apply 0 hr s (Sample.toCoeff s) (field_toCoeff s), hc]

theorem isFiniteMean_iff (P : Measure (Sample d)) {L : ℕ} (hL : 0 < L) :
    IsFiniteMean P L ↔
      HDHC.HasFiniteResponse (P.map Sample.toCoeff) (HDHC.centeredCube d L).toSet := by
  rw [IsFiniteMean, meanCoarse_eq P hL, posDef_iff, ofMat_toMat]
  exact ⟨fun h => ⟨fun α β => (integrable_coarse_iff P hL α β).1 (h.1 α β), h.2.1, h.2.2⟩,
    fun h => ⟨fun α β => (integrable_coarse_iff P hL α β).2 (h.integrable α β),
      h.isSymm, h.posDef⟩⟩

theorem sampleContrast_eq {P : Measure (Sample d)} {L : ℕ} (hL : 0 < L)
    (h : HDHC.HasFiniteResponse (P.map Sample.toCoeff) (HDHC.centeredCube d L).toSet) :
    sampleContrast P L = HDHC.sampleContrast (P.map Sample.toCoeff) L := by
  have hp := ((isFiniteMean_iff P hL).2 h).2
  rw [sampleContrast, contrast_eq hp, meanCoarse_eq P hL, ofMat_toMat]
  rfl

theorem homogenizationLength_eq {P : Measure (Sample d)}
    (h : ∀ L : ℕ, Odd L →
      HDHC.HasFiniteResponse (P.map Sample.toCoeff) (HDHC.centeredCube d L).toSet) (σ : ℝ) :
    homogenizationLength P σ = HDHC.sampleLength (P.map Sample.toCoeff) σ := by
  have hj : ∀ j : ℕ, sampleContrast P (3 ^ j) =
      HDHC.sampleContrast (P.map Sample.toCoeff) (3 ^ j) :=
    fun j => sampleContrast_eq (by positivity) (h _ (Odd.pow (by decide)))
  simp only [homogenizationLength, HDHC.sampleLength, hj]

/-- The two facts about one odd cube that an upper bound takes from the finiteness of the
expectation of the classes. -/
theorem finiteMean_and_contrast {P : Measure (Sample d)} {L : ℕ} (hL : Odd L)
    (h : HDHC.HasFiniteResponse (P.map Sample.toCoeff) (HDHC.centeredCube d L).toSet) :
    IsFiniteMean P L ∧
      sampleContrast P L = HDHC.sampleContrast (P.map Sample.toCoeff) L :=
  ⟨(isFiniteMean_iff P hL.pos).2 h, sampleContrast_eq hL.pos h⟩

end HDHCAudit
