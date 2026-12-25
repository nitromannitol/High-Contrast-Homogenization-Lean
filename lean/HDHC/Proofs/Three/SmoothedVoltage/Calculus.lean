module

public import HDHC.Proofs.Compact.CubeSup
public import HDHC.Proofs.Compact.RadiusCovering.Geometry
public import HDHC.Defs.Compact.Level

/-!
# Derivatives in the coordinates of an ellipsoid

Helpers for `SmoothedVoltage.Stmt`: the derivative `D f v` by the derivatives in `L` coordinates,
and the supremum of a derivative over a unit cell by the integrals of the `L` derivatives.
-/

@[expose] public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC.H10

open CompactK2

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A matrix whose ellipsoid has radius at least one has an inverse of norm at most one. -/
theorem eLen_inv_le_of_radius {L : Mat d} (hdet : IsUnit L.det) (hr : HasRadiusGE L 1)
    (v : Vec d) : eLen (L⁻¹ *ᵥ v) ≤ eLen v := by
  have h := hr (L⁻¹ *ᵥ v)
  rw [mulVec_mulVec, mul_nonsing_inv L hdet, one_mulVec, one_pow, one_mul,
    vecNormSq_eq_eLen_sq, vecNormSq_eq_eLen_sq] at h
  exact le_of_sq_le_sq h (eLen_nonneg _)

theorem coordDeriv_one' (L : Mat d) (j : Fin 1 → Fin d) {f : Vec d → E} (hf : ContDiff ℝ ∞ f)
    (y : Vec d) : coordDeriv L j f y = fderiv ℝ f y (L *ᵥ Pi.single (j 0) 1) := by
  rw [coordDeriv_eq_apply L j hf, iteratedFDeriv_one_apply]

/-- `D f(y) v = Σ_i (L⁻¹ v)_i ∂_{L,i} f(y)`. -/
theorem fderiv_eq_sum_coord {L : Mat d} (hdet : IsUnit L.det) {f : Vec d → E}
    (hf : ContDiff ℝ ∞ f) (y v : Vec d) :
    fderiv ℝ f y v = ∑ i, (L⁻¹ *ᵥ v) i • coordDeriv L ![i] f y := by
  have hv : v = ∑ i, (L⁻¹ *ᵥ v) i • (L *ᵥ Pi.single i 1) := by
    have h : ∑ i, (L⁻¹ *ᵥ v) i • (Pi.single i 1 : Vec d) = L⁻¹ *ᵥ v :=
      (pi_eq_sum_univ' _).symm
    conv_lhs => rw [show v = L *ᵥ (L⁻¹ *ᵥ v) by
      rw [mulVec_mulVec, mul_nonsing_inv L hdet, one_mulVec]]
    conv_lhs => rw [← h]
    rw [mulVec_sum]
    simp only [mulVec_smul]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, coordDeriv_one' L _ hf]
  rfl

theorem norm_fderiv_le_coord {L : Mat d} (hdet : IsUnit L.det) {f : Vec d → E}
    (hf : ContDiff ℝ ∞ f) {y v : Vec d} {G : ℝ} (hG : ∀ i, ‖coordDeriv L ![i] f y‖ ≤ G) :
    ‖fderiv ℝ f y v‖ ≤ d * eLen (L⁻¹ *ᵥ v) * G := by
  rw [fderiv_eq_sum_coord hdet hf]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i, ‖(L⁻¹ *ᵥ v) i • coordDeriv L ![i] f y‖ ≤ eLen (L⁻¹ *ᵥ v) * G := by
    intro i
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_apply_le_eLen _ _) (hG i) (norm_nonneg _) (eLen_nonneg _)
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- The mean value bound along a segment. -/
theorem norm_sub_le_of_segment {f : Vec d → E} (hf : ContDiff ℝ ∞ f) (y w : Vec d) {C : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ f (w + t • (y - w)) (y - w)‖ ≤ C) :
    ‖f y - f w‖ ≤ C := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (w + t • (y - w)))
      (fderiv ℝ f (w + t • (y - w)) (y - w)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => w + t • (y - w)) (y - w) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - w)).const_add w
    exact ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h1
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => f (w + t • (y - w)))
    (f' := fun t => fderiv ℝ f (w + t • (y - w)) (y - w))
    (fun t _ => (hd t).hasDerivWithinAt) (C := C) fun t ht => h t (Ico_subset_Icc_self ht)
  simpa using h2

/-! ## The supremum over a cell -/

/-- The sum of the squares over a cell of the `L` derivatives of order at most `d + 1`. -/
noncomputable def cellDeriv (L : Mat d) (f : Vec d → E) (a : Vec d) : ℝ :=
  ∑ m : Fin (d + 2), ∑ I : Fin m → Fin d, ∫ x in cellAt a, ‖coordDeriv L I f x‖ ^ 2

theorem cellDeriv_nonneg (L : Mat d) (f : Vec d → E) (a : Vec d) : 0 ≤ cellDeriv L f a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem integrableOn_cellAt {g : Vec d → ℝ} (hg : Continuous g) (a : Vec d) :
    IntegrableOn g (cellAt a) :=
  hg.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)

omit [NormedSpace ℝ E] in
theorem lintegral_cell_le_sqrt {g : Vec d → E} (hg : Continuous g) (a : Vec d) {S : ℝ}
    (hS : ∫ x in cellAt a, ‖g x‖ ^ 2 ≤ S) :
    ∫⁻ x in cellAt a, ‖g x‖ₑ ≤ ENNReal.ofReal (√S) := by
  have hvol : volume (cellAt a) = 1 := volume_cellAt a
  have : IsProbabilityMeasure (volume.restrict (cellAt a)) :=
    ⟨by rw [Measure.restrict_apply_univ, hvol]⟩
  have h1 : IntegrableOn (fun x => ‖g x‖) (cellAt a) := integrableOn_cellAt hg.norm a
  have h2 : IntegrableOn (fun x => ‖g x‖ ^ 2) (cellAt a) := integrableOn_cellAt (hg.norm.pow 2) a
  set c := ∫ x in cellAt a, ‖g x‖ with hc
  have h3 : c ^ 2 ≤ ∫ x in cellAt a, ‖g x‖ ^ 2 := by
    have h4 : 0 ≤ ∫ x in cellAt a, (‖g x‖ - c) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h5 : ∫ x in cellAt a, (‖g x‖ - c) ^ 2 = (∫ x in cellAt a, ‖g x‖ ^ 2) - c ^ 2 := by
      have e : (fun x => (‖g x‖ - c) ^ 2) = fun x => (‖g x‖ ^ 2 - 2 * c * ‖g x‖) + c ^ 2 := by
        funext x; ring
      have h6 : IntegrableOn (fun x => 2 * c * ‖g x‖) (cellAt a) := h1.const_mul _
      have h8 : IntegrableOn (fun x => ‖g x‖ ^ 2 - 2 * c * ‖g x‖) (cellAt a) := h2.sub h6
      rw [e, integral_add h8 (integrable_const _), integral_sub h2 h6,
        integral_const_mul, ← hc, integral_const, probReal_univ, one_smul]
      ring
    linarith
  have h7 : ∫⁻ x in cellAt a, ‖g x‖ₑ = ENNReal.ofReal c := by
    rw [hc, ofReal_integral_eq_lintegral_ofReal h1
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
    simp only [ofReal_norm]
  rw [h7]
  exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le (h3.trans hS))

/-- The constant of `norm_sq_le_cellDeriv`. -/
noncomputable def supConst (d : ℕ) : ℝ := (2 ^ d * ∑ J : DerivIndex d, (d : ℝ) ^ (J.1 : ℕ)) ^ 2

theorem supConst_nonneg (d : ℕ) : 0 ≤ supConst d := sq_nonneg _

theorem enorm_coordDeriv_one_le {L : Mat d} (hdet : IsUnit L.det) (hr : HasRadiusGE L 1)
    {f : Vec d → E} (hf : ContDiff ℝ ∞ f) {m : ℕ} (J : Fin m → Fin d) (y : Vec d) :
    ‖coordDeriv 1 J f y‖ₑ ≤ ∑ k : Fin m → Fin d, ‖coordDeriv L k f y‖ₑ := by
  have h : ‖coordDeriv 1 J f y‖ ≤ ∑ k : Fin m → Fin d, ‖coordDeriv L k f y‖ := by
    have hv : (fun i => (1 : Mat d) *ᵥ (Pi.single (J i) 1 : Vec d)) =
        fun i => ∑ l, (L⁻¹ *ᵥ Pi.single (J i) 1) l • (L *ᵥ Pi.single l 1) := by
      funext i
      rw [one_mulVec]
      have h : ∑ l, (L⁻¹ *ᵥ Pi.single (J i) 1) l • (Pi.single l 1 : Vec d) =
          L⁻¹ *ᵥ Pi.single (J i) 1 := (pi_eq_sum_univ' _).symm
      conv_lhs => rw [show (Pi.single (J i) 1 : Vec d) = L *ᵥ (L⁻¹ *ᵥ Pi.single (J i) 1) by
        rw [mulVec_mulVec, mul_nonsing_inv L hdet, one_mulVec]]
      conv_lhs => rw [← h]
      rw [mulVec_sum]
      simp only [mulVec_smul]
    rw [coordDeriv_eq_apply 1 J hf, hv, ContinuousMultilinearMap.map_sum]
    refine norm_sum_le_of_le _ fun k _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ, coordDeriv_eq_apply L k hf, norm_smul, norm_prod]
    refine mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun i _ => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_apply_le_eLen _ _).trans ((eLen_inv_le_of_radius hdet hr _).trans_eq ?_)
    rw [eLen, PiLp.toLp_single, PiLp.norm_single, norm_one]
  calc ‖coordDeriv 1 J f y‖ₑ = ENNReal.ofReal ‖coordDeriv 1 J f y‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (∑ k : Fin m → Fin d, ‖coordDeriv L k f y‖) := ENNReal.ofReal_le_ofReal h
    _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
        simp only [ofReal_norm]

/-- A derivative of order at most one, followed by derivatives of order `m`, is a derivative of
order `m` or `m + 1`. -/
theorem exists_coordDeriv_comp (L : Mat d) {f : Vec d → E} (hf : ContDiff ℝ ∞ f) {k : ℕ}
    (hk : k ≤ 1) (j : Fin k → Fin d) {m : ℕ} (I : Fin m → Fin d) :
    ∃ I' : Fin (m + k) → Fin d, coordDeriv L I (coordDeriv L j f) = coordDeriv L I' f := by
  match k, hk, j with
  | 0, _, j => exact ⟨I, by rw [coordDeriv_zero]⟩
  | 1, _, j =>
    refine ⟨Fin.snoc I (j 0), funext fun x => ?_⟩
    have h : coordDeriv L j f = fun y => fderiv ℝ f y (L *ᵥ Pi.single (j 0) 1) :=
      funext fun y => coordDeriv_one' L j hf y
    have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    rw [h, coordDeriv_eq_apply L I (hf'.clm_apply contDiff_const),
      iteratedFDeriv_clm_apply_const_apply hf' (by exact_mod_cast le_top),
      coordDeriv_eq_apply L _ hf, iteratedFDeriv_succ_apply_right]
    have h1 : Fin.init (fun i => L *ᵥ Pi.single ((Fin.snoc I (j 0) : Fin (m + 1) → Fin d) i) 1) =
        fun i => L *ᵥ Pi.single (I i) (1 : ℝ) := by
      funext i
      simp [Fin.init, Fin.snoc_castSucc]
    rw [h1]
    simp [Fin.snoc_last]

/-- Lemma `th:sup` for a derivative of order at most one: its value at a point of a unit cell by
the integrals over the cell of the `L` derivatives of order at most `d + 1`. -/
theorem norm_sq_le_cellDeriv [CompleteSpace E] {L : Mat d} (hdet : IsUnit L.det)
    (hr : HasRadiusGE L 1) {f : Vec d → E} (hf : ContDiff ℝ ∞ f) {k : ℕ} (hk : k ≤ 1)
    (j : Fin k → Fin d) {a y : Vec d} (hy : y ∈ cellAt a) :
    ‖coordDeriv L j f y‖ ^ 2 ≤ supConst d * cellDeriv L f a := by
  set g := coordDeriv L j f with hg
  have hgc : ContDiff ℝ ∞ g := contDiff_coordDeriv L j hf
  set S := cellDeriv L f a with hS
  have hS0 : 0 ≤ S := cellDeriv_nonneg L f a
  have hterm : ∀ m ≤ d + 1, ∀ I : Fin m → Fin d, ∫ x in cellAt a, ‖coordDeriv L I f x‖ ^ 2 ≤ S := by
    intro m hm I
    have h1 : ∫ x in cellAt a, ‖coordDeriv L I f x‖ ^ 2 ≤
        ∑ I : Fin m → Fin d, ∫ x in cellAt a, ‖coordDeriv L I f x‖ ^ 2 :=
      Finset.single_le_sum (f := fun I : Fin m → Fin d => ∫ x in cellAt a, ‖coordDeriv L I f x‖ ^ 2)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ I)
    exact h1.trans (Finset.single_le_sum (f := fun m : Fin (d + 2) =>
      ∑ I : Fin m → Fin d, ∫ x in cellAt a, ‖coordDeriv L I f x‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      (Finset.mem_univ (⟨m, by omega⟩ : Fin (d + 2))))
  have hJ : ∀ J : DerivIndex d, ∫⁻ x in cellAt a, ‖coordDeriv 1 J.2 g x‖ₑ ≤
      ENNReal.ofReal ((d : ℝ) ^ (J.1 : ℕ) * √S) := by
    intro J
    refine (lintegral_mono fun x => enorm_coordDeriv_one_le hdet hr hgc J.2 x).trans ?_
    rw [lintegral_finsetSum _ fun I _ => (contDiff_coordDeriv L I hgc).continuous.enorm.measurable]
    have h2 : ∀ I : Fin J.1 → Fin d, ∫⁻ x in cellAt a, ‖coordDeriv L I g x‖ₑ ≤
        ENNReal.ofReal (√S) := by
      intro I
      obtain ⟨I', hI'⟩ := exists_coordDeriv_comp L hf hk j I
      rw [hg, hI']
      refine lintegral_cell_le_sqrt (contDiff_coordDeriv L I' hf).continuous a (hterm _ ?_ I')
      have := J.1.isLt
      omega
    refine (Finset.sum_le_sum fun I _ => h2 I).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg d),
      ENNReal.ofReal_natCast, Nat.cast_pow]
  have h3 : ‖g y‖ₑ ≤ ENNReal.ofReal (2 ^ d * ((∑ J : DerivIndex d, (d : ℝ) ^ (J.1 : ℕ)) * √S)) := by
    refine (enorm_le_lintegral_cell hgc hy).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat]
    gcongr
    refine (lintegral_mono fun x => derivSum_le hgc x).trans ?_
    rw [lintegral_finsetSum _ fun J _ =>
      (contDiff_coordDeriv 1 J.2 hgc).continuous.enorm.measurable, Finset.sum_mul,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    exact Finset.sum_le_sum fun J _ => hJ J
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity), ← mul_assoc] at h3
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rwa [mul_pow, Real.sq_sqrt hS0] at h4

end HDHC.H10
