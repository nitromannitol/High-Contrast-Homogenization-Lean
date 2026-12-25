import HDHCPlane.Proofs.Cube.DualCube.Multiscale
import HDHCPlane.Proofs.Cube.EllipseFacts
import HDHCPlane.Defs.Data

/-!
# Helpers for Lemma `l:growth`

Ellipses inside squares and their areas, `H¹` functions on bounded sets from `H¹_loc(ℝ²)`, and the
telescoping sum over the squares `n + Q_{3^i}`.
-/

open MeasureTheory

namespace HDHC.Plane.P8

variable {q : Mat 2} {Λ r : ℝ}

/-! ## Ellipses -/

theorem ellipse_subset_cube (hq : IsShape q Λ) (hΛ : 0 ≤ Λ) (hr : 0 ≤ r) {y c : Vec 2} {s : ℝ}
    (h : ∀ i, |y i - c i| + Λ * r < s / 2) : ellipse q y r ⊆ (⟨c, s⟩ : Cube 2).toSet := by
  intro x hx i
  have h1 := P3.abs_sub_le_of_mem_ellipse hq hΛ hr hx i
  have h2 : |x i - c i| < s / 2 := by
    have := abs_sub_le (x i) (y i) (c i)
    linarith [h i]
  have h3 := abs_lt.1 h2
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

theorem volume_ellipse_ne_top (hq : IsShape q Λ) (y : Vec 2) (r : ℝ) :
    volume (ellipse q y r) ≠ ⊤ :=
  ((P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hq) y r).measure_lt_top).ne

theorem volume_ellipse_le (hq : IsShape q Λ) (hΛ : 0 ≤ Λ) (hr : 0 ≤ r) (y : Vec 2) :
    volume.real (ellipse q y r) ≤ (2 * Λ * r) ^ 2 := by
  have hsub : ellipse q y r ⊆
      Set.univ.pi fun i => Set.Icc (y i - Λ * r) (y i + Λ * r) := by
    intro x hx i _
    have h := abs_le.1 (P3.abs_sub_le_of_mem_ellipse hq hΛ hr hx i)
    constructor <;> linarith [h.1, h.2]
  have hfin : volume (Set.univ.pi fun i => Set.Icc (y i - Λ * r) (y i + Λ * r)) ≠ ⊤ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne
  refine (measureReal_mono hsub hfin).trans (le_of_eq ?_)
  have h0 : (0 : ℝ) ≤ 2 * Λ * r := by positivity
  have e : ∀ i : Fin 2, y i + Λ * r - (y i - Λ * r) = 2 * Λ * r := fun i => by ring
  rw [measureReal_def, volume_pi_pi]
  simp only [Real.volume_Icc, e, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal h0]

/-! ## Sobolev functions -/

theorem memLp_restrict_of_isBounded {E : Type*} [NormedAddCommGroup E] {U : Set (Vec 2)}
    (hU : Bornology.IsBounded U) {f : Vec 2 → E}
    (hf : ∀ K : Set (Vec 2), IsCompact K → MemLp f 2 (volume.restrict K)) :
    MemLp f 2 (volume.restrict U) :=
  (hf _ hU.isCompact_closure).mono_measure (Measure.restrict_mono subset_closure le_rfl)

theorem isH1Loc_linear (b : Vec 2) :
    IsH1Loc Set.univ (fun x => vecDot b x) fun _ => b := by
  have hcont : Continuous fun x : Vec 2 => vecDot b x := by unfold vecDot; fun_prop
  refine ⟨fun K hK _ => ?_, fun K hK _ => ?_, fun i φ h1 h2 _ => ?_⟩
  · have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    exact MemLp.of_bound hcont.aestronglyMeasurable C
      ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hC))
  · have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact memLp_const _
  · -- a cube that contains the support of the test function
    obtain ⟨R, hR⟩ := h2.isCompact.isBounded.subset_ball (0 : Vec 2)
    set Q : Cube 2 := ⟨0, 2 * R⟩ with hQ
    have hsub : tsupport φ ⊆ Q.toSet := by
      intro x hx j
      have h3 := mem_ball_zero_iff.1 (hR hx)
      have h4 : |x j| < R := lt_of_le_of_lt (norm_le_pi_norm x j) h3
      have h5 := abs_lt.1 h4
      constructor
      · change (0 : ℝ) - 2 * R / 2 < x j
        linarith [h5.1]
      · change x j < 0 + 2 * R / 2
        linarith [h5.2]
    have h := (H1Function.linear Q b).hasWeakGradient i φ h1 h2 hsub
    have hzero : ∀ (g : Vec 2 → ℝ), (∀ x, x ∉ tsupport φ → g x = 0) →
        ∫ x in Set.univ, g x = ∫ x in Q.toSet, g x := fun g hg => by
      rw [Measure.restrict_univ]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        hg x fun h' => hx (hsub h')).symm
    rw [hzero (fun x => vecDot b x * (fderiv ℝ φ x) (Pi.single i 1)) fun x hx => by
        simp [fderiv_of_notMem_tsupport ℝ hx],
      hzero (fun x => b i * φ x) fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx]]
    exact h

/-- An `H¹_loc(ℝ²)` function on a bounded set. -/
def toH1 {U : Set (Vec 2)} (hU : Bornology.IsBounded U) {u : Vec 2 → ℝ} {g : Vec 2 → Vec 2}
    (h : IsH1Loc Set.univ u g) : H1Function U where
  toFun := u
  grad := g
  memL2 := memLp_restrict_of_isBounded hU fun K hK => h.memL2 K hK (Set.subset_univ _)
  gradMemL2 i := (memLp_restrict_of_isBounded hU
    fun K hK => h.gradMemL2 K hK (Set.subset_univ _)).eval i
  hasWeakGradient i φ h1 h2 h3 := by
    have hw := h.hasWeakGradient i φ h1 h2 (Set.subset_univ _)
    have hzero : ∀ (f : Vec 2 → ℝ), (∀ x, x ∉ tsupport φ → f x = 0) →
        ∫ x in U, f x = ∫ x in Set.univ, f x := fun f hf => by
      rw [Measure.restrict_univ]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        hf x fun h' => hx (h3 h')
    rw [hzero (fun x => u x * (fderiv ℝ φ x) (Pi.single i 1)) fun x hx => by
        simp [fderiv_of_notMem_tsupport ℝ hx],
      hzero (fun x => g x i * φ x) fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx]]
    exact hw

private theorem integrableOn_mul_of_memL2 {K : Set (Vec 2)} {u v : Vec 2 → ℝ}
    (hu : MemLp u 2 (volume.restrict K)) (hv : Continuous v) (hc : HasCompactSupport v) :
    Integrable (fun x => u x * v x) (volume.restrict K) :=
  by
  have h2 : MemLp v 2 volume := hv.memLp_of_hasCompactSupport hc
  exact hu.integrable_mul (h2.restrict K)

/-- A linear combination of `H¹_loc(ℝ²)` functions. -/
theorem isH1Loc_add {u v : Vec 2 → ℝ} {g k : Vec 2 → Vec 2} (hu : IsH1Loc Set.univ u g)
    (hv : IsH1Loc Set.univ v k) (s t : ℝ) :
    IsH1Loc Set.univ (fun x => s * u x + t * v x) fun x => s • g x + t • k x := by
  refine ⟨fun K hK h => ((hu.memL2 K hK h).const_mul s).add ((hv.memL2 K hK h).const_mul t),
    fun K hK h => ((hu.gradMemL2 K hK h).const_smul s).add ((hv.gradMemL2 K hK h).const_smul t),
    fun i φ h1 h2 h3 => ?_⟩
  have hφ' : Continuous fun x => (fderiv ℝ φ x) (Pi.single i 1) :=
    (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs' : HasCompactSupport fun x => (fderiv ℝ φ x) (Pi.single i 1) :=
    h2.fderiv_apply ℝ _
  have hK := h2.isCompact
  -- the integrals over `ℝ²` are integrals over the support
  have hloc : ∀ (f : Vec 2 → ℝ), (∀ x, x ∉ tsupport φ → f x = 0) →
      ∫ x in Set.univ, f x = ∫ x in tsupport φ, f x := fun f hf => by
    rw [Measure.restrict_univ]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hf x hx).symm
  have hd : ∀ x, x ∉ tsupport φ → (fderiv ℝ φ x) (Pi.single i 1) = 0 := fun x hx => by
    simp [fderiv_of_notMem_tsupport ℝ hx]
  have h0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have eu := hu.hasWeakGradient i φ h1 h2 h3
  have ev := hv.hasWeakGradient i φ h1 h2 h3
  rw [hloc (fun x => u x * (fderiv ℝ φ x) (Pi.single i 1)) fun x hx => by simp [hd x hx],
    hloc (fun x => g x i * φ x) fun x hx => by simp [h0 x hx]] at eu
  rw [hloc (fun x => v x * (fderiv ℝ φ x) (Pi.single i 1)) fun x hx => by simp [hd x hx],
    hloc (fun x => k x i * φ x) fun x hx => by simp [h0 x hx]] at ev
  rw [hloc _ fun x hx => by simp [hd x hx], hloc _ fun x hx => by simp [h0 x hx]]
  have hKK : ∀ {w : Vec 2 → ℝ}, (∀ K : Set (Vec 2), IsCompact K → MemLp w 2 (volume.restrict K)) →
      ∀ {z : Vec 2 → ℝ}, Continuous z → HasCompactSupport z →
      Integrable (fun x => w x * z x) (volume.restrict (tsupport φ)) := fun hw _ hz hzc =>
    integrableOn_mul_of_memL2 (hw _ hK) hz hzc
  have i1 := hKK (fun K hK => hu.memL2 K hK (Set.subset_univ _)) hφ' hcs'
  have i2 := hKK (fun K hK => hv.memL2 K hK (Set.subset_univ _)) hφ' hcs'
  have i3 := hKK (fun K hK => (hu.gradMemL2 K hK (Set.subset_univ _)).eval i) h1.continuous h2
  have i4 := hKK (fun K hK => (hv.gradMemL2 K hK (Set.subset_univ _)).eval i) h1.continuous h2
  have e1 : ∫ x in tsupport φ, (s * u x + t * v x) * (fderiv ℝ φ x) (Pi.single i 1) =
      s * (∫ x in tsupport φ, u x * (fderiv ℝ φ x) (Pi.single i 1)) +
        t * ∫ x in tsupport φ, v x * (fderiv ℝ φ x) (Pi.single i 1) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul s)
      (i2.const_mul t)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have e2 : ∫ x in tsupport φ, (s • g x + t • k x) i * φ x =
      s * (∫ x in tsupport φ, g x i * φ x) + t * ∫ x in tsupport φ, k x i * φ x := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i3.const_mul s)
      (i4.const_mul t)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e1, e2, eu, ev]
  ring

/-- `f_e ∈ H¹_loc` with gradient `∇f_e`. -/
theorem isH1Loc_valAt {f : Potential} (hf : ∀ i, IsH1Loc Set.univ (f.val i) (f.grad i))
    (e : Vec 2) : IsH1Loc Set.univ (f.valAt e) (f.gradAt e) := by
  have h := isH1Loc_add (hf 0) (hf 1) (e 0) (e 1)
  have e1 : f.valAt e = fun x => e 0 * f.val 0 x + e 1 * f.val 1 x := by
    funext x
    simp only [Potential.valAt, Fin.sum_univ_two]
  have e2 : f.gradAt e = fun x => e 0 • f.grad 0 x + e 1 • f.grad 1 x := by
    funext x
    simp only [Potential.gradAt, Fin.sum_univ_two]
  rw [e1, e2]
  exact h

end HDHC.Plane.P8
