import HDHCPlane.Defs.Boundary
import HDHCPlane.Statements.Kernel.Growth
import HDHCPlane.Proofs.Cube.DualCube.Multiscale
import HDHCPlane.Proofs.Cube.EllipseFacts
import HDHCPlane.Proofs.Kernel.ApproxIdentity
import HDHCPlane.Proofs.Kernel.HeatPotential.Derivatives

/-!
# Shared facts for the boundary estimate

Square integrable functions on the cube `Q_L`, the growth of the correctors from `Growth.Stmt`, and
the smoothness of the averages.
-/

open MeasureTheory Set
open scoped ContDiff

namespace HDHC.Plane.P12

/-! ## Square integrability on bounded sets -/

theorem isFiniteMeasure_restrict_of_isBounded {U : Set (Vec 2)} (hU : Bornology.IsBounded U) :
    IsFiniteMeasure (volume.restrict U) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact hU.measure_lt_top⟩

theorem memLp_top_of_continuous {U : Set (Vec 2)} (hU : Bornology.IsBounded U)
    (hUm : MeasurableSet U) {E : Type*} [NormedAddCommGroup E] {h : Vec 2 → E}
    (hh : Continuous h) : MemLp h ⊤ (volume.restrict U) := by
  obtain ⟨C, hC⟩ := hU.isCompact_closure.exists_bound_of_continuousOn hh.continuousOn
  exact memLp_top_of_bound hh.aestronglyMeasurable C
    ((ae_restrict_iff' hUm).2 (ae_of_all _ fun x hx => hC x (subset_closure hx)))

theorem memLp_two_of_continuous {U : Set (Vec 2)} (hU : Bornology.IsBounded U)
    (hUm : MeasurableSet U) {E : Type*} [NormedAddCommGroup E] {h : Vec 2 → E}
    (hh : Continuous h) : MemLp h 2 (volume.restrict U) := by
  have := isFiniteMeasure_restrict_of_isBounded hU
  exact (memLp_top_of_continuous hU hUm hh).mono_exponent le_top

theorem memLp_cont_mul {U : Set (Vec 2)} (hU : Bornology.IsBounded U) (hUm : MeasurableSet U)
    {h u : Vec 2 → ℝ} (hh : Continuous h) (hu : MemLp u 2 (volume.restrict U)) :
    MemLp (fun x => h x * u x) 2 (volume.restrict U) :=
  (memLp_top_of_continuous hU hUm hh).fun_mul hu

theorem integrable_cont_mul {U : Set (Vec 2)} (hU : Bornology.IsBounded U) (hUm : MeasurableSet U)
    {h u : Vec 2 → ℝ} (hh : Continuous h) (hu : Integrable u (volume.restrict U)) :
    Integrable (fun x => h x * u x) (volume.restrict U) := by
  have := memLp_one_iff_integrable.2 hu
  exact memLp_one_iff_integrable.1 ((memLp_top_of_continuous hU hUm hh).fun_mul (r := 1) this)

/-! ## Linear combinations of potentials -/

theorem valAt_eq (f : Potential) (e : Vec 2) :
    f.valAt e = fun x => e 0 * f.val 0 x + e 1 * f.val 1 x := by
  funext x
  simp [Potential.valAt, Fin.sum_univ_two]

theorem gradAt_eq (f : Potential) (e : Vec 2) :
    f.gradAt e = fun x => e 0 • f.grad 0 x + e 1 • f.grad 1 x := by
  funext x
  simp [Potential.gradAt, Fin.sum_univ_two]

theorem valAt_single (f : Potential) (i : Fin 2) : f.valAt (Pi.single i 1) = f.val i := by
  funext x
  fin_cases i <;> simp [valAt_eq]

theorem isH1Loc_valAt {f : Potential} (hf : ∀ i, IsH1Loc Set.univ (f.val i) (f.grad i))
    (e : Vec 2) : IsH1Loc Set.univ (f.valAt e) (f.gradAt e) := by
  rw [valAt_eq, gradAt_eq]
  refine ⟨fun K hK h => (((hf 0).memL2 K hK h).const_mul _).add (((hf 1).memL2 K hK h).const_mul _),
    fun K hK h => (((hf 0).gradMemL2 K hK h).const_smul (e 0)).add
      (((hf 1).gradMemL2 K hK h).const_smul (e 1)), fun i φ h1 h2 h3 => ?_⟩
  have hd : Continuous fun x => (fderiv ℝ φ x) (Pi.single i 1) :=
    (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport fun x => (fderiv ℝ φ x) (Pi.single i 1) :=
    h2.fderiv_apply ℝ (Pi.single i 1)
  have I : ∀ k, Integrable (fun x => f.val k x * (fderiv ℝ φ x) (Pi.single i 1)) := by
    intro k
    have hm := (hf k).memL2 _ hdc.isCompact (subset_univ _)
    have h' := (hd.memLp_of_hasCompactSupport (p := 2) (μ := volume) hdc).restrict
      (tsupport fun x => (fderiv ℝ φ x) (Pi.single i 1))
    refine (integrableOn_iff_integrable_of_support_subset
      (s := tsupport fun x => (fderiv ℝ φ x) (Pi.single i 1)) ?_).1 (hm.integrable_mul h')
    exact (Function.support_mul_subset_right _ _).trans (subset_tsupport _)
  have J : ∀ k, Integrable (fun x => f.grad k x i * φ x) := by
    intro k
    have hm := ((hf k).gradMemL2 _ h2.isCompact (subset_univ _)).eval i
    have h' := (h1.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) h2).restrict
      (tsupport φ)
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).1
      (hm.integrable_mul h')
    exact (Function.support_mul_subset_right _ _).trans (subset_tsupport _)
  have w0 := (hf 0).hasWeakGradient i φ h1 h2 h3
  have w1 := (hf 1).hasWeakGradient i φ h1 h2 h3
  simp only [Measure.restrict_univ] at w0 w1 ⊢
  have l : ∫ x, (e 0 * f.val 0 x + e 1 * f.val 1 x) * (fderiv ℝ φ x) (Pi.single i 1) =
      e 0 * (∫ x, f.val 0 x * (fderiv ℝ φ x) (Pi.single i 1)) +
        e 1 * ∫ x, f.val 1 x * (fderiv ℝ φ x) (Pi.single i 1) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((I 0).const_mul _) ((I 1).const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have r : ∫ x, (e 0 • f.grad 0 x + e 1 • f.grad 1 x) i * φ x =
      e 0 * (∫ x, f.grad 0 x i * φ x) + e 1 * ∫ x, f.grad 1 x i * φ x := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((J 0).const_mul _) ((J 1).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [l, r, w0, w1]
  ring

/-! ## Growth of the correctors -/

/-- The correctors and the stream functions grow at most polynomially. -/
theorem hasGrowth_of (hG : Growth.Stmt) {c : Consts} (hc : c.IsValid) {Λ : ℝ} {sbar : Mat 2}
    {a : CoeffSpace 2} {φ σ : Potential} {X H : (Fin 2 → ℤ) → ℝ}
    (h : IsHomSample c Λ sbar a φ σ X H) :
    HasGrowth (shape sbar) φ ∧ HasGrowth (shape sbar) σ := by
  obtain ⟨m, C, hC, hG⟩ := hG c hc
  set q := shape sbar with hq
  have hsh : IsShape q Λ := h.isHomMatrix.isShape
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.isHomMatrix.one_le
  have key : ∀ (g : Potential), (∀ k, IsH1Loc Set.univ (g.val k) (g.grad k)) → ∀ i : Fin 2,
      (∃ k₀ : ℝ, ∀ r : ℝ, X (nearest 1 0) ≤ r →
        ∫ x in ellipse q 0 r, (g.val i x - k₀) ^ 2 ≤
          C * Λ ^ m * vecNormSq (Pi.single i 1) * r ^ 4) →
      ∃ (B : ℝ) (k : ℕ), ∀ r : ℝ, 1 ≤ r → ∫ x in ellipse q 0 r, g.val i x ^ 2 ≤ B * r ^ k := by
    rintro g hg i ⟨k₀, hk⟩
    set X₀ := X (nearest 1 0) with hX₀
    have hX : 1 ≤ X₀ := h.one_le_X _
    set K := C * Λ ^ m * vecNormSq (Pi.single i 1 : Vec 2) with hK
    have hK0 : 0 ≤ K :=
      mul_nonneg (mul_nonneg (zero_le_one.trans hC) (pow_nonneg hΛ _)) (vecNormSq_nonneg _)
    refine ⟨2 * K * X₀ ^ 4 + 8 * k₀ ^ 2 * Λ ^ 2 * X₀ ^ 2, 4, fun r hr => ?_⟩
    set R := r * X₀ with hR
    have hR0 : 0 ≤ R := mul_nonneg (zero_le_one.trans hr) (zero_le_one.trans hX)
    have hXR : X₀ ≤ R := le_mul_of_one_le_left (zero_le_one.trans hX) hr
    have hrR : r ≤ R := le_mul_of_one_le_right (zero_le_one.trans hr) hX
    have hsub : ellipse q 0 R ⊆ Metric.closedBall 0 (Λ * R) := by
      intro x hx
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (mul_nonneg hΛ hR0)]
      intro j
      have := P3.abs_sub_le_of_mem_ellipse hsh hΛ hR0 hx j
      simpa using this
    have hbd : Bornology.IsBounded (ellipse q 0 R) := Metric.isBounded_closedBall.subset hsub
    have hfin := isFiniteMeasure_restrict_of_isBounded hbd
    have hmem : MemLp (g.val i) 2 (volume.restrict (ellipse q 0 R)) :=
      ((hg i).memL2 _ (isCompact_closedBall 0 (Λ * R)) (subset_univ _)).mono_measure
        (Measure.restrict_mono hsub le_rfl)
    have hsq : Integrable (fun x => (g.val i x - k₀) ^ 2) (volume.restrict (ellipse q 0 R)) :=
      (hmem.sub (memLp_const k₀)).integrable_sq
    have hvol : volume.real (ellipse q 0 R) ≤ 4 * Λ ^ 2 * R ^ 2 := by
      have h1 : volume.real (ellipse q 0 R) ≤
          volume.real (Metric.closedBall (0 : Vec 2) (Λ * R)) :=
        measureReal_mono hsub measure_closedBall_lt_top.ne
      refine h1.trans (le_of_eq ?_)
      rw [measureReal_def, Real.volume_pi_closedBall _ (mul_nonneg hΛ hR0), Fintype.card_fin,
        ENNReal.toReal_ofReal (by positivity)]
      ring
    have h2 : ∫ x in ellipse q 0 R, g.val i x ^ 2 ≤
        2 * (∫ x in ellipse q 0 R, (g.val i x - k₀) ^ 2) +
          volume.real (ellipse q 0 R) * (2 * k₀ ^ 2) := by
      have hc : ∫ _ in ellipse q 0 R, 2 * k₀ ^ 2 =
          volume.real (ellipse q 0 R) * (2 * k₀ ^ 2) := by
        rw [setIntegral_const, smul_eq_mul]
      rw [← hc, ← integral_const_mul, ← integral_add (hsq.const_mul 2) (integrable_const _)]
      refine integral_mono hmem.integrable_sq ((hsq.const_mul 2).add (integrable_const _))
        fun x => ?_
      nlinarith [sq_nonneg (g.val i x - 2 * k₀)]
    have h3 : ∫ x in ellipse q 0 r, g.val i x ^ 2 ≤ ∫ x in ellipse q 0 R, g.val i x ^ 2 := by
      refine setIntegral_mono_set hmem.integrable_sq (ae_of_all _ fun x => sq_nonneg _)
        (LE.le.eventuallySubset fun x hx => ?_)
      exact lt_of_lt_of_le hx (pow_le_pow_left₀ (zero_le_one.trans hr) hrR 2)
    have h4 := hk R hXR
    have h5 : volume.real (ellipse q 0 R) * (2 * k₀ ^ 2) ≤
        8 * k₀ ^ 2 * Λ ^ 2 * X₀ ^ 2 * r ^ 4 := by
      refine (mul_le_mul_of_nonneg_right hvol (by positivity)).trans ?_
      have hr2 : r ^ 2 ≤ r ^ 4 := pow_le_pow_right₀ hr (by norm_num)
      have e : 4 * Λ ^ 2 * R ^ 2 * (2 * k₀ ^ 2) = 8 * k₀ ^ 2 * Λ ^ 2 * X₀ ^ 2 * r ^ 2 := by
        rw [hR]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hr2 (by positivity)
    have e : 2 * (K * R ^ 4) = 2 * K * X₀ ^ 4 * r ^ 4 := by rw [hR]; ring
    calc ∫ x in ellipse q 0 r, g.val i x ^ 2
        ≤ 2 * (K * R ^ 4) + 8 * k₀ ^ 2 * Λ ^ 2 * X₀ ^ 2 * r ^ 4 :=
          h3.trans (h2.trans (add_le_add (mul_le_mul_of_nonneg_left h4 zero_le_two) h5))
      _ = _ := by rw [e]; ring
  have two : ∀ i : Fin 2, (∃ k₀ : ℝ, ∀ r : ℝ, X (nearest 1 0) ≤ r →
        ∫ x in ellipse q 0 r, (φ.val i x - k₀) ^ 2 ≤
          C * Λ ^ m * vecNormSq (Pi.single i 1) * r ^ 4) ∧
      ∃ k₀ : ℝ, ∀ r : ℝ, X (nearest 1 0) ≤ r →
        ∫ x in ellipse q 0 r, (σ.val i x - k₀) ^ 2 ≤
          C * Λ ^ m * vecNormSq (Pi.single i 1) * r ^ 4 := by
    intro i
    obtain ⟨c₁, c₂, hb⟩ := hG Λ sbar a φ σ X H h 0 (Pi.single i 1)
    have split : ∀ r : ℝ, X (nearest 1 0) ≤ r →
        ∫ x in ellipse q 0 r, (φ.val i x - c₁) ^ 2 ≤
            C * Λ ^ m * vecNormSq (Pi.single i 1) * r ^ 4 ∧
          ∫ x in ellipse q 0 r, (σ.val i x - c₂) ^ 2 ≤
            C * Λ ^ m * vecNormSq (Pi.single i 1) * r ^ 4 := by
      intro r hr
      have hr0 : 0 ≤ r := zero_le_one.trans ((h.one_le_X _).trans hr)
      have hsub : ellipse q 0 r ⊆ Metric.closedBall 0 (Λ * r) := by
        intro x hx
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (mul_nonneg hΛ hr0)]
        intro j
        have := P3.abs_sub_le_of_mem_ellipse hsh hΛ hr0 hx j
        simpa using this
      have hfin := isFiniteMeasure_restrict_of_isBounded (Metric.isBounded_closedBall.subset hsub)
      have mem : ∀ g : Potential, (∀ k, IsH1Loc Set.univ (g.val k) (g.grad k)) → ∀ k₀ : ℝ,
          Integrable (fun x => (g.val i x - k₀) ^ 2) (volume.restrict (ellipse q 0 r)) := by
        intro g hg k₀
        exact ((((hg i).memL2 _ (isCompact_closedBall 0 (Λ * r)) (subset_univ _)).mono_measure
          (Measure.restrict_mono hsub le_rfl)).sub (memLp_const k₀)).integrable_sq
      have i1 := mem φ h.isH1Loc c₁
      have i2 := mem σ h.stream_isH1Loc c₂
      have hb' := hb r hr
      simp only [valAt_single] at hb'
      rw [← hq, integral_add i1 i2] at hb'
      have n1 : 0 ≤ ∫ x in ellipse q 0 r, (φ.val i x - c₁) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have n2 : 0 ≤ ∫ x in ellipse q 0 r, (σ.val i x - c₂) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      exact ⟨by linarith, by linarith⟩
    exact ⟨⟨c₁, fun r hr => (split r hr).1⟩, ⟨c₂, fun r hr => (split r hr).2⟩⟩
  exact ⟨⟨h.isH1Loc, fun i => key φ h.isH1Loc i (two i).1⟩,
    ⟨h.stream_isH1Loc, fun i => key σ h.stream_isH1Loc i (two i).2⟩⟩

/-! ## The averages -/

theorem contDiff_layerAverage {q : Mat 2} {Λ : ℝ} (h : IsShape q Λ) {f : Vec 2 → ℝ}
    (hf : P7.Moderate f) {t : Vec 2 → ℝ} (ht : ContDiff ℝ ∞ t) (ht0 : ∀ x, 0 < t x) :
    ContDiff ℝ ∞ (layerAverage q t f) := by
  have h1 := P7.contDiffOn_heat h hf
  have h2 : ContDiff ℝ ∞ fun x => ((t x ^ 2, x) : ℝ × Vec 2) := (ht.pow 2).prodMk contDiff_id
  exact h1.comp_contDiff h2 fun x => ⟨pow_pos (ht0 x) 2, mem_univ _⟩

theorem contDiff_heat {q : Mat 2} {Λ s : ℝ} (h : IsShape q Λ) {f : Vec 2 → ℝ}
    (hf : P7.Moderate f) (hs : 0 < s) : ContDiff ℝ ∞ (heat q s f) := by
  have h1 := P7.contDiffOn_heat h hf
  have h2 : ContDiff ℝ ∞ fun x => ((s, x) : ℝ × Vec 2) := contDiff_const.prodMk contDiff_id
  exact h1.comp_contDiff h2 fun x => ⟨hs, mem_univ _⟩

theorem continuous_grad {f : Vec 2 → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (grad f) :=
  continuous_pi fun _ => (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem contDiff_grad_apply {f : Vec 2 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ fun x => grad f x i :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

end HDHC.Plane.P12
