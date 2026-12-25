import HDHCPlane.Defs.Rate
import HDHCPlane.Statements.Kernel.Growth
import HDHCPlane.Statements.Kernel.AverageStationary
import HDHCPlane.Statements.Kernel.AverageMeasurable
import HDHCPlane.Proofs.Kernel.HeatPotential
import HDHCPlane.Proofs.Cube.EllipseFacts
import HDHCPlane.Proofs.Iteration.Mean.Periodic
import HDHC.Defs.SanityField
import HDHC.Defs.SanityLinear

/-!
# The averages `V_r`, `W_r`, `D_r` of a law

Shared helpers of S23, S24 and S28. The entries of `V_r(y)`, `W_r(y)`, `D_r(y)`, set to zero off
`Ω₀`, are measurable in `(y, 𝐚)`, translate with `y`, satisfy the semigroup identity `F_{r''}(y) = ∫
g_{r'²}(y - z) F_r(z) dz`, and are square integrable under `𝖧_2`. The inputs are `Growth.Stmt`,
`AverageStationary.Stmt` and `AverageMeasurable.Stmt`, taken as hypotheses, and
`HeatPotential.Stmt`.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane.P11

/-! ## Entries and the operator norm -/

theorem abs_apply_le_opNorm (A : Mat 2) (j i : Fin 2) : |A j i| ≤ opNorm A := by
  have h := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A).le_opNorm (EuclideanSpace.single i 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans (le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ j)) h
  simp [EuclideanSpace.single]

theorem sq_opNorm_le (A : Mat 2) : opNorm A ^ 2 ≤ ∑ j, ∑ i, A j i ^ 2 := by
  have h0 : 0 ≤ ∑ j, ∑ i, A j i ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : opNorm A ≤ √(∑ j, ∑ i, A j i ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt h0, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => A j i) fun i => x i
  calc opNorm A ^ 2 ≤ √(∑ j, ∑ i, A j i ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt h0

theorem opNorm_le_sum_abs (A : Mat 2) : opNorm A ≤ ∑ j, ∑ i, |A j i| := by
  have h0 : 0 ≤ ∑ j, ∑ i, |A j i| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _) h0).1 ((sq_opNorm_le A).trans ?_)
  simp only [Fin.sum_univ_two, ← sq_abs (A _ _)]
  have := abs_nonneg (A 0 0)
  have := abs_nonneg (A 0 1)
  have := abs_nonneg (A 1 0)
  have := abs_nonneg (A 1 1)
  nlinarith

/-- The squares of one column. -/
theorem sum_sq_col_le (A : Mat 2) (i : Fin 2) : ∑ j, A j i ^ 2 ≤ opNorm A ^ 2 := by
  have h := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A).le_opNorm (EuclideanSpace.single i 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (norm_nonneg _) h 2)
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [EuclideanSpace.single]

/-! ## The `L²` norm as a real number -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem eLpNorm_two_eq {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal √(∫ a, f a ^ 2 ∂μ) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  rw [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun a => by simp)

theorem integral_sq_le_of_eLpNorm_le {f : Ω → ℝ} (hf : MemLp f 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (h : eLpNorm f 2 μ ≤ ENNReal.ofReal B) : ∫ a, f a ^ 2 ∂μ ≤ B ^ 2 := by
  rw [eLpNorm_two_eq hf, ENNReal.ofReal_le_ofReal_iff hB] at h
  exact (Real.sqrt_le_left hB).1 h

theorem eLpNorm_two_le_of_sq {f : Ω → ℝ} (hf : MemLp f 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫ a, f a ^ 2 ∂μ ≤ B ^ 2) : eLpNorm f 2 μ ≤ ENNReal.ofReal B := by
  rw [eLpNorm_two_eq hf]
  exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left hB).2 h)

theorem continuous_opNorm_of :
    Continuous fun M : Fin 2 → Fin 2 → ℝ => opNorm (Matrix.of M) := by
  have h : Continuous fun A : Mat 2 => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A :=
    (Matrix.toEuclideanCLM (n := Fin 2)
      (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have h1 : Continuous fun M : Fin 2 → Fin 2 → ℝ => (Matrix.of M : Mat 2) := continuous_id
  exact (h.comp h1).norm

/-- The `L²` norm of `|A|` from the `L²` norms of the entries. -/
theorem eLpNorm_opNorm_le {A : Ω → Mat 2} {X : Fin 2 → Fin 2 → Ω → ℝ}
    (hX : ∀ j i, MemLp (X j i) 2 μ) (hA : ∀ j i, (fun a => A a j i) =ᵐ[μ] X j i) {B : ℝ}
    (hB : 0 ≤ B) (h : ∑ j, ∑ i, ∫ a, X j i a ^ 2 ∂μ ≤ B ^ 2) :
    eLpNorm (fun a => opNorm (A a)) 2 μ ≤ ENNReal.ofReal B := by
  have hae : (fun a => opNorm (A a)) =ᵐ[μ] fun a => opNorm (Matrix.of fun j i => X j i a) := by
    have h' : ∀ᵐ a ∂μ, ∀ j i, A a j i = X j i a := by
      simp only [ae_all_iff]
      exact hA
    filter_upwards [h'] with a ha
    exact congrArg opNorm (Matrix.ext ha)
  have hm : AEStronglyMeasurable (fun a => opNorm (Matrix.of fun j i => X j i a)) μ :=
    continuous_opNorm_of.comp_aestronglyMeasurable
      (AEMeasurable.of_eval fun j => AEMeasurable.of_eval fun i =>
        (hX j i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hsum : Integrable (fun a => ∑ j, ∑ i, X j i a ^ 2) μ :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => (hX j i).integrable_sq
  have hle (a : Ω) : opNorm (Matrix.of fun j i => X j i a) ^ 2 ≤ ∑ j, ∑ i, X j i a ^ 2 :=
    sq_opNorm_le _
  have hsq : Integrable (fun a => opNorm (Matrix.of fun j i => X j i a) ^ 2) μ := by
    refine hsum.mono' (hm.pow 2) (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle a
  rw [eLpNorm_congr_ae hae]
  refine eLpNorm_two_le_of_sq ((memLp_two_iff_integrable_sq hm).2 hsq) hB ?_
  refine (integral_mono hsq hsum hle).trans (le_of_eq_of_le ?_ h)
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => (hX j i).integrable_sq]
  exact Finset.sum_congr rfl fun j _ =>
    integral_finsetSum _ fun i _ => (hX j i).integrable_sq

/-! ## The facts on a law that are used -/

/-- What S23, S24 and S28 use of a law: (D1)-(D2), the growth of the potentials, the stationarity
and the measurability of the averages. -/
structure Facts (P : Measure (CoeffSpace 2)) (D : HomData) (Λ : ℝ) : Prop where
  prob : IsProbabilityMeasure P
  stationaryLaw : IsStationaryLaw P
  unitRange : IsUnitRangeLaw P
  ae_mem : ∀ᵐ a ∂P, a ∈ D.Ω
  measurableSet : MeasurableSet D.Ω
  invariant : ∀ n : Fin 2 → ℤ, translateCoeff n ⁻¹' D.Ω = D.Ω
  matrix : IsHomMatrix Λ D.sbar
  growth : ∀ a ∈ D.Ω, HasGrowth D.q (D.phi a) ∧ HasGrowth D.q (D.sig a)
  avStat : ∀ a ∈ D.Ω, ∀ (n : Fin 2 → ℤ) (r : ℝ) (y : Vec 2), 0 < r →
    D.V r y (translateCoeff n a) = D.V r (y + intVec n) a ∧
    D.W r y (translateCoeff n a) = D.W r (y + intVec n) a
  meas : ∀ r : ℝ, 0 < r → ∀ j i : Fin 2,
    Measurable (fun z : Vec 2 × CoeffSpace 2 => D.Ω.indicator (fun a => D.V r z.1 a j i) z.2) ∧
    Measurable fun z : Vec 2 × CoeffSpace 2 => D.Ω.indicator (fun a => D.W r z.1 a j i) z.2

theorem valAt_single (f : Potential) (i : Fin 2) (x : Vec 2) :
    f.valAt (Pi.single i 1) x = f.val i x := by
  simp [Potential.valAt, Pi.single_apply, Finset.sum_ite_eq']

/-- The potentials grow polynomially. -/
theorem hasGrowth_of_growth (hG : Growth.Stmt) {c : Consts} (hc : c.IsValid) {Λ : ℝ} {sbar : Mat 2}
    {a : CoeffSpace 2} {φ σ : Potential} {X H : (Fin 2 → ℤ) → ℝ}
    (h : IsHomSample c Λ sbar a φ σ X H) :
    HasGrowth (shape sbar) φ ∧ HasGrowth (shape sbar) σ := by
  obtain ⟨m, C, hC, hG⟩ := hG c hc
  have hG := hG Λ sbar a φ σ X H h 0
  have hΛ : 1 ≤ Λ := h.isHomMatrix.one_le
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hq : IsShape (shape sbar) Λ := h.isHomMatrix.isShape
  set X₀ := X (nearest 1 0) with hX₀
  have hX1 : 1 ≤ X₀ := h.one_le_X _
  -- the ellipses are bounded, with area at most `4 Λ² r²`
  have hcomp (r : ℝ) : ∃ K, IsCompact K ∧ ellipse (shape sbar) 0 r ⊆ K :=
    ⟨_, (P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hq) 0 r).isCompact_closure,
      subset_closure⟩
  have hv (r : ℝ) (hr : 1 ≤ r) :
      (volume (ellipse (shape sbar) 0 r)).toReal ≤ 4 * Λ ^ 2 * r ^ 2 := by
    have hr0 : 0 ≤ r := zero_le_one.trans hr
    have hsub : ellipse (shape sbar) 0 r ⊆
        Set.Icc (fun _ => -(Λ * r)) (fun _ => Λ * r) := by
      intro x hx
      have hb (i : Fin 2) := abs_le.1 (by
        simpa using P3.abs_sub_le_of_mem_ellipse hq hΛ0 hr0 hx i : |x i| ≤ Λ * r)
      exact ⟨fun i => (hb i).1, fun i => (hb i).2⟩
    have h1 := measure_mono (μ := volume) hsub
    rw [Real.volume_Icc_pi] at h1
    have h2 : (0 : ℝ) ≤ Λ * r - -(Λ * r) := by
      have := mul_nonneg hΛ0 hr0
      linarith
    refine (ENNReal.toReal_mono (by simp) h1).trans (le_of_eq ?_)
    rw [Finset.prod_const, ENNReal.toReal_pow, ENNReal.toReal_ofReal h2, Finset.card_univ,
      Fintype.card_fin]
    ring
  have sq : ∀ (u : Vec 2 → ℝ) (g : Vec 2 → Vec 2), IsH1Loc Set.univ u g → ∀ (k r : ℝ),
      IntegrableOn (fun x => (u x - k) ^ 2) (ellipse (shape sbar) 0 r) ∧
      IntegrableOn (fun x => (u x) ^ 2) (ellipse (shape sbar) 0 r) ∧
      IntegrableOn (fun _ => k ^ 2) (ellipse (shape sbar) 0 r) := by
    intro u g hu k r
    obtain ⟨K, hK, hsub⟩ := hcomp r
    have h1 : MemLp u 2 (volume.restrict K) := hu.memL2 K hK (Set.subset_univ _)
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    have h2 : MemLp (fun x => u x - k) 2 (volume.restrict K) := h1.sub (memLp_const k)
    exact ⟨IntegrableOn.mono_set h2.integrable_sq hsub,
      IntegrableOn.mono_set h1.integrable_sq hsub,
      IntegrableOn.mono_set (integrable_const (μ := volume.restrict K) (k ^ 2)) hsub⟩
  have main : ∀ (u : Vec 2 → ℝ) (g : Vec 2 → Vec 2), IsH1Loc Set.univ u g → ∀ (k B : ℝ), 0 ≤ B →
      (∀ r, X₀ ≤ r → ∫ x in ellipse (shape sbar) 0 r, (u x - k) ^ 2 ≤ B * r ^ 4) →
      ∃ (B : ℝ) (n : ℕ), ∀ r : ℝ, 1 ≤ r → ∫ x in ellipse (shape sbar) 0 r, u x ^ 2 ≤ B * r ^ n := by
    intro u g hu k B hB hb
    refine ⟨2 * B * X₀ ^ 4 + 2 * k ^ 2 * (4 * Λ ^ 2) * X₀ ^ 2, 4, fun r hr => ?_⟩
    set R := max r X₀ with hR
    have hR1 : 1 ≤ R := hr.trans (le_max_left _ _)
    have hRr : R ≤ X₀ * r := max_le (by nlinarith) (by nlinarith)
    have hsub : ellipse (shape sbar) 0 r ⊆ ellipse (shape sbar) 0 R := by
      intro x hx
      have : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by linarith) (le_max_left _ _) 2
      exact lt_of_lt_of_le hx this
    obtain ⟨i1, i2, i3⟩ := sq u g hu k R
    have e1 : ∫ x in ellipse (shape sbar) 0 r, u x ^ 2 ≤ ∫ x in ellipse (shape sbar) 0 R, u x ^ 2 :=
      setIntegral_mono_set i2 (Filter.Eventually.of_forall fun x => sq_nonneg _)
        (Filter.Eventually.of_forall hsub)
    have e2 : ∫ x in ellipse (shape sbar) 0 R, u x ^ 2 ≤
        ∫ x in ellipse (shape sbar) 0 R, (2 * (u x - k) ^ 2 + 2 * k ^ 2) :=
      integral_mono i2 ((i1.const_mul 2).add (i3.const_mul 2)) fun x => by
        simp only; nlinarith [sq_nonneg (u x - 2 * k)]
    have e3 : ∫ x in ellipse (shape sbar) 0 R, (2 * (u x - k) ^ 2 + 2 * k ^ 2) =
        2 * (∫ x in ellipse (shape sbar) 0 R, (u x - k) ^ 2) +
          (volume (ellipse (shape sbar) 0 R)).toReal * (2 * k ^ 2) := by
      rw [integral_add (i1.const_mul 2) (i3.const_mul 2), integral_const_mul, integral_const]
      simp [Measure.real]
    have e4 := hb R (le_max_right _ _)
    have e5 := hv R hR1
    have e6 : R ^ 4 ≤ X₀ ^ 4 * r ^ 4 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hRr 4
    have e7 : 4 * Λ ^ 2 * R ^ 2 ≤ 4 * Λ ^ 2 * (X₀ ^ 2 * r ^ 4) := by
      have a1 : R ^ 2 ≤ X₀ ^ 2 * r ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hRr 2
      have a2 : r ^ 2 ≤ r ^ 4 := pow_le_pow_right₀ hr (by norm_num)
      exact mul_le_mul_of_nonneg_left (a1.trans (by gcongr)) (by positivity)
    calc _ ≤ _ := e1
      _ ≤ _ := e2
      _ = _ := e3
      _ ≤ 2 * (B * (X₀ ^ 4 * r ^ 4)) + 4 * Λ ^ 2 * (X₀ ^ 2 * r ^ 4) * (2 * k ^ 2) := by
          gcongr
          · exact e4.trans (by gcongr)
          · exact e5.trans e7
      _ = _ := by ring
  have hB (i : Fin 2) : 0 ≤ C * Λ ^ m * vecNormSq (Pi.single i 1 : Vec 2) := by
    have : 0 ≤ vecNormSq (Pi.single i 1 : Vec 2) := by
      unfold vecNormSq vecDot
      exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
    positivity
  constructor
  · refine ⟨h.isH1Loc, fun i => ?_⟩
    obtain ⟨c₁, c₂, hg⟩ := hG (Pi.single i 1)
    refine main _ _ (h.isH1Loc i) c₁ _ (hB i) fun r hr => (le_trans ?_ (hg r hr))
    simp only [valAt_single]
    refine integral_mono (sq _ _ (h.isH1Loc i) c₁ r).1
      ((sq _ _ (h.isH1Loc i) c₁ r).1.add (sq _ _ (h.stream_isH1Loc i) c₂ r).1) fun x => ?_
    nlinarith [sq_nonneg (σ.val i x - c₂)]
  · refine ⟨h.stream_isH1Loc, fun i => ?_⟩
    obtain ⟨c₁, c₂, hg⟩ := hG (Pi.single i 1)
    refine main _ _ (h.stream_isH1Loc i) c₂ _ (hB i) fun r hr => (le_trans ?_ (hg r hr))
    simp only [valAt_single]
    refine integral_mono (sq _ _ (h.stream_isH1Loc i) c₂ r).1
      ((sq _ _ (h.isH1Loc i) c₁ r).1.add (sq _ _ (h.stream_isH1Loc i) c₂ r).1) fun x => ?_
    nlinarith [sq_nonneg (φ.val i x - c₁)]

theorem facts (hG : Growth.Stmt) (hS : AverageStationary.Stmt) (hM : AverageMeasurable.Stmt)
    {c : Consts} (hc : c.IsValid) {M : ℝ≥0∞ → ℝ} {Λ : ℝ} {P : Measure (CoeffSpace 2)}
    {D : HomData} (h : IsHomLaw c M Λ P D) : Facts P D Λ := by
  have := h.isProbabilityMeasure
  obtain ⟨a₀, ha₀⟩ := h.ae_mem.exists
  exact
    { prob := h.isProbabilityMeasure
      stationaryLaw := h.isStationary
      unitRange := h.isUnitRange
      ae_mem := h.ae_mem
      measurableSet := h.measurableSet
      invariant := h.invariant
      matrix := (h.isHomSample a₀ ha₀).isHomMatrix
      growth := fun a ha => hasGrowth_of_growth hG hc (h.isHomSample a ha)
      avStat := fun a ha n r y hr => hS c M Λ P D hc h a ha n r y hr
      meas := (hM c M Λ P D hc h).1 }

/-! ## The entries, set to zero off `Ω₀` -/

/-- The entry `(j, i)` of `V_r(y)`, zero off `Ω₀`. -/
noncomputable def Vm (D : HomData) (r : ℝ) (y : Vec 2) (j i : Fin 2) : CoeffSpace 2 → ℝ :=
  D.Ω.indicator fun a => D.V r y a j i

/-- The entry `(j, i)` of `W_r(y)`, zero off `Ω₀`. -/
noncomputable def Wm (D : HomData) (r : ℝ) (y : Vec 2) (j i : Fin 2) : CoeffSpace 2 → ℝ :=
  D.Ω.indicator fun a => D.W r y a j i

/-- The entry `(j, i)` of `D_r(y)`, zero off `Ω₀`. -/
noncomputable def Dm (D : HomData) (r : ℝ) (y : Vec 2) (j i : Fin 2) : CoeffSpace 2 → ℝ :=
  D.Ω.indicator fun a => D.Dev r y a j i

variable {D : HomData} {P : Measure (CoeffSpace 2)} {Λ r : ℝ}

theorem Dm_eq (D : HomData) (r : ℝ) (y : Vec 2) (j i : Fin 2) (a : CoeffSpace 2) :
    Dm D r y j i a =
      Wm D r y j i a - (D.sbar j 0 * Vm D r y 0 i a + D.sbar j 1 * Vm D r y 1 i a) := by
  by_cases ha : a ∈ D.Ω
  · simp [Dm, Wm, Vm, ha, HomData.Dev, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Dm, Wm, Vm, ha]

variable (F : Facts P D Λ)
include F

theorem Vm_ae (r : ℝ) (y : Vec 2) (j i : Fin 2) : Vm D r y j i =ᵐ[P] fun a => D.V r y a j i := by
  filter_upwards [F.ae_mem] with a ha
  simp [Vm, ha]

theorem Wm_ae (r : ℝ) (y : Vec 2) (j i : Fin 2) : Wm D r y j i =ᵐ[P] fun a => D.W r y a j i := by
  filter_upwards [F.ae_mem] with a ha
  simp [Wm, ha]

theorem Dm_ae (r : ℝ) (y : Vec 2) (j i : Fin 2) : Dm D r y j i =ᵐ[P] fun a => D.Dev r y a j i := by
  filter_upwards [F.ae_mem] with a ha
  simp [Dm, ha]

theorem measurable_Vm (hr : 0 < r) (j i : Fin 2) :
    Measurable (Function.uncurry fun y a => Vm D r y j i a) :=
  (F.meas r hr j i).1

theorem measurable_Wm (hr : 0 < r) (j i : Fin 2) :
    Measurable (Function.uncurry fun y a => Wm D r y j i a) :=
  (F.meas r hr j i).2

theorem measurable_Dm (hr : 0 < r) (j i : Fin 2) :
    Measurable (Function.uncurry fun y a => Dm D r y j i a) := by
  have e : (Function.uncurry fun y a => Dm D r y j i a) = fun p : Vec 2 × CoeffSpace 2 =>
      Wm D r p.1 j i p.2 -
        (D.sbar j 0 * Vm D r p.1 0 i p.2 + D.sbar j 1 * Vm D r p.1 1 i p.2) := by
    funext p
    exact Dm_eq D r p.1 j i p.2
  rw [e]
  exact (measurable_Wm F hr j i).sub
    (((measurable_Vm F hr 0 i).const_mul _).add ((measurable_Vm F hr 1 i).const_mul _))

omit F in
theorem measurable_section {f : Vec 2 → CoeffSpace 2 → ℝ}
    (hf : Measurable (Function.uncurry f)) (y : Vec 2) : Measurable (f y) :=
  hf.comp measurable_prodMk_left

theorem mem_translate_iff (n : Fin 2 → ℤ) (a : CoeffSpace 2) :
    translateCoeff n a ∈ D.Ω ↔ a ∈ D.Ω := by
  change a ∈ translateCoeff n ⁻¹' D.Ω ↔ _
  rw [F.invariant n]

theorem Vm_translate (hr : 0 < r) (y : Vec 2) (n : Fin 2 → ℤ) (j i : Fin 2) (a : CoeffSpace 2) :
    Vm D r (y + intVec n) j i a = Vm D r y j i (translateCoeff n a) := by
  by_cases ha : a ∈ D.Ω
  · rw [Vm, Vm, Set.indicator_of_mem ha, Set.indicator_of_mem ((mem_translate_iff F n a).2 ha),
      (F.avStat a ha n r y hr).1]
  · rw [Vm, Vm, Set.indicator_of_notMem ha,
      Set.indicator_of_notMem (mt (mem_translate_iff F n a).1 ha)]

theorem Wm_translate (hr : 0 < r) (y : Vec 2) (n : Fin 2 → ℤ) (j i : Fin 2) (a : CoeffSpace 2) :
    Wm D r (y + intVec n) j i a = Wm D r y j i (translateCoeff n a) := by
  by_cases ha : a ∈ D.Ω
  · rw [Wm, Wm, Set.indicator_of_mem ha, Set.indicator_of_mem ((mem_translate_iff F n a).2 ha),
      (F.avStat a ha n r y hr).2]
  · rw [Wm, Wm, Set.indicator_of_notMem ha,
      Set.indicator_of_notMem (mt (mem_translate_iff F n a).1 ha)]

theorem Dm_translate (hr : 0 < r) (y : Vec 2) (n : Fin 2 → ℤ) (j i : Fin 2) (a : CoeffSpace 2) :
    Dm D r (y + intVec n) j i a = Dm D r y j i (translateCoeff n a) := by
  simp only [Dm_eq, Vm_translate F hr, Wm_translate F hr]

theorem integral_translate (n : Fin 2 → ℤ) {G : CoeffSpace 2 → ℝ} (hG : Measurable G) :
    ∫ a, G (translateCoeff n a) ∂P = ∫ a, G a ∂P := by
  have h := integral_map (μ := P) (measurable_translateCoeff n).aemeasurable
    (f := G) hG.aestronglyMeasurable
  rw [F.stationaryLaw n] at h
  exact h.symm

/-! ## The semigroup identity -/

theorem Vm_semigroup {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (y : Vec 2) (j i : Fin 2)
    (a : CoeffSpace 2) :
    Integrable (fun z => gauss D.q (r' ^ 2) (y - z) * Vm D r z j i a) ∧
      Vm D √(r ^ 2 + r' ^ 2) y j i a =
        ∫ z, gauss D.q (r' ^ 2) (y - z) * Vm D r z j i a := by
  by_cases ha : a ∈ D.Ω
  · have h := (HeatPotential.proof Λ D.q (D.phi a) F.matrix.isShape (F.growth a ha).1
      i).2.2.2.2.2.1 r r' hr hr' y j
    simp only [Vm, Set.indicator_of_mem ha]
    exact h
  · simp [Vm, Set.indicator_of_notMem ha]

theorem Wm_semigroup {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (y : Vec 2) (j i : Fin 2)
    (a : CoeffSpace 2) :
    Integrable (fun z => gauss D.q (r' ^ 2) (y - z) * Wm D r z j i a) ∧
      Wm D √(r ^ 2 + r' ^ 2) y j i a =
        ∫ z, gauss D.q (r' ^ 2) (y - z) * Wm D r z j i a := by
  by_cases ha : a ∈ D.Ω
  · have h (k : Fin 2) := (HeatPotential.proof Λ D.q (D.sig a) F.matrix.isShape
      (F.growth a ha).2 i).2.2.2.2.2.1 r r' hr hr' y k
    have e (s : ℝ) (z : Vec 2) : D.W s z a j i =
        rot j 0 * heatGrad D.q s (D.sig a) z 0 i +
          rot j 1 * heatGrad D.q s (D.sig a) z 1 i := by
      simp [HomData.W, Matrix.mul_apply, Fin.sum_univ_two]
    have e' : (fun z => gauss D.q (r' ^ 2) (y - z) * D.W r z a j i) = fun z =>
        rot j 0 * (gauss D.q (r' ^ 2) (y - z) * heatGrad D.q r (D.sig a) z 0 i) +
          rot j 1 * (gauss D.q (r' ^ 2) (y - z) * heatGrad D.q r (D.sig a) z 1 i) := by
      funext z
      rw [e]
      ring
    simp only [Wm, Set.indicator_of_mem ha]
    have i0 := (h 0).1.const_mul (rot j 0)
    have i1 := (h 1).1.const_mul (rot j 1)
    rw [e', e, (h 0).2, (h 1).2]
    exact ⟨i0.add i1, by rw [integral_add i0 i1, integral_const_mul, integral_const_mul]⟩
  · simp [Wm, Set.indicator_of_notMem ha]

theorem Dm_semigroup {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (y : Vec 2) (j i : Fin 2)
    (a : CoeffSpace 2) :
    Integrable (fun z => gauss D.q (r' ^ 2) (y - z) * Dm D r z j i a) ∧
      Dm D √(r ^ 2 + r' ^ 2) y j i a =
        ∫ z, gauss D.q (r' ^ 2) (y - z) * Dm D r z j i a := by
  have hW := Wm_semigroup F hr hr' y j i a
  have h0 := Vm_semigroup F hr hr' y 0 i a
  have h1 := Vm_semigroup F hr hr' y 1 i a
  have e : (fun z => gauss D.q (r' ^ 2) (y - z) * Dm D r z j i a) = fun z =>
      gauss D.q (r' ^ 2) (y - z) * Wm D r z j i a -
        (D.sbar j 0 * (gauss D.q (r' ^ 2) (y - z) * Vm D r z 0 i a) +
          D.sbar j 1 * (gauss D.q (r' ^ 2) (y - z) * Vm D r z 1 i a)) := by
    funext z
    rw [Dm_eq]
    ring
  have i0 := h0.1.const_mul (D.sbar j 0)
  have i1 := h1.1.const_mul (D.sbar j 1)
  have i2 : Integrable (fun z => D.sbar j 0 * (gauss D.q (r' ^ 2) (y - z) * Vm D r z 0 i a) +
      D.sbar j 1 * (gauss D.q (r' ^ 2) (y - z) * Vm D r z 1 i a)) := i0.add i1
  rw [e]
  refine ⟨hW.1.sub i2, ?_⟩
  rw [Dm_eq, integral_sub hW.1 i2, integral_add i0 i1, integral_const_mul, integral_const_mul,
    hW.2, h0.2, h1.2]

/-! ## Bounds under `𝖧_2` -/

theorem abs_sbar_le (j k : Fin 2) : |D.sbar j k| ≤ Λ := by
  have hΛ : 0 < Λ := one_pos.trans_le F.matrix.one_le
  have h01 : D.sbar 1 0 = D.sbar 0 1 := by
    simpa using congrFun (congrFun F.matrix.isSymm 0) 1
  have hq (x : Vec 2) : 0 ≤ vecDot x (matVecMul D.sbar x) ∧
      vecDot x (matVecMul D.sbar x) ≤ Λ * vecNormSq x :=
    ⟨le_trans (mul_nonneg (inv_nonneg.2 hΛ.le)
      (P7.vecNormSq_nonneg' x)) (F.matrix.ge x), F.matrix.le x⟩
  have h1 := hq ![1, 0]
  have h2 := hq ![0, 1]
  have h3 := hq ![1, 1]
  have h4 := hq ![1, -1]
  simp [vecDot, matVecMul, vecNormSq, Fin.sum_univ_two, h01] at h1 h2 h3 h4
  have d0 : |D.sbar 0 0| ≤ Λ := abs_le.2 ⟨by linarith, h1.2⟩
  have d1 : |D.sbar 1 1| ≤ Λ := abs_le.2 ⟨by linarith, h2.2⟩
  have o : |D.sbar 0 1| ≤ Λ := abs_le.2 ⟨by linarith, by linarith⟩
  fin_cases j <;> fin_cases k
  · exact d0
  · exact o
  · exact h01 ▸ o
  · exact d1

/-- The entries of `V_r(y)` and `W_r(y)` under `𝖧_2`. -/
theorem memLp_VW {α M' : ℝ} (hM' : 0 ≤ M') (hR : HasRate D P 2 α M') (hr : 1 ≤ r) (y : Vec 2)
    (j i : Fin 2) :
    (MemLp (Vm D r y j i) 2 P ∧ ∫ a, Vm D r y j i a ^ 2 ∂P ≤ (M' * r ^ (-α)) ^ 2) ∧
    (MemLp (Wm D r y j i) 2 P ∧ ∫ a, Wm D r y j i a ^ 2 ∂P ≤ (M' * r ^ (-α)) ^ 2) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hB : 0 ≤ M' * r ^ (-α) := mul_nonneg hM' (Real.rpow_nonneg hr0.le _)
  have main (f : CoeffSpace 2 → ℝ) (G : CoeffSpace 2 → ℝ) (hf : Measurable f)
      (hle : ∀ᵐ a ∂P, ‖f a‖ ≤ ‖G a‖) (hG : eLpNorm G 2 P ≤ ENNReal.ofReal (M' * r ^ (-α))) :
      MemLp f 2 P ∧ ∫ a, f a ^ 2 ∂P ≤ (M' * r ^ (-α)) ^ 2 := by
    have h1 : eLpNorm f 2 P ≤ ENNReal.ofReal (M' * r ^ (-α)) :=
      (eLpNorm_mono_ae hf.aestronglyMeasurable hle).trans hG
    have h2 : MemLp f 2 P := h1.trans_lt ENNReal.ofReal_lt_top
    exact ⟨h2, integral_sq_le_of_eLpNorm_le h2 hB h1⟩
  have h := hR y r hr
  have hle (A : Mat 2) : ‖A j i‖ ≤ ‖opNorm A‖ := by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ opNorm A from norm_nonneg _)]
    exact abs_apply_le_opNorm A j i
  constructor
  · refine main _ (fun a => opNorm (D.V r y a))
      (measurable_section (measurable_Vm F hr0 j i) y) ?_ (le_self_add.trans h)
    filter_upwards [Vm_ae F r y j i] with a ha
    rw [ha]
    exact hle _
  · refine main _ (fun a => opNorm (D.W r y a))
      (measurable_section (measurable_Wm F hr0 j i) y) ?_ (le_add_self.trans h)
    filter_upwards [Wm_ae F r y j i] with a ha
    rw [ha]
    exact hle _

/-- The entries of `D_r(y)` under `𝖧_2`. -/
theorem memLp_Dm {α M' : ℝ} (hM' : 0 ≤ M') (hR : HasRate D P 2 α M') (hr : 1 ≤ r) (y : Vec 2)
    (j i : Fin 2) :
    MemLp (Dm D r y j i) 2 P ∧ ∫ a, Dm D r y j i a ^ 2 ∂P ≤ (3 * Λ * M' * r ^ (-α)) ^ 2 := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hΛ := F.matrix.one_le
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  set B := M' * r ^ (-α) with hBdef
  have hB : 0 ≤ B := mul_nonneg hM' (Real.rpow_nonneg hr0.le _)
  have hV (k : Fin 2) := (memLp_VW F hM' hR hr y k i).1
  have hW := (memLp_VW F hM' hR hr y j i).2
  have hm : Measurable (Dm D r y j i) := measurable_section (measurable_Dm F hr0 j i) y
  have hsum : Integrable (fun a => 3 * Wm D r y j i a ^ 2 + 3 * Λ ^ 2 * Vm D r y 0 i a ^ 2 +
      3 * Λ ^ 2 * Vm D r y 1 i a ^ 2) P :=
    ((hW.1.integrable_sq.const_mul 3).add ((hV 0).1.integrable_sq.const_mul _)).add
      ((hV 1).1.integrable_sq.const_mul _)
  have hpt (a : CoeffSpace 2) : Dm D r y j i a ^ 2 ≤ 3 * Wm D r y j i a ^ 2 +
      3 * Λ ^ 2 * Vm D r y 0 i a ^ 2 + 3 * Λ ^ 2 * Vm D r y 1 i a ^ 2 := by
    have hs (k : Fin 2) (v : ℝ) : (D.sbar j k * v) ^ 2 ≤ Λ ^ 2 * v ^ 2 := by
      rw [mul_pow, ← sq_abs (D.sbar j k)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (abs_sbar_le F j k) 2) (sq_nonneg _)
    have h3 (x y z : ℝ) : (x - (y + z)) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by
      nlinarith [sq_nonneg (x + y), sq_nonneg (x + z), sq_nonneg (y - z)]
    rw [Dm_eq]
    refine (h3 _ _ _).trans ?_
    have a0 := hs 0 (Vm D r y 0 i a)
    have a1 := hs 1 (Vm D r y 1 i a)
    nlinarith
  have hsq : Integrable (fun a => Dm D r y j i a ^ 2) P := by
    refine hsum.mono' (hm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt a
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hsq, ?_⟩
  refine (integral_mono hsq hsum hpt).trans ?_
  have i0 : Integrable (fun a => 3 * Wm D r y j i a ^ 2) P := hW.1.integrable_sq.const_mul _
  have i1 : Integrable (fun a => 3 * Λ ^ 2 * Vm D r y 0 i a ^ 2) P :=
    (hV 0).1.integrable_sq.const_mul _
  have i2 : Integrable (fun a => 3 * Λ ^ 2 * Vm D r y 1 i a ^ 2) P :=
    (hV 1).1.integrable_sq.const_mul _
  have i3 : Integrable (fun a => 3 * Wm D r y j i a ^ 2 + 3 * Λ ^ 2 * Vm D r y 0 i a ^ 2) P :=
    i0.add i1
  rw [integral_add i3 i2, integral_add i0 i1, integral_const_mul, integral_const_mul,
    integral_const_mul]
  have e : 3 * Λ * M' * r ^ (-α) = 3 * Λ * B := by rw [hBdef]; ring
  rw [e]
  have b0 := hW.2
  have b1 := (hV 0).2
  have b2 := (hV 1).2
  have h1 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  have h2 : 0 ≤ B ^ 2 := sq_nonneg _
  have c1 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ 3 * Λ ^ 2)
  have c2 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 3 * Λ ^ 2)
  have c0 : B ^ 2 ≤ Λ ^ 2 * B ^ 2 := le_mul_of_one_le_left h2 h1
  nlinarith

end HDHC.Plane.P11
