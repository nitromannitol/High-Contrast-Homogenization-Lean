import HDHCPlane.Statements.Iteration.Comparison
import HDHCPlane.Proofs.Closing.Kernels
import HDHCPlane.Proofs.Iteration.FourthMoment
import HDHCPlane.Proofs.Iteration.Comparison.Moments
import HDHCPlane.Proofs.Iteration.Comparison.Scales
import HDHC.Defs.SanityField

/-!
# Lemma `l:cmp`: proof of `Comparison.Stmt`

The field `𝐀 = F G⁻¹` (or `s̄`) is built from the local functions of `l:meas`; on every sample `|𝐀 -
s̄ - D_r|` is at most a sum of terms whose `L²(Ω)` norms are bounded by `l:osc`, `l:base`,
`l:interp` and (D3). Helpers are in `Comparison/`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace HDHC.Plane

namespace P10

/-- The operator norm of a matrix with measurable entries. -/
theorem aestronglyMeasurable_opNorm_entries {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (F : Ω → Mat 2) (h : ∀ j i, AEStronglyMeasurable (fun a => F a j i) P) :
    AEStronglyMeasurable (fun a => opNorm (F a)) P := by
  have h1 : AEMeasurable (fun a => (fun j i => F a j i : Fin 2 → Fin 2 → ℝ)) P :=
    AEMeasurable.of_eval fun j => AEMeasurable.of_eval fun i => (h j i).aemeasurable
  have h2 : Continuous (fun B : Fin 2 → Fin 2 → ℝ => opNorm (d := 2) B) := continuous_opNorm_two
  exact h2.comp_aestronglyMeasurable h1.aestronglyMeasurable

/-- A function that is measurable on `Ω₀` is measurable almost everywhere. -/
theorem aestronglyMeasurable_of_indicator' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Set Ω} (hS : ∀ᵐ a ∂P, a ∈ S) {F : Ω → ℝ} (h : Measurable (S.indicator F)) :
    AEStronglyMeasurable F P := by
  refine h.aestronglyMeasurable.congr ?_
  filter_upwards [hS] with a ha
  exact indicator_of_mem ha F

/-- `‖ω‖_{L^p} ≤ 12 C Λ^{m+1} M' ϱ^{-α}` from `l:osc`. -/
theorem eLpNorm_localOsc_le {c : Consts} {M : ℝ≥0∞ → ℝ} {Λ : ℝ} {P : Measure (CoeffSpace 2)}
    {D : HomData} (h : IsHomLaw c M Λ P D) {mO : ℕ} {CO α M' ϱ T : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hCO : 0 ≤ CO) (hM' : 0 ≤ M') (hΛ : 1 ≤ Λ) (hq : IsShape D.q Λ)
    (hα : 0 ≤ α) (hϱ : 0 < ϱ) (hϱT : ϱ ≤ 3 * T) (hT : 2 ≤ 3 * T) (y : Vec 2)
    (hosc : ∀ (e : Vec 2) (y : Vec 2) (ρ : ℝ), 2 ≤ ρ →
      eLpNorm (fun a => ρ⁻¹ * oscNorm (ellipse D.q y ρ) ((D.phi a).valAt e)) p P ≤
        ENNReal.ofReal (CO * Λ ^ mO * M' * ρ ^ (-α) * vecLen e))
    (hmeas : ∀ (e : Vec 2) (y : Vec 2) (ρ : ℝ), 0 < ρ → AEStronglyMeasurable
      (fun a => oscNorm (ellipse D.q y ρ) ((D.phi a).valAt e)) P)
    (hω : AEStronglyMeasurable (fun a => localOsc T (D.phi a) y) P) :
    eLpNorm (fun a => localOsc T (D.phi a) y) p P ≤
      ENNReal.ofReal (12 * CO * Λ ^ (mO + 1) * M' * ϱ ^ (-α)) := by
  have hT0 : 0 < T := by linarith
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  set h0 : Fin 2 → CoeffSpace 2 → ℝ := fun i a =>
    (3 * T)⁻¹ * oscNorm (ellipse D.q y (3 * T)) ((D.phi a).valAt (Pi.single i 1)) with hh
  have hm : ∀ i, AEStronglyMeasurable (h0 i) P := fun i =>
    (hmeas _ y _ (by positivity)).const_mul _
  set β := CO * Λ ^ mO * M' * ϱ ^ (-α) with hβ
  have hβ0 : 0 ≤ β :=
    mul_nonneg (mul_nonneg (mul_nonneg hCO (pow_nonneg hΛ0 _)) hM') (Real.rpow_nonneg hϱ.le _)
  have hb : ∀ i, eLpNorm (h0 i) p P ≤ ENNReal.ofReal β := fun i => by
    refine (hosc (Pi.single i 1) y (3 * T) hT).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : vecLen (Pi.single i 1 : Vec 2) = 1 := by
      unfold vecLen
      fin_cases i <;> simp [vecNormSq, vecDot, Fin.sum_univ_two]
    rw [e, mul_one, hβ]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hϱ hϱT (by linarith)) ?_
    exact mul_nonneg (mul_nonneg hCO (pow_nonneg hΛ0 _)) hM'
  have hsum := eLpNorm_add_le_ofReal hp hβ0 hβ0 (hb 0) (hb 1)
  have h6 := eLpNorm_const_mul_le' (F := fun a => h0 0 a + h0 1 a) ((hm 0).add (hm 1))
    (by positivity : 0 ≤ 6 * Λ) hsum
  refine le_trans (eLpNorm_mono_ae_real hω ?_) (h6.trans (le_of_eq ?_))
  · filter_upwards [h.ae_mem] with a ha
    have hnn : 0 ≤ localOsc T (D.phi a) y :=
      le_max_of_le_left (mul_nonneg (inv_nonneg.2 hT0.le) (Real.sqrt_nonneg _))
    rw [Real.norm_of_nonneg hnn]
    exact localOsc_le_ellipse hq hΛ hT0 (h.isHomSample a ha).isH1Loc y
  · congr 1
    rw [hβ, pow_succ]
    ring

/-- The moment of `𝒳(n)`, from (D3) and stationarity. -/
theorem eLpNorm_translate_X_le {c : Consts} {M : ℝ≥0∞ → ℝ} {Λ : ℝ}
    {P : Measure (CoeffSpace 2)} {D : HomData} (h : IsHomLaw c M Λ P D) (hΛ : 0 ≤ Λ)
    (n : Fin 2 → ℤ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    eLpNorm (fun a => D.X (translateCoeff n a)) p P ≤ ENNReal.ofReal (|M p| * Λ ^ c.m) := by
  have hst := h.isStationary n
  have hτ : AEMeasurable (translateCoeff n) P := (measurable_translateCoeff n).aemeasurable
  have e : eLpNorm (fun a => D.X (translateCoeff n a)) p P = eLpNorm D.X p P := by
    conv_rhs => rw [← hst]
    exact (eLpNorm_map_measure (by rw [hst]; exact h.measurable_X.aestronglyMeasurable) hτ).symm
  rw [e]
  refine (h.moment_X p hp hp').trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hΛ _)

end P10

open P10 in
/-- The inputs are `l:local` (S19), `l:meas` (S18), `l:avgmeas` (S20), `l:osc` (S22), `l:base`
(S21), `l:interp` (S26) and `l:exp` (S25). -/
theorem Comparison.proof : Comparison.Stmt := by
  intro c hc
  have hκ := hc.κ_pos
  have hκ' := hc.κ_le
  obtain ⟨C₁, m₁, mL, hC₁, hL⟩ := Localization.proof c hc
  have hN : 1 ≤ ⌈2 / (c.κ / 2)⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
  obtain ⟨CL, hCL, hloc⟩ := hL _ hN
  obtain ⟨mO, hOm⟩ := Oscillation.proof c hc
  obtain ⟨mB, hBm⟩ := Base.proof c hc
  refine ⟨⌈16 * (m₁ : ℝ) / (3 * c.κ)⌉₊ + 2 * (mL + 1), 2 * mL + 3 * mO + 2 * mB + c.m + 6,
    fun M => ?_⟩
  set n : ℝ≥0∞ := ((2 + ⌈3 / c.κ⌉₊ : ℕ) : ℝ≥0∞) with hn
  have h12 : 12 ≤ ⌈3 / c.κ⌉₊ := by
    have h1 : (12 : ℝ) ≤ 3 / c.κ := by
      rw [le_div_iff₀ hκ]
      linarith
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have h4n : (4 : ℝ≥0∞) ≤ n := by
    rw [hn]
    exact_mod_cast (show 4 ≤ 2 + ⌈3 / c.κ⌉₊ by omega)
  have h2n : (2 : ℝ≥0∞) ≤ n := le_trans (by norm_num) h4n
  have hnt : n ≠ ∞ := by
    rw [hn]
    exact ENNReal.natCast_ne_top _
  obtain ⟨CO2, hCO2, hO2⟩ := hOm M 2 le_rfl ENNReal.ofNat_ne_top
  obtain ⟨COn, hCOn, hOn⟩ := hOm M n h2n hnt
  obtain ⟨CB, hCB, hBn⟩ := hBm M n h2n hnt
  have hCO20 : 0 ≤ CO2 := zero_le_one.trans hCO2
  have hCOn0 : 0 ≤ COn := zero_le_one.trans hCOn
  have hCB0 : 0 ≤ CB := zero_le_one.trans hCB
  have hCL0 : 0 ≤ CL := zero_le_one.trans hCL
  have hC₁0 : 0 ≤ C₁ := zero_le_one.trans hC₁
  refine ⟨4 + C₁ ^ (16 / (3 * c.κ)) + (64 * CL) ^ 2,
    1 + 16 * CL * (12 * CO2) + 8 * CL + 6400 * CB ^ 2 +
      51200 * CL ^ 2 * (12 * CO2 * (12 * COn * CB) ^ 2) + 3 * |M 2| + 2 * CB * |M 4|,
    ?_, ?_, ?_⟩
  · have h1 := Real.rpow_nonneg hC₁0 (16 / (3 * c.κ))
    have h2 := sq_nonneg (64 * CL)
    linarith
  · have : 0 ≤ 16 * CL * (12 * CO2) + 8 * CL + 6400 * CB ^ 2 +
        51200 * CL ^ 2 * (12 * CO2 * (12 * COn * CB) ^ 2) + 3 * |M 2| + 2 * CB * |M 4| := by
      positivity
    linarith
  intro Λ P D h α M' hκα hα hM' hrate R T hR hT
  have := h.isProbabilityMeasure
  obtain ⟨a₀, ha₀⟩ := h.ae_mem.exists
  have h₀ := (h.isHomSample a₀ ha₀).isHomMatrix
  have hΛ : 1 ≤ Λ := h₀.one_le
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hq : IsShape D.q Λ := h₀.isShape
  have hS : opNorm D.sbar ≤ Λ :=
    opNorm_le_of_form h₀.isSymm hΛ0
      (fun x => le_trans (mul_nonneg (inv_nonneg.2 hΛ0.le)
        (add_nonneg (mul_self_nonneg (x 0)) (mul_self_nonneg (x 1)) |>.trans_eq
          (by simp [vecNormSq, vecDot, Fin.sum_univ_two]))) (h₀.ge x))
      h₀.le
  have hsc := cmpScales hκ hκ' hκα hα hΛ hC₁ hCL hR
  set r := R ^ (1 - c.κ / 2) with hr
  set ϱ := R ^ (1 - expShort c.κ α) with hϱ
  set δ := R ^ (-α - c.κ / 160) with hδ
  have hr2 := hsc.two_le
  have hr1 : 1 ≤ r := le_trans one_le_two hr2
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hrϱ := hsc.r_le
  have hϱ2 : 2 ≤ ϱ := hr2.trans hrϱ
  have hϱ1 : 1 ≤ ϱ := le_trans one_le_two hϱ2
  have hϱ0 : 0 < ϱ := one_pos.trans_le hϱ1
  have hΛϱ : ϱ ≤ Λ * ϱ := le_mul_of_one_le_left hϱ0.le hΛ
  have hTϱ : 72 * Λ * ϱ ≤ T := hT.2.1
  have hϱT : ϱ ≤ 3 * T := by linarith
  have h3T : 2 ≤ 3 * T := hϱ2.trans hϱT
  have hT0 : 0 < T := by linarith
  obtain ⟨U, A, hU, hA, hAm⟩ := exists_local_field LocalProjection.proof hq hΛ hr0 hϱ0 hTϱ D.sbar
  refine ⟨A, hAm, fun y a => ?_, fun y => ?_⟩
  · rw [hA]
    exact opNorm_ratioMat_sub_le hΛ hS _ _
  set k := nearest T y with hk
  set N := ⌈2 / (c.κ / 2)⌉₊ with hNdef
  set g : CoeffSpace 2 → ℝ := fun a => opNorm (D.V r y a) with hg
  set f : CoeffSpace 2 → ℝ := fun a => opNorm (D.W r y a) with hf
  set ω : CoeffSpace 2 → ℝ := fun a => localOsc T (D.phi a) y with hω
  set X : CoeffSpace 2 → ℝ := fun a => D.XAt y a with hX
  -- measurability
  have hVW := (AverageMeasurable.proof c M Λ P D hc h).1 r hr0
  have mV : ∀ j i, AEStronglyMeasurable (fun a => D.V r y a j i) P := fun j i =>
    aestronglyMeasurable_of_indicator' h.ae_mem
      ((hVW j i).1.comp ((measurable_const (a := y)).prodMk measurable_id))
  have mW : ∀ j i, AEStronglyMeasurable (fun a => D.W r y a j i) P := fun j i =>
    aestronglyMeasurable_of_indicator' h.ae_mem
      ((hVW j i).2.comp ((measurable_const (a := y)).prodMk measurable_id))
  have mA : ∀ j i, AEStronglyMeasurable (fun a => A y a j i) P := fun j i => by
    have h1 : Measurable[coeffSigma 2 (localCube T k).toSet] (fun a => A y a j i) := by
      let _ : MeasurableSpace (CoeffSpace 2) := coeffSigma 2 (localCube T k).toSet
      have h2 := (hAm k j i).comp ((measurable_const (a := y)).prodMk measurable_id)
      have e : (fun a => A y a j i) =
          ({z : Vec 2 × CoeffSpace 2 | nearest T z.1 = k}.indicator
            fun z => A z.1 z.2 j i) ∘ fun a => (y, id a) := by
        funext a
        exact (indicator_of_mem (show (y, a) ∈ {z : Vec 2 × CoeffSpace 2 | nearest T z.1 = k}
          from hk.symm) fun z : Vec 2 × CoeffSpace 2 => A z.1 z.2 j i).symm
      rw [e]
      exact h2
    exact (h1.mono (coeffSigma_le _) le_rfl).aestronglyMeasurable
  have hosc : ∀ (e : Vec 2) (E : Set (Vec 2)),
      (∃ (z : Vec 2) (ρ : ℝ), 0 < ρ ∧ E = ellipse D.q z ρ) ∨
        (∃ Q : Cube 2, 0 < Q.side ∧ E = Q.toSet) →
      AEStronglyMeasurable (fun a => oscNorm E ((D.phi a).valAt e)) P := fun e E hE =>
    aestronglyMeasurable_of_indicator' h.ae_mem
      (((AverageMeasurable.proof c M Λ P D hc h).2 D.phi (Or.inl rfl) e).2 E hE).1
  have mg : AEStronglyMeasurable g P := aestronglyMeasurable_opNorm_entries _ mV
  have mf : AEStronglyMeasurable f P := aestronglyMeasurable_opNorm_entries _ mW
  have mω : AEStronglyMeasurable ω P := by
    have h1 : ∀ i : Fin 2, AEStronglyMeasurable
        (fun a => T⁻¹ * oscNorm (localCube T k).toSet ((D.phi a).val i)) P := fun i => by
      have e : ∀ a, (D.phi a).valAt (Pi.single i 1) = (D.phi a).val i := fun a => by
        funext x
        fin_cases i <;> simp [Potential.valAt, Fin.sum_univ_two]
      have h2 := hosc (Pi.single i 1) (localCube T k).toSet
        (Or.inr ⟨_, show 0 < 3 * T by positivity, rfl⟩)
      simp only [e] at h2
      exact h2.const_mul _
    exact ((h1 0).aemeasurable.max (h1 1).aemeasurable).aestronglyMeasurable
  have mX : AEStronglyMeasurable X P :=
    (h.measurable_X.comp (measurable_translateCoeff _)).aestronglyMeasurable
  set Δ : CoeffSpace 2 → ℝ := fun a => opNorm (A y a - D.sbar - D.Dev r y a) with hΔ
  have mΔ : AEStronglyMeasurable Δ P := by
    refine aestronglyMeasurable_opNorm_entries _ fun j i => ?_
    have e : (fun a => (A y a - D.sbar - D.Dev r y a) j i) = fun a =>
        A y a j i - D.sbar j i -
          (D.W r y a j i - (D.sbar j 0 * D.V r y a 0 i + D.sbar j 1 * D.V r y a 1 i)) := by
      funext a
      simp [HomData.Dev, Matrix.mul_apply, Fin.sum_univ_two]
    rw [e]
    exact ((mA j i).sub aestronglyMeasurable_const).sub
      ((mW j i).sub (((mV 0 i).const_mul _).add ((mV 1 i).const_mul _)))
  -- the bounds of the norms
  set B := CB * Λ ^ mB with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le hCB (one_le_pow₀ hΛ)
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  set Aω := 12 * CO2 * Λ ^ (mO + 1) with hAω
  set Bω := 12 * COn * Λ ^ (mO + 1) * B with hBω
  have hAω1 : 1 ≤ Aω := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hCO2) (one_le_pow₀ hΛ)
  have hBω1 : 1 ≤ Bω := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hCOn) (one_le_pow₀ hΛ)) hB1
  have hκ61 : c.κ ≤ 61 / 100 := by linarith
  have hα0 : 0 < α := hκ.trans_le hκα
  have hα61 : α ≤ 61 / 100 := by linarith
  have hM'0 : 0 ≤ M' := zero_le_one.trans hM'
  have hrateB : HasRate D P n c.κ B := hBn Λ P D h
  have bω2 : eLpNorm ω 2 P ≤ ENNReal.ofReal (Aω * M' * ϱ ^ (-α)) :=
    eLpNorm_localOsc_le h one_le_two hCO20 hM'0 hΛ hq hα0.le hϱ0 hϱT h3T y
      (fun e z ρ hρ => (hO2 Λ P D h α M' hα0 hα61 hM' hrate e).1 z ρ hρ)
      (fun e z ρ hρ => hosc e _ (Or.inl ⟨z, ρ, hρ, rfl⟩)) mω
  have bωn : eLpNorm ω n P ≤ ENNReal.ofReal (Bω * ϱ ^ (-c.κ)) :=
    eLpNorm_localOsc_le h (le_trans one_le_two h2n) hCOn0 hB0 hΛ hq hκ.le hϱ0 hϱT h3T y
      (fun e z ρ hρ => (hOn Λ P D h c.κ B hκ hκ61 hB1 hrateB e).1 z ρ hρ)
      (fun e z ρ hρ => hosc e _ (Or.inl ⟨z, ρ, hρ, rfl⟩)) mω
  have bg2 : eLpNorm g 2 P ≤ ENNReal.ofReal (M' * r ^ (-α)) :=
    le_trans le_self_add (hrate y r hr1)
  have bf2 : eLpNorm f 2 P ≤ ENNReal.ofReal (M' * r ^ (-α)) :=
    le_trans le_add_self (hrate y r hr1)
  have bgn : eLpNorm g n P ≤ ENNReal.ofReal (B * r ^ (-c.κ)) :=
    le_trans le_self_add (hrateB y r hr1)
  have bfn : eLpNorm f n P ≤ ENNReal.ofReal (B * r ^ (-c.κ)) :=
    le_trans le_add_self (hrateB y r hr1)
  have four : ∀ F : CoeffSpace 2 → ℝ, AEStronglyMeasurable F P →
      eLpNorm F n P ≤ ENNReal.ofReal (B * r ^ (-c.κ)) → eLpNorm F 4 P ≤ ENNReal.ofReal B := by
    intro F hF hb
    refine ((eLpNorm_le_eLpNorm_of_exponent_le h4n).trans hb).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_of_le_one_right hB0 (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith))
  have bg := eLpNorm_sq_le FourthMoment.proof mg hκ hκ' hκα hα hM' hB1 hr1 bg2 bgn
  have bf := eLpNorm_sq_le FourthMoment.proof mf hκ hκ' hκα hα hM' hB1 hr1 bf2 bfn
  have bω := eLpNorm_sq_le FourthMoment.proof mω hκ hκ' hκα hα
    (one_le_mul_of_one_le_of_one_le hAω1 hM') hBω1 hϱ1 bω2 bωn
  have bX2 := eLpNorm_translate_X_le h hΛ0.le (nearest 1 y) one_le_two ENNReal.ofNat_ne_top
  have bX4 := eLpNorm_translate_X_le h hΛ0.le (nearest 1 y) (p := 4) (by norm_num)
    ENNReal.ofNat_ne_top
  -- the pointwise bound
  set L := CL * Λ ^ mL with hLdef
  have hL0 : 0 ≤ L := mul_nonneg hCL0 (pow_nonneg hΛ0.le _)
  set ρ₁ := (r / ϱ) ^ (99 / 100 : ℝ) with hρ₁
  set ρ₂ := (r / ϱ) ^ N with hρ₂
  have hrq0 : 0 ≤ r / ϱ := div_nonneg hr0.le hϱ0.le
  have hrq1 : r / ϱ ≤ 1 := (div_le_one hϱ0).2 hrϱ
  have hρ10 : 0 ≤ ρ₁ := Real.rpow_nonneg hrq0 _
  have hρ20 : 0 ≤ ρ₂ := pow_nonneg hrq0 _
  have hρ11 : ρ₁ ≤ 1 := Real.rpow_le_one hrq0 hrq1 (by norm_num)
  have hρ21 : ρ₂ ≤ 1 := pow_le_one₀ hrq0 hrq1
  have htail : L * ρ₂ ≤ 1 / (64 * Λ) := hsc.tail
  have hpt : ∀ᵐ a ∂P, Δ a ≤ 8 * Λ * (L * (ρ₁ * ω a + ρ₂ * (1 + ω a))) +
      3200 * Λ ^ 3 * (g a ^ 2 + f a ^ 2 + (4 * L * ω a) ^ 2) + 3 * Λ * (X a / r) +
        Λ * (g a * (X a / r) + f a * (X a / r)) := by
    filter_upwards [h.ae_mem] with a ha
    have hom := h.isHomSample a ha
    have hω0 : 0 ≤ ω a :=
      le_max_of_le_left (mul_nonneg (inv_nonneg.2 hT0.le) (Real.sqrt_nonneg _))
    have hX0 : 0 < X a := one_pos.trans_le (hom.one_le_X _)
    have hLω : 0 ≤ L * ω a := mul_nonneg hL0 hω0
    have hΔa : Δ a = opNorm (ratioMat D.sbar (localG D.q r ϱ (U k a) y)
        (localF a.field D.q r ϱ (U k a) y) - D.sbar - (D.W r y a - D.sbar * D.V r y a)) := by
      rw [hΔ]
      change opNorm (A y a - D.sbar - (D.W r y a - D.sbar * D.V r y a)) = _
      rw [hA]
    rw [hΔa]
    refine ratio_delta_le (ε := L * (ρ₁ * ω a + ρ₂ * (1 + ω a))) (w := 4 * L * ω a)
      (t := X a / r) hΛ hS (div_nonneg hX0.le hr0.le)
      (mul_nonneg (mul_nonneg (by norm_num) hL0) hω0)
      (mul_nonneg hL0 (add_nonneg (mul_nonneg hρ10 hω0)
        (mul_nonneg hρ20 (add_nonneg zero_le_one hω0)))) (fun hw => ?_) (fun ht => ?_)
    · have e : 1 / (32 * Λ) = 1 / (64 * Λ) + 1 / (64 * Λ) := by
        field_simp
        ring
      have h1 : L * ω a * ρ₁ ≤ L * ω a := mul_le_of_le_one_right hLω hρ11
      have h2 : L * ω a * ρ₂ ≤ L * ω a := mul_le_of_le_one_right hLω hρ21
      have e2 : L * (ρ₁ * ω a + ρ₂ * (1 + ω a)) =
          L * ω a * ρ₁ + L * ω a * ρ₂ + L * ρ₂ := by ring
      have h3 : 4 * L * ω a = 4 * (L * ω a) := by ring
      have h4 : 1 / (32 * Λ) = 2 * (1 / (64 * Λ)) := by rw [e]; ring
      rw [e2]
      linarith
    · have hXr : X a ≤ r := (div_le_one hr0).1 ht
      have hmax : max r (D.X (translateCoeff (nearest 1 y) a)) = r := max_eq_left hXr
      have hlarge : C₁ * Λ ^ m₁ * max r (D.X (translateCoeff (nearest 1 y) a)) ≤ ϱ := by
        rw [hmax]
        exact hsc.large
      obtain ⟨Ξ, hΞ, herr⟩ := hloc Λ D.sbar a (D.phi a) (D.sig a) _ _ hom y r ϱ T (U k a) hr0
        hϱ2 hlarge hT (hU k a)
      rw [hmax, div_self hr0.ne', one_pow, one_mul] at herr
      refine ⟨Ξ, ?_, herr.trans (le_of_eq ?_)⟩
      swap
      · change L * (ρ₁ * ω a + (1 + ω a) * ρ₂) = L * (ρ₁ * ω a + ρ₂ * (1 + ω a))
        ring
      refine hΞ.trans ?_
      change L * ω a ≤ 4 * L * ω a
      linarith
  -- the norm
  have h1 := eLpNorm_delta_le mΔ (fun a => opNorm_nonneg' _) mg mf mω mX
    (a1 := Aω * M' * ϱ ^ (-α)) (a2 := M' * B ^ 2 * r ^ (-α - c.κ / 2))
    (a3 := M' * B ^ 2 * r ^ (-α - c.κ / 2))
    (a4 := Aω * M' * Bω ^ 2 * ϱ ^ (-α - c.κ / 2)) (a5 := |M 2| * Λ ^ c.m)
    (a6 := |M 4| * Λ ^ c.m) (a7 := B) (a8 := B) hΛ0.le hL0 hρ10 hρ20 hr0
    (mul_nonneg (mul_nonneg (zero_le_one.trans hAω1) hM'0) (Real.rpow_nonneg hϱ0.le _))
    (mul_nonneg (mul_nonneg hM'0 (sq_nonneg _)) (Real.rpow_nonneg hr0.le _))
    (mul_nonneg (mul_nonneg hM'0 (sq_nonneg _)) (Real.rpow_nonneg hr0.le _))
    (mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hAω1) hM'0) (sq_nonneg _))
      (Real.rpow_nonneg hϱ0.le _))
    (mul_nonneg (abs_nonneg _) (pow_nonneg hΛ0.le _))
    (mul_nonneg (abs_nonneg _) (pow_nonneg hΛ0.le _)) hB0 hB0 hpt bω2 bg bf bω bX2 bX4
    (four g mg bgn) (four f mf bfn)
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  exact cmp_total_le (mL := mL) (mO := mO) (mB := mB) (cm := c.m) hΛ hCL0 hCO20 hCB0
    (abs_nonneg _) (abs_nonneg _) hM' hr0 hρ20
    (Real.rpow_le_one_of_one_le_of_nonpos hϱ1 (by linarith)) hsc.main hsc.pow hsc.four
    hsc.four' hsc.inv

end HDHC.Plane
