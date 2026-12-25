module

public import HDHC.Proofs.Closing.Local
public import HDHC.Proofs.Three.InteriorProjection.Core
public import HDHC.Proofs.Three.InteriorProjection.Counts
public import HDHC.Proofs.Three.InteriorProjection.Energy
public import HDHC.Proofs.Three.InteriorProjection.Moments
public import HDHC.Proofs.Three.InteriorProjection.Numeric
public import HDHC.Proofs.Three.TestMoments
public import HDHC.Statements.Three.EllipsoidExit
public import HDHC.Statements.Three.InteriorProjection

/-!
# The projection of a unit test on the interiors of a grid

`InteriorProjection.Stmt`. `proof_of` takes `EllipsoidExit.Stmt` (node AC18a) as a hypothesis;
`proof` supplies it.

Let `G = E[F | Y] - E[F]` and `V = E[G²] = E[F G]`. By `MarkPairing` and Cauchy-Schwarz
(`Variance.lean`), `V² ≤ (2 / t) E[B] Σ_y E[m_y f₀(y)² 1 G_y²]`, where `B` is the energy of the
adjoint solution (`Energy.lean`) and `G_y` is the projection on the record of the walk from `y`.
The sum is split into near starts with paths that stay close, exits from an ellipsoid and far
starts (`Assembly.lean`). The near starts are compared with the procedures of their cells, which
are replaced by procedures on the independent interiors, to which the adaptive projection applies
(`Near.lean`); this gives a multiple of `V`. The inequality `V² ≤ a V + b` gives the bound
(`Numeric.lean`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace HDHC

open H7 W8 in
theorem InteriorProjection.proof_of (hEx : EllipsoidExit.Stmt) : InteriorProjection.Stmt := by
  intro d 𝔟 E₀ β e m₀ c E M hstd s Ce prof δ hδ
  have hd3 := hstd.three_le
  have hd : 1 ≤ d := by omega
  have hM1 := hstd.one_le_range
  obtain ⟨C₂, hC₂0, htwo⟩ := hstd.threshold.two_levels e c 0 hstd.shape.quarter_le
    hstd.shape.le_half hstd.one_le_class
  have hE0 : 0 ≤ E := (hstd.threshold.nonneg e c).trans hstd.radius
  set ε : ℝ := δ / 8 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨cB, hcB⟩ := lintegral_energy_le hstd s hε0
  obtain ⟨C4, hC40, h4⟩ := TestMoments.proof d 𝔟 E₀ β e (m₀ + d + 2) s c E M 4 hd3 hstd.compare
    hstd.threshold hstd.shape hstd.one_le_class hstd.radius hM1 (by norm_num)
  obtain ⟨C8, hC80, h8⟩ := TestMoments.proof d 𝔟 E₀ β e (m₀ + d + 2) s c E M 8 hd3 hstd.compare
    hstd.threshold hstd.shape hstd.one_le_class hstd.radius hM1 (by norm_num)
  set a0 : ℝ := d + 8 with ha0
  set x0 : ℝ := C₂ + E with hx0
  have hx00 : 0 ≤ x0 := add_nonneg hC₂0 hE0
  have ha00 : 0 ≤ a0 := by positivity
  set r0 : ℕ := max s.k 1 with hr0d
  set YN : ℝ := d * (ε + 1 + a0) with hYN
  have hYN0 : 0 ≤ YN := by positivity
  set cA : ℝ := 36 ^ d * (2 * r0 + 1) ^ d * 3 ^ d + 1 with hcA
  have hcA0 : 0 ≤ cA := by positivity
  set w0 : ℝ := 2 * ((3 * ε + YN + 4 * C8) + (ε + 1 + a0 * (d + 2) + 4 * C8)) with hw0
  have hw00 : 0 < w0 := by positivity
  set k : ℕ := ⌈ε + 4 * C4⌉₊ with hk
  set k1 : ℕ := ⌈1 + 2 * (6 * ε + YN + 4 * C4) / ε⌉₊ with hk1
  set k2 : ℕ := ⌈(3 * ε + YN + 4 * C4) / ε⌉₊ with hk2
  obtain ⟨cE, hcE0, hexit⟩ := hEx d 𝔟 E₀ β e m₀ hd3 hstd.compare hstd.threshold hstd.shape
    hstd.two_le hstd.compact s c E M ε w0 hstd.one_le_class hstd.radius hM1 hε0 hw00
  obtain ⟨cR0, hcR⟩ := (WalkRange.proof d 1 hd).1 (2 * d + 4 + k)
  set cR : ℝ := max cR0 0 with hcRd
  have hcR0 : 0 ≤ cR := le_max_right _ _
  obtain ⟨cm2, hcm20, hcm2⟩ := lqNorm_faceSum_le d s (q := (2 : ℕ)) (by norm_num)
  obtain ⟨cm1, hcm10, hcm1⟩ := lqNorm_faceSum_le d s (q := (2 * k2 + 2 : ℕ))
    (by exact_mod_cast (show 1 ≤ 2 * k2 + 2 by omega))
  set ph1 : ℝ := prof (2 * k1 + 2 : ℕ) (ε / 2) with hph1
  set LS : ℝ := (W8.latticeSum d).toReal with hLS
  have hLS0 : 0 ≤ LS := ENNReal.toReal_nonneg
  have c1 : 6 * ε + YN + 4 * C4 ≤ ε * ((k1 : ℝ) - 1) / 2 := by
    have h1 : 1 + 2 * (6 * ε + YN + 4 * C4) / ε ≤ (k1 : ℝ) := Nat.le_ceil _
    have h2 := mul_le_mul_of_nonneg_left h1 hε0.le
    have h3 : ε * (1 + 2 * (6 * ε + YN + 4 * C4) / ε) = ε + 2 * (6 * ε + YN + 4 * C4) := by
      field_simp
    linarith
  have c2 : 3 * ε + YN + 4 * C4 ≤ ε * k2 := by
    have h1 : (3 * ε + YN + 4 * C4) / ε ≤ (k2 : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hε0] at h1
    linarith
  have c3 : 3 * ε + YN + 4 * C8 ≤ w0 / 2 := by
    have : 0 ≤ ε + 1 + a0 * (d + 2) + 4 * C8 := by positivity
    rw [hw0]
    linarith
  have c4 : ε + 1 + a0 * (d + 2) + 4 * C8 ≤ w0 / 2 := by
    have : 0 ≤ 3 * ε + YN + 4 * C8 := by positivity
    rw [hw0]
    linarith
  have c5 : ε + 1 + (2 * d + 4 + k) + 4 * C4 ≤ a0 * (k + 2) := by
    have h1 : ε + 4 * C4 ≤ (k : ℝ) := Nat.le_ceil _
    have h2 : (0 : ℝ) ≤ d * k := by positivity
    have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h4 : a0 * ((k : ℝ) + 2) = d * k + 2 * d + 8 * k + 16 := by
      rw [ha0]
      ring
    linarith
  obtain ⟨C, hC0, harith⟩ := variance_arith d (δ := δ) hε0 (le_of_eq (by rw [hε]; ring)) Ce cB
    x0 a0 C4 C8 cE w0 cm2 cm1 ph1 cR LS cA YN k k1 k2 hx00 hcR0 hLS0 hcA0 hYN0 c1 c2 c3 c4 c5
  refine ⟨C, hC0, fun n S _ _ V K F m κ₀ t side χ b hset => ?_⟩
  intro r T W l H hl hlT hH hhit x₀ p hslope ph
  -- the setting
  have hK := hset.one_lt
  have hK1 : 1 ≤ K := hK.le
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K : (0 : ℝ) < 2 * K := by linarith
  have hn := hset.mesh
  have hF := hset.level.level
  have hV := hset.level.cellEnv
  have hEnv := hset.level.environment
  have hW : W.IsEnvironment s K F.U := LongRecord.isEnvironment_sideEnv hEnv side
  have hG : W.transpose.IsEnvironment s K F.U :=
    (EnvironmentTranspose.proof d n s S W K F.U hW).1
  have hlaw : W.law = V.law := by
    change (F.sideEnv V m κ₀ side).law = V.law
    cases side <;> rfl
  have hGlaw : W.transpose.law = V.law := hlaw
  have hmass : W.mass = m := by
    change (F.sideEnv V m κ₀ side).mass = m
    cases side <;> rfl
  have hGside : W.transpose = F.sideEnv V m κ₀ (!side) := by
    change (F.sideEnv V m κ₀ side).transpose = F.sideEnv V m κ₀ (!side)
    cases side <;> rfl
  have : IsProbabilityMeasure V.law := hlaw ▸ hW.isProbabilityMeasure
  have hU : 1 ≤ F.U := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2KUT : 2 * K * F.U ≤ T := by
    have h2 : (1 : ℝ) ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K1 hU
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le h2 hM1)
  have h2KT : 2 * K ≤ T := (le_mul_of_one_le_right h2K.le hU).trans h2KUT
  have hUT : F.U ≤ T := (le_mul_of_one_le_left hU0.le h2K1).trans h2KUT
  have hT1 : 1 ≤ T := h2K1.trans h2KT
  have hT0 : 0 < T := by linarith
  have hr1 : 1 ≤ r := (LongRecord.one_le_visitVolume hd hstd.threshold hstd.shape
    hstd.one_le_class hstd.radius hn hK hV hF hset.le_time).1
  have hr0 : 0 < r := by linarith
  have hUr : F.U * r ^ 2 ≤ t := hset.le_time
  have htU : F.U ≤ t :=
    (le_mul_of_one_le_right hU0.le (one_le_pow₀ hr1)).trans hUr
  have ht1 : 1 ≤ t := hU.trans htU
  have ht0 : 0 < t := by linarith
  have htT : t ≤ T := hset.time_le
  set rt : ℝ := √(t / F.U) with hrt
  have hrt2 : rt ^ 2 = t / F.U := Real.sq_sqrt (by positivity)
  have hrrt : r ≤ rt := by
    rw [hrt]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hU0, mul_comm]
    exact hUr
  have hrt0 : 0 < rt := hr0.trans_le hrrt
  have hrtT : rt ≤ T := by
    rw [hrt, Real.sqrt_le_left hT0.le]
    refine (div_le_self ht0.le hU).trans (htT.trans ?_)
    exact le_self_pow₀ hT1 two_ne_zero
  have hrad : HasRadiusGE (r • F.A) (10 * d) := by
    obtain ⟨-, h, -⟩ := hstd.threshold.one_level β e c E hstd.shape hstd.one_le_class
      hstd.radius n S V K hn hK hV F hF
    intro w
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2)
      (vecNormSq_nonneg w)) (h w)
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hU (by linarith [hstd.shape.half_lt]))
  have hframe : Frame F.A r rt :=
    ⟨K11.posDef_A hF, K11.transpose_A F, hr1, hrrt, hrad⟩
  have hdetr := hframe.det_pos
  have hdetA : 0 < F.A.det := hframe.posDef.det_pos
  set VS : ℝ := r ^ d * F.A.det with hVS
  have hVS0 : 0 < VS := mul_pos (pow_pos hr0 _) hdetA
  set eS : ℝ := F.slopeSq p with heS
  have heS' : vecNormSq (F.A *ᵥ p) = F.U * eS := by
    rw [heS, Level.slopeSq, mul_div_cancel₀ _ hU0.ne']
  have heS0 : 0 ≤ eS := div_nonneg (vecNormSq_nonneg _) hU0.le
  have hpN : vecNormSq p ≤ T * eS := by
    have h1 := hrad p
    have h2 : vecNormSq ((r • F.A) *ᵥ p) = r ^ 2 * (F.U * eS) := by
      rw [← heS', smul_mulVec]
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : (1 : ℝ) ≤ (10 * d) ^ 2 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      exact one_le_pow₀ (by linarith)
    have h4' : r ^ 2 * (F.U * eS) ≤ T * eS := by
      rw [← mul_assoc, mul_comm (r ^ 2)]
      exact mul_le_mul_of_nonneg_right (hUr.trans htT) heS0
    exact (le_mul_of_one_le_left (vecNormSq_nonneg p) h3).trans (h1.trans (h2 ▸ h4'))
  set σ0 : ℝ := eS / VS with hσ0d
  have hσ0 : 0 ≤ σ0 := div_nonneg heS0 hVS0.le
  have heσ : eS = σ0 * VS := (div_mul_cancel₀ _ hVS0.ne').symm
  set τ : ℝ := T ^ ε with hτd
  have hτ : 1 ≤ τ := Real.one_le_rpow hT1 hε0.le
  have hτ0 : 0 < τ := by linarith
  set Rb : ℝ := 4 * (2 * K) ^ x0 * T ^ a0 with hRbd
  have hP1 : 1 ≤ (2 * K) ^ x0 := Real.one_le_rpow h2K1 hx00
  have hTa1 : 1 ≤ T ^ a0 := Real.one_le_rpow hT1 ha00
  have hR4 : 4 ≤ Rb := by
    rw [hRbd, mul_assoc]
    exact le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hP1 hTa1)
  have hop : 2 * opNorm (r • F.A) ≤ Rb := by
    obtain ⟨-, -, -, -, -, h⟩ := htwo β E hstd.shape hstd.radius n S V K hn hK hV F F hF rfl
    have h1 : F.U ^ (β + 1 / 2) ≤ T ^ a0 := by
      have h2 : β + 1 / 2 ≤ a0 := by
        have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith [hstd.shape.le_four]
      exact (Real.rpow_le_rpow_of_exponent_le hU h2).trans
        (Real.rpow_le_rpow hU0.le hUT ha00)
    have h4' : opNorm (r • F.A) ≤ (2 * K) ^ x0 * T ^ a0 :=
      h.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [hRbd, mul_assoc]
    have h5 : 0 ≤ (2 * K) ^ x0 * T ^ a0 := by positivity
    linarith
  set z₀ : Fin d → ℤ := fun i => ⌊x₀ i⌋ with hz₀d
  have hz₀ : ∀ i, |(z₀ i : ℝ) - x₀ i| ≤ Rb / 2 := by
    intro i
    have h1 := Int.floor_le (x₀ i)
    have h2 := Int.lt_floor_add_one (x₀ i)
    rw [hz₀d, abs_le]
    constructor <;> linarith
  -- the good samples
  have hgood : ∀ᵐ x ∂V.law, W8.GoodSample W s F.U x := hlaw ▸ W8.ae_goodSample hW
  have hadm : ∀ᵐ x ∂W.transpose.law, (W.transpose.walk t x).IsAdmissible :=
    LongRecord.ae_isAdmissible hd hG ht0
  have hm : ∀ᵐ x ∂W.transpose.law, ∀ y, contactArea d n ≤ W.transpose.mass x y := by
    rw [hGlaw]
    exact hgood.mono fun x hx y => hx.mass.area_le y
  have hm0 : ∀ᵐ x ∂W.transpose.law, ∀ y, 0 ≤ W.transpose.mass x y := by
    rw [hGlaw]
    exact hgood.mono fun x hx y => hx.mass_nonneg y
  have hrange : ∀ᵐ x ∂W.transpose.law, ∀ y, (W.transpose.walk t x).lexpect y (fun l' =>
      ENNReal.ofReal (W8.rangeSize y l' ^ (2 * d + 4 + k))) ≤
        ENNReal.ofReal (cR * t ^ (2 * d + 4 + k)) := by
    rw [hGlaw]
    refine hgood.mono fun x hx y => ?_
    have h := hcR n s.k F.U W.rateBound (max s.c 1) (max s.c 1)
      (fun z => (W.field x z).transpose) (W.weights x) (W.mass x) hx.transposed
      hx.transposedMass t ht1 y
    rw [WalkW7.lexpectLifetimes_one] at h
    exact h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  -- the observation and its moments
  set Fo : Sample d S → ℝ := W.observe F.U p t (F.unitTest r χ x₀ b) with hFo
  have hFom : Measurable Fo := by
    set B := cellsIn x₀ (r • F.A) with hB
    set N : ℕ := B.sup latticeSize with hN
    refine LongRecord.measurable_observe hW F.U p t _ (fun _ => -(N : ℤ)) (fun _ => N) ?_
    intro z hz
    refine unitTest_supportedIn F hset.kernel hdetr.ne' x₀ b z fun hzB => hz ?_
    have h1 : latticeSize z ≤ N := Finset.le_sup (f := latticeSize) hzB
    have h2 : ∀ i, (z i).natAbs ≤ N := fun i =>
      (Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)).trans h1
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := h2 i
      change -(N : ℤ) ≤ z i
      omega
    · have := h2 i
      change z i ≤ (N : ℤ)
      omega
  have hrT : r ≤ T :=
    (le_self_pow₀ hr1 two_ne_zero).trans
      (((le_mul_of_one_le_left (sq_nonneg r) hU).trans hUr).trans htT)
  have htest : F.IsTest side (m₀ + d + 2) r T t (F.unitTest r χ x₀ b) VS⁻¹ :=
    .unit r χ x₀ b le_rfl hrT hset.kernel hset.form_le
  set e1 : ℝ := (2 * K) ^ Ce * σ0 with he1
  have he10 : 0 ≤ e1 := mul_nonneg (Real.rpow_nonneg h2K.le _) hσ0
  have hmom : ∀ q Cq : ℝ, 0 ≤ Cq → 0 < q →
      lqNorm q (fun x => ENNReal.ofReal |Fo x|) V.law ≤
        ENNReal.ofReal ((2 * K * T) ^ Cq) *
          (W.slopeEnergy p t * ENNReal.ofReal VS⁻¹) ^ (1 / 2 : ℝ) →
      eLpNorm Fo (ENNReal.ofReal q) V.law ≤
        ENNReal.ofReal (T ^ (2 * Cq) * √e1) := fun q Cq hCq hq h =>
    eLpNorm_le_of_test hFom.aestronglyMeasurable h2K.le h2KT hCq hq
      (mul_nonneg (Real.rpow_nonneg h2K.le _) heS0) he10
      (by rw [he1, hσ0d]; ring) hslope h
  have hF4 : eLpNorm Fo (4 : ℕ) V.law ≤ ENNReal.ofReal (T ^ (2 * C4) * √e1) := by
    have h := hmom 4 C4 hC40 (by norm_num)
      (h4 n S V K hn hK F m κ₀ hset.level t hUr htT side _ _ htest p)
    rwa [show ENNReal.ofReal 4 = ((4 : ℕ) : ℝ≥0∞) by norm_num] at h
  have hF8 : eLpNorm Fo (8 : ℕ) V.law ≤ ENNReal.ofReal (T ^ (2 * C8) * √e1) := by
    have h := hmom 8 C8 hC80 (by norm_num)
      (h8 n S V K hn hK F m κ₀ hset.level t hUr htT side _ _ htest p)
    rwa [show ENNReal.ofReal 8 = ((8 : ℕ) : ℝ≥0∞) by norm_num] at h
  have hF2 : MemLp Fo 2 V.law := by
    have h : eLpNorm Fo 2 V.law ≤ eLpNorm Fo (4 : ℕ) V.law :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    exact (h.trans hF4).trans_lt ENNReal.ofReal_lt_top
  -- the projection
  have hY : Measurable (gridData (d := d) (S := S) l ph) :=
    measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun i => measurable_pi_apply (i : Fin d → ℤ)
  have hm𝒴 := hY.comap_le
  set G : Sample d S → ℝ := cenProj (MeasurableSpace.comap (gridData l ph) inferInstance) V.law Fo
    with hGd
  have hGm𝒴 : Measurable[MeasurableSpace.comap (gridData l ph) inferInstance] G :=
    stronglyMeasurable_cenProj.measurable
  have hGm : Measurable G := hGm𝒴.mono hm𝒴 le_rfl
  have hGq : ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, eLpNorm Fo q V.law ≤ ENNReal.ofReal N →
      eLpNorm G q V.law ≤ ENNReal.ofReal (2 * N) := by
    intro q hq N h
    rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = 2 by norm_num]
    exact eLpNorm_cenProj_le hFom.aestronglyMeasurable (by exact_mod_cast hq) h
  set N4 : ℝ := 2 * (T ^ (2 * C4) * √e1) with hN4
  set N8 : ℝ := 2 * (T ^ (2 * C8) * √e1) with hN8
  have hN40 : 0 ≤ N4 := by
    have := Real.rpow_nonneg hT0.le (2 * C4)
    positivity
  have hN80 : 0 ≤ N8 := by
    have := Real.rpow_nonneg hT0.le (2 * C8)
    positivity
  have hG4n := hGq 4 (by norm_num) _ hF4
  have hG8n := hGq 8 (by norm_num) _ hF8
  have hG2 : MemLp G 2 V.law := by
    have h : eLpNorm G 2 V.law ≤ eLpNorm G (4 : ℕ) V.law :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    exact (h.trans hG4n).trans_lt ENNReal.ofReal_lt_top
  have hGi : Integrable G V.law := hG2.integrable one_le_two
  have hG4i : Integrable (fun x => G x ^ 4) V.law := by
    have h : MemLp G (4 : ℕ) V.law := hG4n.trans_lt ENNReal.ofReal_lt_top
    have h' := h.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
    exact h'.congr (Filter.Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs]
      exact (show Even 4 by decide).pow_abs _)
  set X : ℝ := ∫ x, G x ^ 2 ∂V.law with hXd
  have hX0 : 0 ≤ X := integral_nonneg fun x => sq_nonneg _
  have hFG : ∫ x, Fo x * G x ∂V.law = X := integral_mul_cenProj hm𝒴 hF2 hG2
  refine le_of_eq_of_le (evariance_condExp_eq hm𝒴 hG2) ?_
  rw [← hGd, ← hXd]
  have hfin : X ≤ (2 * K) ^ C * T ^ δ * (σ0 * H) := by
    have hH0 : 0 < H := by linarith
    obtain ⟨hNsub, hNcard, hAcard, hQcard, hμb⟩ := cells_counts (ε := ε) (w := 2 * K)
      (x0 := x0) (a0 := a0) (T := T) hframe hT1 hε0 hrtT h2K1 hx00 ha00 hop x₀ l r0 ph
    set N := cellsIn x₀ ((4 * τ * rt) • F.A) with hNd
    set Dc := cellsIn x₀ ((6 * τ * rt) • F.A) with hDc
    set Qb := Finset.Icc (cellBoxLo x₀ Rb) (cellBoxHi x₀ Rb) with hQb
    set Ab := nearBoxes l ph (Dc.biUnion fun z => latticeBox r0 z) with hAb
    set μ : ℝ := (Nat.clog 2 Ab.card : ℝ) + 2 with hμ
    -- the moments of the projection
    set P4 : ℝ := 4 * (2 * K) ^ Ce * T ^ (4 * C4) with hP4
    set P8 : ℝ := 4 * (2 * K) ^ Ce * T ^ (4 * C8) with hP8
    have hP40 : 0 ≤ P4 := by
      have := Real.rpow_nonneg h2K.le Ce
      have := Real.rpow_nonneg hT0.le (4 * C4)
      positivity
    have hP80 : 0 ≤ P8 := by
      have := Real.rpow_nonneg h2K.le Ce
      have := Real.rpow_nonneg hT0.le (4 * C8)
      positivity
    have hsqN : ∀ Cq : ℝ, (2 * (T ^ (2 * Cq) * √e1)) ^ 2 =
        σ0 * (4 * (2 * K) ^ Ce * T ^ (4 * Cq)) := by
      intro Cq
      have h1 : (T ^ (2 * Cq)) ^ 2 = T ^ (4 * Cq) := by
        rw [← Real.rpow_mul_natCast hT0.le]
        congr 1
        push_cast
        ring
      rw [mul_pow, mul_pow, h1, Real.sq_sqrt he10, he1]
      ring
    have hI4 : (∫⁻ x, ENNReal.ofReal (G x ^ 4) ∂V.law) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (σ0 * P4) := by
      have h1 := lintegral_pow_le hGm.aestronglyMeasurable (q := 4) (by norm_num) (by decide)
        hN40 hG4n
      refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hN40 _) (by norm_num), ← Real.sqrt_eq_rpow,
        show N4 ^ 4 = (N4 ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _), hN4, hsqN]
    have hI8 : (∫⁻ x, ENNReal.ofReal (G x ^ 8) ∂V.law) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ((σ0 * P8) ^ 2) := by
      have h1 := lintegral_pow_le hGm.aestronglyMeasurable (q := 8) (by norm_num) (by decide)
        hN80 hG8n
      refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hN80 _) (by norm_num), ← Real.sqrt_eq_rpow,
        show N8 ^ 8 = ((N8 ^ 2) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _), hN8, hsqN]
    -- the exits and the moments of the masses
    set h0 : ℝ := (2 * K) ^ cE * T ^ (-w0) with hh0d
    set M2 : ℝ := (2 * K) ^ cm2 with hM2d
    set Mm : ℝ := (2 * K) ^ cm1 with hMmd
    set Mh : ℝ := (2 * K) ^ ph1 * T ^ (ε / 2) * H with hMhd
    have hh00 : 0 ≤ h0 := mul_nonneg (Real.rpow_nonneg h2K.le _) (Real.rpow_nonneg hT0.le _)
    have hM20 : 0 ≤ M2 := Real.rpow_nonneg h2K.le _
    have hMm0 : 0 ≤ Mm := Real.rpow_nonneg h2K.le _
    have hMh0 : 0 ≤ Mh := mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K.le _)
      (Real.rpow_nonneg hT0.le _)) hH0.le
    have hex : ∑ q : FacePlace d n, ∫⁻ x, ENNReal.ofReal (W.mass x (0, q)) *
        (W.transpose.walk t x).prob (0, q) (exitSet ((τ * rt) • F.A) (0, q))
          ∂W.law ≤ ENNReal.ofReal h0 := by
      have h2 := hexit n S V K hn hK F m κ₀ hset.level t hUr htT (!side)
      rw [← hGside, ← hmass, ← hlaw] at h2
      exact h2
    have hhit' : ∀ j : Fin d → ℤ, lqNorm (2 * k1 + 2 : ℕ) (fun x => W.transpose.hitMass t
        (latticeNbhd (s.k + 2) (Set.Icc (fun i => l * j i + ph i)
          fun i => l * j i + ph i + l - 1)) x) W.law ≤ ENNReal.ofReal Mh := by
      intro j
      have h := hhit (fun i => l * j i + ph i) (2 * k1 + 2 : ℕ) (ε / 2)
        (by exact_mod_cast (show 1 ≤ 2 * k1 + 2 by omega)) (by positivity)
      refine h.trans (le_of_eq ?_)
      rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K.le _)
        (Real.rpow_nonneg hT0.le _))]
    -- the inequality for the variance
    set βE : ℝ := (2 * K) ^ cB * T ^ ε with hβE
    have hβ0 : 0 ≤ βE := mul_nonneg (Real.rpow_nonneg h2K.le _) (Real.rpow_nonneg hT0.le _)
    have hen := hcB n S V K F m κ₀ t side χ b hset x₀
    have hreal := sq_le_of_bounds (W := W) (s := s) (K := K) (U := F.U) (t := t) hd hK1 hU ht1
      hW hG
      (av := fun z => ((r ^ d * F.A.det)⁻¹ * χ ((r • F.A)⁻¹ *ᵥ (x₀ - intVec z))) • b.1)
      (cv := fun z => ((r ^ d * F.A.det)⁻¹ * χ ((r • F.A)⁻¹ *ᵥ (x₀ - intVec z))) • b.2)
      hframe hτ (by linarith : (2 : ℝ) ≤ Rb) hop p x₀
      (fun z hz => unitTest_supportedIn F hset.kernel hdetr.ne' x₀ b z (by simpa using hz))
      hz₀ k k1 k2 hl ph (G := G) hGm𝒴 hGm (hlaw.symm ▸ hG2) (hlaw.symm ▸ hG4i)
      (by rw [hlaw]; exact integral_cenProj hm𝒴)
      (by rw [hlaw]; exact hFG)
      (BE := βE / VS) (I4 := σ0 * P4) (g8 := σ0 * P8) (Mh := Mh) (Mm := Mm) (M2 := M2)
      (h0 := h0) (cR := cR) (div_nonneg hβ0 hVS0.le) (mul_nonneg hσ0 hP40)
      (mul_nonneg hσ0 hP80) hMh0 hMm0 hM20 hh00 hcR0 (hlaw.symm ▸ hen) (hlaw.symm ▸ hgood)
      (hlaw ▸ hadm) (hlaw ▸ hrange) (hlaw.symm ▸ hI4) (hlaw.symm ▸ hI8) hex
      (fun z => hlaw ▸ hcm2 n S W.transpose K F.U hK1 hG z) hhit'
      (fun z => hlaw ▸ hcm1 n S W.transpose K F.U hK1 hG z)
      (Rl := τ * H) (R' := τ) (mul_pos hτ0 hH0) hτ0 hNsub
    rw [hlaw, ← hXd] at hreal
    have hrtA : rt ^ 2 * vecNormSq (F.A *ᵥ p) = t * eS := by
      rw [hrt2, heS']
      field_simp
    have hc1e : 9 * τ ^ 2 * rt ^ 2 * vecNormSq (F.A *ᵥ p) = 9 * τ ^ 2 * t * eS := by
      rw [mul_assoc (9 * τ ^ 2), hrtA, ← mul_assoc]
    refine harith (2 * K) T t σ0 H VS eS (vecNormSq p) βE μ N.card Ab.card Qb.card h0 M2 Mm X
      (by linarith) hT1 ht1 htT hσ0 hH hVS0 heσ (vecNormSq_nonneg p) hpN hβ0 le_rfl
      (by positivity) hμb (Nat.cast_nonneg _) hNcard (Nat.cast_nonneg _) hAcard
      (Nat.cast_nonneg _) hQcard hh00 le_rfl hM20 le_rfl hMm0 le_rfl hX0 (hreal.trans_eq ?_)
    rw [hc1e, ← hNd, ← hDc, ← hQb, ← hAb, ← hμ, ← hLS]
    ring
  refine le_trans (ENNReal.ofReal_le_ofReal hfin) (le_of_eq ?_)
  have h1 : σ0 * H = eS * (H / (r ^ d * F.A.det)) := by
    rw [hσ0d, hVS]
    ring
  rw [lossFactor, h1, ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K.le _)
    (Real.rpow_nonneg hT0.le _))]

theorem InteriorProjection.proof : InteriorProjection.Stmt :=
  InteriorProjection.proof_of EllipsoidExit.proof

end HDHC
