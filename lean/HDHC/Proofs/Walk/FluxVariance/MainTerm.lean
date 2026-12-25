module

public import HDHC.Proofs.Walk.FluxVariance.Sample
public import HDHC.Proofs.Walk.FluxVariance.Arithmetic
public import HDHC.Proofs.Walk.WalkProjection
public import HDHC.Proofs.Walk.MarkPairing

/-!
# The main term of the variance

Helpers for node (6.6): on the set of (6.5) the pairing is bounded by `WalkMark` and
`WalkProjection`. -/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.W8

theorem exists_main_bound (d : ℕ) (s : WalkConst) (b : ℝ) (prof : ℝ → ℝ → ℝ) (hd : 1 ≤ d)
    {δ' : ℝ} (hδ'0 : 0 < δ') : ∃ cM : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (p x₀ : Vec d) (t B Lp : ℝ)
      (a c : (Fin d → ℤ) → Vec d) (lo hi : Fin d → ℤ),
      IsVarianceSetting E K U b t B prof (Observation.flux a c) lo hi → 0 < Lp →
      ∀ D : Set (Contact d n), (∀ y ∈ D, ‖y.point - x₀‖ ≤ (2 * K) ^ b * t ^ 2 ∧
        |vecDot p (y.point - x₀)| ≤ (2 * K) ^ prof 1 δ' * t ^ (1 / 2 + δ') * Lp) →
      ∀ G : Sample d S → ℝ, G = (fun x => E.observe U p t (Observation.flux a c) x -
        ∫ x', E.observe U p t (Observation.flux a c) x' ∂E.law) → Measurable G → MemLp G 2 E.law →
      (∀ᵐ x ∂E.law, t⁻¹ * ∑' y : (Set.univ : Set (Contact d n)),
          E.mass x y * vecDot p (y.1.point - x₀) * E.adjoint U t (Observation.flux a c) x y =
        E.observe U p t (Observation.flux a c) x) ∧
      |∫ x, (t⁻¹ * ∑' y : D,
          E.mass x y * vecDot p (y.1.point - x₀) * E.adjoint U t (Observation.flux a c) x y) *
          G x ∂E.law| ≤
        (2 * K) ^ cM * (t ^ δ') ^ 2 * (t * B * Lp * √(U * (E.slopeEnergy p t).toReal)) := by
  set b0 : ℝ := max b 0 with hb0
  have hb00 : 0 ≤ b0 := le_max_right _ _
  have hbb0 : b ≤ b0 := le_max_left _ _
  obtain ⟨cW, hcW⟩ := WalkProjection.proof d s (b0 + 5) prof 1 (max s.k 1) hd
    (le_max_left _ _) (le_max_right _ _) δ' hδ'0
  obtain ⟨ca, _, haff⟩ := AffineEnvironment.proof d s hd
  set p1 : ℝ := prof 1 δ' with hp1
  refine ⟨3 * p1 / 2 + cW / 2 + 1, fun n S _ _ E K U hK hU hE p x₀ t B Lp a c lo hi hV hLp D hD
    G hG hGm hG2 => ?_⟩
  have := hE.isProbabilityMeasure
  have ht : 1 ≤ t := hU.trans hV.level_le
  have ht0 : 0 < t := by linarith
  have ht' : 0 ≤ t⁻¹ := inv_nonneg.2 ht0.le
  have hU0 : 0 ≤ U := by linarith
  have hB0 : 0 ≤ B := hV.pos.le
  have h2K : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  set o : Observation d := Observation.flux a c with ho
  set Bf : Finset (Fin d → ℤ) := Finset.Icc lo hi with hBf
  have hoB : o.SupportedIn ↑Bf := by
    rw [hBf, Finset.coe_Icc]
    exact hV.supported
  have hac : ∀ z ∉ Bf, a z = 0 ∧ c z = 0 := fun z hz => hoB z (by simpa using hz)
  have hM := isMeasurableEnv hE
  set F : Sample d S → ℝ := E.observe U p t o with hFd
  have hfs := ae_fluxSample (a := a) (c := c) (B := Bf) hE hd hU0 ht hac
  set TC : Sample d S → ℝ≥0∞ := E.totalCost U t o with hTC
  have hTC1 : ∫⁻ x, TC x ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ p1 * t ^ δ' * B) := by
    have h := hV.profile 1 δ' le_rfl hδ'0
    simp only [lqNorm, ENNReal.rpow_one, div_one] at h
    refine h.trans_eq ?_
    rw [lossFactor, ← ENNReal.ofReal_mul (by positivity)]
  obtain ⟨-, -, -, -, -, -, hefin, -, -⟩ := haff n S E K U hK hU hE p t ht
  set er : ℝ := (E.slopeEnergy p t).toReal with her
  have her0 : 0 ≤ er := ENNReal.toReal_nonneg
  have heq : E.slopeEnergy p t = ENNReal.ofReal er := (ENNReal.ofReal_toReal hefin.ne).symm
  set R2 : ℝ := (2 * K) ^ b * t ^ 2 with hR2
  have hDfin : D.Finite := finite_of_norm_le (x₀ := x₀) (R := R2) fun y hy => (hD y hy).1
  -- the records of the reversed walk
  obtain ⟨Ξ, _, ν, _, P, path, mz, hP, hPm, hpm, hmzm, hlaw, hmzeq, hAid⟩ :=
    exists_flux_records hE ht0 hd a c
  set path' : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) →
      List (WalkStep (Fin d → ℤ) (Contact d n)) := fun y w => (path y w).flatten with hpath'
  have hMP := MarkPairing.proof d s hd n S E K U hK hU hE p x₀ t a c (↑Bf) ht
    Bf.finite_toSet hoB Ξ ν P path' mz hPm hpm hmzm hlaw hmzeq G hGm hG2
  obtain ⟨-, huniv, hpair⟩ := hMP
  set f₀ : Contact d n → ℝ := fun y => vecDot p (y.point - x₀) with hf0
  set g : Contact d n → Sample d S → ℝ := fun y x =>
    E.mass x y * f₀ y * E.adjoint U t o x y with hg
  set FD : Sample d S → ℝ := fun x => t⁻¹ * ∑' y : D, g y x with hFD
  set Dfin : Finset (Contact d n) := hDfin.toFinset with hDfin'
  have hDc' : (↑Dfin : Set (Contact d n)) = D := hDfin.coe_toFinset
  have hsumD : ∀ φ : Contact d n → ℝ, ∑' y : D, φ y = ∑ y ∈ Dfin, φ y := fun φ => by
    rw [← hDc']
    exact Finset.tsum_subtype' Dfin φ
  have hwm : ∀ y, Measurable fun x => E.adjoint U t o x y := hM.adjoint U t o
  have hFDm : Measurable FD := by
    have h1 : FD = fun x => t⁻¹ * ∑ y ∈ Dfin, g y x :=
      funext fun x => by rw [hFD]; exact congrArg _ (hsumD fun y => g y x)
    rw [h1]
    exact measurable_const.mul (Finset.measurable_sum _ fun y _ =>
      ((hM.mass y).mul measurable_const).mul (hwm y))
  refine ⟨huniv, ?_⟩
  change |∫ x, FD x * G x ∂E.law| ≤ _
  -- the main term
  set Zf : Contact d n → Ξ × Sample d S → ℝ := fun y q =>
    E.fluxMark U t a c q.2 y (path y ((P y).recordMap q)).flatten with hZf
  set Cf : Contact d n → Ξ × Sample d S → ℝ := fun y =>
    (ν.prod E.law)[fun q => G q.2 | MeasurableSpace.comap (P y).recordMap inferInstance]
    with hCf
  have hZm : ∀ y, Measurable (Zf y) := fun y =>
    measurable_of_countable_cases (fun q => (path y ((P y).recordMap q)).flatten)
      (fun l => hPm y (hpm y l)) (fun l q => E.fluxMark U t a c q.2 y l)
      (fun l => (measurable_fluxMark hE t a c y l).comp measurable_snd)
  have hCm : ∀ y, Measurable (Cf y) := fun y =>
    (stronglyMeasurable_condExp.mono (hPm y).comap_le).measurable
  have hm0 : ∀ y, ∀ᵐ q ∂ν.prod E.law, 0 ≤ E.mass q.2 y := fun y =>
    Measure.quasiMeasurePreserving_snd.ae
      (hfs.mono fun x hx => hx.toGoodSample.mass_nonneg y)
  have h1 : ∫ x, FD x * G x ∂E.law = t⁻¹ * ∑ y ∈ Dfin,
      ∫ q, mz y ((P y).recordMap q) * f₀ y * Cf y q ∂ν.prod E.law := by
    refine (hpair D).trans (congrArg _ ?_)
    exact hsumD fun y => ∫ q, mz y ((P y).recordMap q) * f₀ y * Cf y q ∂ν.prod E.law
  have h3 := enorm_sum_pairing_le (μ := ν.prod E.law) Dfin
    (fun y q => mz y ((P y).recordMap q)) (fun y q => E.mass q.2 y) Zf Cf f₀
    (fun y => (hM.mass y).comp measurable_snd) hZm hCm hm0 hmzeq
  set F0 : ℝ := (2 * K) ^ p1 * (√t * t ^ δ') * Lp with hF0
  set L1 : ℝ := (2 * K) ^ p1 * t ^ δ' * B with hL1
  set L2 : ℝ := (2 * K) ^ cW * t ^ δ' * (U * B * t ^ 2) * er with hL2
  have hF00 : 0 ≤ F0 := by positivity
  have hL10 : 0 ≤ L1 := by positivity
  have hL20 : 0 ≤ L2 := by positivity
  have hf₀ : ∀ y ∈ Dfin, f₀ y ^ 2 ≤ F0 ^ 2 := fun y hy => by
    have h4' := (hD y (hDfin.mem_toFinset.1 hy)).2
    rw [Real.rpow_add ht0, ← Real.sqrt_eq_rpow] at h4'
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h4' 2
  have hsum1 : ∑ y ∈ Dfin, ENNReal.ofReal (f₀ y ^ 2) *
        ∫⁻ q, ENNReal.ofReal (E.mass q.2 y * Zf y q ^ 2) ∂ν.prod E.law ≤
      ENNReal.ofReal (F0 ^ 2 * (2 * t * L1)) := by
    refine (Finset.sum_le_sum fun y hy =>
      mul_le_mul' (ENNReal.ofReal_le_ofReal (hf₀ y hy)) (le_of_eq (hAid y))).trans ?_
    rw [← Finset.mul_sum, ENNReal.ofReal_mul (sq_nonneg _)]
    refine mul_le_mul' le_rfl ?_
    set Az : Contact d n → Sample d S → ℝ≥0∞ := fun y x =>
      ENNReal.ofReal (E.mass x y) * (E.transpose.walk t x).lexpect y
        (fun l => ENNReal.ofReal (E.fluxMark U t a c x y l ^ 2)) with hAz
    have hM' := isMeasurableEnv (EnvironmentTranspose.proof d n s S E K U hE).1
    have hAzm : ∀ y, AEMeasurable (Az y) E.law := fun y => by
      have h5 := (WalkMeasurable.proof (Fin d → ℤ) (Contact d n) (Sample d S)
        (fun x => E.transpose.walk t x) (hM'.rate t) hM'.mass measurable_const
        measurable_const).2.2.1 y
        (fun x l => ENNReal.ofReal (E.fluxMark U t a c x y l ^ 2))
        fun l => ((measurable_fluxMark hE t a c y l).pow_const 2).ennreal_ofReal
      exact ((hM.mass y).ennreal_ofReal.mul h5).aemeasurable
    rw [← lintegral_finsetSum' _ fun y _ => hAzm y]
    have h6 : ∫⁻ x, ∑ y ∈ Dfin, Az y x ∂E.law ≤
        ∫⁻ x, ENNReal.ofReal (2 * t) * TC x ∂E.law := by
      refine lintegral_mono_ae ?_
      filter_upwards [hfs] with x hx
      exact (ENNReal.sum_le_tsum Dfin).trans hx.second
    refine h6.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * t)]
    exact mul_le_mul' le_rfl hTC1
  have hsum2 : ∑ y ∈ Dfin, ∫⁻ q, ENNReal.ofReal (E.mass q.2 y * Cf y q ^ 2) ∂ν.prod E.law ≤
      ENNReal.ofReal L2 := by
    set lo' : Fin d → ℤ := cellBoxLo x₀ R2 with hlo'
    set hi' : Fin d → ℤ := cellBoxHi x₀ R2 with hhi'
    have hbb : (2 * K) ^ b ≤ (2 * K) ^ (b0 + 5) :=
      Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)
    have hV' : IsVarianceSetting E K U (b0 + 5) t B prof o lo hi :=
      { hV with side := fun i =>
          (hV.side i).trans (mul_le_mul_of_nonneg_right hbb ht0.le) }
    have hbox' : ∀ i, ((hi' i : ℝ) - lo' i + 1) ≤ (2 * K * t) ^ (b0 + 5) := fun i =>
      (cellBox_side x₀ R2 i).trans (box_arith hK ht hbb0 hb00)
    have hW := hcW n S E K U hK hU hE p t B o lo hi hV' E.transpose (Or.inr rfl) Ξ ν P path
      hP lo' hi' hbox'
    have h1' : ∑ y ∈ Dfin, ∫⁻ q, ENNReal.ofReal (E.mass q.2 y * Cf y q ^ 2) ∂ν.prod E.law ≤
        ∑ z ∈ Finset.Icc lo' hi', ∑ s : FacePlace d n,
          ∫⁻ q, ENNReal.ofReal (E.mass q.2 (z, s) * Cf (z, s) q ^ 2) ∂ν.prod E.law := by
      rw [← Finset.sum_product' (f := fun z s =>
        ∫⁻ q, ENNReal.ofReal (E.mass q.2 (z, s) * Cf (z, s) q ^ 2) ∂ν.prod E.law)]
      refine Finset.sum_le_sum_of_subset fun y hy => ?_
      exact Finset.mem_product.2
        ⟨mem_cellBox (hD y (hDfin.mem_toFinset.1 hy)).1, Finset.mem_univ _⟩
    simp only [hCf, hG] at h1' ⊢
    refine h1'.trans (hW.trans_eq ?_)
    rw [lossFactor, heq, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  have h7 : ‖∫ x, FD x * G x ∂E.law‖ₑ ≤ ENNReal.ofReal
      (t⁻¹ * (√(F0 ^ 2 * (2 * t * L1)) * √L2)) := by
    rw [h1, enorm_mul, Real.enorm_eq_ofReal ht', ENNReal.ofReal_mul ht',
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine mul_le_mul' le_rfl (h3.trans (mul_le_mul'
      ((ENNReal.rpow_le_rpow hsum1 (by norm_num)).trans_eq ?_)
      ((ENNReal.rpow_le_rpow hsum2 (by norm_num)).trans_eq ?_)))
    · rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    · rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hL20 (by norm_num)]
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h7
  exact h7.trans (main_arith hK ht hU0 her0 hB0 hLp.le)

end HDHC.W8
