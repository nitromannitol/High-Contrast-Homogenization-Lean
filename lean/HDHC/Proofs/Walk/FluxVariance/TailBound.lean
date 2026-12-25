module

public import HDHC.Proofs.Walk.FluxVariance.Far
public import HDHC.Proofs.Walk.FluxVariance.Arithmetic

/-!
# The starts outside the set of (6.5)

Helpers for node (6.6): the second moment of the sum over the starts outside the set of (6.5). -/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.W8

theorem exists_tail_bound (d : ℕ) (s : WalkConst) (b : ℝ) (prof : ℝ → ℝ → ℝ) (hd : 1 ≤ d)
    {δ' : ℝ} (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1 / 8) : ∃ cT : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (p x₀ : Vec d) (t B Lp : ℝ)
      (a c : (Fin d → ℤ) → Vec d) (lo hi : Fin d → ℤ),
      IsVarianceSetting E K U b t B prof (Observation.flux a c) lo hi →
      (∀ i, (lo i : ℝ) - 1 / 2 ≤ x₀ i ∧ x₀ i ≤ hi i + 1 / 2) → (∀ i, lo i ≤ hi i) →
      0 < Lp → (2 * K) ^ (-b) * √(vecNormSq p) / √U ≤ Lp →
      (∀ i, 2 * ((hi i : ℝ) - lo i + 1) ≤ (2 * K) ^ b * t ^ 3) →
      ∀ D : Set (Contact d n), (∀ y ∈ D, ‖y.point - x₀‖ ≤ (2 * K) ^ b * t ^ 2) →
      (∀ N' : ℝ, 1 ≤ N' →
        ∑' y : {y : Contact d n // y ∉ D ∧ ‖y.point - x₀‖ ≤ (2 * K) ^ b * t ^ 3},
          ∫⁻ x, ENNReal.ofReal
            (t⁻¹ * E.mass x y * E.adjoint U t (Observation.flux a c) x y ^ 2) ∂E.law ≤
        ENNReal.ofReal ((2 * K) ^ prof N' δ' * t ^ (-N') * B)) →
      ∫⁻ x, tailSum E U t (Observation.flux a c) p x₀ Dᶜ x ^ 2 ∂E.law ≤
        ENNReal.ofReal ((2 * K) ^ cT * (t * B * Lp * √(U * (E.slopeEnergy p t).toReal))) := by
  obtain ⟨cR, hcR⟩ := (WalkRange.proof d 1 hd).1 (3 * d + 3)
  obtain ⟨c4, hc40, h4⟩ := lintegral_box_mass_four d s
  obtain ⟨c2, hc20, h2⟩ := lintegral_weighted_mass_sq d s
  obtain ⟨ca, _, haff⟩ := AffineEnvironment.proof d s hd
  set b0 : ℝ := max b 0 with hb0
  have hb00 : 0 ≤ b0 := le_max_right _ _
  have hbb0 : b ≤ b0 := le_max_left _ _
  set N' : ℝ := 6 * (d : ℝ) + 12 with hN'
  have hN'1 : 1 ≤ N' := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  set p2 : ℝ := prof 2 δ' with hp2
  set pN : ℝ := prof N' δ' with hpN
  set cR' : ℝ := max cR 0 with hcR'
  set Ld : ℝ := (latticeSum d).toReal with hLd
  set M0 : ℝ := 2 * (d : ℝ) * cR' * 2 ^ (3 * d + 3) * 3 ^ (2 * d) * Ld with hM0
  have hcR'0 : 0 ≤ cR' := le_max_right _ _
  have hLd0 : 0 ≤ Ld := ENNReal.toReal_nonneg
  set e1 : ℝ := d + 2 * b + (b0 + 3) * d + c4 + (pN + p2) / 2 with he1
  set e2 : ℝ := M0 - b * (d + 1) + p2 + c2 / 2 with he2
  refine ⟨max e1 e2 + 2 + (ca / 2 + b), fun n S _ _ E K U hK hU hE p x₀ t B Lp a c lo hi hV hx0
    hbox hLp hlow hside D hD hDsmall => ?_⟩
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
  have hside1 : ∀ i, (1 : ℝ) ≤ (hi i : ℝ) - lo i + 1 := fun i => by
    have : (lo i : ℝ) ≤ hi i := by exact_mod_cast hbox i
    linarith
  set r0 : ℝ := (2 * K) ^ b * t ^ 3 with hr0
  have hr02 : 2 ≤ r0 := by
    have i : Fin d := ⟨0, hd⟩
    linarith [hside i, hside1 i]
  have hr00 : 0 < r0 := by linarith
  have hnear : ∀ z ∈ Bf, ∀ i, |(z i : ℝ) - x₀ i| ≤ r0 / 2 := by
    intro z hz i
    rw [hBf, Finset.mem_Icc] at hz
    have h1 : (lo i : ℝ) ≤ z i := by exact_mod_cast hz.1 i
    have h3 : (z i : ℝ) ≤ hi i := by exact_mod_cast hz.2 i
    rw [abs_le]
    constructor <;> linarith [hside i, hside1 i, (hx0 i).1, (hx0 i).2]
  have hloBf : lo ∈ Bf := by
    rw [hBf, Finset.mem_Icc]
    exact ⟨le_rfl, hbox⟩
  set Dn : Set (Contact d n) := {y | y ∉ D ∧ ‖y.point - x₀‖ ≤ r0} with hDn
  set Df : Set (Contact d n) := {y | r0 < ‖y.point - x₀‖} with hDf
  have hDc : Dᶜ ⊆ Dn ∪ Df := fun y hy => by
    rcases le_or_gt ‖y.point - x₀‖ r0 with h | h
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr h
  have hfs := ae_fluxSample (a := a) (c := c) (B := Bf) hE hd hU0 ht hac
  set TC : Sample d S → ℝ≥0∞ := E.totalCost U t o with hTC
  have hTCm : Measurable TC := hM.totalCost U t o
  set β : ℝ := (2 * K) ^ p2 * t ^ δ' * B with hβd
  have hβ0 : 0 ≤ β := by positivity
  have hTC2 : ∫⁻ x, TC x ^ 2 ∂E.law ≤ ENNReal.ofReal (β ^ 2) := by
    have h := hV.profile 2 δ' one_le_two hδ'0
    rw [lqNorm] at h
    have h' := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul] at h'
    norm_num only at h'
    rw [ENNReal.rpow_one] at h'
    simp only [ENNReal.rpow_ofNat] at h'
    refine h'.trans_eq ?_
    rw [lossFactor, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_pow (by positivity)]
  obtain ⟨-, -, -, -, -, -, hefin, hp2e, -⟩ := haff n S E K U hK hU hE p t ht
  set er : ℝ := (E.slopeEnergy p t).toReal with her
  have her0 : 0 ≤ er := ENNReal.toReal_nonneg
  have heq : E.slopeEnergy p t = ENNReal.ofReal er := (ENNReal.ofReal_toReal hefin.ne).symm
  have hpn0 := vecNormSq_nonneg p
  have hpe : vecNormSq p ≤ (2 * K) ^ ca * U * er := by
    rw [heq, ← ENNReal.ofReal_mul (by positivity)] at hp2e
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hp2e
  -- the near starts
  set A : Finset (Fin d → ℤ) := Finset.Icc (cellBoxLo x₀ r0) (cellBoxHi x₀ r0) with hA
  set γ : ℝ := (A.card : ℝ) * (2 * K) ^ c4 with hγd
  set α : ℝ := (2 * K) ^ pN * t ^ (-N') * B with hαd
  have hγ0 : 0 ≤ γ := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg h2K.le _)
  have hα0 : 0 ≤ α := by positivity
  have hnearI : ∫⁻ x, tailSum E U t o p x₀ Dn x ^ 2 ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ e1 * (vecNormSq p * B)) := by
    refine (lintegral_near_sq_le (α := α) (β := β) (γ := γ) hE ht0 o p x₀ (fun y hy => hy.2)
      hα0 hβ0 hγ0 (hDsmall N' hN'1) hTC2 (h4 n S E K U hK hE A) ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · filter_upwards [hfs] with x hx
      exact ⟨hx.toGoodSample.mass_nonneg, hx.norm⟩
    · exact near_arith hK ht hbb0 hb00 hδ'1 hr0 (Nat.cast_nonneg _)
        (card_cellBox x₀ hr00.le) hpn0 hB0
  -- the far starts
  set Sm : Sample d S → ℝ≥0∞ := fun x =>
    ∑' z, cellWeight lo z * ENNReal.ofReal (faceSum z (E.mass x)) with hSm
  have hSmm : Measurable Sm := Measurable.tsum fun z =>
    measurable_const.mul (measurable_ofReal_faceSum_mass hE z)
  set σ : ℝ := Ld * (2 * K) ^ (c2 / 2) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hSm2 : ∫⁻ x, Sm x ^ 2 ∂E.law ≤ ENNReal.ofReal (σ ^ 2) := by
    refine (h2 n S E K U hK hE (cellWeight lo)).trans ?_
    have h1 : ∑' z, cellWeight (d := d) lo z ≤ ENNReal.ofReal Ld := by
      rw [hLd, ENNReal.ofReal_toReal (latticeSum_ne_top d)]
      exact tsum_cellWeight_le lo
    refine (mul_le_mul' (pow_le_pow_left' h1 2) le_rfl).trans_eq ?_
    rw [← ENNReal.ofReal_pow hLd0, ← ENNReal.ofReal_mul (sq_nonneg _), hσ, mul_pow,
      ← Real.rpow_mul_natCast h2K.le]
    congr 3
    push_cast
    ring
  have hTS : ∫⁻ x, TC x * Sm x ∂E.law ≤ ENNReal.ofReal (β * σ) := by
    have h1 := lintegral_mul_sq_le (μ := E.law) hTCm.aemeasurable hSmm.aemeasurable
    have h3 := h1.trans (mul_le_mul' hTC2 hSm2)
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow,
      ENNReal.ofReal_pow (mul_nonneg hβ0 hσ0)] at h3
    exact (ENNReal.pow_le_pow_left_iff (by norm_num)).1 h3
  have hfarI : ∫⁻ x, tailSum E U t o p x₀ Df x ^ 2 ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ e2 * (vecNormSq p * B)) := by
    set C2 : ℝ := t⁻¹ * (2 * vecNormSq p * (d : ℝ) * cR' * 2 ^ (3 * d + 3) *
      t ^ (3 * d + 3) * (r0 ^ (d + 1))⁻¹ * 3 ^ (2 * d)) with hC2
    have hC20 : 0 ≤ C2 := by positivity
    have h1 : ∀ᵐ x ∂E.law, tailSum E U t o p x₀ Df x ^ 2 ≤
        ENNReal.ofReal C2 * (TC x * Sm x) := by
      filter_upwards [hfs] with x hx
      refine sq_tailSum_far_le hd ht hx p x₀ hr02 hcR'0 (fun y hy => hy) hnear
        (hnear lo hloBf) fun y => ?_
      have h := hcR n s.k U E.rateBound (max s.c 1) (max s.c 1)
        (fun z => (E.field x z).transpose) (E.weights x) (E.mass x) hx.transposed
        hx.transposedMass t ht y
      rw [WalkW7.lexpectLifetimes_one] at h
      exact h.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    refine (lintegral_mono_ae h1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl hTS).trans ?_
    rw [← ENNReal.ofReal_mul hC20]
    exact ENNReal.ofReal_le_ofReal
      (far_arith hK ht hδ'1 hr0 hcR'0 hLd0 hM0 hpn0 hB0)
  -- the sum
  have h1 : ∀ x, tailSum E U t o p x₀ Dᶜ x ^ 2 ≤ 2 * (tailSum E U t o p x₀ Dn x ^ 2 +
      tailSum E U t o p x₀ Df x ^ 2) := fun x => by
    refine le_trans (pow_le_pow_left' ?_ 2) (add_sq_le_two_mul _ _)
    let g : Contact d n → ℝ≥0∞ := fun y => ENNReal.ofReal
      (t⁻¹ * E.mass x y * |vecDot p (y.point - x₀)| * |E.adjoint U t o x y|)
    exact (ENNReal.tsum_mono_subtype g hDc).trans (ENNReal.tsum_union_le g Dn Df)
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num),
    lintegral_add_left ((measurable_tailSum hE U t o p x₀ _).pow_const 2)]
  refine (mul_le_mul' le_rfl (add_le_add hnearI hfarI)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal
    (tail_arith hK (mul_nonneg hpn0 hB0) (slope_arith hK hU hV.level_le her0 hpn0 hB0 hLp hpe hlow))

end HDHC.W8
