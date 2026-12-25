module

public import HDHC.Proofs.Compact.LocalMeasurement
public import HDHC.Proofs.Three.LayerChange.Change
public import HDHC.Proofs.Three.LayerChange.Total
public import HDHC.Proofs.Walk.Closing

/-!
# Changing one residue layer (node AC19c)

`LayerChange.proof`: the statement `LayerChange.Stmt`, from `LocalMeasurement` (node C17a).

A change of the data on one residue layer of the grid changes the observation by at most
`Σ_z (E Φ_z)^{1/2} (E Ψ_z)^{1/2}` over the cells of the layer, where `Φ_z` are the weighted local
costs of the test and `Ψ_z` the weighted local energies of the field with slope `p`. The second
factor is bounded in every cell, and the sum of the first factors is split into the cells near the
data, a middle region, where `LocalMeasurement` applies, and a far region, where `AdjointFar`
applies.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- Changing one residue layer of the grid changes a unit test by little. -/
theorem LayerChange.proof : LayerChange.Stmt := by
  intro d 𝔟 E₀ β e m₀ c E M hstd s Ce δ hδ
  have h17 : LocalMeasurement.Stmt := LocalMeasurement.proof
  have hd := hstd.three_le
  have hd1 : 1 ≤ d := by omega
  obtain ⟨c1, hc1⟩ : ∃ x : ℝ, x = max s.c 1 := ⟨_, rfl⟩
  have hc11 : 1 ≤ c1 := hc1 ▸ le_max_right _ _
  have hsc : s.c ≤ c1 := hc1 ▸ le_max_left _ _
  obtain ⟨cE, kE, hcE1, hCE⟩ := ChangeEstimate.proof d s.k c1 hd1 hc11
  obtain ⟨c2, hsecond⟩ := W8.exists_lintegral_second LossMoments.proof AffineEnvironment.proof d s
    hd1 kE hcE1 (δ' := δ) hδ
  obtain ⟨C1, hC10, hsum⟩ := H5.exists_sum_cost_le h17 d 𝔟 E₀ β e m₀ c E M hstd s kE hcE1
    (δ := δ / 2) (half_pos hδ)
  obtain ⟨N0, hN0⟩ : ∃ N : ℕ, N = (2 * (kE + s.k) + 1) ^ d * d := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ : ∃ x : ℝ, x = cE * N0 := ⟨_, rfl⟩
  have hcE0 : 0 ≤ cE := by linarith
  have ha00 : 0 ≤ a0 := ha0 ▸ mul_nonneg hcE0 (Nat.cast_nonneg _)
  obtain ⟨C2, hC2⟩ : ∃ x : ℝ, x = (|c2| + |Ce|) / 2 := ⟨_, rfl⟩
  have hC20 : 0 ≤ C2 := by
    rw [hC2]
    exact div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) two_pos.le
  refine ⟨C1 + C2 + (⌈a0⌉₊ : ℝ), add_nonneg (add_nonneg hC10 hC20) (Nat.cast_nonneg _), ?_⟩
  intro n S _ _ V K F m κ₀ t side χ b hset r T W l hl hlT x₀ p hslope γ hγ f
  have hK := hset.one_lt
  have hlev := hset.level
  have hle := hset.le_time
  have htT : t ≤ T := hset.time_le
  have hχ := hset.kernel
  have hF := hlev.level
  have hV := hlev.cellEnv
  have hc := hstd.one_le_class
  have hEc := hstd.radius
  -- the numbers
  have hU1 := hF.one_le
  have hU0 : 0 ≤ F.U := by linarith
  have hone := hstd.threshold.one_level β e c E hstd.shape hc hEc n S V K hset.mesh hK hV F hF
  obtain ⟨hr1, hUr⟩ := H4.one_le_radius hstd.shape hU1 hone.1
  have hr1' : 1 ≤ r := hr1
  have ht₀1 : 1 ≤ F.U * r ^ 2 := one_le_mul_of_one_le_of_one_le hU1 (one_le_pow₀ hr1')
  have ht1 : 1 ≤ t := ht₀1.trans hle
  have ht0 : 0 < t := by linarith
  have hUt : F.U ≤ t := le_trans hUr hle
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = 2 * K := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hT1 : 1 ≤ T := ht1.trans htT
  have hT0 : 0 < T := by linarith
  -- the environment
  have hE : W.IsEnvironment s K F.U := LongRecord.isEnvironment_sideEnv hlev.environment side
  have hprob := hE.isProbabilityMeasure
  have hWlaw : W.law = V.law := CompactK12.sideEnv_law side
  have hl1 : 1 ≤ l := by omega
  obtain ⟨o, ho⟩ : ∃ o, o = F.unitTest r χ x₀ b := ⟨_, rfl⟩
  have hsupp : ∃ B : Finset (Fin d → ℤ), o.SupportedIn B := by
    have hr0 : 0 < r := by linarith
    have hApd := CompactK12.posDef_levelA hF
    have hAdet : F.A.det ≠ 0 := hApd.det_pos.ne'
    obtain ⟨Cb, hCb, hbounds⟩ := CompactK12.exists_level_bounds LevelDecay.proof d 𝔟 c hd hc
    obtain ⟨hb1, hb2, -⟩ := hbounds n S V K hset.mesh hK hV F hF
    have hκ1 : 1 ≤ (2 * K) ^ Cb := Real.one_le_rpow (by linarith) hCb
    obtain ⟨-, hAv⟩ := H5.eLen_level hAdet hκ1 hU0 hb1 hb2
    obtain ⟨ψ, hψ⟩ : ∃ g : (Fin d → ℤ) → ℝ,
        g = fun z => (r ^ d * F.A.det)⁻¹ * χ ((r • F.A)⁻¹ *ᵥ (x₀ - intVec z)) := ⟨_, rfl⟩
    have hψB : ∀ z, ψ z ≠ 0 → CompactK2.eLen (x₀ - intVec z) ≤ (2 * K) ^ Cb * √F.U * r := by
      intro z hz
      rw [hψ] at hz
      have h1 := H5.eLen_inv_le_of_weight_ne hAdet hr0 hχ.support (right_ne_zero_of_mul hz)
      have h2 := hAv (F.A⁻¹ *ᵥ (x₀ - intVec z))
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hAdet), one_mulVec] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left h1
        (mul_nonneg (zero_le_one.trans hκ1) (Real.sqrt_nonneg _)))
    obtain ⟨Sp, hψSp, -, -⟩ := H5.exists_support ψ x₀ hψB
    refine ⟨Sp, ?_⟩
    rw [ho]
    simp only [Level.unitTest, Observation.SupportedIn]
    intro z hz
    have h : ψ z = 0 := by
      by_contra h
      exact hz (hψSp z h)
    have h' : (r ^ d * F.A.det)⁻¹ * χ ((r • F.A)⁻¹ *ᵥ (x₀ - intVec z)) = 0 := by
      rw [hψ] at h
      exact h
    simp only [h', zero_smul, and_self]
  obtain ⟨B, hB⟩ := hsupp
  -- the change of the observation
  have hchange := H5.sum_coupling_le (W := W) hE hK.le hU0 (cE := cE) (c1 := c1) (kE := kE) hsc
    hc11 hCE p ht1 hB hl1 γ (fun a => by rw [hWlaw]; exact hγ a)
  -- the energies of the field
  have hes0 : 0 ≤ F.slopeSq p := by
    rw [Level.slopeSq, CompactK2.vecNormSq_eq_eLen_sq]
    exact div_nonneg (sq_nonneg _) hU0
  have hsec : ∀ z, (∫⁻ x, W8.weighted W kE (2 * cE)
      (localEnergy W.rateBound t (W.field x) (W.mass x) p) x z ∂W.law) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (P ^ C2 * T ^ (δ / 2) * √(F.slopeSq p)) := by
    intro z
    have h := hsecond n S W K F.U hK.le hU1 hE p t hUt z
    rw [lossFactor, ← hP] at h
    have h1 : (∫⁻ x, W8.weighted W kE (2 * cE)
        (localEnergy W.rateBound t (W.field x) (W.mass x) p) x z ∂W.law) ≤
        ENNReal.ofReal (P ^ (|c2| + |Ce|) * T ^ δ * F.slopeSq p) := by
      refine h.trans ((mul_le_mul_right (hP ▸ hslope) _).trans ?_)
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hP0.le _)
        (Real.rpow_nonneg ht0.le _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : t ^ δ ≤ T ^ δ := Real.rpow_le_rpow ht0.le htT hδ.le
      have h3 : P ^ c2 * P ^ Ce ≤ P ^ (|c2| + |Ce|) := by
        rw [Real.rpow_add hP0]
        exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hP1 (le_abs_self _))
          (Real.rpow_le_rpow_of_exponent_le hP1 (le_abs_self _)) (Real.rpow_nonneg hP0.le _)
          (Real.rpow_nonneg hP0.le _)
      have e1 : P ^ c2 * t ^ δ * (P ^ Ce * F.slopeSq p) =
          (P ^ c2 * P ^ Ce) * t ^ δ * F.slopeSq p := by ring
      rw [e1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul h3 h2 (Real.rpow_nonneg ht0.le _)
        (Real.rpow_nonneg hP0.le _)) hes0
    refine H5.rpow_half_le_sqrt h1 |>.trans (ENNReal.ofReal_le_ofReal ?_)
    have e2 : P ^ (|c2| + |Ce|) * T ^ δ * F.slopeSq p =
        (P ^ C2 * T ^ (δ / 2)) ^ 2 * F.slopeSq p := by
      rw [mul_pow, ← Real.rpow_natCast (P ^ C2), ← Real.rpow_natCast (T ^ (δ / 2)),
        ← Real.rpow_mul hP0.le, ← Real.rpow_mul hT0.le, hC2]
      norm_num
    rw [e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hP0.le _)
      (Real.rpow_nonneg hT0.le _))]
  have hfirst := hsum n S V K F m κ₀ t side χ b hset x₀
  rw [← ho] at hfirst
  change ∑' z, (∫⁻ x, W8.weighted W kE (2 * cE)
      (o.cost W.rateBound F.U t (W.field x) (W.mass x)) x z ∂W.law) ^ (1 / 2 : ℝ) ≤
    lossFactor K T C1 (δ / 2) *
      ENNReal.ofReal (√((t / (F.U * r ^ 2)) ^ (d / 2 : ℝ))) at hfirst
  rw [lossFactor, ← hP] at hfirst
  -- the product
  have hf : f = W.observe F.U p t o := by rw [ho]
  rw [hf]
  refine (mul_le_mul_right hchange _).trans ?_
  have htsum : ∑' z, (∫⁻ x, W8.weighted W kE (2 * cE)
        (o.cost W.rateBound F.U t (W.field x) (W.mass x)) x z ∂W.law) ^ (1 / 2 : ℝ) *
      (∫⁻ x, W8.weighted W kE (2 * cE)
        (localEnergy W.rateBound t (W.field x) (W.mass x) p) x z ∂W.law) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (P ^ C1 * T ^ (δ / 2)) *
          ENNReal.ofReal (√((t / (F.U * r ^ 2)) ^ (d / 2 : ℝ))) *
        ENNReal.ofReal (P ^ C2 * T ^ (δ / 2) * √(F.slopeSq p)) := by
    refine (ENNReal.tsum_le_tsum fun z => mul_le_mul_right (hsec z) _).trans ?_
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_left hfirst _
  refine (mul_le_mul_right (mul_le_mul_right htsum _) _).trans ?_
  -- the numbers
  obtain ⟨τ, hτ⟩ : ∃ x : ℝ, x = (t / (F.U * r ^ 2)) ^ (d / 2 : ℝ) := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by
    rw [hτ]
    exact Real.rpow_nonneg (div_nonneg ht0.le (zero_le_one.trans ht₀1)) _
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hlinv : ((l : ℝ≥0∞) ^ d)⁻¹ = ENNReal.ofReal (((l : ℝ) ^ d)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (pow_pos hl0 _), ENNReal.ofReal_pow hl0.le,
      ENNReal.ofReal_natCast]
  have hN : (((2 * (kE + s.k) + 1) ^ d * (d * l ^ (d - 1)) : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal ((N0 : ℝ) * (l : ℝ) ^ (d - 1)) := by
    have h : (2 * (kE + s.k) + 1) ^ d * (d * l ^ (d - 1)) = N0 * l ^ (d - 1) := by
      rw [hN0]
      ring
    rw [h, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow hl0.le,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    push_cast
    ring
  rw [← hτ, hlinv, hN, lossFactor, ← hP]
  have hsU : 0 ≤ √F.U := Real.sqrt_nonneg _
  have hPx : ∀ x : ℝ, 0 ≤ P ^ x := fun x => Real.rpow_nonneg hP0.le _
  have hTx : ∀ x : ℝ, 0 ≤ T ^ x := fun x => Real.rpow_nonneg hT0.le _
  have hA : 0 ≤ P ^ C1 * T ^ (δ / 2) := mul_nonneg (hPx _) (hTx _)
  have hB' : 0 ≤ P ^ C2 * T ^ (δ / 2) * √(F.slopeSq p) :=
    mul_nonneg (mul_nonneg (hPx _) (hTx _)) (Real.sqrt_nonneg _)
  have hlN : 0 ≤ (N0 : ℝ) * (l : ℝ) ^ (d - 1) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hl0.le _)
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (mul_nonneg hA (Real.sqrt_nonneg _)),
    ← ENNReal.ofReal_mul (mul_nonneg hcE0 hsU),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hcE0 hsU) hlN), ← ENNReal.ofReal_mul (inv_nonneg.2
      (pow_nonneg hl0.le _)),
    ← ENNReal.ofReal_mul (mul_nonneg (hPx _) (hTx _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow : ((l : ℝ) ^ d)⁻¹ * (l : ℝ) ^ (d - 1) = (l : ℝ)⁻¹ := by
    have h : (l : ℝ) ^ d = (l : ℝ) ^ (d - 1) * l := by
      rw [← pow_succ, Nat.sub_add_cancel hd1]
    rw [h, mul_inv, mul_comm ((l : ℝ) ^ (d - 1))⁻¹, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hl0.ne'), mul_one]
  have hsq : √(F.slopeSq p * τ) = √(F.slopeSq p) * √τ := Real.sqrt_mul hes0 _
  have hPC : a0 * (P ^ C1 * P ^ C2) ≤ P ^ (C1 + C2 + (⌈a0⌉₊ : ℝ)) := by
    rw [Real.rpow_add hP0, Real.rpow_add hP0, mul_comm]
    exact mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans
      (hP ▸ W8.natCast_le_two_mul_pow hK.le _)) (mul_nonneg (hPx _) (hPx _))
  have hTC : T ^ (δ / 2) * T ^ (δ / 2) = T ^ δ := by
    rw [← Real.rpow_add hT0, add_halves]
  have e1 : ((l : ℝ) ^ d)⁻¹ * (cE * √F.U * ((N0 : ℝ) * (l : ℝ) ^ (d - 1)) *
        (P ^ C1 * T ^ (δ / 2) * √τ * (P ^ C2 * T ^ (δ / 2) * √(F.slopeSq p)))) =
      a0 * (P ^ C1 * P ^ C2) * (T ^ (δ / 2) * T ^ (δ / 2)) *
        (√F.U * (((l : ℝ) ^ d)⁻¹ * (l : ℝ) ^ (d - 1)) * (√(F.slopeSq p) * √τ)) := by
    rw [ha0]
    ring
  rw [e1, hpow, hTC, hsq, ← div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPC (hTx _)) ?_
  exact mul_nonneg (div_nonneg hsU hl0.le) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end HDHC
