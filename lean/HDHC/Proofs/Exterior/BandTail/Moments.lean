module

public import HDHC.Proofs.Compact.CoordDeriv
public import HDHC.Proofs.Compact.CubeSup
public import HDHC.Proofs.Compact.MeanPotential.Means
public import HDHC.Proofs.Exterior.BandTail.Loads
public import HDHC.Proofs.Exterior.BandTail.Size
public import HDHC.Statements.Compact.KernelDerivative

/-!
# Weighted mean squares of the suprema of the mean fields

Helper of `BandTail.Stmt`. `HasTail` bounds the kernel means of the two fields at a point. A
derivative of a mean is a mean for the derivative of the kernel, so the suprema over unit cells obey
the same bound, `HasRadiusGE (l • A) 1` turning derivatives in the unit coordinates into derivatives
in the coordinates of the ellipsoid.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC.X6

variable {d : ℕ}

/-- A linear map of ellipsoidal radius at least one has an inverse with entries at most one. -/
theorem abs_inv_apply_le {L : Mat d} (hL : L.PosDef) (hrad : HasRadiusGE L 1) (i j : Fin d) :
    |L⁻¹ i j| ≤ 1 := by
  have h := hrad (L⁻¹ *ᵥ Pi.single j 1)
  rw [mulVec_mulVec, mul_nonsing_inv L (isUnit_iff_ne_zero.2 hL.det_pos.ne'), one_mulVec,
    one_pow, one_mul] at h
  have h1 : vecNormSq (Pi.single j (1 : ℝ) : Vec d) = 1 := by
    simp [vecNormSq, vecDot, Pi.single_apply]
  have h2 : (L⁻¹ *ᵥ Pi.single j 1) i = L⁻¹ i j := by
    rw [mulVec_single_one]
    rfl
  rw [h1] at h
  refine abs_le_of_sq_le_sq (le_trans ?_ (h.trans_eq (one_pow 2).symm)) zero_le_one
  rw [← h2, vecNormSq, vecDot, sq]
  exact Finset.single_le_sum (f := fun k => (L⁻¹ *ᵥ Pi.single j 1) k * (L⁻¹ *ᵥ Pi.single j 1) k)
    (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)

/-- Unit derivatives are bounded by the derivatives in the coordinates of `L`. -/
theorem enorm_coordDeriv_one_le {L : Mat d} (hL : L.PosDef) (hrad : HasRadiusGE L 1) {k : ℕ}
    (j : Fin k → Fin d) {f : Vec d → Vec d} (hf : ContDiff ℝ ∞ f) (y : Vec d) :
    ‖coordDeriv 1 j f y‖ₑ ≤ ∑ j' : Fin k → Fin d, ‖coordDeriv L j' f y‖ₑ := by
  have e : ∀ i : Fin k, (1 : Mat d) *ᵥ Pi.single (j i) 1 =
      ∑ l, L⁻¹ l (j i) • (L *ᵥ Pi.single l 1) := by
    intro i
    have h1 : L⁻¹ *ᵥ Pi.single (j i) 1 = ∑ l, L⁻¹ l (j i) • (Pi.single l 1 : Vec d) := by
      rw [mulVec_single_one]
      exact pi_eq_sum_univ' _
    have h2 : (1 : Mat d) *ᵥ Pi.single (j i) 1 = L *ᵥ (L⁻¹ *ᵥ Pi.single (j i) 1) := by
      rw [mulVec_mulVec, mul_nonsing_inv L (isUnit_iff_ne_zero.2 hL.det_pos.ne')]
    rw [h2, h1, mulVec_sum]
    simp only [mulVec_smul]
  have h : coordDeriv 1 j f y =
      ∑ j' : Fin k → Fin d, (∏ i, L⁻¹ (j' i) (j i)) • coordDeriv L j' f y := by
    rw [coordDeriv_eq_apply _ _ hf]
    simp only [e, coordDeriv_eq_apply L _ hf]
    rw [← ContinuousMultilinearMap.coe_coe, MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun j' _ => MultilinearMap.map_smul_univ _ _ _
  rw [h]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j' _ => ?_)
  rw [enorm_smul]
  refine mul_le_of_le_one_left zero_le ?_
  rw [← ofReal_norm, ENNReal.ofReal_le_one, Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => abs_inv_apply_le hL hrad _ _

theorem kernelMean_const_mul_kernel (t : ℝ) (χ : Vec d → ℝ) (L : Mat d) (g : Vec d → Vec d)
    (x : Vec d) : kernelMean (fun w => t * χ w) L g x = t • kernelMean χ L g x := by
  rw [kernelMean, kernelMean, ← integral_smul]
  congr 1
  funext y
  rw [smul_smul]
  congr 1
  ring

theorem enorm_sq_le_vecNormSq (v : Vec d) : ‖v‖ₑ ^ 2 ≤ ENNReal.ofReal (vecNormSq v) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : 0 ≤ vecNormSq v := by
    simp only [vecNormSq, vecDot]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h : ‖v‖ ≤ √(vecNormSq v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    rw [vecNormSq, vecDot, sq]
    exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
  exact Real.sq_sqrt h0

theorem sq_sum_le_card_mul {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) :
    (∑ i ∈ s, a i) ^ 2 ≤ s.card * ∑ i ∈ s, a i ^ 2 := by
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow s a (p := 2) (by norm_num)
  norm_num at h
  exact h

/-- **The supremum over a cell of a mean field.** If the means of the field `H` for all kernels of
order `h + 1` have weighted mean square at most `T`, then so does, up to a constant, the supremum
over every unit cell of the mean for `χ`. -/
theorem exists_supMoment (hd : 1 ≤ d) {χ : Vec d → ℝ} (hχ : IsBump χ) (h : ℕ) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [SFinite Q]
      {H : Ω → Vec d → Vec d}, (Measurable fun p : Ω × Vec d => H p.1 p.2) →
      (∀ o, LocallyIntegrable (H o)) → ∀ {L : Mat d}, L.PosDef → HasRadiusGE L 1 →
      ∀ {W : Ω → ℝ≥0∞}, Measurable W → ∀ {T : ℝ},
      (∀ κ : Vec d → ℝ, IsKernel (h + 1) κ → ∀ x,
        ∫⁻ o, W o * ‖kernelMean κ L (H o) x‖ₑ ^ 2 ∂Q ≤ ENNReal.ofReal T) →
      ∀ a, ∫⁻ o, W o * cellSupNorm (kernelMean χ L (H o)) a ^ 2 ∂Q ≤
        ENNReal.ofReal (Cs * T) := by
  have hsupp : HasCompactSupport χ := MeanPotential.hasCompactSupport_bump hχ
  obtain ⟨hder, hker⟩ := KernelDerivative.proof d χ hd hχ.contDiff hsupp hχ.support
  obtain ⟨Λ, hΛ, hΛk⟩ := hker d (h + 1)
  set N : ℝ := (d : ℝ) ^ d with hN
  set c₀ : ℝ := ((2 : ℝ) ^ d * Fintype.card (DerivIndex d)) ^ 2 with hc₀
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hN1 : 1 ≤ N := one_le_pow₀ hd'
  refine ⟨c₀ * (Λ ^ 2 * N ^ 2), by positivity, ?_⟩
  intro Ω _ Q _ H hH hHi L hL hrad W hW T hT a
  set f : Ω → Vec d → Vec d := fun o => kernelMean χ L (H o) with hf
  have hfs : ∀ o, ContDiff ℝ ∞ (f o) := fun o => MeanPotential.contDiff_kernelMean hχ hL (hHi o)
  have hfm : ∀ y, Measurable fun o => f o y := fun y => by
    have h1 : Measurable fun p : Ω × Vec d => kernelMean χ L (H p.1) p.2 :=
      TrialLoad.measurable_kernelMean hχ.contDiff.continuous.measurable L (g := H) hH
    exact (h1.comp (measurable_prodMk_right (y := y)) :)
  have hQ' : SFinite (Q.withDensity W) := inferInstance
  have hdens : ∀ g : Ω → ℝ≥0∞, Measurable g →
      ∫⁻ o, g o ∂Q.withDensity W = ∫⁻ o, W o * g o ∂Q := fun g hg =>
    lintegral_withDensity_eq_lintegral_mul Q hW hg
  -- the derivatives of the mean
  have hM : ∀ (I : DerivIndex d), ∀ y ∈ cellAt a,
      ∫⁻ o, ‖coordDeriv 1 I.2 (f o) y‖ₑ ^ (2 : ℝ) ∂Q.withDensity W ≤
        ENNReal.ofReal (Λ ^ 2 * N ^ 2 * T) := by
    rintro ⟨m, j⟩ y -
    have hm : (m : ℕ) ≤ d := by omega
    set κ : (Fin m → Fin d) → Vec d → ℝ := fun j' w => Λ⁻¹ * coordDeriv 1 j' χ w with hκ
    have hκk : ∀ j', IsKernel (h + 1) (κ j') := fun j' => hΛk m hm j'
    have hΛ0 : 0 < Λ := by linarith
    have hmean : ∀ (j' : Fin m → Fin d) o,
        coordDeriv L j' (f o) y = Λ • kernelMean (κ j') L (H o) y := by
      intro j' o
      rw [hf, hder L (H o) hL (hHi o) m j' y, hκ, kernelMean_const_mul_kernel, smul_smul,
        mul_inv_cancel₀ hΛ0.ne', one_smul]
    have hKm : ∀ j', Measurable fun o => ‖kernelMean (κ j') L (H o) y‖ₑ := by
      intro j'
      have h1 : Measurable fun p : Ω × Vec d => kernelMean (κ j') L (H p.1) p.2 :=
        TrialLoad.measurable_kernelMean (hκk j').contDiff.continuous.measurable L (g := H) hH
      exact ((h1.comp (measurable_prodMk_right (y := y)) :) : Measurable fun o =>
        kernelMean (κ j') L (H o) y).enorm
    have hpt : ∀ o, ‖coordDeriv 1 j (f o) y‖ₑ ^ 2 ≤ ENNReal.ofReal (Λ ^ 2 * N) *
        ∑ j' : Fin m → Fin d, ‖kernelMean (κ j') L (H o) y‖ₑ ^ 2 := by
      intro o
      have h1 : ‖coordDeriv 1 j (f o) y‖ₑ ≤
          ENNReal.ofReal Λ * ∑ j' : Fin m → Fin d, ‖kernelMean (κ j') L (H o) y‖ₑ := by
        refine (enorm_coordDeriv_one_le hL hrad j (hfs o) y).trans_eq ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [hmean, enorm_smul, Real.enorm_of_nonneg hΛ0.le]
      refine (pow_le_pow_left' h1 2).trans ?_
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hΛ0.le, mul_assoc]
      refine mul_le_mul_right ((sq_sum_le_card_mul _ _).trans (mul_le_mul_left ?_ _)) _
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
        hN, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hd' hm)
    have hcd : Measurable fun o => ‖coordDeriv 1 j (f o) y‖ₑ :=
      (measurable_coordDeriv 1 hfs hfm j y).enorm
    simp only [ENNReal.rpow_two]
    rw [hdens _ (hcd.pow_const 2)]
    have hsum : ∫⁻ o, W o * ∑ j' : Fin m → Fin d, ‖kernelMean (κ j') L (H o) y‖ₑ ^ 2 ∂Q ≤
        ENNReal.ofReal N * ENNReal.ofReal T := by
      simp only [Finset.mul_sum]
      rw [lintegral_finsetSum Finset.univ fun j' _ => show Measurable fun o =>
        W o * ‖kernelMean (κ j') L (H o) y‖ₑ ^ 2 from hW.mul ((hKm j').pow_const 2)]
      refine (Finset.sum_le_sum fun j' _ => hT (κ j') (hκk j') y).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hd' hm)) _
    refine (lintegral_mono fun o => mul_le_mul_right (hpt o) (W o)).trans ?_
    have e : ∀ o, W o * (ENNReal.ofReal (Λ ^ 2 * N) *
          ∑ j' : Fin m → Fin d, ‖kernelMean (κ j') L (H o) y‖ₑ ^ 2) =
        ENNReal.ofReal (Λ ^ 2 * N) *
          (W o * ∑ j' : Fin m → Fin d, ‖kernelMean (κ j') L (H o) y‖ₑ ^ 2) := fun o => by ring
    rw [lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hsum _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ N),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ Λ ^ 2 * N)]
    congr 1
    ring
  have hsup := lintegral_iSup_cell_sq_le (Q := Q.withDensity W) hfs hfm hM
  have hsm : Measurable fun o => cellSupNorm (f o) a := by
    have h1 : Measurable fun p : Ω × Vec d => cellSupNorm (f p.1) p.2 :=
      measurable_cellSupNorm (D := f) (fun o => (hfs o).continuous) hfm
    exact (h1.comp (measurable_prodMk_right (y := a)) :)
  simp only [ENNReal.rpow_two] at hsup
  rw [← hdens _ (hsm.pow_const 2)]
  refine hsup.trans_eq ?_
  have e : ((2 : ℝ≥0∞) ^ d * Fintype.card (DerivIndex d)) ^ 2 = ENNReal.ofReal c₀ := by
    rw [hc₀, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rw [e, ← ENNReal.ofReal_mul (by positivity : 0 ≤ c₀)]
  congr 1
  ring

end HDHC.X6
