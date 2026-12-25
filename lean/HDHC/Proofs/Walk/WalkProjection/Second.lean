module

public import HDHC.Proofs.Walk.WalkProjection.Ingredients
public import HDHC.Statements.Walk.LossMoments

/-!
# The mean of the second factor of a change estimate

The local energies of the massive voltage are stationary, their mean is `e_t`, and the weights are
removed by (6.16). -/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.W8

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

theorem measurable_weighted (hM : IsMeasurableEnv E) (k : ℕ) (a : ℝ)
    {f : Sample d S → (Fin d → ℤ) → ℝ} (hf : ∀ z, Measurable fun x => f x z) (j : Fin d → ℤ) :
    Measurable fun x => weighted E k a (f x) x j :=
  (((measurable_wsum hM k j).ennreal_ofReal).pow_const a).mul
    (Finset.measurable_sum _ fun z _ => hf z).ennreal_ofReal

theorem exists_lintegral_second (hLM : LossMoments.Stmt) (hAff : AffineEnvironment.Stmt)
    (d : ℕ) (s : WalkConst) (hd : 1 ≤ d) (kE : ℕ) {cE : ℝ} (_hcE1 : 1 ≤ cE) {δ' : ℝ}
    (hδ'0 : 0 < δ') :
    ∃ c2 : ℝ, ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S)
      (K U : ℝ), 1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (p : Vec d) (t : ℝ), U ≤ t →
      ∀ j : Fin d → ℤ, ∫⁻ x, weighted E kE (2 * cE)
          (localEnergy E.rateBound t (E.field x) (E.mass x) p) x j ∂E.law ≤
        lossFactor K t c2 δ' * E.slopeEnergy p t := by
  obtain ⟨cA, cq, hAff'⟩ := hAff d s hd
  set c1 : ℝ := max s.c 1 with hc1
  set aE : ℝ := max (2 * cE) 1 with haE
  set Nk : ℕ := (2 * kE + 1) ^ d with hNk
  set b2 : ℝ := (Nk : ℝ) + |cq 2| + |cA| + 3 with hb2
  have hb23 : 3 ≤ b2 := by
    linarith [Nat.cast_nonneg (α := ℝ) Nk, abs_nonneg (cq 2), abs_nonneg cA]
  obtain ⟨cL2, q2', hL2⟩ := hLM d s aE b2 2 1 δ' hd (le_max_right _ _) (by linarith)
    one_lt_two le_rfl hδ'0
  set c2 : ℝ := (⌈(Nk : ℝ) ^ aE⌉₊ : ℝ) + ((Nk + 1 : ℕ) : ℝ) + cL2 with hc2
  refine ⟨c2, fun n S _ _ E K U hK hU hE p t hUt => ?_⟩
  have ht : 1 ≤ t := hU.trans hUt
  have ht0 : 0 < t := by linarith
  have hK0 : (0 : ℝ) < 2 * K := by linarith
  have hQ := hE.isProbabilityMeasure
  set Q : Measure (Sample d S) := E.law with hQdef
  have hM := isMeasurableEnv hE
  obtain ⟨-, hφs, hus, -, -, -, -, hpe, hmom⟩ := hAff' n S E K U hK hU hE p t ht
  set et : ℝ≥0∞ := E.slopeEnergy p t with het
  have hP0ae : ∀ᵐ x ∂Q, IsNetworkField U c1 E.rateBound (E.field x) (E.weights x) ∧
      IsSpeedMass c1 s.k (E.field x) (E.weights x) (E.mass x) := by
    filter_upwards [hE.isNetworkField, hE.isSpeedMass] with x a1 a2
    exact ⟨isNetworkField_mono a1 (le_max_left _ _) (by positivity),
      isSpeedMass_mono a2 (le_max_left _ _) (by positivity) a1.one_le_H⟩
  set G2 : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun j x =>
    weighted E kE (2 * cE) (localEnergy E.rateBound t (E.field x) (E.mass x) p) x j with hG2
  have hG2m : ∀ j, Measurable (G2 j) := fun j =>
    measurable_weighted hM _ _ (fun z => hM.localEnergy p t z) j
  change ∀ j, ∫⁻ x, G2 j x ∂Q ≤ lossFactor K t c2 δ' * et
  set le0 : (Fin d → ℤ) → Sample d S → ℝ := fun z x =>
    localEnergy E.rateBound t (E.field x) (E.mass x) p z with hle0
  have hlem : ∀ z, Measurable fun x => ENNReal.ofReal (le0 z x) := fun z =>
    (hM.localEnergy p t z).ennreal_ofReal
  have hshift : ∀ z j, ∀ᵐ x ∂Q, le0 z (shiftSample j x) = le0 (z + j) x := fun z j => by
    have h1 := ae_localEnergy_shift hE p t hφs hus (z + j)
    have h2 := (measurePreserving_shiftSample hE j).quasiMeasurePreserving.ae
      (ae_localEnergy_shift hE p t hφs hus z)
    filter_upwards [h1, h2] with x a1 a2
    have h3 : shiftSample z (shiftSample j x) = shiftSample (z + j) x := by
      funext w
      simp [shiftSample, add_assoc]
    rw [h3] at a2
    have h4 : le0 z (shiftSample j x) =
        cellE (E.field (shiftSample j x)) z (E.volt p t (shiftSample j x)) +
          t⁻¹ * faceSum z fun y => E.mass (shiftSample j x) y *
            E.corr p t (shiftSample j x) y ^ 2 := rfl
    have h5 : le0 (z + j) x = cellE (E.field x) (z + j) (E.volt p t x) +
        t⁻¹ * faceSum (z + j) fun y => E.mass x y * E.corr p t x y ^ 2 := rfl
    rw [h4, h5, ← a1.1, ← a1.2, a2.1, a2.2]
  have hG20 : ∀ j, ∫⁻ x, G2 j x ∂Q = ∫⁻ x, G2 0 x ∂Q := fun j => by
    rw [← (measurePreserving_shiftSample hE j).lintegral_comp (hG2m 0)]
    refine lintegral_congr_ae ?_
    have h1 : ∀ᵐ x ∂Q, ∀ z, le0 z (shiftSample j x) = le0 (z + j) x :=
      ae_all_iff.2 fun z => hshift z j
    filter_upwards [h1] with x hx
    have h2 : ∑ z ∈ latticeBox kE j, le0 z x =
        ∑ z ∈ latticeBox kE 0, le0 z (shiftSample j x) := by
      rw [latticeBox_eq_map kE j, Finset.sum_map]
      exact Finset.sum_congr rfl fun z _ => (hx z).symm
    change ENNReal.ofReal (wsum E kE x j) ^ (2 * cE) *
        ENNReal.ofReal (∑ z ∈ latticeBox kE j, le0 z x) =
      ENNReal.ofReal (wsum E kE (shiftSample j x) 0) ^ (2 * cE) *
        ENNReal.ofReal (∑ z ∈ latticeBox kE 0, le0 z (shiftSample j x))
    rw [wsum_shift, h2]
  intro j
  rw [hG20 j]
  set A : Finset (Fin d → ℤ) := latticeBox kE 0 with hA
  have hAc : A.card = Nk := card_latticeBox _ _
  set Z : Sample d S → ℝ≥0∞ := fun x => ∑ z ∈ A, ENNReal.ofReal (le0 z x) with hZ
  have hZm : Measurable Z := Finset.measurable_sum _ fun z _ => hlem z
  -- the mean of the local energy
  have hle : ∀ z, ∫⁻ x, ENNReal.ofReal (le0 z x) ∂Q = et := fun z => by
    have h0 : ∫⁻ x, ENNReal.ofReal (le0 z x) ∂Q = ∫⁻ x, ENNReal.ofReal (le0 0 x) ∂Q := by
      rw [← (measurePreserving_shiftSample hE z).lintegral_comp (hlem 0)]
      exact lintegral_congr_ae ((hshift 0 z).mono fun x hx => by simp only [hx, zero_add])
    have hce : Measurable fun x => ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t x)) :=
      (hM.cellE (v := fun x => E.volt p t x) (hM.volt p t) 0).ennreal_ofReal
    have h1 : ∀ᵐ x ∂Q, ENNReal.ofReal (le0 0 x) =
        ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t x)) + ENNReal.ofReal t⁻¹ *
          ENNReal.ofReal (faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2) := by
      filter_upwards [hP0ae] with x hx
      have h0 : le0 0 x = cellE (E.field x) 0 (E.volt p t x) +
          t⁻¹ * faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2 := rfl
      rw [h0, ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le), ← ENNReal.ofReal_add
        (show 0 ≤ cellE (E.field x) 0 (E.volt p t x) from
          (hx.1.regular 0).isNetwork.energy_nonneg _)
        (mul_nonneg (inv_nonneg.2 ht0.le) (show 0 ≤ faceSum 0 fun y =>
          E.mass x y * E.corr p t x y ^ 2 from Finset.sum_nonneg fun f _ =>
          mul_nonneg ((contactArea_pos d n).le.trans (hx.2.area_le _)) (sq_nonneg _)))]
    have hfm : Measurable fun x => ENNReal.ofReal
        (faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2) :=
      (Finset.measurable_sum _ fun f _ =>
        (hM.mass _).mul ((hM.corr p t _).pow_const 2)).ennreal_ofReal
    rw [h0, lintegral_congr_ae h1, lintegral_add_left hce, lintegral_const_mul _ hfm]
    rfl
  have hZ1 : ∫⁻ x, Z x ∂Q = (Nk : ℝ≥0∞) * et := by
    rw [lintegral_finsetSum _ fun z _ => hlem z, Finset.sum_congr rfl fun z _ => hle z,
      Finset.sum_const, hAc, nsmul_eq_mul]
  have hZ2 : lqNorm 2 Z Q ≤ ENNReal.ofReal ((2 * K * t) ^ b2) * et := by
    have h1 : lqNorm 2 (fun x => ENNReal.ofReal (le0 0 x)) Q ≤
        ENNReal.ofReal ((2 * K) ^ cq 2 * t ^ 2 * vecNormSq p) := by
      refine le_trans ?_ (hmom 2 (by norm_num))
      have hce : Measurable fun x => ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t x)) :=
        (hM.cellE (v := fun x => E.volt p t x) (hM.volt p t) 0).ennreal_ofReal
      have hfm : Measurable fun x => ENNReal.ofReal
          (faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2) :=
        (Finset.measurable_sum _ fun f _ =>
          (hM.mass _).mul ((hM.corr p t _).pow_const 2)).ennreal_ofReal
      refine le_trans ?_ (ENNReal.lintegral_Lp_add_le hce.aemeasurable hfm.aemeasurable
        one_le_two)
      refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
      filter_upwards [hP0ae] with x hx
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      have hf0 : 0 ≤ faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2 :=
        Finset.sum_nonneg fun f _ =>
          mul_nonneg ((contactArea_pos d n).le.trans (hx.2.area_le _)) (sq_nonneg _)
      have h0 : le0 0 x = cellE (E.field x) 0 (E.volt p t x) +
          t⁻¹ * faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2 := rfl
      rw [h0, Pi.add_apply, ← ENNReal.ofReal_add
        (show 0 ≤ cellE (E.field x) 0 (E.volt p t x) from
          (hx.1.regular 0).isNetwork.energy_nonneg _) hf0]
      refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)
      exact mul_le_of_le_one_left hf0 (inv_le_one_of_one_le₀ ht)
    have hq2 : ∀ z, lqNorm 2 (fun x => ENNReal.ofReal (le0 z x)) Q =
        lqNorm 2 (fun x => ENNReal.ofReal (le0 0 x)) Q := fun z => by
      unfold lqNorm
      congr 1
      rw [← (measurePreserving_shiftSample hE z).lintegral_comp ((hlem 0).pow_const 2)]
      exact lintegral_congr_ae ((hshift 0 z).mono fun x hx => by simp only [hx, zero_add])
    have h2 : lqNorm 2 Z Q ≤
        (Nk : ℝ≥0∞) * ENNReal.ofReal ((2 * K) ^ cq 2 * t ^ 2 * vecNormSq p) := by
      refine (lintegral_sum_rpow_le one_le_two A _ hlem).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ fun z _ => (hq2 z).le.trans h1).trans ?_
      rw [hAc, nsmul_eq_mul]
    refine h2.trans ?_
    have h3 : ENNReal.ofReal ((2 * K) ^ cq 2 * t ^ 2 * vecNormSq p) ≤
        ENNReal.ofReal ((2 * K) ^ cq 2 * t ^ 2) * (ENNReal.ofReal ((2 * K) ^ cA * U) * et) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hK0.le _) (sq_nonneg _))]
      exact mul_le_mul_right hpe _
    have h4 : ENNReal.ofReal ((2 * K) ^ cq 2 * t ^ 2) * ENNReal.ofReal ((2 * K) ^ cA * U) ≤
        lossFactor K t (cq 2 + cA) 3 := by
      have h5 : ENNReal.ofReal ((2 * K) ^ cq 2 * t ^ 2) = lossFactor K t (cq 2) 2 := by
        rw [lossFactor, Real.rpow_two]
      have h6 : ENNReal.ofReal ((2 * K) ^ cA * U) ≤ lossFactor K t cA 1 := by
        rw [lossFactor, Real.rpow_one]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hUt (Real.rpow_nonneg hK0.le _))
      rw [h5]
      refine (mul_le_mul_right h6 _).trans (le_of_eq ?_)
      rw [lossFactor_mul hK ht]
      norm_num
    have h7 : ENNReal.ofReal ((2 * K * t) ^ b2) = lossFactor K t b2 b2 := by
      rw [lossFactor, Real.mul_rpow hK0.le ht0.le]
    rw [h7]
    calc (Nk : ℝ≥0∞) * ENNReal.ofReal ((2 * K) ^ cq 2 * t ^ 2 * vecNormSq p)
        ≤ lossFactor K t Nk 0 * (lossFactor K t (cq 2 + cA) 3 * et) := by
          refine mul_le_mul' (natCast_le_lossFactor hK _) (h3.trans ?_)
          rw [← mul_assoc]
          exact mul_le_mul_left h4 _
      _ ≤ lossFactor K t b2 b2 * et := by
          rw [← mul_assoc, lossFactor_mul hK ht]
          refine mul_le_mul_left (lossFactor_mono hK ht ?_ (by linarith)) _
          linarith [le_abs_self (cq 2), le_abs_self cA]
  have hAcard : (A.card : ℝ) ≤ (2 * K * t) ^ b2 := by
    rw [hAc]
    refine (natCast_le_two_mul_pow hK Nk).trans ?_
    have h1 : 2 * K ≤ 2 * K * t := le_mul_of_one_le_right hK0.le ht
    have h2 : (1 : ℝ) ≤ 2 * K * t := le_trans (by linarith) h1
    exact (Real.rpow_le_rpow hK0.le h1 (Nat.cast_nonneg _)).trans
      (Real.rpow_le_rpow_of_exponent_le h2
        (by linarith [abs_nonneg (cq 2), abs_nonneg cA]))
  have hLM2 := (hL2 n S E K U hK hU hE t A ht hAcard).2.2 Z et hZm hZ2
  have h1 : ∀ᵐ x ∂Q, G2 0 x ≤ ENNReal.ofReal ((Nk : ℝ) ^ aE) *
      ((A.sup fun z => ENNReal.ofReal (E.weights x z) ^ aE) * Z x) := by
    filter_upwards [hP0ae] with x hx
    have hH := hx.1.one_le_H
    have hw1 : ENNReal.ofReal (wsum E kE x 0) ^ (2 * cE) ≤
        ENNReal.ofReal (wsum E kE x 0) ^ aE :=
      ENNReal.rpow_le_rpow_of_exponent_le
        (by simpa using ENNReal.ofReal_le_ofReal (one_le_wsum hH kE 0)) (le_max_left _ _)
    have hw2 := wsum_rpow_le (E := E) hH kE (0 : Fin d → ℤ) (a := aE)
      (le_trans zero_le_one (le_max_right _ _)) (A := A) le_rfl
    rw [card_latticeBox, ← hNk, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _)
        (le_trans zero_le_one (le_max_right _ _))] at hw2
    have hsum : ENNReal.ofReal (∑ z ∈ latticeBox kE 0, le0 z x) = Z x :=
      ENNReal.ofReal_sum_of_nonneg fun z _ => localEnergy_nonneg ht0.le hx.1
        (fun y => (contactArea_pos d n).le.trans (hx.2.area_le y)) p z
    change ENNReal.ofReal (wsum E kE x 0) ^ (2 * cE) *
        ENNReal.ofReal (∑ z ∈ latticeBox kE 0, le0 z x) ≤ _
    rw [hsum, ← mul_assoc]
    exact mul_le_mul_left (hw1.trans hw2) _
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' (ofReal_le_lossFactor (T := t) hK _) hLM2.1).trans ?_
  have h2 : ∫⁻ x, Z x ∂Q + ENNReal.ofReal (t ^ (-(1 : ℝ))) * et ≤
      ((Nk + 1 : ℕ) : ℝ≥0∞) * et := by
    rw [hZ1, Nat.cast_add_one, add_mul, one_mul]
    refine add_le_add le_rfl (mul_le_of_le_one_left zero_le ?_)
    rw [Real.rpow_neg_one]
    exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ht)
  rw [hc2]
  refine (mul_le_mul_right (mul_le_mul_right (h2.trans
    (mul_le_mul_left (natCast_le_lossFactor (T := t) hK _) _)) _) _).trans (le_of_eq ?_)
  rw [← mul_assoc (lossFactor K t cL2 δ'), lossFactor_mul hK ht, ← mul_assoc,
    lossFactor_mul hK ht]
  congr 2
  · ring
  · ring
end HDHC.W8
