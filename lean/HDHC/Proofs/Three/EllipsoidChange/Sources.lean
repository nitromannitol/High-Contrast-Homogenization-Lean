module

public import HDHC.Proofs.Compact.LowerLevelFields.Cost
public import HDHC.Proofs.Three.EllipsoidChange.Sample
public import HDHC.Proofs.Three.LongRecord.Inputs
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.Contraction
public import HDHC.Proofs.Walk.WalkProjection.Moments

/-!
# The two voltages of the change estimate as solutions with a load

The massive voltage `u` solves the equation with the load `-φ / t`, the adjoint solution `w` the one
with the data of the test and the load `g - w / t`; their source energies are at most `2 G₂` and `3
G₁`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.EllChange

variable {d n : ℕ}

section Samplewise

variable {U κ₀ c₁ t : ℝ} {k : ℕ} {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
  {m : Contact d n → ℝ}

theorem solvesLoaded_affineVolt (hd : 1 ≤ d) (ht : 1 ≤ t) (hA : IsNetworkField U c₁ κ₀ A H)
    (hm : IsSpeedMass c₁ k A H m) (p : Vec d) :
    SolvesLoaded U A m (affineVolt κ₀ t A m p) (fun y => -(t⁻¹ * affineCorr κ₀ t A m p y)) 0 0
      Set.univ := by
  obtain ⟨c, hc⟩ := (AffineResolvent.proof d hd).1 0
  refine ⟨fun z => by simp [IsZeroTotal], fun z _ a => ?_⟩
  rw [((hc n k U κ₀ c₁ c₁ A H m hA hm t ht).2 p (glue z a)).1]
  have h0 : glueSum (fun z' => A z' *ᵥ (0 : (Fin d → ℤ) → Terminal d n → ℝ) z' +
      (√U)⁻¹ • (0 : (Fin d → ℤ) → Terminal d n → ℝ) z') (glue z a) = 0 := by
    simp [glueSum]
  rw [h0]
  ring

theorem sourceEnergy_affineVolt_le (hd : 1 ≤ d) (ht : 1 ≤ t) (hA : IsNetworkField U c₁ κ₀ A H)
    (p : Vec d) (z : Fin d → ℤ) :
    sourceEnergy U t A m (affineVolt κ₀ t A m p) (fun y => -(t⁻¹ * affineCorr κ₀ t A m p y)) 0 0
      p z ≤ 2 * (localEnergy κ₀ t A m p z + t⁻¹ * vecNormSq p) := by
  have ht0 : 0 < t := by linarith
  have hq : unitPrice U (A z)ᵀ 0 0 = 0 :=
    CompactK12.unitPrice_zero_zero hd hA.one_le_U (hA.one_le_H z)
      (IsNetworkField.transpose hA |>.regular z)
  have hE : 0 ≤ cellE A z (affineVolt κ₀ t A m p) := (hA.regular z).isNetwork.energy_nonneg _
  have hp : 0 ≤ t⁻¹ * vecNormSq p := mul_nonneg (inv_nonneg.2 ht0.le) (vecNormSq_nonneg p)
  have h1 : (t * faceSum z fun y => m y * (-(t⁻¹ * affineCorr κ₀ t A m p y)) ^ 2) =
      t⁻¹ * faceSum z fun y => m y * affineCorr κ₀ t A m p y ^ 2 := by
    simp only [faceSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp
  have h2 : sourceEnergy U t A m (affineVolt κ₀ t A m p)
      (fun y => -(t⁻¹ * affineCorr κ₀ t A m p y)) 0 0 p z =
      cellE A z (affineVolt κ₀ t A m p) + unitPrice U (A z)ᵀ 0 0 +
        (t * faceSum z fun y => m y * (-(t⁻¹ * affineCorr κ₀ t A m p y)) ^ 2) +
        (t⁻¹ * faceSum z fun y => m y * affineCorr κ₀ t A m p y ^ 2) + t⁻¹ * vecNormSq p := rfl
  rw [h2, hq, h1, localEnergy]
  linarith

theorem solvesLoaded_adjoint (hd : 1 ≤ d) (ht : 0 < t) (hA : IsNetworkField U c₁ κ₀ A H)
    (hm : ∀ x, contactArea d n ≤ m x) {Y : CorrectedData d n} (h0 : ∀ z, IsZeroTotal (Y.k z))
    {B₀ : Finset (Fin d → ℤ)}
    (hB : ∀ z ∉ B₀, Y.l z = 0 ∧ Y.k z = 0 ∧ ∀ a, Y.g (z, a) = 0) :
    SolvesLoaded U (fun z => (A z)ᵀ) m (Y.adjoint κ₀ U t A m)
      (fun y => Y.g y - t⁻¹ * Y.adjoint κ₀ U t A m y) Y.l Y.k Set.univ := by
  classical
  refine ⟨h0, fun z _ a => ?_⟩
  have hW := AdjointObservation.isAdmissible_fieldWalk_transpose (m := m) GlobalNetwork.proof hd hA
    ht hm
  have hfin : (fun y => glueSum (fun z => (A z)ᵀ *ᵥ Y.l z + (√U)⁻¹ • Y.k z) y +
      m y * Y.g y).support.Finite := by
    have h1 := AdjointObservation.finite_support_glueSum (s := B₀)
      (F := fun z => (A z)ᵀ *ᵥ Y.l z + (√U)⁻¹ • Y.k z) fun z hz => by
        simp [(hB z hz).1, (hB z hz).2.1]
    refine (h1.union (B₀ ×ˢ (Finset.univ : Finset (FacePlace d n))).finite_toSet).subset
      fun y hy => ?_
    by_contra hc
    simp only [Set.mem_union, not_or, Function.mem_support, not_not, Finset.mem_coe,
      Finset.mem_product, Finset.mem_univ, and_true] at hc
    refine hy ?_
    change glueSum _ y + m y * Y.g (y.1, y.2) = 0
    rw [hc.1, (hB y.1 hc.2).2.2 y.2, mul_zero, add_zero]
  have h := (AdjointSolution.proof _ _ _ hW _ hfin).1 (glue z a)
  change (globalNet fun z => (A z)ᵀ).op (Y.adjoint κ₀ U t A m) (glue z a) +
    1 / t * m (glue z a) * Y.adjoint κ₀ U t A m (glue z a) = _ at h
  rw [eq_sub_of_add_eq h]
  ring

theorem sourceEnergy_adjoint_le (hA : IsNetworkField U c₁ κ₀ A H) (hm : ∀ x, 0 ≤ m x)
    (ht : 0 < t) {Y : CorrectedData d n} (h0 : ∀ z, IsZeroTotal (Y.k z)) (z : Fin d → ℤ) :
    sourceEnergy U t (fun z => (A z)ᵀ) m (Y.adjoint κ₀ U t A m)
      (fun y => Y.g y - t⁻¹ * Y.adjoint κ₀ U t A m y) Y.l Y.k 0 z ≤ 3 * Y.cost κ₀ U t A m z := by
  obtain ⟨w, hw⟩ : ∃ w, w = Y.adjoint κ₀ U t A m := ⟨_, rfl⟩
  have hQ := (price_nonneg hA hm ht h0 z).1
  have hE : 0 ≤ cellE A z w := (hA.regular z).isNetwork.energy_nonneg _
  have hG : 0 ≤ t * faceSum z fun y => m y * Y.g y ^ 2 :=
    mul_nonneg ht.le (faceSum_nonneg (fun x => mul_nonneg (hm x) (sq_nonneg _)) z)
  have h1 : (t * faceSum z fun y => m y * (Y.g y - t⁻¹ * w y) ^ 2) ≤
      2 * (t * faceSum z fun y => m y * Y.g y ^ 2) +
        2 * (t⁻¹ * faceSum z fun y => m y * w y ^ 2) := by
    simp only [faceSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have h2 : 0 ≤ t * (m (z, s) * (Y.g (z, s) + t⁻¹ * w (z, s)) ^ 2) :=
      mul_nonneg ht.le (mul_nonneg (hm _) (sq_nonneg _))
    have h3 : t⁻¹ * (m (z, s) * w (z, s) ^ 2) = t * (m (z, s) * (t⁻¹ * w (z, s)) ^ 2) := by
      field_simp
    rw [h3]
    linarith
  have h4 : sourceEnergy U t (fun z => (A z)ᵀ) m w (fun y => Y.g y - t⁻¹ * w y) Y.l Y.k 0 z =
      cellE A z w + unitPrice U (A z) (Y.l z) (Y.k z) +
        (t * faceSum z fun y => m y * (Y.g y - t⁻¹ * w y) ^ 2) +
        t⁻¹ * faceSum z fun y => m y * w y ^ 2 := by
    simp only [sourceEnergy, cellE_transpose, transpose_transpose]
    simp [vecDot, vecNormSq]
  have h5 : Y.cost κ₀ U t A m z = cellE A z w + (t⁻¹ * faceSum z fun y => m y * w y ^ 2) +
      (unitPrice U (A z) (Y.l z) (Y.k z) + t * faceSum z fun y => m y * Y.g y ^ 2) := by
    rw [hw]; rfl
  rw [← hw, h4, h5]
  linarith

end Samplewise

/-! ## The mean of `G₂` -/

/-- The second part of (a): `𝔼 G_{2,z} ≤ C_K e_t`. -/
theorem lintegral_localEnergy_le (d : ℕ) (s : WalkConst) (hd : 1 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S)
      (K U t : ℝ), 1 ≤ K → 1 ≤ U → U ≤ t → E.IsEnvironment s K U → ∀ (p : Vec d) (z : Fin d → ℤ),
      ∫⁻ x, ENNReal.ofReal (localEnergy E.rateBound t (E.field x) (E.mass x) p z +
          t⁻¹ * vecNormSq p) ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ C) * E.slopeEnergy p t := by
  obtain ⟨c, cq, h⟩ := AffineEnvironment.proof d s hd
  refine ⟨max c 0 + 1, by positivity, ?_⟩
  intro n S _ _ E K U t hK hU ht hE p z
  have ht0 : 0 < t := by linarith
  obtain ⟨h1, h2, h3, -, -, -, -, h8, -⟩ := h n S E K U hK hU hE p t (by linarith)
  have := hE.isProbabilityMeasure
  have hmE := W8.isMeasurableEnv hE
  have m1 : Measurable fun x => ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t x)) :=
    (hmE.cellE (v := fun x => E.volt p t x) (hmE.volt p t) 0).ennreal_ofReal
  have m2 : Measurable fun x => ENNReal.ofReal
      (faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2) :=
    (Finset.measurable_sum _ fun s _ => (hmE.mass _).mul
      ((hmE.corr p t _).pow_const 2)).ennreal_ofReal
  have e1 : ∫⁻ x, ENNReal.ofReal (localEnergy E.rateBound t (E.field x) (E.mass x) p z) ∂E.law ≤
      E.slopeEnergy p t := by
    refine (lintegral_mono_ae (g := fun x =>
      ENNReal.ofReal (cellE (E.field (shiftSample z x)) 0 (E.volt p t (shiftSample z x))) +
        ENNReal.ofReal t⁻¹ * ENNReal.ofReal (faceSum 0 fun y =>
          E.mass (shiftSample z x) y * E.corr p t (shiftSample z x) y ^ 2)) ?_).trans ?_
    · filter_upwards [W8.ae_localEnergy_shift hE p t h2 h3 z] with x hx
      rw [hx.1, hx.2, ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le)]
      exact ENNReal.ofReal_add_le
    · have m3 := m1.add (m2.const_mul (ENNReal.ofReal t⁻¹))
      refine (WalkW7.lintegral_comp_shift hE z m3).trans_le ?_
      refine ((lintegral_add_left m1 _).trans ?_).le
      rw [lintegral_const_mul _ m2]
      rfl
  have hb : 1 ≤ 2 * K := by linarith
  have e2 : ENNReal.ofReal (t⁻¹ * vecNormSq p) ≤
      ENNReal.ofReal ((2 * K) ^ max c 0) * E.slopeEnergy p t := by
    rw [ENNReal.ofReal_mul (inv_nonneg.2 ht0.le)]
    refine (mul_le_mul_right h8 _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h4 : t⁻¹ * U ≤ 1 := by rw [inv_mul_le_iff₀ ht0]; linarith
    calc t⁻¹ * ((2 * K) ^ c * U) = (t⁻¹ * U) * (2 * K) ^ c := by ring
      _ ≤ 1 * (2 * K) ^ c := by gcongr
      _ ≤ _ := by
        rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hb (le_max_left _ _)
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal (localEnergy E.rateBound t (E.field x) (E.mass x) p z) +
          ENNReal.ofReal (t⁻¹ * vecNormSq p)) ∂E.law :=
        lintegral_mono fun x => ENNReal.ofReal_add_le
    _ ≤ E.slopeEnergy p t + ENNReal.ofReal ((2 * K) ^ max c 0) * E.slopeEnergy p t := by
        rw [lintegral_add_left (hmE.localEnergy p t z).ennreal_ofReal, lintegral_const,
          measure_univ, mul_one]
        exact add_le_add e1 e2
    _ = ENNReal.ofReal (1 + (2 * K) ^ max c 0) * E.slopeEnergy p t := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
    _ ≤ _ := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h5 := Real.one_le_rpow hb (le_max_right c 0)
        rw [Real.rpow_add (by linarith), Real.rpow_one]
        nlinarith

end HDHC.EllChange
