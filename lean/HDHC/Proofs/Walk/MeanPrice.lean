module

public import HDHC.Statements.Walk.MeanPrice
public import HDHC.Proofs.Walk.MeanPrice.Matrices
public import HDHC.Proofs.Network.PriceDuality

/-!
# The mean price: proof

Target `HDHC.MeanPrice.Stmt`. It takes the statement of integration by parts `StationaryParts` as a
hypothesis.

The matrices are built in `MeanPrice/Matrices.lean` from the reciprocity of the forward and the
adjoint solutions. The pair `X_U` and the pair `X_U^♯` are stationary with the loads
`(p, q)` and `(T⁻¹(q - K p), T p + K T⁻¹(q - K p))`. On each cell the price of `X_U` is that of
`X_U^♯` and equals `2 E(u_+) + 2 E(u_-)`, so minimality follows from the duality of the price and
the mean of the pairing.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

open WalkW10 in
theorem MeanPrice.proof_of (hsp : StationaryParts.Stmt) : MeanPrice.Stmt := by
  intro d s c₀ hd n S _ _ E K U hK hU hE hS
  refine ⟨exists_unique_meanMatrix hsp hd hK hU hE hS, ?_⟩
  intro T Km hM p q u₁ u₂ hu₁ hu₂ h₁ h₂ G
  have hsU : (0 : ℝ) < √U := Real.sqrt_pos.2 (by linarith)
  have hTs : Tᵀ = T := posDef_transpose_eq hM.posDef
  set r : Vec d := q - Km *ᵥ p with hr
  set t : Vec d := T⁻¹ *ᵥ r with ht
  have hTt : T *ᵥ t = r := by
    rw [ht, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hM.posDef.isUnit),
      one_mulVec]
  have hp₁ : splitSlope T Km p q 1 = (1 / 2 : ℝ) • (p + t) := by
    rw [splitSlope, ← hr, ← ht, one_smul]
  have hp₂ : splitSlope T Km p q (-1) = (1 / 2 : ℝ) • (p - t) := by
    rw [splitSlope, ← hr, ← ht, neg_one_smul, sub_eq_add_neg]
  rw [hp₁] at hu₁
  rw [hp₂] at hu₂
  -- the two solutions as stationary pairs
  have hX₁ : IsStationaryPair E.law ((1 / 2 : ℝ) • (p + t)) u₁ h₁ := hu₁
  have hX₂ : IsStationaryPair E.law ((1 / 2 : ℝ) • (p - t)) u₂ h₂ := hu₂
  have hX : IsStationaryPair E.law p (u₁ + u₂) (h₁ - h₂) := by
    have h := isStationaryPair_add hX₁ (isStationaryPair_smul hX₂ 1 (-1))
    rw [one_smul, one_smul, neg_one_smul, ← sub_eq_add_neg] at h
    have he : (1 / 2 : ℝ) • (p + t) + (1 / 2 : ℝ) • (p - t) = p := by module
    rwa [he] at h
  have hXs : IsStationaryPair E.law t (u₁ - u₂) (h₁ + h₂) := by
    have h := isStationaryPair_add hX₁ (isStationaryPair_smul hX₂ (-1) 1)
    rw [one_smul, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
    have he : (1 / 2 : ℝ) • (p + t) - (1 / 2 : ℝ) • (p - t) = t := by module
    rwa [he] at h
  -- the mean currents
  have hJ₁ : ∫ x, cellMoment (h₁ x 0) ∂E.law = (T + Km) *ᵥ ((1 / 2 : ℝ) • (p + t)) :=
    hM.current _ _ hu₁
  have hJ₂ : ∫ x, cellMoment (h₂ x 0) ∂E.law = (T - Km) *ᵥ ((1 / 2 : ℝ) • (p - t)) :=
    hM.current_transpose _ _ hu₂
  have hI : ∀ (p : Vec d) (u : Sample d S → Contact d n → ℝ)
      (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ), IsStationaryPair E.law p u h →
      Integrable (fun x => cellMoment (h x 0)) E.law := by
    intro p u h hY
    have := hE.isProbabilityMeasure
    exact Integrable.of_eval fun i => integrable_cellMoment hY.current_sq i
  have hload : ∫ x, cellMoment ((h₁ - h₂) x 0) ∂E.law = q := by
    have h : (fun x => cellMoment ((h₁ - h₂) x 0)) =
        fun x => cellMoment (h₁ x 0) - cellMoment (h₂ x 0) := by
      funext x i
      simp [cellMoment, mul_sub, Finset.sum_sub_distrib]
    rw [h, integral_sub (hI _ _ _ hX₁) (hI _ _ _ hX₂), hJ₁, hJ₂]
    have h2 : (T + Km) *ᵥ ((1 / 2 : ℝ) • (p + t)) - (T - Km) *ᵥ ((1 / 2 : ℝ) • (p - t)) =
        T *ᵥ t + Km *ᵥ p := by
      simp only [mulVec_smul, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub]
      module
    rw [h2, hTt, hr, sub_add_cancel]
  have hJs : ∫ x, cellMoment ((h₁ + h₂) x 0) ∂E.law = T *ᵥ p + Km *ᵥ t := by
    have h : (fun x => cellMoment ((h₁ + h₂) x 0)) =
        fun x => cellMoment (h₁ x 0) + cellMoment (h₂ x 0) := by
      funext x i
      simp [cellMoment, mul_add, Finset.sum_add_distrib]
    rw [h, integral_add (hI _ _ _ hX₁) (hI _ _ _ hX₂), hJ₁, hJ₂]
    simp only [mulVec_smul, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub]
    module
  -- the values on one cell
  set e₁ : Sample d S → ℝ := fun x => cellE (E.field x) 0 (u₁ x) with he₁
  set e₂ : Sample d S → ℝ := fun x => cellE (E.field x) 0 (u₂ x) with he₂
  have hcell : ∀ᵐ x ∂E.law, IsNetwork (E.field x 0) ∧ IsIrreducible (E.field x 0) :=
    (ae_regular hE).mono fun x hx => hx 0
  have hnorm : ∀ x, (√U)⁻¹ • (h₁ - h₂) x 0 =
        E.field x 0 *ᵥ cellVolt (u₁ x) 0 - (E.field x 0)ᵀ *ᵥ cellVolt (u₂ x) 0 ∧
      (√U)⁻¹ • (h₁ + h₂) x 0 =
        E.field x 0 *ᵥ cellVolt (u₁ x) 0 + (E.field x 0)ᵀ *ᵥ cellVolt (u₂ x) 0 := by
    intro x
    have e1 : h₁ x 0 = √U • (E.field x 0 *ᵥ cellVolt (u₁ x) 0) := rfl
    have e2 : h₂ x 0 = √U • ((E.field x 0)ᵀ *ᵥ cellVolt (u₂ x) 0) := rfl
    simp only [Pi.sub_apply, Pi.add_apply, e1, e2, smul_sub, smul_add, inv_smul_smul₀ hsU.ne',
      and_self]
  have hprice : E.meanPrice U (u₁ + u₂) (h₁ - h₂) =
      ∫⁻ x, ENNReal.ofReal (√U * (2 * e₁ x + 2 * e₂ x)) ∂E.law := by
    refine lintegral_congr_ae (hcell.mono fun x hx => ?_)
    have h := (price_exchange_pair hx.1 hx.2 (cellVolt (u₁ x) 0) (cellVolt (u₂ x) 0)).2.2.1
    dsimp only
    rw [unitPrice, (hnorm x).1,
      show cellVolt ((u₁ + u₂) x) 0 = cellVolt (u₁ x) 0 + cellVolt (u₂ x) 0 from rfl, h]
    rfl
  have hsum : E.meanPrice U (u₁ + u₂) (h₁ - h₂) =
      2 * ENNReal.ofReal (√U) * (E.meanEnergy u₁ + E.transpose.meanEnergy u₂) := by
    have hm : Measurable fun x => ENNReal.ofReal (e₁ x) :=
      (measurable_cellE hE 0 hX₁.measurable_volt).ennreal_ofReal
    rw [hprice, meanEnergy_transpose, WalkEnv.meanEnergy, WalkEnv.meanEnergy,
      ← lintegral_add_left hm, ← lintegral_const_mul' _ _
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)]
    refine lintegral_congr_ae (hcell.mono fun x hx => ?_)
    have h1 : 0 ≤ e₁ x := hx.1.energy_nonneg _
    have h2 : 0 ≤ e₂ x := hx.1.energy_nonneg _
    dsimp only
    change _ = 2 * ENNReal.ofReal (√U) * (ENNReal.ofReal (e₁ x) + ENNReal.ofReal (e₂ x))
    rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  -- the energies
  have hE₁ := hM.energy E (Set.mem_insert _ _) _ _ hu₁
  have hE₂ := hM.energy E.transpose (Set.mem_insert_of_mem _ rfl) _ _ hu₂
  have halg : 2 * (((1 / 2 : ℝ) • (p + t)) ⬝ᵥ T *ᵥ ((1 / 2 : ℝ) • (p + t)) +
      ((1 / 2 : ℝ) • (p - t)) ⬝ᵥ T *ᵥ ((1 / 2 : ℝ) • (p - t))) = meanForm T Km p q := by
    have h1 : t ⬝ᵥ T *ᵥ t = r ⬝ᵥ T⁻¹ *ᵥ r := by rw [hTt, ← ht, dotProduct_comm]
    rw [meanForm, ← hr, ← h1]
    simp only [mulVec_smul, mulVec_add, mulVec_sub, dotProduct_smul, smul_dotProduct,
      dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, smul_eq_mul]
    ring
  have hnn₁ := posDef_form_nonneg hM.posDef ((1 / 2 : ℝ) • (p + t))
  have hnn₂ := posDef_form_nonneg hM.posDef ((1 / 2 : ℝ) • (p - t))
  have hmf : 0 ≤ meanForm T Km p q := by rw [← halg]; linarith
  have hG : 2 * ENNReal.ofReal (√U) * (E.meanEnergy u₁ + E.transpose.meanEnergy u₂) = G := by
    rw [mul_assoc, mul_add, ← hE₁, ← hE₂, ← ENNReal.ofReal_add hnn₁ hnn₂,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, halg]
  refine ⟨hX, hload, hsum.trans hG, hG, fun u h hY hq => ?_⟩
  obtain ⟨hint, hmean⟩ := pairing_mean hsp hd hK hU hE hY hXs
  have hval : ∫ x, pairPairing (cellVolt (u x) 0) (h x 0) (cellVolt ((u₁ - u₂) x) 0)
      ((h₁ + h₂) x 0) ∂E.law = meanForm T Km p q := by
    rw [hmean, hq, hJs]
    have hsk : p ⬝ᵥ Km *ᵥ t = -((Km *ᵥ p) ⬝ᵥ t) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hM.skew, neg_mulVec, neg_dotProduct]
    have h1 : ∀ a b : Vec d, vecDot a b = a ⬝ᵥ b := fun _ _ => rfl
    rw [meanForm, ← hr, ← ht, h1, h1, dotProduct_add, hsk, hr, sub_dotProduct]
    ring
  refine ⟨hval, ?_⟩
  -- minimality
  have hb : E.meanPrice U (u₁ + u₂) (h₁ - h₂) = G := hsum.trans hG
  have hbm : Measurable fun x => ENNReal.ofReal (√U * (2 * e₁ x + 2 * e₂ x)) :=
    ((((measurable_cellE hE 0 hX₁.measurable_volt).const_mul 2).add
      ((measurable_cellE hE 0 hX₂.measurable_volt).const_mul 2)).const_mul _).ennreal_ofReal
  have hpt : ∀ᵐ x ∂E.law, ENNReal.ofReal (2 * pairPairing (cellVolt (u x) 0) (h x 0)
        (cellVolt ((u₁ - u₂) x) 0) ((h₁ + h₂) x 0)) ≤
      ENNReal.ofReal (√U * unitPrice U (E.field x 0) (cellVolt (u x) 0) (h x 0)) +
        ENNReal.ofReal (√U * (2 * e₁ x + 2 * e₂ x)) := by
    filter_upwards [hcell, hY.isCurrentField] with x hx hc
    obtain ⟨-, hz, -, hpr⟩ := price_exchange_pair hx.1 hx.2 (cellVolt (u₁ x) 0)
      (cellVolt (u₂ x) 0)
    have hzh : IsZeroTotal ((√U)⁻¹ • h x 0) := by
      have := hc.1 0
      simp only [IsZeroTotal, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at this ⊢
      rw [this, mul_zero]
    have hdual := PriceDuality.proof (Terminal d n) (E.field x 0) hx.1 hx.2
      (cellVolt (u x) 0) _ hzh
    set f := cellVolt (u x) 0 with hf
    set v := cellVolt (u₁ x) 0 - cellVolt (u₂ x) 0 with hv
    set k := E.field x 0 *ᵥ cellVolt (u₁ x) 0 + (E.field x 0)ᵀ *ᵥ cellVolt (u₂ x) 0 with hk
    have hCS := hdual.2.2.2 v k hz
    have hQ := hdual.1
    have hQs : price (E.field x 0) v k = 2 * e₁ x + 2 * e₂ x := hpr
    have hQs0 : 0 ≤ 2 * e₁ x + 2 * e₂ x := by
      have h1 : 0 ≤ e₁ x := hx.1.energy_nonneg _
      have h2 : 0 ≤ e₂ x := hx.1.energy_nonneg _
      linarith
    rw [hQs] at hCS
    have hJ : pairPairing f (h x 0) (cellVolt ((u₁ - u₂) x) 0) ((h₁ + h₂) x 0) =
        √U * pairPairing f ((√U)⁻¹ • h x 0) v k := by
      have e1 : (h₁ + h₂) x 0 = √U • k := by
        rw [hk, ← (hnorm x).2, smul_inv_smul₀ hsU.ne']
      rw [show cellVolt ((u₁ - u₂) x) 0 = v from rfl, e1, pairPairing, pairPairing,
        dotProduct_smul, smul_dotProduct]
      simp only [smul_eq_mul]
      rw [mul_add, mul_inv_cancel_left₀ hsU.ne']
    set Q := price (E.field x 0) f ((√U)⁻¹ • h x 0) with hQdef
    set J := pairPairing f ((√U)⁻¹ • h x 0) v k
    have hAM : 2 * J ≤ Q + (2 * e₁ x + 2 * e₂ x) := by
      refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (add_nonneg hQ hQs0))
      nlinarith [sq_nonneg (Q - (2 * e₁ x + 2 * e₂ x))]
    have h1 : unitPrice U (E.field x 0) f (h x 0) = Q := rfl
    rw [h1, ← ENNReal.ofReal_add (mul_nonneg hsU.le hQ) (mul_nonneg hsU.le hQs0), hJ]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hAM hsU.le
    linarith
  have h2G : G + G ≤ E.meanPrice U u h + G := by
    calc G + G = ENNReal.ofReal (∫ x, 2 * pairPairing (cellVolt (u x) 0) (h x 0)
          (cellVolt ((u₁ - u₂) x) 0) ((h₁ + h₂) x 0) ∂E.law) := by
          rw [integral_const_mul, hval, two_mul, ENNReal.ofReal_add hmf hmf]
      _ ≤ ∫⁻ x, ENNReal.ofReal (2 * pairPairing (cellVolt (u x) 0) (h x 0)
          (cellVolt ((u₁ - u₂) x) 0) ((h₁ + h₂) x 0)) ∂E.law :=
          ofReal_integral_le (hint.const_mul 2)
      _ ≤ ∫⁻ x, (ENNReal.ofReal (√U * unitPrice U (E.field x 0) (cellVolt (u x) 0) (h x 0)) +
            ENNReal.ofReal (√U * (2 * e₁ x + 2 * e₂ x))) ∂E.law := lintegral_mono_ae hpt
      _ = E.meanPrice U u h + G := by
          rw [lintegral_add_right _ hbm, ← hprice, hb]
          rfl
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2G

end HDHC
