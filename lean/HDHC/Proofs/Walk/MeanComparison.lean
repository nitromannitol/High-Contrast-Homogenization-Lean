module

public import HDHC.Statements.Walk.MeanComparison
public import HDHC.Statements.Walk.UnitPriceBounds
public import HDHC.Proofs.Walk.MeanPrice
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Comparison of the mean matrices: proof

Target `HDHC.MeanComparison.Stmt`. It takes the statements of integration by parts `StationaryParts`
and of the price bounds `UnitPriceBounds` as hypotheses.

The flat pair of load `b` has a mean price at most `(2K)^c |b|²`, which gives the upper bound by
minimality. The lower bound pairs `X_U` with the flat pair of load `(q, p)`: the mean of the
pairing is `|b|²`, and the duality of the price is used with a weight, so that no Cauchy-Schwarz
for integrals is needed. The bounds for the matrices are read off from the loads `(a, K a)`,
`(a, 0)` and `(0, q)`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

namespace WalkW10

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst}
  {K U c₀ : ℝ}

theorem cellVolt_flat (p : Vec d) :
    cellVolt (fun y : Contact d n => vecDot p y.point) 0 = cellFlatVolt p := by
  funext a
  have h0 : (intVec (0 : Fin d → ℤ)) = 0 := by funext i; simp [intVec]
  simp only [cellVolt, cellFlatVolt, glue_point, h0, zero_add]

theorem hasLipBound_cellFlatVolt (p : Vec d) :
    HasLipBound (cellFlatVolt p : Terminal d n → ℝ) √(vecNormSq p) := by
  intro x y
  have h : cellFlatVolt p x - cellFlatVolt p y = ∑ i, p i * (x.point - y.point) i := by
    simp only [cellFlatVolt, vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hp : vecNormSq p = ∑ i, p i ^ 2 := by simp only [vecNormSq, vecDot, sq]
  have hz : vecNormSq (x.point - y.point) = ∑ i, (x.point - y.point) i ^ 2 := by
    simp only [vecNormSq, vecDot, sq]
  have hp0 : 0 ≤ vecNormSq p := hp ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [h, eucDist, ← Real.sqrt_mul hp0]
  refine Real.abs_le_sqrt ?_
  rw [hp, hz]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem vecNormSq_nonneg' (p : Vec d) : 0 ≤ vecNormSq p := by
  simp only [vecNormSq, vecDot]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The price of the flat data on one cell. -/
theorem flat_price_le {c : ℝ}
    (hb : ∀ (ℓ h : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b → IsZeroTotal h →
      ∀ (A : CellMap d n) (H : ℝ), 1 ≤ H → IsRegularCellMap U s.c H A →
        unitPrice U A ℓ h ≤ c * H ^ c * (b ^ 2 + currentNormSq h))
    (p q : Vec d) {A : CellMap d n} {H : ℝ} (hH : 1 ≤ H) (hA : IsRegularCellMap U s.c H A) :
    unitPrice U A (cellFlatVolt p) (flatCurrent q) ≤
      c * H ^ c * (vecNormSq p + 2 * vecNormSq q) := by
  have h := hb (cellFlatVolt p) (flatCurrent q) _ (Real.sqrt_nonneg _)
    (hasLipBound_cellFlatVolt p) (sum_flatCurrent q) A H hH hA
  rwa [Real.sq_sqrt (vecNormSq_nonneg' p), currentNormSq_flatCurrent] at h

/-- The mean of the bound for the price of the flat data. -/
theorem lintegral_weight_le (hE : E.IsEnvironment s K U) {c N C : ℝ} (hc : 1 ≤ c) (hN : 0 ≤ N)
    (hC : c * (2 * K) ^ s.cH c * N ≤ C) :
    ∫⁻ x, ENNReal.ofReal (c * E.weights x 0 ^ c * N) ∂E.law ≤ ENNReal.ofReal C := by
  have hc0 : 0 ≤ c := by linarith
  have h1 : ∀ᵐ x ∂E.law, ENNReal.ofReal (c * E.weights x 0 ^ c * N) =
      ENNReal.ofReal (c * N) * ENNReal.ofReal (E.weights x 0) ^ c := by
    filter_upwards [hE.isNetworkField] with x hx
    have hH : 0 ≤ E.weights x 0 := zero_le_one.trans (hx.one_le_H 0)
    rw [ENNReal.ofReal_rpow_of_nonneg hH hc0, ← ENNReal.ofReal_mul (mul_nonneg hc0 hN)]
    congr 1
    ring
  rw [lintegral_congr_ae h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (hE.moment c hc) _).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hc0 hN)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hC)
  ring

/-- The pair `X_U` of a load, with its mean price and its minimality. -/
theorem exists_meanPair [StandardBorelSpace S] (hsp : StationaryParts.Stmt) (hd : 1 ≤ d)
    (hK : 1 ≤ K) (hU : 1 ≤ U) (hE : E.IsEnvironment s K U) (hS : E.HasSolutions K U c₀)
    {T Km : Mat d} (hM : E.IsMeanMatrix U T Km) (p q : Vec d) :
    ∃ u h, IsStationaryPair E.law p u h ∧ ∫ x, cellMoment (h x 0) ∂E.law = q ∧
      E.meanPrice U u h = ENNReal.ofReal (meanForm T Km p q) ∧
      ∀ u' h', IsStationaryPair E.law p u' h' → ∫ x, cellMoment (h' x 0) ∂E.law = q →
        ENNReal.ofReal (meanForm T Km p q) ≤ E.meanPrice U u' h' := by
  obtain ⟨u₁, hu₁, -⟩ := hS E (Set.mem_insert _ _) (splitSlope T Km p q 1)
  obtain ⟨u₂, hu₂, -⟩ := hS E.transpose (Set.mem_insert_of_mem _ rfl) (splitSlope T Km p q (-1))
  obtain ⟨h1, h2, h3, -, h5⟩ :=
    (MeanPrice.proof_of hsp d s c₀ hd n S E K U hK hU hE hS).2 T Km hM p q u₁ u₂ hu₁ hu₂
  exact ⟨_, _, h1, h2, h3, fun u' h' hY hq => (h5 u' h' hY hq).2⟩

theorem meanForm_nonneg {T Km : Mat d} (hT : T.PosDef) (p q : Vec d) : 0 ≤ meanForm T Km p q :=
  add_nonneg (posDef_form_nonneg hT p) (posDef_form_nonneg hT.inv _)

/-- The order of two positive matrices is reversed by the inverses. -/
theorem form_le_of_inv_le {T T₂ : Mat d} (hT : T.PosDef) (hT₂ : T₂.PosDef) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ q : Vec d, q ⬝ᵥ T⁻¹ *ᵥ q ≤ κ * (q ⬝ᵥ T₂⁻¹ *ᵥ q)) (a : Vec d) :
    a ⬝ᵥ T₂ *ᵥ a ≤ κ * (a ⬝ᵥ T *ᵥ a) := by
  set q := T₂ *ᵥ a with hq
  have h1 : T₂⁻¹ *ᵥ q = a := by
    rw [hq, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hT₂.isUnit), one_mulVec]
  have h2 : T⁻¹ *ᵥ (T *ᵥ a) = a := by
    rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hT.isUnit), one_mulVec]
  have h3 := posDef_form_nonneg hT.inv (q - κ • (T *ᵥ a))
  have h4 : (T *ᵥ a) ⬝ᵥ T⁻¹ *ᵥ q = a ⬝ᵥ q := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, posDef_transpose_eq hT, h2]
  have h5 : q ⬝ᵥ a = a ⬝ᵥ q := dotProduct_comm _ _
  have h6 : (T *ᵥ a) ⬝ᵥ a = a ⬝ᵥ T *ᵥ a := dotProduct_comm _ _
  simp only [mulVec_sub, mulVec_smul, h2, sub_dotProduct, dotProduct_sub, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, h4, h5, h6] at h3
  have h7 := h q
  rw [h1, h5] at h7
  refine le_of_mul_le_mul_left ?_ hκ
  nlinarith

/-- One level of a comparison of prices gives the comparison of the mean prices. -/
theorem meanPrice_le_of_unitPrice_le {E₂ : WalkEnv d n S} (hlaw : E₂.law = E.law) {Z κ : ℝ}
    (hZ : 0 < Z) (hκ : 0 ≤ κ) {u : Sample d S → Contact d n → ℝ}
    {h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ} (hc : ∀ᵐ x ∂E.law, IsCurrentField (h x))
    (hcmp : ∀ᵐ x ∂E.law, ∀ v k : Terminal d n → ℝ, IsZeroTotal k →
      unitPrice U (E.field x 0) v k ≤ κ * unitPrice Z (E₂.field x 0) v k) :
    E.meanPrice U u h ≤ ENNReal.ofReal (κ * (√U / √Z)) * E₂.meanPrice Z u h := by
  have hsZ : (0 : ℝ) < √Z := Real.sqrt_pos.2 hZ
  rw [WalkEnv.meanPrice, WalkEnv.meanPrice, hlaw,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hc, hcmp] with x hx hx'
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_left (hx' _ _ (hx.1 0)) (Real.sqrt_nonneg U)).trans (le_of_eq ?_)
  field_simp

end WalkW10

open WalkW10 in
theorem MeanComparison.proof_of (hsp : StationaryParts.Stmt) (hup : UnitPriceBounds.Stmt) :
    MeanComparison.Stmt := by
  intro d s c₀ hd
  obtain ⟨c', hc', hb⟩ := hup d s.c hd
  set c : ℝ := max (s.cH c') 0 + 3 * c' with hcdef
  refine ⟨c, fun n S _ _ E K U hK hU hE hS T Km hM => ?_⟩
  have := hE.isProbabilityMeasure
  have hsU : (0 : ℝ) < √U := Real.sqrt_pos.2 (by linarith)
  have hsq : √U * √U = U := Real.mul_self_sqrt (by linarith)
  have h2K : (0 : ℝ) < 2 * K := by linarith
  set C : ℝ := (2 * K) ^ c with hC
  have hC0 : 0 < C := Real.rpow_pos_of_pos h2K c
  have hneg : (2 * K) ^ (-c) = C⁻¹ := Real.rpow_neg h2K.le c
  have hCbig : 2 * c' * (2 * K) ^ s.cH c' ≤ C := by
    have h1 : 2 * c' ≤ (2 * K) ^ (3 * c') := by
      refine le_trans ?_ (Real.rpow_le_rpow zero_le_two (show 2 ≤ 2 * K by linarith)
        (by linarith))
      rw [Real.rpow_def_of_pos two_pos]
      refine le_trans ?_ (Real.add_one_le_exp _)
      nlinarith [Real.log_two_gt_d9]
    have h2 : (2 * K) ^ s.cH c' ≤ (2 * K) ^ max (s.cH c') 0 :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
    rw [hC, hcdef, Real.rpow_add h2K, mul_comm ((2 * K) ^ max (s.cH c') 0)]
    exact mul_le_mul h1 h2 (Real.rpow_nonneg h2K.le _) (Real.rpow_nonneg h2K.le _)
  -- the flat data
  have hflat : ∀ p q : Vec d, ∀ᵐ x ∂E.law,
      unitPrice U (E.field x 0) (cellFlatVolt p) (flatCurrent q) ≤
        c' * E.weights x 0 ^ c' * (vecNormSq p + 2 * vecNormSq q) := by
    intro p q
    filter_upwards [hE.isNetworkField] with x hx
    exact flat_price_le (s := s) (fun ℓ h b hb0 hl hz A H hH hA =>
      (hb n U H hU hH A hA).2.2.2 ℓ h b hb0 hl hz) p q (hx.one_le_H 0) (hx.regular 0)
  have hweight : ∀ p q : Vec d,
      ∫⁻ x, ENNReal.ofReal (c' * E.weights x 0 ^ c' * (vecNormSq p + 2 * vecNormSq q)) ∂E.law ≤
        ENNReal.ofReal (C * (vecNormSq p + vecNormSq q)) := by
    intro p q
    have hp := vecNormSq_nonneg' p
    have hq := vecNormSq_nonneg' q
    refine lintegral_weight_le hE hc' (by linarith) ?_
    have hr : 0 ≤ c' * (2 * K) ^ s.cH c' :=
      mul_nonneg (by linarith) (Real.rpow_nonneg h2K.le _)
    calc c' * (2 * K) ^ s.cH c' * (vecNormSq p + 2 * vecNormSq q)
        ≤ 2 * c' * (2 * K) ^ s.cH c' * (vecNormSq p + vecNormSq q) := by nlinarith
      _ ≤ C * (vecNormSq p + vecNormSq q) := mul_le_mul_of_nonneg_right hCbig (by linarith)
  have hHm : Measurable fun x : Sample d S => E.weights x 0 :=
    hE.measurable_weight.comp (measurable_pi_apply 0)
  -- (6.22), the bounds of the form at one level
  have hone : ∀ p q : Vec d,
      C⁻¹ * (vecNormSq p + vecNormSq q) / U ≤ meanForm T Km p q / √U ∧
        meanForm T Km p q / √U ≤ C * (vecNormSq p + vecNormSq q) := by
    intro p q
    have hp := vecNormSq_nonneg' p
    have hq := vecNormSq_nonneg' q
    have hG := meanForm_nonneg (Km := Km) hM.posDef p q
    obtain ⟨u, h, hX, hload, hprice, hmin⟩ := exists_meanPair hsp hd hK hU hE hS hM p q
    set G := meanForm T Km p q with hGdef
    set N := vecNormSq p + vecNormSq q with hN
    constructor
    swap
    · have h1 := hmin _ _ (isStationaryPair_flat (Q := E.law) (n := n) p q) (by
        rw [integral_const, probReal_univ, one_smul, cellMoment_flatCurrent])
      have h2 : E.meanPrice U (fun _ y => vecDot p y.point) (fun _ _ => flatCurrent q) ≤
          ENNReal.ofReal (√U) * ENNReal.ofReal (C * N) := by
        refine le_trans ?_ (mul_le_mul_right (hweight p q) _)
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, WalkEnv.meanPrice]
        refine lintegral_mono_ae ((hflat p q).mono fun x hx => ?_)
        rw [← ENNReal.ofReal_mul hsU.le, cellVolt_flat]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hx hsU.le)
      have h3 := h1.trans h2
      rw [← ENNReal.ofReal_mul hsU.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
      rw [div_le_iff₀ hsU]
      linarith
    · have hY := isStationaryPair_flat (Q := E.law) (n := n) q p
      obtain ⟨hint, hmean⟩ := pairing_mean hsp hd hK hU hE hX hY
      rw [hload, integral_const, probReal_univ, one_smul, cellMoment_flatCurrent] at hmean
      have hNv : vecDot p p + vecDot q q = N := rfl
      rw [hNv] at hmean
      set t : ℝ := √U * C with ht
      have ht0 : 0 < t := mul_pos hsU hC0
      set g : Sample d S → ℝ≥0∞ := fun x => ENNReal.ofReal (√U / (2 * t)) *
        ENNReal.ofReal (c' * E.weights x 0 ^ c' * (vecNormSq q + 2 * vecNormSq p)) with hg
      have hgm : Measurable g :=
        (((((hHm.pow_const c').const_mul c').mul_const _).ennreal_ofReal).const_mul _)
      have h1 : ENNReal.ofReal N ≤
          ENNReal.ofReal (t / 2) * E.meanPrice U u h + ∫⁻ x, g x ∂E.law := by
        rw [← hmean, WalkEnv.meanPrice, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_add_right _ hgm]
        refine (ofReal_integral_le hint).trans (lintegral_mono_ae ?_)
        filter_upwards [hE.isNetworkField, hX.isCurrentField, hflat q p] with x hx hcf hf
        have hn := (hx.regular 0).isNetwork
        have hi := (hx.regular 0).isIrreducible
        have hz : ∀ k : Terminal d n → ℝ, IsZeroTotal k → IsZeroTotal ((√U)⁻¹ • k) := by
          intro k hk
          simp only [IsZeroTotal, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hk ⊢
          rw [hk, mul_zero]
        have hd1 := PriceDuality.proof (Terminal d n) (E.field x 0) hn hi (cellVolt (u x) 0) _
          (hz _ (hcf.1 0))
        have hd2 := PriceDuality.proof (Terminal d n) (E.field x 0) hn hi (cellFlatVolt q) _
          (hz _ (sum_flatCurrent p))
        have hCS := hd1.2.2.2 (cellFlatVolt q) _ (hz _ (sum_flatCurrent p))
        set Q := price (E.field x 0) (cellVolt (u x) 0) ((√U)⁻¹ • h x 0) with hQ
        set Q' := price (E.field x 0) (cellFlatVolt q) ((√U)⁻¹ • flatCurrent p) with hQ'
        set J := pairPairing (cellVolt (u x) 0) ((√U)⁻¹ • h x 0) (cellFlatVolt q)
          ((√U)⁻¹ • flatCurrent p) with hJ
        have hQ0 : 0 ≤ Q := hd1.1
        have hQ'0 : 0 ≤ Q' := hd2.1
        have hJ' : pairPairing (cellVolt (u x) 0) (h x 0)
            (cellVolt (fun y => vecDot q y.point) 0) (flatCurrent p) = √U * J := by
          rw [cellVolt_flat, hJ, pairPairing, pairPairing, dotProduct_smul, smul_dotProduct]
          simp only [smul_eq_mul]
          rw [mul_add, mul_inv_cancel_left₀ hsU.ne', mul_inv_cancel_left₀ hsU.ne']
        have hAM : 2 * J ≤ t * Q + Q' / t := by
          have h0 : 0 ≤ t * Q + Q' / t :=
            add_nonneg (mul_nonneg ht0.le hQ0) (div_nonneg hQ'0 ht0.le)
          have h4 : (t * Q) * (Q' / t) = Q * Q' := by field_simp
          refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ h0)
          nlinarith [sq_nonneg (t * Q - Q' / t)]
        have h5 : unitPrice U (E.field x 0) (cellVolt (u x) 0) (h x 0) = Q := rfl
        have h6 : Q' ≤ c' * E.weights x 0 ^ c' * (vecNormSq q + 2 * vecNormSq p) := hf
        rw [h5, hg]
        dsimp only
        have h7 : 0 ≤ t / 2 * (√U * Q) := mul_nonneg (by positivity) (mul_nonneg hsU.le hQ0)
        have h8 : 0 ≤ √U / (2 * t) *
            (c' * E.weights x 0 ^ c' * (vecNormSq q + 2 * vecNormSq p)) :=
          mul_nonneg (by positivity) (hQ'0.trans h6)
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ t / 2),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ √U / (2 * t)), ← ENNReal.ofReal_add h7 h8,
          hJ']
        refine ENNReal.ofReal_le_ofReal ?_
        have h9 := mul_le_mul_of_nonneg_left hAM (show 0 ≤ √U / 2 by positivity)
        have h10 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ √U / (2 * t) by positivity)
        have h11 : √U / 2 * (t * Q + Q' / t) = t / 2 * (√U * Q) + √U / (2 * t) * Q' := by
          field_simp
        linarith
      have h2 : ∫⁻ x, g x ∂E.law ≤ ENNReal.ofReal (√U / (2 * t)) * ENNReal.ofReal (C * N) := by
        have h3 := hweight q p
        rw [add_comm (vecNormSq q) (vecNormSq p), ← hN] at h3
        rw [hg, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right h3 _
      have h3 := h1.trans (add_le_add le_rfl h2)
      have h4 : 0 ≤ t / 2 * G := mul_nonneg (by positivity) hG
      have h5 : 0 ≤ √U / (2 * t) * (C * N) :=
        mul_nonneg (by positivity) (mul_nonneg hC0.le (by positivity))
      rw [hprice, ← ENNReal.ofReal_mul (by positivity : 0 ≤ t / 2),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ √U / (2 * t)), ← ENNReal.ofReal_add h4 h5,
        ENNReal.ofReal_le_ofReal_iff (add_nonneg h4 h5)] at h3
      have h6 : √U / (2 * t) * (C * N) = N / 2 := by
        rw [ht]; field_simp
      rw [h6, ht] at h3
      have h7 : N / U = N / C / √U / √U * C := by
        rw [div_div (N / C), hsq]; field_simp
      rw [inv_mul_eq_div, div_le_div_iff₀ (by linarith) hsU, div_mul_eq_mul_div, div_le_iff₀ hC0]
      have h8 := mul_le_mul_of_nonneg_left (show N ≤ √U * C * G by linarith) hsU.le
      linear_combination h8 + (C * G) * hsq
  refine ⟨fun p q => by rw [hneg]; exact hone p q, fun a => ?_, ?_⟩
  · have hz : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
    have h1 : meanForm T Km a (Km *ᵥ a) = a ⬝ᵥ T *ᵥ a := by
      simp [meanForm]
    have h2 : a ⬝ᵥ T *ᵥ a ≤ meanForm T Km a 0 :=
      le_add_of_nonneg_right (posDef_form_nonneg hM.posDef.inv _)
    have h3 := (hone a (Km *ᵥ a)).1
    have h4 := (hone a 0).2
    rw [h1] at h3
    rw [hz, add_zero] at h4
    have ha := vecNormSq_nonneg' a
    have hKa := vecNormSq_nonneg' (Km *ᵥ a)
    have h5 : C⁻¹ * (vecNormSq a + vecNormSq (Km *ᵥ a)) ≤ √U * (a ⬝ᵥ T *ᵥ a) := by
      rw [div_le_div_iff₀ (by linarith) hsU] at h3
      refine le_of_mul_le_mul_right ?_ hsU
      linear_combination h3 - (a ⬝ᵥ T *ᵥ a) * hsq
    have hCi : 0 ≤ C⁻¹ := (inv_pos.2 hC0).le
    refine ⟨?_, ?_, ?_⟩
    · rw [hneg]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hKa) hCi).trans h5
    · rw [div_le_iff₀ hsU] at h4
      have h6 := mul_le_mul_of_nonneg_left (h2.trans h4) hsU.le
      linear_combination h6 + (C * vecNormSq a) * hsq
    · have h6 := (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (a := vecNormSq (Km *ᵥ a)) ha) hCi).trans h5
      rwa [inv_mul_le_iff₀ hC0] at h6
  intro E₂ Z c₄ hZ hZU hc₄ hE₂ hlaw hS₂ hcmp T₂ Km₂ hM₂
  have hsZ : (0 : ℝ) < √Z := Real.sqrt_pos.2 (by linarith)
  have hZq : √Z * √Z = Z := Real.mul_self_sqrt (by linarith)
  have hc0 : 0 < c₄ := by linarith
  have hUZ : 0 < c₄ * (U / Z) := mul_pos hc0 (div_pos (by linarith) (by linarith))
  have hform : ∀ p q : Vec d,
      meanForm T Km p q / √U ≤ c₄ * (meanForm T₂ Km₂ p q / √Z) ∧
        meanForm T₂ Km₂ p q / √Z ≤ c₄ * (U / Z) * (meanForm T Km p q / √U) := by
    intro p q
    have hG := meanForm_nonneg (Km := Km) hM.posDef p q
    have hG₂ := meanForm_nonneg (Km := Km₂) hM₂.posDef p q
    obtain ⟨u, h, hX, hload, hprice, hmin⟩ := exists_meanPair hsp hd hK hU hE hS hM p q
    obtain ⟨u', h', hX', hload', hprice', hmin'⟩ :=
      exists_meanPair hsp hd hK hZ hE₂ hS₂ hM₂ p q
    rw [hlaw] at hX' hload'
    constructor
    · have h1 := (hmin u' h' hX' hload').trans (meanPrice_le_of_unitPrice_le (U := U) (Z := Z)
        hlaw (by linarith) hc0.le hX'.isCurrentField
        (hcmp.mono fun x hx v k hk => (hx v k hk).1))
      rw [hprice', ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hG₂)] at h1
      rw [div_le_iff₀ hsU]
      refine h1.trans (le_of_eq ?_)
      ring
    · have h1 := (hmin' u h (by rwa [hlaw]) (by rwa [hlaw])).trans
        (meanPrice_le_of_unitPrice_le (E := E₂) (E₂ := E) (U := Z) (Z := U) (κ := c₄ * (U / Z))
          hlaw.symm (by linarith) hUZ.le (by rw [hlaw]; exact hX.isCurrentField)
          (by rw [hlaw]; exact hcmp.mono fun x hx v k hk => (hx v k hk).2))
      rw [hprice, ← ENNReal.ofReal_mul (mul_nonneg hUZ.le (by positivity)),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hUZ.le (by positivity)) hG)] at h1
      rw [div_le_iff₀ hsZ]
      refine h1.trans (le_of_eq ?_)
      ring
  refine ⟨hform, fun a => ?_⟩
  have h0 : ∀ (T Km : Mat d) (q : Vec d), meanForm T Km 0 q = q ⬝ᵥ T⁻¹ *ᵥ q := by
    intro T Km q
    simp [meanForm]
  constructor
  · have h1 := form_le_of_inv_le hM.posDef hM₂.posDef (κ := c₄ * (√U / √Z))
      (mul_pos hc0 (div_pos hsU hsZ)) (fun q => by
        have h2 := (hform 0 q).1
        rw [h0, h0, div_le_iff₀ hsU] at h2
        refine h2.trans (le_of_eq ?_)
        ring) a
    refine (mul_le_mul_of_nonneg_left h1 hsZ.le).trans (le_of_eq ?_)
    field_simp
  · have h1 := form_le_of_inv_le hM₂.posDef hM.posDef (κ := c₄ * (U / Z) * (√Z / √U))
      (mul_pos hUZ (div_pos hsZ hsU)) (fun q => by
        have h2 := (hform 0 q).2
        rw [h0, h0, div_le_iff₀ hsZ] at h2
        refine h2.trans (le_of_eq ?_)
        ring) a
    refine (mul_le_mul_of_nonneg_left h1 hsU.le).trans (le_of_eq ?_)
    field_simp

end HDHC
