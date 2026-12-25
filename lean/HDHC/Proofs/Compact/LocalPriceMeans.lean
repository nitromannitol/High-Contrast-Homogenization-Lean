module

public import HDHC.Proofs.Compact.LocalPriceMeans.Pointwise
public import HDHC.Proofs.Compact.FieldBounds
public import HDHC.Proofs.Compact.LocalPrices
public import HDHC.Proofs.Exterior.Costs
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.ConstantMono
public import HDHC.Statements.Compact.LocalPriceMeans

/-!
# `LocalPriceMeans`: expected prices of the first terms

Target `LocalPriceMeans.Stmt`.

In one sample the two centered prices are bounded by `LocalPrices.Stmt`. The energies of the
minimizing pair with a weight come from the weighted clause of `DEC`, through the uniqueness of
the differences of a solution and stationarity; the areas and the local fluxes from
`FieldBounds.Stmt`; the weights from their moments.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.K9

open CubeQ1

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

theorem measurable_shiftSample (z : Fin d → ℤ) :
    Measurable (shiftSample z : Sample d S → Sample d S) :=
  Measurable.of_eval fun z' => measurable_pi_apply (z' + z)

/-! ## Weights -/

section Env

variable {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

theorem ae_one_le_weights (hE : E.IsEnvironment s K U) :
    ∀ᵐ x ∂E.law, ∀ z, 1 ≤ E.weights x z :=
  hE.isNetworkField.mono fun _ hx z => hx.one_le_H z

theorem lintegral_comp_shift (hE : E.IsEnvironment s K U) (z : Fin d → ℤ)
    {f : Sample d S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (shiftSample z x) ∂E.law = ∫⁻ x, f x ∂E.law := by
  conv_rhs => rw [← hE.stationary z]
  exact (lintegral_map hf (measurable_shiftSample z)).symm

theorem measurable_weights_rpow (hE : E.IsEnvironment s K U) (y : Fin d → ℤ) (a : ℝ) :
    Measurable fun x => ENNReal.ofReal (E.weights x y ^ a) :=
  ENNReal.measurable_ofReal.comp
    ((hE.measurable_weight.comp (measurable_pi_apply y)).pow_const a)

theorem lintegral_weights_le (hE : E.IsEnvironment s K U) {a : ℝ} (ha : 1 ≤ a)
    (y : Fin d → ℤ) : ∫⁻ x, ENNReal.ofReal (E.weights x y ^ a) ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ s.cH a) := by
  have h1 : (fun x => ENNReal.ofReal (E.weights x y ^ a)) =
      fun x => ENNReal.ofReal (E.weights (shiftSample y x) 0 ^ a) := by
    funext x
    have : E.weights (shiftSample y x) 0 = E.weights x y := by
      simp only [WalkEnv.weights, shiftSample, zero_add]
    rw [this]
  rw [h1, lintegral_comp_shift hE y (measurable_weights_rpow hE 0 a)]
  refine le_of_eq_of_le (lintegral_congr_ae ?_) (hE.moment a ha)
  filter_upwards [ae_one_le_weights hE] with x hx
  exact (ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans (hx 0)) (by linarith)).symm

theorem measurable_nearWeight (hE : E.IsEnvironment s K U) (k : ℕ) :
    Measurable (E.nearWeight k) := by
  have h : ∀ t : Finset (Fin d → ℤ),
      Measurable fun x => t.sup fun z => ENNReal.ofReal (E.weights x z) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert z t _ ih =>
      simp only [Finset.sup_insert]
      exact (ENNReal.measurable_ofReal.comp
        (hE.measurable_weight.comp (measurable_pi_apply z))).sup ih
  exact h _

omit [MeasurableSpace S] in
theorem energy_eq_of_diff {X : Type*} [Fintype X] {Λ : Matrix X X ℝ} (hn : IsNetwork Λ)
    {f g : X → ℝ} (h : ∀ a b, f a - f b = g a - g b) : energy Λ f = energy Λ g := by
  rw [hn.energy_eq, hn.energy_eq]
  simp only [h]

/-- The energy of a solution on a cell with a weight of a cell nearby, from the weighted clause
of `DEC`. -/
theorem lintegral_weight_cellE_le [StandardBorelSpace S] (hE : E.IsEnvironment s K U)
    (hd : 1 ≤ d) (hK : 1 ≤ K) (hU : 1 ≤ U) {T₀ a C₀ δ₁ : ℝ} {cw : ℝ → ℝ → ℕ → ℝ → ℝ}
    {p : Vec d} {u w : Sample d S → Contact d n → ℝ} (hu : E.IsSolution U p u)
    (hw : IsDecayVoltage E K U T₀ a C₀ δ₁ cw p w) {r δ : ℝ} (ha : 0 < a) (hr : 1 ≤ r)
    (hδ : 0 < δ) {r₀ : ℕ} {z y : Fin d → ℤ} (hy : y ∈ latticeBox r₀ z) :
    ∫⁻ x, ENNReal.ofReal (E.weights x y ^ r) * ENNReal.ofReal (cellE (E.field x) z (u x))
        ∂E.law ≤ lossFactor K U (cw (a / 2) r r₀ δ) δ * E.meanEnergy u := by
  have huniq := (StationaryCancellation.proof d s hd n S E K U hK hU hE).2 p u w hu
    hw.isSolution
  have hcell : ∀ᵐ x ∂E.law, ∀ z', cellE (E.field x) z' (u x) = cellE (E.field x) z' (w x) := by
    filter_upwards [huniq, hE.isNetworkField] with x hx hn z'
    exact energy_eq_of_diff (hn.regular z').isNetwork fun _ _ => hx _ _
  have hmean : E.meanEnergy w = E.meanEnergy u := by
    refine lintegral_congr_ae ?_
    filter_upwards [hcell] with x hx
    rw [hx 0]
  set f : Sample d S → ℝ≥0∞ := fun x =>
    E.nearWeight r₀ x ^ r * ENNReal.ofReal (cellE (E.field x) 0 (w x)) with hf
  have hfm : Measurable f :=
    ((measurable_nearWeight hE r₀).pow_const r).mul (ENNReal.measurable_ofReal.comp
      (WalkW10.measurable_cellE hE 0 hw.isSolution.measurable_volt))
  have hbound : ∫⁻ x, f x ∂E.law ≤ lossFactor K U (cw (a / 2) r r₀ δ) δ * E.meanEnergy w :=
    (hw.weighted (a / 2) r δ r₀ (half_pos ha) (half_lt_self ha) hr hδ).2
  rw [hmean] at hbound
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_comp_shift hE z hfm).le.trans hbound)
  filter_upwards [hcell, ae_one_le_weights hE, hw.isSolution.volt_diff z, hE.isNetworkField]
    with x hx hH hv hn
  have hyz : y - z ∈ latticeBox r₀ (0 : Fin d → ℤ) := by
    refine (mem_latticeBox_iff _ _ _).2 fun i => ?_
    have := (mem_latticeBox_iff _ _ _).1 hy i
    simpa using this
  have hwt : E.weights (shiftSample z x) (y - z) = E.weights x y := by
    simp only [WalkEnv.weights, shiftSample, sub_add_cancel]
  have h1 : ENNReal.ofReal (E.weights x y ^ r) ≤ E.nearWeight r₀ (shiftSample z x) ^ r := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans (hH y)) (by linarith), ← hwt]
    exact ENNReal.rpow_le_rpow (Finset.le_sup
      (f := fun z' => ENNReal.ofReal (E.weights (shiftSample z x) z')) hyz) (by linarith)
  have h2 : cellE (E.field (shiftSample z x)) 0 (w (shiftSample z x)) =
      cellE (E.field x) z (w x) := by
    have hfld : E.field (shiftSample z x) 0 = E.field x z := by
      simp only [WalkEnv.field, shiftSample, zero_add]
    have hglue : ∀ b : Terminal d n, shiftContact z (glue 0 b) = glue z b := fun b => by
      simp only [shiftContact, glue]
      split_ifs
      · rw [zero_add]
      · rw [zero_sub, sub_eq_add_neg, add_comm]
    rw [cellE, cellE, hfld]
    refine energy_eq_of_diff (hn.regular z).isNetwork fun b b' => ?_
    have := hv (glue 0 b) (glue 0 b')
    rwa [hglue, hglue] at this
  rw [hx z, hf]
  simp only
  rw [h2]
  exact mul_le_mul_left h1 _

end Env

/-! ## Measurability of a centered price -/

theorem aemeasurable_centered (hd : 1 ≤ d) {V : CellEnv d S} {c : ℝ} {F : Level d n S}
    (hF : IsLevel V c F) (hwt : Measurable V.weight) (z z' : Fin d → ℤ) (r : ℝ)
    {ℓ q : Sample d S → Terminal d n → ℝ} (hℓ : ∀ a, Measurable fun x => ℓ x a)
    (hq : ∀ a, Measurable fun x => q x a) :
    AEMeasurable (fun x => ENNReal.ofReal (V.weight (x z') ^ r *
      centeredPrice F.U (F.field x z) (ℓ x) (q x))) V.law := by
  have hq' : ∀ a, Measurable fun x => centerCurrent (q x) a := fun a => by
    unfold centerCurrent
    exact (hq a).sub (((Finset.measurable_fun_sum _ fun b _ => hq b).const_mul _).div_const _)
  refine ⟨fun x => ENNReal.ofReal (V.weight (x z') ^ r * ((√F.U)⁻¹ * priceForm (F.net (x z))
    (ℓ x, centerCurrent (q x)) (ℓ x, centerCurrent (q x)))), ?_, ?_⟩
  · refine ENNReal.measurable_ofReal.comp
      (((hwt.comp (measurable_pi_apply z')).pow_const r).mul (Measurable.const_mul ?_ _))
    exact measurable_priceForm (fun i j => (hF.measurable_net i j).comp (measurable_pi_apply z))
      hℓ hq' hℓ hq'
  · filter_upwards [hF.isNetwork] with x hx
    rw [centeredPrice, F.unitPrice_field,
      price_eq_priceForm (hx z).1 (hx z).2 _ (isZeroTotal_centerCurrent hd _)]

/-! ## The amounts of the shift -/

theorem measurable_shiftAmount {ρ θ : Vec d → ℝ} (hρ : IsBump ρ)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (c : Vec d) {H : Sample d S → Terminal d n → ℝ}
    (hH : ∀ a, Measurable fun x => H x a) (z w : Fin d → ℤ) :
    Measurable fun x => shiftAmount ρ θ c (H x) z w := by
  set I : Terminal d n → Vec d → ℝ := fun a y =>
    ∫ t in (0 : ℝ)..1, ρ (intVec w + y - intVec z - t • a.point) with hI
  have hIc : ∀ a, Continuous (I a) := by
    intro a
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact hρ.contDiff.continuous.comp (((continuous_const.add continuous_fst).sub
      continuous_const).sub (continuous_snd.smul continuous_const))
  have hg : ∀ a : Terminal d n, Continuous fun y => vecDot a.point (vecGrad θ (intVec w + y)) := by
    intro a
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact (contDiff_partial hθ i).continuous.comp (continuous_const.add continuous_id)
  have hint : ∀ a : Terminal d n, IntegrableOn
      (fun y => I a y * vecDot a.point (vecGrad θ (intVec w + y))) (closedCell d) := fun a =>
    ((hIc a).mul (hg a)).continuousOn.integrableOn_compact (isCompact_closedCell (d := d))
  have e : (fun x => shiftAmount ρ θ c (H x) z w) = fun x => ∑ a, (H x a - flatCurrent c a) *
      ∫ y in closedCell d, I a y * vecDot a.point (vecGrad θ (intVec w + y)) := by
    funext x
    have e1 : ∀ y, vecDot (cellFlux ρ c (H x) z (intVec w + y)) (vecGrad θ (intVec w + y)) =
        ∑ a, (H x a - flatCurrent c a) *
          (I a y * vecDot a.point (vecGrad θ (intVec w + y))) := by
      intro y
      simp only [vecDot, cellFlux, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, hI]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
    simp only [shiftAmount, e1]
    rw [integral_finsetSum _ fun a _ => (hint a).const_mul _]
    exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
  rw [e]
  exact Finset.measurable_fun_sum _ fun a _ => ((hH a).sub_const _).mul_const _

theorem rpow_mul_rpow_le_add {A B p q t : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (h : p + q ≤ t) : A ^ p * B ^ q ≤ A ^ t + B ^ t := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have ht : 0 ≤ t := by linarith
  rcases le_total A B with hab | hab
  · calc A ^ p * B ^ q ≤ B ^ p * B ^ q :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hA0.le hab hp)
            (Real.rpow_nonneg hB0.le _)
      _ = B ^ (p + q) := (Real.rpow_add hB0 _ _).symm
      _ ≤ B ^ t := Real.rpow_le_rpow_of_exponent_le hB h
      _ ≤ A ^ t + B ^ t := le_add_of_nonneg_left (Real.rpow_nonneg hA0.le _)
  · calc A ^ p * B ^ q ≤ A ^ p * A ^ q :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB0.le hab hq)
            (Real.rpow_nonneg hA0.le _)
      _ = A ^ (p + q) := (Real.rpow_add hA0 _ _).symm
      _ ≤ A ^ t := Real.rpow_le_rpow_of_exponent_le hA h
      _ ≤ A ^ t + B ^ t := le_add_of_nonneg_right (Real.rpow_nonneg hB0.le _)

end HDHC.K9

namespace HDHC

open K9

theorem LocalPriceMeans.proof : LocalPriceMeans.Stmt := by
  intro d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ₁ ρ χ hρ hχ r₀ r δ hr hδ
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have : NeZero d := ⟨by omega⟩
  obtain ⟨cP, hcP, hLP⟩ := LocalPrices.proof d (max 1 s.c) hd1 (le_max_left _ _)
  obtain ⟨cm, hcomp⟩ := MeanComparison.proof d s C₀ hd1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = max (r + 2 * cP) 1 := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := ht ▸ le_max_right _ _
  have htr : r + 2 * cP ≤ t := ht ▸ le_max_left _ _
  obtain ⟨p₁, -, hFB⟩ := FieldBounds.proof d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ₁
  obtain ⟨CF, hCF, hbounds⟩ := hFB ρ hρ 0 (r₀ + 3) t δ (by linarith) hδ
  obtain ⟨CT, hCT⟩ : ∃ CT : ℝ,
      CT = max (max (cw (a / 2) t r₀ δ) CF) (cm + s.cH t) := ⟨_, rfl⟩
  have hCT0 : 0 ≤ CT := hCT ▸ hCF.trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨K1, hK1d⟩ : ∃ K1 : ℝ, K1 = 8 * cP ^ 2 * (1 + d) ^ 2 * d ^ 3 := ⟨_, rfl⟩
  obtain ⟨K2, hK2d⟩ : ∃ K2 : ℝ,
      K2 = cP * (16 * d ^ 4 + 2 * (2 * d * (5 ^ d * d) ^ 2 * 7 ^ d)) := ⟨_, rfl⟩
  have hcP0 : 0 ≤ cP := by linarith
  have hK10 : 0 ≤ K1 := by rw [hK1d]; positivity
  have hK20 : 0 ≤ K2 := by rw [hK2d]; positivity
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ : ℝ, κ = 8 * K1 := ⟨_, rfl⟩
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ : ℝ, κ = 2 * (1 + 7 ^ d) * K2 := ⟨_, rfl⟩
  have hκ₁0 : 0 ≤ κ₁ := by rw [hκ₁]; positivity
  have hκ₂0 : 0 ≤ κ₂ := by rw [hκ₂]; positivity
  refine ⟨κ₁ + κ₂ + CT, by positivity, ?_⟩
  intro n S _ _ V K hn hK F m κ₀ T₀ hm hT1 hTM hDEC b u₁ u₂ hb hu k L K' w Θ θ hw hΘ hθ z z'
    hz' X θ' first second
  have hF := hm.level
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hK1 : 1 ≤ K := hK.le
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have hE := hm.environment
  have hmwt : Measurable V.weight := hm.cellEnv.measurable_weight
  have hw0 : 0 < w := (Real.sqrt_pos.2 hU0).trans_le hw
  have hz0 : z ∈ latticeBox r₀ z := (mem_latticeBox_iff _ _ _).2 fun i => by simp
  have hnet : ∀ᵐ x ∂V.law, ∀ y, 1 ≤ V.weight (x y) ∧
      IsRegularCellMap F.U (max 1 s.c) (V.weight (x y)) (F.field x y) := by
    filter_upwards [hm.environment.isNetworkField] with x hx y
    exact ⟨hx.one_le_H y, (hx.regular y).mono_const hU0.le (hx.one_le_H y) (le_max_right _ _)⟩
  have hsol : (F.walkEnv V m κ₀).HasSolutions K F.U C₀ := fun E' hE' p => by
    obtain ⟨v, hv⟩ := hDEC E' hE' p
    exact ⟨v, hv.isSolution, hv.slope_le⟩
  -- the load
  have hload : vecNormSq b.1 + vecNormSq b.2 ≤ (2 * K) ^ cm * F.U := by
    obtain ⟨h1, -, -⟩ := hcomp n S (F.walkEnv V m κ₀) K F.U hK1 hU hE hsol F.T F.Km
      (Level.isMeanMatrix_walkEnv hF.isMeanMatrix m κ₀)
    have h : (2 * K) ^ (-cm) * (vecNormSq b.1 + vecNormSq b.2) / F.U ≤ F.form b := (h1 b.1 b.2).1
    rw [hb, div_le_iff₀ hU0, one_mul, Real.rpow_neg (by linarith),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by linarith) cm)] at h
    exact h
  have ha0 := vecNormSq_nonneg b.1
  have hc0' := vecNormSq_nonneg b.2
  -- measurability
  have hmu₁ : ∀ y, Measurable fun x => u₁ x y := hu.forward.measurable_volt
  have hmu₂ : ∀ y, Measurable fun x => u₂ x y := hu.adjoint.measurable_volt
  have hmv : ∀ y, Measurable fun x => (u₁ x + u₂ x) y := fun y => (hmu₁ y).add (hmu₂ y)
  have hmH : ∀ y e, Measurable fun x => pairCurrent F (u₁ x) (u₂ x) x y e := by
    intro y e
    have h : (fun x => pairCurrent F (u₁ x) (u₂ x) x y e) = fun x =>
        (F.bareEnv V).physCurrent F.U u₁ x y e -
          (F.bareEnv V).transpose.physCurrent F.U u₂ x y e :=
      funext fun x => congrFun (smul_sub (√F.U) _ _) e
    rw [h]
    exact (hu.forward.measurable_current y e).sub (hu.adjoint.measurable_current y e)
  have hmg : ∀ y (e : Terminal d n), Measurable fun x => (u₁ x + u₂ x) (glue y e) -
      vecDot b.1 (glue y e).point - potential b.1 (u₁ x + u₂ x) (intVec y) := fun y e =>
    ((hmv _).sub_const _).sub (measurable_potential b.1 (v := fun x => u₁ x + u₂ x) hmv _)
  -- the pieces of the field bounds
  obtain ⟨A, hA⟩ : ∃ A : (Fin d → ℤ) → Sample d S → ℝ,
      A = fun y x => areaNormSq fun e : Terminal d n => (u₁ x + u₂ x) (glue y e) -
        vecDot b.1 (glue y e).point - potential b.1 (u₁ x + u₂ x) (intVec y) := ⟨_, rfl⟩
  obtain ⟨Φs, hΦs⟩ : ∃ Φs : (Fin d → ℤ) → Sample d S → ℝ≥0∞,
      Φs = fun y x => fluxSup ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x y) y := ⟨_, rfl⟩
  have hA0 : ∀ y x, 0 ≤ A y x := fun y x => by
    rw [hA]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (contactArea_pos d n).le (sq_nonneg _)
  have hmA : ∀ y, Measurable (A y) := fun y => by
    rw [hA]
    unfold areaNormSq
    exact Finset.measurable_fun_sum _ fun e _ => ((hmg y e).norm.pow_const 2).const_mul _
  have hmΦ : ∀ y, Measurable (Φs y) := fun y => by
    rw [hΦs]
    refine Measurable.iSup fun k => ENNReal.measurable_ofReal.comp
      (continuous_vecNormSq.measurable.comp ?_)
    unfold cellFlux
    refine Finset.measurable_fun_sum _ fun e _ => Measurable.smul_const ?_ _
    exact ((hmH y e).sub_const _).mul_const _
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin d → ℤ) → Sample d S → ℝ≥0∞,
      Y = fun y x => ENNReal.ofReal (A y x) + Φs y x := ⟨_, rfl⟩
  have hmY : ∀ y, Measurable (Y y) := fun y => by
    rw [hY]
    exact (ENNReal.measurable_ofReal.comp (hmA y)).add (hmΦ y)
  obtain ⟨P, hP⟩ : ∃ P : (Fin d → ℤ) → Sample d S → ℝ≥0∞,
      P = fun y x => ENNReal.ofReal (V.weight (x y) ^ t) := ⟨_, rfl⟩
  have hmP : ∀ y, Measurable (P y) := fun y => by
    rw [hP]
    exact measurable_weights_rpow hE y t
  -- expectations
  have hIP : ∀ y, ∫⁻ x, P y x ∂V.law ≤ ENNReal.ofReal ((2 * K) ^ s.cH t) := fun y => by
    rw [hP]
    exact lintegral_weights_le hE ht1 y
  have hIY : ∀ y y1, y ∈ latticeBox (r₀ + 3) y1 →
      ∫⁻ x, P y x * Y y1 x ∂V.law ≤ lossFactor K F.U CF δ * ENNReal.ofReal F.U := by
    intro y y1 hy
    obtain ⟨-, -, hbd⟩ := hbounds n S V K hn hK F m κ₀ T₀ hm hT1 hTM hDEC b u₁ u₂ hb hu
    refine le_trans (lintegral_mono fun x => ?_) (hbd Fin.elim0 y1 y hy).1
    rw [hP, hY, hA, hΦs]
    refine mul_le_mul_right ?_ _
    refine add_le_add (le_add_left le_rfl) ?_
    refine (fluxSup_le_iSup _ _ _ _).trans (iSup_mono fun v => ?_)
    have e : coordDeriv 1 Fin.elim0 (cellFlux ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x y1) y1) v =
        cellFlux ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x y1) y1 v := by
      simp [coordDeriv, iteratedFDeriv_zero_apply]
    rw [e]
  have hcell : ∀ y, y ∈ latticeBox r₀ z →
      ∫⁻ x, P y x * ENNReal.ofReal (cellE (F.field x) z (u₁ x)) ∂V.law ≤
          lossFactor K F.U (cw (a / 2) t r₀ δ) δ ∧
        ∫⁻ x, P y x * ENNReal.ofReal (cellE (F.field x) z (u₂ x)) ∂V.law ≤
          lossFactor K F.U (cw (a / 2) t r₀ δ) δ := by
    intro y hy
    -- the mean energies are at most one
    have hQ := minPair_price (V := V) MeanPrice.proof hK1 hF hE hsol hu (0 : Fin d → ℤ)
    have hsum : ∀ᵐ x ∂V.law, ∀ y', unitPrice F.U (F.field x y') (cellVolt (u₁ x + u₂ x) y')
        (pairCurrent F (u₁ x) (u₂ x) x y') =
        2 * cellE (F.field x) y' (u₁ x) + 2 * cellE (F.field x) y' (u₂ x) := by
      filter_upwards [hnet] with x hx y'
      have hsU : 0 < √F.U := Real.sqrt_pos.2 hU0
      obtain ⟨-, -, h, -⟩ := WalkW10.price_exchange_pair (hx y').2.isNetwork
        (hx y').2.isIrreducible (cellVolt (u₁ x) y') (cellVolt (u₂ x) y')
      have e : pairCurrent F (u₁ x) (u₂ x) x y' = √F.U •
          (F.field x y' *ᵥ cellVolt (u₁ x) y' - (F.field x y')ᵀ *ᵥ cellVolt (u₂ x) y') := rfl
      rw [unitPrice, e, smul_smul, inv_mul_cancel₀ hsU.ne', one_smul]
      exact h
    have hone : ∀ v : Sample d S → Contact d n → ℝ,
        (∀ᵐ x ∂V.law, cellE (F.field x) 0 (v x) ≤ unitPrice F.U (F.field x 0)
          (cellVolt (u₁ x + u₂ x) 0) (pairCurrent F (u₁ x) (u₂ x) x 0)) →
        ∫⁻ x, ENNReal.ofReal (cellE (F.field x) 0 (v x)) ∂V.law ≤ 1 := by
      intro v hv
      refine le_trans (lintegral_mono_ae (hv.mono fun x hx => ENNReal.ofReal_le_ofReal hx)) ?_
      rw [hQ.2, hb, ENNReal.ofReal_one]
    have hE1 : (F.walkEnv V m κ₀).meanEnergy u₁ ≤ 1 := by
      refine hone u₁ ?_
      filter_upwards [hsum, hnet] with x hx hx2
      have h1 : 0 ≤ cellE (F.field x) 0 (u₁ x) := (hx2 0).2.isNetwork.energy_nonneg _
      have h2 : 0 ≤ cellE (F.field x) 0 (u₂ x) := (hx2 0).2.isNetwork.energy_nonneg _
      rw [hx 0]
      linarith
    have hE2 : (F.walkEnv V m κ₀).transpose.meanEnergy u₂ ≤ 1 := by
      rw [WalkW10.meanEnergy_transpose]
      refine hone u₂ ?_
      filter_upwards [hsum, hnet] with x hx hx2
      have h1 : 0 ≤ cellE (F.field x) 0 (u₁ x) := (hx2 0).2.isNetwork.energy_nonneg _
      have h2 : 0 ≤ cellE (F.field x) 0 (u₂ x) := (hx2 0).2.isNetwork.energy_nonneg _
      rw [hx 0]
      linarith
    have hET : (F.walkEnv V m κ₀).transpose.IsEnvironment s K F.U :=
      (EnvironmentTranspose.proof d n s S _ K F.U hE).1
    obtain ⟨v₁, hv₁⟩ := hDEC (F.walkEnv V m κ₀) (Set.mem_insert _ _)
      (splitSlope F.T F.Km b.1 b.2 1)
    obtain ⟨v₂, hv₂⟩ := hDEC (F.walkEnv V m κ₀).transpose (Set.mem_insert_of_mem _ rfl)
      (splitSlope F.T F.Km b.1 b.2 (-1))
    rw [hP]
    constructor
    · refine (lintegral_weight_cellE_le hE hd1 hK1 hU hu.forward hv₁ ha ht1 hδ hy).trans ?_
      exact mul_le_of_le_one_right' hE1
    · have h := lintegral_weight_cellE_le hET hd1 hK1 hU hu.adjoint hv₂ ha ht1 hδ hy
      refine le_trans (le_of_eq (lintegral_congr fun x => ?_))
        (h.trans (mul_le_of_le_one_right' hE2))
      exact congrArg (fun e => ENNReal.ofReal (V.weight (x y) ^ t) * ENNReal.ofReal e)
        (WalkW10.cellE_transpose (F.field x) z (u₂ x)).symm
  -- the constants
  have hloss : ∀ c' : ℝ, c' ≤ CT → lossFactor K F.U c' δ ≤ lossFactor K F.U CT δ :=
    fun c' h => lossFactor_mono hK1 hU h le_rfl
  have hDl : lossFactor K F.U (cw (a / 2) t r₀ δ) δ ≤ lossFactor K F.U CT δ :=
    hloss _ (hCT ▸ (le_max_left _ _).trans (le_max_left _ _))
  have hFl : lossFactor K F.U CF δ ≤ lossFactor K F.U CT δ :=
    hloss _ (hCT ▸ (le_max_right _ _).trans (le_max_left _ _))
  have hCl : ENNReal.ofReal ((2 * K) ^ cm) * ENNReal.ofReal ((2 * K) ^ s.cH t) ≤
      lossFactor K F.U CT δ := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _), ← Real.rpow_add (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (Real.rpow_le_rpow_of_exponent_le h2K (hCT ▸ le_max_right _ _)).trans ?_
    exact le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _)
      (Real.one_le_rpow hU hδ.le)
  have habs : ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₁ + κ₂ →
      ENNReal.ofReal κ * lossFactor K F.U CT δ ≤ lossFactor K F.U (κ₁ + κ₂ + CT) δ := by
    intro κ hκ h
    refine (mul_le_mul_left (ofReal_le_lossFactor (C := κ) hK1 hU) _).trans ?_
    rw [lossFactor_mul hK1 hU, zero_add, max_eq_left hκ]
    exact lossFactor_mono hK1 hU (by linarith) le_rfl
  have hbox : ∀ y, y = z ∨ y = z' → y ∈ latticeBox r₀ z := fun y h => by
    rcases h with rfl | rfl
    exacts [hz0, hz']
  have hW : ∀ x, (∀ y, 1 ≤ V.weight (x y)) → ∀ q : ℝ, 0 ≤ q → q ≤ 2 * cP →
      ENNReal.ofReal (V.weight (x z') ^ r * V.weight (x z) ^ q) ≤ P z x + P z' x := by
    intro x hx q hq0 hq
    have h := rpow_mul_rpow_le_add (hx z') (hx z) hr hq0 (t := t) (by linarith)
    rw [hP]
    simp only
    have h0 : ∀ y, 0 ≤ V.weight (x y) ^ t := fun y =>
      Real.rpow_nonneg (zero_le_one.trans (hx y)) _
    rw [← ENNReal.ofReal_add (h0 _) (h0 _)]
    exact ENNReal.ofReal_le_ofReal (h.trans_eq (add_comm _ _))
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  -- the first price: measurability
  · refine aemeasurable_centered hd1 hF hmwt z z' r
      (ℓ := fun x y => θ' y * ((X x).v (glue z y) - (X x).cellValue z))
      (q := fun x y => θ' y * (X x).H z y) (fun e => ?_) (fun e => (hmH z e).const_mul _)
    refine ((hmv _).sub ?_).const_mul _
    exact (measurable_potential b.1 (v := fun x => u₁ x + u₂ x) hmv (intVec z)).const_add
      (vecDot b.1 (intVec z))
  -- the first price: expectation
  · have hpt : ∀ᵐ x ∂V.law, first x ≤ ENNReal.ofReal (K1 * Θ ^ 2) * ((P z x + P z' x) *
        (ENNReal.ofReal (cellE (F.field x) z (u₁ x)) +
          ENNReal.ofReal (cellE (F.field x) z (u₂ x)) +
          Y z x * ENNReal.ofReal F.U⁻¹ + ENNReal.ofReal ((2 * K) ^ cm))) := by
      filter_upwards [hnet] with x hx
      have hH := (hx z).1
      have hreg := (hx z).2
      obtain ⟨-, -, h3⟩ := hLP n F.U (V.weight (x z)) hU hH (F.field x z) hreg
      set f₁ := cellVolt (u₁ x) z with hf₁
      set f₂ := cellVolt (u₂ x) z with hf₂
      set g : Terminal d n → ℝ := fun e => (u₁ x + u₂ x) (glue z e) -
        vecDot b.1 (glue z e).point - potential b.1 (u₁ x + u₂ x) (intVec z) with hg
      have hvf : (fun e => (X x).v (glue z e) - (X x).cellValue z) =
          fun e => (f₁ + f₂) e + -(X x).cellValue z := by
        funext e
        rw [← sub_eq_add_neg]
        rfl
      have hvg : (fun e => (X x).v (glue z e) - (X x).cellValue z) = g + cellFlatVolt b.1 := by
        funext e
        have e1 : (X x).cellValue z =
            vecDot b.1 (intVec z) + potential b.1 (u₁ x + u₂ x) (intVec z) := rfl
        have e2 : vecDot b.1 (glue z e).point = vecDot b.1 (intVec z) + vecDot b.1 e.point := by
          rw [glue_point]
          simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        have e3 : (X x).v (glue z e) = (u₁ x + u₂ x) (glue z e) := rfl
        change _ = ((u₁ x + u₂ x) (glue z e) - vecDot b.1 (glue z e).point -
          potential b.1 (u₁ x + u₂ x) (intVec z)) + vecDot b.1 e.point
        rw [e1, e2, e3]
        ring
      have hfp := first_price_le hd1 hreg.isNetwork hreg.isIrreducible hcP hU hH h3 hθ hρ hw
        hΘ (intVec z) b.1 f₁ f₂ g _ _ hvf hvg
      have eA : areaNormSq g = A z x := by rw [hA]
      have hf1 : energy (F.field x z) f₁ = cellE (F.field x) z (u₁ x) := rfl
      have hf2 : energy (F.field x z) f₂ = cellE (F.field x) z (u₂ x) := rfl
      rw [eA, hf1, hf2] at hfp
      set E1 := cellE (F.field x) z (u₁ x) with hE1
      set E2 := cellE (F.field x) z (u₂ x) with hE2
      have hE10 : 0 ≤ E1 := hreg.isNetwork.energy_nonneg _
      have hE20 : 0 ≤ E2 := hreg.isNetwork.energy_nonneg _
      have hAU : 0 ≤ A z x / F.U := div_nonneg (hA0 _ _) hU0.le
      have haU : vecNormSq b.1 / F.U ≤ (2 * K) ^ cm := by
        rw [div_le_iff₀ hU0]
        linarith
      set R := E1 + E2 + A z x / F.U + (2 * K) ^ cm with hR
      have hcm0 : 0 ≤ (2 * K) ^ cm := Real.rpow_nonneg (by linarith) _
      have hR0 : 0 ≤ R := by rw [hR]; linarith
      have hH0 : 0 ≤ V.weight (x z) := zero_le_one.trans hH
      have h1 : first x ≤ ENNReal.ofReal (K1 * Θ ^ 2) *
          (ENNReal.ofReal (V.weight (x z') ^ r * V.weight (x z) ^ (2 * cP)) *
            ENNReal.ofReal R) := by
        have hW0 : 0 ≤ V.weight (x z') ^ r := Real.rpow_nonneg (zero_le_one.trans (hx z').1) _
        have hHc : 0 ≤ V.weight (x z) ^ (2 * cP) := Real.rpow_nonneg hH0 _
        rw [← ENNReal.ofReal_mul (mul_nonneg hW0 hHc),
          ← ENNReal.ofReal_mul (mul_nonneg hK10 (sq_nonneg _))]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 := hfp.trans (mul_le_mul_of_nonneg_left (show
          E1 + E2 + A z x / F.U + vecNormSq b.1 / F.U ≤ R by rw [hR]; linarith)
          (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg Θ)) hHc))
        refine (mul_le_mul_of_nonneg_left h2 hW0).trans_eq ?_
        rw [hK1d]
        ring
      refine h1.trans (mul_le_mul_right (mul_le_mul' (hW x (fun y => (hx y).1) _
        (by linarith) le_rfl) ?_) _)
      rw [hR, ENNReal.ofReal_add (by linarith) hcm0, ENNReal.ofReal_add (by linarith) hAU,
        ENNReal.ofReal_add hE10 hE20]
      refine add_le_add (add_le_add le_rfl ?_) le_rfl
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (hA0 _ _), hY]
      exact mul_le_mul_left le_self_add _
    have hint : ∀ y, y = z ∨ y = z' → ∫⁻ x, P y x *
        (ENNReal.ofReal (cellE (F.field x) z (u₁ x)) +
          ENNReal.ofReal (cellE (F.field x) z (u₂ x)) +
          Y z x * ENNReal.ofReal F.U⁻¹ + ENNReal.ofReal ((2 * K) ^ cm)) ∂V.law ≤
        4 * lossFactor K F.U CT δ := by
      intro y hy
      have hy' := hbox y hy
      have m1 : Measurable fun x => P y x * ENNReal.ofReal (cellE (F.field x) z (u₁ x)) :=
        (hmP y).mul (ENNReal.measurable_ofReal.comp (WalkW10.measurable_cellE hE z hmu₁))
      have m2 : Measurable fun x => P y x * ENNReal.ofReal (cellE (F.field x) z (u₂ x)) :=
        (hmP y).mul (ENNReal.measurable_ofReal.comp (WalkW10.measurable_cellE hE z hmu₂))
      have m3 : Measurable fun x => P y x * Y z x * ENNReal.ofReal F.U⁻¹ :=
        ((hmP y).mul (hmY z)).mul_const _
      simp only [mul_add, ← mul_assoc (P y _) (Y z _)]
      rw [lintegral_add_left ((m1.fun_add m2).fun_add m3), lintegral_add_left (m1.fun_add m2),
        lintegral_add_left m1, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      have i3 : (∫⁻ x, P y x * Y z x ∂V.law) * ENNReal.ofReal F.U⁻¹ ≤
          lossFactor K F.U CT δ := by
        have hmem : y ∈ latticeBox (r₀ + 3) z := by
          refine (mem_latticeBox_iff _ _ _).2 fun i => ?_
          have := (mem_latticeBox_iff _ _ _).1 hy' i
          push_cast
          omega
        refine (mul_le_mul_left (hIY y z hmem) _).trans ?_
        rw [mul_assoc, ← ENNReal.ofReal_mul hU0.le, mul_inv_cancel₀ hU0.ne', ENNReal.ofReal_one,
          mul_one]
        exact hFl
      have i4 : (∫⁻ x, P y x ∂V.law) * ENNReal.ofReal ((2 * K) ^ cm) ≤
          lossFactor K F.U CT δ := by
        refine (mul_le_mul_left (hIP y) _).trans ?_
        rw [mul_comm]
        exact hCl
      refine (add_le_add (add_le_add (add_le_add ((hcell y hy').1.trans hDl)
        ((hcell y hy').2.trans hDl)) i3) i4).trans_eq ?_
      ring
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [add_mul (P z _) (P z' _)]
    have m : Measurable fun x => P z x * (ENNReal.ofReal (cellE (F.field x) z (u₁ x)) +
        ENNReal.ofReal (cellE (F.field x) z (u₂ x)) +
        Y z x * ENNReal.ofReal F.U⁻¹ + ENNReal.ofReal ((2 * K) ^ cm)) :=
      (hmP z).mul ((((ENNReal.measurable_ofReal.comp
        (WalkW10.measurable_cellE hE z hmu₁)).fun_add (ENNReal.measurable_ofReal.comp
        (WalkW10.measurable_cellE hE z hmu₂))).fun_add ((hmY z).mul_const _)).add_const _)
    rw [lintegral_add_left m]
    refine (mul_le_mul_right (add_le_add (hint z (Or.inl rfl)) (hint z' (Or.inr rfl))) _).trans ?_
    have e : ENNReal.ofReal (K1 * Θ ^ 2) *
        (4 * lossFactor K F.U CT δ + 4 * lossFactor K F.U CT δ) =
        ENNReal.ofReal κ₁ * lossFactor K F.U CT δ * ENNReal.ofReal (Θ ^ 2) := by
      rw [hκ₁, ENNReal.ofReal_mul hK10, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
        ENNReal.ofReal_ofNat]
      ring
    rw [e]
    exact mul_le_mul_left (habs κ₁ hκ₁0 (le_add_of_nonneg_right hκ₂0)) _
  -- the second price: measurability
  · have hms : ∀ e, Measurable fun x => (X x).shift z e := by
      intro e
      have h : (fun x => (X x).shift z e) = fun x => -(e.sign * contactArea d n *
          ∑ z1 ∈ latticeBox 3 z, ∑ w' ∈ latticeBox 2 z1, pathCrossing z1 w' (glue z e).1 e.dir *
            shiftAmount ρ θ b.2 (pairCurrent F (u₁ x) (u₂ x) x z1) z1 w') :=
        funext fun x => shift_eq (X x) hρ z e
      rw [h]
      refine ((Finset.measurable_fun_sum _ fun z1 _ => Finset.measurable_fun_sum _ fun w' _ =>
        Measurable.const_mul ?_ _).const_mul _).neg
      exact measurable_shiftAmount hρ hθ.contDiff b.2 (fun a => hmH z1 a) z1 w'
    exact aemeasurable_centered hd1 hF hmwt z z' r
      (ℓ := fun _ y => (θ (intVec z) - θ' y) * cellFlatVolt b.1 y)
      (q := fun x y => (θ (intVec z) - θ' y) * flatCurrent b.2 y + (X x).shift z y)
      (fun _ => measurable_const) (fun e => (hms e).const_add _)
  -- the second price: expectation
  · have hpt : ∀ᵐ x ∂V.law, second x ≤ ENNReal.ofReal (K2 * (Θ / w) ^ 2) * ((P z x + P z' x) *
        (ENNReal.ofReal ((2 * K) ^ cm * F.U) + ∑ z1 ∈ latticeBox 3 z, Y z1 x)) := by
      filter_upwards [hnet] with x hx
      have hH := (hx z).1
      have hreg := (hx z).2
      obtain ⟨-, h2, -⟩ := hLP n F.U (V.weight (x z)) hU hH (F.field x z) hreg
      set S1 : (Fin d → ℤ) → ℝ := fun z1 => (Φs z1 x).toReal with hS1
      have hΦ0 : ∀ z1, Φs z1 x ≠ ⊤ := fun z1 => by
        rw [hΦs]; exact fluxSup_ne_top hρ _ _ _
      have hS : ∀ z1 y, vecNormSq (cellFlux (X x).ρ (X x).c ((X x).H z1) z1 y) ≤ S1 z1 := by
        intro z1 y
        refine (ENNReal.ofReal_le_iff_le_toReal (hΦ0 z1)).1 ?_
        rw [hΦs]
        exact ofReal_vecNormSq_le_fluxSup hρ _ _ _ _
      have hsp := second_price_le hd1 (X x) hρ (A := F.field x z) (U := F.U) hcP hH h2 hθ hw0 hΘ
        z S1 (fun _ => ENNReal.toReal_nonneg) hS
      rw [← hK2d] at hsp
      have hH0 : 0 ≤ V.weight (x z) := zero_le_one.trans hH
      set T := ∑ z1 ∈ latticeBox 3 z, S1 z1 with hT
      have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      set R := (2 * K) ^ cm * F.U + T with hR
      have hcm0 : 0 ≤ (2 * K) ^ cm * F.U :=
        mul_nonneg (Real.rpow_nonneg (by linarith) _) hU0.le
      have h1 : second x ≤ ENNReal.ofReal (K2 * (Θ / w) ^ 2) *
          (ENNReal.ofReal (V.weight (x z') ^ r * V.weight (x z) ^ cP) * ENNReal.ofReal R) := by
        have hW0 : 0 ≤ V.weight (x z') ^ r := Real.rpow_nonneg (zero_le_one.trans (hx z').1) _
        have hHc : 0 ≤ V.weight (x z) ^ cP := Real.rpow_nonneg hH0 _
        rw [← ENNReal.ofReal_mul (mul_nonneg hW0 hHc),
          ← ENNReal.ofReal_mul (mul_nonneg hK20 (sq_nonneg _))]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 := hsp.trans (mul_le_mul_of_nonneg_left (show
          vecNormSq b.1 + vecNormSq b.2 + T ≤ R by rw [hR]; linarith)
          (mul_nonneg (mul_nonneg hK20 (sq_nonneg (Θ / w))) hHc))
        refine (mul_le_mul_of_nonneg_left h3 hW0).trans_eq ?_
        ring
      refine h1.trans (mul_le_mul_right (mul_le_mul' (hW x (fun y => (hx y).1) _ hcP0
        (by linarith)) ?_) _)
      rw [hR, ENNReal.ofReal_add hcm0 hT0, hT,
        ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
      refine add_le_add le_rfl (Finset.sum_le_sum fun z1 _ => ?_)
      rw [ENNReal.ofReal_toReal (hΦ0 z1), hY]
      exact le_add_left le_rfl
    have hint : ∀ y, y = z ∨ y = z' → ∫⁻ x, P y x *
        (ENNReal.ofReal ((2 * K) ^ cm * F.U) + ∑ z1 ∈ latticeBox 3 z, Y z1 x) ∂V.law ≤
        (1 + 7 ^ d) * lossFactor K F.U CT δ * ENNReal.ofReal F.U := by
      intro y hy
      have hy' := hbox y hy
      have m : Measurable fun x => P y x * ENNReal.ofReal ((2 * K) ^ cm * F.U) :=
        (hmP y).mul_const _
      simp only [mul_add, Finset.mul_sum]
      rw [lintegral_add_left m, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        lintegral_finsetSum _ fun z1 _ => (hmP y).fun_mul (hmY z1)]
      have i1 : (∫⁻ x, P y x ∂V.law) * ENNReal.ofReal ((2 * K) ^ cm * F.U) ≤
          lossFactor K F.U CT δ * ENNReal.ofReal F.U := by
        refine (mul_le_mul_left (hIP y) _).trans ?_
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _), ← mul_assoc,
          mul_comm (ENNReal.ofReal ((2 * K) ^ s.cH t))]
        exact mul_le_mul_left hCl _
      have i2 : ∀ z1 ∈ latticeBox 3 z, ∫⁻ x, P y x * Y z1 x ∂V.law ≤
          lossFactor K F.U CT δ * ENNReal.ofReal F.U := by
        intro z1 hz1
        have hmem : y ∈ latticeBox (r₀ + 3) z1 := by
          refine (mem_latticeBox_iff _ _ _).2 fun i => ?_
          have h1 := abs_le.1 ((mem_latticeBox_iff _ _ _).1 hy' i)
          have h2 := abs_le.1 ((mem_latticeBox_iff _ _ _).1 hz1 i)
          push_cast at h2 ⊢
          exact abs_le.2 ⟨by omega, by omega⟩
        exact (hIY y z1 hmem).trans (mul_le_mul_left hFl _)
      refine (add_le_add i1 (Finset.sum_le_sum i2)).trans_eq ?_
      rw [Finset.sum_const, card_latticeBox_eq, nsmul_eq_mul]
      push_cast
      ring
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [add_mul (P z _) (P z' _)]
    have m : Measurable fun x => P z x *
        (ENNReal.ofReal ((2 * K) ^ cm * F.U) + ∑ z1 ∈ latticeBox 3 z, Y z1 x) :=
      (hmP z).mul ((Finset.measurable_fun_sum _ fun z1 _ => hmY z1).const_add _)
    rw [lintegral_add_left m]
    refine (mul_le_mul_right (add_le_add (hint z (Or.inl rfl)) (hint z' (Or.inr rfl))) _).trans ?_
    have e : ENNReal.ofReal (K2 * (Θ / w) ^ 2) *
        ((1 + 7 ^ d) * lossFactor K F.U CT δ * ENNReal.ofReal F.U +
          (1 + 7 ^ d) * lossFactor K F.U CT δ * ENNReal.ofReal F.U) =
        ENNReal.ofReal κ₂ * lossFactor K F.U CT δ * ENNReal.ofReal (Θ ^ 2 * F.U / w ^ 2) := by
      have e1 : (1 + 7 ^ d : ℝ≥0∞) = ENNReal.ofReal (1 + 7 ^ d) := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have e2 : Θ ^ 2 * F.U / w ^ 2 = (Θ / w) ^ 2 * F.U := by ring
      rw [hκ₂, e1, e2, ENNReal.ofReal_mul hK20,
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * (1 + 7 ^ d)),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul (sq_nonneg (Θ / w)),
        ENNReal.ofReal_ofNat]
      ring
    rw [e]
    exact mul_le_mul_left (habs κ₂ hκ₂0 (le_add_of_nonneg_left hκ₁0)) _

end HDHC
