module

public import HDHC.Proofs.ThreeStart.IsotropicSamples.CellSamples
public import HDHC.Proofs.ThreeStart.IsotropicSamples.Sampled
public import HDHC.Defs.ThreeStart.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Isotropic averages: the six components

Target `IsotropicSamples.Stmt`: the three components of the slope and of the moment of the current,
as sampled components.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.IsotropicT1

variable {n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv 3 n S} {s : WalkConst}
  {K U cS : ℝ} {u₀ : Sample 3 S → Contact 3 n → ℝ}

theorem exists_components (hE : E.IsEnvironment s K U) (hU : 1 ≤ U) (hcS : 0 ≤ cS)
    (hsq : ∀ (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ A : CellMap 3 n, IsRegularCellMap U s.c H A →
      ∀ (v : Terminal 3 n → ℝ) (i : Fin 3),
        cellSlope v i ^ 2 ≤ cS * H ^ cS * U * energy A v ∧
          cellMoment (√U • A *ᵥ v) i ^ 2 ≤ cS * H ^ cS * U * energy A v)
    (hu₀m : ∀ y, Measurable fun x => u₀ x y) (hstat : HasStationaryDiff E.law u₀)
    {p0 : ℝ} (hp0 : 1 ≤ p0) (hfin : lqNorm p0 (wEnergy E cS u₀ 0) E.law ≠ ∞)
    {p : Vec 3} {D₀ : Mat 3} (hslope : ∫ x, cellSlope (cellVolt (u₀ x) 0) ∂E.law = p)
    (hcur : ∫ x, cellMoment (E.physCurrent U u₀ x 0) ∂E.law = D₀ *ᵥ p)
    {F : Finset (Fin 3 → ℤ)} {θ : (Fin 3 → ℤ) → ℝ} (hθF : ∀ z ∉ F, θ z = 0) :
    ∃ cg cj : Fin 3 → Sampled E U cS u₀ F θ, ∀ x,
      ENNReal.ofReal (E.momentError U D₀ p u₀ θ x) = ∑ i, ((cg i).dev x + (cj i).dev x) := by
  have := hE.isProbabilityMeasure
  have hU0 : (0 : ℝ) < U := zero_lt_one.trans_le hU
  have hZm : Measurable (wEnergy E cS u₀ 0) := measurable_wEnergy hE cS hu₀m 0
  have hZi : ∫⁻ x, wEnergy E cS u₀ 0 x ∂E.law < ∞ :=
    (lintegral_le_lqNorm hZm hp0).trans_lt hfin.lt_top
  have hpos : ∀ᵐ x ∂E.law, ∀ (w : Contact 3 n → ℝ) (z : Fin 3 → ℤ) (i : Fin 3),
      ENNReal.ofReal (cellSlope (cellVolt w z) i ^ 2) ≤
          ENNReal.ofReal (cS * U) * (ENNReal.ofReal (E.weights x z) ^ cS *
            ENNReal.ofReal (cellE (E.field x) z w)) ∧
        ENNReal.ofReal (cellMoment (√U • E.field x z *ᵥ cellVolt w z) i ^ 2) ≤
          ENNReal.ofReal (cS * U) * (ENNReal.ofReal (E.weights x z) ^ cS *
            ENNReal.ofReal (cellE (E.field x) z w)) := by
    filter_upwards [hE.isNetworkField] with x hx w z i
    have hH := hx.one_le_H z
    have hH0 : (0 : ℝ) ≤ E.weights x z := zero_le_one.trans hH
    have h1 := hsq U (E.weights x z) hU hH (E.field x z) (hx.regular z) (cellVolt w z) i
    have h2 : ENNReal.ofReal (cS * E.weights x z ^ cS * U * energy (E.field x z) (cellVolt w z)) =
        ENNReal.ofReal (cS * U) * (ENNReal.ofReal (E.weights x z) ^ cS *
          ENNReal.ofReal (cellE (E.field x) z w)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hH0 hcS, ← ENNReal.ofReal_mul (Real.rpow_nonneg hH0 _),
        ← ENNReal.ofReal_mul (mul_nonneg hcS hU0.le), cellE]
      congr 1
      ring
    exact ⟨(ENNReal.ofReal_le_ofReal h1.1).trans_eq h2, (ENNReal.ofReal_le_ofReal h1.2).trans_eq h2⟩
  have hgm : ∀ (i : Fin 3) (v : Sample 3 S → Contact 3 n → ℝ),
      (∀ y, Measurable fun x => v x y) →
        ∀ z, Measurable fun x => cellSlope (cellVolt (v x) z) i := by
    intro i v hv z
    simp only [cellSlope, cellVolt]
    exact Finset.measurable_sum _ fun c _ => (hv _).const_mul _
  have hjm : ∀ (i : Fin 3) (v : Sample 3 S → Contact 3 n → ℝ),
      (∀ y, Measurable fun x => v x y) → ∀ z,
        Measurable fun x => cellMoment (√U • E.field x z *ᵥ cellVolt (v x) z) i := by
    intro i v hv z
    simp only [cellMoment, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, cellVolt]
    refine Finset.measurable_sum _ fun c _ => Measurable.const_mul (Measurable.const_mul
      (Finset.measurable_sum _ fun c' _ => ?_) _) _
    exact ((hE.measurable_map c c').comp (measurable_pi_apply z)).mul (hv _)
  -- stationarity of the means
  have hshift : ∀ (Y Y' : Sample 3 S → ℝ) (z : Fin 3 → ℤ), Measurable Y →
      (∀ᵐ x ∂E.law, Y' x = Y (shiftSample z x)) → ∫ x, Y' x ∂E.law = ∫ x, Y x ∂E.law := by
    intro Y Y' z hY h
    rw [integral_congr_ae h]
    have hsm : Measurable (shiftSample (S := S) z) :=
      Measurable.of_eval fun w => measurable_pi_apply (w + z)
    conv_rhs => rw [← hE.stationary z]
    rw [integral_map hsm.aemeasurable hY.aestronglyMeasurable]
  have hgst : ∀ (i : Fin 3) z, ∫ x, cellSlope (cellVolt (u₀ x) z) i ∂E.law =
      ∫ x, cellSlope (cellVolt (u₀ x) 0) i ∂E.law := by
    intro i z
    refine hshift _ _ z (hgm i u₀ hu₀m 0) ?_
    filter_upwards [cellVolt_shift (E := E) (by norm_num) hstat z] with x hx
    obtain ⟨κ, hκ⟩ := hx
    simp only [hκ, cellSlope_add_const]
  have hjst : ∀ (i : Fin 3) z, ∫ x, cellMoment (√U • E.field x z *ᵥ cellVolt (u₀ x) z) i ∂E.law =
      ∫ x, cellMoment (√U • E.field x 0 *ᵥ cellVolt (u₀ x) 0) i ∂E.law := by
    intro i z
    refine hshift _ _ z (hjm i u₀ hu₀m 0) ?_
    filter_upwards [cellVolt_shift (E := E) (by norm_num) hstat z, hE.isNetworkField]
      with x hx hnet
    obtain ⟨κ, hκ⟩ := hx
    simp only [field_shift, hκ, mulVec_add_const (hnet.regular z).isNetwork]
  -- integrability
  have hint : ∀ Y : Sample 3 S → ℝ, Measurable Y →
      (∀ᵐ x ∂E.law, ENNReal.ofReal (Y x ^ 2) ≤ ENNReal.ofReal (cS * U) * wEnergy E cS u₀ 0 x) →
      Integrable Y E.law := by
    intro Y hY hbd
    have h1 : Integrable (fun x => Y x ^ 2) E.law := by
      refine ⟨(hY.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg _)]
      refine (lintegral_mono_ae hbd).trans_lt ?_
      rw [lintegral_const_mul _ hZm]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZi
    exact ((memLp_two_iff_integrable_sq hY.aestronglyMeasurable).2 h1).integrable one_le_two
  have hgmean : ∀ i : Fin 3, ∫ x, cellSlope (cellVolt (u₀ x) 0) i ∂E.law = p i := by
    intro i
    have h1 : ∀ j, Integrable (fun x => cellSlope (cellVolt (u₀ x) 0) j) E.law := fun j =>
      hint _ (hgm j u₀ hu₀m 0) (hpos.mono fun x hx => (hx (u₀ x) 0 j).1)
    have h3 := congrFun hslope i
    rwa [eval_integral h1] at h3
  have hjmean : ∀ i : Fin 3,
      ∫ x, cellMoment (√U • E.field x 0 *ᵥ cellVolt (u₀ x) 0) i ∂E.law = (D₀ *ᵥ p) i := by
    intro i
    have h1 : ∀ j, Integrable (fun x => cellMoment (E.physCurrent U u₀ x 0) j) E.law := fun j =>
      hint _ (hjm j u₀ hu₀m 0) (hpos.mono fun x hx => (hx (u₀ x) 0 j).2)
    have h3 := congrFun hcur i
    rwa [eval_integral h1] at h3
  have hnorm : ∀ (i : Fin 3) (z), vecNormSq (θ z • Pi.single i 1 : Vec 3) = θ z ^ 2 := by
    intro i z
    simp [vecNormSq, vecDot, Pi.single_apply, sq]
  have h0 : vecNormSq (0 : Vec 3) = 0 := by simp [vecNormSq, vecDot]
  let cg : Fin 3 → Sampled E U cS u₀ F θ := fun i =>
    { Y := fun _ w z => cellSlope (cellVolt w z) i
      m := p i
      ad := 0
      cd := fun z => θ z • Pi.single i 1
      bound := hpos.mono fun x hx w z => (hx w z i).1
      meas := hgm i
      stationary := hgst i
      mean := hgmean i
      observe := fun x w => sum_cellSlope_eq hU0 (E.field x) θ F hθF i w
      support := fun z hz => ⟨rfl, by rw [hθF z hz, zero_smul]⟩
      norm := fun z => by rw [Pi.zero_apply, h0, zero_add, hnorm] }
  let cj : Fin 3 → Sampled E U cS u₀ F θ := fun i =>
    { Y := fun x w z => cellMoment (√U • E.field x z *ᵥ cellVolt w z) i
      m := (D₀ *ᵥ p) i
      ad := fun z => θ z • Pi.single i 1
      cd := 0
      bound := hpos.mono fun x hx w z => (hx w z i).2
      meas := hjm i
      stationary := hjst i
      mean := hjmean i
      observe := fun x w => sum_cellMoment_eq (E.field x) θ F hθF i w
      support := fun z hz => ⟨by rw [hθF z hz, zero_smul], rfl⟩
      norm := fun z => by rw [Pi.zero_apply, h0, add_zero, hnorm] }
  refine ⟨cg, cj, fun x => ?_⟩
  have h1 : ∀ (f : (Fin 3 → ℤ) → Vec 3) (i : Fin 3),
      (∑' z, θ z • f z) i = ∑ z ∈ F, θ z * f z i := by
    intro f i
    rw [tsum_eq_sum (s := F) fun z hz => by rw [hθF z hz, zero_smul], Finset.sum_apply]
    rfl
  have h2 : ∀ v : Vec 3, vecNormSq v = ∑ i, v i ^ 2 := fun v => by
    simp only [vecNormSq, vecDot, sq]
  have h3 : E.momentError U D₀ p u₀ θ x =
      ∑ i, ((∑ z ∈ F, θ z * ((cg i).Y x (u₀ x) z - (cg i).m)) ^ 2 +
        (∑ z ∈ F, θ z * ((cj i).Y x (u₀ x) z - (cj i).m)) ^ 2) := by
    rw [WalkEnv.momentError, h2, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, h1]
    rfl
  rw [h3, ENNReal.ofReal_sum_of_nonneg fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)

end HDHC.IsotropicT1
