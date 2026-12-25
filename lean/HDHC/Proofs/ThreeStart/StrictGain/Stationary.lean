module

public import HDHC.Proofs.ThreeStart.StrictGain.Cell
public import HDHC.Statements.Walk.StationaryCancellation
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Stationarity of the quantities of one cell

Used in the proof of `StrictGain.Stmt`: a quantity of the cell `C_z` that does not see constants has
the same mean for all `z`, the moments of the weights of all cells are those of `C_0`, and the flux
defect of a solution has mean zero.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.StrictGain

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

theorem measurable_shiftSample (a : Fin d → ℤ) :
    Measurable (shiftSample a : Sample d S → Sample d S) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem lintegral_shift (hE : E.IsEnvironment s K U) (a : Fin d → ℤ) {G : Sample d S → ℝ≥0∞}
    (hG : Measurable G) : ∫⁻ x, G (shiftSample a x) ∂E.law = ∫⁻ x, G x ∂E.law := by
  conv_rhs => rw [← hE.stationary a]
  rw [lintegral_map hG (measurable_shiftSample a)]

theorem measurable_cellVolt {w : Sample d S → Contact d n → ℝ} (hw : ∀ y, Measurable fun x => w x y)
    (z : Fin d → ℤ) : Measurable fun x => cellVolt (w x) z :=
  Measurable.of_eval fun _ => hw _

theorem measurable_cellPair {w : Sample d S → Contact d n → ℝ}
    (hw : ∀ y, Measurable fun x => w x y) (z : Fin d → ℤ) :
    Measurable fun x : Sample d S => (x z, cellVolt (w x) z) :=
  (measurable_pi_apply z).prodMk (measurable_cellVolt hw z)

/-- The quantity of the cell `0` in the shifted sample is the quantity of the cell `z`. -/
theorem cell_shift_ae (hE : E.IsEnvironment s K U) {w : Sample d S → Contact d n → ℝ}
    (hw : HasStationaryDiff E.law w) {β : Type*} (Ψ : S → (Terminal d n → ℝ) → β)
    (hΨ : ∀ (y : S) (v v' : Terminal d n → ℝ) (c : ℝ), IsNetwork (E.map y) →
      (∀ a, v' a = v a + c) → Ψ y v' = Ψ y v) (z : Fin d → ℤ) :
    ∀ᵐ x ∂E.law, Ψ (shiftSample z x 0) (cellVolt (w (shiftSample z x)) 0) =
      Ψ (x z) (cellVolt (w x) z) := by
  filter_upwards [hw z, hE.isNetworkField] with x hx hn
  have h0 : shiftSample z x 0 = x z := by rw [shiftSample, zero_add]
  have hg : ∀ a : Terminal d n, shiftContact z (glue 0 a) = glue z a := by
    intro a
    have : (glue 0 a).1 + z = (glue z a).1 := by
      simp only [glue]
      split_ifs <;> abel
    exact Prod.ext this rfl
  rcases isEmpty_or_nonempty (Terminal d n) with h | ⟨⟨a₀⟩⟩
  · rw [h0]
    exact congrArg _ (funext fun a => (h.false a).elim)
  rw [h0]
  refine hΨ (x z) (cellVolt (w x) z) _
    (w (shiftSample z x) (glue 0 a₀) - w x (glue z a₀)) ((hn.regular z).isNetwork) fun a => ?_
  have h1 := hx (glue 0 a) (glue 0 a₀)
  rw [hg, hg] at h1
  simp only [cellVolt]
  linarith

theorem lintegral_cell (hE : E.IsEnvironment s K U) {w : Sample d S → Contact d n → ℝ}
    (hwm : ∀ y, Measurable fun x => w x y) (hw : HasStationaryDiff E.law w)
    (Ψ : S → (Terminal d n → ℝ) → ℝ≥0∞) (hm : Measurable fun q : S × (Terminal d n → ℝ) =>
      Ψ q.1 q.2)
    (hΨ : ∀ (y : S) (v v' : Terminal d n → ℝ) (c : ℝ), IsNetwork (E.map y) →
      (∀ a, v' a = v a + c) → Ψ y v' = Ψ y v) (z : Fin d → ℤ) :
    ∫⁻ x, Ψ (x z) (cellVolt (w x) z) ∂E.law = ∫⁻ x, Ψ (x 0) (cellVolt (w x) 0) ∂E.law := by
  rw [← lintegral_shift hE z (G := fun x => Ψ (x 0) (cellVolt (w x) 0))
    (hm.comp (measurable_cellPair hwm 0))]
  exact lintegral_congr_ae ((cell_shift_ae hE hw Ψ hΨ z).mono fun x hx => hx.symm)

theorem integral_cell (hE : E.IsEnvironment s K U) {w : Sample d S → Contact d n → ℝ}
    (hwm : ∀ y, Measurable fun x => w x y) (hw : HasStationaryDiff E.law w)
    (Ψ : S → (Terminal d n → ℝ) → ℝ) (hm : Measurable fun q : S × (Terminal d n → ℝ) => Ψ q.1 q.2)
    (hΨ : ∀ (y : S) (v v' : Terminal d n → ℝ) (c : ℝ), IsNetwork (E.map y) →
      (∀ a, v' a = v a + c) → Ψ y v' = Ψ y v) (z : Fin d → ℤ)
    (hi : Integrable (fun x => Ψ (x 0) (cellVolt (w x) 0)) E.law) :
    Integrable (fun x => Ψ (x z) (cellVolt (w x) z)) E.law ∧
      ∫ x, Ψ (x z) (cellVolt (w x) z) ∂E.law = ∫ x, Ψ (x 0) (cellVolt (w x) 0) ∂E.law := by
  have hae := cell_shift_ae hE hw Ψ hΨ z
  have hmp : MeasurePreserving (shiftSample z) E.law E.law :=
    ⟨measurable_shiftSample z, hE.stationary z⟩
  have hG : Measurable fun x : Sample d S => Ψ (x 0) (cellVolt (w x) 0) :=
    hm.comp (measurable_cellPair hwm 0)
  constructor
  · exact (hmp.integrable_comp_of_integrable hi).congr hae
  · rw [← integral_congr_ae hae]
    conv_rhs => rw [← hE.stationary z]
    rw [integral_map (measurable_shiftSample z).aemeasurable hG.aestronglyMeasurable]

/-! ## Measurability of the quantities of a cell -/

theorem measurable_map_apply (hE : E.IsEnvironment s K U) (a b : Terminal d n) :
    Measurable fun q : S × (Terminal d n → ℝ) => E.map q.1 a b :=
  (hE.measurable_map a b).comp measurable_fst

theorem measurable_mulVec_map (hE : E.IsEnvironment s K U) (a : Terminal d n) :
    Measurable fun q : S × (Terminal d n → ℝ) => (E.map q.1 *ᵥ q.2) a := by
  simp only [mulVec, dotProduct]
  exact Finset.measurable_sum _ fun b _ =>
    (measurable_map_apply hE a b).mul ((measurable_pi_apply b).comp measurable_snd)

theorem measurable_energy_map (hE : E.IsEnvironment s K U) :
    Measurable fun q : S × (Terminal d n → ℝ) => energy (E.map q.1) q.2 := by
  simp only [energy, pairing_eq_dotProduct, dotProduct]
  exact Finset.measurable_sum _ fun a _ =>
    ((measurable_pi_apply a).comp measurable_snd).mul (measurable_mulVec_map hE a)

theorem measurable_fluxDefect_map (hE : E.IsEnvironment s K U) (D₀ : Mat d) (i : Fin d) :
    Measurable fun q : S × (Terminal d n → ℝ) => fluxDefect U D₀ (E.map q.1) q.2 i := by
  have h1 : Measurable fun q : S × (Terminal d n → ℝ) =>
      cellMoment (physMap U (E.map q.1) *ᵥ q.2) i := by
    simp only [cellMoment, physMap, smul_mulVec, Pi.smul_apply, smul_eq_mul]
    exact Finset.measurable_sum _ fun a _ =>
      ((measurable_mulVec_map hE a).const_mul _).const_mul _
  have h2 : ∀ j, Measurable fun q : S × (Terminal d n → ℝ) => cellSlope q.2 j := fun j =>
    Finset.measurable_sum _ fun a _ =>
      ((measurable_pi_apply a).comp measurable_snd).const_mul _
  have h3 : Measurable fun q : S × (Terminal d n → ℝ) => (D₀ *ᵥ cellSlope q.2) i := by
    change Measurable fun q : S × (Terminal d n → ℝ) => ∑ j, D₀ i j * cellSlope q.2 j
    exact Finset.measurable_sum _ fun j _ => (h2 j).const_mul _
  exact h1.sub h3

/-! ## The weights -/

theorem weights_moment (hE : E.IsEnvironment s K U) (z : Fin d → ℤ) {a : ℝ} (ha : 1 ≤ a) :
    ∫⁻ x, ENNReal.ofReal (E.weights x z) ^ a ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ s.cH a) := by
  have hG : Measurable fun x : Sample d S => ENNReal.ofReal (E.weights x 0) ^ a :=
    (hE.measurable_weight.comp (measurable_pi_apply 0)).ennreal_ofReal.pow_const a
  have h0 : ∀ x : Sample d S, E.weights (shiftSample z x) 0 = E.weights x z := by
    intro x
    change E.weight (x (0 + z)) = E.weight (x z)
    rw [zero_add]
  have h := lintegral_shift hE z hG
  simp only [h0] at h
  exact h.trans_le (hE.moment a ha)

/-! ## The mass and the massive corrector -/

theorem lintegral_faceSum (hE : E.IsEnvironment s K U) {φ : Sample d S → Contact d n → ℝ}
    (hφm : ∀ y, Measurable fun x => φ x y) (hφ : IsStationaryFun E.law φ) (z : Fin d → ℤ) :
    ∫⁻ x, ENNReal.ofReal (faceSum z fun y => E.mass x y * φ x y ^ 2) ∂E.law = E.meanSq φ := by
  have hG : Measurable fun x : Sample d S =>
      ENNReal.ofReal (faceSum 0 fun y => E.mass x y * φ x y ^ 2) := by
    refine Measurable.ennreal_ofReal (Finset.measurable_sum _ fun f _ => ?_)
    exact (hE.measurable_mass _).mul ((hφm _).pow_const 2)
  rw [WalkEnv.meanSq, ← lintegral_shift hE z hG]
  refine lintegral_congr_ae ((hφ z).mono fun x hx => congrArg _ ?_)
  refine Finset.sum_congr rfl fun f _ => ?_
  have h1 : shiftContact z ((0, f) : Contact d n) = (z, f) := by
    simp [shiftContact]
  change E.mass x (z, f) * φ x (z, f) ^ 2 =
    E.mass (shiftSample z x) (0, f) * φ (shiftSample z x) (0, f) ^ 2
  rw [hE.mass_shift, hx, h1]

/-! ## The flux defect of a solution has mean zero -/

theorem mean_flux_zero (h : StationaryCancellation.Stmt) (hd : 1 ≤ d) [StandardBorelSpace S]
    (hK : 1 ≤ K) (hU : 1 ≤ U) (hE : E.IsEnvironment s K U) {T Km : Mat d}
    (hT : E.IsMeanMatrix U T Km) {p : Vec d} {u : Sample d S → Contact d n → ℝ}
    (hu : E.IsSolution U p u) (hum : ∀ y, Measurable fun x => u x y) (z : Fin d → ℤ)
    (i : Fin d) :
    Integrable (fun x => fluxDefect U (T + Km) (E.field x z) (cellVolt (u x) z) i) E.law ∧
      ∫ x, fluxDefect U (T + Km) (E.field x z) (cellVolt (u x) z) i ∂E.law = 0 := by
  have := hE.isProbabilityMeasure
  have hslope : ∫ x, cellSlope (cellVolt (u x) 0) ∂E.law = p :=
    ((h d s hd n S E K U hK hU hE).1 p p u u _ _ hu hu).1
  have hcur := hT.current p u hu
  -- integrability of the current and of the slope of the cell `0`
  have hj : ∀ k, Integrable (fun x => cellMoment (E.physCurrent U u x 0) k) E.law := fun k =>
    integrable_finsetSum _ fun a _ => ((hu.current_sq a).integrable one_le_two).const_mul _
  have hg : ∀ k, Integrable (fun x => cellSlope (cellVolt (u x) 0) k) E.law := by
    intro k
    let a₀ : Terminal d n := ⟨⟨0, hd⟩, true, fun _ => ⟨0, by positivity⟩⟩
    have h1 : ∀ x, cellSlope (cellVolt (u x) 0) k = ∑ a : Terminal d n,
        contactArea d n * a.normal k * (cellVolt (u x) 0 a - cellVolt (u x) 0 a₀) := by
      intro x
      have h2 : ∑ a : Terminal d n, contactArea d n * a.normal k * cellVolt (u x) 0 a₀ = 0 := by
        rw [← Finset.sum_mul, sum_normal, zero_mul]
      simp only [mul_sub, Finset.sum_sub_distrib, h2, sub_zero, cellSlope]
    refine (integrable_finsetSum _ fun a _ => ?_).congr
      (Filter.Eventually.of_forall fun x => (h1 x).symm)
    exact ((hu.volt_sq a a₀).integrable one_le_two).const_mul _
  have hDg : Integrable (fun x => ((T + Km) *ᵥ cellSlope (cellVolt (u x) 0)) i) E.law := by
    change Integrable (fun x => ∑ k, (T + Km) i k * cellSlope (cellVolt (u x) 0) k) E.law
    exact integrable_finsetSum _ fun k _ => (hg k).const_mul _
  have hF0 : ∀ x, fluxDefect U (T + Km) (E.field x 0) (cellVolt (u x) 0) i =
      cellMoment (E.physCurrent U u x 0) i -
        ((T + Km) *ᵥ cellSlope (cellVolt (u x) 0)) i := by
    intro x
    simp only [fluxDefect, physMap, smul_mulVec, WalkEnv.physCurrent, Pi.sub_apply]
  have hint : Integrable (fun x => fluxDefect U (T + Km) (E.field x 0) (cellVolt (u x) 0) i)
      E.law := ((hj i).sub hDg).congr (Filter.Eventually.of_forall fun x => (hF0 x).symm)
  have hzero : ∫ x, fluxDefect U (T + Km) (E.field x 0) (cellVolt (u x) 0) i ∂E.law = 0 := by
    have h1 : ∫ x, cellMoment (E.physCurrent U u x 0) i ∂E.law = ((T + Km) *ᵥ p) i := by
      rw [← hcur, eval_integral hj]
    have h2 : ∫ x, ((T + Km) *ᵥ cellSlope (cellVolt (u x) 0)) i ∂E.law = ((T + Km) *ᵥ p) i := by
      change ∫ x, ∑ k, (T + Km) i k * cellSlope (cellVolt (u x) 0) k ∂E.law =
        ∑ k, (T + Km) i k * p k
      rw [integral_finsetSum _ fun k _ => (hg k).const_mul _]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, ← hslope, eval_integral hg]
    simp only [hF0]
    rw [integral_sub (hj i) hDg, h1, h2, sub_self]
  have hz := integral_cell hE hum hu.volt_diff
    (fun y v => fluxDefect U (T + Km) (E.map y) v i) (measurable_fluxDefect_map hE _ i)
    (fun y v v' c hn hv => ?_) z hint
  · exact ⟨hz.1, hz.2.trans hzero⟩
  · exact congrFun (fluxDefect_add_const U (T + Km) hn hv) i

end HDHC.StrictGain
