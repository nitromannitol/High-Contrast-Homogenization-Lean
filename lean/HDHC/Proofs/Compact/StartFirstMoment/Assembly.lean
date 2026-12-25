module

public import HDHC.Proofs.Compact.StartFirstMoment.Point
public import HDHC.Proofs.Compact.MeanPotential
public import HDHC.Proofs.Compact.LocalPrices
public import HDHC.Proofs.Compact.AssemblyFirstMoment
public import HDHC.Proofs.Compact.FlatPriceMoments.LevelBounds
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.ThreeStart.CubeMeans
public import HDHC.Statements.Compact.StartFirstMoment
public import HDHC.Statements.Compact.LocalPriceMeans
public import HDHC.Statements.Compact.FieldBounds
public import HDHC.Statements.Compact.FieldIdentities

/-!
# First moment in the starting case

The trial is the correction of C10 with closing (b) for one mean at the length `U^s`. The expected
prices of the first terms are `LocalPriceMeans`, the terms at flat price are bounded on each cell by
averages of a majorant of `|F|² + |J|²`, and the last load by `FLAT(s)`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.K9

variable {d n : ℕ}

/-- A power of `2K` times a constant and a loss factor is a loss factor. -/
theorem lossFactor_absorb {K U C₀ T C δ : ℝ} (hK : 1 < K) (hU : 1 ≤ U) :
    ENNReal.ofReal C₀ * lossFactor K U C δ * ENNReal.ofReal ((2 * K) ^ T) ≤
      lossFactor K U (max C₀ 0 + C + T) δ := by
  have h2K : (0 : ℝ) < 2 * K := by linarith
  have e : ENNReal.ofReal ((2 * K) ^ T) = lossFactor K U T 0 := by
    rw [lossFactor, Real.rpow_zero, mul_one]
  rw [e]
  refine (mul_le_mul_left (mul_le_mul_left (ofReal_le_lossFactor hK.le hU) _) _).trans_eq ?_
  rw [lossFactor_mul hK.le hU, lossFactor_mul hK.le hU, zero_add, add_zero]

theorem measurable_minFlux_uncurry {S : Type*} [MeasurableSpace S] {F : Level d n S}
    {ρ : Vec d → ℝ} (hρ : IsBump ρ) {b : BlockVec d} {u₁ u₂ : Sample d S → Contact d n → ℝ}
    (h : ∀ y, Measurable fun x => minFlux F ρ b u₁ u₂ x y) :
    Measurable fun q : Sample d S × Vec d => minFlux F ρ b u₁ u₂ q.1 q.2 := by
  set J : Sample d S → Vec d → Vec d := minFlux F ρ b u₁ u₂ with hJ
  have hc : ∀ x, Continuous (J x) := fun x =>
    continuous_fluxField hρ b.2 (pairCurrent F (u₁ x) (u₂ x) x)
  clear_value J
  have h1 : StronglyMeasurable (Function.uncurry fun (y : Vec d) (x : Sample d S) => J x y) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun (y : Vec d) (x : Sample d S) => J x y) hc fun y => (h y).stronglyMeasurable
  exact h1.measurable.comp measurable_swap

theorem measurable_mean {Ω : Type*} [MeasurableSpace Ω] {χ : Vec d → ℝ} (hχ : IsBump χ)
    (L : Mat d) {G : Ω → Vec d → Vec d} (hG : Measurable fun q : Ω × Vec d => G q.1 q.2)
    (p : Vec d) : Measurable fun x => kernelMean χ L (G x) p := by
  unfold kernelMean
  have h1 : Continuous fun y : Vec d => L.det⁻¹ * χ (L⁻¹ *ᵥ (p - y)) :=
    continuous_const.mul (hχ.contDiff.continuous.comp
      ((LinearMap.continuous_of_finiteDimensional (Matrix.toLin' L⁻¹)).comp
        (continuous_const.sub continuous_id)))
  have h2 : Measurable fun q : Ω × Vec d => (L.det⁻¹ * χ (L⁻¹ *ᵥ (p - q.2))) • G q.1 q.2 :=
    (h1.measurable.comp measurable_snd).smul hG
  exact (h2.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem measurable_faceInt {Ω : Type*} [MeasurableSpace Ω] (χ : Vec d → ℝ) (l : ℝ)
    {G : Ω → Vec d → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) (z : Fin d → ℤ) :
    Measurable fun x => faceInt n χ l (G x) z := by
  unfold faceInt
  refine Finset.measurable_fun_sum _ fun a _ => Measurable.const_mul ?_ _
  have h : Measurable fun q : Ω × Vec d =>
      segAvg χ l (G q.1) (intVec z + squarePoint a q.2) :=
    (measurable_segAvg χ l hG).comp (measurable_fst.prodMk
      (((continuous_const.add (continuous_squarePoint a)).measurable).comp measurable_snd))
  exact h.lintegral_prod_right'

/-- The expectations of the weighted averages of the majorant. -/
theorem lintegral_faceInt_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [SFinite Q]
    {χ : Vec d → ℝ} (hχ : IsBump χ) {l : ℝ} (hl : 0 < l) {w : Ω → ℝ≥0∞} (hw : Measurable w)
    {G : Ω → Vec d → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) {B : ℝ≥0∞}
    (hB : ∀ p, ∫⁻ x, w x * G x p ∂Q ≤ B) :
    (∀ p, ∫⁻ x, w x * segAvg χ l (G x) p ∂Q ≤ B) ∧
      (∀ p, ∫⁻ x, w x * boxAvg l (G x) p ∂Q ≤ B) ∧
      ∀ z : Fin d → ℤ, ∫⁻ x, w x * faceInt n χ l (G x) z ∂Q ≤ ENNReal.ofReal (2 * d) * B := by
  have := isProbabilityMeasure_segMeasure hχ hl
  have := isProbabilityMeasure_boxMeasure (d := d) hl
  have hseg : ∀ p, ∫⁻ x, w x * segAvg χ l (G x) p ∂Q ≤ B := fun p => by
    have h1 : Measurable (Function.uncurry fun (x : Ω) (q : Vec d × ℝ) =>
        G x (p - q.2 • q.1)) :=
      hG.comp (measurable_fst.prodMk ((measurable_segPoint p).comp measurable_snd))
    have h2 := lintegral_mul_average_le (Q := Q) (ν := segMeasure χ l) hw h1
      (B := B) fun q => hB _
    rwa [measure_univ, mul_one] at h2
  refine ⟨hseg, fun p => ?_, fun z => ?_⟩
  · have h1 : Measurable (Function.uncurry fun (x : Ω) (q : Vec d) => G x (p - q)) :=
      hG.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))
    have h2 := lintegral_mul_average_le (Q := Q) (ν := boxMeasure d l) hw h1
      (B := B) fun q => hB _
    rwa [measure_univ, mul_one] at h2
  · have hcell : ∀ a : Terminal d n, ∫⁻ x, w x * (∫⁻ t in closedCell d,
        segAvg χ l (G x) (intVec z + squarePoint a t)) ∂Q ≤ B := fun a => by
      have h1 : Measurable (Function.uncurry fun (x : Ω) (t : Vec d) =>
          segAvg χ l (G x) (intVec z + squarePoint a t)) :=
        (measurable_segAvg χ l hG).comp (measurable_fst.prodMk
          (((continuous_const.add (continuous_squarePoint a)).measurable).comp measurable_snd))
      have h2 := lintegral_mul_average_le (Q := Q) (ν := volume.restrict (closedCell d)) hw h1
        (B := B) fun t => hseg _
      rwa [Measure.restrict_apply_univ, volume_closedCell, mul_one] at h2
    have hm : ∀ a : Terminal d n, Measurable fun x => w x * (ENNReal.ofReal (contactArea d n) *
        ∫⁻ t in closedCell d, segAvg χ l (G x) (intVec z + squarePoint a t)) := fun a => by
      have h : Measurable fun q : Ω × Vec d =>
          segAvg χ l (G q.1) (intVec z + squarePoint a q.2) :=
        (measurable_segAvg χ l hG).comp (measurable_fst.prodMk
          (((continuous_const.add (continuous_squarePoint a)).measurable).comp measurable_snd))
      exact hw.mul (h.lintegral_prod_right'.const_mul _)
    simp only [faceInt, Finset.mul_sum]
    rw [lintegral_finsetSum _ fun a _ => hm a]
    have h3 : ∀ a : Terminal d n, ∫⁻ x, w x * (ENNReal.ofReal (contactArea d n) *
        ∫⁻ t in closedCell d, segAvg χ l (G x) (intVec z + squarePoint a t)) ∂Q ≤
        ENNReal.ofReal (contactArea d n) * B := fun a => by
      simp only [mul_left_comm (w _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (hcell a) _
    refine (Finset.sum_le_sum fun a _ => h3 a).trans_eq ?_
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun a _ => (contactArea_pos d n).le,
      sum_contactArea]

theorem measurable_segAvg_at {Ω : Type*} [MeasurableSpace Ω] (χ : Vec d → ℝ) (l : ℝ)
    {G : Ω → Vec d → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) (p : Vec d) :
    Measurable fun x => segAvg χ l (G x) p := by
  have h1 : Measurable fun x : Ω => (x, p) := measurable_id.prodMk measurable_const
  exact (measurable_segAvg χ l hG).comp h1

theorem measurable_boxAvg_at {Ω : Type*} [MeasurableSpace Ω] (l : ℝ)
    {G : Ω → Vec d → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) (p : Vec d) :
    Measurable fun x => boxAvg l (G x) p := by
  have h1 : Measurable fun x : Ω => (x, p) := measurable_id.prodMk measurable_const
  exact (measurable_boxAvg l hG).comp h1

/-! ## The majorant of one cell -/

section Majorant

variable {S : Type} [MeasurableSpace S]

/-- `|PF(z)|² + |PJ(z)|²` for the mean at the length `l`. -/
noncomputable def zeroVar (F : Level d n S) (ρ : Vec d → ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (l : ℝ) (z : Fin d → ℤ) (x : Sample d S) : ℝ≥0∞ :=
  ENNReal.ofReal (vecNormSq (kernelMean ρ (l • 1) (minGrad b u₁ u₂ x) (intVec z))) +
    ENNReal.ofReal (vecNormSq (kernelMean ρ (l • 1) (minFlux F ρ b u₁ u₂ x) (intVec z)))

/-- The data of C10 with one mean at the length `l`. -/
noncomputable def startCut (F : Level d n S) (ρ θ : Vec d → ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (l : ℝ) (x : Sample d S) : CutData d n 0 :=
  minCut F ρ ρ θ b u₁ u₂ (fun _ : Fin 1 => l • 1) (fun i => i.elim0) x

/-- The six averages of one cell. -/
noncomputable def sixVar (F : Level d n S) (ρ : Vec d → ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (l : ℝ) (wt : (Fin d → ℤ) → Sample d S → ℝ≥0∞)
    (z : Fin d → ℤ) (x : Sample d S) : ℝ≥0∞ :=
  wt z x * segAvg ρ l (majorant F ρ b u₁ u₂ x) (intVec z) +
    wt z x * faceInt n ρ l (majorant F ρ b u₁ u₂ x) z +
    wt z x * boxAvg l (majorant F ρ b u₁ u₂ x) (intVec z) + wt z x * cellVar F ρ b u₁ u₂ z x +
    wt z x * segAvg ρ l (majorant F ρ b u₁ u₂ x) (intVec z) +
    wt z x * boxAvg l (majorant F ρ b u₁ u₂ x) (intVec z)

/-- The majorant of one cell. -/
noncomputable def cellMaj (F : Level d n S) (ρ θ : Vec d → ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (l : ℝ) (wt : (Fin d → ℤ) → Sample d S → ℝ≥0∞)
    (α γ : ℝ≥0∞) (z : Fin d → ℤ) (x : Sample d S) : ℝ≥0∞ :=
  ENNReal.ofReal ((startCut F ρ θ b u₁ u₂ l x).firstPrice F.U (F.field x z) z) +
    ENNReal.ofReal ((startCut F ρ θ b u₁ u₂ l x).localPrice F.U (F.field x z) z) +
    α * sixVar F ρ b u₁ u₂ l wt z x + γ * (wt z x * zeroVar F ρ b u₁ u₂ l z x)

attribute [local irreducible] majorant cellVar segAvg boxAvg faceInt

variable {F : Level d n S} {ρ θ : Vec d → ℝ} {b : BlockVec d}
  {u₁ u₂ : Sample d S → Contact d n → ℝ} {l : ℝ} {wt : (Fin d → ℤ) → Sample d S → ℝ≥0∞}

theorem measurable_zeroVar (hρ : IsBump ρ)
    (hmF : Measurable fun q : Sample d S × Vec d => minGrad b u₁ u₂ q.1 q.2)
    (hmJ : ∀ y, Measurable fun x => minFlux F ρ b u₁ u₂ x y) (z : Fin d → ℤ) :
    Measurable (zeroVar F ρ b u₁ u₂ l z) := by
  have h1 : Measurable fun x => ENNReal.ofReal
      (vecNormSq (kernelMean ρ (l • 1) (minGrad b u₁ u₂ x) (intVec z))) :=
    ENNReal.measurable_ofReal.comp (continuous_vecNormSq.measurable.comp
      (measurable_mean hρ (l • 1) (G := minGrad b u₁ u₂) hmF _))
  have h2 : Measurable fun x => ENNReal.ofReal
      (vecNormSq (kernelMean ρ (l • 1) (minFlux F ρ b u₁ u₂ x) (intVec z))) :=
    ENNReal.measurable_ofReal.comp (continuous_vecNormSq.measurable.comp
      (measurable_mean hρ (l • 1) (G := minFlux F ρ b u₁ u₂)
        (measurable_minFlux_uncurry hρ hmJ) _))
  exact h1.add h2

theorem measurable_sixVar (hwt : ∀ z, Measurable (wt z))
    (hmV : ∀ w, Measurable (cellVar F ρ b u₁ u₂ w)) (z : Fin d → ℤ) :
    Measurable (sixVar F ρ b u₁ u₂ l wt z) := by
  have hmG : Measurable (Function.uncurry (majorant F ρ b u₁ u₂)) :=
    measurable_majorant F b hmV
  have h1 : Measurable fun x => wt z x * segAvg ρ l (majorant F ρ b u₁ u₂ x) (intVec z) :=
    (hwt z).mul (measurable_segAvg_at ρ l hmG _)
  have h2 : Measurable fun x => wt z x * faceInt n ρ l (majorant F ρ b u₁ u₂ x) z :=
    (hwt z).mul (measurable_faceInt ρ l hmG z)
  have h3 : Measurable fun x => wt z x * boxAvg l (majorant F ρ b u₁ u₂ x) (intVec z) :=
    (hwt z).mul (measurable_boxAvg_at l hmG _)
  have h4 : Measurable fun x => wt z x * cellVar F ρ b u₁ u₂ z x := (hwt z).mul (hmV z)
  exact ((((h1.add h2).add h3).add h4).add h1).add h3

/-- The expected value of the majorant of one cell. -/
theorem lintegral_cellMaj_le (hρ : IsBump ρ) (hl : 0 < l) (hwt : ∀ z, Measurable (wt z))
    (hmV : ∀ w, Measurable (cellVar F ρ b u₁ u₂ w))
    (hmZ : ∀ z, Measurable (zeroVar F ρ b u₁ u₂ l z)) {Q : Measure (Sample d S)} [SFinite Q]
    {B1 a₁ a₂ Zb α γ : ℝ≥0∞} (z : Fin d → ℤ)
    (m₁ : AEMeasurable (fun x => ENNReal.ofReal
      ((startCut F ρ θ b u₁ u₂ l x).firstPrice F.U (F.field x z) z)) Q)
    (m₂ : AEMeasurable (fun x => ENNReal.ofReal
      ((startCut F ρ θ b u₁ u₂ l x).localPrice F.U (F.field x z) z)) Q)
    (i₁ : ∫⁻ x, ENNReal.ofReal
      ((startCut F ρ θ b u₁ u₂ l x).firstPrice F.U (F.field x z) z) ∂Q ≤ a₁)
    (i₂ : ∫⁻ x, ENNReal.ofReal
      ((startCut F ρ θ b u₁ u₂ l x).localPrice F.U (F.field x z) z) ∂Q ≤ a₂)
    (hB : ∀ w, ∫⁻ x, wt z x * cellVar F ρ b u₁ u₂ w x ∂Q ≤ B1)
    (hZ : ∫⁻ x, wt z x * zeroVar F ρ b u₁ u₂ l z x ∂Q ≤ Zb) :
    ∫⁻ x, cellMaj F ρ θ b u₁ u₂ l wt α γ z x ∂Q ≤
      a₁ + a₂ + α * ((ENNReal.ofReal (2 * d) + 5) * ((1 + 5 ^ d) * 5 ^ d * B1)) + γ * Zb := by
  have hmG : Measurable (Function.uncurry (majorant F ρ b u₁ u₂)) :=
    measurable_majorant F b hmV
  have hG : ∀ p, ∫⁻ x, wt z x * majorant F ρ b u₁ u₂ x p ∂Q ≤ (1 + 5 ^ d) * 5 ^ d * B1 :=
    fun p => lintegral_mul_majorant_le F ρ b u₁ u₂ (hwt z) hmV hB p
  obtain ⟨a1, a2, a3⟩ := lintegral_faceInt_le (n := n) (Q := Q) hρ hl (hwt z)
    (G := majorant F ρ b u₁ u₂) hmG hG
  have a4 : ∫⁻ x, wt z x * cellVar F ρ b u₁ u₂ z x ∂Q ≤ (1 + 5 ^ d) * 5 ^ d * B1 := by
    refine (hB z).trans (le_mul_of_one_le_left' ?_)
    exact one_le_mul_of_one_le_of_one_le le_self_add (one_le_pow₀ (by norm_num))
  have hseg : Measurable fun x => wt z x * segAvg ρ l (majorant F ρ b u₁ u₂ x) (intVec z) :=
    (hwt z).mul (measurable_segAvg_at ρ l hmG _)
  have hbox : Measurable fun x => wt z x * boxAvg l (majorant F ρ b u₁ u₂ x) (intVec z) :=
    (hwt z).mul (measurable_boxAvg_at l hmG _)
  have hface : Measurable fun x => wt z x * faceInt n ρ l (majorant F ρ b u₁ u₂ x) z :=
    (hwt z).mul (measurable_faceInt ρ l hmG z)
  have hvar : Measurable fun x => wt z x * cellVar F ρ b u₁ u₂ z x := (hwt z).mul (hmV z)
  have i6 : ∫⁻ x, sixVar F ρ b u₁ u₂ l wt z x ∂Q ≤
      (ENNReal.ofReal (2 * d) + 5) * ((1 + 5 ^ d) * 5 ^ d * B1) :=
    lintegral_six_le hseg hface hbox hvar hseg (a1 _) (a3 _) (a2 _) a4 (a1 _) (a2 _)
  have hmZ' : Measurable fun x => wt z x * zeroVar F ρ b u₁ u₂ l z x := (hwt z).mul (hmZ z)
  unfold cellMaj
  rw [lintegral_cellMajorant_le m₁ m₂ (measurable_sixVar hwt hmV z) hmZ']
  exact add_le_add (add_le_add (add_le_add i₁ i₂) (mul_le_mul_right i6 α))
    (mul_le_mul_right hZ γ)

end Majorant

/-- The trial in one sample against the majorants of the cells. -/
theorem localMin_le_cellMaj {S : Type} [MeasurableSpace S] (F : Level d n S) (σx : Sample d S)
    (ρ θ : Vec d → ℝ) (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ)
    (l r U Θ Mb Cc Cf af cP e₁ Γ : ℝ) (k₀ : ℕ) (x₀ : Vec d) (H : (Fin d → ℤ) → ℝ)
    (hd : 2 ≤ d) (hU : U = F.U) (hρ : IsBump ρ) (hcP : 1 ≤ cP) (hCf : 0 ≤ Cf)
    (hcPe : cP ≤ e₁) (hafe : af ≤ e₁) (hH : ∀ z, 1 ≤ H z)
    (hreg : ∀ z, IsNetwork (F.field σx z) ∧ IsIrreducible (F.field σx z))
    (hdata : CellData (startCut F ρ θ b u₁ u₂ l σx) l r U Θ Mb (majorant F ρ b u₁ u₂ σx))
    (hcell : ∀ z : Fin d → ℤ,
      (∃ R : ℝ, 0 ≤ R ∧ HasLipBound ((startCut F ρ θ b u₁ u₂ l σx).residualMean z) R ∧
        ENNReal.ofReal ((startCut F ρ θ b u₁ u₂ l σx).cellError z R) ≤
          ENNReal.ofReal (Cc * Θ ^ 2 / U) *
          (segAvg ρ l (majorant F ρ b u₁ u₂ σx) (intVec z) +
            faceInt n ρ l (majorant F ρ b u₁ u₂ σx) z +
            boxAvg l (majorant F ρ b u₁ u₂ σx) (intVec z))) ∧
      ENNReal.ofReal ((U * r ^ 2)⁻¹ * areaNormSq (cellVolt
          ((startCut F ρ θ b u₁ u₂ l σx).voltage (startCut F ρ θ b u₁ u₂ l σx).meanPot) z :
            Terminal d n → ℝ)) ≤
        ENNReal.ofReal (Cc * Θ ^ 2 / U) *
          (ENNReal.ofReal (oscVar b.1 (u₁ σx + u₂ σx) z) +
          segAvg ρ l (majorant F ρ b u₁ u₂ σx) (intVec z) +
          boxAvg l (majorant F ρ b u₁ u₂ σx) (intVec z)))
    (hflat : ∀ z : Fin d → ℤ, ∀ p q : Vec d,
      unitPrice F.U (F.field σx z) (cellFlatVolt p) (flatCurrent q) ≤
        Cf * H z ^ af * (vecNormSq p + vecNormSq q))
    (hprice : ∀ (z : Fin d → ℤ) (R : ℝ), 0 ≤ R →
      HasLipBound ((startCut F ρ θ b u₁ u₂ l σx).residualMean z) R →
      let X := startCut F ρ θ b u₁ u₂ l σx
      unitPrice F.U (F.field σx z)
          (cellFlatVolt (X.θ (intVec z) • X.a) + cellVolt (X.voltage X.meanPot) z)
          (flatCurrent (X.θ (intVec z) • X.c) + X.current z) ≤
        cP * (X.firstPrice F.U (F.field σx z) z + X.localPrice F.U (F.field σx z) z +
          unitPrice F.U (F.field σx z) (cellFlatVolt (X.load none (intVec z)).1)
            (flatCurrent (X.load none (intVec z)).2) + H z ^ cP * X.cellError z R))
    (hcor : IsCorrection (cellsMeeting (ellipsoid x₀ ((Γ * r) • F.A)))
      ((startCut F ρ θ b u₁ u₂ l σx).voltage (startCut F ρ θ b u₁ u₂ l σx).meanPot)
      (startCut F ρ θ b u₁ u₂ l σx).current)
    (hzero : ∀ z ∉ supportCells k₀ θ,
      cellVolt ((startCut F ρ θ b u₁ u₂ l σx).voltage (startCut F ρ θ b u₁ u₂ l σx).meanPot) z =
        (0 : Terminal d n → ℝ) ∧ (startCut F ρ θ b u₁ u₂ l σx).current z = 0) :
    localMin F σx r x₀ θ b Γ ≤ (volume (ellipsoid x₀ (r • F.A)))⁻¹ *
      (ENNReal.ofReal cP * ∑' z : supportCells k₀ θ,
        cellMaj F ρ θ b u₁ u₂ l (fun z _ => ENNReal.ofReal (H z ^ e₁))
          (ENNReal.ofReal (Cc * Θ ^ 2 / U)) (ENNReal.ofReal (Cf * Θ ^ 2)) z σx) := by
  have h0 : ∀ z : Fin d → ℤ, unitPrice F.U (F.field σx z)
      (cellFlatVolt (0 : Vec d) : Terminal d n → ℝ) (flatCurrent (0 : Vec d)) = 0 := by
    intro z
    have h1 := hflat z 0 0
    have h2 : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
    rw [h2, add_zero, mul_zero] at h1
    exact le_antisymm h1 (unitPrice_nonneg (hreg z).1 (hreg z).2 _ _ (isZeroTotal_flatCurrent _))
  rw [← ENNReal.tsum_mul_left]
  refine localMin_le_sum F σx θ b r x₀ Γ _ _ hcor (supportCells k₀ θ) (fun z hz =>
    ⟨(hzero z hz).1, (hzero z hz).2, image_eq_zero_of_notMem_tsupport
      (notMem_tsupport_of_notMem hz)⟩) h0 (fun z => ENNReal.ofReal cP *
      cellMaj F ρ θ b u₁ u₂ l (fun z _ => ENNReal.ofReal (H z ^ e₁))
        (ENNReal.ofReal (Cc * Θ ^ 2 / U)) (ENNReal.ofReal (Cf * Θ ^ 2)) z σx) fun z _ => ?_
  obtain ⟨R, hR0, hRlip, herr⟩ := (hcell z).1
  have hHz := hH z
  have hH0 : 0 ≤ H z := zero_le_one.trans hHz
  have hcP0 : 0 ≤ cP := zero_le_one.trans hcP
  have hw : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (H z ^ e₁) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hHz (by linarith))
  set X := startCut F ρ θ b u₁ u₂ l σx with hX
  have h1 : ENNReal.ofReal (H z ^ cP * X.cellError z R) ≤
      ENNReal.ofReal (H z ^ e₁) * ENNReal.ofReal (X.cellError z R) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hH0 _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hHz hcPe)) _
  have h2 : ENNReal.ofReal (F.U * r ^ 2)⁻¹ *
        ENNReal.ofReal (areaNormSq (cellVolt (X.voltage X.meanPot) z : Terminal d n → ℝ)) ≤
      ENNReal.ofReal (Cc * Θ ^ 2 / U) * (ENNReal.ofReal (oscVar b.1 (u₁ σx + u₂ σx) z) +
        segAvg ρ l (majorant F ρ b u₁ u₂ σx) (intVec z) +
        boxAvg l (majorant F ρ b u₁ u₂ σx) (intVec z)) := by
    have hU0 : 0 ≤ (F.U * r ^ 2)⁻¹ := by
      have := hdata.U_pos
      rw [hU] at this
      positivity
    rw [← ENNReal.ofReal_mul hU0, ← hU]
    exact (hcell z).2
  have ho : ENNReal.ofReal (oscVar b.1 (u₁ σx + u₂ σx) z) ≤ cellVar F ρ b u₁ u₂ z σx :=
    le_add_right (le_add_left le_rfl)
  have h3 : ENNReal.ofReal (unitPrice F.U (F.field σx z)
        (cellFlatVolt (X.load none (intVec z)).1)
        (flatCurrent (X.load none (intVec z)).2)) ≤
      ENNReal.ofReal (Cf * Θ ^ 2) *
        (ENNReal.ofReal (H z ^ e₁) * zeroVar F ρ b u₁ u₂ l z σx) := by
    have hθ : |X.θ (intVec z)| ≤ Θ := abs_le_of_isSmoothAt hdata.smooth _
    have hW : 0 ≤ Cf * H z ^ af := mul_nonneg hCf (Real.rpow_nonneg hH0 _)
    have h4 := unitPrice_load_le X (U := F.U) (A := F.field σx z) hW (hflat z) (intVec z) hθ
    have e : vecGrad X.meanPot (intVec z) =
        kernelMean ρ (l • 1) (minGrad b u₁ u₂ σx) (intVec z) :=
      ((MeanPotential.proof d ρ hd hρ).2.1 (l • 1) (posDef_smul_one hdata.l_pos) _
        (lipschitz_Φ X)).2 (intVec z)
    have e2 : X.meanFlux (intVec z) =
        kernelMean ρ (l • 1) (minFlux F ρ b u₁ u₂ σx) (intVec z) := rfl
    rw [e, e2] at h4
    refine (ENNReal.ofReal_le_ofReal h4).trans ?_
    have h5 : Cf * H z ^ af * Θ ^ 2 ≤ Cf * Θ ^ 2 * H z ^ e₁ := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hHz hafe)
        (mul_nonneg hCf (sq_nonneg _))
    have hn : 0 ≤ vecNormSq (kernelMean ρ (l • 1) (minGrad b u₁ u₂ σx) (intVec z)) +
        vecNormSq (kernelMean ρ (l • 1) (minFlux F ρ b u₁ u₂ σx) (intVec z)) :=
      add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
    rw [zeroVar, ← ENNReal.ofReal_add (vecNormSq_nonneg _) (vecNormSq_nonneg _), ← mul_assoc,
      ← ENNReal.ofReal_mul (mul_nonneg hCf (sq_nonneg _)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCf (sq_nonneg _))
        (Real.rpow_nonneg hH0 _))]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h5 hn)
  have hT := cell_term_le (first := ENNReal.ofReal (X.firstPrice F.U (F.field σx z) z))
    (second := ENNReal.ofReal (X.localPrice F.U (F.field σx z) z)) hw herr (le_refl _) ho h3
  have h6 : loadPrice F σx (fun p => θ p • b) (X.voltage X.meanPot) X.current z ≤
      ENNReal.ofReal cP * (ENNReal.ofReal (X.firstPrice F.U (F.field σx z) z) +
        ENNReal.ofReal (X.localPrice F.U (F.field σx z) z) +
        ENNReal.ofReal (H z ^ cP * X.cellError z R) +
        ENNReal.ofReal (unitPrice F.U (F.field σx z) (cellFlatVolt (X.load none (intVec z)).1)
          (flatCurrent (X.load none (intVec z)).2))) := by
    refine (ENNReal.ofReal_le_ofReal (hprice z R hR0 hRlip)).trans ?_
    rw [ENNReal.ofReal_mul hcP0]
    refine mul_le_mul_right ?_ _
    refine ENNReal.ofReal_add_le.trans ?_
    refine (add_le_add_left (ENNReal.ofReal_add_le.trans
      (add_le_add_left ENNReal.ofReal_add_le _)) _).trans_eq ?_
    ring
  have h7 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal cP := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hcP
  refine (add_le_add h6 (le_mul_of_one_le_left' h7)).trans ?_
  rw [← mul_add]
  refine mul_le_mul_right (le_trans ?_ hT) _
  refine (add_le_add (add_le_add (add_le_add_right h1 _) le_rfl) h2).trans_eq ?_
  exact add_right_comm _ _ _

theorem self_le_two_rpow {t : ℝ} (ht : 0 ≤ t) : t ≤ (2 : ℝ) ^ t := by
  rcases le_total 1 t with h | h
  · have h1 := one_add_mul_self_le_rpow_one_add (by norm_num : (-1 : ℝ) ≤ 1) h
    rw [one_add_one_eq_two] at h1
    linarith
  · exact h.trans (Real.one_le_rpow one_le_two ht)

/-- The variable at the center has the moments that (6.16) needs. -/
theorem lqNorm_zeroVar_le {S : Type} [MeasurableSpace S] (F : Level d n S) (ρ : Vec d → ℝ)
    (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) {Q : Measure (Sample d S)}
    [SFinite Q] (hm : ∀ w, Measurable (cellVar F ρ b u₁ u₂ w)) {q l Cc C0 bb K U : ℝ}
    (hq : 1 ≤ q) (hl : 0 < l) (hCc : 1 ≤ Cc) (h2 : 2 ≤ 2 * K * U)
    (hbb : Cc * ((1 + 5 ^ d) * 5 ^ d) + C0 ≤ bb)
    (hA : ∀ w, lqNorm q (cellVar F ρ b u₁ u₂ w) Q ≤ ENNReal.ofReal ((2 * K * U) ^ C0))
    (z : Fin d → ℤ) {Z : Sample d S → ℝ≥0∞}
    (hZ : ∀ᵐ x ∂Q, Z x ≤ ENNReal.ofReal Cc * boxAvg l (majorant F ρ b u₁ u₂ x) (intVec z)) :
    lqNorm q Z Q ≤ ENNReal.ofReal ((2 * K * U) ^ bb) := by
  set N5 : ℝ := (1 + 5 ^ d) * 5 ^ d with hN5
  have hN50 : 0 ≤ N5 := by positivity
  have hCc0 : 0 ≤ Cc := by linarith
  have hCN : 0 ≤ Cc * N5 := mul_nonneg hCc0 hN50
  have hmG : Measurable fun x : Sample d S × Vec d => majorant F ρ b u₁ u₂ x.1 x.2 :=
    measurable_majorant F b hm
  have hbox := lqNorm_boxAvg_sum_le (Q := Q) (cellVar F ρ b u₁ u₂) hm (majorant F ρ b u₁ u₂)
    (fun _ _ => rfl) hmG hq hl hA (intVec z)
  have e : (1 + 5 ^ d : ℝ≥0∞) * 5 ^ d = ENNReal.ofReal N5 := by
    rw [hN5, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  refine (LocalMin.lqNorm_mono_ae (by linarith) hZ).trans ?_
  rw [LocalMin.lqNorm_const_mul (by linarith) ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hbox _).trans ?_
  rw [e, ← ENNReal.ofReal_mul hN50, ← ENNReal.ofReal_mul hCc0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Cc * N5 ≤ (2 * K * U) ^ (Cc * N5) :=
    (self_le_two_rpow hCN).trans (Real.rpow_le_rpow zero_le_two h2 hCN)
  have h3 : (2 * K * U) ^ (Cc * N5) * (2 * K * U) ^ C0 ≤ (2 * K * U) ^ bb := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hbb
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith) _)).trans h3

/-- The constants of the sum of one cell. -/
theorem cellBar_le {K U Θ Cc Cf CL C1 CF CT δ N5 : ℝ} (d : ℕ) (hK : 1 ≤ K) (hU : 1 ≤ U)
    (hCc : 0 ≤ Cc) (hCf : 0 ≤ Cf) (hN : 0 ≤ N5) (h1 : CL ≤ CT) (h2 : C1 ≤ CT) (h3 : CF ≤ CT) :
    lossFactor K U CL δ * ENNReal.ofReal (Θ ^ 2) +
        lossFactor K U CL δ * ENNReal.ofReal (Θ ^ 2) +
        ENNReal.ofReal (Cc * Θ ^ 2 / U) * ((ENNReal.ofReal (2 * d) + 5) *
          (ENNReal.ofReal N5 * (lossFactor K U C1 δ * ENNReal.ofReal (2 * U)))) +
        ENNReal.ofReal (Cf * Θ ^ 2) * (2 * lossFactor K U CF δ) ≤
      ENNReal.ofReal (2 + Cc * ((2 * d + 5) * (2 * N5)) + Cf * 2) * lossFactor K U CT δ *
        ENNReal.ofReal (Θ ^ 2) := by
  have hU0 : 0 < U := by linarith
  have l1 : lossFactor K U CL δ ≤ lossFactor K U CT δ := lossFactor_mono hK hU h1 le_rfl
  have l2 : lossFactor K U C1 δ ≤ lossFactor K U CT δ := lossFactor_mono hK hU h2 le_rfl
  have l3 : lossFactor K U CF δ ≤ lossFactor K U CT δ := lossFactor_mono hK hU h3 le_rfl
  have h0 : 0 ≤ Cc * ((2 * d + 5) * (2 * N5)) := mul_nonneg hCc (by positivity)
  have h5 : 0 ≤ Cc * Θ ^ 2 / U := div_nonneg (mul_nonneg hCc (sq_nonneg _)) hU0.le
  have e5 : (ENNReal.ofReal (2 * d) + 5) = ENNReal.ofReal (2 * d + 5) := by
    rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_ofNat]
  have e6 : ENNReal.ofReal (Cc * Θ ^ 2 / U) * ENNReal.ofReal (2 * d + 5) * ENNReal.ofReal N5 *
      ENNReal.ofReal (2 * U) =
      ENNReal.ofReal (Cc * ((2 * d + 5) * (2 * N5))) * ENNReal.ofReal (Θ ^ 2) := by
    have e : Cc * Θ ^ 2 / U * (2 * d + 5) * N5 * (2 * U) =
        Cc * ((2 * d + 5) * (2 * N5)) * Θ ^ 2 := by
      field_simp
    rw [← ENNReal.ofReal_mul h5, ← ENNReal.ofReal_mul (mul_nonneg h5 (by positivity)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg h5 (by positivity)) hN), e,
      ENNReal.ofReal_mul h0]
  have j1 : ENNReal.ofReal (Cc * Θ ^ 2 / U) * ((ENNReal.ofReal (2 * d) + 5) *
      (ENNReal.ofReal N5 * (lossFactor K U C1 δ * ENNReal.ofReal (2 * U)))) ≤
      ENNReal.ofReal (Cc * ((2 * d + 5) * (2 * N5))) * lossFactor K U CT δ *
        ENNReal.ofReal (Θ ^ 2) := by
    have e : ENNReal.ofReal (Cc * Θ ^ 2 / U) * ((ENNReal.ofReal (2 * d) + 5) *
        (ENNReal.ofReal N5 * (lossFactor K U C1 δ * ENNReal.ofReal (2 * U)))) =
        (ENNReal.ofReal (Cc * Θ ^ 2 / U) * ENNReal.ofReal (2 * d + 5) * ENNReal.ofReal N5 *
          ENNReal.ofReal (2 * U)) * lossFactor K U C1 δ := by
      rw [e5]; ring
    rw [e, e6, mul_right_comm]
    exact mul_le_mul_left (mul_le_mul_right l2 _) _
  have j2 : ENNReal.ofReal (Cf * Θ ^ 2) * (2 * lossFactor K U CF δ) ≤
      ENNReal.ofReal (Cf * 2) * lossFactor K U CT δ * ENNReal.ofReal (Θ ^ 2) := by
    refine (mul_le_mul_right (mul_le_mul_right l3 _) _).trans_eq ?_
    rw [ENNReal.ofReal_mul hCf, ENNReal.ofReal_mul hCf, ENNReal.ofReal_ofNat]
    ring
  have j0 : lossFactor K U CL δ * ENNReal.ofReal (Θ ^ 2) +
      lossFactor K U CL δ * ENNReal.ofReal (Θ ^ 2) ≤
      ENNReal.ofReal 2 * lossFactor K U CT δ * ENNReal.ofReal (Θ ^ 2) := by
    refine (add_le_add (mul_le_mul_left l1 _) (mul_le_mul_left l1 _)).trans_eq ?_
    rw [ENNReal.ofReal_ofNat]
    ring
  refine (add_le_add (add_le_add j0 j1) j2).trans_eq ?_
  rw [ENNReal.ofReal_add (add_nonneg zero_le_two h0) (mul_nonneg hCf zero_le_two),
    ENNReal.ofReal_add zero_le_two h0]
  ring

attribute [local irreducible] majorant cellVar segAvg boxAvg faceInt

theorem startFirstMoment_of (hCC : CutCorrection.Stmt) (hFB : FieldBounds.Stmt)
    (hFI : FieldIdentities.Stmt) (hLPM : LocalPriceMeans.Stmt) : StartFirstMoment.Stmt := by
  intro d hd
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  obtain ⟨k₀, hcorr⟩ := hCC d hd2
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = d * (k₀ + 1) := ⟨_, rfl⟩
  have hs₀0 : 0 ≤ s₀ := by rw [hs₀]; positivity
  refine ⟨1 + s₀, by linarith, ?_⟩
  intro 𝔟 E₀ β e s b₀ c E hE₀ hβ hs hb₀ hβs hc hE hflat s' a C₀ δ₁ M cw ha hδ₁ δ hδ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  obtain ⟨ρ, hρ⟩ := exists_isBump d
  obtain ⟨Mb, -, hMb, hdMb⟩ := exists_bump_bounds hρ
  obtain ⟨Cc, hCc, hcell⟩ := exists_cell_bounds MeanPotential.proof d hd2 Mb
  obtain ⟨Cf, af, hCf, -, hflatP⟩ := LocalMin.exists_flatPrice_bound hd1 hc
  obtain ⟨cP, hcP, htrial⟩ := trial_price_le LocalPrices.proof hCC hd2 0 (max 1 s'.c)
    (le_max_left _ _)
  obtain ⟨p₁, hp₁, hFB'⟩ := hFB d 𝔟 s' c a C₀ δ₁ M cw hd hc ha hδ₁
  obtain ⟨C0, hC0, hbounds⟩ := hFB' ρ hρ 0 0 0 (δ / 2) le_rfl hδ2
  obtain ⟨CA, hCA, hinv⟩ := exists_abs_inv_le MeanComparison.proof hd1 s' C₀
  obtain ⟨CF, hCF, hFL⟩ := hflat ρ ρ hρ hρ (δ / 2) hδ2
  obtain ⟨CL, hCL, hmean⟩ := hLPM d 𝔟 s' c a C₀ δ₁ M cw hd hc ha hδ₁ ρ ρ hρ hρ 0 0 δ le_rfl hδ
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : ℝ, e₁ = max (max cP af) 1 := ⟨_, rfl⟩
  have he1 : 1 ≤ e₁ := he₁ ▸ le_max_right _ _
  have hcPe : cP ≤ e₁ := he₁ ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hafe : af ≤ e₁ := he₁ ▸ (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨N5, hN5⟩ : ∃ N5 : ℝ, N5 = (1 + 5 ^ d) * 5 ^ d := ⟨_, rfl⟩
  have hN50 : 0 ≤ N5 := by rw [hN5]; positivity
  have hCcN : 0 ≤ Cc * N5 := mul_nonneg (by linarith) hN50
  obtain ⟨bb, hbb⟩ : ∃ bb : ℝ, bb = C0 + Cc * N5 + 1 := ⟨_, rfl⟩
  have hbb1 : 1 ≤ bb := by linarith
  obtain ⟨cW, hW⟩ := weighted_le d s' e₁ bb (p₁ / 2) (δ / 2) hd1 he1 hbb1 (by linarith) hδ2
  obtain ⟨DΘ, hDΘ⟩ : ∃ DΘ : ℝ, DΘ = 2 * (1 + d + CA) := ⟨_, rfl⟩
  have hDΘ0 : 0 ≤ DΘ := by rw [hDΘ]; positivity
  obtain ⟨cW', hcW'⟩ : ∃ cW' : ℝ, cW' = max cW 0 := ⟨_, rfl⟩
  have hcW0 : 0 ≤ cW' := hcW' ▸ le_max_right _ _
  obtain ⟨CT, hCT⟩ : ∃ CT : ℝ, CT = CL + (cW' + C0) + (cW' + CF) := ⟨_, rfl⟩
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : ℝ, κ₁ = 2 + Cc * ((2 * d + 5) * (2 * N5)) + Cf * 2 := ⟨_, rfl⟩
  obtain ⟨Dv, hDv⟩ : ∃ Dv : ℝ, Dv = (1 + s₀ + d) ^ d := ⟨_, rfl⟩
  have hDv0 : 0 ≤ Dv := by rw [hDv]; positivity
  refine ⟨max (cP * Dv * κ₁) 0 + CT + 2 * DΘ, ?_, ?_⟩
  · have := le_max_right (cP * Dv * κ₁) 0
    linarith
  intro n S _ _ V K hn hK F m κ₀ T₀ hm hT1 hTM hDEC x₀ θ b r hθ
  have hF := hm.level
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have hnet : ∀ᵐ x ∂V.law, ∀ z, 1 ≤ V.weight (x z) ∧
      IsRegularCellMap F.U (max 1 s'.c) (V.weight (x z)) (F.field x z) := by
    filter_upwards [hm.environment.isNetworkField] with x hx z
    exact ⟨hx.one_le_H z, (hx.regular z).mono hU0.le (hx.one_le_H z) (le_max_right _ _)
      (zero_le_one.trans (le_max_left _ _))⟩
  refine lintegral_localMin_le_of_form_one hF (hnet.mono fun x hx z =>
    ⟨(hx z).2.isNetwork, (hx z).2.isIrreducible⟩) (fun b hb => ?_) b
  -- the radius
  obtain ⟨hA, hAinv⟩ := hinv 𝔟 c n S V K hK F m κ₀ T₀ a δ₁ cw hm hDEC
  obtain ⟨hS1, hS2, -⟩ := hE₀.one_level β e c E hβ hc hE n S V K hn hK hm.cellEnv F hF
  have e3 : 3 * (b₀ / 3) = b₀ := by ring
  have hfr := first_radius hd1 hU (β := β) (e := e) (E := E) (K := K) (Δ := b₀ / 3)
    (by rw [e3]; linarith) hS1 hS2
  simp only [e3] at hfr
  obtain ⟨hr0, hsq, hr2, hrad⟩ := hfr
  have hr0' : 0 < r := hr0
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = F.U ^ s := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := hl ▸ Real.one_le_rpow hU (by linarith)
  have hl0 : 0 < l := by linarith
  have hUl : F.U ≤ l ^ 2 := by
    rw [hl, ← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
    conv_lhs => rw [← Real.rpow_one F.U]
    exact Real.rpow_le_rpow_of_exponent_le hU (by push_cast; linarith)
  have hlr : F.U * l ^ 2 ≤ r ^ 2 := by
    have h1 : F.U ^ (s + 1 / 2) ≤ r := by
      refine (Real.rpow_le_rpow_of_exponent_le hU (by linarith : s + 1 / 2 ≤ β + -b₀)).trans ?_
      rw [Real.rpow_add hU0]
      exact mul_le_mul_of_nonneg_right hS1 (Real.rpow_nonneg hU0.le _)
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hU0.le _) h1 2
    refine le_of_eq_of_le ?_ h2
    have e4 : F.U ^ (s + 1 / 2) = l * F.U ^ (1 / 2 : ℝ) := hl ▸ Real.rpow_add hU0 _ _
    have e5 : (F.U ^ (1 / 2 : ℝ)) ^ 2 = F.U := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hU0.le]
    rw [e4, mul_pow, e5, mul_comm]
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ, Θ = (2 * K) ^ DΘ := ⟨_, rfl⟩
  have hΘ1 : 1 ≤ Θ := hΘ ▸ Real.one_le_rpow h2K hDΘ0
  have hsm : IsSmoothAt r Θ θ := by
    rw [hΘ, hDΘ]
    exact hθ.isSmoothAt_rpow hK hCA hA.det_pos.ne'.isUnit hAinv le_rfl
  have hrA : (r • F.A).PosDef := hA.smul hr0'
  have hν0 : volume (ellipsoid x₀ (r • F.A)) ≠ 0 := volume_ellipsoid_ne_zero x₀ hrA
  have hνt : volume (ellipsoid x₀ (r • F.A)) ≠ ⊤ := volume_ellipsoid_ne_top x₀ _
  -- the minimizing pair and its fields
  obtain ⟨u₁, u₂, hu⟩ := hDEC.exists_isMinimizer b
  obtain ⟨hmJ, hmF, hbd⟩ := hbounds n S V K hn hK F m κ₀ T₀ hm hT1 hTM hDEC b u₁ u₂ hb hu
  obtain ⟨-, hJs, hJd, -, -⟩ := hFI d 𝔟 s' c a C₀ δ₁ M cw hd hc ha hδ₁ ρ hρ n S V K hn hK F m κ₀
    T₀ hm hT1 hTM hDEC b u₁ u₂ hb hu
  have hmu : ∀ y, Measurable fun x => (u₁ x + u₂ x) y := fun y =>
    (hu.forward.measurable_volt y).add (hu.adjoint.measurable_volt y)
  have hmH : ∀ z y, Measurable fun x => pairCurrent F (u₁ x) (u₂ x) x z y := by
    intro z y
    have e : (fun x => pairCurrent F (u₁ x) (u₂ x) x z y) = fun x =>
        (F.bareEnv V).physCurrent F.U u₁ x z y -
          (F.bareEnv V).transpose.physCurrent F.U u₂ x z y :=
      funext fun x => congrFun (smul_sub (√F.U) _ _) y
    rw [e]
    exact (hu.forward.measurable_current z y).sub (hu.adjoint.measurable_current z y)
  have hmV : ∀ w, Measurable (cellVar F ρ b u₁ u₂ w) := fun w =>
    measurable_cellVar hρ F b hmF hmu hmH w
  have hmZ : ∀ z, Measurable (zeroVar F ρ b u₁ u₂ l z) := fun z =>
    measurable_zeroVar hρ hmF hmJ z
  have hQ : IsProbabilityMeasure V.law := hm.cellEnv.isProbabilityMeasure
  have hmwt : Measurable V.weight := hm.cellEnv.measurable_weight
  obtain ⟨wt, hwt⟩ : ∃ wt : (Fin d → ℤ) → Sample d S → ℝ≥0∞,
      wt = fun z x => ENNReal.ofReal (V.weight (x z) ^ e₁) := ⟨_, rfl⟩
  have hmw : ∀ z, Measurable (wt z) := fun z => by
    rw [hwt]
    exact ENNReal.measurable_ofReal.comp ((hmwt.comp (measurable_pi_apply z)).pow_const _)
  -- the variable of a cell
  have hVar : ∀ w, ∫⁻ x, cellVar F ρ b u₁ u₂ w x ∂V.law ≤
        lossFactor K F.U C0 (δ / 2) * ENNReal.ofReal F.U ∧
      lqNorm (p₁ / 2) (cellVar F ρ b u₁ u₂ w) V.law ≤ ENNReal.ofReal ((2 * K * F.U) ^ C0) := by
    intro w
    have h := hbd Fin.elim0 w w (by simp [latticeBox])
    simp only [cellVar_eq, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h
    exact h
  have h2KU : 2 ≤ 2 * K * F.U := by
    have : (1 : ℝ) * 1 ≤ K * F.U := mul_le_mul hK.le hU zero_le_one (by linarith)
    nlinarith
  have hW' : ∀ z (Z : Sample d S → ℝ≥0∞), Measurable Z →
      lqNorm (p₁ / 2) Z V.law ≤ ENNReal.ofReal ((2 * K * F.U) ^ bb) →
      ∫⁻ x, wt z x * Z x ∂V.law ≤
        lossFactor K F.U cW' (δ / 2) * (∫⁻ x, Z x ∂V.law + ENNReal.ofReal F.U⁻¹) := by
    intro z Z hZ hN
    have h := hW n S (F.walkEnv V m κ₀) K F.U hK.le hU hm.environment z Z hZ hN
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (h.trans
      (mul_le_mul_left (lossFactor_mono hK.le hU (hcW' ▸ le_max_left _ _) le_rfl) _))
    filter_upwards [hnet] with x hx
    have e : ENNReal.ofReal (V.weight (x z)) ^ e₁ = wt z x := by
      rw [hwt]
      exact ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans (hx z).1) (by linarith)
    exact congrArg (· * Z x) e.symm
  have hwVar : ∀ z w, ∫⁻ x, wt z x * cellVar F ρ b u₁ u₂ w x ∂V.law ≤
      lossFactor K F.U (cW' + C0) δ * ENNReal.ofReal (2 * F.U) := by
    intro z w
    have hpow0 : (2 * K * F.U) ^ C0 ≤ (2 * K * F.U) ^ bb :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    refine (hW' z _ (hmV w) ((hVar w).2.trans (ENNReal.ofReal_le_ofReal hpow0))).trans ?_
    have h1 : ∫⁻ x, cellVar F ρ b u₁ u₂ w x ∂V.law + ENNReal.ofReal F.U⁻¹ ≤
        lossFactor K F.U C0 (δ / 2) * ENNReal.ofReal (2 * F.U) := by
      have h2 : ENNReal.ofReal F.U⁻¹ ≤
          lossFactor K F.U C0 (δ / 2) * ENNReal.ofReal F.U := by
        refine le_trans (ENNReal.ofReal_le_ofReal ((inv_le_one_of_one_le₀ hU).trans hU)) ?_
        exact le_mul_of_one_le_left' (one_le_lossFactor hK.le hU hC0 hδ2.le)
      refine (add_le_add (hVar w).1 h2).trans_eq ?_
      rw [← mul_add, ← ENNReal.ofReal_add hU0.le hU0.le, two_mul]
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [← mul_assoc, lossFactor_mul hK.le hU, add_halves]
  -- the data of one cell
  have hgood : ∀ᵐ x ∂V.law, CellData (startCut F ρ θ b u₁ u₂ l x) l r F.U Θ Mb
      (majorant F ρ b u₁ u₂ x) := by
    filter_upwards [hu.isCurrentField, hJs, hJd] with x h1 h2 h3
    have hmG : Measurable (Function.uncurry (majorant F ρ b u₁ u₂)) :=
      measurable_majorant F b hmV
    exact
      { adm := ⟨hρ, hρ, hθ.contDiff, hθ.hasCompactSupport, h1,
          fun _ => posDef_smul_one hl0, fun i => i.elim0⟩
        length := rfl, one_le_U := hU, U_le := hUl, one_le_l := hl1, le_r := hlr
        r_pos := hr0', one_le_Θ := hΘ1, smooth := hsm, χ_le := hMb, dχ_le := hdMb
        meas := hmG.of_uncurry_left
        bound := ae_le_majorant hρ F b u₁ u₂ x
        smoothJ := contDiff_fluxField hρ _ fun z => (h2 z).1
        divJ := h3 }
  -- the value at the center, by `FLAT`
  have hEZ : ∀ z, ∫⁻ x, zeroVar F ρ b u₁ u₂ l z x ∂V.law ≤ lossFactor K F.U CF (δ / 2) := by
    intro z
    have h := hFL n S V K hn hK hm.cellEnv F hF b u₁ u₂ hb hu 0 (Nat.zero_le _) Fin.elim0
      (intVec z)
    have e : ∀ (L : Mat d) (f : Vec d → Vec d) (p : Vec d), coordDeriv L Fin.elim0 f p = f p :=
      fun L f p => by simp [coordDeriv, iteratedFDeriv_zero_apply]
    simp only [← hl, e, meanNormSq] at h
    unfold zeroVar
    have hm1 : Measurable fun x => ENNReal.ofReal
        (vecNormSq (kernelMean ρ (l • 1) (minGrad b u₁ u₂ x) (intVec z))) :=
      ENNReal.measurable_ofReal.comp (continuous_vecNormSq.measurable.comp
        (measurable_mean hρ (l • 1) (G := minGrad b u₁ u₂) hmF _))
    rw [lintegral_add_left hm1]
    exact h
  have hZw : ∀ z, ∫⁻ x, wt z x * zeroVar F ρ b u₁ u₂ l z x ∂V.law ≤
      2 * lossFactor K F.U (cW' + CF) δ := by
    intro z
    have hZle : ∀ᵐ x ∂V.law, zeroVar F ρ b u₁ u₂ l z x ≤
        ENNReal.ofReal Cc * boxAvg l (majorant F ρ b u₁ u₂ x) (intVec z) := by
      filter_upwards [hgood] with x hx
      obtain ⟨-, -, h3⟩ := hcell n _ l r F.U Θ _ hx z
      have e : vecGrad (startCut F ρ θ b u₁ u₂ l x).meanPot (intVec z) =
          kernelMean ρ (l • 1) (minGrad b u₁ u₂ x) (intVec z) :=
        ((MeanPotential.proof d ρ hd2 hρ).2.1 (l • 1) (posDef_smul_one hl0) _
          (lipschitz_Φ (startCut F ρ θ b u₁ u₂ l x))).2 (intVec z)
      have e2 : (startCut F ρ θ b u₁ u₂ l x).meanFlux (intVec z) =
          kernelMean ρ (l • 1) (minFlux F ρ b u₁ u₂ x) (intVec z) := rfl
      rw [e, e2, ENNReal.ofReal_add (vecNormSq_nonneg _) (vecNormSq_nonneg _)] at h3
      exact h3
    have hZN := lqNorm_zeroVar_le F ρ b u₁ u₂ (Q := V.law) hmV (q := p₁ / 2) (l := l)
      (bb := bb) (K := K) (U := F.U) (by linarith) hl0 hCc h2KU (by rw [← hN5]; linarith)
      (fun w => (hVar w).2) z hZle
    have h2 : ∫⁻ x, zeroVar F ρ b u₁ u₂ l z x ∂V.law + ENNReal.ofReal F.U⁻¹ ≤
        2 * lossFactor K F.U CF (δ / 2) := by
      rw [two_mul]
      refine add_le_add (hEZ z) ?_
      refine le_trans (ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hU)) ?_
      rw [ENNReal.ofReal_one]
      exact one_le_lossFactor hK.le hU hCF hδ2.le
    refine (hW' z _ (hmZ z) hZN).trans ((mul_le_mul_right h2 _).trans_eq ?_)
    rw [mul_left_comm, lossFactor_mul hK.le hU, add_halves]
  -- the expected prices of the first terms
  have hself : ∀ z : Fin d → ℤ, z ∈ latticeBox 0 z := fun z => by simp [latticeBox]
  have hP := fun z => hmean n S V K hn hK F m κ₀ T₀ hm hT1 hTM hDEC b u₁ u₂ hb hu 0
    (fun _ => l • 1) (fun i => i.elim0) r Θ θ hsq (zero_le_one.trans hΘ1) hsm z z (hself z)
  simp only [Real.rpow_zero, one_mul] at hP
  have m₁ : ∀ z, AEMeasurable (fun x => ENNReal.ofReal
      ((startCut F ρ θ b u₁ u₂ l x).firstPrice F.U (F.field x z) z)) V.law := fun z => (hP z).1.1
  have m₂ : ∀ z, AEMeasurable (fun x => ENNReal.ofReal
      ((startCut F ρ θ b u₁ u₂ l x).localPrice F.U (F.field x z) z)) V.law := fun z => (hP z).2.1
  have i₁ : ∀ z, ∫⁻ x, ENNReal.ofReal
      ((startCut F ρ θ b u₁ u₂ l x).firstPrice F.U (F.field x z) z) ∂V.law ≤
      lossFactor K F.U CL δ * ENNReal.ofReal (Θ ^ 2) := fun z => (hP z).1.2
  have i₂ : ∀ z, ∫⁻ x, ENNReal.ofReal
      ((startCut F ρ θ b u₁ u₂ l x).localPrice F.U (F.field x z) z) ∂V.law ≤
      lossFactor K F.U CL δ * ENNReal.ofReal (Θ ^ 2) := by
    intro z
    refine (hP z).2.2.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (sq_nonneg _) ((div_le_one (pow_pos hr0' 2)).2 hr2)
  -- the majorant of one cell
  obtain ⟨α, hα⟩ : ∃ α : ℝ≥0∞, α = ENNReal.ofReal (Cc * Θ ^ 2 / F.U) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ≥0∞, γ = ENNReal.ofReal (Cf * Θ ^ 2) := ⟨_, rfl⟩
  have hmM : ∀ z, AEMeasurable (cellMaj F ρ θ b u₁ u₂ l wt α γ z) V.law := fun z => by
    have h6 : Measurable fun x => α * sixVar F ρ b u₁ u₂ l wt z x :=
      (measurable_sixVar hmw hmV z).const_mul α
    have h7 : Measurable fun x => γ * (wt z x * zeroVar F ρ b u₁ u₂ l z x) :=
      ((hmw z).mul (hmZ z)).const_mul γ
    exact (((m₁ z).add (m₂ z)).add h6.aemeasurable).add h7.aemeasurable
  obtain ⟨Mbar, hMbar⟩ : ∃ Mbar : ℝ≥0∞,
      Mbar = ENNReal.ofReal κ₁ * lossFactor K F.U CT δ * ENNReal.ofReal (Θ ^ 2) := ⟨_, rfl⟩
  have iM : ∀ z, ∫⁻ x, cellMaj F ρ θ b u₁ u₂ l wt α γ z x ∂V.law ≤ Mbar := by
    intro z
    refine (lintegral_cellMaj_le hρ hl0 hmw hmV hmZ z (m₁ z) (m₂ z) (i₁ z) (i₂ z) (hwVar z)
      (hZw z)).trans ?_
    have eN : (1 + 5 ^ d : ℝ≥0∞) * 5 ^ d = ENNReal.ofReal N5 := by
      rw [hN5, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hMbar, hκ₁, eN, hα, hγ]
    exact cellBar_le d hK.le hU (by linarith) hCf hN50 (by linarith) (by linarith) (by linarith)
  -- the trial in one sample
  have hmem : ∀ z ∈ supportCells k₀ θ, intVec z ∈ ellipsoid x₀ ((1 + s₀) • (r • F.A)) :=
    fun z hz => by
      rw [hs₀]
      exact intVec_mem_of_supportCells hrA hrad hθ.support k₀ hz
  have hsub : supportCells k₀ θ ⊆
      cellsMeeting (ellipsoid x₀ (((2 * K) ^ (1 + s₀) * r) • F.A)) := fun z hz => by
    refine ⟨0, fun i => by norm_num, ?_⟩
    rw [add_zero]
    have := hmem z hz
    rw [smul_smul] at this
    refine ellipsoid_smul_subset x₀ F.A (mul_nonneg (by linarith) hr0'.le) ?_ this
    exact mul_le_mul_of_nonneg_right (le_two_mul_rpow hK (by linarith)) hr0'.le
  have hpt : ∀ᵐ x ∂V.law, localMin F x r x₀ θ b ((2 * K) ^ (1 + s₀)) ≤
      (volume (ellipsoid x₀ (r • F.A)))⁻¹ * (ENNReal.ofReal cP *
        ∑' z : supportCells k₀ θ, cellMaj F ρ θ b u₁ u₂ l wt α γ z x) := by
    filter_upwards [hgood, hnet, hflatP n S V F hF] with x hx hx2 hx3
    have h0 := (hcorr n 0 (startCut F ρ θ b u₁ u₂ l x) hx.adm).1
      (startCut F ρ θ b u₁ u₂ l x).meanPot
    have h := localMin_le_cellMaj F x ρ θ b u₁ u₂ l r F.U Θ Mb Cc Cf af cP e₁
      ((2 * K) ^ (1 + s₀)) k₀ x₀ (fun z => V.weight (x z)) hd2 rfl hρ hcP hCf hcPe hafe
      (fun z => (hx2 z).1) (fun z => ⟨(hx2 z).2.isNetwork, (hx2 z).2.isIrreducible⟩) hx
      (fun z => ⟨(hcell n _ l r F.U Θ _ hx z).1, (hcell n _ l r F.U Θ _ hx z).2.1⟩)
      (fun z p q => hx3 z (hx2 z).1 p q)
      (fun z R hR0 hRlip => by
        have h := htrial n F.U (V.weight (x z)) hU (hx2 z).1 (F.field x z) (hx2 z).2
          (startCut F ρ θ b u₁ u₂ l x) hx.adm z R hR0 hRlip (fun _ => 0) (fun _ _ => 0)
          (fun _ => by simp [IsZeroTotal])
        have hv : cellVolt (0 : Contact d n → ℝ) z = 0 := rfl
        have hj : (fun _ : Fin d → ℤ => (0 : Terminal d n → ℝ)) = 0 := rfl
        simp only [Finset.sum_const_zero, add_zero, hj, Fintype.sum_option, Finset.univ_eq_empty,
          Finset.sum_empty, hv] at h
        exact h)
      (h0.mono hsub) (fun z hz => ⟨h0.volt_eq_zero z hz, h0.current_eq_zero z hz⟩)
    rw [hwt, hα, hγ]
    exact h
  have hcount : ∑' _z : supportCells k₀ θ, (1 : ℝ≥0∞) ≤
      ENNReal.ofReal Dv * volume (ellipsoid x₀ (r • F.A)) := by
    rw [hDv]
    exact tsum_cells_le hrA hrad (by linarith) _ hmem
  have hsum : ∫⁻ x, ∑' z : supportCells k₀ θ, cellMaj F ρ θ b u₁ u₂ l wt α γ z x ∂V.law ≤
      ENNReal.ofReal Dv * volume (ellipsoid x₀ (r • F.A)) * Mbar := by
    rw [lintegral_tsum fun z : supportCells k₀ θ => hmM z]
    calc ∑' z : supportCells k₀ θ, ∫⁻ x, cellMaj F ρ θ b u₁ u₂ l wt α γ z x ∂V.law
        ≤ ∑' _z : supportCells k₀ θ, 1 * Mbar :=
          ENNReal.tsum_le_tsum fun z => by rw [one_mul]; exact iM z
      _ = (∑' _z : supportCells k₀ θ, 1) * Mbar := ENNReal.tsum_mul_right
      _ ≤ _ := mul_le_mul_left hcount _
  have hcP0 : 0 ≤ cP := by linarith
  have hfin : ∀ ν : ℝ≥0∞, ν ≠ 0 → ν ≠ ⊤ →
      ν⁻¹ * (ENNReal.ofReal cP * (ENNReal.ofReal Dv * ν * Mbar)) ≤
      lossFactor K F.U (max (cP * Dv * κ₁) 0 + CT + 2 * DΘ) δ := by
    intro ν h0 ht
    have e : Θ ^ 2 = (2 * K) ^ (2 * DΘ) := by
      rw [hΘ, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1
      push_cast
      ring
    calc ν⁻¹ * (ENNReal.ofReal cP * (ENNReal.ofReal Dv * ν * Mbar))
        = (ν⁻¹ * ν) * (ENNReal.ofReal cP * ENNReal.ofReal Dv * Mbar) := by ring
      _ = ENNReal.ofReal (cP * Dv * κ₁) * lossFactor K F.U CT δ * ENNReal.ofReal (Θ ^ 2) := by
          rw [ENNReal.inv_mul_cancel h0 ht, one_mul, hMbar,
            ENNReal.ofReal_mul (mul_nonneg hcP0 hDv0), ENNReal.ofReal_mul hcP0]
          ring
      _ ≤ _ := by
          rw [e]
          exact lossFactor_absorb hK hU
  calc ∫⁻ x, localMin F x r x₀ θ b ((2 * K) ^ (1 + s₀)) ∂V.law
      ≤ ∫⁻ x, (volume (ellipsoid x₀ (r • F.A)))⁻¹ * (ENNReal.ofReal cP *
          ∑' z : supportCells k₀ θ, cellMaj F ρ θ b u₁ u₂ l wt α γ z x) ∂V.law :=
        lintegral_mono_ae hpt
    _ = (volume (ellipsoid x₀ (r • F.A)))⁻¹ * (ENNReal.ofReal cP *
          ∫⁻ x, ∑' z : supportCells k₀ θ, cellMaj F ρ θ b u₁ u₂ l wt α γ z x ∂V.law) := by
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hν0),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ (volume (ellipsoid x₀ (r • F.A)))⁻¹ * (ENNReal.ofReal cP *
          (ENNReal.ofReal Dv * volume (ellipsoid x₀ (r • F.A)) * Mbar)) := by gcongr
    _ ≤ _ := hfin _ hν0 hνt

end HDHC.K9
