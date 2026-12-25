module

public import HDHC.Proofs.Exterior.ThinProposition
public import HDHC.Statements.Exterior.CutChange
public import HDHC.Statements.Exterior.MaxWeightMoments
public import HDHC.Statements.Exterior.SampleRegularity
public import HDHC.Statements.Exterior.ThinScales
public import HDHC.Statements.Exterior.TotalCosts
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Assembly: a good phase

Node E45, part b. The mean over the phase is replaced by the choice of one phase that is good for
three sums.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-! ## The choice of the phase -/

/-- The phases for which the point `c` has distance at most `R` from one of the planes `λ + j b`. -/
def badPhases (b R c : ℝ) : Set ℝ := {lam | ∃ j : ℤ, |c - lam - j * b| ≤ R}

theorem badPhases_eq (b R c : ℝ) :
    badPhases b R c = ⋃ j : ℤ, Set.Icc (c - j * b - R) (c - j * b + R) := by
  ext lam
  simp only [badPhases, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Icc, abs_le]
  refine exists_congr fun j => ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
    fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩

theorem measurableSet_badPhases (b R c : ℝ) : MeasurableSet (badPhases b R c) := by
  rw [badPhases_eq]
  exact MeasurableSet.iUnion fun j => measurableSet_Icc

/-- In one period the bad phases of a point have measure at most a constant. -/
theorem volume_badPhases_le {b R : ℝ} (hb : 1 ≤ b) (hR : 0 ≤ R) (c : ℝ) :
    volume (badPhases b R c ∩ Set.Ico 0 b) ≤ ENNReal.ofReal ((2 * R + 4) * (2 * R)) := by
  have hb0 : 0 < b := by linarith
  set I := Finset.Icc ⌈(c - R) / b - 1⌉ ⌊(c + R) / b⌋ with hI
  have hsub : badPhases b R c ∩ Set.Ico 0 b ⊆
      ⋃ j ∈ I, Set.Icc (c - j * b - R) (c - j * b + R) := by
    rintro lam ⟨h1, h2, h3⟩
    rw [badPhases_eq, Set.mem_iUnion] at h1
    obtain ⟨j, h4, h5⟩ := h1
    refine Set.mem_iUnion₂.2 ⟨j, Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, h4, h5⟩
    · rw [sub_le_iff_le_add, div_le_iff₀ hb0]
      nlinarith
    · rw [le_div_iff₀ hb0]
      linarith
  have hcard : (I.card : ℝ) ≤ 2 * R + 4 := by
    have h1 : (I.card : ℤ) = max (⌊(c + R) / b⌋ + 1 - ⌈(c - R) / b - 1⌉) 0 := by
      rw [hI, Int.card_Icc, Int.toNat_eq_max]
    have h2 : (I.card : ℝ) = max ((⌊(c + R) / b⌋ : ℝ) + 1 - ⌈(c - R) / b - 1⌉) 0 := by
      exact_mod_cast h1
    rw [h2]
    refine max_le ?_ (by linarith)
    have h3 := Int.floor_le ((c + R) / b)
    have h4 := Int.le_ceil ((c - R) / b - 1)
    have h5 : (c + R) / b - (c - R) / b = 2 * R / b := by ring
    have h6 : 2 * R / b ≤ 2 * R := div_le_self (by linarith) hb
    linarith
  calc volume (badPhases b R c ∩ Set.Ico 0 b)
      ≤ ∑ j ∈ I, volume (Set.Icc (c - j * b - R) (c - j * b + R)) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ = ∑ _j ∈ I, ENNReal.ofReal (2 * R) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.volume_Icc]
        congr 1
        ring
    _ = ENNReal.ofReal (I.card * (2 * R)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (p := (I.card : ℝ)) (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)

/-- One phase in `[0, b)` is good for three families of numbers at the same time. -/
theorem exists_phase {Z : Type*} [Countable Z] {b R : ℝ} (hb : 1 ≤ b) (hR : 0 ≤ R) (c : Z → ℝ)
    (a : Fin 3 → Z → ℝ≥0∞) (M : Fin 3 → ℝ) (hM : ∀ i, 0 < M i)
    (h : ∀ i, ∑' z, a i z ≤ ENNReal.ofReal (M i)) : ∃ lam : ℝ, 0 ≤ lam ∧ lam < b ∧ ∀ i,
      ∑' z, (badPhases b R (c z)).indicator (fun _ => a i z) lam ≤
        ENNReal.ofReal (3 * ((2 * R + 4) * (2 * R)) / b * M i) := by
  have hb0 : 0 < b := by linarith
  set V := (2 * R + 4) * (2 * R) with hV
  have hV0 : 0 ≤ V := by positivity
  let f : Fin 3 → ℝ → ℝ≥0∞ := fun i lam =>
    ∑' z, (badPhases b R (c z)).indicator (fun _ => a i z) lam
  have hf : ∀ i, Measurable (f i) := fun i =>
    Measurable.tsum fun z => measurable_const.indicator (measurableSet_badPhases b R (c z))
  have hfi : ∀ i, ∫⁻ lam in Set.Ico 0 b, f i lam ≤ ENNReal.ofReal V * ENNReal.ofReal (M i) := by
    intro i
    rw [lintegral_tsum fun z =>
      (measurable_const.indicator (measurableSet_badPhases b R (c z))).aemeasurable]
    calc ∑' z, ∫⁻ lam in Set.Ico 0 b, (badPhases b R (c z)).indicator (fun _ => a i z) lam
        ≤ ∑' z, ENNReal.ofReal V * a i z := by
          refine ENNReal.tsum_le_tsum fun z => ?_
          rw [lintegral_indicator_const (measurableSet_badPhases b R (c z)),
            Measure.restrict_apply (measurableSet_badPhases b R (c z)), mul_comm]
          gcongr
          exact volume_badPhases_le hb hR (c z)
      _ = ENNReal.ofReal V * ∑' z, a i z := ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr; exact h i
  let g : ℝ → ℝ≥0∞ := fun lam => ∑ i, ENNReal.ofReal (M i)⁻¹ * f i lam
  have hg : Measurable g := Finset.measurable_fun_sum _ fun i _ => (hf i).const_mul _
  have hvol : volume (Set.Ico 0 b) = ENNReal.ofReal b := by simp
  obtain ⟨lam, hmem, hlam⟩ := exists_le_setLAverage (μ := volume) (s := Set.Ico 0 b) (f := g)
    (by rw [hvol]; exact (ENNReal.ofReal_pos.2 hb0).ne') (by rw [hvol]; exact ENNReal.ofReal_ne_top)
    hg.aemeasurable
  refine ⟨lam, hmem.1, hmem.2, fun i => ?_⟩
  have h1 : ∫⁻ l in Set.Ico 0 b, g l ≤ ENNReal.ofReal (3 * V) := by
    rw [lintegral_finsetSum _ fun i _ => (hf i).const_mul _]
    calc ∑ i, ∫⁻ l in Set.Ico 0 b, ENNReal.ofReal (M i)⁻¹ * f i l
        ≤ ∑ _i : Fin 3, ENNReal.ofReal V := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [lintegral_const_mul _ (hf i)]
          calc _ ≤ ENNReal.ofReal (M i)⁻¹ * (ENNReal.ofReal V * ENNReal.ofReal (M i)) := by
                gcongr
                exact hfi i
            _ = ENNReal.ofReal V := by
                rw [← ENNReal.ofReal_mul hV0, ← ENNReal.ofReal_mul (inv_nonneg.2 (hM i).le)]
                congr 1
                field_simp [(hM i).ne']
      _ = ENNReal.ofReal (3 * V) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (p := 3) (by norm_num), ENNReal.ofReal_ofNat, Nat.cast_ofNat]
  have h2 : g lam ≤ ENNReal.ofReal (3 * V / b) := by
    refine hlam.trans ?_
    rw [setLAverage_eq, hvol, ENNReal.ofReal_div_of_pos hb0]
    gcongr
  have h3 : ENNReal.ofReal (M i)⁻¹ * f i lam ≤ ENNReal.ofReal (3 * V / b) :=
    (Finset.single_le_sum (f := fun i => ENNReal.ofReal (M i)⁻¹ * f i lam)
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans h2
  calc f i lam = ENNReal.ofReal (M i) * (ENNReal.ofReal (M i)⁻¹ * f i lam) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (hM i).le, mul_inv_cancel₀ (hM i).ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (M i) * ENNReal.ofReal (3 * V / b) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (hM i).le, mul_comm]

/-! ## Products of two tame functions -/

theorem lintegral_mul_le_loss {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Z : Ω → ℝ≥0∞}
    (hX : AEMeasurable X Q) (hZ : AEMeasurable Z Q) {K U δ y₁ y₂ : ℝ} {p₁ p₂ : ℝ → ℝ → ℝ}
    (hK : 1 < K) (hU : 1 ≤ U) (hδ : 0 < δ)
    (h1 : HasLossProfile p₁ K U X (ENNReal.ofReal y₁) Q)
    (h2 : HasLossProfile p₂ K U Z (ENNReal.ofReal y₂) Q) :
    ∫⁻ x, X x * Z x ∂Q ≤
      ENNReal.ofReal ((2 * K) ^ (p₁ 2 (δ / 2) + p₂ 2 (δ / 2)) * U ^ δ) *
        (ENNReal.ofReal y₁ * ENNReal.ofReal y₂) := by
  have hU0 : 0 < U := by linarith
  have h2K : 0 < 2 * K := by linarith
  have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq Q (p := 2) (q := 2) ⟨by norm_num, by norm_num,
    by norm_num⟩ hX hZ
  refine h3.trans ((mul_le_mul' (h1 2 (δ / 2) (by norm_num) (by positivity))
    (h2 2 (δ / 2) (by norm_num) (by positivity))).trans (le_of_eq ?_))
  rw [mul_mul_mul_comm, lossFactor, lossFactor, ← ENNReal.ofReal_mul (by positivity),
    mul_mul_mul_comm, ← Real.rpow_add h2K, ← Real.rpow_add hU0, add_halves]

/-! ## Measurability -/

section

variable {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S}

theorem ThinData.measurable_boxWeight (hw : Measurable D.V.weight) (ρ : ℕ) (z : Fin 4 → ℤ) :
    Measurable fun x => D.boxWeight ρ x z :=
  measurable_const.max (measurable_finset_sup _ fun z' =>
    (hw.comp (measurable_pi_apply z')).ennreal_ofReal)

theorem ThinData.measurable_maxWeight (hw : Measurable D.V.weight) : Measurable D.maxWeight :=
  measurable_const.max (Measurable.iSup fun z => Measurable.iSup fun _ =>
    (hw.comp (measurable_pi_apply z)).ennreal_ofReal)

/-- The direction of a cell near a cell in a gap. -/
theorem ThinData.mem_badPhases (he : vecNormSq (D.e 0) = 1) {lam : ℝ} {r₀ ρ : ℕ}
    {z : Fin 4 → ℤ} (hz : z ∈ latticeNbhd ρ (D.gaps lam r₀)) :
    lam ∈ badPhases D.spacing (r₀ + 4 * ρ) (D.coord z) := by
  obtain ⟨z', ⟨j, -, h1⟩, h2⟩ := hz
  refine ⟨j, ?_⟩
  have h3 : |D.coord z - D.coord z'| ≤ 4 * ρ := by
    have h4 : D.coord z - D.coord z' = ∑ i, D.e 0 i * ((z i : ℝ) - z' i) := by
      simp only [ThinData.coord, vecDot, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, intVec]
      ring
    have h5 : ∀ i, |D.e 0 i| ≤ 1 := fun i => by
      refine abs_le_one_iff_mul_self_le_one.2 ?_
      rw [← he]
      exact Finset.single_le_sum (f := fun i => D.e 0 i * D.e 0 i)
        (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
    have h6 : ∀ i, |(z i : ℝ) - z' i| ≤ ρ := fun i => by exact_mod_cast h2 i
    rw [h4]
    calc |∑ i, D.e 0 i * ((z i : ℝ) - z' i)| ≤ ∑ i, |D.e 0 i * ((z i : ℝ) - z' i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 4, (ρ : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          calc _ ≤ 1 * (ρ : ℝ) := mul_le_mul (h5 i) (h6 i) (abs_nonneg _) zero_le_one
            _ = ρ := one_mul _
      _ = 4 * ρ := by simp
  calc |D.coord z - lam - j * D.spacing|
      = |(D.coord z - D.coord z') + (D.coord z' - lam - j * D.spacing)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

end

/-! ## The assembly -/

/-- `GoodPhase` from the bounds at one phase. -/
theorem goodPhase_of (hsreg : SampleRegularity.Stmt) (hmax : MaxWeightMoments.Stmt)
    (htot : TotalCosts.Stmt) (hscales : ThinScales.Stmt) (hchange : CutChange.Stmt) :
    GoodPhase.Stmt := by
  intro q hq c k' hc r₀ k w hr₀ hk hw
  obtain ⟨R₁, hchange⟩ := hchange q hq c k' hc r₀ k hr₀ hk
  refine ⟨R₁, fun r₁ hr₁ δ hδ => ?_⟩
  obtain ⟨B, ρ, hB, hchange⟩ := hchange r₁ hr₁
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨p₁, hmax⟩ := hmax q hq w hw
  obtain ⟨p₂, htot⟩ := htot q hq ρ B hB0
  obtain ⟨C₃, hC₃, hscales⟩ := hscales q hq
  -- the constants
  set a₁ := p₁ 2 (δ / 2) + p₂ 2 (δ / 2) with ha₁
  set a₂ := p₂ 2 (δ / 2) + p₂ 2 (δ / 2) with ha₂
  set R : ℝ := r₀ + 4 * ρ with hR
  have hR0 : 0 ≤ R := by positivity
  set N : ℝ := B * (3 * ((2 * R + 4) * (2 * R))) with hN
  have hN0 : 0 ≤ N := by positivity
  set A := |a₁| + |a₂| + C₃ + 2 * N + B with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A, hA0, ?_⟩
  intro n S _ _ D hD _
  have hK := hD.one_lt
  have hU : 1 ≤ D.F.U := hD.level.massLevel.level.one_le
  have hU0 : 0 < D.F.U := by linarith
  have h2K : 1 ≤ 2 * D.K := by linarith
  have h2K0 : 0 < 2 * D.K := by linarith
  obtain ⟨hvm, -, hcm, hem⟩ := hsreg q hq n S D hD
  have hmax := hmax n S D hD
  obtain ⟨htc, hte⟩ := htot n S D hD
  obtain ⟨hv0, hv, hvv, -⟩ := hscales n S D hD
  have hwm := hD.level.massLevel.cellEnv.measurable_weight
  have hPm : Measurable fun x => D.maxWeight x ^ w :=
    (ThinData.measurable_maxWeight hwm).pow_const w
  have hDm : ∀ z, Measurable fun x => D.nearCost ρ B x z := fun z =>
    ((ThinData.measurable_boxWeight hwm ρ z).pow_const B).mul
      (Finset.measurable_fun_sum _ fun z' _ => (hcm z').ennreal_ofReal)
  have hEm : ∀ z, Measurable fun x => D.nearEnergy ρ B x z := fun z =>
    ((ThinData.measurable_boxWeight hwm ρ z).pow_const B).mul
      (Finset.measurable_fun_sum _ fun z' _ => (hem ρ z').ennreal_ofReal)
  have hDs : Measurable fun x => ∑' z, D.nearCost ρ B x z := Measurable.tsum hDm
  have hEs : Measurable fun x => ∑' z, D.nearEnergy ρ B x z := Measurable.tsum hEm
  -- the three sums of means
  let P : Fin 3 → Sample 4 S → ℝ≥0∞ :=
    ![fun x => D.maxWeight x ^ w, fun x => D.maxWeight x ^ w, fun x => ∑' z, D.nearEnergy ρ B x z]
  let X : Fin 3 → Sample 4 S → (Fin 4 → ℤ) → ℝ≥0∞ :=
    ![D.nearCost ρ B, D.nearEnergy ρ B, D.nearCost ρ B]
  have hP : ∀ i, Measurable (P i) := fun i => by fin_cases i <;> assumption
  have hX : ∀ i z, Measurable fun x => X i x z := fun i z => by
    fin_cases i
    · exact hDm z
    · exact hEm z
    · exact hDm z
  set T := D.F.U ^ (12 * Exterior.tau) with hT
  have hT0 : 0 < T := by positivity
  let M : Fin 3 → ℝ := ![(2 * D.K) ^ a₁ * D.F.U ^ δ * D.testVol⁻¹,
    (2 * D.K) ^ a₁ * D.F.U ^ δ * (T * D.vol),
    (2 * D.K) ^ a₂ * D.F.U ^ δ * (T * D.vol * D.testVol⁻¹)]
  have hM : ∀ i, 0 < M i := fun i => by
    fin_cases i <;> simp only [M] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val] <;> positivity
  have hsum : ∀ i, ∑' z, ∫⁻ x, P i x * X i x z ∂D.V.law ≤ ENNReal.ofReal (M i) := by
    intro i
    rw [← lintegral_tsum (f := fun z x => P i x * X i x z)
      fun z => ((hP i).mul (hX i z)).aemeasurable]
    simp only [ENNReal.tsum_mul_left]
    rw [← ENNReal.ofReal_one] at hmax
    fin_cases i
    · refine (lintegral_mul_le_loss hPm.aemeasurable hDs.aemeasurable hK hU hδ hmax htc).trans
        (le_of_eq ?_)
      rw [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by positivity)]
      rfl
    · refine (lintegral_mul_le_loss hPm.aemeasurable hEs.aemeasurable hK hU hδ hmax hte).trans
        (le_of_eq ?_)
      rw [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by positivity)]
      rfl
    · refine (lintegral_mul_le_loss hEs.aemeasurable hDs.aemeasurable hK hU hδ hte htc).trans
        (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      rfl
  -- the phase
  have hb : 1 ≤ D.spacing := Real.one_le_rpow hU (by norm_num)
  obtain ⟨lam, hl0, hl1, hlam⟩ := exists_phase hb hR0 D.coord _ M hM hsum
  refine ⟨lam, hl0, hl1, fun C hC1 hC2 hC3 hCut => ?_⟩
  obtain ⟨⟨s, hs, hs1, hs2⟩, ⟨r, hr, hr1, hr2⟩, hF⟩ := hchange n S D hD C hC2 hC3 hCut
  have he : vecNormSq (D.e 0) = 1 := by simpa [vecNormSq] using hD.orthonormal 0 0
  -- the sums over the neighborhood of the gaps
  have hroot : √D.F.U / D.spacing = D.F.U ^ (-(1 / 10) : ℝ) := by
    rw [ThinData.spacing, Real.sqrt_eq_rpow, ← Real.rpow_sub hU0]
    norm_num
  have key : ∀ i, ENNReal.ofReal (B * √D.F.U) * ∫⁻ x, P i x *
      ∑' z, (latticeNbhd ρ (D.gaps C.lam C.r₀)).indicator (X i x) z ∂D.V.law ≤
        ENNReal.ofReal (N * D.F.U ^ (-(1 / 10) : ℝ) * M i) := by
    intro i
    have h1 : ∫⁻ x, P i x * ∑' z, (latticeNbhd ρ (D.gaps C.lam C.r₀)).indicator (X i x) z
        ∂D.V.law ≤ ENNReal.ofReal (3 * ((2 * R + 4) * (2 * R)) / D.spacing * M i) := by
      refine le_trans ?_ (hlam i)
      simp only [← ENNReal.tsum_mul_left]
      have hXm : ∀ z, Measurable fun x =>
          (latticeNbhd ρ (D.gaps C.lam C.r₀)).indicator (X i x) z := by
        intro z
        by_cases hz : z ∈ latticeNbhd ρ (D.gaps C.lam C.r₀)
        · simpa only [Set.indicator_of_mem hz] using hX i z
        · simp only [Set.indicator_of_notMem hz]
          exact measurable_const
      rw [lintegral_tsum (f := fun z x => P i x *
          (latticeNbhd ρ (D.gaps C.lam C.r₀)).indicator (X i x) z)
        fun z => ((hP i).mul (hXm z)).aemeasurable]
      refine ENNReal.tsum_le_tsum fun z => ?_
      by_cases hz : z ∈ latticeNbhd ρ (D.gaps C.lam C.r₀)
      · have hz' : lam ∈ badPhases D.spacing R (D.coord z) := by
          rw [hC1, hC2] at hz
          exact ThinData.mem_badPhases he hz
        simp only [Set.indicator_of_mem hz, Set.indicator_of_mem hz', le_refl]
      · simp only [Set.indicator_of_notMem hz, mul_zero, lintegral_zero, zero_le]
    calc _ ≤ ENNReal.ofReal (B * √D.F.U) *
          ENNReal.ofReal (3 * ((2 * R + 4) * (2 * R)) / D.spacing * M i) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← hroot, hN]
          congr 1
          ring
  -- the constants
  have hNA : ∀ {a : ℝ}, a ≤ |a₁| + |a₂| + C₃ → N * (2 * D.K) ^ a ≤ (2 * D.K) ^ A := by
    intro a ha
    calc N * (2 * D.K) ^ a ≤ (2 * D.K) ^ (2 * N) * (2 * D.K) ^ a := by
          gcongr
          exact const_le_power hK hN0
      _ = (2 * D.K) ^ (2 * N + a) := (Real.rpow_add h2K0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
  have hBA : B ≤ A := by
    have h1 := abs_nonneg a₁
    have h2 := abs_nonneg a₂
    linarith
  have hmon : ∀ (t : ℝ) {v w : ℝ≥0∞}, 0 ≤ t → w ≤ ENNReal.ofReal (B * t) + v →
      w ≤ ENNReal.ofReal (A * t) + v := fun t _ _ ht h => h.trans (by gcongr)
  have hneg : ∀ {t : ℝ} {v w : ℝ≥0∞}, w ≤ ENNReal.ofReal (B * t) + v →
      w ≤ ENNReal.ofReal (A * t) + v := by
    intro t v w h
    rcases le_total 0 t with ht | ht
    · exact hmon t ht h
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hB0 ht)] at h
      exact h.trans (by gcongr; exact zero_le)
  have hpull : ∀ (Y Z : Sample 4 S → ℝ≥0∞), (∀ᵐ x ∂D.V.law, Y x ≤
      ENNReal.ofReal (B * √D.F.U) * Z x) → ∀ G : Sample 4 S → ℝ≥0∞,
      ∫⁻ x, G x * Y x ∂D.V.law ≤ ENNReal.ofReal (B * √D.F.U) * ∫⁻ x, G x * Z x ∂D.V.law := by
    intro Y Z h G
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [h] with x hx
    calc G x * Y x ≤ G x * (ENNReal.ofReal (B * √D.F.U) * Z x) := by gcongr
      _ = _ := by ring
  refine ⟨⟨s, hs, ?_, ?_⟩, ⟨r, hr, ?_, ?_⟩, ?_⟩
  · filter_upwards [hs1] with x hx z using hneg (hx z)
  · refine ((hpull _ _ hs2 _).trans (key 0)).trans ?_
    rw [lossFactor, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc N * D.F.U ^ (-(1 / 10) : ℝ) * ((2 * D.K) ^ a₁ * D.F.U ^ δ * D.testVol⁻¹)
        = N * (2 * D.K) ^ a₁ * (D.F.U ^ δ * (D.F.U ^ (-(1 / 10) : ℝ) / D.testVol)) := by ring
      _ ≤ (2 * D.K) ^ A * (D.F.U ^ δ * (D.F.U ^ (-(1 / 10) : ℝ) / D.testVol)) := by
          gcongr
          exact hNA (by linarith [le_abs_self a₁, abs_nonneg a₂])
      _ = _ := by ring
  · filter_upwards [hr1] with x hx z using hneg (hx z)
  · refine ((hpull _ _ hr2 _).trans (key 1)).trans ?_
    rw [lossFactor, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc N * D.F.U ^ (-(1 / 10) : ℝ) * ((2 * D.K) ^ a₁ * D.F.U ^ δ * (T * D.vol))
        = N * (2 * D.K) ^ a₁ * (D.F.U ^ δ * (D.F.U ^ (-(1 / 10) : ℝ) * T * D.vol)) := by ring
      _ ≤ (2 * D.K) ^ A * (D.F.U ^ δ * (D.F.U ^ (-(1 / 10) : ℝ) * T * D.vol)) := by
          gcongr
          exact hNA (by linarith [le_abs_self a₁, abs_nonneg a₂])
      _ = _ := by
          rw [hT, Real.rpow_add hU0 (-(1 / 10))]
          ring
  · have h1 := hpull _ _ hF fun _ => 1
    simp only [one_mul] at h1
    refine (h1.trans (key 2)).trans ?_
    rw [lossFactor, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : D.vol * D.testVol⁻¹ ≤
        (2 * D.K) ^ C₃ * D.F.U ^ (2 * Exterior.alp + 4 * Exterior.eta) := by
      rw [← div_eq_mul_inv, div_le_iff₀ hv0]
      exact hvv
    have h3 : T * D.F.U ^ (2 * Exterior.alp + 4 * Exterior.eta) ≤ D.F.U ^ (3 * Exterior.alp) := by
      rw [hT, ← Real.rpow_add hU0]
      exact Real.rpow_le_rpow_of_exponent_le hU
        (by norm_num [Exterior.alp, Exterior.tau, Exterior.eta])
    calc N * D.F.U ^ (-(1 / 10) : ℝ) *
          ((2 * D.K) ^ a₂ * D.F.U ^ δ * (T * D.vol * D.testVol⁻¹))
        = N * (2 * D.K) ^ a₂ * D.F.U ^ δ * D.F.U ^ (-(1 / 10) : ℝ) *
            (T * (D.vol * D.testVol⁻¹)) := by ring
      _ ≤ N * (2 * D.K) ^ a₂ * D.F.U ^ δ * D.F.U ^ (-(1 / 10) : ℝ) *
            (T * ((2 * D.K) ^ C₃ * D.F.U ^ (2 * Exterior.alp + 4 * Exterior.eta))) := by gcongr
      _ = N * ((2 * D.K) ^ a₂ * (2 * D.K) ^ C₃) * D.F.U ^ δ * D.F.U ^ (-(1 / 10) : ℝ) *
            (T * D.F.U ^ (2 * Exterior.alp + 4 * Exterior.eta)) := by ring
      _ ≤ (2 * D.K) ^ A * D.F.U ^ δ * D.F.U ^ (-(1 / 10) : ℝ) * D.F.U ^ (3 * Exterior.alp) := by
          rw [← Real.rpow_add h2K0]
          gcongr
          exact hNA (by linarith [le_abs_self a₂, abs_nonneg a₁])
      _ = _ := by
          rw [Real.rpow_add hU0 (-(1 / 10))]
          ring

end HDHC
