module

public import HDHC.Proofs.Exterior.SlabCosts.Sums
import HDHC.Proofs.Exterior.GoodPhase
import HDHC.Proofs.Exterior.ThinProposition

/-!
# The energy of a slab above a level

The energies of the near cells of one slab are cut at a level `T`. What is above `T` comes from the
errors of the good cut, or from a sample where the maximum of the weights or the energy of a thin
slab is large.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC.ExtG

/-- A bound on a square gives a bound on the square root. -/
theorem rpow_half_le {t : ℝ≥0∞} {x : ℝ} (hx : 0 ≤ x) (h : t ≤ ENNReal.ofReal (x ^ 2)) :
    t ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal x := by
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hx]

/-- What is above `T + T` of a sum `q ≤ e + r`. -/
private theorem excess_le {q e r T : ℝ≥0∞} (hq : q ≤ e + r) (a : ℝ≥0∞) (ha : e ≤ a ∨ e ≤ T) :
    (Set.Ioi (T + T)).indicator id q ≤ 2 * r + 2 * a := by
  by_cases h : T + T < q
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h), id_eq]
    rcases ha with ha | ha
    · refine hq.trans ((add_le_add ha le_rfl).trans ?_)
      rw [two_mul, two_mul, add_comm a r]
      exact add_le_add le_self_add le_self_add
    · have h1 : e ≤ r := by
        rcases le_total e r with h2 | h2
        · exact h2
        · exfalso
          exact not_le_of_gt h (hq.trans (add_le_add ha (h2.trans ha)))
      refine hq.trans ((add_le_add h1 le_rfl).trans ?_)
      rw [← two_mul]
      exact le_self_add
  · rw [Set.indicator_of_notMem (by simpa using h)]
    exact zero_le

theorem monotone_above (t : ℝ≥0∞) : Monotone ((Set.Ioi t).indicator (id : ℝ≥0∞ → ℝ≥0∞)) := by
  intro a b hab
  by_cases h : t < a
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h),
      Set.indicator_of_mem (Set.mem_Ioi.2 (h.trans_le hab))]
    exact hab
  · rw [Set.indicator_of_notMem (by simpa using h)]
    exact zero_le

/-- The part of a function above a level, when the function is below `W`. -/
theorem lintegral_above_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {H W : Ω → ℝ≥0∞}
    (hHW : ∀ x, H x ≤ W x) (hW : Measurable W) (t : ℝ≥0∞) :
    ∫⁻ x, (Set.Ioi t).indicator id (H x) ∂Q ≤
      lqNorm 2 W Q * Q {x | t < W x} ^ (1 / 2 : ℝ) := by
  have hA : MeasurableSet {x | t < W x} := measurableSet_lt measurable_const hW
  have h : ∀ x, (Set.Ioi t).indicator id (H x) ≤ {x | t < W x}.indicator W x := by
    intro x
    refine (monotone_above t (hHW x)).trans_eq ?_
    by_cases h : t < W x
    · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h),
        Set.indicator_of_mem (show x ∈ {x | t < W x} from h), id_eq]
    · rw [Set.indicator_of_notMem (by simpa using h),
        Set.indicator_of_notMem (show x ∉ {x | t < W x} from h)]
  refine (lintegral_mono h).trans ?_
  rw [lintegral_indicator hA]
  exact setLIntegral_le_lqNorm_two hW.aemeasurable hA

/-- `∑ ∫ φ H` over blocks, with `H` cut at the level `t`. -/
theorem sum_lintegral_mul_le {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω} (s : Finset ι)
    {φ : ι → Ω → ℝ≥0∞} (hφm : ∀ j, Measurable (φ j)) {H : Ω → ℝ≥0∞} {Φ : ℝ≥0∞} (hΦ : Φ ≠ ∞)
    (hφ : ∀ j x, φ j x ≤ Φ) (t : ℝ≥0∞) :
    ∑ j ∈ s, ∫⁻ x, φ j x * H x ∂Q ≤
      t * ∑ j ∈ s, ∫⁻ x, φ j x ∂Q +
        (s.card : ℝ≥0∞) * (Φ * ∫⁻ x, (Set.Ioi t).indicator id (H x) ∂Q) := by
  have h : ∀ j, ∫⁻ x, φ j x * H x ∂Q ≤
      t * (∫⁻ x, φ j x ∂Q) + Φ * ∫⁻ x, (Set.Ioi t).indicator id (H x) ∂Q := by
    intro j
    have h1 : ∀ x, φ j x * H x ≤ t * φ j x + Φ * (Set.Ioi t).indicator id (H x) := by
      intro x
      by_cases h : t < H x
      · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h), id_eq]
        exact (mul_le_mul' (hφ _ _) le_rfl).trans le_add_self
      · rw [mul_comm t]
        exact (mul_le_mul' le_rfl (not_lt.1 h)).trans le_self_add
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_add_left ((hφm j).const_mul _), lintegral_const_mul _ (hφm j),
      lintegral_const_mul' _ _ hΦ]
  refine (Finset.sum_le_sum fun j _ => h j).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]

variable {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S}

/-- The largest sum of the energies over the cells near the data in one thin slab. -/
noncomputable def slabSup (D : ThinData n S) (lam : ℝ) (k : ℕ) (x : Sample 4 S) : ℝ≥0∞ :=
  ⨆ j : ℤ, ∑' z : {z // z ∈ latticeNbhd (2 * k) D.nearCells ∧
      lam + j * D.spacing - (2 * k : ℕ) ≤ D.coord z ∧
      D.coord z ≤ lam + (j + 1) * D.spacing + (2 * k : ℕ)},
    ENNReal.ofReal (D.energy k x z)

theorem measurable_slabSup (lam : ℝ) {k : ℕ} (hd : ∀ z, Measurable fun x => D.energy k x z) :
    Measurable (slabSup D lam k) :=
  Measurable.iSup fun _ => Measurable.tsum fun z => (hd z.1).ennreal_ofReal

variable (C : ThinCut D) {ι : Type*} [Countable ι] (c : ι → D.CutIndex C.lam C.r₀)

/-- The energies of the cells of the block `j`. -/
noncomputable def slabEnergy (k : ℕ) (w : ℝ) (j : Set.Icc (-(D.planes : ℤ) - 1) D.planes)
    (Y : C.Input) : ℝ≥0∞ :=
  ∑' i, if C.slab (c i) = j then C.energyPart k w Y (c i).1 else 0

theorem measurable_slabEnergy (hwm : Measurable D.V.weight) {k : ℕ}
    (he : ∀ z, Measurable fun X => C.energy k X z) (w : ℝ)
    (j : Set.Icc (-(D.planes : ℤ) - 1) D.planes) : Measurable (slabEnergy C c k w j) := by
  refine Measurable.tsum fun i => ?_
  by_cases h : C.slab (c i) = j
  · simpa only [h, ite_true] using measurable_energyPart C hwm he w (c i).1
  · simp only [h, ite_false]; exact measurable_const

variable (D₀ : Finset (Set.Icc (-(D.planes : ℤ) - 1) D.planes))

omit [Countable ι] in
/-- The excess of the energies of the slabs, for one sample. -/
private theorem sum_excess_point (hc : Function.Injective fun i => (c i).1)
    (hD₀ : ∀ i, C.slab (c i) ∉ D₀) {k : ℕ} {w w' B : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ w') (hB : 0 ≤ B)
    (hball : ∀ i, ∀ z' ∈ latticeBox k (c i).1, z' ∈ D.ball (D.F.U ^ 16))
    (hwin : ∀ i, ∀ z' ∈ latticeBox k (c i).1, z' ∈ latticeNbhd (2 * k) D.nearCells ∧
      C.lam + ((C.slab (c i) : ℤ) : ℝ) * D.spacing - (2 * k : ℕ) ≤ D.coord z' ∧
      D.coord z' ≤ C.lam + (((C.slab (c i) : ℤ) : ℝ) + 1) * D.spacing + (2 * k : ℕ))
    (r : (Fin 4 → ℤ) → Sample 4 S → ℝ≥0∞) (x : Sample 4 S)
    (hx : ∀ z, ENNReal.ofReal (C.energy k (C.restrict x) z) ≤
      ENNReal.ofReal (B * D.energy k x z) + r z x)
    {t u T : ℝ≥0∞} (hT : ENNReal.ofReal B * (ENNReal.ofReal D.vol⁻¹ *
      (((latticeBox k (0 : Fin 4 → ℤ)).card : ℝ≥0∞) *
        (t * ∑' _ : Unit, u))) ≤ T) :
    ∑ j ∈ D₀ᶜ, (Set.Ioi (T + T)).indicator id (slabEnergy C c k w j (C.restrict x)) ≤
      2 * (ENNReal.ofReal D.vol⁻¹ * (((latticeBox k (0 : Fin 4 → ℤ)).card : ℝ≥0∞) *
          (D.maxWeight x ^ w' * ∑' z, r z x))) +
        2 * (ENNReal.ofReal B * (ENNReal.ofReal D.vol⁻¹ *
          ({x | t < D.maxWeight x ^ w} ∪ {x | u < slabSup D C.lam k x}).indicator
            (fun x => ∑' y, D.nearEnergy k w x y) x)) := by
  rw [show (∑' _ : Unit, u) = u by simp] at hT
  set N : ℕ := (latticeBox k (0 : Fin 4 → ℤ)).card with hN
  set Aev : Set (Sample 4 S) :=
    {x | t < D.maxWeight x ^ w} ∪ {x | u < slabSup D C.lam k x} with hAev
  set Ej : Set.Icc (-(D.planes : ℤ) - 1) D.planes → ℝ≥0∞ := fun j =>
    ENNReal.ofReal D.vol⁻¹ *
      ∑' i, if C.slab (c i) = j then D.nearEnergy k w x (c i).1 else 0 with hEj
  set Rj : Set.Icc (-(D.planes : ℤ) - 1) D.planes → ℝ≥0∞ := fun j =>
    ENNReal.ofReal D.vol⁻¹ * ∑' i, if C.slab (c i) = j then
      D.maxWeight x ^ w' * ∑ z' ∈ latticeBox k (c i).1, r z' x else 0 with hRj
  have hQle : ∀ j, slabEnergy C c k w j (C.restrict x) ≤ ENNReal.ofReal B * Ej j + Rj j := by
    intro j
    rw [hEj, hRj, slabEnergy]
    dsimp only
    rw [mul_left_comm, ← mul_add, ← ENNReal.tsum_mul_left (a := ENNReal.ofReal B),
      ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    split_ifs
    · exact energyPart_le C hw hw' hB r x hx _ (hball i)
    · exact zero_le
  have hEZ : ∀ j, Ej j ≤ ENNReal.ofReal D.vol⁻¹ *
      ((N : ℝ≥0∞) * (D.maxWeight x ^ w * slabSup D C.lam k x)) := by
    intro j
    set J : Set ι := {i | C.slab (c i) = j} with hJ
    have h6 : (∑' i, if C.slab (c i) = j then D.nearEnergy k w x (c i).1 else 0) ≤
        D.maxWeight x ^ w *
          ∑' i : J, ∑ z' ∈ latticeBox k (c i.1).1, ENNReal.ofReal (D.energy k x z') := by
      have h7 : (∑' i, if C.slab (c i) = j then D.nearEnergy k w x (c i).1 else 0) =
          ∑' i : J, D.nearEnergy k w x (c i.1).1 := by
        rw [tsum_subtype J fun i => D.nearEnergy k w x (c i).1]
        refine tsum_congr fun i => ?_
        by_cases h : C.slab (c i) = j
        · rw [ite_eq_left h, Set.indicator_of_mem (show i ∈ J from h)]
        · rw [ite_eq_right h, Set.indicator_of_notMem (show i ∉ J from h)]
      rw [h7, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun i => ?_
      exact mul_le_mul' (ENNReal.rpow_le_rpow (boxWeight_le_maxWeight (hball i.1) x) hw) le_rfl
    have h8 : ∑' i : J, ∑ z' ∈ latticeBox k (c i.1).1, ENNReal.ofReal (D.energy k x z') ≤
        (N : ℝ≥0∞) * slabSup D C.lam k x := by
      refine le_trans ?_ (mul_le_mul' le_rfl (le_iSup (fun m : ℤ =>
        ∑' y : {y // y ∈ latticeNbhd (2 * k) D.nearCells ∧
          C.lam + (m : ℝ) * D.spacing - (2 * k : ℕ) ≤ D.coord y ∧
          D.coord y ≤ C.lam + ((m : ℝ) + 1) * D.spacing + (2 * k : ℕ)},
          ENNReal.ofReal (D.energy k x y)) (j : ℤ)))
      refine tsum_sum_latticeBox_le k (fun i : J => (c i.1).1) (fun a b h =>
        Subtype.ext (hc h))
        {y | y ∈ latticeNbhd (2 * k) D.nearCells ∧
          C.lam + ((j : ℤ) : ℝ) * D.spacing - (2 * k : ℕ) ≤ D.coord y ∧
          D.coord y ≤ C.lam + (((j : ℤ) : ℝ) + 1) * D.spacing + (2 * k : ℕ)}
        (fun i z' hz' => ?_) fun y => ENNReal.ofReal (D.energy k x y)
      have hij : C.slab (c i.1) = j := i.2
      have h := hwin i.1 z' hz'
      rw [hij] at h
      exact h
    refine mul_le_mul' le_rfl ((h6.trans (mul_le_mul' le_rfl h8)).trans_eq ?_)
    ring
  have hex : ∀ j, (Set.Ioi (T + T)).indicator id (slabEnergy C c k w j (C.restrict x)) ≤
      2 * Rj j + 2 * (ENNReal.ofReal B * Aev.indicator (fun _ => Ej j) x) := by
    intro j
    refine excess_le (hQle j) _ ?_
    by_cases hx' : x ∈ Aev
    · exact Or.inl (by rw [Set.indicator_of_mem hx'])
    refine Or.inr ?_
    have h6 : D.maxWeight x ^ w ≤ t := not_lt.1 fun h => hx' (Or.inl h)
    have h7 : slabSup D C.lam k x ≤ u := not_lt.1 fun h => hx' (Or.inr h)
    exact (mul_le_mul' le_rfl ((hEZ j).trans (mul_le_mul' le_rfl
      (mul_le_mul' le_rfl (mul_le_mul' h6 h7))))).trans hT
  refine (Finset.sum_le_sum fun j _ => hex j).trans ?_
  rw [Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]
  have hfib : ∀ f : ι → ℝ≥0∞,
      ∑ j ∈ D₀ᶜ, (∑' i, if C.slab (c i) = j then f i else 0) = ∑' i, f i := by
    intro f
    rw [← Summable.tsum_finsetSum fun j _ => ENNReal.summable]
    refine tsum_congr fun i => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_compl.2 (hD₀ i))]
  refine add_le_add (mul_le_mul' le_rfl ?_) (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))
  · rw [hRj]
    dsimp only
    rw [← Finset.mul_sum, hfib, ENNReal.tsum_mul_left]
    refine mul_le_mul' le_rfl ?_
    rw [mul_left_comm]
    exact mul_le_mul' le_rfl (tsum_box_le _ hc k fun y => r y x)
  · by_cases hx' : x ∈ Aev
    · simp only [Set.indicator_of_mem hx']
      rw [hEj]
      dsimp only
      rw [← Finset.mul_sum, hfib]
      exact mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective hc
        fun y => D.nearEnergy k w x y)
    · simp only [Set.indicator_of_notMem hx', Finset.sum_const_zero, mul_zero]
      exact le_rfl

/-- The excess of the energies of the slabs, integrated. -/
theorem lintegral_sum_excess_le (hc : Function.Injective fun i => (c i).1)
    (hD₀ : ∀ i, C.slab (c i) ∉ D₀) {k : ℕ} {w w' B : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ w') (hB : 0 ≤ B)
    (hball : ∀ i, ∀ z' ∈ latticeBox k (c i).1, z' ∈ D.ball (D.F.U ^ 16))
    (hwin : ∀ i, ∀ z' ∈ latticeBox k (c i).1, z' ∈ latticeNbhd (2 * k) D.nearCells ∧
      C.lam + ((C.slab (c i) : ℤ) : ℝ) * D.spacing - (2 * k : ℕ) ≤ D.coord z' ∧
      D.coord z' ≤ C.lam + (((C.slab (c i) : ℤ) : ℝ) + 1) * D.spacing + (2 * k : ℕ))
    (hwm : Measurable D.V.weight) (henergy : ∀ z, Measurable fun X => C.energy k X z)
    (hd : ∀ z, Measurable fun x => D.energy k x z)
    (r : (Fin 4 → ℤ) → Sample 4 S → ℝ≥0∞) (hrm : ∀ z, Measurable (r z))
    (hrae : ∀ᵐ x ∂D.V.law, ∀ z, ENNReal.ofReal (C.energy k (C.restrict x) z) ≤
      ENNReal.ofReal (B * D.energy k x z) + r z x)
    {t u T : ℝ≥0∞} (hT : ENNReal.ofReal B * (ENNReal.ofReal D.vol⁻¹ *
      (((latticeBox k (0 : Fin 4 → ℤ)).card : ℝ≥0∞) * (t * u))) ≤ T) :
    ∫⁻ X, ∑ j ∈ D₀ᶜ, (Set.Ioi (T + T)).indicator id (slabEnergy C c k w j X) ∂C.law ≤
      2 * (ENNReal.ofReal D.vol⁻¹ * (((latticeBox k (0 : Fin 4 → ℤ)).card : ℝ≥0∞) *
          ∫⁻ x, D.maxWeight x ^ w' * ∑' z, r z x ∂D.V.law)) +
        2 * (ENNReal.ofReal B * (ENNReal.ofReal D.vol⁻¹ *
          (lqNorm 2 (fun x => ∑' y, D.nearEnergy k w x y) D.V.law *
            D.V.law ({x | t < D.maxWeight x ^ w} ∪ {x | u < slabSup D C.lam k x}) ^
              (1 / 2 : ℝ)))) := by
  set N : ℕ := (latticeBox k (0 : Fin 4 → ℤ)).card with hN
  set Sx : Sample 4 S → ℝ≥0∞ := fun x => ∑' y, D.nearEnergy k w x y with hSx
  set Aev : Set (Sample 4 S) :=
    {x | t < D.maxWeight x ^ w} ∪ {x | u < slabSup D C.lam k x} with hAev
  have hSm : Measurable Sx := Measurable.tsum fun y => measurable_nearEnergy hwm hd w y
  have hAm : MeasurableSet Aev :=
    (measurableSet_lt measurable_const ((ThinData.measurable_maxWeight hwm).pow_const w)).union
      (measurableSet_lt measurable_const (measurable_slabSup C.lam hd))
  have hrm' : Measurable fun x => D.maxWeight x ^ w' * ∑' z, r z x :=
    ((ThinData.measurable_maxWeight hwm).pow_const w').mul (Measurable.tsum hrm)
  have hsumm : Measurable fun X =>
      ∑ j ∈ D₀ᶜ, (Set.Ioi (T + T)).indicator id (slabEnergy C c k w j X) :=
    Finset.measurable_sum _ fun j _ =>
      (monotone_above (T + T)).measurable.comp (measurable_slabEnergy C c hwm henergy w j)
  rw [ThinCut.law, lintegral_map hsumm C.measurable_restrict]
  have hpoint : ∀ᵐ x ∂D.V.law,
      ∑ j ∈ D₀ᶜ, (Set.Ioi (T + T)).indicator id (slabEnergy C c k w j (C.restrict x)) ≤
        2 * (ENNReal.ofReal D.vol⁻¹ * ((N : ℝ≥0∞) * (D.maxWeight x ^ w' * ∑' z, r z x))) +
          2 * (ENNReal.ofReal B * (ENNReal.ofReal D.vol⁻¹ * Aev.indicator Sx x)) :=
    hrae.mono fun x hx => sum_excess_point C c D₀ hc hD₀ hw hw' hB hball hwin r x hx
      (by simpa using hT)
  refine (lintegral_mono_ae hpoint).trans ?_
  have hm1 : Measurable fun x => 2 * (ENNReal.ofReal D.vol⁻¹ * ((N : ℝ≥0∞) *
      (D.maxWeight x ^ w' * ∑' z, r z x))) := ((hrm'.const_mul _).const_mul _).const_mul _
  have hm2 : Measurable (Aev.indicator Sx) := hSm.indicator hAm
  rw [lintegral_add_left hm1, lintegral_const_mul _ ((hrm'.const_mul _).const_mul _),
    lintegral_const_mul _ (hrm'.const_mul _), lintegral_const_mul _ hrm',
    lintegral_const_mul _ ((hm2.const_mul _).const_mul _),
    lintegral_const_mul _ (hm2.const_mul _), lintegral_const_mul _ hm2,
    lintegral_indicator hAm]
  refine add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)))
  exact setLIntegral_le_lqNorm_two hSm.aemeasurable hAm

end HDHC.ExtG
