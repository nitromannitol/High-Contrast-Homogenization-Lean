module

public import HDHC.Proofs.Exterior.SlabEnergy.LocalGeometry
public import HDHC.Proofs.Exterior.SlabEnergy.Blocks
public import HDHC.Statements.Exterior.LocalEnergy
import HDHC.Proofs.Exterior.SlabEnergy.Concentration
import HDHC.Proofs.Walk.LossMoments.Weights

/-!
# The term of the local energies in a large level

For Proposition E41: the energy of a cell of a slab is at most the average of the local energies of
the shifted boxes. The averaged sums of the classes of one colour are independent, their means add
up to less than `U^(-1/40)`, and each of them is small in every `L^p`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC.ExtF

variable {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)
variable (J : Vec 4 → Sample 4 S → (Fin 4 → ℤ) → ℝ≥0∞)

/-- `D_f² / (V_t g)`. -/
noncomputable def slabCoeff : ℝ≥0∞ :=
  ENNReal.ofReal D.vol⁻¹ * ENNReal.ofReal (D.datumBound ^ 2) * (shiftCount D : ℝ≥0∞)⁻¹

/-- The averaged local energy of the class `m` of the slab `j`. -/
noncomputable def slabTerm (ρ : ℕ) (lam : ℝ) (j : ℤ) (m : Fin 4 → ℤ) (x : Sample 4 S) : ℝ≥0∞ :=
  slabCoeff D * shiftSum D J (classCenter D lam j m) (classCells D ρ lam j m) x

variable {D J}

theorem two_le_rpow_radius {ρ : ℕ} (hL : IsLargeSlab D ρ) : 2 ≤ D.F.U ^ (9 / 20 : ℝ) := by
  have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
  linarith [hL.radius]

theorem half_rpow_le_shiftCount {ρ : ℕ} (hL : IsLargeSlab D ρ) :
    D.F.U ^ (9 / 10 : ℝ) / 2 ≤ shiftCount D ∧ 1 ≤ shiftCount D := by
  have h1 : 2 ≤ D.F.U ^ (9 / 10 : ℝ) :=
    (two_le_rpow_radius hL).trans (Real.rpow_le_rpow_of_exponent_le hL.one_le (by norm_num))
  have h2 := Nat.lt_floor_add_one (D.F.U ^ (9 / 10 : ℝ))
  refine ⟨?_, Nat.le_floor (by push_cast; linarith)⟩
  unfold shiftCount
  linarith

/-- The cells of a class are near the center of the class. -/
theorem near_of_mem_classCells {ρ : ℕ} (hL : IsLargeSlab D ρ) {lam : ℝ} {j : ℤ}
    {m z : Fin 4 → ℤ} (hz : z ∈ classCells D ρ lam j m) :
    NearCenter D (D.spacing / 2 + ρ) (classCenter D lam j m) z := by
  obtain ⟨hz1, rfl⟩ := Finset.mem_filter.1 hz
  have h1 := slabCells_subset_frameBox D hL.posSemidef hL.orthonormal hL.eigenvector
    (zero_le_one.trans hL.one_le) ρ lam j ((mem_slabFinset hL).1 hz1) 0
  rw [slabWidth, ite_eq_left rfl] at h1
  exact nearCenter_cellClass D hL.orthonormal (zero_lt_one.trans_le hL.one_le) h1

theorem sub_shift_mem_box_of_mem {ρ : ℕ} (hL : IsLargeSlab D ρ) {lam : ℝ} {j : ℤ}
    {m : Fin 4 → ℤ} {a : ℕ} (ha : a ≤ shiftCount D) :
    ∀ z ∈ classCells D ρ lam j m, z - slabShift D a ∈ D.box 1 (classCenter D lam j m) := by
  intro z hz
  have hr := two_le_rpow_radius hL
  have hρ : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
  refine sub_slabShift_mem_box D hL.orthonormal (near_of_mem_classCells hL hz) ha ?_
    (one_le_two.trans hr) (zero_le_one.trans hL.one_le)
  have h1 : D.spacing ≤ D.F.U ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL.one_le (by norm_num)
  have h2 : D.F.U ^ (9 / 20 : ℝ) ≤ D.F.U ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL.one_le (by norm_num)
  linarith only [h1, h2, hL.radius, hρ, hr]

/-- The terminals of the boxes that a cell of a class reads are in the region of the datum. -/
theorem contacts_of_mem_classCells {ρ : ℕ} (hL : IsLargeSlab D ρ) {lam : ℝ} {j : ℤ}
    {m z : Fin 4 → ℤ} (hz : z ∈ classCells D ρ lam j m) {a : ℕ} (ha : a ≤ shiftCount D) :
    ∀ c ∈ contactsOf n (D.box 6 (classCenter D lam j m + intVec (slabShift D a))),
      c.point ∈ D.region (2 * D.F.U ^ (2 * Exterior.tau)) := by
  have hU1 := hL.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU1
  have hzc := (mem_slabFinset hL).1 (Finset.mem_filter.1 hz).1
  set T : ℝ := D.F.U ^ Exterior.tau with hT
  have hT4 : 4 ≤ T := hL.tau
  have hTT : D.F.U ^ (2 * Exterior.tau) = T ^ 2 := by
    rw [hT, ← Real.rpow_mul_natCast hU0.le]; congr 1; push_cast; ring
  have hρ : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
  set w : Fin 4 → ℝ := fun i => D.timeLength * √(D.eig i) with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => mul_nonneg hL.time_pos.le (Real.sqrt_nonneg _)
  -- `T² w / 2` exceeds `T w` by `4 w`
  have hgap : ∀ i, T * w i + 4 * w i ≤ 2 * T ^ 2 * w i / 4 := by
    intro i
    have h1 : 0 ≤ (T - 4) * (T + 2) := mul_nonneg (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right (by nlinarith only [h1] : T + 4 ≤ T ^ 2 / 2) (hw0 i)
    linear_combination h2
  refine contacts_box_subset_region D hL.posSemidef hL.orthonormal hL.eigenvector hL.eig_pos
    hL.time_pos hU0.le (near_of_mem_classCells hL hz) ha
    (by positivity : (0 : ℝ) < 2 * D.F.U ^ (2 * Exterior.tau)) (fun i => T * w i + 2 * ρ)
    (abs_frame_le_of_mem_nbhd D hL.posSemidef hL.orthonormal hL.eigenvector hU0.le hzc.1) ?_
    fun i hi0 => ?_
  · have h1 : D.spacing ≤ D.F.U :=
      (Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num : (3 / 5 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)
    have h2 : 30 * D.F.U ^ (9 / 10 : ℝ) ≤ D.F.U := by
      refine (mul_le_mul_of_nonneg_right hL.tenth (Real.rpow_nonneg hU0.le _)).trans_eq ?_
      rw [← Real.rpow_add hU0]; norm_num
    have h3 : D.F.U ≤ w 0 := hL.long
    have h4 := hgap 0
    rw [hTT]
    change T * w 0 + 2 * ρ + (D.spacing / 2 + ρ) + 25 * D.F.U ^ (9 / 10 : ℝ) + 3 ≤
      2 * T ^ 2 * w 0 / 4
    linarith only [h1, h2, h3, h4, hL.large, hρ]
  · have h1 : 8 * D.F.U ^ (9 / 20 : ℝ) ≤ w i := hL.wide i hi0
    have h2 := hgap i
    have h3 := two_le_rpow_radius hL
    rw [hTT]
    change T * w i + 2 * ρ + 25 * D.F.U ^ (9 / 20 : ℝ) + 3 ≤ 2 * T ^ 2 * w i / 4
    linarith only [h1, h2, h3, hL.radius]

/-- The energy of a cell of a class is at most the average of the local energies. -/
theorem ofReal_cellE_le_average {ρ : ℕ} (hL : IsLargeSlab D ρ) {x : Sample 4 S}
    (hae : ∀ y : Vec 4,
      (∀ c ∈ contactsOf n (D.box 6 y), c.point ∈ D.region (2 * D.F.U ^ (2 * Exterior.tau))) →
      ∀ z ∈ D.box 1 y, ENNReal.ofReal (cellE (D.env.field x) z (D.volt x)) ≤
        ENNReal.ofReal (D.datumBound ^ 2) * J y x z)
    {lam : ℝ} {j : ℤ} {m z : Fin 4 → ℤ} (hz : z ∈ classCells D ρ lam j m) :
    ENNReal.ofReal (cellE (D.env.field x) z (D.volt x)) ≤
      ENNReal.ofReal (D.datumBound ^ 2) * (shiftCount D : ℝ≥0∞)⁻¹ *
        ∑ a ∈ Finset.Icc 1 (shiftCount D),
          J (classCenter D lam j m + intVec (slabShift D a)) x z := by
  have hg := (half_rpow_le_shiftCount hL).2
  have hg0 : (shiftCount D : ℝ≥0∞) ≠ 0 := by
    rw [Nat.cast_ne_zero]; omega
  set E := ENNReal.ofReal (cellE (D.env.field x) z (D.volt x)) with hE
  have h1 : ∀ a ∈ Finset.Icc 1 (shiftCount D), E ≤ ENNReal.ofReal (D.datumBound ^ 2) *
      J (classCenter D lam j m + intVec (slabShift D a)) x z := by
    intro a ha
    have ha' := (Finset.mem_Icc.1 ha).2
    refine hae _ (contacts_of_mem_classCells hL hz ha') z ?_
    have h2 := sub_shift_mem_box_of_mem hL ha' z hz
    unfold ThinData.box at h2 ⊢
    rwa [Set.mem_ofPred_eq, intVec_sub_shift] at h2
  have h2 : (shiftCount D : ℝ≥0∞) * E ≤ ENNReal.ofReal (D.datumBound ^ 2) *
      ∑ a ∈ Finset.Icc 1 (shiftCount D),
        J (classCenter D lam j m + intVec (slabShift D a)) x z := by
    rw [Finset.mul_sum]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h1)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [mul_right_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hg0)
    (Or.inl (ENNReal.natCast_ne_top _)), mul_comm E]
  exact h2

/-- The energies of the slabs of one phase are bounded by the averaged local energies. -/
theorem localTerm_le {ρ : ℕ} (hL : IsLargeSlab D ρ) {x : Sample 4 S}
    (hae : ∀ y : Vec 4,
      (∀ c ∈ contactsOf n (D.box 6 y), c.point ∈ D.region (2 * D.F.U ^ (2 * Exterior.tau))) →
      ∀ z ∈ D.box 1 y, ENNReal.ofReal (cellE (D.env.field x) z (D.volt x)) ≤
        ENNReal.ofReal (D.datumBound ^ 2) * J y x z)
    (lam : ℝ) :
    ENNReal.ofReal D.vol⁻¹ * (⨆ j : ℤ, ∑' z : slabCells D ρ lam j,
        ENNReal.ofReal (cellE (D.env.field x) z.1 (D.volt x))) ≤
      ⨆ j : slabIdx D ρ lam, ∑ m : classIdx D ρ, slabTerm D J ρ lam j.1 m.1 x := by
  set e : (Fin 4 → ℤ) → ℝ≥0∞ := fun z => ENNReal.ofReal (cellE (D.env.field x) z (D.volt x))
    with he
  rw [ENNReal.mul_iSup]
  refine iSup_le fun j => ?_
  have hset : slabCells D ρ lam j = (slabFinset D ρ lam j : Set (Fin 4 → ℤ)) := by
    ext z; exact (mem_slabFinset hL).symm
  have htsum : ∑' z : slabCells D ρ lam j, e z.1 = ∑ z ∈ slabFinset D ρ lam j, e z :=
    (tsum_congr_set_coe e hset).trans (Finset.tsum_subtype (slabFinset D ρ lam j) e)
  change ENNReal.ofReal D.vol⁻¹ * ∑' z : slabCells D ρ lam j, e z.1 ≤ _
  rw [htsum]
  rcases (slabFinset D ρ lam j).eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · rw [h0, Finset.sum_empty, mul_zero]; exact zero_le
  have hj : j ∈ slabIdx D ρ lam := mem_slabIdx hL ((mem_slabFinset hL).1 hz₀)
  refine le_iSup_of_le ⟨j, hj⟩ ?_
  have hfib : ∑ z ∈ slabFinset D ρ lam j, e z =
      ∑ m ∈ classIdx D ρ, ∑ z ∈ classCells D ρ lam j m, e z :=
    (Finset.sum_fiberwise_of_maps_to
      (fun z hz => cellClass_mem_classIdx hL ((mem_slabFinset hL).1 hz)) e).symm
  rw [hfib, Finset.mul_sum, Finset.sum_coe_sort (classIdx D ρ)
    (fun m => slabTerm D J ρ lam j m x)]
  refine Finset.sum_le_sum fun m _ => ?_
  have h1 : ∑ z ∈ classCells D ρ lam j m, e z ≤
      ENNReal.ofReal (D.datumBound ^ 2) * (shiftCount D : ℝ≥0∞)⁻¹ *
        shiftSum D J (classCenter D lam j m) (classCells D ρ lam j m) x := by
    unfold shiftSum
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun z hz => ofReal_cellE_le_average hL hae hz
  refine (mul_le_mul' le_rfl h1).trans_eq ?_
  unfold slabTerm slabCoeff
  ring

/-- The means of the averaged sums of one slab add up. -/
theorem sum_lintegral_slabTerm_le {ρ : ℕ} (hL : IsLargeSlab D ρ)
    (hJm : ∀ y z, Measurable fun x => J y x z)
    (hJs : ∀ (y : Vec 4) (k : Fin 4 → ℤ) x z,
      J (y + intVec k) x (z + k) = J y (shiftSample k x) z)
    {P : Measure (Sample 4 S)} (hstat : ∀ a, MeasurePreserving (shiftSample a) P P)
    {L : ℝ≥0∞} (hbox : ∀ y, lqNorm 1 (fun x => ∑' z : D.box 1 y, J y x z) P ≤ L)
    (lam : ℝ) (j : ℤ) :
    ∑ m : classIdx D ρ, ∫⁻ x, slabTerm D J ρ lam j m.1 x ∂P ≤
      (classIdx D ρ).card *
        (slabCoeff D * (ENNReal.ofReal (2 * (D.spacing / 2 + ρ) + 3) * L)) := by
  have h1 : ∀ m : Fin 4 → ℤ, ∫⁻ x, slabTerm D J ρ lam j m x ∂P ≤
      slabCoeff D * (ENNReal.ofReal (2 * (D.spacing / 2 + ρ) + 3) * L) := by
    intro m
    unfold slabTerm
    rw [lintegral_const_mul _ (measurable_shiftSum D hJm _ _)]
    refine mul_le_mul' le_rfl (lintegral_shiftSum_le D hL.orthonormal hJm hJs hstat ?_
      (hbox _) (fun z hz => near_of_mem_classCells hL hz)
      fun a ha => sub_shift_mem_box_of_mem hL ha)
    have := one_le_spacing hL
    have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
    positivity
  refine (Finset.sum_le_sum fun m _ => h1 m.1).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

/-- The `L^p` norm of one averaged sum. -/
theorem lqNorm_slabTerm_le {ρ : ℕ} (hL : IsLargeSlab D ρ)
    (hJm : ∀ y z, Measurable fun x => J y x z)
    (hJs : ∀ (y : Vec 4) (k : Fin 4 → ℤ) x z,
      J (y + intVec k) x (z + k) = J y (shiftSample k x) z)
    {P : Measure (Sample 4 S)} (hstat : ∀ a, MeasurePreserving (shiftSample a) P P)
    {p : ℝ} (hp : 1 ≤ p) {L : ℝ≥0∞}
    (hbox : ∀ y, lqNorm p (fun x => ∑' z : D.box 1 y, J y x z) P ≤ L)
    (lam : ℝ) (j : ℤ) (m : Fin 4 → ℤ) :
    lqNorm p (slabTerm D J ρ lam j m) P ≤
      ENNReal.ofReal D.vol⁻¹ * ENNReal.ofReal (D.datumBound ^ 2) * L := by
  have hg := (half_rpow_le_shiftCount hL).2
  have hg0 : (shiftCount D : ℝ≥0∞) ≠ 0 := by
    rw [Nat.cast_ne_zero]; omega
  have hc : slabCoeff D ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
    exact ENNReal.inv_ne_top.2 hg0
  unfold slabTerm
  rw [lqNorm_const_mul (zero_lt_one.trans_le hp) hc]
  refine (mul_le_mul' le_rfl (lqNorm_shiftSum_le D hL.orthonormal hJm hJs hstat hp (hbox _)
    fun a ha => sub_shift_mem_box_of_mem hL ha)).trans_eq ?_
  unfold slabCoeff
  rw [mul_assoc (ENNReal.ofReal D.vol⁻¹ * ENNReal.ofReal (D.datumBound ^ 2)),
    ENNReal.inv_mul_cancel_left hg0 (ENNReal.natCast_ne_top _)]

/-- The colour of a class: its residues modulo `60`. -/
noncomputable def classColour (ρ : ℕ) (m : classIdx D ρ) : Fin (60 ^ 4) :=
  finFunctionFinEquiv fun i => ⟨(m.1 i % 60).toNat, by omega⟩

/-- The averaged sums of the classes of one colour are independent. -/
theorem iIndepFun_slabTerm {ρ : ℕ} (hL : IsLargeSlab D ρ)
    (hJm : ∀ y z, Measurable fun x => J y x z)
    (hJloc : ∀ y x x', (∀ z ∈ D.box 7 y, x z = x' z) → ∀ z, J y x z = J y x' z)
    {P : Measure (Sample 4 S)} [IsProbabilityMeasure P]
    (hrange : IsRangeDependent (latticeNear 4 2) P) (lam : ℝ) (j : ℤ) (c : Fin (60 ^ 4)) :
    iIndepFun (fun m : {m : classIdx D ρ // classColour ρ m = c} =>
      slabTerm D J ρ lam j m.1.1) P := by
  refine iIndepFun_of_local hrange
    (fun m : {m : classIdx D ρ // classColour ρ m = c} =>
      ⋃ a ∈ Finset.Icc 1 (shiftCount D),
        D.box 7 (classCenter D lam j m.1.1 + intVec (slabShift D a)))
    (fun m m' hne z hz z' hz' => ?_) _
    (fun m => (measurable_shiftSum D hJm _ _).const_mul _) fun m x x' h => ?_
  · obtain ⟨a, -, ha⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨b, -, hb⟩ := Set.mem_iUnion₂.1 hz'
    have h1 : m.1.1 ≠ m'.1.1 := fun h => hne (Subtype.ext (Subtype.ext h))
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
    have h0 : ∀ u : classIdx D ρ, u.1 0 = 0 := fun u => by
      have := Fintype.mem_piFinset.1 u.2 0
      rwa [ite_eq_left rfl, Finset.mem_singleton] at this
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hi (by rw [h0, h0])
    have hcol : (m.1.1 i % 60).toNat = (m'.1.1 i % 60).toNat := by
      have h2 := finFunctionFinEquiv.injective (m.2.trans m'.2.symm)
      exact Fin.mk.inj_iff.1 (congrFun h2 i)
    have h60 : 60 ≤ |m.1.1 i - m'.1.1 i| := by
      have h3 : m.1.1 i % 60 = m'.1.1 i % 60 := by omega
      rcases le_total 0 (m.1.1 i - m'.1.1 i) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    exact not_latticeNear_of_classes D hL.orthonormal (two_le_rpow_radius hL)
      (zero_le_one.trans hL.one_le) hi0 h60 ha hb
  · unfold slabTerm
    rw [shiftSum_congr D hJloc _ _ h]

end HDHC.ExtF

end
