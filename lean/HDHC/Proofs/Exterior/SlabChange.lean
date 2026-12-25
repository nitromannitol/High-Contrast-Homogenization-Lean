module

public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.PlateVoltage.Positions
public import HDHC.Proofs.Walk.WalkProjection.Ingredients
public import HDHC.Proofs.Three.LongRecord.Constants
public import HDHC.Statements.Exterior.SlabChange
public import HDHC.Statements.Exterior.ThinScales
import HDHC.Proofs.Exterior.ThinScales

/-!
# The change of the primed observation

The estimate is `ChangeEstimateDatum` for the set `O` of cells within the radius of the mass of a
changed cell. Every cell near `O` lies in a box of fixed size about a changed cell, so the sum over
these cells is at most a constant times the sum over the changed cells.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace ExtG

/-- Membership in a lattice box, by coordinates. -/
theorem mem_box {k : ℕ} {z z' : Fin 4 → ℤ} :
    z' ∈ latticeBox k z ↔ ∀ i, |z' i - z i| ≤ (k : ℤ) := by
  simp only [latticeBox, Finset.mem_Icc, Pi.le_def, ← forall_and]
  exact forall_congr' fun i => by rw [abs_le]; omega

end ExtG

open ExtG in
/-- E47b, (11.7). `ThinScales` is used for `V_t > 0`, the support of the data and the bound of the
datum. -/
theorem SlabChange.proof_of (hT : ThinScales.Stmt) : SlabChange.Stmt := by
  intro q hq c k' hc
  obtain ⟨c₀, kc, hc₀, H⟩ := ChangeEstimateDatum.proof 4 k' c (by norm_num) hc
  obtain ⟨C₃, -, hscales⟩ := hT q hq
  refine ⟨2 * kc + k', max (c₀ * ((2 * (kc + k') + 1) ^ 4 : ℕ)) (2 * c₀),
    le_max_of_le_right (by linarith), fun k w hk hw n S _ _ D hD C hC => ?_⟩
  refine ⟨{X | IsNetworkField D.F.U c C.κ₁ (C.field X) (C.weights X) ∧
      IsSpeedMass c k' (C.field X) (C.weights X) (C.mass X)},
    hC.networkField.and hC.isSpeedMass, fun X hX X' hX' s hs => ?_⟩
  obtain ⟨-, hv, -, -, hsupp, -, -, -, -, hdat, -⟩ := hscales n S D hD
  have hU : 1 ≤ D.F.U := hD.level.massLevel.level.one_le
  have hU0 : 0 ≤ D.F.U := by linarith
  have ht : 1 ≤ D.t :=
    (Real.one_le_rpow hU (by unfold Exterior.alp; norm_num)).trans hD.le_time
  have ht0 : 0 ≤ D.t := by linarith
  have ht' : 0 ≤ D.t⁻¹ := inv_nonneg.2 ht0
  -- the data have finite support
  have hnorm : ∀ L : Mat 4, ∀ y ∈ ellipsoid D.x₀ L, ‖y‖ ≤ ‖D.x₀‖ + |opNorm L| := by
    rintro L y ⟨v, hv', rfl⟩
    refine (norm_add_le _ _).trans (add_le_add le_rfl
      ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_))
    rw [Real.norm_eq_abs]
    exact (LongRecord.abs_mulVec_le L v hv' i).trans (le_abs_self _)
  have hf : D.datum.support.Finite := by
    refine (W3.finite_contacts_dist (0 : Fin 4 → ℤ) (‖D.x₀‖ +
      |opNorm ((2 * D.F.U ^ (2 * Exterior.tau) * D.timeLength) • D.F.A)|)).subset fun x hx => ?_
    have hmem : x.point ∈ D.region (2 * D.F.U ^ (2 * Exterior.tau)) := by
      by_contra h
      exact hx (by unfold ThinData.datum; exact ite_eq_right h)
    have h0 : intVec (0 : Fin 4 → ℤ) = 0 := funext fun i => by simp [intVec]
    rw [Set.mem_ofPred_eq, h0, sub_zero]
    exact hnorm _ _ hmem
  have hBfin : {z : Fin 4 → ℤ | intVec z ∈ D.region ((2 * D.K) ^ C₃)}.Finite := by
    obtain ⟨r, hr⟩ := exists_nat_gt
      (‖D.x₀‖ + |opNorm (((2 * D.K) ^ C₃ * D.timeLength) • D.F.A)|)
    refine (latticeBox r (0 : Fin 4 → ℤ)).finite_toSet.subset fun z hz =>
      Finset.mem_coe.2 (mem_box.2 fun i => ?_)
    have h1 : |(z i : ℝ)| ≤ r := by
      have h2 := (norm_le_pi_norm (intVec z) i).trans (hnorm _ _ hz)
      rw [Real.norm_eq_abs] at h2
      exact h2.trans hr.le
    rw [Pi.zero_apply, sub_zero]
    exact_mod_cast h1
  have hsup : (Observation.flux D.slopes D.loads).SupportedIn
      {z : Fin 4 → ℤ | intVec z ∈ D.region ((2 * D.K) ^ C₃)} := fun z hz => by
    have h0 : sampleWeight D.χ (D.l • D.W.A) D.x₀ z = 0 := by
      by_contra h
      exact hz (hsupp z h)
    exact ⟨by simp [ThinData.slopes, h0], by simp [ThinData.loads, h0]⟩
  -- the cells where the two fields or masses differ
  let O : Set (Fin 4 → ℤ) := {y | ∃ z ∈ s, y ∈ latticeBox k' z.1}
  have hOfin : O.Finite :=
    (s.biUnion fun z => latticeBox k' z.1).finite_toSet.subset fun y hy =>
      Finset.mem_coe.2 (Finset.mem_biUnion.2 hy)
  have hO : ContainsChanges O (C.field X) (C.field X') (C.mass X) (C.mass X') := by
    intro y hy
    have hag : ∀ z : D.CutIndex C.lam C.r₀, z.1 ∈ latticeBox k' y → X z = X' z := fun z hz =>
      hs z fun hzs => hy ⟨z, hzs, mem_box.2 fun i => by
        rw [abs_sub_comm]; exact mem_box.1 hz i⟩
    refine ⟨?_, fun a => hC.mass_local X X' (y, a) hag⟩
    unfold ThinCut.field
    by_cases h : y ∈ D.gaps C.lam C.r₀
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h, hag ⟨y, h⟩ (mem_box.2 fun i => by simp)]
  -- the weights and the bound of the datum
  have hfinw : ∀ (Y : C.Input) (j : ℕ) y, C.localWeight j Y y ≠ ∞ := fun Y j y =>
    (max_lt ENNReal.one_lt_top
      ((Finset.sup_lt_iff bot_lt_top).2 fun _ _ => ENNReal.ofReal_lt_top)).ne
  have hwb : ∀ (Y : C.Input) y,
      WeightBound (C.weights Y) kc y (C.localWeight kc Y y).toReal := fun Y y y' hy' =>
    (ENNReal.ofReal_le_iff_le_toReal (hfinw Y kc y)).1
      (le_trans (Finset.le_sup (f := fun z' => ENNReal.ofReal (C.weights Y z')) hy')
        (le_max_right _ _))
  have hb0 : 0 ≤ D.datumBound :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hU0 _)) (Real.sqrt_nonneg _)
  have hsz0 : ∀ j y, 0 ≤ D.datumSize j y := fun j y => by
    unfold ThinData.datumSize
    split_ifs
    exacts [hb0, le_rfl]
  have hsz : ∀ y (x : Contact 4 n), x.1 ∈ latticeBox kc y → |D.datum x| ≤ D.datumSize kc y := by
    intro y x hx
    unfold ThinData.datumSize
    split_ifs with h
    · exact hdat x
    · have h0 : D.datum x = 0 := by
        by_contra h0
        exact h ⟨x, hx, h0⟩
      simp [h0]
  -- the change estimate
  have key : ENNReal.ofReal |C.value X' - C.value X| ≤ ENNReal.ofReal (c₀ * √D.F.U) *
      ∑' y : latticeNbhd kc O, ENNReal.ofReal
        ((C.localWeight kc X y).toReal ^ c₀ * (C.localWeight kc X' y).toReal ^ c₀ *
          √((∑ z' ∈ latticeBox kc y, C.cost X z') *
            ∑ z' ∈ latticeBox kc y, C.energy kc X' z')) :=
    H n D.F.U C.κ₁ (C.field X) (C.field X') (C.weights X) (C.weights X') (C.mass X) (C.mass X')
      hX.1 hX'.1 hX.2 hX'.2 O hO (Or.inl hOfin) D.t D.datum
      {z : Fin 4 → ℤ | intVec z ∈ D.region ((2 * D.K) ^ C₃)} D.slopes D.loads ht hf hBfin hsup
      (fun y => (C.localWeight kc X y).toReal) (fun y => (C.localWeight kc X' y).toReal)
      (D.datumSize kc) (fun y => ⟨hwb X y, hwb X' y⟩) hsz
  -- signs
  have hcost0 : ∀ z', 0 ≤ C.cost X z' := fun z' =>
    W8.cost_nonneg ht0 hU0 hX.1 (fun a => (contactArea_pos 4 n).le.trans (hX.2.area_le a)) _ z'
  have henergy0 : ∀ z', 0 ≤ C.energy kc X' z' := fun z' =>
    add_nonneg (add_nonneg ((hX'.1.regular z').isNetwork.energy_nonneg _)
        (mul_nonneg ht' (sq_nonneg _)))
      (mul_nonneg ht' (Finset.sum_nonneg fun a _ =>
        mul_nonneg ((contactArea_pos 4 n).le.trans (hX'.2.area_le _))
          (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  have hkc : kc ≤ k := by omega
  have henergy : ∀ z', C.energy kc X' z' ≤ C.energy k X' z' := fun z' => by
    have hsub : latticeBox kc z' ⊆ latticeBox k z' := fun v hv' => mem_box.2 fun i =>
      (mem_box.1 hv' i).trans (by exact_mod_cast hkc)
    have hmono : D.datumSize kc z' ≤ D.datumSize k z' := by
      unfold ThinData.datumSize
      split_ifs with h1 h2
      · exact le_rfl
      · obtain ⟨x, hx, h0⟩ := h1
        exact absurd ⟨x, hsub hx, h0⟩ h2
      · exact hb0
      · exact le_rfl
    exact add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hsz0 _ _) hmono 2) ht')) le_rfl
  -- one cell near `O` against one changed cell
  have hpt : ∀ z ∈ s, ∀ y ∈ latticeBox (kc + k') z.1,
      ENNReal.ofReal
        ((C.localWeight kc X y).toReal ^ c₀ * (C.localWeight kc X' y).toReal ^ c₀ *
          √((∑ z' ∈ latticeBox kc y, C.cost X z') *
            ∑ z' ∈ latticeBox kc y, C.energy kc X' z')) ≤
        (C.costPart k w X z.1 * C.energyPart k w X' z.1) ^ (1 / 2 : ℝ) := by
    intro z _ y hy
    have hbox : latticeBox kc y ⊆ latticeBox k z.1 := fun v hv' => mem_box.2 fun i => by
      have h1 := mem_box.1 hv' i
      have h2 := mem_box.1 hy i
      have h3 := abs_sub_le (v i) (y i) (z.1 i)
      have h4 : (2 : ℤ) * kc + k' ≤ k := by exact_mod_cast hk
      push_cast at h2
      omega
    have hw2 : 2 * c₀ ≤ w := (le_max_right _ _).trans hw
    have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hpow : ∀ Y : C.Input, ENNReal.ofReal ((C.localWeight kc Y y).toReal ^ c₀) ≤
        (C.localWeight k Y z.1 ^ w) ^ (1 / 2 : ℝ) := fun Y => by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),
        ENNReal.ofReal_toReal (hfinw Y kc y), ← ENNReal.rpow_mul]
      have hLM : C.localWeight kc Y y ≤ C.localWeight k Y z.1 :=
        max_le_max le_rfl (Finset.sup_mono hbox)
      exact (ENNReal.rpow_le_rpow hLM (by linarith)).trans
        (ENNReal.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith))
    have hCS : 0 ≤ ∑ z' ∈ latticeBox kc y, C.cost X z' := Finset.sum_nonneg fun z' _ => hcost0 z'
    have hES : 0 ≤ ∑ z' ∈ latticeBox kc y, C.energy kc X' z' :=
      Finset.sum_nonneg fun z' _ => henergy0 z'
    have hcs : ENNReal.ofReal (∑ z' ∈ latticeBox kc y, C.cost X z') ≤
        ∑ z' ∈ latticeBox k z.1, ENNReal.ofReal (C.cost X z') := by
      rw [ENNReal.ofReal_sum_of_nonneg fun z' _ => hcost0 z']
      exact Finset.sum_le_sum_of_subset hbox
    have hes : ENNReal.ofReal (∑ z' ∈ latticeBox kc y, C.energy kc X' z') ≤
        ∑ z' ∈ latticeBox k z.1, ENNReal.ofReal (C.energy k X' z') := by
      rw [ENNReal.ofReal_sum_of_nonneg fun z' _ => henergy0 z']
      exact (Finset.sum_le_sum fun z' _ => ENNReal.ofReal_le_ofReal (henergy z')).trans
        (Finset.sum_le_sum_of_subset hbox)
    have hp : 0 ≤ (C.localWeight kc X y).toReal ^ c₀ := Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hp' : 0 ≤ (C.localWeight kc X' y).toReal ^ c₀ := Real.rpow_nonneg ENNReal.toReal_nonneg _
    rw [ENNReal.ofReal_mul (mul_nonneg hp hp'), ENNReal.ofReal_mul hp, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hCS hES) half, ENNReal.ofReal_mul hCS]
    refine (mul_le_mul' (mul_le_mul' (hpow X) (hpow X'))
      (ENNReal.rpow_le_rpow (mul_le_mul' hcs hes) half)).trans_eq ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ half, ← ENNReal.mul_rpow_of_nonneg _ _ half]
    congr 1
    have hV : ENNReal.ofReal D.vol * ENNReal.ofReal D.vol⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hv.le, mul_inv_cancel₀ hv.ne', ENNReal.ofReal_one]
    unfold ThinCut.costPart ThinCut.energyPart
    rw [mul_mul_mul_comm (ENNReal.ofReal D.vol), hV, one_mul, mul_mul_mul_comm]
  -- the sum
  have hsub : latticeNbhd kc O ⊆ ↑(s.biUnion fun z => latticeBox (kc + k') z.1) := by
    rintro y ⟨o, ⟨z, hz, ho⟩, hyo⟩
    refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨z, hz, mem_box.2 fun i => ?_⟩)
    have h1 := hyo i
    have h2 := mem_box.1 ho i
    have h3 := abs_sub_le (y i) (o i) (z.1 i)
    push_cast
    omega
  have hsum : ∀ F : (Fin 4 → ℤ) → ℝ≥0∞, ∀ g : D.CutIndex C.lam C.r₀ → ℝ≥0∞,
      (∀ z ∈ s, ∀ y ∈ latticeBox (kc + k') z.1, F y ≤ g z) →
      ∑' y : latticeNbhd kc O, F y ≤ (((2 * (kc + k') + 1) ^ 4 : ℕ) : ℝ≥0∞) * ∑ z ∈ s, g z := by
    intro F g hFg
    refine (ENNReal.tsum_mono_subtype F hsub).trans ?_
    rw [Finset.tsum_subtype' _ F, Finset.mul_sum]
    calc ∑ y ∈ s.biUnion (fun z => latticeBox (kc + k') z.1), F y
        ≤ ∑ y ∈ s.biUnion (fun z => latticeBox (kc + k') z.1),
            ∑ z ∈ s, if y ∈ latticeBox (kc + k') z.1 then g z else 0 := by
          refine Finset.sum_le_sum fun y hy => ?_
          obtain ⟨z, hz, hyz⟩ := Finset.mem_biUnion.1 hy
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) hz)
          rw [ite_eq_left hyz]
          exact hFg z hz y hyz
      _ = ∑ z ∈ s, ∑ y ∈ s.biUnion (fun z => latticeBox (kc + k') z.1),
            if y ∈ latticeBox (kc + k') z.1 then g z else 0 := Finset.sum_comm
      _ ≤ ∑ z ∈ s, (((2 * (kc + k') + 1) ^ 4 : ℕ) : ℝ≥0∞) * g z := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul' (Nat.cast_le.2 ((Finset.card_le_card
            Finset.inter_subset_right).trans_eq (W3.card_latticeBox _ _))) le_rfl
  rw [abs_sub_comm]
  refine key.trans ((mul_le_mul' le_rfl (hsum _ _ hpt)).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (mul_nonneg (by linarith) (Real.sqrt_nonneg _)), mul_right_comm c₀]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))) le_rfl

/-- E47b, (11.7), with the scales of the thin setting. -/
theorem SlabChange.proof : SlabChange.Stmt := SlabChange.proof_of ThinScales.proof

end HDHC
