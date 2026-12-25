module

public import HDHC.Defs.Exterior.Cut
public import HDHC.Defs.Exterior.ThinBox
public import HDHC.Proofs.Exterior.NearRadius
import HDHC.Proofs.Exterior.DatumObservation.Geometry
import HDHC.Proofs.Exterior.EndSlabs
import HDHC.Proofs.Exterior.GoodPhase
import HDHC.Proofs.Exterior.SlabLaw
import HDHC.Proofs.Exterior.ThinProposition
import HDHC.Proofs.Exterior.ThinScales
import HDHC.Proofs.Three.DeterminantRatio.LevelComparison

/-!
# The cells of a cut near the data

Geometry of the near set and the pointwise bounds for the costs and energies of a good cut, for
`SlabCosts`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC.ExtG

variable {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S}

theorem abs_sub_le_of_mem_box {k : ℕ} {z z' : Fin 4 → ℤ} (h : z' ∈ latticeBox k z) (i : Fin 4) :
    |(intVec z' - intVec z) i| ≤ k := by
  have h1 := (Finset.mem_Icc.1 h).1 i
  have h2 := (Finset.mem_Icc.1 h).2 i
  simp only at h1 h2
  have h3 : |z' i - z i| ≤ (k : ℤ) := abs_le.2 ⟨by omega, by omega⟩
  have h4 : (intVec z' - intVec z) i = ((z' i - z i : ℤ) : ℝ) := by simp [intVec]
  rw [h4]
  exact_mod_cast h3

/-- The near cells are within `U³` of the point of the test. -/
theorem near_bounds (q : ThinConst) (hq : q.IsValid) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (D : ThinData n S), IsThinSetting q D → (2 * D.K) ^ C ≤ D.F.U →
      ∀ z ∈ D.nearCells, |D.coord z| ≤ D.F.U ^ 3 ∧ ‖intVec z - D.x₀‖ ≤ 4 * D.F.U ^ 3 := by
  obtain ⟨Ca, hCa, hco⟩ := ExtE.abs_coord_le_of_mem_region q hq
  obtain ⟨Ct, _, hsc⟩ := ThinScales.proof q hq
  refine ⟨max Ca 1, le_max_of_le_left hCa, fun n S _ _ D h hU z hz => ?_⟩
  have h2K : (2 : ℝ) < 2 * D.K := by linarith [h.one_lt]
  have h1K : (1 : ℝ) ≤ 2 * D.K := by linarith
  have hU2 : 2 ≤ D.F.U := by
    refine h2K.le.trans (le_trans ?_ hU)
    have := Real.rpow_le_rpow_of_exponent_le h1K (le_max_right Ca 1)
    rwa [Real.rpow_one] at this
  have hU1 : 1 ≤ D.F.U := by linarith
  have hU0 : 0 < D.F.U := by linarith
  have hCaU : (2 * D.K) ^ Ca ≤ D.F.U :=
    (Real.rpow_le_rpow_of_exponent_le h1K (le_max_left _ _)).trans hU
  have hτ : 0 ≤ Exterior.tau := by norm_num [Exterior.tau, Exterior.alp]
  have hr : 0 ≤ D.F.U ^ Exterior.tau := Real.rpow_nonneg hU0.le _
  have hcube : D.F.U ^ (3 : ℝ) = D.F.U ^ 3 := by exact_mod_cast Real.rpow_natCast D.F.U 3
  have hcoord : |D.coord z| ≤ D.F.U ^ 3 := by
    refine (hco n S D h _ hr z hz).trans ?_
    calc D.F.U ^ Exterior.tau * ((2 * D.K) ^ Ca * D.F.U ^ (1 + Exterior.alp / 2))
        ≤ D.F.U ^ Exterior.tau * (D.F.U ^ (1 : ℝ) * D.F.U ^ (1 + Exterior.alp / 2)) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCaU
            (Real.rpow_nonneg hU0.le _)) hr
      _ = D.F.U ^ (Exterior.tau + (1 + (1 + Exterior.alp / 2))) := by
          rw [← Real.rpow_add hU0, ← Real.rpow_add hU0]
      _ ≤ D.F.U ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hU1
          (by norm_num [Exterior.tau, Exterior.alp])
      _ = D.F.U ^ 3 := hcube
  refine ⟨hcoord, (norm_le_of_frame h.orthonormal (B := D.F.U ^ 3) (by positivity)
    fun i => ?_).trans (by linarith [pow_nonneg hU0.le 3])⟩
  by_cases hi : i = 0
  · rw [hi]; exact hcoord
  obtain ⟨_, _, _, _, _, _, heig, _⟩ := hsc n S D h
  have hM : D.F.M.PosSemidef :=
    (ThreeRatio.posDef_M h.level.massLevel.level).posSemidef
  refine (ExtE.abs_frame_le_of_mem_region D hM h.orthonormal h.eigenvector hr hz i).trans ?_
  calc D.F.U ^ Exterior.tau * (D.timeLength * √(D.eig i))
      ≤ D.F.U ^ Exterior.tau *
          (D.F.U ^ (1 : ℝ) * D.F.U ^ ((1 + Exterior.alp + Exterior.kap) / 2)) := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_left ((heig i hi).2.trans
          (mul_le_mul_of_nonneg_right hU2 (Real.rpow_nonneg hU0.le _))) hr
    _ = D.F.U ^ (Exterior.tau + (1 + (1 + Exterior.alp + Exterior.kap) / 2)) := by
        rw [← Real.rpow_add hU0, ← Real.rpow_add hU0]
    _ ≤ D.F.U ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hU1
        (by norm_num [Exterior.tau, Exterior.alp, Exterior.kap])
    _ = D.F.U ^ 3 := hcube

/-- A half region is inside the region. -/
theorem region_half_subset {r : ℝ} : D.region (r / 2) ⊆ D.region r := by
  rintro x ⟨v, hv, rfl⟩
  refine ⟨(1 / 2 : ℝ) • v, ?_, ?_⟩
  · have h : vecNormSq ((1 / 2 : ℝ) • v) = 1 / 4 * vecNormSq v := by
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h0 : 0 ≤ vecNormSq v := vecNormSq_nonneg v
    rw [h]
    linarith only [hv, h0]
  · rw [Matrix.mulVec_smul, ← Matrix.smul_mulVec, smul_smul]
    congr 3
    ring

/-! ## The maximum of the weights -/

variable (C : ThinCut D)

/-- The maximum of the weights of `X` over the cells near the point of the test. -/
noncomputable def ballWeight (X : C.Input) : ℝ≥0∞ :=
  max 1 (⨆ z : D.CutIndex C.lam C.r₀, ⨆ _ : z.1 ∈ D.ball (D.F.U ^ 16),
    ENNReal.ofReal (D.V.weight (X z)))

theorem measurable_ballWeight (hw : Measurable D.V.weight) : Measurable (ballWeight C) :=
  measurable_const.max (Measurable.iSup fun z => Measurable.iSup fun _ =>
    (hw.comp (measurable_pi_apply z)).ennreal_ofReal)

theorem ballWeight_restrict_le (x : Sample 4 S) : ballWeight C (C.restrict x) ≤ D.maxWeight x :=
  max_le_max le_rfl (iSup₂_le fun z hz =>
    le_iSup₂ (f := fun z' _ => ENNReal.ofReal (D.V.weight (x z'))) z.1 hz)

theorem localWeight_le_ballWeight {k : ℕ} {z : Fin 4 → ℤ}
    (hz : ∀ z' ∈ latticeBox k z, z' ∈ D.ball (D.F.U ^ 16)) (X : C.Input) :
    C.localWeight k X z ≤ ballWeight C X := by
  refine max_le (le_max_left _ _) (Finset.sup_le fun z' hz' => ?_)
  unfold ThinCut.weights
  by_cases h : z' ∈ D.gaps C.lam C.r₀
  · rw [dite_eq_left h, ENNReal.ofReal_one]
    exact le_max_left _ _
  · rw [dite_eq_right h]
    exact le_max_of_le_right (le_iSup₂
      (f := fun (y : D.CutIndex C.lam C.r₀) (_ : y.1 ∈ D.ball (D.F.U ^ 16)) =>
        ENNReal.ofReal (D.V.weight (X y))) ⟨z', h⟩ (hz z' hz'))

theorem localWeight_restrict_le_boxWeight (k : ℕ) (x : Sample 4 S) (z : Fin 4 → ℤ) :
    C.localWeight k (C.restrict x) z ≤ D.boxWeight k x z := by
  refine max_le (le_max_left _ _) (Finset.sup_le fun z' hz' => ?_)
  unfold ThinCut.weights
  by_cases h : z' ∈ D.gaps C.lam C.r₀
  · rw [dite_eq_left h, ENNReal.ofReal_one]
    exact le_max_left _ _
  · rw [dite_eq_right h]
    exact le_max_of_le_right
      (Finset.le_sup (f := fun y => ENNReal.ofReal (D.V.weight (x y))) hz')

theorem boxWeight_le_maxWeight {k : ℕ} {z : Fin 4 → ℤ}
    (hz : ∀ z' ∈ latticeBox k z, z' ∈ D.ball (D.F.U ^ 16)) (x : Sample 4 S) :
    D.boxWeight k x z ≤ D.maxWeight x :=
  max_le_max le_rfl (Finset.sup_le fun z' hz' =>
    le_iSup₂ (f := fun y _ => ENNReal.ofReal (D.V.weight (x y))) z' (hz z' hz'))

/-- The box of a cell of the cut lies in the ball of radius `U¹⁶`. -/
theorem mem_ball_of_mem_part {k : ℕ} (hU : 5 ≤ D.F.U) (hk : (k : ℝ) + 4 ≤ D.F.U)
    (hnear : ∀ z ∈ D.nearCells, ‖intVec z - D.x₀‖ ≤ 4 * D.F.U ^ 3) (E : Bool)
    (z : D.CutIndex C.lam C.r₀) (hz : z ∈ C.part E) :
    ∀ z' ∈ latticeBox k z.1, z' ∈ D.ball (D.F.U ^ 16) := by
  intro z' hz'
  have hU1 : 1 ≤ D.F.U := by linarith
  have h1 : ‖intVec z' - intVec z.1‖ ≤ k :=
    (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 (abs_sub_le_of_mem_box hz')
  have h2 : ‖intVec z' - D.x₀‖ ≤ (k : ℝ) + ‖intVec z.1 - D.x₀‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (intVec z') (intVec z.1) D.x₀
    linarith only [this, h1]
  have h3 : ‖intVec z.1 - D.x₀‖ ≤ 4 * D.F.U ^ 15 := by
    cases E
    · have h4 : ‖intVec z.1 - D.x₀‖ ≤ 2 * D.F.U ^ 15 := hz.1
      have : 0 ≤ D.F.U ^ 15 := by positivity
      linarith only [h4, this]
    · have h4 := hnear z.1 hz
      have : D.F.U ^ 3 ≤ D.F.U ^ 15 := pow_le_pow_right₀ hU1 (by norm_num)
      linarith only [h4, this]
  change ‖intVec z' - D.x₀‖ ≤ D.F.U ^ 16
  have h5 : D.F.U ≤ D.F.U ^ 15 := le_self_pow₀ hU1 (by norm_num)
  have h6 : 5 * D.F.U ^ 15 ≤ D.F.U ^ 16 := by
    rw [pow_succ D.F.U 15, mul_comm (D.F.U ^ 15)]
    exact mul_le_mul_of_nonneg_right hU (by positivity)
  linarith only [h2, h3, h5, h6, hk]

/-! ## The window of a slab -/

theorem window_of_mem_box {k : ℕ} (he : vecDot (D.e 0) (D.e 0) = 1) (hU : 2 ≤ D.F.U)
    (h0 : 0 ≤ C.lam) (h1 : C.lam < D.spacing) (z : D.CutIndex C.lam C.r₀)
    (hz : z.1 ∈ D.nearCells) (hc : |D.coord z.1| ≤ D.F.U ^ 3) {z' : Fin 4 → ℤ}
    (hz' : z' ∈ latticeBox k z.1) :
    z' ∈ latticeNbhd (2 * k) D.nearCells ∧
      C.lam + ((C.slab z : ℤ) : ℝ) * D.spacing - (2 * k : ℕ) ≤ D.coord z' ∧
      D.coord z' ≤ C.lam + (((C.slab z : ℤ) : ℝ) + 1) * D.spacing + (2 * k : ℕ) := by
  have hU1 : 1 ≤ D.F.U := by linarith
  have hb1 : 1 ≤ D.spacing := Real.one_le_rpow hU1 (by norm_num)
  have hb : 0 < D.spacing := by linarith
  have hfar : |D.coord z.1| < (D.planes - 1) * D.spacing := by
    have h2 : D.F.U ^ 20 ≤ (D.planes : ℝ) := Nat.le_ceil _
    have h3 : D.F.U ^ 3 < D.F.U ^ 20 - 1 := by
      have h4 : D.F.U ^ 4 ≤ D.F.U ^ 20 := pow_le_pow_right₀ hU1 (by norm_num)
      have h5 : 8 ≤ D.F.U ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hU 3
        norm_num at this
        exact this
      have h6 : 2 * D.F.U ^ 3 ≤ D.F.U ^ 4 := by
        rw [pow_succ D.F.U 3, mul_comm]
        exact mul_le_mul_of_nonneg_left hU (by positivity)
      linarith only [h4, h5, h6]
    have h7 : (0 : ℝ) ≤ (D.planes : ℝ) - 1 := by
      have : (0 : ℝ) ≤ D.F.U ^ 3 := by positivity
      linarith only [h2, h3, this]
    calc |D.coord z.1| < (D.planes : ℝ) - 1 := by linarith only [hc, h3, h2]
      _ ≤ ((D.planes : ℝ) - 1) * D.spacing := le_mul_of_one_le_right h7 hb1
  obtain ⟨hne1, hne2⟩ := slab_ne_end (D := D) hb C h0 h1 z hfar
  have hfl : ((C.slab z : ℤ)) = ⌊(D.coord z.1 - C.lam) / D.spacing⌋ := by
    have h8 : ((C.slab z : ℤ)) = max (-(D.planes : ℤ) - 1)
        (min (D.planes : ℤ) ⌊(D.coord z.1 - C.lam) / D.spacing⌋) := Set.coe_projIcc _ _ _ _
    omega
  have h9 : ((C.slab z : ℤ) : ℝ) * D.spacing ≤ D.coord z.1 - C.lam := by
    rw [← le_div_iff₀ hb, hfl]
    exact Int.floor_le _
  have h10 : D.coord z.1 - C.lam ≤ (((C.slab z : ℤ) : ℝ) + 1) * D.spacing := by
    rw [← div_le_iff₀ hb, hfl]
    exact (Int.lt_floor_add_one _).le
  have h11 : |D.coord z' - D.coord z.1| ≤ 2 * (k : ℝ) := by
    have h12 : D.coord z' - D.coord z.1 = vecDot (D.e 0) (intVec z' - intVec z.1) := by
      simp only [ThinData.coord, vecDot, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [h12]
    exact X10.abs_vecDot_le he (abs_sub_le_of_mem_box hz')
  obtain ⟨h13, h14⟩ := abs_le.1 h11
  refine ⟨⟨z.1, hz, fun i => ?_⟩, ?_, ?_⟩
  · have h15 := (Finset.mem_Icc.1 hz').1 i
    have h16 := (Finset.mem_Icc.1 hz').2 i
    simp only at h15 h16
    exact abs_le.2 ⟨by push_cast; omega, by push_cast; omega⟩
  · push_cast
    linarith only [h9, h13]
  · push_cast
    linarith only [h10, h14]

/-! ## The bounds that a good cut gives -/

theorem costPart_le {k : ℕ} {w w' B : ℝ} (hw : 0 ≤ w) (hw' : 2 * w ≤ w') (hB : 0 ≤ B)
    (s : (Fin 4 → ℤ) → Sample 4 S → ℝ≥0∞) (x : Sample 4 S)
    (hs : ∀ z, ENNReal.ofReal (C.cost (C.restrict x) z) ≤
      ENNReal.ofReal (B * D.cost x z) + s z x)
    (z : Fin 4 → ℤ) (hz : ∀ z' ∈ latticeBox k z, z' ∈ D.ball (D.F.U ^ 16)) :
    C.localWeight k (C.restrict x) z ^ w * C.costPart k w (C.restrict x) z ≤
      ENNReal.ofReal D.vol * (ENNReal.ofReal B * D.nearCost k (2 * w) x z +
        D.maxWeight x ^ w' * ∑ z' ∈ latticeBox k z, s z' x) := by
  set L := C.localWeight k (C.restrict x) z with hL
  have hbox := localWeight_restrict_le_boxWeight C k x z
  have hmax : L ≤ D.maxWeight x := hbox.trans (boxWeight_le_maxWeight hz x)
  have h1 : L ^ (2 * w) ≤ D.maxWeight x ^ w' :=
    (ENNReal.rpow_le_rpow hmax (by linarith)).trans
      (ENNReal.rpow_le_rpow_of_exponent_le (le_max_left _ _) hw')
  have h2 : ∑ z' ∈ latticeBox k z, ENNReal.ofReal (C.cost (C.restrict x) z') ≤
      ENNReal.ofReal B * (∑ z' ∈ latticeBox k z, ENNReal.ofReal (D.cost x z')) +
        ∑ z' ∈ latticeBox k z, s z' x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z' _ => (hs z').trans_eq (by rw [ENNReal.ofReal_mul hB])
  have h3 : L ^ w * C.costPart k w (C.restrict x) z = ENNReal.ofReal D.vol *
      (L ^ (2 * w) * ∑ z' ∈ latticeBox k z, ENNReal.ofReal (C.cost (C.restrict x) z')) := by
    rw [two_mul, ENNReal.rpow_add_of_nonneg _ _ hw hw, ThinCut.costPart, ← hL]
    ring
  rw [h3]
  refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl h2).trans ?_)
  rw [mul_add, mul_left_comm]
  refine add_le_add (mul_le_mul' le_rfl ?_) (mul_le_mul' h1 le_rfl)
  exact mul_le_mul' (ENNReal.rpow_le_rpow hbox (by linarith)) le_rfl

theorem energyPart_le {k : ℕ} {w w' B : ℝ} (hw : 0 ≤ w) (hw' : w ≤ w') (hB : 0 ≤ B)
    (r : (Fin 4 → ℤ) → Sample 4 S → ℝ≥0∞) (x : Sample 4 S)
    (hr : ∀ z, ENNReal.ofReal (C.energy k (C.restrict x) z) ≤
      ENNReal.ofReal (B * D.energy k x z) + r z x)
    (z : Fin 4 → ℤ) (hz : ∀ z' ∈ latticeBox k z, z' ∈ D.ball (D.F.U ^ 16)) :
    C.energyPart k w (C.restrict x) z ≤
      ENNReal.ofReal D.vol⁻¹ * (ENNReal.ofReal B * D.nearEnergy k w x z +
        D.maxWeight x ^ w' * ∑ z' ∈ latticeBox k z, r z' x) := by
  set L := C.localWeight k (C.restrict x) z with hL
  have hbox := localWeight_restrict_le_boxWeight C k x z
  have hmax : L ≤ D.maxWeight x := hbox.trans (boxWeight_le_maxWeight hz x)
  have h1 : L ^ w ≤ D.maxWeight x ^ w' :=
    (ENNReal.rpow_le_rpow hmax hw).trans
      (ENNReal.rpow_le_rpow_of_exponent_le (le_max_left _ _) hw')
  have h2 : ∑ z' ∈ latticeBox k z, ENNReal.ofReal (C.energy k (C.restrict x) z') ≤
      ENNReal.ofReal B * (∑ z' ∈ latticeBox k z, ENNReal.ofReal (D.energy k x z')) +
        ∑ z' ∈ latticeBox k z, r z' x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z' _ => (hr z').trans_eq (by rw [ENNReal.ofReal_mul hB])
  rw [ThinCut.energyPart, ← hL]
  refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl h2).trans ?_)
  rw [mul_add, mul_left_comm]
  refine add_le_add (mul_le_mul' le_rfl ?_) (mul_le_mul' h1 le_rfl)
  exact mul_le_mul' (ENNReal.rpow_le_rpow hbox hw) le_rfl

end HDHC.ExtG
