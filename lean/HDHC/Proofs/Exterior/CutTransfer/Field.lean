module

public import HDHC.Proofs.Exterior.CutTransfer.Cell
public import HDHC.Proofs.Walk.TransferBounds
import HDHC.Proofs.Walk.AreaOscillation

/-!
# The transfer across the gaps for a field with a companion at level one

Helpers for node E44. The voltage `y` is estimated by (6.8) for the field `A` at the level `U`, and
`a` by (6.8) at level one for a network field `T` that is `√U D` on the cells near `z`. This gives
the estimate on every cell on which the cutoff is not zero. On the other cells the transfer is the
identity.
-/

public section

open Matrix

namespace HDHC.ExtG

variable {d n : ℕ}

/-- The constants of the four bounds may be enlarged. -/
theorem hasCellBounds_mono {U c M c' M' : ℝ} {A : CellMap d n} (hU : 0 ≤ U) (hA : IsNetwork A)
    (h : HasCellBounds U c M A) (hc : c ≤ c') (hM : M ≤ M') : HasCellBounds U c' M' A := by
  have hE : ∀ v : Terminal d n → ℝ, 0 ≤ energy A v := fun v => hA.energy_nonneg v
  refine ⟨fun v => ?_, fun ℓ b hb hℓ => ?_, fun ℓ v b s hb hℓ hs => ?_, fun ℓ v w b hb hℓ => ?_⟩
  · exact (h.mean v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hU) (hE v))
  · exact (h.voltage ℓ b hb hℓ).trans (mul_le_mul_of_nonneg_right hM (sq_nonneg b))
  · refine (h.product ℓ v b s hb hℓ hs).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg s)) (hE v)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (sq_nonneg b))
        (add_nonneg (mul_nonneg hU (hE v)) (areaNormSq_nonneg v))
  · refine (h.comm ℓ v w b hb hℓ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM hb) ?_)
    positivity

/-- The cutoff on the terminals of a cell. -/
noncomputable def cutChi (O : Set (Fin d → ℤ)) (z : Fin d → ℤ) : Terminal d n → ℝ :=
  fun a => cellCutoff O (intVec z + a.point)

/-- The interpolation on the terminals of a cell. -/
noncomputable def cutInterp (v : Contact d n → ℝ) (z : Fin d → ℤ) : Terminal d n → ℝ :=
  fun a => interp v (intVec z + a.point)

theorem cellVolt_transfer_eq (O : Set (Fin d → ℤ)) (w : Contact d n → ℝ) (z : Fin d → ℤ) :
    cellVolt (transfer O w) z = fun a =>
      (1 - cutChi O z a) * cellVolt w z a + cutChi O z a * cutInterp w z a := by
  funext a
  rw [cellVolt, transfer, glue_point, cutChi, cutInterp, cellVolt]

/-- The cutoff of a cell has values in `[0, 1]` and is Lipschitz. -/
theorem isCellCutoff_cutChi (O : Set (Fin d → ℤ)) (z : Fin d → ℤ) :
    IsCellCutoff (Interp.cutoffLip d) (cutChi (n := n) O z) where
  nonneg _ := (Interp.cellCutoff_mem O _).1
  le_one _ := (Interp.cellCutoff_mem O _).2
  lip a a' := by
    refine (Interp.cellCutoff_lip O _ _).trans_eq ?_
    rw [eucDist, eucDist, add_sub_add_left_eq_sub]

/-- (6.8) on the terminals of one cell. -/
theorem isNearConst_of_interp {v : Contact d n → ℝ} {z : Fin d → ℤ} {b e : ℝ}
    (h : (∀ y, y - intVec z ∈ closedCell d → |interp v y - b| ≤ e ∧
      ∀ y', y' - intVec z ∈ closedCell d → |interp v y - interp v y'| ≤ e * eucDist y y') ∧
        √(areaNormSq fun a => cellVolt v z a - b) ≤ e) :
    IsNearConst e b (cellVolt v z) (cutInterp v z) where
  abs_le a := (h.1 _ (Transfer.add_point_mem z a)).1
  lip a a' := by
    refine ((h.1 _ (Transfer.add_point_mem z a)).2 _ (Transfer.add_point_mem z a')).trans_eq ?_
    rw [eucDist, eucDist, add_sub_add_left_eq_sub]
  area_le := h.2

/-- The energy of the cell is at most the sum over the cells near it. -/
theorem cellE_le_sum {A : (Fin d → ℤ) → CellMap d n} (hA : ∀ z, IsNetwork (A z)) (k : ℕ)
    (z : Fin d → ℤ) (v : Contact d n → ℝ) :
    cellE A z v ≤ ∑ z' ∈ latticeBox k z, cellE A z' v :=
  Finset.single_le_sum (f := fun z' => cellE A z' v) (fun z' _ => (hA z').energy_nonneg _)
    (Interp.self_mem_latticeBox k z)

theorem sum_cellE_nonneg {A : (Fin d → ℤ) → CellMap d n} (hA : ∀ z, IsNetwork (A z))
    (S : Finset (Fin d → ℤ)) (v : Contact d n → ℝ) : 0 ≤ ∑ z' ∈ S, cellE A z' v :=
  Finset.sum_nonneg fun z' _ => (hA z').energy_nonneg _

/-- Off the cells next to `O` the transfer is the identity. -/
theorem cellVolt_transfer_far {O : Set (Fin d → ℤ)} {z : Fin d → ℤ} (hz : z ∉ latticeNbhd 1 O)
    (w : Contact d n → ℝ) : cellVolt (transfer O w) z = cellVolt w z := by
  funext a
  refine Transfer.transfer_apply_of_eq_zero ?_ w
  rw [glue_point]
  exact Interp.cellCutoff_eq_zero (Transfer.add_point_mem z a) hz

theorem sqrt_sqrt_eq {U : ℝ} (hU : 0 ≤ U) : √(√U) = U ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hU]
  norm_num

/-- The two fields near the cell `z`: `A` at the level `U`, `D`, and `T` at level one, which is
`√U D` near `z` if the cutoff is not zero on `z`; and the relation of `A` and `D` on `z`. -/
structure IsCutCell (U c κ κ' κ₁ h : ℝ) (A D T : (Fin d → ℤ) → CellMap d n)
    (H H' : (Fin d → ℤ) → ℝ) (O : Set (Fin d → ℤ)) (z : Fin d → ℤ) : Prop where
  fieldA : IsNetworkField U c κ A H
  fieldD : IsNetworkField U c κ' D H'
  fieldT : IsNetworkField 1 c κ₁ T H'
  weight : WeightBound H 2 z h
  weight' : WeightBound H' 2 z h
  eq : z ∈ latticeNbhd 1 O → ∀ z' ∈ latticeBox 2 z, T z' = √U • D z'
  cases : z ∈ O ∨ IsCloseMap (√(√U)) (√U) c (A z) (D z) ∨ (z ∉ latticeNbhd 1 O ∧ D z = A z)

/-- **The bound for the pairings and for the energy of the transfer**, node E44. -/
theorem exists_cut_bounds (d : ℕ) (hd : 1 ≤ d) (c : ℝ) (hc : 1 ≤ c) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ (n : ℕ) (U κ κ' κ₁ h : ℝ) (A D T : (Fin d → ℤ) → CellMap d n) (H H' : (Fin d → ℤ) → ℝ)
      (O : Set (Fin d → ℤ)) (z : Fin d → ℤ), IsCutCell U c κ κ' κ₁ h A D T H H' O z →
      ∀ y a : Contact d n → ℝ,
        |transferCell O D A z y a| ≤ B * h ^ B * U ^ (1 / 4 : ℝ) *
          √((∑ z' ∈ latticeBox 2 z, cellE A z' y) * ∑ z' ∈ latticeBox 2 z, cellE D z' a) ∧
        cellE D z (transfer O y) ≤ B * h ^ B * √U * ∑ z' ∈ latticeBox 2 z, cellE A z' y := by
  obtain ⟨_, _, _, _, hI⟩ := InterpolationBounds.proof_of AreaOscillation.proof d hd
  obtain ⟨cI, hcI, hI⟩ := hI c hc
  have hb₀ := Interp.one_le_cutoffLip hd
  set b₀ := Interp.cutoffLip d with hb₀d
  have hb0 : 0 ≤ b₀ := zero_le_one.trans hb₀
  have hb1 : 1 ≤ 1 + b₀ := by linarith only [hb0]
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hcI0 : 0 ≤ cI := zero_le_one.trans hcI
  set P := 9 * c ^ 2 * (1 + b₀) ^ 2 * cI ^ 2 with hP
  have hP0 : 0 ≤ P := by positivity
  have hcP : c ≤ P := by
    have h1 : 1 ≤ (1 + b₀) ^ 2 * cI ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb1) (one_le_pow₀ hcI)
    have h2 : c ≤ c ^ 2 := le_self_pow₀ hc two_ne_zero
    have h3 : c ^ 2 ≤ c ^ 2 * ((1 + b₀) ^ 2 * cI ^ 2) := le_mul_of_one_le_right (sq_nonneg c) h1
    have h4 : 0 ≤ c ^ 2 * ((1 + b₀) ^ 2 * cI ^ 2) := by positivity
    calc c ≤ c ^ 2 * ((1 + b₀) ^ 2 * cI ^ 2) := h2.trans h3
      _ ≤ 9 * (c ^ 2 * ((1 + b₀) ^ 2 * cI ^ 2)) := by linarith only [h4]
      _ = P := by rw [hP]; ring
  set B := P + (2 * c + 2 * cI) with hB
  refine ⟨B, by linarith only [hB, hP0, hc, hcI0], ?_⟩
  intro n U κ κ' κ₁ h A D T H H' O z hC y a
  have hU := hC.fieldA.one_le_U
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hz2 := Interp.self_mem_latticeBox 2 z
  have hh : 1 ≤ h := (hC.fieldA.one_le_H z).trans (hC.weight z hz2)
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hnA : ∀ z, IsNetwork (A z) := fun z => (hC.fieldA.regular z).isNetwork
  have hnD : ∀ z, IsNetwork (D z) := fun z => (hC.fieldD.regular z).isNetwork
  set SA := ∑ z' ∈ latticeBox 2 z, cellE A z' y with hSA
  set SD := ∑ z' ∈ latticeBox 2 z, cellE D z' a with hSD
  have hSA0 : 0 ≤ SA := sum_cellE_nonneg hnA _ y
  have hSD0 : 0 ≤ SD := sum_cellE_nonneg hnD _ a
  have hyA : cellE A z y ≤ SA := cellE_le_sum hnA 2 z y
  have haD : cellE D z a ≤ SD := cellE_le_sum hnD 2 z a
  set q := √(√U) with hq
  set r := √U with hr
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 hU
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 hr1
  have hqr : q ^ 2 = r := Real.sq_sqrt hr0
  have hqU : q = U ^ (1 / 4 : ℝ) := sqrt_sqrt_eq hU0
  have hsplit : √(SA * SD) = √SA * √SD := Real.sqrt_mul hSA0 _
  have hhB : ∀ e : ℝ, e ≤ 2 * c + 2 * cI → h ^ e ≤ h ^ B := fun e he =>
    Real.rpow_le_rpow_of_exponent_le hh (by linarith only [he, hB, hP0])
  have hBP : P ≤ B := by linarith only [hB, hc0, hcI0]
  have hB0 : 0 ≤ B := hP0.trans hBP
  have hcB : c ≤ B * h ^ B := by
    have h1 : 1 ≤ h ^ B := Real.one_le_rpow hh hB0
    exact (hcP.trans hBP).trans (le_mul_of_one_le_right hB0 h1)
  rw [← hqU]
  by_cases hzO : z ∈ latticeNbhd 1 O
  · -- the cutoff is not zero
    have hcase : (∀ x, cutChi (n := n) O z x = 1) ∨
        IsCloseMap q r c (A z) (D z) := by
      rcases hC.cases with h1 | h1 | h1
      · exact Or.inl fun x => Interp.cellCutoff_eq_one (Transfer.add_point_mem z x) h1
      · exact Or.inr h1
      · exact absurd hzO h1.1
    set N := c * h ^ c with hN
    have hcN : c ≤ N := le_mul_of_one_le_right hc0 (Real.one_le_rpow hh hc0)
    have hNz : ∀ H : (Fin d → ℤ) → ℝ, 1 ≤ H z → H z ≤ h → c * H z ^ c ≤ N := fun H h1 h2 =>
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans h1) h2 hc0) hc0
    have rA := hC.fieldA.regular z
    have rT := hC.fieldT.regular z
    have hTz : T z = r • D z := hC.eq hzO z hz2
    have hpair : IsCutPair r N (A z) (D z) :=
      { netA := hnA z
        irrA := rA.isIrreducible
        voltA := fun ℓ b hb hℓ => (rA.bounds.voltage ℓ b hb hℓ).trans
          (mul_le_mul_of_nonneg_right (hNz H (hC.fieldA.one_le_H z) (hC.weight z hz2))
            (sq_nonneg _))
        netD := hnD z
        irrD := (hC.fieldD.regular z).isIrreducible
        boundsD := hTz ▸ hasCellBounds_mono zero_le_one rT.isNetwork rT.bounds hcN
          (hNz H' (hC.fieldT.one_le_H z) (hC.weight' z hz2)) }
    have hclose : (∀ x, cutChi (n := n) O z x = 1) ∨
        IsCloseMap q r N (A z) (D z) := by
      refine hcase.imp id fun h1 => ⟨fun w => (h1.energy_le w).trans ?_,
        fun w w' => (h1.pairing_le w w').trans ?_⟩
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcN hr0)
          ((hnA z).energy_nonneg w)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcN
          (zero_le_one.trans hq1)) (Real.sqrt_nonneg _)
    set K := cI * h ^ cI with hK
    have hs : IsCellScale q r N b₀ K (√SA) (√SD) :=
      ⟨hq1, hqr, hc.trans hcN, hb0,
        one_le_mul_of_one_le_of_one_le hcI (Real.one_le_rpow hh hcI0),
        Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩
    have ny := isNearConst_of_interp (hI n U κ A H hC.fieldA y z h hC.weight)
    have na := isNearConst_of_interp (hI n 1 κ₁ T H' hC.fieldT a z h hC.weight')
    have eT : ∑ z' ∈ latticeBox 2 z, cellE T z' a = r * SD := by
      rw [hSD, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z' hz' => ?_
      rw [cellE, cellE, hC.eq hzO z' hz', energy_smul]
    rw [← hSA, Real.sqrt_mul hU0, ← hr] at ny
    rw [eT, one_mul, Real.sqrt_mul hr0, ← hq] at na
    have hu : energy (A z) (cellVolt y z) ≤ √SA ^ 2 := by rw [Real.sq_sqrt hSA0]; exact hyA
    have hv : energy (D z) (cellVolt a z) ≤ √SD ^ 2 := by rw [Real.sq_sqrt hSD0]; exact haD
    have hχ := isCellCutoff_cutChi (n := n) O z
    have k1 := abs_cutCell_le hs hpair hχ hu hv ny na hclose
    have k2 := energy_cutCell_le hs hpair hχ hu ny hclose
    constructor
    · rw [transferCell, cellVolt_transfer_eq, cellVolt_transfer_eq, hsplit, mul_assoc]
      refine k1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have e : 9 * N ^ 2 * (1 + b₀) * K = 9 * c ^ 2 * (1 + b₀) * cI * h ^ (2 * c + cI) := by
        rw [Real.rpow_add hh0, two_mul, Real.rpow_add hh0, hN, hK]; ring
      rw [e]
      refine mul_le_mul (le_trans ?_ hBP) (hhB _ (by linarith only [hcI0])) (by positivity) hB0
      rw [hP]
      gcongr
      · exact le_self_pow₀ hb1 two_ne_zero
      · exact le_self_pow₀ hcI two_ne_zero
    · rw [cellE, cellVolt_transfer_eq, mul_assoc]
      rw [Real.sq_sqrt hSA0] at k2
      refine k2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have e : 8 * N ^ 2 * (1 + b₀) ^ 2 * K ^ 2 =
          8 * c ^ 2 * (1 + b₀) ^ 2 * cI ^ 2 * h ^ (2 * c + 2 * cI) := by
        rw [Real.rpow_add hh0, two_mul, two_mul, Real.rpow_add hh0, Real.rpow_add hh0, hN, hK]
        ring
      rw [e]
      refine mul_le_mul (le_trans ?_ hBP) (hhB _ le_rfl) (by positivity) hB0
      rw [hP]
      gcongr
      norm_num
  · -- the transfer is the identity on the cell
    have hE1 : ∀ w : ℝ, 0 ≤ w → c * w ≤ B * h ^ B * w := fun w hw =>
      mul_le_mul_of_nonneg_right hcB hw
    have hclose : IsCloseMap q r c (A z) (D z) ∨ D z = A z := by
      rcases hC.cases with h1 | h1 | h1
      · exact absurd ⟨z, h1, fun i => by simp⟩ hzO
      · exact Or.inl h1
      · exact Or.inr h1.2
    rw [transferCell, cellE, cellVolt_transfer_far hzO, cellVolt_transfer_far hzO]
    rcases hclose with h1 | h1
    · constructor
      · have e : (D z *ᵥ cellVolt y z) ⬝ᵥ cellVolt a z - (A z *ᵥ cellVolt y z) ⬝ᵥ cellVolt a z =
            pairing (D z - A z) (cellVolt a z) (cellVolt y z) := by
          rw [pairing_eq_dotProduct, sub_mulVec, dotProduct_sub, dotProduct_comm (cellVolt a z),
            dotProduct_comm (cellVolt a z)]
        rw [e, mul_assoc]
        refine (h1.pairing_le _ _).trans ?_
        rw [mul_assoc]
        refine le_trans ?_ (hE1 _ (by positivity))
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (mul_le_mul hyA haD ((hnD z).energy_nonneg _) hSA0)) (zero_le_one.trans hq1)) hc0
      · refine (h1.energy_le _).trans ?_
        rw [mul_assoc, mul_assoc]
        refine le_trans ?_ (hE1 _ (by positivity))
        gcongr
        exact hyA
    · constructor
      · rw [h1, sub_self, abs_zero]
        positivity
      · rw [h1, mul_assoc]
        refine le_trans ?_ (hE1 _ (by positivity))
        refine hyA.trans ((le_mul_of_one_le_left hSA0 hr1).trans ?_)
        exact le_mul_of_one_le_left (by positivity) hc

end HDHC.ExtG
