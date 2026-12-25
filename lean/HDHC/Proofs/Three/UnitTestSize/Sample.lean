module

public import HDHC.Proofs.Three.UnitTestSize.Cost
public import HDHC.Proofs.Three.UnitTestSize.Load
public import HDHC.Proofs.Three.UnitTestSize.Sums

/-!
# The size of a unit test in one sample

Helpers for `UnitTestSize.Stmt`: the load of the test for an orientation and the bound of the
observation in a good sample.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H7

open W8 CompactK10

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- The sign of the current in an orientation. -/
def sideSign : Bool → ℝ
  | false => 1
  | true => -1

/-- The load of a test for an orientation. -/
def sideLoad (side : Bool) (b : BlockVec d) : BlockVec d := (b.1, sideSign side • b.2)

omit [MeasurableSpace S] in
/-- The form of the multiples of the load of a test. -/
theorem form_sideLoad_le (F : Level d n S) (side : Bool) (b : BlockVec d)
    (h : F.sideForm side b ≤ 1) (u : ℝ) : F.form (u • sideLoad side b) ≤ u ^ 2 := by
  have hform : F.form (sideLoad side b) ≤ 1 := by
    cases side
    · simpa [Level.sideForm, sideLoad, sideSign] using h
    · simpa [Level.sideForm, sideLoad, sideSign] using h
  have h1 : F.form (u • sideLoad side b) = u ^ 2 * F.form (sideLoad side b) := by
    unfold Level.form meanForm
    have e1 : (u • sideLoad side b).2 - F.Km *ᵥ (u • sideLoad side b).1 =
        u • ((sideLoad side b).2 - F.Km *ᵥ (sideLoad side b).1) := by
      rw [Prod.smul_fst, Prod.smul_snd, mulVec_smul, smul_sub]
    rw [e1, Prod.smul_fst, mulVec_smul, mulVec_smul]
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rw [h1]
  exact mul_le_of_le_one_right (sq_nonneg u) hform

/-- A cell where the kernel does not vanish has its centre in `x₀ + L B(0,1)`. -/
theorem kernel_eq_zero {χ : Vec d → ℝ} {h : ℕ} (hχ : IsKernel h χ) {L : Mat d} (hL : L.det ≠ 0)
    {x₀ : Vec d} {z : Fin d → ℤ} (hz : z ∉ cellsIn x₀ L) :
    χ (L⁻¹ *ᵥ (x₀ - intVec z)) = 0 := by
  by_contra h0
  refine hz (mem_cellsIn.2 ?_)
  set u := L⁻¹ *ᵥ (x₀ - intVec z) with hu
  have h1 : u ∈ tsupport χ := subset_tsupport _ h0
  obtain ⟨w, hw, hwu⟩ := hχ.support h1
  rw [zero_add, one_mulVec] at hwu
  refine ⟨-u, ?_, ?_⟩
  · have : vecNormSq (-u) = vecNormSq w := by
      rw [hwu]
      simp [vecNormSq, vecDot]
    rw [this]
    exact hw
  · rw [mulVec_neg, hu, mulVec_mulVec, mul_nonsing_inv _ hL.isUnit, one_mulVec]
    abel

omit [MeasurableSpace S] in
/-- A unit test is supported in the cells of its ellipsoid. -/
theorem unitTest_supportedIn (F : Level d n S) {χ : Vec d → ℝ} {h : ℕ} (hχ : IsKernel h χ)
    {r : ℝ} (hL : (r • F.A).det ≠ 0) (x₀ : Vec d) (b : BlockVec d) :
    (F.unitTest r χ x₀ b).SupportedIn (cellsIn x₀ (r • F.A) : Set (Fin d → ℤ)) := by
  intro z hz
  have h0 : (r ^ d * F.A.det)⁻¹ * χ ((r • F.A)⁻¹ *ᵥ (x₀ - intVec z)) = 0 := by
    rw [kernel_eq_zero hχ hL (by simpa using hz), mul_zero]
  constructor
  · change ((r ^ d * F.A.det)⁻¹ * χ ((r • F.A)⁻¹ *ᵥ (x₀ - intVec z))) • b.1 = 0
    rw [h0, zero_smul]
  · change ((r ^ d * F.A.det)⁻¹ * χ ((r • F.A)⁻¹ *ᵥ (x₀ - intVec z))) • b.2 = 0
    rw [h0, zero_smul]

/-- The energy of the adjoint solution of a unit test in a good sample, by the loads corrected at
the level of the sample. -/
theorem energy_sample_le [StandardBorelSpace S] (hd : 1 ≤ d) {V : CellEnv d S} {F : Level d n S}
    {m : Sample d S → Contact d n → ℝ} {κ₀ t r Γ : ℝ} {side : Bool}
    {χ : Vec d → ℝ} {k h : ℕ} {s : WalkConst} (hχ : IsKernel k χ) (ht : 1 ≤ t)
    (hL : 0 < (r • F.A).det) {x : Sample d S}
    (hx : GoodSample (F.sideEnv V m κ₀ side) s F.U x)
    {Y : LoadFamily d n S} {Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞} (x₀ : Vec d)
    (b : BlockVec d)
    (hbound : (massCost V F (m x) t 0 x (unitLoad χ (r • F.A) x₀ (sideLoad side b))
          (Y.sumVolt (unitLoad χ (r • F.A) x₀ (sideLoad side b)) x)
          (Y.sumCurrent (unitLoad χ (r • F.A) x₀ (sideLoad side b)) x)) ≤
        ∑' j, Z j x * patchIntegral F.form (r • F.A) h
          (unitLoad χ (r • F.A) x₀ (sideLoad side b)) j)
    (hcor : ∀ j, IsCorrection (patchCells (r • F.A) Γ j)
      (Y.volt j (unitLoad χ (r • F.A) x₀ (sideLoad side b)) x)
      (Y.current j (unitLoad χ (r • F.A) x₀ (sideLoad side b)) x))
    (hzero : ∀ j, Disjoint (patch (r • F.A) j)
        (tsupport (unitLoad χ (r • F.A) x₀ (sideLoad side b))) →
      Y.volt j (unitLoad χ (r • F.A) x₀ (sideLoad side b)) x = 0 ∧
        Y.current j (unitLoad χ (r • F.A) x₀ (sideLoad side b)) x = 0) :
    energyTerm (F.sideEnv V m κ₀ side) F.U t
        (fun z => ((r ^ d * F.A.det)⁻¹ * χ ((r • F.A)⁻¹ *ᵥ (x₀ - intVec z))) • b.1)
        (fun z => ((r ^ d * F.A.det)⁻¹ * χ ((r • F.A)⁻¹ *ᵥ (x₀ - intVec z))) • b.2) x ≤
      6 * ∑' j, patchIntegral F.form (r • F.A) h
          (unitLoad χ (r • F.A) x₀ (sideLoad side b)) j * Z j x := by
  set W := F.sideEnv V m κ₀ side with hW
  set L : Mat d := r • F.A with hLd
  set b' := unitLoad χ L x₀ (sideLoad side b) with hb'
  have hdetL : L.det ≠ 0 := hL.ne'
  have hdet : L.det = r ^ d * F.A.det := by rw [hLd, det_smul, Fintype.card_fin]
  set ψ : (Fin d → ℤ) → ℝ := fun z =>
    (r ^ d * F.A.det)⁻¹ * χ (L⁻¹ *ᵥ (x₀ - intVec z)) with hψ
  set av : (Fin d → ℤ) → Vec d := fun z => ψ z • b.1 with hav
  set cv : (Fin d → ℤ) → Vec d := fun z => ψ z • b.2 with hcv
  have hac : ∀ z ∉ cellsIn x₀ L, av z = 0 ∧ cv z = 0 := fun z hz =>
    unitTest_supportedIn F hχ hdetL x₀ b z (by simpa using hz)
  have hb'z : ∀ z, b' (intVec z) = (av z, sideSign side • cv z) := by
    intro z
    have h1 : testFun χ L x₀ (intVec z) = ψ z := by
      rw [testFun, hdet]
    rw [hb', unitLoad, h1, sideLoad, Prod.smul_mk, hav, hcv]
    exact Prod.ext rfl (smul_comm _ _ _)
  have hload : IsLoadField k b' := isLoadField_unitLoad hχ hdetL x₀ _ _
  obtain ⟨Zc, hZc⟩ := exists_sum_correction (Y := Y) (x := x) hd (L := L) hdetL.isUnit
    hload.hasCompactSupport hcor hzero
  have hσ : sideSign side = 1 ∨ sideSign side = -1 := by
    cases side
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hprice : ∀ z (v u : Terminal d n → ℝ),
      unitPrice F.U (W.field x z) v u =
        unitPrice F.U (F.field x z) v (sideSign side • u) := by
    intro z v u
    rw [hW]
    cases side
    · change unitPrice F.U (F.field x z) v u = unitPrice F.U (F.field x z) v ((1 : ℝ) • u)
      rw [one_smul]
    · change unitPrice F.U (F.field x z)ᵀ v u = unitPrice F.U (F.field x z) v ((-1 : ℝ) • u)
      rw [unitPrice, unitPrice, price_transpose, neg_one_smul, smul_neg]
  have hmass : W.mass = m := by rw [hW]; cases side <;> rfl
  have h2 := energyTerm_le (E := W) (s := s) (U := F.U) (t := t) hd ht hac hx V F hσ
    hprice hb'z hZc
  refine h2.trans (mul_le_mul' le_rfl ?_)
  rw [hmass]
  refine hbound.trans (le_of_eq (tsum_congr fun j => ?_))
  exact mul_comm _ _

/-- `|F|²` in a good sample, by the loads corrected at the level of the sample and the sums over
the starts. -/
theorem sample_le [StandardBorelSpace S] (hd : 1 ≤ d) {V : CellEnv d S} {F : Level d n S}
    {m : Sample d S → Contact d n → ℝ} {κ₀ t r rt τ R cR Γ : ℝ} {side : Bool}
    {χ : Vec d → ℝ} {k h : ℕ} {s : WalkConst} (hχ : IsKernel k χ) (ht : 1 ≤ t)
    (hframe : Frame F.A r rt) (hτ : 1 ≤ τ) (hR : 2 ≤ R) (hop : 2 * opNorm (r • F.A) ≤ R)
    (hcR : 0 ≤ cR) {x : Sample d S}
    (hx : GoodSample (F.sideEnv V m κ₀ side) s F.U x)
    (hadm : ((F.sideEnv V m κ₀ side).transpose.walk t x).IsAdmissible)
    {Y : LoadFamily d n S} {Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞} (x₀ p : Vec d)
    (b : BlockVec d)
    (hbound : (massCost V F (m x) t 0 x (unitLoad χ (r • F.A) x₀ (sideLoad side b))
          (Y.sumVolt (unitLoad χ (r • F.A) x₀ (sideLoad side b)) x)
          (Y.sumCurrent (unitLoad χ (r • F.A) x₀ (sideLoad side b)) x)) ≤
        ∑' j, Z j x * patchIntegral F.form (r • F.A) h
          (unitLoad χ (r • F.A) x₀ (sideLoad side b)) j)
    (hcor : ∀ j, IsCorrection (patchCells (r • F.A) Γ j)
      (Y.volt j (unitLoad χ (r • F.A) x₀ (sideLoad side b)) x)
      (Y.current j (unitLoad χ (r • F.A) x₀ (sideLoad side b)) x))
    (hzero : ∀ j, Disjoint (patch (r • F.A) j)
        (tsupport (unitLoad χ (r • F.A) x₀ (sideLoad side b))) →
      Y.volt j (unitLoad χ (r • F.A) x₀ (sideLoad side b)) x = 0 ∧
        Y.current j (unitLoad χ (r • F.A) x₀ (sideLoad side b)) x = 0)
    {z₀ : Fin d → ℤ} (hz₀ : ∀ i, |(z₀ i : ℝ) - x₀ i| ≤ R / 2)
    (hrange : ∀ y, ((F.sideEnv V m κ₀ side).transpose.walk t x).lexpect y (fun l =>
      ENNReal.ofReal (rangeSize y l ^ (2 * d + 4))) ≤ ENNReal.ofReal (cR * t ^ (2 * d + 4))) :
    ‖(F.sideEnv V m κ₀ side).observe F.U p t (F.unitTest r χ x₀ b) x‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * t⁻¹) *
        ((6 * ∑' j, patchIntegral F.form (r • F.A) h
              (unitLoad χ (r • F.A) x₀ (sideLoad side b)) j * Z j x) *
          (ENNReal.ofReal (9 * τ ^ 2 * rt ^ 2 * vecNormSq (F.A *ᵥ p)) *
              ∑ w ∈ cellsIn x₀ ((4 * τ * rt) • F.A),
                ENNReal.ofReal (faceSum w ((F.sideEnv V m κ₀ side).mass x)) +
            ENNReal.ofReal (vecNormSq p * ((d : ℝ) * R ^ 2)) *
              exitSum (F.sideEnv V m κ₀ side) t ((τ * rt) • F.A)
                (Finset.Icc (cellBoxLo x₀ R) (cellBoxHi x₀ R)) x +
            ENNReal.ofReal (vecNormSq p * (d : ℝ) * 2 ^ (2 * d + 4) * cR * t ^ (2 * d + 4) *
                (R ^ 2)⁻¹ * 3 ^ (2 * d)) *
              farSum (F.sideEnv V m κ₀ side) z₀ x)) := by
  set W := F.sideEnv V m κ₀ side with hW
  set L : Mat d := r • F.A with hL
  have hdetL : L.det ≠ 0 := hframe.det_pos.ne'
  have hU0 : 0 ≤ F.U := zero_le_one.trans hx.field.one_le_U
  set ψ : (Fin d → ℤ) → ℝ := fun z =>
    (r ^ d * F.A.det)⁻¹ * χ (L⁻¹ *ᵥ (x₀ - intVec z)) with hψ
  set av : (Fin d → ℤ) → Vec d := fun z => ψ z • b.1 with hav
  set cv : (Fin d → ℤ) → Vec d := fun z => ψ z • b.2 with hcv
  have htest : F.unitTest r χ x₀ b = .flux av cv := rfl
  have hac : ∀ z ∉ cellsIn x₀ L, av z = 0 ∧ cv z = 0 := fun z hz =>
    unitTest_supportedIn F hχ hdetL x₀ b z (by simpa using hz)
  have h1 := sq_observe_le (E := W) (s := s) (U := F.U) (t := t) hd hU0 ht hac hx p x₀
  have h3 := energy_sample_le hd hχ ht hframe.det_pos hx x₀ b hbound hcor hzero
  have h4 := massTerm_le (E := W) (t := t) hd hframe hτ hR hop hcR (zero_le_one.trans ht)
    hx.mass_nonneg hadm p x₀ hz₀ hrange
  rw [htest]
  exact h1.trans (mul_le_mul' le_rfl (mul_le_mul' h3 h4))

end HDHC.H7
