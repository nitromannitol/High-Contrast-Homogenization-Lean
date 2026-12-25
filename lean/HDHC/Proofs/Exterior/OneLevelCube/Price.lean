module

public import HDHC.Defs.Cube.Basic
public import HDHC.Defs.ThreeStart.Basic
public import HDHC.Defs.ThreeStart.Fields
public import HDHC.Proofs.Cube.PriceForm
public import HDHC.Proofs.Compact.RadiusCovering.Cost
public import HDHC.Proofs.Compact.LocalMeasurement.Cells
public import HDHC.Proofs.Exterior.Costs
public import HDHC.Statements.Walk.CubeIdentity

/-!
# From a trial to the price of the cube, for `OneLevelCube.Stmt`

The price of the minimizing pair of a walk environment on one cell is at most four times the two
energies, and an admissible pair that differs from it by a pair of price `B` gives the price of the
cube.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.X4

open CubeQ1

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- `Q_U(v_1 + v_2, √U (A v_1 - Aᵀ v_2)) ≤ 4 (E(v_1) + E(v_2))`. -/
theorem unitPrice_pair_le {A : CellMap d n} (hA : IsNetwork A) (hI : IsIrreducible A) {U : ℝ}
    (hU : 0 < U) (c₁ c₂ : Terminal d n → ℝ) :
    unitPrice U A (c₁ + c₂) (√U • (A *ᵥ c₁ - Aᵀ *ᵥ c₂)) ≤
      4 * (energy A c₁ + energy A c₂) := by
  have hsU : √U ≠ 0 := (Real.sqrt_pos.2 hU).ne'
  have hAT : IsNetwork Aᵀ := hA.transpose
  set f : Fin 2 → Terminal d n → ℝ := ![c₁, c₂] with hf
  set k : Fin 2 → Terminal d n → ℝ := ![A *ᵥ c₁, -(Aᵀ *ᵥ c₂)] with hk
  have hz : ∀ i, IsZeroTotal (k i) := by
    intro i
    fin_cases i
    · exact K11.isZeroTotal_mulVec hA c₁
    · have h := K11.isZeroTotal_mulVec hAT c₂
      unfold IsZeroTotal at h ⊢
      simp only [hk, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.neg_apply,
        Finset.sum_neg_distrib, h, neg_zero]
  have h := CompactK2.price_sum_le hA hI Finset.univ f k hz
  simp only [Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin, hf, hk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  have e : (√U)⁻¹ • (√U • (A *ᵥ c₁ - Aᵀ *ᵥ c₂)) = A *ᵥ c₁ + -(Aᵀ *ᵥ c₂) := by
    rw [inv_smul_smul₀ hsU, sub_eq_add_neg]
  have h1 : price A c₁ (A *ᵥ c₁) = 2 * energy A c₁ := K11.price_self hA c₁
  have h2 : price A c₂ (-(Aᵀ *ᵥ c₂)) = 2 * energy A c₂ := by
    rw [← PriceN2.price_transpose, K11.price_self hAT c₂, energy_transpose]
  rw [unitPrice, e]
  refine h.trans (le_of_eq ?_)
  rw [h1, h2]
  push_cast
  ring

theorem unitPrice_eq_physMap (A : CellMap d n) {U : ℝ} (hU : 0 < U) (f h : Terminal d n → ℝ) :
    price (physMap U A) f h = √U * unitPrice U A f h := by
  have hsU : √U ≠ 0 := (Real.sqrt_pos.2 hU).ne'
  have h1 := PriceN2.price_smul A f ((√U)⁻¹ • h) (Real.sqrt_nonneg U)
  rw [smul_inv_smul₀ hsU] at h1
  exact h1

theorem unitPrice_nonneg' {A : CellMap d n} (hA : IsNetwork A) (hI : IsIrreducible A) (U : ℝ)
    (f : Terminal d n → ℝ) {h : Terminal d n → ℝ} (hh : IsZeroTotal h) :
    0 ≤ unitPrice U A f h :=
  price_nonneg_cell ⟨hA, hI⟩ _ (PriceN2.isZeroTotal_smul hh _)

/-- (2.5) from a trial, for a walk environment. -/
theorem cubePrice_le_of_price [StandardBorelSpace S] (hid : CubeIdentity.Stmt) (hd : 1 ≤ d)
    {s : WalkConst} {K U c₀ : ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U) {E : WalkEnv d n S}
    (hE : E.IsEnvironment s K U) (hsol : E.HasSolutions K U c₀) {T Km : Mat d}
    (hM : E.IsMeanMatrix U T Km) {b : BlockVec d} {u₁ u₂ : Sample d S → Contact d n → ℝ}
    (hu : E.IsMinPair U T Km b u₁ u₂) (hG : 0 ≤ meanForm T Km b.1 b.2) {z₀ : Fin d → ℤ}
    {L : ℕ} (hL : 1 ≤ L) {f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ}
    (hf : ∀ z a, Measurable fun x => f x z a) (hh : ∀ z a, Measurable fun x => h x z a)
    (hadm : ∀ᵐ x ∂E.law, IsAdmissiblePair (cubeCells z₀ L) b (f x) (h x))
    (hPX : ∫⁻ x, ∑ z ∈ cubeCells z₀ L, ENNReal.ofReal (unitPrice U (E.field x z)
      (cellVolt (u₁ x + u₂ x) z)
      (E.physCurrent U u₁ x z - E.transpose.physCurrent U u₂ x z)) ∂E.law < ⊤)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∃ g : Sample d S → ℝ≥0∞, Measurable g ∧ ∫⁻ x, g x ∂E.law ≤ ENNReal.ofReal B ∧
      ∀ᵐ x ∂E.law, ∑ z ∈ cubeCells z₀ L, ENNReal.ofReal (unitPrice U (E.field x z)
        (f x z - cellVolt (u₁ x + u₂ x) z)
        (h x z - (E.physCurrent U u₁ x z - E.transpose.physCurrent U u₂ x z))) ≤ g x) :
    ∫⁻ x, ENNReal.ofReal
        (cubePrice (fun z => physMap U (E.field x z)) (cubeCells z₀ L) b) ∂E.law ≤
      ENNReal.ofReal (meanForm T Km b.1 b.2 + ((L : ℝ) ^ d)⁻¹ * (√U * B)) := by
  have hU0 : 0 < U := by linarith
  have hsq : 0 < √U := Real.sqrt_pos.2 hU0
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  have hnet : ∀ᵐ x ∂E.law, ∀ z, IsNetwork (E.field x z) ∧ IsIrreducible (E.field x z) :=
    hE.isNetworkField.mono fun x hx z =>
      ⟨(hx.regular z).isNetwork, (hx.regular z).isIrreducible⟩
  have hHz : ∀ᵐ x ∂E.law, ∀ z, IsZeroTotal
      (E.physCurrent U u₁ x z - E.transpose.physCurrent U u₂ x z) := by
    filter_upwards [hnet] with x hx z
    exact PriceN2.isZeroTotal_sub
      (PriceN2.isZeroTotal_smul (K11.isZeroTotal_mulVec (hx z).1 _) _)
      (PriceN2.isZeroTotal_smul (K11.isZeroTotal_mulVec (hx z).1.transpose _) _)
  obtain ⟨g, hg, hgB, hgx⟩ := hB
  set PX : Sample d S → ℝ≥0∞ := fun x => ∑ z ∈ cubeCells z₀ L, ENNReal.ofReal
    (unitPrice U (E.field x z) (cellVolt (u₁ x + u₂ x) z)
      (E.physCurrent U u₁ x z - E.transpose.physCurrent U u₂ x z)) with hPXdef
  -- the trial has finite price
  have hfin : ∫⁻ x, ∑ z ∈ cubeCells z₀ L, ENNReal.ofReal
      (unitPrice U (E.field x z) (f x z) (h x z)) ∂E.law < ⊤ := by
    refine lt_of_le_of_lt (b := ∫⁻ x, 2 * PX x + 2 * g x ∂E.law) (lintegral_mono_ae ?_) ?_
    · filter_upwards [hgx, hnet, hHz, hadm] with x hgx hnet hcf hadm
      refine le_trans ?_ (add_le_add le_rfl (mul_le_mul' le_rfl hgx))
      rw [hPXdef]
      simp only
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z hz => ?_
      have hh0 := hadm.zeroTotal z hz
      have h1 := hcf z
      have h2 := PriceN2.isZeroTotal_sub hh0 h1
      have hN := (hnet z).1
      have hI := (hnet z).2
      have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      rw [e2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add
          (mul_nonneg zero_le_two (unitPrice_nonneg' hN hI U _ h1))
          (mul_nonneg zero_le_two (unitPrice_nonneg' hN hI U _ h2))]
      refine ENNReal.ofReal_le_ofReal ?_
      set X₁ := cellVolt (u₁ x + u₂ x) z
      set X₂ := E.physCurrent U u₁ x z - E.transpose.physCurrent U u₂ x z
      have key : price (E.field x z) (f x z) ((√U)⁻¹ • h x z) ≤
          2 * price (E.field x z) X₁ ((√U)⁻¹ • X₂) +
          2 * price (E.field x z) (f x z - X₁) ((√U)⁻¹ • (h x z - X₂)) := by
        have k0 := PriceN2.isZeroTotal_smul hh0 (√U)⁻¹
        have k1 := PriceN2.isZeroTotal_smul h1 (√U)⁻¹
        have k2 := PriceN2.isZeroTotal_smul h2 (√U)⁻¹
        rw [price_eq_priceForm hN hI _ k0, price_eq_priceForm hN hI _ k1,
          price_eq_priceForm hN hI _ k2]
        set B' := priceForm (E.field x z)
        set y₁ := (X₁, (√U)⁻¹ • X₂) with hy₁
        set y₂ := (f x z - X₁, (√U)⁻¹ • (h x z - X₂)) with hy₂
        have e : (f x z, (√U)⁻¹ • h x z) = y₁ + y₂ := by
          rw [hy₁, hy₂, Prod.mk_add_mk, add_sub_cancel, ← smul_add, add_sub_cancel]
        have h3 : 0 ≤ B' (y₁ - y₂) (y₁ - y₂) := by
          refine priceForm_self_nonneg hN hI _ ?_
          exact PriceN2.isZeroTotal_sub k1 k2
        rw [e]
        simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h3 ⊢
        linarith
      exact key
    · have hgtop : ∫⁻ x, g x ∂E.law < ⊤ := hgB.trans_lt ENNReal.ofReal_lt_top
      rw [lintegral_add_right _ (hg.const_mul _), lintegral_const_mul' _ _ (by simp),
        lintegral_const_mul' _ _ (by simp)]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hPX,
        ENNReal.mul_lt_top (by simp) hgtop⟩
  have hI := hid d s c₀ hd n S E K U hK hU hE hsol T Km hM b.1 b.2 u₁ u₂ hu.forward hu.adjoint
    z₀ L f h hL hf hh hadm hfin
  have hbound : ∫⁻ x, ∑ z ∈ cubeCells z₀ L, ENNReal.ofReal
      (unitPrice U (E.field x z) (f x z) (h x z)) ∂E.law ≤
        ENNReal.ofReal ((L : ℝ) ^ d * (meanForm T Km b.1 b.2 / √U) + B) := by
    refine (le_of_eq hI).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg hLd.le (div_nonneg hG hsq.le)) hB0]
    refine add_le_add le_rfl (le_trans (lintegral_mono_ae ?_) hgB)
    filter_upwards [hgx] with x hx
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) hx
    rfl
  -- the price of the cube
  have hle : ∀ᵐ x ∂E.law, ENNReal.ofReal
      (cubePrice (fun z => physMap U (E.field x z)) (cubeCells z₀ L) b) ≤
        ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * √U) * ∑ z ∈ cubeCells z₀ L, ENNReal.ofReal
          (unitPrice U (E.field x z) (f x z) (h x z)) := by
    filter_upwards [hnet, hadm] with x hx hadm
    have h0 : ∀ z ∈ cubeCells z₀ L, 0 ≤ unitPrice U (E.field x z) (f x z) (h x z) :=
      fun z hz => unitPrice_nonneg' (hx z).1 (hx z).2 U _ (hadm.zeroTotal z hz)
    rw [← ENNReal.ofReal_sum_of_nonneg h0, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmem : (((cubeCells z₀ L).card : ℝ)⁻¹ * ∑ z ∈ cubeCells z₀ L,
        price (physMap U (E.field x z)) (f x z) (h x z)) ∈
          admissiblePrices (fun z => physMap U (E.field x z)) (cubeCells z₀ L) b :=
      ⟨f x, h x, hadm, rfl⟩
    refine (csInf_le ⟨0, ?_⟩ hmem).trans (le_of_eq ?_)
    · rintro r ⟨f', h', hadm', rfl⟩
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z hz => ?_)
      rw [unitPrice_eq_physMap _ hU0]
      exact mul_nonneg hsq.le
        (unitPrice_nonneg' (hx z).1 (hx z).2 U _ (hadm'.zeroTotal z hz))
    · rw [cubeCells_card, mul_assoc, Finset.mul_sum (s := cubeCells z₀ L) (a := √U)]
      push_cast
      congr 1
      exact Finset.sum_congr rfl fun z _ => unitPrice_eq_physMap _ hU0 _ _
  refine (lintegral_mono_ae hle).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl hbound).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end HDHC.X4
