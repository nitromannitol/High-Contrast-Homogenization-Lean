module

public import HDHC.Proofs.Compact.LowerLevelLoads.Price

/-!
# The cost at the upper level against the cost at the lower level, for one sample

Helper of `LowerLevelLoads.Stmt` (node C3a): the price at the level `F` is compared with the price
at the level `W` of the corrections, and the mass term with (5.7), which is applied on the box
around each cell.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal

namespace HDHC.LoadK6

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

/-- The form of the cost `massCost`: the weight `|H|^a` times the price at the level `F` with the
mass term `t⁻¹ Σ m y²` over the faces of the cell. -/
noncomputable def massQ (V : CellEnv d S) (F : Level d n S) (m : Contact d n → ℝ) (t a : ℝ)
    (x : Sample d S) (z : Fin d → ℤ) : QuadraticForm ℝ (PairSpace d n) :=
  (|V.weight (x z)| ^ a) • priceQ F.U (F.field x z) fun c =>
    if c.positive then t⁻¹ * max (m (glue z c)) 0 else 0

omit [MeasurableSpace S] in
private theorem mass_nonneg {m : Contact d n → ℝ} {t : ℝ} (ht : 0 < t) (z : Fin d → ℤ)
    (c : Terminal d n) : 0 ≤ (if c.positive then t⁻¹ * max (m (glue z c)) 0 else 0 : ℝ) := by
  split
  · exact mul_nonneg (inv_nonneg.2 ht.le) (le_max_right _ _)
  · exact le_rfl

theorem massQ_nonneg (V : CellEnv d S) (F : Level d n S) (m : Contact d n → ℝ) {t : ℝ}
    (ht : 0 < t) (a : ℝ) (x : Sample d S) (z : Fin d → ℤ) {X : PairSpace d n}
    (hX : X ∈ zeroPairs d n) : 0 ≤ massQ V F m t a x z X :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (priceQ_nonneg (fun c => mass_nonneg ht z c) hX)

/-- The value of `massQ` on the data and a correction. -/
theorem massQ_cellPair (V : CellEnv d S) (F : Level d n S) {m : Contact d n → ℝ}
    (hm : ∀ y', 0 ≤ m y') (t a : ℝ) {x : Sample d S} (hF : ∀ z, IsGoodCell (F.field x z))
    (b : Vec d → BlockVec d) (y : Contact d n → ℝ) (j : (Fin d → ℤ) → Terminal d n → ℝ)
    (hj : ∀ z, IsZeroTotal (j z)) (z : Fin d → ℤ) :
    massQ V F m t a x z (cellPair b y j z) = |V.weight (x z)| ^ a *
      (unitPrice F.U (F.field x z) (cellFlatVolt (b (intVec z)).1 + cellVolt y z)
          (flatCurrent (b (intVec z)).2 + j z) +
        t⁻¹ * faceSum z fun y' => m y' * y y' ^ 2) := by
  have hX : cellPair b y j z ∈ zeroPairs d n := ⟨isZeroTotal_flatCurrent _, hj z⟩
  change |V.weight (x z)| ^ a * priceQ F.U (F.field x z) _ (cellPair b y j z) = _
  rw [priceQ_apply (hF z) hX, faceSum_eq_sum_terminal, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun c _ => ?_
  change (if c.positive then t⁻¹ * max (m (glue z c)) 0 else 0) * cellVolt y z c ^ 2 = _
  split
  · rw [max_eq_left (hm _), mul_assoc]
  · rw [zero_mul, mul_zero]

/-- `massCost` is the cost of the forms `massQ`. -/
theorem massCost_eq_formCost (V : CellEnv d S) (F : Level d n S) {m : Contact d n → ℝ}
    (hm : ∀ y', 0 ≤ m y') {t : ℝ} (ht : 0 < t) (a : ℝ) {x : Sample d S}
    (hF : ∀ z, IsGoodCell (F.field x z)) (hw : ∀ z, 0 ≤ V.weight (x z))
    (b : Vec d → BlockVec d) (y : Contact d n → ℝ) (j : (Fin d → ℤ) → Terminal d n → ℝ)
    (hj : ∀ z, IsZeroTotal (j z)) :
    massCost V F m t a x b y j = formCost (massQ V F m t a x) b y j := by
  unfold massCost formCost loadPrice
  refine tsum_congr fun z => ?_
  have hz : IsZeroTotal (flatCurrent (b (intVec z)).2 + j z : Terminal d n → ℝ) := by
    have h1 : ∑ c, flatCurrent (n := n) (b (intVec z)).2 c = 0 :=
      isZeroTotal_flatCurrent (b (intVec z)).2
    have h2 : ∑ c, j z c = 0 := hj z
    simp [IsZeroTotal, Finset.sum_add_distrib, h1, h2]
  have hfs : 0 ≤ t⁻¹ * faceSum z fun y' => m y' * y y' ^ 2 :=
    mul_nonneg (inv_nonneg.2 ht.le)
      (Finset.sum_nonneg fun s _ => mul_nonneg (hm _) (sq_nonneg _))
  rw [massQ_cellPair V F hm t a hF b y j hj, abs_of_nonneg (hw z),
    ENNReal.ofReal_mul (Real.rpow_nonneg (hw z) _),
    ENNReal.ofReal_add (unitPrice_nonneg_of_good (hF z) hz) hfs]

private theorem card_latticeBox (k : ℕ) (z : Fin d → ℤ) :
    (latticeBox k z).card = (2 * k + 1) ^ d := by
  rw [latticeBox, Pi.card_Icc]
  have : ∀ i : Fin d, (Finset.Icc (z i - (k : ℤ)) (z i + k)).card = 2 * k + 1 := fun i => by
    rw [Int.card_Icc]
    omega
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem card_biUnion_latticeBox_le (k : ℕ) (Z : Finset (Fin d → ℤ)) :
    (Z.biUnion (latticeBox k)).card ≤ Z.card * (2 * k + 1) ^ d := by
  refine Finset.card_biUnion_le.trans (le_of_eq ?_)
  simp only [card_latticeBox, Finset.sum_const, smul_eq_mul]

private theorem sum_box_le (k : ℕ) (Z : Finset (Fin d → ℤ)) {f : (Fin d → ℤ) → ℝ}
    (hf : ∀ z, 0 ≤ f z) :
    ∑ z ∈ Z, ∑ z' ∈ latticeBox k z, f z' ≤
      (2 * k + 1 : ℝ) ^ d * ∑ z' ∈ Z.biUnion (latticeBox k), f z' := by
  set A := Z.biUnion (latticeBox k) with hA
  have h1 : ∀ z ∈ Z, ∑ z' ∈ latticeBox k z, f z' =
      ∑ z' ∈ A, if z' ∈ latticeBox k z then f z' else 0 := by
    intro z hz
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2]
    intro z' hz'
    exact Finset.mem_biUnion.2 ⟨z, hz, hz'⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z' _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf z')
  have h2 : Z.filter (fun z => z' ∈ latticeBox k z) ⊆ latticeBox k z' := by
    intro z hz
    have h3 := (Finset.mem_filter.1 hz).2
    simp only [latticeBox, Finset.mem_Icc, Pi.le_def] at h3 ⊢
    exact ⟨fun i => by have := h3.2 i; omega, fun i => by have := h3.1 i; omega⟩
  have h4 := Finset.card_le_card h2
  rw [card_latticeBox] at h4
  exact_mod_cast h4

/-- **The cost at the level `F`** of a correction is bounded by the cost at the level `W`. -/
theorem formCost_massQ_le (V : CellEnv d S) (F W : Level d n S) {m : Contact d n → ℝ}
    (hm : ∀ y', 0 ≤ m y') {t a τ Λ Cpm cpm Cup cup κ₂ βe R H : ℝ} {k : ℕ} {x : Sample d S}
    (ht : 0 < t) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hΛ : 0 ≤ Λ) (hCpm : 0 ≤ Cpm) (hcpm : 0 ≤ cpm)
    (hCup : 0 ≤ Cup) (hcup : 0 ≤ cup) (hκ₂ : 0 ≤ κ₂) (hH : 1 ≤ H) (hR : 1 ≤ R)
    (hWU : 0 < W.U) (hUU : W.U ≤ F.U) (hWR : W.U ≤ R ^ 2)
    (htτ : t⁻¹ ≤ τ / (F.U * R ^ 2))
    (hF : ∀ z, IsGoodCell (F.field x z)) (hW : ∀ z, IsGoodCell (W.field x z))
    (Z : Finset (Fin d → ℤ))
    (hw : ∀ z ∈ Z.biUnion (latticeBox k), |V.weight (x z)| ≤ H)
    (hcomp : ∀ z, ∀ v g : Terminal d n → ℝ, IsZeroTotal g →
      unitPrice F.U (F.field x z) v g ≤ Λ * unitPrice W.U (W.field x z) v g)
    (hflat : ∀ z ∈ Z.biUnion (latticeBox k), ∀ p q : Vec d,
      unitPrice F.U (F.field x z) (cellFlatVolt p) (flatCurrent q) ≤
        Cup * H ^ cup * (vecNormSq p + 2 * vecNormSq q))
    (b : Vec d → BlockVec d)
    (hb : ∀ z : Fin d → ℤ, vecNormSq (b (intVec z)).1 + vecNormSq (b (intVec z)).2 ≤ βe)
    (hβe : βe ≤ κ₂ * W.U) (hb0 : ∀ z ∉ Z, b (intVec z) = 0)
    (y : Contact d n → ℝ) (j : (Fin d → ℤ) → Terminal d n → ℝ)
    (hc : IsCorrection (Z : Set (Fin d → ℤ)) y j)
    (hmass : ∀ z ∈ Z, faceSum z (fun y' => m y' * y y' ^ 2) ≤ Cpm * H ^ cpm *
      ∑ z' ∈ latticeBox k z, (F.U * unitPrice F.U (F.field x z') (cellVolt y z') (j z') +
        areaNormSq (cellVolt y z'))) :
    formCost (massQ V F m t a x) b y j ≤
      ENNReal.ofReal (H ^ (a + cpm + cup) *
          (Λ + (2 * k + 1 : ℝ) ^ d * Cpm * τ * (2 * Λ + 1 + 4 * Cup * κ₂))) *
        (formCost (fun z => priceQ W.U (W.field x z) fun _ => (W.U * R ^ 2)⁻¹ * contactArea d n)
          b y j + ((Z.biUnion (latticeBox k)).card : ℝ≥0∞)) := by
  set A := Z.biUnion (latticeBox k) with hA
  set s : ℝ := (W.U * R ^ 2)⁻¹ with hs
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hFU : 0 < F.U := lt_of_lt_of_le hWU hUU
  have hs0 : 0 ≤ s := inv_nonneg.2 (mul_nonneg hWU.le (sq_nonneg _))
  have hj : ∀ z, IsZeroTotal (j z) := hc.isCurrentField.1
  have hzt : ∀ z, IsZeroTotal (flatCurrent (b (intVec z)).2 + j z : Terminal d n → ℝ) := by
    intro z
    have h1 : ∑ c, flatCurrent (n := n) (b (intVec z)).2 c = 0 :=
      isZeroTotal_flatCurrent (b (intVec z)).2
    have h2 : ∑ c, j z c = 0 := hj z
    simp [IsZeroTotal, Finset.sum_add_distrib, h1, h2]
  set PF : (Fin d → ℤ) → ℝ := fun z => unitPrice F.U (F.field x z)
    (cellFlatVolt (b (intVec z)).1 + cellVolt y z) (flatCurrent (b (intVec z)).2 + j z) with hPF
  set PW : (Fin d → ℤ) → ℝ := fun z => unitPrice W.U (W.field x z)
    (cellFlatVolt (b (intVec z)).1 + cellVolt y z) (flatCurrent (b (intVec z)).2 + j z) with hPW
  set ar : (Fin d → ℤ) → ℝ := fun z => areaNormSq (cellVolt y z) with har
  set M : (Fin d → ℤ) → ℝ := fun z => PW z + s * ar z with hM
  have har0 : ∀ z, 0 ≤ ar z := fun z =>
    Finset.sum_nonneg fun c _ => mul_nonneg (contactArea_pos d n).le (sq_nonneg _)
  have hPW0 : ∀ z, 0 ≤ PW z := fun z => unitPrice_nonneg_of_good (hW z) (hzt z)
  have hPF0 : ∀ z, 0 ≤ PF z := fun z => unitPrice_nonneg_of_good (hF z) (hzt z)
  have hM0 : ∀ z, 0 ≤ M z := fun z => add_nonneg (hPW0 z) (mul_nonneg hs0 (har0 z))
  have hPFW : ∀ z, PF z ≤ Λ * PW z := fun z => hcomp z _ _ (hzt z)
  -- outside `Z` everything vanishes
  have hout : ∀ z ∉ Z, cellPair b y j z = 0 := by
    intro z hz
    rw [cellPair, hb0 z hz, hc.volt_eq_zero z hz, hc.current_eq_zero z hz]
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · funext c
      simp [cellFlatVolt, vecDot]
    · funext c
      simp [flatCurrent, vecDot]
  have hMout : ∀ z ∉ Z, M z = 0 := by
    intro z hz
    have h0 : priceQ W.U (W.field x z) (fun _ => s * contactArea d n) (cellPair b y j z) = 0 := by
      rw [hout z hz, map_zero]
    have hX : cellPair b y j z ∈ zeroPairs d n := ⟨isZeroTotal_flatCurrent _, hj z⟩
    rw [priceQ_apply (hW z) hX] at h0
    refine Eq.trans ?_ h0
    change PW z + s * ar z = PW z + ∑ c, s * contactArea d n * cellVolt y z c ^ 2
    rw [har]
    dsimp only
    rw [areaNormSq, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun c _ => by
      rw [Real.norm_eq_abs, sq_abs, mul_assoc])
  have hZA : Z ⊆ A := fun z hz => Finset.mem_biUnion.2 ⟨z, hz, by
    simp only [latticeBox, Finset.mem_Icc, Pi.le_def]
    exact ⟨fun i => by omega, fun i => by omega⟩⟩
  have hMA : ∑ z ∈ A, M z = ∑ z ∈ Z, M z :=
    (Finset.sum_subset hZA fun z _ hz => hMout z hz).symm
  -- the cost at the level `W`
  have hWcost : formCost (fun z => priceQ W.U (W.field x z) fun _ => s * contactArea d n)
      b y j = ENNReal.ofReal (∑ z ∈ Z, M z) := by
    rw [formCost_eq_regionCost Z W x hs0 hW b y j hc hb0]
    unfold regionCost
    rw [← Finset.sum_coe_sort Z M]
  -- the cost at the level `F`
  have hFcost : formCost (massQ V F m t a x) b y j = ENNReal.ofReal (∑ z ∈ Z,
      |V.weight (x z)| ^ a * (PF z + t⁻¹ * faceSum z fun y' => m y' * y y' ^ 2)) := by
    unfold formCost
    rw [tsum_eq_sum (s := Z) fun z hz => by rw [hout z hz, map_zero, ENNReal.ofReal_zero],
      ENNReal.ofReal_sum_of_nonneg]
    · exact Finset.sum_congr rfl fun z _ => by rw [massQ_cellPair V F hm t a hF b y j hj]
    · intro z _
      refine mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (add_nonneg (hPF0 z) ?_)
      exact mul_nonneg (inv_nonneg.2 ht.le)
        (Finset.sum_nonneg fun c _ => mul_nonneg (hm _) (sq_nonneg _))
  -- one cell of the box
  set g : (Fin d → ℤ) → ℝ := fun z => τ * (2 * Λ + 1) * M z + 4 * τ * Cup * κ₂ * H ^ cup with hg
  have hHcup : 0 ≤ H ^ cup := Real.rpow_nonneg (zero_le_one.trans hH) _
  have hg0 : ∀ z, 0 ≤ g z := fun z => by
    have := hM0 z
    positivity
  have hcell : ∀ z' ∈ A,
      t⁻¹ * (F.U * unitPrice F.U (F.field x z') (cellVolt y z') (j z') + ar z') ≤ g z' := by
    intro z' hz'
    set p := (b (intVec z')).1 with hp
    set q := (b (intVec z')).2 with hq
    set P0 := unitPrice F.U (F.field x z') (cellVolt y z') (j z') with hP0
    have hfq : IsZeroTotal (flatCurrent q : Terminal d n → ℝ) := isZeroTotal_flatCurrent _
    have h1 : P0 ≤ 2 * (PF z' +
        unitPrice F.U (F.field x z') (cellFlatVolt p) (flatCurrent q)) := by
      have h := unitPrice_sub_le (U := F.U) (hF z') (cellFlatVolt p + cellVolt y z')
        (cellFlatVolt p) (hzt z') hfq
      rwa [add_sub_cancel_left, add_sub_cancel_left] at h
    have hsq : ∀ w : Vec d, 0 ≤ vecNormSq w := fun w => by
      simp only [vecNormSq, vecDot]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
    have h2 : unitPrice F.U (F.field x z') (cellFlatVolt p) (flatCurrent q) ≤
        2 * Cup * H ^ cup * (κ₂ * W.U) := by
      have h3 : vecNormSq p + 2 * vecNormSq q ≤ 2 * (κ₂ * W.U) := by
        have := (hb z').trans hβe
        have := hsq p
        rw [← hp, ← hq] at *
        linarith
      refine (hflat z' hz' p q).trans ?_
      refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg hCup hHcup)).trans_eq ?_
      ring
    have h4 : P0 ≤ 2 * Λ * PW z' + 4 * Cup * H ^ cup * (κ₂ * W.U) := by
      have := hPFW z'
      linarith
    have h5 : 0 ≤ F.U * R ^ 2 := mul_nonneg hFU.le (sq_nonneg _)
    have h6 : 0 ≤ 2 * Λ * PW z' + 4 * Cup * H ^ cup * (κ₂ * W.U) := by
      have := hPW0 z'
      have := hWU.le
      positivity
    have h7 : t⁻¹ * (F.U * P0 + ar z') ≤ τ / (F.U * R ^ 2) *
        (F.U * (2 * Λ * PW z' + 4 * Cup * H ^ cup * (κ₂ * W.U)) + ar z') := by
      refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h4 hFU.le) le_rfl)
        (inv_nonneg.2 ht.le)).trans (mul_le_mul_of_nonneg_right htτ ?_)
      exact add_nonneg (mul_nonneg hFU.le h6) (har0 z')
    refine h7.trans ?_
    have e : τ / (F.U * R ^ 2) *
        (F.U * (2 * Λ * PW z' + 4 * Cup * H ^ cup * (κ₂ * W.U)) + ar z') =
        τ * (2 * Λ * PW z') / R ^ 2 + τ * (4 * Cup * H ^ cup * κ₂) * (W.U / R ^ 2) +
          τ * (ar z' / (F.U * R ^ 2)) := by
      have := hFU.ne'
      have := hR0.ne'
      field_simp
    rw [e]
    have e1 : τ * (2 * Λ * PW z') / R ^ 2 ≤ τ * (2 * Λ * PW z') := by
      refine div_le_self ?_ hR2
      have := hPW0 z'
      positivity
    have e2 : τ * (4 * Cup * H ^ cup * κ₂) * (W.U / R ^ 2) ≤ τ * (4 * Cup * H ^ cup * κ₂) := by
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one (pow_pos hR0 2)]
      exact hWR
    have e3 : τ * (ar z' / (F.U * R ^ 2)) ≤ τ * (s * ar z') := by
      refine mul_le_mul_of_nonneg_left ?_ hτ
      rw [hs, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (har0 z') (mul_pos hWU (pow_pos hR0 2))
        (mul_le_mul_of_nonneg_right hUU (sq_nonneg _))
    refine (add_le_add (add_le_add e1 e2) e3).trans ?_
    have h8 : 0 ≤ τ * PW z' := mul_nonneg hτ (hPW0 z')
    have h9 : 0 ≤ τ * (Λ * (s * ar z')) :=
      mul_nonneg hτ (mul_nonneg hΛ (mul_nonneg hs0 (har0 z')))
    rw [hg]
    simp only [hM]
    nlinarith [h8, h9]
  -- the mass term
  have hmassZ : ∀ z ∈ Z, t⁻¹ * faceSum z (fun y' => m y' * y y' ^ 2) ≤
      Cpm * H ^ cpm * ∑ z' ∈ latticeBox k z, g z' := by
    intro z hz
    refine (mul_le_mul_of_nonneg_left (hmass z hz) (inv_nonneg.2 ht.le)).trans ?_
    rw [mul_left_comm, Finset.mul_sum (latticeBox k z) _ t⁻¹]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z' hz' => ?_)
      (mul_nonneg hCpm (Real.rpow_nonneg (zero_le_one.trans hH) _))
    exact hcell z' (Finset.mem_biUnion.2 ⟨z, hz, hz'⟩)
  -- the sum
  set N : ℝ := (2 * k + 1 : ℝ) ^ d with hN
  have hN0 : 0 ≤ N := pow_nonneg (by positivity) _
  set Tot : ℝ := ∑ z ∈ Z, M z with hS
  have hS0 : 0 ≤ Tot := Finset.sum_nonneg fun z _ => hM0 z
  have hsumg : ∑ z' ∈ A, g z' = τ * (2 * Λ + 1) * Tot + 4 * τ * Cup * κ₂ * H ^ cup * A.card := by
    simp only [hg]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hMA, Finset.sum_const, nsmul_eq_mul,
      mul_comm (A.card : ℝ)]
  have hHa : 0 ≤ H ^ a := Real.rpow_nonneg (zero_le_one.trans hH) _
  have hHc : 0 ≤ H ^ cpm := Real.rpow_nonneg (zero_le_one.trans hH) _
  have htot : ∑ z ∈ Z, |V.weight (x z)| ^ a *
      (PF z + t⁻¹ * faceSum z fun y' => m y' * y y' ^ 2) ≤
      H ^ a * (Λ * Tot + Cpm * H ^ cpm * (N * ∑ z' ∈ A, g z')) := by
    have h1 : ∀ z ∈ Z, |V.weight (x z)| ^ a *
        (PF z + t⁻¹ * faceSum z fun y' => m y' * y y' ^ 2) ≤
        H ^ a * (Λ * M z + Cpm * H ^ cpm * ∑ z' ∈ latticeBox k z, g z') := by
      intro z hz
      refine mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hw z (hZA hz)) ha)
        (add_le_add ((hPFW z).trans (mul_le_mul_of_nonneg_left ?_ hΛ)) (hmassZ z hz))
        (add_nonneg (hPF0 z) (mul_nonneg (inv_nonneg.2 ht.le)
          (Finset.sum_nonneg fun c _ => mul_nonneg (hm _) (sq_nonneg _)))) hHa
      exact le_add_of_nonneg_right (mul_nonneg hs0 (har0 z))
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sum_box_le k Z hg0) (mul_nonneg hCpm hHc))) hHa
  have hfinal : H ^ a * (Λ * Tot + Cpm * H ^ cpm * (N * ∑ z' ∈ A, g z')) ≤
      H ^ (a + cpm + cup) * (Λ + N * Cpm * τ * (2 * Λ + 1 + 4 * Cup * κ₂)) *
        (Tot + A.card) := by
    have hH0 : 0 < H := lt_of_lt_of_le one_pos hH
    rw [hsumg, Real.rpow_add hH0, Real.rpow_add hH0]
    have h1 : 1 ≤ H ^ cpm := Real.one_le_rpow hH hcpm
    have h2 : 1 ≤ H ^ cup := Real.one_le_rpow hH hcup
    have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    set P := H ^ cpm with hP
    set Q := H ^ cup with hQ
    rw [mul_assoc (H ^ a), mul_assoc (H ^ a), mul_assoc (H ^ a)]
    refine mul_le_mul_of_nonneg_left ?_ hHa
    have h3 : Λ * Tot ≤ P * Q * (Λ * (Tot + A.card)) := by
      refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hA0) hΛ) ?_
      exact le_mul_of_one_le_left (mul_nonneg hΛ (add_nonneg hS0 hA0))
        (one_le_mul_of_one_le_of_one_le h1 h2)
    have h4 : τ * (2 * Λ + 1) * Tot + 4 * τ * Cup * κ₂ * Q * A.card ≤
        Q * (τ * (2 * Λ + 1 + 4 * Cup * κ₂) * (Tot + A.card)) := by
      have e1 : τ * (2 * Λ + 1) * Tot ≤ Q * (τ * (2 * Λ + 1) * (Tot + A.card)) := by
        refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hA0)
          (by positivity)) (le_mul_of_one_le_left (by positivity) h2)
      have e2 : 4 * τ * Cup * κ₂ * Q * A.card ≤ Q * (τ * (4 * Cup * κ₂) * (Tot + A.card)) := by
        have : 4 * τ * Cup * κ₂ * Q * A.card = Q * (τ * (4 * Cup * κ₂) * A.card) := by ring
        rw [this]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left hS0) (by positivity)) (zero_le_one.trans h2)
      refine (add_le_add e1 e2).trans_eq ?_
      ring
    have h5 := mul_le_mul_of_nonneg_left h4
      (mul_nonneg (mul_nonneg hCpm (zero_le_one.trans h1)) hN0)
    have e : Cpm * P * (N * (τ * (2 * Λ + 1) * Tot + 4 * τ * Cup * κ₂ * Q * A.card)) =
        Cpm * P * N * (τ * (2 * Λ + 1) * Tot + 4 * τ * Cup * κ₂ * Q * A.card) := by ring
    rw [e]
    refine (add_le_add h3 h5).trans_eq ?_
    ring
  rw [hFcost, hWcost, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add hS0 (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul]
  · exact ENNReal.ofReal_le_ofReal (htot.trans hfinal)
  · refine mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hH) _) (add_nonneg hΛ ?_)
    positivity

end HDHC.LoadK6
