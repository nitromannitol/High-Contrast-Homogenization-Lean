module

public import HDHC.Defs.Exterior.Trial
public import HDHC.Proofs.Cube.PriceForm
public import HDHC.Proofs.Exterior.Surface
public import HDHC.Statements.Compact.LocalPrices
public import HDHC.Statements.Walk.CubeIdentity
public import HDHC.Statements.Walk.MeanPrice

/-!
# Costs of random pairs on a cube

The assembly of node E32b. The total of finitely many pairs, the change of the level, and the
passage from the cost of `Y - X_V` to the mean price of the cube.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

open CubeQ1

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

theorem centerCurrent_isZeroTotal [NeZero d] (r : Terminal d n → ℝ) :
    IsZeroTotal (centerCurrent r) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have h := sum_contactArea d n
  unfold IsZeroTotal centerCurrent
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, h]
  field_simp
  ring

omit [MeasurableSpace S] in
/-- `Q_U` in terms of the network of the level. -/
theorem Level.unitPrice_field (F : Level d n S) (x : Sample d S) (z : Fin d → ℤ)
    (f h : Terminal d n → ℝ) :
    unitPrice F.U (F.field x z) f h = (√F.U)⁻¹ * price (F.net (x z)) f h :=
  PriceN2.price_smul _ _ _ (by positivity)

theorem price_nonneg_cell {A : CellMap d n} (h : IsNetwork A ∧ IsIrreducible A)
    (f : Terminal d n → ℝ) {k : Terminal d n → ℝ} (hk : IsZeroTotal k) : 0 ≤ price A f k :=
  PriceN2.price_nonneg h.1 h.2 f hk

/-- `Q_F ≤ κ Q_G` for a reduction `G` of `F`, (4.3). -/
theorem unitPrice_le_of_isReduction {V : CellEnv d S} {c κ : ℝ} {F G : Level d n S}
    (hF : IsLevel V c F) (hG : IsLevel V c G) (h : IsReduction V κ G F) :
    ∀ᵐ x ∂V.law, ∀ z, ∀ f k : Terminal d n → ℝ, IsZeroTotal k →
      unitPrice F.U (F.field x z) f k ≤ κ * unitPrice G.U (G.field x z) f k := by
  filter_upwards [h.price_le] with x hx z f k hk
  have hU := hF.one_le
  have hZ := hG.one_le
  have h1 := (hx z f k hk).2
  have h2 : 0 < √F.U := Real.sqrt_pos.2 (by linarith)
  have h3 : 0 < √G.U := Real.sqrt_pos.2 (by linarith)
  rw [Real.sqrt_div (by linarith)] at h1
  rw [F.unitPrice_field, G.unitPrice_field]
  calc (√F.U)⁻¹ * price (F.net (x z)) f k
      ≤ (√F.U)⁻¹ * (κ * (√F.U / √G.U) * price (G.net (x z)) f k) := by gcongr
    _ = κ * ((√G.U)⁻¹ * price (G.net (x z)) f k) := by field_simp

/-- A cost at a reduction `G` is a cost at `F`. -/
theorem HasCost.of_isReduction [NeZero d] {V : CellEnv d S} {c κ : ℝ} (hκ : 0 ≤ κ)
    {F G : Level d n S}
    (hF : IsLevel V c F) (hG : IsLevel V c G) (hr : IsReduction V κ G F) {z₀ : Fin d → ℤ} {L : ℕ}
    {f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ} {B : ℝ≥0∞} (hc : HasCost V G z₀ L f h B) :
    HasCost V F z₀ L f h (ENNReal.ofReal κ * B) := by
  obtain ⟨g, hg, hB, hx⟩ := hc
  refine ⟨fun x => ENNReal.ofReal κ * g x, hg.const_mul _, ?_, ?_⟩
  · rw [lintegral_const_mul _ hg]
    gcongr
  · filter_upwards [hx, unitPrice_le_of_isReduction hF hG hr] with x hx hle
    refine le_trans ?_ (mul_le_mul_right hx _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← ENNReal.ofReal_mul hκ]
    exact ENNReal.ofReal_le_ofReal (hle z _ _ (centerCurrent_isZeroTotal _))

theorem HasCost.mono {V : CellEnv d S} {F : Level d n S} {z₀ : Fin d → ℤ} {L : ℕ}
    {f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ} {B B' : ℝ≥0∞}
    (hc : HasCost V F z₀ L f h B) (hB : B ≤ B') : HasCost V F z₀ L f h B' := by
  obtain ⟨g, h1, h2, h3⟩ := hc
  exact ⟨g, h1, h2.trans hB, h3⟩

/-- **The sum of the pairs of a trial.** The roots of the costs are added, in the form of the
inequality of Cauchy and Schwarz with the weights `t_i`. The total current is zero on each cell. -/
theorem unitCost_sum (hloc : LocalPrices.Stmt) {V : CellEnv d S} {F : Level d n S} (hd : 1 ≤ d)
    {c₁ : ℝ} (hc₁ : 1 ≤ c₁) (hU : 1 ≤ F.U)
    (hreg : ∀ᵐ x ∂V.law, ∀ z, ∃ H : ℝ, 1 ≤ H ∧ IsRegularCellMap F.U c₁ H (F.field x z))
    {ι : Type} [Fintype ι] {t : ι → ℝ} (ht : ∀ i, 0 < t i) {B : ℝ≥0∞} {z₀ : Fin d → ℤ} {L : ℕ}
    {f h : ι → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ}
    (hc : ∀ i, HasCost V F z₀ L (f i) (h i) (ENNReal.ofReal (t i ^ 2) * B))
    (hz : ∀ᵐ x ∂V.law, ∀ z ∈ cubeCells z₀ L, IsZeroTotal (∑ i, h i x z)) :
    ∃ g : Sample d S → ℝ≥0∞, Measurable g ∧
      ∫⁻ x, g x ∂V.law ≤ ENNReal.ofReal ((∑ i, t i) ^ 2) * B ∧
      ∀ᵐ x ∂V.law, ∑ z ∈ cubeCells z₀ L, ENNReal.ofReal
        (unitPrice F.U (F.field x z) (∑ i, f i x z) (∑ i, h i x z)) ≤ g x := by
  obtain ⟨c, -, hloc⟩ := hloc d c₁ hd hc₁
  have : NeZero d := ⟨by omega⟩
  choose g hg hB hx using hc
  have hT : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => (ht i).le
  refine ⟨fun x => ENNReal.ofReal (∑ i, t i) * ∑ i, ENNReal.ofReal (t i)⁻¹ * g i x,
    (Finset.measurable_fun_sum _ fun i _ => (hg i).const_mul _).const_mul _, ?_, ?_⟩
  · rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ => (hg i).const_mul _),
      lintegral_finsetSum _ fun i _ => (hg i).const_mul _, pow_two, ENNReal.ofReal_mul hT,
      mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => (ht i).le, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [lintegral_const_mul _ (hg i)]
    refine (mul_le_mul_right (hB i) _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 (ht i).le)]
    congr 2
    field_simp [(ht i).ne']
  · filter_upwards [hreg, hz, ae_all_iff.2 hx] with x hreg hz hx
    have hcell : ∀ z ∈ cubeCells z₀ L,
        ENNReal.ofReal (unitPrice F.U (F.field x z) (∑ i, f i x z) (∑ i, h i x z)) ≤
          ENNReal.ofReal (∑ i, t i) * ∑ i, ENNReal.ofReal (t i)⁻¹ *
            ENNReal.ofReal (centeredPrice F.U (F.field x z) (f i x z) (h i x z)) := by
      intro z hzQ
      obtain ⟨H, hH, hr⟩ := hreg z
      set p : ι → ℝ := fun i => centeredPrice F.U (F.field x z) (f i x z) (h i x z) with hp
      have hp0 : ∀ i, 0 ≤ p i := fun i =>
        price_nonneg_cell ⟨hr.isNetwork, hr.isIrreducible⟩ _
          (PriceN2.isZeroTotal_smul (centerCurrent_isZeroTotal _) _)
      have h1 := (hloc n F.U H hU hH (F.field x z) hr).1 ι (fun i => f i x z)
        (fun i => h i x z) (hz z hzQ)
      set q := unitPrice F.U (F.field x z) (∑ i, f i x z) (∑ i, h i x z) with hq
      have hq0 : 0 ≤ q := price_nonneg_cell ⟨hr.isNetwork, hr.isIrreducible⟩ _
        (PriceN2.isZeroTotal_smul (hz z hzQ) _)
      have h2 : q ≤ (∑ i, √(p i)) ^ 2 := by
        rw [← Real.sq_sqrt hq0]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      have h3 : (∑ i, √(p i)) ^ 2 ≤ (∑ i, t i) * ∑ i, (t i)⁻¹ * p i := by
        refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => (ht i).le)
          (fun i _ => mul_nonneg (inv_nonneg.2 (ht i).le) (hp0 i)) fun i _ => ?_
        exact le_of_eq (by rw [Real.sq_sqrt (hp0 i), mul_inv_cancel_left₀ (ht i).ne'])
      refine (ENNReal.ofReal_le_ofReal (h2.trans h3)).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul hT, ENNReal.ofReal_sum_of_nonneg
        fun i _ => mul_nonneg (inv_nonneg.2 (ht i).le) (hp0 i)]
      congr 1
      exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (inv_nonneg.2 (ht i).le)
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_right (Finset.sum_le_sum fun i _ => ?_) _
    rw [← Finset.mul_sum]
    exact mul_le_mul_right (hx i) _

/-! ## From the cost of a trial to the price of the cube -/

/-- The mean price `Q_U` of the minimizing pair on any cell is `𝒢_U(b)`; it is AE-measurable. -/
theorem minPair_price [NeZero d] {V : CellEnv d S} [StandardBorelSpace S]
    (hmean : MeanPrice.Stmt) {s : WalkConst} {K c c₀ : ℝ} (hK : 1 ≤ K)
    {F : Level d n S} (hF : IsLevel V c F) {m : Sample d S → Contact d n → ℝ} {κ₀ : ℝ}
    (hE : (F.walkEnv V m κ₀).IsEnvironment s K F.U)
    (hsol : (F.walkEnv V m κ₀).HasSolutions K F.U c₀) {b : BlockVec d}
    {u₁ u₂ : Sample d S → Contact d n → ℝ} (hu : IsMinimizer V F b u₁ u₂) (z : Fin d → ℤ) :
    let g : Sample d S → ℝ≥0∞ := fun x => ENNReal.ofReal (unitPrice F.U (F.field x z)
      (cellVolt (u₁ x + u₂ x) z) (pairCurrent F (u₁ x) (u₂ x) x z))
    AEMeasurable g V.law ∧ ∫⁻ x, g x ∂V.law = ENNReal.ofReal (F.form b) := by
  intro g
  have hU0 : 0 < F.U := by linarith [hF.one_le]
  have hsq : 0 < √F.U := Real.sqrt_pos.2 hU0
  have h := (hmean d s c₀ NeZero.one_le n S (F.walkEnv V m κ₀) K F.U hK hF.one_le hE hsol).2 F.T
    F.Km (Level.isMeanMatrix_walkEnv hF.isMeanMatrix m κ₀) b.1 b.2 u₁ u₂ hu.forward hu.adjoint
  obtain ⟨hst, -, hG, -⟩ := h
  have hcur : ∀ x z, ((F.walkEnv V m κ₀).physCurrent F.U u₁ -
      (F.walkEnv V m κ₀).transpose.physCurrent F.U u₂) x z = pairCurrent F (u₁ x) (u₂ x) x z :=
    fun x z => (smul_sub _ _ _).symm
  have hnet := hF.isNetwork
  -- measurability
  have hmeas : ∀ z, AEMeasurable (fun x => ENNReal.ofReal (unitPrice F.U (F.field x z)
      (cellVolt (u₁ x + u₂ x) z) (pairCurrent F (u₁ x) (u₂ x) x z))) V.law := by
    intro z
    refine ⟨fun x => ENNReal.ofReal ((√F.U)⁻¹ * priceForm (F.net (x z))
      (cellVolt (u₁ x + u₂ x) z, pairCurrent F (u₁ x) (u₂ x) x z)
      (cellVolt (u₁ x + u₂ x) z, pairCurrent F (u₁ x) (u₂ x) x z)), ?_, ?_⟩
    · have h1 : ∀ a, Measurable fun x => cellVolt (u₁ x + u₂ x) z a := fun a =>
        hst.measurable_volt (glue z a)
      have h2 : ∀ a, Measurable fun x => pairCurrent F (u₁ x) (u₂ x) x z a := fun a => by
        simp only [← hcur]
        exact hst.measurable_current z a
      exact ((measurable_priceForm (fun i j => (hF.measurable_net i j).comp
        (measurable_pi_apply z)) h1 h2 h1 h2).const_mul _).ennreal_ofReal
    · filter_upwards [hnet, hst.isCurrentField] with x hx hc
      have hc' := hc.1 z
      rw [hcur] at hc'
      rw [F.unitPrice_field, price_eq_priceForm (hx z).1 (hx z).2 _ hc']
  refine ⟨hmeas z, ?_⟩
  -- the cell `C_0`
  have h0 : ∫⁻ x, ENNReal.ofReal (unitPrice F.U (F.field x 0) (cellVolt (u₁ x + u₂ x) 0)
      (pairCurrent F (u₁ x) (u₂ x) x 0)) ∂V.law = ENNReal.ofReal (F.form b) := by
    have h1 : (F.walkEnv V m κ₀).meanPrice F.U (u₁ + u₂) ((F.walkEnv V m κ₀).physCurrent F.U u₁ -
        (F.walkEnv V m κ₀).transpose.physCurrent F.U u₂) = ENNReal.ofReal (√F.U) *
        ∫⁻ x, ENNReal.ofReal (unitPrice F.U (F.field x 0) (cellVolt (u₁ x + u₂ x) 0)
          (pairCurrent F (u₁ x) (u₂ x) x 0)) ∂V.law := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, WalkEnv.meanPrice]
      refine lintegral_congr fun x => ?_
      rw [← ENNReal.ofReal_mul hsq.le, hcur]
      rfl
    rw [h1] at hG
    have h2 : ENNReal.ofReal (meanForm F.T F.Km b.1 b.2) =
        ENNReal.ofReal (√F.U) * ENNReal.ofReal (F.form b) := by
      rw [← ENNReal.ofReal_mul hsq.le, Level.form, mul_div_cancel₀ _ hsq.ne']
    rw [h2] at hG
    exact (ENNReal.mul_right_inj (by simpa using hsq) ENNReal.ofReal_ne_top).1 hG
  -- the shift
  have hsh : Measurable (shiftSample z : Sample d S → Sample d S) :=
    Measurable.of_eval fun z' => measurable_pi_apply (z' + z)
  have hstat : V.law.map (shiftSample z) = V.law := hE.stationary z
  rw [← h0]
  conv_rhs => rw [← hstat]
  rw [lintegral_map' (by rw [hstat]; exact hmeas 0) hsh.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hnet, hst.volt_diff z, hst.current_stationary z] with x hx hv hc
  have hfield : F.field (shiftSample z x) 0 = F.field x z := by
    simp only [Level.field, shiftSample, zero_add]
  have hcur' : pairCurrent F (u₁ (shiftSample z x)) (u₂ (shiftSample z x)) (shiftSample z x) 0 =
      pairCurrent F (u₁ x) (u₂ x) x z := by
    rw [← hcur, ← hcur]
    funext a
    simpa using hc 0 a
  have hglue : ∀ a : Terminal d n, shiftContact z (glue 0 a) = glue z a := fun a => by
    simp only [shiftContact, glue]
    split_ifs
    · rw [zero_add]
    · rw [zero_sub, sub_eq_add_neg, add_comm]
  have hne : Nonempty (Terminal d n) :=
    ⟨⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, true, fun _ => ⟨0, by positivity⟩⟩⟩
  obtain ⟨a₀⟩ := hne
  have hvolt : cellVolt (u₁ (shiftSample z x) + u₂ (shiftSample z x)) 0 = fun a =>
      cellVolt (u₁ x + u₂ x) z a + (cellVolt (u₁ (shiftSample z x) + u₂ (shiftSample z x)) 0 a₀ -
        cellVolt (u₁ x + u₂ x) z a₀) := by
    funext a
    have := hv (glue 0 a) (glue 0 a₀)
    rw [hglue, hglue] at this
    simp only [cellVolt, Pi.add_apply] at this ⊢
    linarith
  simp only [g]
  rw [hfield, hcur', hvolt, F.unitPrice_field, F.unitPrice_field,
    PriceN2.price_add_const (hx z).1]

theorem cubeCells_card (z₀ : Fin d → ℤ) (L : ℕ) : (cubeCells z₀ L).card = L ^ d := by
  simp [cubeCells, Fintype.card_piFinset]

/-- (2.5) from a trial: if an admissible pair differs from `X_V` by a pair of cost at most `B`, then
`𝔼 M_{V,L}[b] ≤ G_V(b) + L^{-d} √V B`, by (6.23). -/
theorem cubePrice_le_of_cost [NeZero d] [StandardBorelSpace S] {V : CellEnv d S}
    (hmean : MeanPrice.Stmt)
    (hid : CubeIdentity.Stmt) {s : WalkConst} {K c c₀ : ℝ} (hK : 1 ≤ K)
    {F : Level d n S} (hF : IsLevel V c F) {m : Sample d S → Contact d n → ℝ} {κ₀ : ℝ}
    (hE : (F.walkEnv V m κ₀).IsEnvironment s K F.U)
    (hsol : (F.walkEnv V m κ₀).HasSolutions K F.U c₀) {b : BlockVec d}
    {u₁ u₂ : Sample d S → Contact d n → ℝ} (hu : IsMinimizer V F b u₁ u₂) {z₀ : Fin d → ℤ} {L : ℕ}
    (hL : 1 ≤ L) {f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ}
    (hf : ∀ z a, Measurable fun x => f x z a) (hh : ∀ z a, Measurable fun x => h x z a)
    (hadm : ∀ᵐ x ∂V.law, IsAdmissiblePair (cubeCells z₀ L) b (f x) (h x)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∃ g : Sample d S → ℝ≥0∞, Measurable g ∧ ∫⁻ x, g x ∂V.law ≤ ENNReal.ofReal B ∧
      ∀ᵐ x ∂V.law, ∑ z ∈ cubeCells z₀ L, ENNReal.ofReal (unitPrice F.U (F.field x z)
        (f x z - cellVolt (u₁ x + u₂ x) z) (h x z - pairCurrent F (u₁ x) (u₂ x) x z)) ≤ g x) :
    ∫⁻ x, ENNReal.ofReal (cubePrice (fun z => F.net (x z)) (cubeCells z₀ L) b) ∂V.law ≤
      ENNReal.ofReal (meanForm F.T F.Km b.1 b.2 + ((L : ℝ) ^ d)⁻¹ * (√F.U * B)) := by
  have hU0 : 0 < F.U := by linarith [hF.one_le]
  have hsq : 0 < √F.U := Real.sqrt_pos.2 hU0
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  have hG := Level.meanForm_nonneg hF b
  have hnet := hF.isNetwork
  have hcur : ∀ x z, (F.walkEnv V m κ₀).physCurrent F.U u₁ x z -
      (F.walkEnv V m κ₀).transpose.physCurrent F.U u₂ x z = pairCurrent F (u₁ x) (u₂ x) x z :=
    fun x z => (smul_sub _ _ _).symm
  have hst := ((hmean d s c₀ NeZero.one_le n S (F.walkEnv V m κ₀) K F.U hK hF.one_le hE hsol).2 F.T
    F.Km (Level.isMeanMatrix_walkEnv hF.isMeanMatrix m κ₀) b.1 b.2 u₁ u₂ hu.forward
    hu.adjoint).1.isCurrentField
  have hcf : ∀ᵐ x ∂V.law, ∀ z, IsZeroTotal (pairCurrent F (u₁ x) (u₂ x) x z) := by
    filter_upwards [hst] with x hx z
    have := hx.1 z
    simp only [Pi.sub_apply, hcur] at this
    exact this
  obtain ⟨g, hg, hgB, hgx⟩ := hB
  set PX : Sample d S → ℝ≥0∞ := fun x => ∑ z ∈ cubeCells z₀ L, ENNReal.ofReal
    (unitPrice F.U (F.field x z) (cellVolt (u₁ x + u₂ x) z)
      (pairCurrent F (u₁ x) (u₂ x) x z)) with hPX
  have hX : ∫⁻ x, PX x ∂V.law < ∞ := by
    rw [hPX, lintegral_finsetSum' _ fun z _ =>
      (minPair_price hmean hK hF hE hsol hu z).1]
    exact ENNReal.sum_lt_top.2 fun z _ => by
      rw [(minPair_price hmean hK hF hE hsol hu z).2]
      exact ENNReal.ofReal_lt_top
  -- the trial has finite price
  have hfin : ∫⁻ x, ∑ z ∈ cubeCells z₀ L, ENNReal.ofReal
      (unitPrice F.U (F.field x z) (f x z) (h x z)) ∂V.law < ∞ := by
    refine lt_of_le_of_lt (b := ∫⁻ x, 2 * PX x + 2 * g x ∂V.law) (lintegral_mono_ae ?_) ?_
    · filter_upwards [hgx, hnet, hcf, hadm] with x hgx hnet hcf hadm
      refine le_trans ?_ (add_le_add_right (mul_le_mul_right hgx 2) _)
      rw [hPX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z hz => ?_
      have hh0 := hadm.zeroTotal z hz
      have h1 := hcf z
      have h2 := PriceN2.isZeroTotal_sub hh0 h1
      have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      rw [e2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add
          (mul_nonneg zero_le_two (by
            rw [F.unitPrice_field]
            exact mul_nonneg (by positivity) (price_nonneg_cell (hnet z) _ h1)))
          (mul_nonneg zero_le_two (by
            rw [F.unitPrice_field]
            exact mul_nonneg (by positivity) (price_nonneg_cell (hnet z) _ h2)))]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [F.unitPrice_field]
      have key : price (F.net (x z)) (f x z) (h x z) ≤
          2 * price (F.net (x z)) (cellVolt (u₁ x + u₂ x) z) (pairCurrent F (u₁ x) (u₂ x) x z) +
          2 * price (F.net (x z)) (f x z - cellVolt (u₁ x + u₂ x) z)
            (h x z - pairCurrent F (u₁ x) (u₂ x) x z) := by
        have hN := (hnet z).1
        have hI := (hnet z).2
        rw [price_eq_priceForm hN hI _ hh0, price_eq_priceForm hN hI _ h1,
          price_eq_priceForm hN hI _ h2]
        set B' := priceForm (F.net (x z))
        set y₁ := (cellVolt (u₁ x + u₂ x) z, pairCurrent F (u₁ x) (u₂ x) x z)
        set y₂ := (f x z - cellVolt (u₁ x + u₂ x) z, h x z - pairCurrent F (u₁ x) (u₂ x) x z)
        have e : (f x z, h x z) = y₁ + y₂ := by simp [y₁, y₂]
        have h3 : 0 ≤ B' (y₁ - y₂) (y₁ - y₂) :=
          priceForm_self_nonneg hN hI _ (PriceN2.isZeroTotal_sub h1 h2)
        rw [e]
        simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h3 ⊢
        linarith
      have := mul_le_mul_of_nonneg_left key (inv_nonneg.2 hsq.le)
      linarith
    · rw [lintegral_add_right _ (hg.const_mul _),
        lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hX,
        ENNReal.mul_lt_top (by simp) (hgB.trans_lt ENNReal.ofReal_lt_top)⟩
  have hI := hid d s c₀ NeZero.one_le n S (F.walkEnv V m κ₀) K F.U hK hF.one_le hE hsol F.T F.Km
    (Level.isMeanMatrix_walkEnv hF.isMeanMatrix m κ₀) b.1 b.2 u₁ u₂ hu.forward hu.adjoint z₀ L f h
    hL hf hh hadm hfin
  have hbound : ∫⁻ x, ∑ z ∈ cubeCells z₀ L, ENNReal.ofReal
      (unitPrice F.U (F.field x z) (f x z) (h x z)) ∂V.law ≤
        ENNReal.ofReal ((L : ℝ) ^ d * (meanForm F.T F.Km b.1 b.2 / √F.U) + B) := by
    refine (le_of_eq hI).trans ?_
    rw [ENNReal.ofReal_add (by positivity) hB0]
    refine add_le_add_right (le_trans (lintegral_mono_ae ?_) hgB) _
    filter_upwards [hgx] with x hx
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) hx
    simp only [Pi.sub_apply, Pi.add_apply, hcur]
    rfl
  -- the price of the cube
  have hle : ∀ᵐ x ∂V.law, ENNReal.ofReal
      (cubePrice (fun z => F.net (x z)) (cubeCells z₀ L) b) ≤
        ENNReal.ofReal (((L : ℝ) ^ d)⁻¹ * √F.U) * ∑ z ∈ cubeCells z₀ L, ENNReal.ofReal
          (unitPrice F.U (F.field x z) (f x z) (h x z)) := by
    filter_upwards [hnet, hadm] with x hx hadm
    have h0 : ∀ z ∈ cubeCells z₀ L, 0 ≤ unitPrice F.U (F.field x z) (f x z) (h x z) := by
      intro z hz
      rw [F.unitPrice_field]
      exact mul_nonneg (by positivity) (price_nonneg_cell (hx z) _ (hadm.zeroTotal z hz))
    rw [← ENNReal.ofReal_sum_of_nonneg h0, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmem : (((cubeCells z₀ L).card : ℝ)⁻¹ * ∑ z ∈ cubeCells z₀ L,
        price (F.net (x z)) (f x z) (h x z)) ∈
          admissiblePrices (fun z => F.net (x z)) (cubeCells z₀ L) b := ⟨f x, h x, hadm, rfl⟩
    refine (csInf_le ⟨0, ?_⟩ hmem).trans (le_of_eq ?_)
    · rintro r ⟨f', h', hadm', rfl⟩
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun z hz =>
        price_nonneg_cell (hx z) _ (hadm'.zeroTotal z hz))
    · rw [cubeCells_card, mul_assoc, Finset.mul_sum (s := cubeCells z₀ L) (a := √F.U)]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [F.unitPrice_field, mul_inv_cancel_left₀ hsq.ne']
  refine (lintegral_mono_ae hle).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hbound _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end HDHC
