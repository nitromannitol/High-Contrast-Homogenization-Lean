module

public import HDHC.Defs.Compact.SanityCarrier
public import HDHC.Proofs.Compact.TrialPrice
public import HDHC.Proofs.Walk.GlobalNetwork.Glue
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The cost of the trial in one sample
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CubeQ1 HDHC.W3
open scoped ENNReal

namespace HDHC

variable {d n m : ℕ} {S : Type*}

/-! ## Linear combinations of corrections -/

theorem IsCorrection.add {Z : Set (Fin d → ℤ)} {y y' : Contact d n → ℝ}
    {h h' : (Fin d → ℤ) → Terminal d n → ℝ} (H : IsCorrection Z y h) (H' : IsCorrection Z y' h') :
    IsCorrection Z (y + y') (h + h') where
  isCurrentField := by
    refine ⟨fun z => PriceN2.isZeroTotal_add (H.isCurrentField.1 z) (H'.isCurrentField.1 z),
      fun x => ?_⟩
    have h1 := H.isCurrentField.2 x
    have h2 := H'.isCurrentField.2 x
    rw [glueSum_eq] at h1 h2 ⊢
    simp only [Pi.add_apply]
    linarith
  current_eq_zero z hz := by
    rw [Pi.add_apply, H.current_eq_zero z hz, H'.current_eq_zero z hz, add_zero]
  volt_eq_zero z hz := by
    change cellVolt y z + cellVolt y' z = 0
    rw [H.volt_eq_zero z hz, H'.volt_eq_zero z hz, add_zero]

theorem IsCorrection.smul {Z : Set (Fin d → ℤ)} {y : Contact d n → ℝ}
    {h : (Fin d → ℤ) → Terminal d n → ℝ} (H : IsCorrection Z y h) (t : ℝ) :
    IsCorrection Z (t • y) (t • h) where
  isCurrentField := by
    refine ⟨fun z => PriceN2.isZeroTotal_smul (H.isCurrentField.1 z) t, fun x => ?_⟩
    have h1 := H.isCurrentField.2 x
    rw [glueSum_eq] at h1 ⊢
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_add, h1, mul_zero]
  current_eq_zero z hz := by rw [Pi.smul_apply, H.current_eq_zero z hz, smul_zero]
  volt_eq_zero z hz := by
    change t • cellVolt y z = 0
    rw [H.volt_eq_zero z hz, smul_zero]

theorem IsCorrection.sum {Z : Set (Fin d → ℤ)} {ι : Type*} (s : Finset ι)
    {y : ι → Contact d n → ℝ} {h : ι → (Fin d → ℤ) → Terminal d n → ℝ}
    (H : ∀ i, IsCorrection Z (y i) (h i)) : IsCorrection Z (∑ i ∈ s, y i) (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCorrection.zero Z
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (H i).add ih

/-! ## Scaling of the local minimum -/

theorem loadCost_smul (F : Level d n S) (x : Sample d S)
    (hx : ∀ z, IsNetwork (F.field x z) ∧ IsIrreducible (F.field x z)) (s t : ℝ)
    (b : Vec d → BlockVec d) (y : Contact d n → ℝ) (h : (Fin d → ℤ) → Terminal d n → ℝ)
    (hh : ∀ z, IsZeroTotal (h z)) :
    loadCost F x s (fun z => t • b z) (t • y) (t • h) =
      ENNReal.ofReal (t ^ 2) * loadCost F x s b y h := by
  have h1 : ∀ z, loadPrice F x (fun z => t • b z) (t • y) (t • h) z =
      ENNReal.ofReal (t ^ 2) * loadPrice F x b y h z := fun z => by
    have e1 : cellFlatVolt (t • b (intVec z)).1 + cellVolt (t • y) z =
        t • (cellFlatVolt (b (intVec z)).1 + cellVolt y z) := by
      funext a
      simp only [cellFlatVolt, cellVolt, vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Prod.smul_fst, mul_add, Finset.mul_sum, mul_assoc]
    have e2 : (√F.U)⁻¹ • (flatCurrent (t • b (intVec z)).2 + (t • h) z) =
        t • ((√F.U)⁻¹ • (flatCurrent (b (intVec z)).2 + h z)) := by
      funext a
      simp only [Prod.smul_snd, flatCurrent_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [loadPrice, loadPrice, unitPrice, unitPrice, e1, e2,
      PriceN2.price_smul_pair (hx z).1 (hx z).2 t _ (PriceN2.isZeroTotal_smul
        (PriceN2.isZeroTotal_add (isZeroTotal_flatCurrent _) (hh z)) _),
      ENNReal.ofReal_mul (sq_nonneg t)]
  have h2 : ∀ z, ENNReal.ofReal (areaNormSq (cellVolt (t • y) z)) =
      ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (areaNormSq (cellVolt y z)) := fun z => by
    rw [← ENNReal.ofReal_mul (sq_nonneg t)]
    congr 1
    simp only [areaNormSq, cellVolt, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
      Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [loadCost, h1, h2, ENNReal.tsum_mul_left]
  ring

/-- The cost of a correction bounds the local minimum. -/
theorem localMin_le (F : Level d n S) (x : Sample d S) (r : ℝ) (x₀ : Vec d) (θ : Vec d → ℝ)
    (b : BlockVec d) {Γ : ℝ} {y : Contact d n → ℝ} {h : (Fin d → ℤ) → Terminal d n → ℝ}
    (hy : IsCorrection (cellsMeeting (ellipsoid x₀ ((Γ * r) • F.A))) y h) :
    localMin F x r x₀ θ b Γ ≤ (volume (ellipsoid x₀ (r • F.A)))⁻¹ *
      loadCost F x (F.U * r ^ 2)⁻¹ (fun z => θ z • b) y h := by
  unfold localMin
  gcongr
  exact (iInf_le _ y).trans ((iInf_le _ h).trans (iInf_le _ hy))

/-- The local minimum is homogeneous of degree two in the load; one inequality is enough. -/
theorem localMin_smul_le (F : Level d n S) (x : Sample d S)
    (hx : ∀ z, IsNetwork (F.field x z) ∧ IsIrreducible (F.field x z)) (r : ℝ) (x₀ : Vec d)
    (θ : Vec d → ℝ) (b : BlockVec d) (Γ t : ℝ) (ht : 0 < t) :
    localMin F x r x₀ θ (t • b) Γ ≤ ENNReal.ofReal (t ^ 2) * localMin F x r x₀ θ b Γ := by
  have h0 : ENNReal.ofReal (t ^ 2) ≠ 0 := by simpa using ht.ne'
  unfold localMin
  rw [mul_left_comm]
  gcongr
  simp only [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf fun y => le_iInf fun h => le_iInf fun hy => ?_
  refine ((iInf_le _ (t • y)).trans ((iInf_le _ (t • h)).trans (iInf_le _ (hy.smul t)))).trans ?_
  rw [← loadCost_smul F x hx _ _ _ _ _ hy.isCurrentField.1]
  simp only [smul_comm t]
  exact le_rfl

theorem localMin_zero_load (F : Level d n S) (x : Sample d S)
    (hx : ∀ z, IsNetwork (F.field x z) ∧ IsIrreducible (F.field x z)) (r : ℝ) (x₀ : Vec d)
    (θ : Vec d → ℝ) (Γ : ℝ) : localMin F x r x₀ θ 0 Γ = 0 := by
  have hz : IsZeroTotal (0 : Terminal d n → ℝ) := by simp [IsZeroTotal]
  have h := loadCost_smul F x hx (F.U * r ^ 2)⁻¹ 0 (fun _ => (0 : BlockVec d)) 0 0 fun z => hz
  simp only [smul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    ENNReal.ofReal_zero, zero_mul] at h
  refine nonpos_iff_eq_zero.1 ?_
  refine (localMin_le F x r x₀ θ 0 (IsCorrection.zero _)).trans ?_
  simp only [smul_zero]
  rw [h, mul_zero]

/-! ## The trial -/

/-- The cells within `k` cells of the support of `θ`. -/
def supportCells (k : ℕ) (θ : Vec d → ℝ) : Set (Fin d → ℤ) :=
  {z | ∃ z' ∈ cellsMeeting (tsupport θ), z ∈ latticeBox k z'}

theorem notMem_tsupport_of_notMem {k : ℕ} {θ : Vec d → ℝ} {z : Fin d → ℤ}
    (hz : z ∉ supportCells k θ) : intVec z ∉ tsupport θ := fun h => hz ⟨z, ⟨0, by
  intro i; norm_num, by simpa using h⟩, by
  simp only [latticeBox, Finset.mem_Icc, Pi.le_def]
  constructor <;> intro i <;> omega⟩

theorem CutData.load_eq_zero (X : CutData d n m) {y : Vec d} (hy : y ∉ tsupport X.θ)
    (k : Option (Fin m × Bool)) : X.load k y = 0 := by
  have h1 : X.θ y = 0 := image_eq_zero_of_notMem_tsupport hy
  have h2 : vecGrad X.θ y = 0 := by
    funext i
    rw [vecGrad, fderiv_of_notMem_tsupport (𝕜 := ℝ) hy]
    rfl
  cases k with
  | none => simp [CutData.load, h1]
  | some p => simp [CutData.load, CutData.termField, cutField, h2]

theorem areaNormSq_sum_le {ι : Type*} [Fintype ι] (f : ι → Terminal d n → ℝ) :
    areaNormSq (∑ i, f i) ≤ Fintype.card ι * ∑ i, areaNormSq (f i) := by
  simp only [areaNormSq, Real.norm_eq_abs, sq_abs, Finset.sum_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => f i a)
  rw [Finset.card_univ] at h
  rw [← Finset.mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (contactArea_pos d n).le

/-- The cost of the trial in one sample. The first sum is over the cells near the support of `θ`;
the loads with their corrections are the second sum. -/
theorem trial_cost_le (hLP : LocalPrices.Stmt) (hCC : CutCorrection.Stmt) (hd : 2 ≤ d) (m : ℕ)
    (c₁ : ℝ) (hc₁ : 1 ≤ c₁) : ∃ (k₀ : ℕ) (c : ℝ), 1 ≤ c ∧
    ∀ (n : ℕ) (S : Type) (F : Level d n S) (x : Sample d S) (H : (Fin d → ℤ) → ℝ), 1 ≤ F.U →
      (∀ z, 1 ≤ H z) → (∀ z, IsRegularCellMap F.U c₁ (H z) (F.field x z)) →
    ∀ X : CutData d n m, X.IsAdmissible → ∀ R : (Fin d → ℤ) → ℝ,
      (∀ z, 0 ≤ R z ∧ HasLipBound (X.residualMean z) (R z)) → ∀ (Z : Set (Fin d → ℤ))
      (y : Option (Fin m × Bool) → Contact d n → ℝ)
      (j : Option (Fin m × Bool) → (Fin d → ℤ) → Terminal d n → ℝ),
      (∀ k, IsCorrection Z (y k) (j k)) → supportCells k₀ X.θ ⊆ Z →
      IsCorrection Z (X.voltage X.meanPot + ∑ k, y k) (X.current + ∑ k, j k) ∧
      ∀ s : ℝ, loadCost F x s (fun p => X.θ p • (X.a, X.c)) (X.voltage X.meanPot + ∑ k, y k)
          (X.current + ∑ k, j k) ≤ ENNReal.ofReal c * (∑' z : supportCells k₀ X.θ,
          (ENNReal.ofReal (X.firstPrice F.U (F.field x z) z) +
            ENNReal.ofReal (X.localPrice F.U (F.field x z) z) +
            ENNReal.ofReal (H z ^ c * X.cellError z (R z)) + ENNReal.ofReal s *
              ENNReal.ofReal (areaNormSq (cellVolt (X.voltage X.meanPot) z))) +
          ∑ k, loadCost F x s (X.load k) (y k) (j k)) := by
  obtain ⟨c, hc, hP⟩ := trial_price_le hLP hCC hd m c₁ hc₁
  obtain ⟨cL, -, hL⟩ := hLP d c₁ (by omega) hc₁
  obtain ⟨k₀, hCC⟩ := hCC d hd
  let ι := Option (Fin m × Bool)
  let N : ℝ := Fintype.card (Option ι)
  have hN : (1 : ℝ) ≤ N := by
    exact Nat.one_le_cast.2 (Fintype.card_pos (α := Option ι))
  have hcard : (Fintype.card ι : ℝ) ≤ N := by
    simp only [N, Fintype.card_option]; push_cast; linarith
  refine ⟨k₀, c + N, by linarith, fun n S F x H hU hH hreg X hX R hR Z y j hy hZ => ?_⟩
  have h0 := ((hCC n m X hX).1 X.meanPot)
  have hj : ∀ k z, IsZeroTotal (j k z) := fun k z => (hy k).isCurrentField.1 z
  refine ⟨(h0.mono hZ).add (IsCorrection.sum _ hy), fun s => ?_⟩
  set T := supportCells k₀ X.θ with hT
  set C := ENNReal.ofReal (c + N) with hC
  let g : (Fin d → ℤ) → ℝ≥0∞ := fun z => ENNReal.ofReal (X.firstPrice F.U (F.field x z) z) +
    ENNReal.ofReal (X.localPrice F.U (F.field x z) z) +
    ENNReal.ofReal (H z ^ (c + N) * X.cellError z (R z))
  let q : (Fin d → ℤ) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (areaNormSq (cellVolt (X.voltage X.meanPot) z))
  have hnn : ∀ k z, 0 ≤ unitPrice F.U (F.field x z)
      (cellFlatVolt (X.load k (intVec z)).1 + cellVolt (y k) z)
      (flatCurrent (X.load k (intVec z)).2 + j k z) := fun k z =>
    unitPrice_nonneg (hreg z).isNetwork (hreg z).isIrreducible _ _
      (PriceN2.isZeroTotal_add (isZeroTotal_flatCurrent _) (hj k z))
  have hprice : ∀ z, loadPrice F x (fun p => X.θ p • (X.a, X.c)) (X.voltage X.meanPot + ∑ k, y k)
      (X.current + ∑ k, j k) z ≤
        C * (T.indicator g z + ∑ k, loadPrice F x (X.load k) (y k) (j k) z) := fun z => by
    have hsum : ∑ k, loadPrice F x (X.load k) (y k) (j k) z = ENNReal.ofReal (∑ k,
        unitPrice F.U (F.field x z) (cellFlatVolt (X.load k (intVec z)).1 + cellVolt (y k) z)
          (flatCurrent (X.load k (intVec z)).2 + j k z)) :=
      (ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k z).symm
    rw [hsum]
    by_cases hz : z ∈ T
    · rw [Set.indicator_of_mem hz]
      have h1 := hP n F.U (H z) hU (hH z) _ (hreg z) X hX z (R z) (hR z).1 (hR z).2 y j
        fun k => hj k z
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      rw [ENNReal.ofReal_mul (by linarith)]
      have hE : 0 ≤ X.cellError z (R z) := by
        have hcn : ∀ e : Terminal d n → ℝ, 0 ≤ currentNormSq e := fun e =>
          Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (contactArea_pos d n).le
        exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _)
          (vecNormSq_nonneg _)) (hcn _)) (Finset.sum_nonneg fun p _ => hcn _)) (hcn _))
          (sq_nonneg _)
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) ?_
      refine (ENNReal.ofReal_add_le.trans (add_le_add_left (ENNReal.ofReal_add_le.trans
        (add_le_add_left ENNReal.ofReal_add_le _)) _)).trans ?_
      have h2 : ENNReal.ofReal (H z ^ c * X.cellError z (R z)) ≤
          ENNReal.ofReal (H z ^ (c + N) * X.cellError z (R z)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (hH z) (by linarith)) hE)
      refine (add_le_add_right h2 _).trans (le_of_eq ?_)
      simp only [g]
      ring
    · rw [Set.indicator_of_notMem hz, zero_add, hC, ← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hz' := notMem_tsupport_of_notMem hz
      have hl : ∀ k, X.load k (intVec z) = 0 := X.load_eq_zero hz'
      have hθ : X.θ (intVec z) = 0 := image_eq_zero_of_notMem_tsupport hz'
      have hf : cellFlatVolt (0 : Vec d) = (0 : Terminal d n → ℝ) := by
        funext a; simp [cellFlatVolt, vecDot]
      have hc0 : flatCurrent (0 : Vec d) = (0 : Terminal d n → ℝ) := by
        funext a; simp [flatCurrent, vecDot]
      have e1 : cellVolt (X.voltage X.meanPot + ∑ k, y k) z = ∑ k, cellVolt (y k) z := by
        have := h0.volt_eq_zero z hz
        funext a
        have ha := congrFun this a
        simp only [cellVolt, Pi.add_apply, Finset.sum_apply, Pi.zero_apply] at ha ⊢
        rw [ha, zero_add]
      have e2 : (X.current + ∑ k, j k) z = ∑ k, j k z := by
        rw [Pi.add_apply, h0.current_eq_zero z hz, zero_add, Finset.sum_apply]
      simp only [hθ, zero_smul, hl, Prod.fst_zero, Prod.snd_zero, hf, hc0, zero_add, e1, e2]
      have hzt : IsZeroTotal (∑ k, j k z) := by
        simp only [IsZeroTotal, Finset.sum_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun k _ => hj k z
      have h1 := unitPrice_sum_le (by omega) (fun A hA => (hL n F.U (H z) hU (hH z) A hA).1)
        (hreg z) (fun k => cellVolt (y k) z) (fun k => j k z) hzt
      simp only [centeredPrice_of_isZeroTotal _ _ _ (hj _ z)] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun k _ =>
        unitPrice_nonneg (hreg z).isNetwork (hreg z).isIrreducible _ _ (hj k z)))
  have harea : ∀ z, ENNReal.ofReal (areaNormSq (cellVolt (X.voltage X.meanPot + ∑ k, y k) z)) ≤
      C * (T.indicator q z + ∑ k, ENNReal.ofReal (areaNormSq (cellVolt (y k) z))) := fun z => by
    let w : Option ι → Terminal d n → ℝ
      | none => cellVolt (X.voltage X.meanPot) z
      | some k => cellVolt (y k) z
    have e : cellVolt (X.voltage X.meanPot + ∑ k, y k) z =
        ∑ i : Option ι, w i := by
      rw [Fintype.sum_option w]
      funext a
      simp only [cellVolt, Pi.add_apply, Finset.sum_apply, w]
      rfl
    have h1 := areaNormSq_sum_le w
    rw [← e, Fintype.sum_option fun i => areaNormSq (w i)] at h1
    simp only [w] at h1
    have hq : T.indicator q z = q z := by
      by_cases hz : z ∈ T
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        simp only [q, h0.volt_eq_zero z hz]
        simp [areaNormSq]
    rw [hq, ← ENNReal.ofReal_sum_of_nonneg fun k _ => areaNormSq_nonneg _,
      ← ENNReal.ofReal_add (areaNormSq_nonneg _) (Finset.sum_nonneg fun k _ => areaNormSq_nonneg _),
      hC, ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul_of_nonneg_right ?_
      (add_nonneg (areaNormSq_nonneg _) (Finset.sum_nonneg fun k _ => areaNormSq_nonneg _))))
    change N ≤ c + N
    linarith
  have hs1 : ∑' z, ∑ k, loadPrice F x (X.load k) (y k) (j k) z =
      ∑ k, ∑' z, loadPrice F x (X.load k) (y k) (j k) z :=
    Summable.tsum_finsetSum fun k _ => ENNReal.summable
  have hs2 : ∑' z, ∑ k, ENNReal.ofReal (areaNormSq (cellVolt (y k) z)) =
      ∑ k, ∑' z, ENNReal.ofReal (areaNormSq (cellVolt (y k) z)) :=
    Summable.tsum_finsetSum fun k _ => ENNReal.summable
  calc loadCost F x s (fun p => X.θ p • (X.a, X.c)) (X.voltage X.meanPot + ∑ k, y k)
        (X.current + ∑ k, j k)
      ≤ ∑' z, C * (T.indicator g z + ∑ k, loadPrice F x (X.load k) (y k) (j k) z) +
        ENNReal.ofReal s * ∑' z, C * (T.indicator q z +
          ∑ k, ENNReal.ofReal (areaNormSq (cellVolt (y k) z))) := by
        rw [loadCost]
        exact add_le_add (ENNReal.tsum_le_tsum hprice)
          (mul_le_mul_right (ENNReal.tsum_le_tsum harea) _)
    _ = _ := by
        simp only [loadCost, ENNReal.tsum_mul_left, ENNReal.tsum_add, hs1, hs2,
          Finset.sum_add_distrib, ← Finset.mul_sum, ← tsum_subtype T, g, q]
        ring

end HDHC
