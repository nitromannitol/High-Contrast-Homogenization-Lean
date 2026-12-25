module

public import HDHC.Proofs.Compact.ErrorSetting
public import HDHC.Proofs.Compact.LocalPriceMeans
public import HDHC.Proofs.Three.WideStripSlope.Cost
public import HDHC.Proofs.Three.WideStripSlope.Pairs

/-!
# The cost of the pair of a smooth load in the strip

Helper of `WideStripSlope.Stmt`. The pair `(a(z_C) · x, face(B))` of a smooth load `(a, B)` in the
strip is the flat pair of the load plus the difference between the face fluxes of `B` and the flat
current of `B(z)`, which is supported on the cells near the faces.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff
open HDHC.X6 (nearCells nearCells_subset)
open HDHC.X7 (centeredPrice_sum_le centeredPrice_smul centeredPrice_zero
  centeredPrice_nonneg hasCost_of_ae)
open HDHC.X7.Slope (abs_sub_le_half_of_square)

namespace HDHC.H8

variable {d n : ℕ}

theorem centeredPrice_add_le [NeZero d] {A : CellMap d n} (hn : IsNetwork A)
    (hi : IsIrreducible A) (U : ℝ)
    (f₁ f₂ h₁ h₂ : Terminal d n → ℝ) :
    centeredPrice U A (f₁ + f₂) (h₁ + h₂) ≤
      2 * (centeredPrice U A f₁ h₁ + centeredPrice U A f₂ h₂) := by
  have h := centeredPrice_sum_le hn hi U (Finset.univ : Finset (Fin 2)) ![f₁, f₂] ![h₁, h₂]
  simpa [Fin.sum_univ_two] using h

/-- The difference between the face fluxes of `f` and the flat current of `f(z)`. -/
noncomputable def faceDiff (n : ℕ) (f : Vec d → Vec d) (z : Fin d → ℤ) : Terminal d n → ℝ :=
  fun a => faceFlux f z a - flatCurrent (f (intVec z)) a

theorem faceDiff_far {z₀ z : Fin d → ℤ} {L : ℕ} {w : ℝ} (hw : 0 ≤ w) (hz : z ∈ cubeCells z₀ L)
    (hz' : z ∉ nearCells z₀ L (6 * w + 1)) {f : Vec d → Vec d}
    (hf : ∀ y ∉ stripSet z₀ L w, f y = 0) : faceDiff n f z = 0 := by
  have h0 : ∀ y : Vec d, (∀ i, |y i - z i| ≤ 1 / 2) → f y = 0 := fun y hy =>
    hf y (notMem_stripSet_of_far hw hz hz' hy)
  funext a
  have h1 : f (intVec z) = 0 := h0 _ fun i => by simp [intVec]
  have h2 : ∫ t in closedCell d, vecDot (f (intVec z + squarePoint a t)) a.normal = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    rw [h0 _ (abs_sub_le_half_of_square z a ht)]
    simp [vecDot]
  rw [faceDiff, h1, faceFlux, h2, mul_zero]
  simp [flatCurrent, vecDot]

variable {S : Type} [MeasurableSpace S] {V : CellEnv d S} {F : Level d n S} {c : ℝ}
  {z₀ : Fin d → ℤ} {L : ℕ}

theorem cost_of_load [NeZero d] (hd : 1 ≤ d) (hF : IsLevel V c F) (hwm : Measurable V.weight)
    (hnet : HasNetworks V F) {w k : ℝ} (hw : 0 ≤ w) (hk : 0 ≤ k)
    (hprice : ∀ᵐ x ∂V.law, ∀ z, 1 ≤ V.weight (x z) ∧ ∀ (ℓ r : Terminal d n → ℝ) (b : ℝ),
      0 ≤ b → HasLipBound ℓ b → centeredPrice F.U (F.field x z) ℓ r ≤
        k * V.weight (x z) ^ k * (b ^ 2 + currentNormSq r))
    {b : Sample d S → Vec d → BlockVec d} (hbm : ∀ y, Measurable fun x => b x y)
    (hbs : ∀ x, ∀ y ∉ stripSet z₀ L w, b x y = 0)
    {y : Sample d S → Contact d n → ℝ} {j : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ}
    (hy : ∀ y', Measurable fun x => y x y') (hj : ∀ z a, Measurable fun x => j x z a)
    (hcor : ∀ᵐ x ∂V.law, IsCorrection (cubeCells z₀ L) (y x) (j x))
    {B Bf : ℝ≥0∞}
    (hB : ∫⁻ x, ∑ z ∈ cubeCells z₀ L, loadPrice F x (b x) (y x) (j x) z ∂V.law ≤ B)
    (hfm : ∀ z, Measurable fun x => ENNReal.ofReal
      (currentNormSq (faceDiff n (fun y' => (b x y').2) z)))
    (hBf : ∀ z, ∫⁻ x, ENNReal.ofReal (V.weight (x z) ^ k) *
      ENNReal.ofReal (currentNormSq (faceDiff n (fun y' => (b x y').2) z)) ∂V.law ≤ Bf)
    {t : ℝ} (ht : t ^ 2 = 1) {f g : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ}
    (hf : ∀ x z, f x z = t • cellFlatVolt (b x (intVec z)).1)
    (hg : ∀ x z, g x z = t • fun a => faceFlux (fun y' => (b x y').2) z a) :
    HasCost V F z₀ L (fun x z => f x z + cellVolt (t • y x) z) (fun x z => g x z + t • j x z)
      (2 * B + 2 * (((nearCells z₀ L (6 * w + 1)).card : ℝ≥0∞) *
        (ENNReal.ofReal k * Bf))) := by
  set P : Sample d S → ℝ≥0∞ := fun x =>
    ∑ z ∈ cubeCells z₀ L, loadPrice F x (b x) (y x) (j x) z with hP
  set Q : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun z x => ENNReal.ofReal (V.weight (x z) ^ k) *
    ENNReal.ofReal (currentNormSq (faceDiff n (fun y' => (b x y').2) z)) with hQ
  have hQm : ∀ z, Measurable (Q z) := fun z =>
    (((hwm.comp (measurable_pi_apply z)).pow_const k).ennreal_ofReal).mul (hfm z)
  have htot : ∀ᵐ x ∂V.law, ∀ z, IsZeroTotal (flatCurrent (b x (intVec z)).2 + j x z) := by
    filter_upwards [hcor] with x hx z
    have h1 : IsZeroTotal (flatCurrent (n := n) (b x (intVec z)).2) :=
      W8.isZeroTotal_flatCurrent _
    have h2 := hx.isCurrentField.1 z
    unfold IsZeroTotal at h1 h2 ⊢
    simp only [Pi.add_apply, Finset.sum_add_distrib, h1, h2, add_zero]
  have hPm : AEMeasurable P V.law := by
    refine Finset.aemeasurable_fun_sum _ fun z _ => ?_
    have hℓ : ∀ a, Measurable fun x =>
        (cellFlatVolt (b x (intVec z)).1 + cellVolt (y x) z : Terminal d n → ℝ) a := by
      intro a
      refine Measurable.add ?_ (hy _)
      unfold cellFlatVolt vecDot
      refine Finset.measurable_fun_sum _ fun i _ => Measurable.mul ?_ measurable_const
      exact (measurable_pi_apply i).comp (measurable_fst.comp (hbm (intVec z)))
    have hq : ∀ a, Measurable fun x =>
        (flatCurrent (b x (intVec z)).2 + j x z : Terminal d n → ℝ) a := by
      intro a
      refine Measurable.add ?_ (hj z a)
      unfold flatCurrent vecDot
      refine Measurable.const_mul (Finset.measurable_fun_sum _ fun i _ =>
        Measurable.mul ?_ measurable_const) _
      exact (measurable_pi_apply i).comp (measurable_snd.comp (hbm (intVec z)))
    have h := K9.aemeasurable_centered hd hF hwm z z 0 hℓ hq
    refine h.congr ?_
    filter_upwards [htot] with x hx
    rw [Real.rpow_zero, one_mul, centeredPrice_of_isZeroTotal _ _ _ (hx z), loadPrice]
  refine hasCost_of_ae (g := fun x => 2 * P x + 2 * ∑ z ∈ nearCells z₀ L (6 * w + 1),
    ENNReal.ofReal k * Q z x)
    ((hPm.const_mul 2).add (Measurable.aemeasurable
      ((Finset.measurable_fun_sum _ fun z _ => (hQm z).const_mul _).const_mul 2))) ?_ ?_
  · rw [lintegral_add_left' (hPm.const_mul 2), lintegral_const_mul'' _ hPm,
      lintegral_const_mul _ (Finset.measurable_fun_sum _ fun z _ => (hQm z).const_mul _),
      lintegral_finsetSum _ fun z _ => (hQm z).const_mul _]
    refine add_le_add (mul_le_mul_right hB _) (mul_le_mul_right ?_ _)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [lintegral_const_mul _ (hQm z)]
    exact mul_le_mul_right (hBf z) _
  · filter_upwards [hprice, hnet, htot] with x hx hxn hxt
    have hone : ∀ z ∈ cubeCells z₀ L, ENNReal.ofReal (centeredPrice F.U (F.field x z)
        (f x z + cellVolt (t • y x) z) (g x z + t • j x z)) ≤
          2 * loadPrice F x (b x) (y x) (j x) z +
            2 * (if z ∈ nearCells z₀ L (6 * w + 1) then ENNReal.ofReal k * Q z x else 0) := by
      intro z hz
      obtain ⟨hH, hpz⟩ := hx z
      obtain ⟨hn1, hi1⟩ := hxn z
      set e := faceDiff n (fun y' => (b x y').2) z with he
      set v1 : Terminal d n → ℝ := cellFlatVolt (b x (intVec z)).1 + cellVolt (y x) z with hv1
      set q1 : Terminal d n → ℝ := flatCurrent (b x (intVec z)).2 + j x z with hq1
      have e1 : f x z + cellVolt (t • y x) z = t • (v1 + 0) := by
        rw [hf, add_zero, hv1, smul_add]
        rfl
      have e2 : g x z + t • j x z = t • (q1 + e) := by
        rw [hg, hq1, ← smul_add]
        congr 1
        funext a
        simp only [Pi.add_apply, he, faceDiff]
        ring
      have hP1 : centeredPrice F.U (F.field x z) v1 q1 =
          unitPrice F.U (F.field x z) v1 q1 := centeredPrice_of_isZeroTotal _ _ _ (hxt z)
      have hle : centeredPrice F.U (F.field x z) (f x z + cellVolt (t • y x) z)
          (g x z + t • j x z) ≤ 2 * (unitPrice F.U (F.field x z) v1 q1 +
            centeredPrice F.U (F.field x z) 0 e) := by
        rw [e1, e2, centeredPrice_smul hn1 hi1, ht, one_mul, ← hP1]
        exact centeredPrice_add_le hn1 hi1 _ _ _ _ _
      have hP2 : centeredPrice F.U (F.field x z) 0 e ≤
          k * V.weight (x z) ^ k * currentNormSq e := by
        have h := hpz 0 e 0 le_rfl (fun a a' => by simp)
        simpa using h
      have hu0 : 0 ≤ unitPrice F.U (F.field x z) v1 q1 :=
        hP1 ▸ centeredPrice_nonneg hn1 hi1 _ _ _
      have hc0 : 0 ≤ centeredPrice F.U (F.field x z) 0 e := centeredPrice_nonneg hn1 hi1 _ _ _
      have hQ2 : ENNReal.ofReal (centeredPrice F.U (F.field x z) 0 e) ≤
          (if z ∈ nearCells z₀ L (6 * w + 1) then ENNReal.ofReal k * Q z x else 0) := by
        split_ifs with hnear
        · refine (ENNReal.ofReal_le_ofReal hP2).trans_eq ?_
          rw [ENNReal.ofReal_mul (mul_nonneg hk (Real.rpow_nonneg (by linarith) _)),
            ENNReal.ofReal_mul hk, hQ, mul_assoc]
        · have h0 : e = 0 := faceDiff_far hw hz hnear fun y' hy' => by
            rw [hbs x y' hy']
            rfl
          rw [h0, centeredPrice_zero, ENNReal.ofReal_zero]
      refine (ENNReal.ofReal_le_ofReal hle).trans ?_
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add hu0 hc0, mul_add,
        ENNReal.ofReal_ofNat]
      exact add_le_add (le_of_eq rfl) (mul_le_mul_right hQ2 _)
    refine (Finset.sum_le_sum hone).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 (nearCells_subset _ _ _)]

end HDHC.H8
