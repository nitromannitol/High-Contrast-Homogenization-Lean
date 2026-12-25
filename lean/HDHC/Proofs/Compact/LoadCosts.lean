module

public import HDHC.Defs.Compact.Decay
public import HDHC.Defs.Compact.Patches
public import HDHC.Defs.Cube.Sanity
public import HDHC.Proofs.Compact.RadiusCovering.Cost
public import HDHC.Proofs.Cube.PriceForm
public import HDHC.Proofs.Exterior.Levels
public import HDHC.Proofs.Walk.GlobalNetwork.Glue
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The cost of a corrected load: the mass bounds the area, and measurability

Items 3, 5 and the area term.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CubeQ1
open scoped ENNReal

namespace HDHC

namespace TrialLoad

variable {d n : ℕ}

/-- A terminal is a place on a face and a side. -/
def terminalEquiv (d n : ℕ) : FacePlace d n × Bool ≃ Terminal d n where
  toFun p := ⟨p.1.1, p.2, p.1.2⟩
  invFun a := (⟨a.dir, a.idx⟩, a.positive)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every contact belongs to two cells. -/
theorem tsum_glue (g : Contact d n → ℝ≥0∞) :
    ∑' z, ∑ a : Terminal d n, g (glue z a) = 2 * ∑' z, ∑ s : FacePlace d n, g (z, s) := by
  have h1 : ∀ z, ∑ a : Terminal d n, g (glue z a) =
      ∑ s : FacePlace d n, g (z, s) + ∑ s : FacePlace d n, g (z - Pi.single s.1 1, s) := fun z => by
    rw [← (terminalEquiv d n).sum_comp, Fintype.sum_prod_type_right, Fintype.sum_bool]
    rfl
  have h2 : ∀ s : FacePlace d n, ∑' z : Fin d → ℤ, g (z - Pi.single s.1 1, s) =
      ∑' z, g (z, s) := fun s =>
    (Equiv.subRight (Pi.single s.1 1 : Fin d → ℤ)).tsum_eq fun z => g (z, s)
  have h3 : ∑' z, ∑ s : FacePlace d n, g (z, s) = ∑ s : FacePlace d n, ∑' z, g (z, s) :=
    Summable.tsum_finsetSum fun _ _ => ENNReal.summable
  have h4 : ∑' z : Fin d → ℤ, ∑ s : FacePlace d n, g (z - Pi.single s.1 1, s) =
      ∑ s : FacePlace d n, ∑' z : Fin d → ℤ, g (z - Pi.single s.1 1, s) :=
    Summable.tsum_finsetSum fun _ _ => ENNReal.summable
  simp only [h1]
  rw [ENNReal.tsum_add, h4, Finset.sum_congr rfl fun s _ => h2 s, ← h3, two_mul]

/-- The cost with the area term is at most twice the cost with the mass, if the mass is at least the
area and the weights are at least one. -/
theorem loadCost_le_massCost {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {F : Level d n S}
    {m : Contact d n → ℝ} (hm : ∀ y, contactArea d n ≤ m y) {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    {x : Sample d S} (hx : ∀ z, 1 ≤ V.weight (x z)) (b : Vec d → BlockVec d) (y : Contact d n → ℝ)
    (h : (Fin d → ℤ) → Terminal d n → ℝ) :
    loadCost F x t⁻¹ b y h ≤ 2 * massCost V F m t a x b y h := by
  have hw : ∀ z, 1 ≤ ENNReal.ofReal (V.weight (x z) ^ a) := fun z => by
    rw [ENNReal.one_le_ofReal]
    exact Real.one_le_rpow (hx z) ha
  have h1 : ∑' z, ENNReal.ofReal (areaNormSq (cellVolt y z)) =
      2 * ∑' z, ENNReal.ofReal (faceSum z fun y' => contactArea d n * y y' ^ 2) := by
    have e1 : ∀ z, ENNReal.ofReal (areaNormSq (cellVolt y z)) =
        ∑ a : Terminal d n, ENNReal.ofReal (contactArea d n * y (glue z a) ^ 2) := fun z => by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ =>
        mul_nonneg (contactArea_pos d n).le (sq_nonneg _)]
      simp only [areaNormSq, cellVolt, Real.norm_eq_abs, sq_abs]
    have e2 : ∀ z, ENNReal.ofReal (faceSum z fun y' => contactArea d n * y y' ^ 2) =
        ∑ s : FacePlace d n, ENNReal.ofReal (contactArea d n * y (z, s) ^ 2) := fun z => by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ =>
        mul_nonneg (contactArea_pos d n).le (sq_nonneg _)]
      rfl
    simp only [e1, e2]
    exact tsum_glue fun x => ENNReal.ofReal (contactArea d n * y x ^ 2)
  rw [loadCost, h1, massCost, mul_left_comm, ← ENNReal.tsum_mul_left (a := ENNReal.ofReal t⁻¹)]
  have h2 : ∑' z, loadPrice F x b y h z ≤ 2 * ∑' z, loadPrice F x b y h z := by
    rw [two_mul]; exact le_self_add
  refine (add_le_add_left h2 _).trans ?_
  rw [← mul_add, ← ENNReal.tsum_add]
  gcongr with z
  refine le_trans ?_ (le_mul_of_one_le_left bot_le (hw z))
  gcongr
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 ht.le)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ht.le))
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hm _) (sq_nonneg _)

theorem aemeasurable_loadCost {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ}
    {F : Level d n S} (hF : IsLevel V c F) (s : ℝ) {b : Sample d S → Vec d → BlockVec d}
    {y : Sample d S → Contact d n → ℝ} {h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ}
    (hb : ∀ p, Measurable fun x => b x p) (hy : ∀ a, Measurable fun x => y x a)
    (hh : ∀ z a, Measurable fun x => h x z a)
    (hz : ∀ᵐ x ∂V.law, ∀ z, IsZeroTotal (h x z)) :
    AEMeasurable (fun x => loadCost F x s (b x) (y x) (h x)) V.law := by
  have hU : 0 < √F.U := Real.sqrt_pos.2 (by linarith [hF.one_le])
  have hfl : ∀ (z : Fin d → ℤ) (a : Terminal d n),
      Measurable fun x => cellFlatVolt (b x (intVec z)).1 a := fun z a => by
    have : Continuous fun v : Vec d => cellFlatVolt v a := by
      unfold cellFlatVolt vecDot; fun_prop
    exact this.measurable.comp (hb _).fst
  have hfc : ∀ (z : Fin d → ℤ) (a : Terminal d n),
      Measurable fun x => flatCurrent (b x (intVec z)).2 a := fun z a => by
    have : Continuous fun v : Vec d => flatCurrent v a := by
      unfold flatCurrent vecDot; fun_prop
    exact this.measurable.comp (hb _).snd
  have hprice : ∀ z, AEMeasurable (fun x => loadPrice F x (b x) (y x) (h x) z) V.law := fun z => by
    let q : Sample d S → (Terminal d n → ℝ) × (Terminal d n → ℝ) := fun x =>
      (cellFlatVolt (b x (intVec z)).1 + cellVolt (y x) z,
        (√F.U)⁻¹ • (flatCurrent (b x (intVec z)).2 + h x z))
    have hq : Measurable fun x => priceForm (F.field x z) (q x) (q x) := by
      have hA : ∀ i j, Measurable fun x : Sample d S => F.field x z i j := fun i j =>
        ((hF.measurable_net i j).comp (measurable_pi_apply z)).const_mul _
      have q1 : ∀ a, Measurable fun x => (q x).1 a := fun a => (hfl z a).add (hy _)
      have q2 : ∀ a, Measurable fun x => (q x).2 a := fun a =>
        ((hfc z a).add (hh z a)).const_mul _
      exact measurable_priceForm hA q1 q2 q1 q2
    refine ⟨fun x => ENNReal.ofReal (priceForm (F.field x z) (q x) (q x)), hq.ennreal_ofReal, ?_⟩
    filter_upwards [hF.isNetwork, hz] with x hx hzx
    have hn : IsNetwork (F.field x z) := (hx z).1.smul (inv_nonneg.2 hU.le)
    have hi : IsIrreducible (F.field x z) :=
      CompactK2.isIrreducible_smul (hx z).2 (inv_ne_zero hU.ne')
    rw [loadPrice, unitPrice, price_eq_priceForm hn hi _ (PriceN2.isZeroTotal_smul
      (PriceN2.isZeroTotal_add (isZeroTotal_flatCurrent _) (hzx z)) _)]
  have harea : ∀ z, Measurable fun x =>
      ENNReal.ofReal (areaNormSq (cellVolt (y x) z)) := fun z => by
    refine Measurable.ennreal_ofReal ?_
    simp only [areaNormSq, cellVolt, Real.norm_eq_abs, sq_abs]
    exact Finset.measurable_fun_sum _ fun a _ => ((hy _).pow_const 2).const_mul _
  unfold loadCost
  exact (AEMeasurable.tsum hprice).add
    ((Measurable.tsum harea).const_mul _).aemeasurable

end TrialLoad

end HDHC
