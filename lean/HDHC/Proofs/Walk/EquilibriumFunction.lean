module

public import HDHC.Statements.Walk.EquilibriumFunction
public import HDHC.Proofs.Walk.EquilibriumFunction.RegularNetwork
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Equilibrium functions

Proof of `EquilibriumFunction.Stmt`: On `D₀ \ D` the equation is a finite linear system; its matrix
is invertible because only constants have zero energy, so Cramer's rule gives the solution and its
measurability. The bounds `0 ≤ h ≤ 1` are the maximum principle.
-/

public section

open scoped ENNReal NNReal

namespace HDHC

namespace W3

variable {ι V Ω : Type*} [MeasurableSpace Ω]

theorem measurable_det {Y : Type*} [Fintype Y] [DecidableEq Y] {M : Ω → Matrix Y Y ℝ}
    (hM : ∀ i j, Measurable fun ω => M ω i j) : Measurable fun ω => (M ω).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hM _ _)

theorem measurable_inv_mulVec {Y : Type*} [Fintype Y] [DecidableEq Y] {M : Ω → Matrix Y Y ℝ}
    {b : Ω → Y → ℝ} (hM : ∀ i j, Measurable fun ω => M ω i j)
    (hb : ∀ i, Measurable fun ω => b ω i) (y : Y) :
    Measurable fun ω => ((M ω)⁻¹.mulVec (b ω)) y := by
  simp only [Matrix.mulVec, dotProduct, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv']
  refine Finset.measurable_sum _ fun j _ => ((measurable_det hM).inv.mul ?_).mul (hb j)
  simp only [Matrix.adjugate_apply]
  refine measurable_det fun k l => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact measurable_const
  · exact hM k l

/-- `𝖠δ_y(x)` is a measurable function of the parameter. -/
theorem measurable_op_single [Countable ι] [Countable V] [DecidableEq V] (L : Ω → RateNetwork ι V)
    (hL : ∀ ω, (L ω).IsRegular) (hm : ∀ c x y, Measurable fun ω => (L ω).rate c x y) (x y : V) :
    Measurable fun ω => (L ω).op (Pi.single y 1) x := by
  have h : (fun ω => (L ω).op (Pi.single y 1) x) = fun ω =>
      (Pi.single (M := fun _ => ℝ) y 1) x * ((L ω).totalRate x).toReal -
        (∑' c, ((L ω).rate c x y : ℝ≥0∞)).toReal := by
    funext ω
    set S := outSet (hL ω) x with hS
    have h1 : (L ω).totalRate x = ∑ e ∈ S, ((L ω).rate e.1 x e.2 : ℝ≥0∞) :=
      tsum_eq_sum fun e he => by rw [rate_eq_zero_of_notMem_outSet (hL ω) he, ENNReal.coe_zero]
    have h2 : ∑' c, ((L ω).rate c x y : ℝ≥0∞) =
        ∑ e ∈ S, if e.2 = y then ((L ω).rate e.1 x e.2 : ℝ≥0∞) else 0 := by
      have : ∑' c, ((L ω).rate c x y : ℝ≥0∞) =
          ∑' e : ι × V, if e.2 = y then ((L ω).rate e.1 x e.2 : ℝ≥0∞) else 0 := by
        rw [ENNReal.tsum_prod']
        refine tsum_congr fun c => ?_
        rw [tsum_eq_single y fun z hz => by simp [hz]]
        simp
      rw [this]
      exact tsum_eq_sum fun e he => by simp [rate_eq_zero_of_notMem_outSet (hL ω) he]
    rw [op_eq_sum (hL ω), h1, h2, ENNReal.toReal_sum (fun _ _ => ENNReal.coe_ne_top),
      ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp), Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e.2 = y
    · simp [he, mul_sub, mul_comm]
    · simp [he, mul_comm]
  rw [h]
  have htot : Measurable fun ω => (L ω).totalRate x :=
    Measurable.tsum fun e => (hm e.1 x e.2).coe_nnreal_ennreal
  exact (measurable_const.mul htot.ennreal_toReal).sub
    (Measurable.tsum fun c => (hm c x y).coe_nnreal_ennreal).ennreal_toReal

end W3

open W3 in
theorem EquilibriumFunction.proof : EquilibriumFunction.Stmt := by
  classical
  intro ι V Ω _ _ _ _ L hL hconst hm D D₀ hD hD₀
  set Y : Finset V := (hD₀.sdiff (t := D)).toFinset with hY
  set F₁ : Finset V := (hD₀.subset hD).toFinset with hF₁
  have hmemY : ∀ x, x ∈ Y ↔ x ∈ D₀ ∧ x ∉ D := fun x => by simp [hY]
  have hmemF : ∀ x, x ∈ F₁ ↔ x ∈ D := fun x => by simp [hF₁]
  let M : Ω → Matrix Y Y ℝ := fun ω x y => (L ω).op (Pi.single (y : V) 1) x
  let b : Ω → Y → ℝ := fun ω x => -∑ y ∈ F₁, (L ω).op (Pi.single y 1) x
  let u : Ω → Y → ℝ := fun ω => (M ω)⁻¹.mulVec (b ω)
  let h : Ω → V → ℝ := fun ω x =>
    if hx : x ∈ Y then u ω ⟨x, hx⟩ else if x ∈ D then 1 else 0
  -- uniqueness for the homogeneous problem
  have hzero : ∀ ω (v : V → ℝ), (∀ x ∉ Y, v x = 0) → (∀ x ∈ Y, (L ω).op v x = 0) → v = 0 := by
    intro ω v hv h0
    refine eq_zero_of_sum_mul_op_nonpos (hL ω) (hconst ω) hv (le_of_eq ?_)
    exact Finset.sum_eq_zero fun x hx => by rw [h0 x hx, mul_zero]
  -- a function supported in `Y` as a sum of point masses
  have hext : ∀ (w : Y → ℝ), (fun z => ∑ y : Y, w y * (Pi.single (y : V) 1 : V → ℝ) z) =
      fun z => if hz : z ∈ Y then w ⟨z, hz⟩ else 0 := by
    intro w
    funext z
    split_ifs with hz
    · rw [Finset.sum_eq_single ⟨z, hz⟩]
      · simp
      · rintro ⟨y, hy⟩ _ hne
        rw [Pi.single_eq_of_ne (fun h => hne (Subtype.ext h.symm)), mul_zero]
      · simp
    · refine Finset.sum_eq_zero fun y _ => ?_
      rw [Pi.single_eq_of_ne (fun h : z = y => hz (h ▸ y.2)), mul_zero]
  have hMmul : ∀ ω (w : Y → ℝ) (x : Y),
      (M ω).mulVec w x = (L ω).op (fun z => if hz : z ∈ Y then w ⟨z, hz⟩ else 0) x := by
    intro ω w x
    rw [← hext, op_sum (hL ω)]
    exact Finset.sum_congr rfl fun y _ => by rw [op_const_mul (hL ω), mul_comm]
  have hdet : ∀ ω, IsUnit (M ω).det := by
    intro ω
    rw [isUnit_iff_ne_zero]
    intro hd
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    refine hw0 (funext fun y => ?_)
    have := hzero ω (fun z => if hz : z ∈ Y then w ⟨z, hz⟩ else 0) (fun z hz => dite_eq_right hz)
      fun x hx => by rw [← hMmul ω w ⟨x, hx⟩, hw, Pi.zero_apply]
    simpa [y.2] using congrFun this y
  have hDne : ∀ x, x ∈ D → x ∉ Y := fun x hx hxY => ((hmemY x).1 hxY).2 hx
  have h1 : ∀ ω, ∀ x ∈ D, h ω x = 1 := fun ω x hx => by simp [h, hDne x hx, hx]
  have h0 : ∀ ω, ∀ x ∉ D₀, h ω x = 0 := fun ω x hx => by
    simp [h, mt (fun hy => ((hmemY x).1 hy).1) hx, mt (fun hd => hD hd) hx]
  have hharm : ∀ ω, ∀ x ∈ D₀ \ D, (L ω).op (h ω) x = 0 := by
    intro ω x hx
    have hxY : x ∈ Y := (hmemY x).2 hx
    have hsplit : h ω = (fun z => ∑ y ∈ F₁, (Pi.single y 1 : V → ℝ) z) +
        fun z => if hz : z ∈ Y then u ω ⟨z, hz⟩ else 0 := by
      funext z
      simp only [h, Pi.add_apply, Finset.sum_pi_single, hmemF]
      by_cases hz : z ∈ Y
      · rw [dite_eq_left hz, dite_eq_left hz, ite_eq_right ((hmemY z).1 hz).2, zero_add]
      · rw [dite_eq_right hz, dite_eq_right hz, add_zero]
    have hMu : (M ω).mulVec (u ω) = b ω := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hdet ω), Matrix.one_mulVec]
    rw [hsplit, op_add (hL ω), op_sum (hL ω), ← hMmul ω (u ω) ⟨x, hxY⟩, hMu]
    exact add_neg_cancel _
  -- the signs
  have hle1 : ∀ ω x, h ω x ≤ 1 := by
    intro ω x
    have := le_zero_of_op_nonpos (hL ω) (hconst ω) (v := h ω - fun _ => 1) (F := Y)
      (fun y hy => by
        by_cases hyD : y ∈ D
        · simp [h1 ω y hyD]
        · have : y ∉ D₀ := fun hy0 => hy ((hmemY y).2 ⟨hy0, hyD⟩)
          simp [h0 ω y this])
      (fun y hy => by
        have hyY : y ∈ D₀ \ D := by
          have hy' : 1 < h ω y := by simpa using hy
          refine ⟨by_contra fun hn => ?_, fun hn => ?_⟩
          · rw [h0 ω y hn] at hy'; linarith only [hy']
          · rw [h1 ω y hn] at hy'; linarith only [hy']
        rw [op_sub (hL ω), hharm ω y hyY, op_eq_sum (hL ω)]
        simp) x
    simpa using this
  have hge0 : ∀ ω x, 0 ≤ h ω x := by
    intro ω x
    have := le_zero_of_op_nonpos (hL ω) (hconst ω) (v := fun y => (-1) * h ω y) (F := Y)
      (fun y hy => by
        by_cases hyD : y ∈ D
        · simp [h1 ω y hyD]
        · have : y ∉ D₀ := fun hy0 => hy ((hmemY y).2 ⟨hy0, hyD⟩)
          simp [h0 ω y this])
      (fun y hy => by
        have hyY : y ∈ D₀ \ D := by
          have hy' : h ω y < 0 := by linarith only [hy]
          refine ⟨by_contra fun hn => ?_, fun hn => ?_⟩
          · rw [h0 ω y hn] at hy'; exact lt_irrefl _ hy'
          · rw [h1 ω y hn] at hy'; linarith only [hy']
        rw [op_const_mul (hL ω), hharm ω y hyY, mul_zero]) x
    linarith only [this]
  refine ⟨h, fun x => ?_, fun ω => ⟨⟨h1 ω, h0 ω, hharm ω⟩, fun g g1 g0 gh => ?_, fun x =>
    ⟨hge0 ω x, hle1 ω x, ?_⟩⟩⟩
  · by_cases hx : x ∈ Y
    · simp only [h, dite_eq_left hx]
      exact measurable_inv_mulVec (M := M) (b := b)
        (fun _ _ => measurable_op_single L hL hm _ _)
        (fun _ => (Finset.measurable_sum _ fun _ _ => measurable_op_single L hL hm _ _).neg) _
    · simp only [h, dite_eq_right hx]
      exact measurable_const
  · have := hzero ω (g - h ω) (fun x hx => by
        rw [Pi.sub_apply, sub_eq_zero]
        by_cases hxD : x ∈ D
        · rw [g1 x hxD, h1 ω x hxD]
        · have : x ∉ D₀ := fun hx0 => hx ((hmemY x).2 ⟨hx0, hxD⟩)
          rw [g0 x this, h0 ω x this])
      (fun x hx => by
        rw [op_sub (hL ω), gh x ((hmemY x).1 hx), hharm ω x ((hmemY x).1 hx), sub_zero])
    exact sub_eq_zero.1 this
  · rcases (hge0 ω x).eq_or_lt with h' | h'
    · rw [← h', zero_mul]
    refine mul_nonneg h'.le ?_
    by_cases hxD : x ∈ D
    · rw [op_eq_sum (hL ω), h1 ω x hxD]
      exact Finset.sum_nonneg fun e _ =>
        mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2 (hle1 ω e.2))
    · have hx0 : x ∈ D₀ := by_contra fun hn => by
        rw [h0 ω x hn] at h'; exact lt_irrefl _ h'
      rw [hharm ω x ⟨hx0, hxD⟩]

end HDHC
