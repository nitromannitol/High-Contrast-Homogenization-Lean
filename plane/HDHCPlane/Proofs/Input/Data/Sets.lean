import HDHC.Bridge.Basic
import HDHCPlane.Proofs.Cube.Caccioppoli.Translate
import HDHCPlane.Proofs.Cube.DualCube.Multiscale
import HDHCPlane.Proofs.Cube.EllipseFacts
import HDHCPlane.Proofs.Input.Data.Matrix
import Homogenization.Sobolev.H1.BasicLemmas

/-!
# Ellipses, averages and shifts for `p:data`

Used by the proof of `HDHC.Plane.Data.Stmt`: the inclusions between ellipses about `y` and about the
nearest lattice point, the areas, and the change of variables `x ↦ x + n` in the norms and in the
equation.
-/

open MeasureTheory Matrix
open Homogenization (translateSet)
open scoped Pointwise

namespace HDHC.Plane.P6

variable {q : Mat 2} {Λ r : ℝ}

/-! ## Ellipses -/

theorem translateSet_ellipse (q : Mat 2) (z : Vec 2) (r : ℝ) :
    translateSet z (ellipse q 0 r) = ellipse q z r := by
  ext x
  rw [Homogenization.mem_translateSet_iff_sub_mem]
  change gaugeSq q (x - z - 0) < r ^ 2 ↔ gaugeSq q (x - z) < r ^ 2
  rw [sub_zero]

/-- `E_r(y) ⊆ E_s(z)` if `r + |𝐪⁻¹ (y - z)| ≤ s`. -/
theorem ellipse_subset_ellipse {y z : Vec 2} {s : ℝ} (hr : 0 ≤ r)
    (h : r + ‖WithLp.toLp 2 (q⁻¹ *ᵥ (y - z))‖ ≤ s) : ellipse q y r ⊆ ellipse q z s := by
  intro x hx
  rw [P3.mem_ellipse_iff q y x hr] at hx
  rw [P3.mem_ellipse_iff q z x ((add_nonneg hr (norm_nonneg _)).trans h)]
  have e : q⁻¹ *ᵥ (x - z) = q⁻¹ *ᵥ (x - y) + q⁻¹ *ᵥ (y - z) := by
    rw [← mulVec_add, sub_add_sub_cancel]
  rw [e, WithLp.toLp_add]
  refine (norm_add_le _ _).trans_lt ?_
  linarith

/-- `|𝐪⁻¹ (y - n)| ≤ 1` for the nearest lattice point `n`. -/
theorem norm_inv_sub_nearest_le (hq : IsShape q Λ) (y : Vec 2) :
    ‖WithLp.toLp 2 (q⁻¹ *ᵥ (y - intVec (nearest 1 y)))‖ ≤ 1 := by
  refine (P3.norm_inv_mulVec_le hq _).trans ?_
  have h : ∀ i, |y i - intVec (nearest 1 y) i| ≤ 1 / 2 := by
    intro i
    have e : intVec (nearest 1 y) i = (⌊y i + 1 / 2⌋ : ℝ) := by
      simp [nearest, intVec]
    have h1 := Int.floor_le (y i + 1 / 2)
    have h2 := Int.lt_floor_add_one (y i + 1 / 2)
    rw [e, abs_le]
    exact ⟨by linarith, by linarith⟩
  refine (abs_le_of_sq_le_sq' (b := 1) ?_ zero_le_one).2
  rw [one_pow, norm_toLp_sq]
  have h2 : ∀ i, (y - intVec (nearest 1 y)) i * (y - intVec (nearest 1 y)) i ≤ 1 / 2 := by
    intro i
    have h3 := abs_le.1 (h i)
    rw [Pi.sub_apply]
    nlinarith [h3.1, h3.2]
  rw [vecNormSq, vecDot, Fin.sum_univ_two]
  linarith [h2 0, h2 1]

theorem abs_sub_nearest_le (y : Vec 2) (i : Fin 2) :
    |y i - intVec (nearest 1 y) i| ≤ 1 / 2 := by
  have e : intVec (nearest 1 y) i = (⌊y i + 1 / 2⌋ : ℝ) := by
    simp [nearest, intVec]
  have h1 := Int.floor_le (y i + 1 / 2)
  have h2 := Int.lt_floor_add_one (y i + 1 / 2)
  rw [e, abs_le]
  exact ⟨by linarith, by linarith⟩

theorem volume_ellipse_ne_top (hq : IsShape q Λ) (y : Vec 2) (r : ℝ) :
    volume (ellipse q y r) ≠ ⊤ :=
  ((P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hq) y r).measure_lt_top).ne

theorem volume_real_ellipse (q : Mat 2) (y : Vec 2) (hr : 0 < r) :
    volume.real (ellipse q y r) = r ^ 2 * volume.real (ellipse q 0 1) := by
  have h1 : volume (ellipse q y r) = volume (ellipse q 0 r) := by
    rw [← translateSet_ellipse, Homogenization.volume_translateSet_eq]
  have h2 : ellipse q 0 r = r • ellipse q 0 1 := by
    have key : ∀ (t : ℝ) (v : Vec 2), gaugeSq q (t • v) = t ^ 2 * gaugeSq q v := by
      intro t v
      simp only [gaugeSq, matVecMul_eq_mulVec, mulVec_smul, vecNormSq, vecDot_eq_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    change gaugeSq q (x - 0) < r ^ 2 ↔ gaugeSq q (r⁻¹ • x - 0) < 1 ^ 2
    rw [sub_zero, sub_zero, key, one_pow, inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one]
  rw [measureReal_def, measureReal_def, h1, h2, Measure.addHaar_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), Module.finrank_fin_fun,
    abs_of_nonneg (by positivity)]

theorem volume_real_ellipse_pos (hq : IsShape q Λ) (y : Vec 2) (hr : 0 < r) :
    0 < volume.real (ellipse q y r) := by
  refine ENNReal.toReal_pos ?_ (volume_ellipse_ne_top hq y r)
  refine ((P1.isOpen_ellipse q y r).measure_pos volume ⟨y, ?_⟩).ne'
  change gaugeSq q (y - y) < r ^ 2
  rw [sub_self]
  simpa [gaugeSq, vecNormSq, vecDot, matVecMul] using pow_pos hr 2

/-- `E_r(y)` lies in the square of side `2 Λ r`. -/
theorem volume_real_ellipse_le (hq : IsShape q Λ) (hΛ : 0 ≤ Λ) (hr : 0 ≤ r) (y : Vec 2) :
    volume.real (ellipse q y r) ≤ (2 * Λ * r) ^ 2 := by
  have hsub : ellipse q y r ⊆
      Set.univ.pi fun i => Set.Icc (y i - Λ * r) (y i + Λ * r) := by
    intro x hx i _
    have h := abs_le.1 (P3.abs_sub_le_of_mem_ellipse hq hΛ hr hx i)
    constructor <;> linarith [h.1, h.2]
  have hfin : volume (Set.univ.pi fun i => Set.Icc (y i - Λ * r) (y i + Λ * r)) ≠ ⊤ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne
  refine (measureReal_mono hsub hfin).trans (le_of_eq ?_)
  have h0 : (0 : ℝ) ≤ 2 * Λ * r := by positivity
  have e : ∀ i : Fin 2, y i + Λ * r - (y i - Λ * r) = 2 * Λ * r := fun i => by ring
  rw [measureReal_def, volume_pi_pi]
  simp only [Real.volume_Icc, e, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal h0]

/-! ## Averages -/

/-- The average over a subset is at most the ratio of the areas times the average. -/
theorem volumeAverage_le_of_subset {U V : Set (Vec 2)} {F : Vec 2 → ℝ} {k : ℝ} (hUV : U ⊆ V)
    (hF : IntegrableOn F V) (h0 : ∀ᵐ x ∂volume.restrict V, 0 ≤ F x) (hU : 0 < volume.real U)
    (hk : 0 < k) (hvol : volume.real V = k * volume.real U) :
    volumeAverage U F ≤ k * volumeAverage V F := by
  have h1 : ∫ x in U, F x ≤ ∫ x in V, F x := setIntegral_mono_set hF h0 hUV.eventuallyLE
  rw [measureReal_def] at hU hvol
  rw [measureReal_def] at hvol
  unfold volumeAverage
  rw [hvol, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hU.le)

/-- `‖f - ⨍_U f‖_U ≤ k^{1/2} ‖f - ⨍_V f‖_V` for `U ⊆ V` with `|V| = k |U|`. -/
theorem oscNorm_le_of_subset {U V : Set (Vec 2)} {f : Vec 2 → ℝ} {k : ℝ} (hUV : U ⊆ V)
    (hV : volume V ≠ ⊤) (hf : MemLp f 2 (volume.restrict V)) (hU : 0 < volume.real U)
    (hk : 0 < k) (hvol : volume.real V = k * volume.real U) :
    oscNorm U f ≤ √k * oscNorm V f := by
  have : IsFiniteMeasure (volume.restrict V) := ⟨by
    rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  set c := volumeAverage V f with hc
  have hsub : MemLp (fun x => f x - c) 2 (volume.restrict V) := hf.sub (memLp_const c)
  have h1 : volumeAverage U (fun x => (f x - volumeAverage U f) ^ 2) ≤
      volumeAverage U fun x => (f x - c) ^ 2 :=
    P2.integralAverage_sq_sub_le (ne_top_of_le_ne_top hV (measure_mono hUV))
      (hf.mono_measure (Measure.restrict_mono hUV le_rfl)) c
  have h2 : volumeAverage U (fun x => (f x - c) ^ 2) ≤
      k * volumeAverage V fun x => (f x - c) ^ 2 :=
    volumeAverage_le_of_subset hUV hsub.integrable_sq (ae_of_all _ fun _ => sq_nonneg _) hU hk
      hvol
  unfold oscNorm l2Norm
  rw [← Real.sqrt_mul hk.le, ← hc]
  exact Real.sqrt_le_sqrt (h1.trans h2)

/-! ## Shifts -/

theorem translateCoeff_field_ae (n : Fin 2 → ℤ) (a : CoeffSpace 2) :
    (translateCoeff n a).field =ᵐ[volume] fun x => a.field (x + intVec n) :=
  translateField_ae n a.1

theorem translateCoeff_eq_shiftCoeff (n : Fin 2 → ℤ) (a : CoeffSpace 2) :
    translateCoeff n a = P2.shiftCoeff (intVec n) a := rfl

theorem translateCoeff_zero (a : CoeffSpace 2) : translateCoeff 0 a = a := by
  refine Subtype.ext (AEEqFun.ext ?_)
  have h0 : intVec (0 : Fin 2 → ℤ) = 0 := by
    funext i
    simp [intVec]
  filter_upwards [translateCoeff_field_ae 0 a] with x hx
  refine hx.trans ?_
  rw [h0, add_zero]
  rfl

theorem setIntegral_translate (z : Vec 2) (U : Set (Vec 2)) (F : Vec 2 → ℝ) :
    ∫ x in U, F (x + z) = ∫ x in translateSet z U, F x :=
  Homogenization.setIntegral_comp_addRight_translateSet z U F

theorem memLp_translate {E : Type*} [NormedAddCommGroup E] {z : Vec 2} {U : Set (Vec 2)}
    {f : Vec 2 → E} (hf : MemLp f 2 (volume.restrict (translateSet z U))) :
    MemLp (fun x => f (x + z)) 2 (volume.restrict U) :=
  hf.comp_measurePreserving
    (Homogenization.measurePreserving_addRight_restrict_translateSet z U)

/-- `w(· + z)` on `V`, for `w ∈ H¹(U)` and `z + V ⊆ U`. -/
noncomputable def shiftH1 {U V : Set (Vec 2)} (z : Vec 2) (w : H1Function U)
    (hV : IsOpen (translateSet z V)) (hVU : translateSet z V ⊆ U) : H1Function V :=
  H1Function.ofLib (Homogenization.H1Function.untranslate z (w.toLib.restrict hV hVU))

theorem shiftH1_grad {U V : Set (Vec 2)} (z : Vec 2) (w : H1Function U)
    (hV : IsOpen (translateSet z V)) (hVU : translateSet z V ⊆ U) :
    (shiftH1 z w hV hVU).grad = fun x => w.grad (x + z) := rfl

end HDHC.Plane.P6
