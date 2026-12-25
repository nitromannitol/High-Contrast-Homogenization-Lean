module

public import HDHC.Defs.Compact.SanityCarrier
public import HDHC.Defs.Network.Facts
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Ellipsoids, the cells that they meet, and the field of a level

Helpers for `LocalMinimum.Stmt`, `FlatPriceMoments.Stmt` and `PreliminaryMoments.Stmt`, of use for
every packet of Sections 7-8: the volume of an ellipsoid, the finiteness of `Cells(D)`, the count of
lattice points by volumes, and the networks of a level.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.LocalMin

variable {d n : ℕ}

theorem vecNormSq_eq_norm_sq (w : Vec d) : vecNormSq w = ‖WithLp.toLp 2 w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [vecNormSq, vecDot, Real.norm_eq_abs, sq, abs_mul_abs_self]

theorem vecNormSq_nonneg (w : Vec d) : 0 ≤ vecNormSq w := by
  rw [vecNormSq_eq_norm_sq]
  positivity

theorem sqrt_vecNormSq (w : Vec d) : √(vecNormSq w) = ‖WithLp.toLp 2 w‖ := by
  rw [vecNormSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem sqrt_vecNormSq_add_le (v w : Vec d) :
    √(vecNormSq (v + w)) ≤ √(vecNormSq v) + √(vecNormSq w) := by
  simp only [sqrt_vecNormSq, WithLp.toLp_add]
  exact norm_add_le _ _

theorem abs_apply_le_sqrt_vecNormSq (w : Vec d) (i : Fin d) : |w i| ≤ √(vecNormSq w) := by
  refine Real.abs_le_sqrt ?_
  simp only [vecNormSq, vecDot, sq]
  exact Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- The unit cell, half open. -/
def halfCell (d : ℕ) : Set (Vec d) := Set.univ.pi fun _ => Set.Ico (-(1 / 2)) (1 / 2)

theorem measurableSet_halfCell : MeasurableSet (halfCell d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem volume_halfCell : volume (halfCell d) = 1 := by
  rw [halfCell, volume_pi_pi]
  norm_num

theorem sqrt_vecNormSq_le_of_mem_halfCell {u : Vec d} (hu : u ∈ halfCell d) :
    √(vecNormSq u) ≤ √d / 2 := by
  have h : vecNormSq u ≤ d / 4 := by
    have h1 : ∀ i, u i * u i ≤ 1 / 4 := fun i => by
      have := hu i (Set.mem_univ i)
      nlinarith [this.1, this.2]
    change ∑ i, u i * u i ≤ _
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
  rw [Real.sqrt_div (Nat.cast_nonneg d), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq zero_le_two]

/-- Lattice points are counted by volumes: the images of their cells are disjoint. -/
theorem card_mul_det_le (s : Finset (Fin d → ℤ)) (T : Mat d) (c : Vec d) {E : Set (Vec d)}
    (h : ∀ k ∈ s, ∀ u ∈ halfCell d, c + T *ᵥ (intVec k + u) ∈ E) :
    (s.card : ℝ≥0∞) * ENNReal.ofReal |T.det| ≤ volume E := by
  by_cases hT : T.det = 0
  · simp [hT]
  have hinj : Function.Injective fun u : Vec d => T *ᵥ u :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (Ne.isUnit hT))
  set f : (Fin d → ℤ) → Set (Vec d) := fun k =>
    (fun u => c + T *ᵥ (intVec k + u)) '' halfCell d with hf
  have hvol : ∀ k, volume (f k) = ENNReal.ofReal |T.det| := by
    intro k
    have e : f k = (fun y => -(c + T *ᵥ intVec k) + y) ⁻¹' (Matrix.toLin' T '' halfCell d) := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, by simp [Matrix.toLin'_apply, mulVec_add]⟩
      · rintro ⟨u, hu, hy⟩
        refine ⟨u, hu, ?_⟩
        simp only [Matrix.toLin'_apply] at hy
        simp only [mulVec_add]
        rw [hy, ← add_assoc, add_neg_cancel_left]
    rw [e, measure_preimage_add, Measure.addHaar_image_linearMap, LinearMap.det_toLin',
      volume_halfCell, mul_one]
  have hmeas : ∀ k, MeasurableSet (f k) := fun k =>
    measurableSet_halfCell.image_of_continuousOn_injOn
      (Continuous.continuousOn (by fun_prop))
      (fun u _ v _ huv => add_left_cancel (hinj (add_left_cancel huv)))
  have hdisj : (s : Set (Fin d → ℤ)).PairwiseDisjoint f := by
    intro k _ k' _ hk
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨u, hu, rfl⟩ ⟨v, hv, hy⟩
    have h1 := hinj (add_left_cancel hy)
    refine hk (funext fun i => ?_)
    have h2 := congrFun h1 i
    simp only [Pi.add_apply, intVec] at h2
    have hu' := hu i (Set.mem_univ i)
    have hv' := hv i (Set.mem_univ i)
    have h3 : ((k i - k' i : ℤ) : ℝ) < 1 := by
      push_cast
      linarith [hu'.1, hv'.2]
    have h4 : (-1 : ℝ) < ((k i - k' i : ℤ) : ℝ) := by
      push_cast
      linarith [hu'.2, hv'.1]
    have h5 : k i - k' i < 1 := by exact_mod_cast h3
    have h6 : -1 < k i - k' i := by exact_mod_cast h4
    omega
  calc (s.card : ℝ≥0∞) * ENNReal.ofReal |T.det| = ∑ k ∈ s, volume (f k) := by
        rw [Finset.sum_congr rfl fun k _ => hvol k, Finset.sum_const, nsmul_eq_mul]
    _ = volume (⋃ k ∈ s, f k) := (measure_biUnion_finset hdisj fun k _ => hmeas k).symm
    _ ≤ volume E := by
        refine measure_mono (Set.iUnion₂_subset fun k hk => ?_)
        rintro _ ⟨u, hu, rfl⟩
        exact h k hk u hu

/-! ## Ellipsoids -/

theorem volume_ellipsoid (x₀ : Vec d) (L : Mat d) :
    volume (ellipsoid x₀ L) =
      ENNReal.ofReal |L.det| * volume {w : Vec d | vecNormSq w < 1} := by
  have h1 : ellipsoid x₀ L =
      (fun y => -x₀ + y) ⁻¹' (Matrix.toLin' L '' {w | vecNormSq w < 1}) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, by simp [Matrix.toLin'_apply]⟩
    · rintro ⟨w, hw, h⟩
      refine ⟨w, hw, ?_⟩
      rw [Matrix.toLin'_apply] at h
      rw [h, add_neg_cancel_left]
  rw [h1, measure_preimage_add, Measure.addHaar_image_linearMap, LinearMap.det_toLin']

theorem volume_ellipsoid_radius (x₀ x₁ : Vec d) (L : Mat d) {t : ℝ} (ht : 0 ≤ t) :
    volume (ellipsoid x₀ (t • L)) = ENNReal.ofReal (t ^ d) * volume (ellipsoid x₁ L) := by
  rw [volume_ellipsoid, volume_ellipsoid x₁, det_smul, Fintype.card_fin, abs_mul,
    abs_of_nonneg (pow_nonneg ht d), ENNReal.ofReal_mul (pow_nonneg ht d), mul_assoc]

theorem isBounded_unitBall : Bornology.IsBounded {w : Vec d | vecNormSq w < 1} := by
  refine (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := 1)).subset fun w hw => ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  exact (abs_apply_le_sqrt_vecNormSq w i).trans
    ((Real.sqrt_le_sqrt hw.le).trans_eq Real.sqrt_one)

theorem volume_ellipsoid_ne_top (x₀ : Vec d) (L : Mat d) : volume (ellipsoid x₀ L) ≠ ∞ := by
  rw [volume_ellipsoid]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top isBounded_unitBall.measure_lt_top.ne

theorem volume_ellipsoid_ne_zero (x₀ : Vec d) {L : Mat d} (hL : L.det ≠ 0) :
    volume (ellipsoid x₀ L) ≠ 0 := by
  rw [volume_ellipsoid]
  refine mul_ne_zero (ENNReal.ofReal_pos.2 (abs_pos.2 hL)).ne' ?_
  have ho : IsOpen {w : Vec d | vecNormSq w < 1} := by
    refine isOpen_lt ?_ continuous_const
    change Continuous fun w : Vec d => ∑ i, w i * w i
    fun_prop
  exact (ho.measure_pos volume ⟨0, by simp [vecNormSq, vecDot]⟩).ne'

/-- A point `x₀ + L w` with `|w| < R` lies in the ellipsoid of radius `R`. -/
theorem add_mulVec_mem_ellipsoid (x₀ : Vec d) (L : Mat d) {R : ℝ} {w : Vec d}
    (hw : √(vecNormSq w) < R) : x₀ + L *ᵥ w ∈ ellipsoid x₀ (R • L) := by
  have hR : 0 < R := (Real.sqrt_nonneg _).trans_lt hw
  refine ⟨R⁻¹ • w, ?_, by rw [smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ hR.ne',
    one_smul]⟩
  have h1 : vecNormSq w < R ^ 2 := (Real.sqrt_lt' hR).1 hw
  have h2 : vecNormSq (R⁻¹ • w) = (R ^ 2)⁻¹ * vecNormSq w := by
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, sq, mul_inv]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, inv_mul_lt_one₀ (by positivity)]
  exact h1

theorem det_ne_zero_of_radius {L : Mat d} (hL : HasRadiusGE L 1) : L.det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.2 h
  have h1 := hL v
  rw [h0, one_pow, one_mul] at h1
  have h2 : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
  rw [h2] at h1
  refine hv (funext fun i => ?_)
  have := (abs_apply_le_sqrt_vecNormSq v i).trans (Real.sqrt_le_sqrt h1)
  rw [Real.sqrt_zero] at this
  exact abs_nonpos_iff.1 this

/-- The inverse of a matrix with shortest radius at least one does not increase lengths. -/
theorem sqrt_vecNormSq_inv_mulVec_le {L : Mat d} (hL : HasRadiusGE L 1) (u : Vec d) :
    √(vecNormSq (L⁻¹ *ᵥ u)) ≤ √(vecNormSq u) := by
  have h := hL (L⁻¹ *ᵥ u)
  rw [one_pow, one_mul, mulVec_mulVec,
    mul_nonsing_inv _ (det_ne_zero_of_radius hL).isUnit, one_mulVec] at h
  exact Real.sqrt_le_sqrt h

/-! ## Cells -/

theorem finite_cellsMeeting (x₀ : Vec d) (L : Mat d) :
    (cellsMeeting (ellipsoid x₀ L)).Finite := by
  set B : Fin d → ℤ := fun i => ⌈|x₀ i| + ∑ j, |L i j| + 1⌉ with hB
  refine (Set.finite_Icc (-B) B).subset fun z hz => ?_
  obtain ⟨y, hy, w, hw, h⟩ := hz
  have key : ∀ i, |(z i : ℝ)| ≤ |x₀ i| + ∑ j, |L i j| + 1 := by
    intro i
    have h1 := congrFun h i
    simp only [Pi.add_apply, intVec, mulVec, dotProduct] at h1
    have h2 : |∑ j, L i j * w j| ≤ ∑ j, |L i j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      exact (abs_apply_le_sqrt_vecNormSq w j).trans
        ((Real.sqrt_le_sqrt hw.le).trans_eq Real.sqrt_one)
    have h3 := hy i
    have h4 : (z i : ℝ) = x₀ i + ∑ j, L i j * w j - y i := by linarith
    rw [h4]
    have h5 := abs_sub (x₀ i + ∑ j, L i j * w j) (y i)
    have h6 := abs_add_le (x₀ i) (∑ j, L i j * w j)
    linarith
  have h2 : ∀ i, -B i ≤ z i ∧ z i ≤ B i := by
    intro i
    have h3 := (key i).trans (Int.le_ceil _)
    exact abs_le.1 (by exact_mod_cast h3)
  exact ⟨fun i => (h2 i).1, fun i => (h2 i).2⟩

/-! ## Levels -/

theorem isIrreducible_smul {Λ : CellMap d n} (h : IsIrreducible Λ) {s : ℝ} (hs : s ≠ 0) :
    IsIrreducible (s • Λ) := fun f hf => by
  have h1 : energy (s • Λ) f = s * energy Λ f := by
    simp only [energy, pairing, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [h1] at hf
  exact h f ((mul_eq_zero.1 hf).resolve_left hs)

/-- Almost surely the fields of a level are irreducible networks. -/
theorem ae_field_network {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ}
    {F : Level d n S} (hF : IsLevel V c F) :
    ∀ᵐ x ∂V.law, ∀ z, IsNetwork (F.field x z) ∧ IsIrreducible (F.field x z) := by
  have hU : 0 < √F.U := Real.sqrt_pos.2 (lt_of_lt_of_le one_pos hF.one_le)
  filter_upwards [hF.inClass] with x hx z
  exact ⟨((hx z).isNetwork hU).smul (inv_nonneg.2 hU.le),
    isIrreducible_smul (hx z).isIrreducible (inv_ne_zero hU.ne')⟩

end HDHC.LocalMin
