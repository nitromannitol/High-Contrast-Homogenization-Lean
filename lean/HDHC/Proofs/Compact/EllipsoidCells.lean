module

public import HDHC.Defs.Compact.Level
public import HDHC.Defs.Compact.Minimum
public import HDHC.Defs.SanityLinear
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Volumes and cells of ellipsoids
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

variable {d : ℕ}

/-- The open Euclidean unit ball in `Vec d`. -/
def eucBall (d : ℕ) : Set (Vec d) := {w | vecNormSq w < 1}

theorem isOpen_eucBall : IsOpen (eucBall d) := by
  have : Continuous fun w : Vec d => vecNormSq w := by
    unfold vecNormSq vecDot
    fun_prop
  exact isOpen_lt this continuous_const

theorem volume_eucBall_pos : 0 < volume (eucBall d) :=
  isOpen_eucBall.measure_pos volume ⟨0, by simp [eucBall, vecNormSq, vecDot]⟩

theorem volume_eucBall_lt_top : volume (eucBall d) < ∞ := by
  refine (measure_mono fun w hw => ?_).trans_lt
    (isCompact_closedBall (0 : Vec d) 1).measure_lt_top
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h1 : w i * w i ≤ vecNormSq w :=
    Finset.single_le_sum (f := fun i => w i * w i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  exact abs_le_one_iff_mul_self_le_one.2 (h1.trans (le_of_lt hw))

theorem volume_ellipsoid (x₀ : Vec d) (L : Mat d) :
    volume (ellipsoid x₀ L) = ENNReal.ofReal |L.det| * volume (eucBall d) := by
  have h : ellipsoid x₀ L = (fun y => x₀ + y) '' (Matrix.toLin' L '' eucBall d) := by
    ext y
    simp only [ellipsoid, eucBall, Set.mem_ofPred_eq, Set.mem_image, exists_exists_and_eq_and,
      Matrix.toLin'_apply]
    exact ⟨fun ⟨w, h, e⟩ => ⟨w, h, e.symm⟩, fun ⟨w, h, e⟩ => ⟨w, h, e.symm⟩⟩
  rw [h, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    LinearMap.det_toLin']

theorem volume_ellipsoid_smul (x₀ : Vec d) (L : Mat d) {t : ℝ} (ht : 0 ≤ t) :
    volume (ellipsoid x₀ (t • L)) = ENNReal.ofReal (t ^ d) * volume (ellipsoid x₀ L) := by
  rw [volume_ellipsoid, volume_ellipsoid, Matrix.det_smul, Fintype.card_fin, abs_mul,
    abs_of_nonneg (pow_nonneg ht d), ENNReal.ofReal_mul (pow_nonneg ht d), mul_assoc]

theorem volume_ellipsoid_ne_zero (x₀ : Vec d) {L : Mat d} (hL : L.PosDef) :
    volume (ellipsoid x₀ L) ≠ 0 := by
  rw [volume_ellipsoid]
  exact mul_ne_zero (by simpa using hL.det_pos.ne') volume_eucBall_pos.ne'

theorem volume_ellipsoid_ne_top (x₀ : Vec d) (L : Mat d) : volume (ellipsoid x₀ L) ≠ ∞ := by
  rw [volume_ellipsoid]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_eucBall_lt_top.ne

/-- A point at Euclidean distance at most `s` from `x₀ + a L B(0,1)` is in `x₀ + (a+s) L B(0,1)`, if
the shortest radius of `L B(0,1)` is at least one. -/
theorem mem_ellipsoid_add {x₀ p q : Vec d} {L : Mat d} (hL : L.PosDef) (hr : HasRadiusGE L 1)
    {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hp : p ∈ ellipsoid x₀ (a • L))
    (hq : vecNormSq (q - p) ≤ s ^ 2) : q ∈ ellipsoid x₀ ((a + s) • L) := by
  obtain ⟨w, hw, rfl⟩ := hp
  set v : Vec d := L⁻¹ *ᵥ (q - (x₀ + (a • L) *ᵥ w)) with hv
  have hLv : L *ᵥ v = q - (x₀ + (a • L) *ᵥ w) := by
    rw [hv, mulVec_mulVec, Matrix.mul_nonsing_inv _ (hL.det_pos.ne'.isUnit), one_mulVec]
  have hvs : vecNormSq v ≤ s ^ 2 := by
    have := hr v
    rw [one_pow, one_mul, hLv] at this
    exact this.trans hq
  have has : 0 < a + s := by linarith
  refine ⟨(a + s)⁻¹ • (a • w + v), ?_, ?_⟩
  · have h1 : ‖WithLp.toLp 2 w‖ < 1 := by
      rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_toLp_sq]; exact hw
    have h2 : ‖WithLp.toLp 2 v‖ ≤ s :=
      le_of_sq_le_sq (by rw [norm_toLp_sq]; exact hvs) hs
    have h3 : ‖WithLp.toLp 2 ((a + s)⁻¹ • (a • w + v))‖ < 1 := by
      have e : WithLp.toLp 2 ((a + s)⁻¹ • (a • w + v)) =
          (a + s)⁻¹ • (a • WithLp.toLp 2 w + WithLp.toLp 2 v) := rfl
      rw [e, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ has, mul_one]
      calc _ ≤ ‖a • WithLp.toLp 2 w‖ + ‖WithLp.toLp 2 v‖ := norm_add_le _ _
        _ < a + s := by
          rw [norm_smul, Real.norm_of_nonneg ha.le]
          nlinarith
    rw [← norm_toLp_sq]
    exact (sq_lt_one_iff₀ (norm_nonneg _)).2 h3
  · rw [mulVec_smul, smul_mulVec, smul_smul, inv_mul_cancel₀ has.ne', one_smul, mulVec_add,
      mulVec_smul, hLv, smul_mulVec]
    abel

theorem vecNormSq_le_of_abs_le {v : Vec d} {s : ℝ} (h : ∀ i, |v i| ≤ s) :
    vecNormSq v ≤ d * s ^ 2 := by
  calc vecNormSq v = ∑ i, |v i| ^ 2 := by simp [vecNormSq, vecDot, sq]
    _ ≤ ∑ _i : Fin d, s ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = d * s ^ 2 := by simp

/-- The number of cells with center in `x₀ + a L B(0,1)` is at most a multiple of the volume. -/
theorem tsum_cells_le {x₀ : Vec d} {L : Mat d} (hL : L.PosDef) (hr : HasRadiusGE L 1) {a : ℝ}
    (ha : 0 < a) (Z : Set (Fin d → ℤ)) (hZ : ∀ z ∈ Z, intVec z ∈ ellipsoid x₀ (a • L)) :
    ∑' _z : Z, (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((a + d) ^ d) * volume (ellipsoid x₀ L) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  let Q : Z → Set (Vec d) := fun z =>
    Set.univ.pi fun i => Set.Ico ((z : Fin d → ℤ) i - 1 / 2 : ℝ) ((z : Fin d → ℤ) i + 1 / 2)
  have hvol : ∀ z, volume (Q z) = 1 := fun z => by
    rw [Real.volume_pi_Ico]
    simp only [show ∀ t : ℝ, t + 1 / 2 - (t - 1 / 2) = 1 by intro t; ring]
    simp
  have hmeas : ∀ z, MeasurableSet (Q z) := fun z =>
    MeasurableSet.univ_pi fun i => measurableSet_Ico
  have hdisj : Set.PairwiseDisjoint (T : Set Z) Q := by
    intro z _ z' _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y h h'
    refine hne (Subtype.ext (funext fun i => ?_))
    have h1 := h i (Set.mem_univ i)
    have h2 := h' i (Set.mem_univ i)
    simp only [Set.mem_Ico] at h1 h2
    have h3 : ((z : Fin d → ℤ) i : ℝ) < (z' : Fin d → ℤ) i + 1 := by linarith
    have h4 : ((z' : Fin d → ℤ) i : ℝ) < (z : Fin d → ℤ) i + 1 := by linarith
    norm_cast at h3 h4
    omega
  calc ∑ _z ∈ T, (1 : ℝ≥0∞) = ∑ z ∈ T, volume (Q z) := by simp only [hvol]
    _ = volume (⋃ z ∈ T, Q z) := (measure_biUnion_finset hdisj fun z _ => hmeas z).symm
    _ ≤ volume (ellipsoid x₀ ((a + d) • L)) := by
        refine measure_mono (Set.iUnion₂_subset fun z _ y hy => ?_)
        refine mem_ellipsoid_add hL hr ha (Nat.cast_nonneg d) (hZ z z.2) ?_
        refine (vecNormSq_le_of_abs_le (s := 1) fun i => ?_).trans ?_
        · have h1 := hy i (Set.mem_univ i)
          simp only [Set.mem_Ico] at h1
          simp only [Pi.sub_apply, intVec, abs_le]
          constructor <;> linarith
        · rcases Nat.eq_zero_or_pos d with h | h
          · simp [h]
          · have : (1 : ℝ) ≤ d := by exact_mod_cast h
            nlinarith
    _ = _ := volume_ellipsoid_smul x₀ L (by positivity)

end HDHC
