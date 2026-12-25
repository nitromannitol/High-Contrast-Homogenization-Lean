module

public import HDHC.Proofs.Three.SmoothedVoltage.Calculus
public import HDHC.Proofs.Three.EllipsoidChange.Regions
public import HDHC.Proofs.Compact.SmoothedGradient.Geometry

/-!
# The regions of the smoothing

`SmoothedVoltage.Stmt`: the cells near `D`, the open set on which C14 and C15 are used, and the sum
over lattice cells of the integrals that they bound.
-/

@[expose] public section

open MeasureTheory Matrix Set
open scoped ENNReal

namespace HDHC.H10

open CompactK2 CompactK10

variable {d : ℕ} {L : Mat d} {D : Set (Fin d → ℤ)}

theorem self_le_rpow {a b : ℝ} (ha : 0 ≤ a) (hb : 2 ≤ b) : a ≤ b ^ a := by
  have h1 : a ≤ (2 : ℝ) ^ a := by
    rcases le_total a 1 with h | h
    · exact h.trans (Real.one_le_rpow (by norm_num) ha)
    · have h2 := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) h
      rw [show (1 : ℝ) + 1 = 2 by norm_num, mul_one] at h2
      linarith
  exact h1.trans (Real.rpow_le_rpow (by norm_num) hb ha)

theorem abs_sub_le_of_mem {u y : Vec d} {a : ℝ} (ha : 0 ≤ a) (hy : y ∈ ellipsoid u (a • L))
    (i : Fin d) : |y i - u i| ≤ a * opNorm L := by
  obtain ⟨w, hw, rfl⟩ := hy
  rw [Pi.add_apply, add_sub_cancel_left, smul_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (LongRecord.abs_mulVec_le L w hw i) ha

/-- The cells near `D` lie in a box. -/
theorem abs_le_of_mem_enlargeCells {z₀ z : Fin d → ℤ} {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : 0 ≤ a)
    (hD : D ⊆ latticeBall z₀ ρ) (hz : z ∈ enlargeCells (a • L) D) (i : Fin d) :
    |(z i : ℝ) - z₀ i| ≤ ρ + a * opNorm L + 1 / 2 := by
  obtain ⟨u, hu, y, hy, hm⟩ := EllChange.mem_enlargeCells.1 hz
  have h1 := abs_sub_le_of_mem ha hm i
  have h2 := (LongRecord.mem_latticeBall hρ).1 (hD hu) i
  have h3 := hy i
  change |(z i : ℝ) + y i - (u i : ℝ)| ≤ a * opNorm L at h1
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The open set `⋃ (z + a L B)`. -/
def nbhd (L : Mat d) (D : Set (Fin d → ℤ)) (a : ℝ) : Set (Vec d) :=
  ⋃ z ∈ D, ellipsoid (intVec z) (a • L)

theorem enlargeCells_eq (L : Mat d) (D : Set (Fin d → ℤ)) (a : ℝ) :
    enlargeCells (a • L) D = cellsMeeting (nbhd L D a) := rfl

theorem isOpen_nbhd (hL : L.det ≠ 0) {a : ℝ} (ha : 0 < a) : IsOpen (nbhd L D a) := by
  refine isOpen_biUnion fun z _ => ?_
  have e : ellipsoid (intVec z) (a • L) = {y | eLen (L⁻¹ *ᵥ (y - intVec z)) < a} := by
    ext y
    exact mem_ellipsoid_smul_iff hL ha _ _
  rw [e]
  have h1 : Continuous fun y : Vec d => L⁻¹ *ᵥ (y - intVec z) :=
    (Matrix.mulVecLin L⁻¹).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  exact isOpen_lt ((continuous_norm.comp (PiLp.continuous_toLp 2 _)).comp h1) continuous_const

/-- The closed cells near `D` lie in a slightly larger set. -/
theorem cell_subset (hL : L.PosDef) (hr : HasRadiusGE L 1) {a : ℝ} (ha : 0 < a)
    {w : Fin d → ℤ} (hw : w ∈ enlargeCells (a • L) D) {y : Vec d}
    (hy : y - intVec w ∈ closedCell d) : y ∈ nbhd L D (a + d) := by
  obtain ⟨u, hu, y₀, hy₀, hm⟩ := EllChange.mem_enlargeCells.1 hw
  refine mem_iUnion₂.2 ⟨u, hu, mem_ellipsoid_add hL hr ha (Nat.cast_nonneg d) hm ?_⟩
  have h1 : ∀ i, |(y - (intVec w + y₀)) i| ≤ (1 : ℝ) := by
    intro i
    have h2 : |y i - (w i : ℝ)| ≤ 1 / 2 := hy i
    have h3 : |y₀ i| ≤ 1 / 2 := hy₀ i
    change |y i - ((w i : ℝ) + y₀ i)| ≤ 1
    rw [abs_le] at h2 h3 ⊢
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  refine (vecNormSq_le_of_abs_le h1).trans ?_
  rw [one_pow, mul_one]
  exact_mod_cast Nat.le_self_pow two_ne_zero d

theorem enlarge_nbhd_subset (hL : L.det ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    enlarge (nbhd L D a) (b • L) ⊆ nbhd L D (a + b) := by
  rintro y ⟨u, hu, hy⟩
  obtain ⟨z, hz, hu⟩ := mem_iUnion₂.1 hu
  refine mem_iUnion₂.2 ⟨z, hz, ?_⟩
  rw [mem_ellipsoid_smul_iff hL (add_pos ha hb)]
  rw [mem_ellipsoid_smul_iff hL ha] at hu
  rw [mem_ellipsoid_smul_iff hL hb] at hy
  have h := eLen_add_le (L⁻¹ *ᵥ (u - intVec z)) (L⁻¹ *ᵥ (y - u))
  rw [← mulVec_add, sub_add_sub_cancel'] at h
  linarith

/-- A set in the box around `z₀` lies in a ball. -/
theorem nbhd_subset_ball {z₀ : Fin d → ℤ} {ρ a X : ℝ} (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hX : 0 < X)
    (hD : D ⊆ latticeBall z₀ ρ) (h : d * (ρ + a * opNorm L) < X) :
    nbhd L D a ⊆ ellipsoid (intVec z₀) (X • 1) := by
  intro y hy
  obtain ⟨z, hz, hy⟩ := mem_iUnion₂.1 hy
  have hdet : (1 : Mat d).det ≠ 0 := by simp
  rw [mem_ellipsoid_smul_iff hdet hX, inv_one, one_mulVec]
  have h1 : ∀ i, |(y - intVec z₀) i| ≤ ρ + a * opNorm L := by
    intro i
    have h2 := abs_sub_le_of_mem ha hy i
    have h3 := (LongRecord.mem_latticeBall hρ).1 (hD hz) i
    have h4 := abs_sub_le (y i) (z i : ℝ) (z₀ i)
    change |y i - (z i : ℝ)| ≤ _ at h2
    change |y i - (z₀ i : ℝ)| ≤ _
    linarith
  have h5 : eLen (y - intVec z₀) ≤ d * (ρ + a * opNorm L) := by
    have h6 : (0 : ℝ) ≤ ρ + a * opNorm L :=
      add_nonneg hρ (mul_nonneg ha (norm_nonneg _))
    have h7 := vecNormSq_le_of_abs_le h1
    rw [vecNormSq_eq_eLen_sq] at h7
    have h8 : (d : ℝ) ≤ d ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
    refine le_of_sq_le_sq (h7.trans ?_) (mul_nonneg (Nat.cast_nonneg d) h6)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
  exact h5.trans_lt h

/-- Integrals over lattice cells, summed by translation. -/
theorem sum_cellIntegral_le (N : Finset (Fin d → ℤ)) {h : Vec d → ℝ} (hc : Continuous h)
    (h0 : ∀ x, 0 ≤ h x) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ y ∈ closedCell d, ∑ w ∈ N, ENNReal.ofReal (h (intVec w + y)) ≤ ENNReal.ofReal B) :
    ∑ w ∈ N, ∫ x in cellAt (intVec w), h x ≤ B := by
  have hQ : cellAt (0 : Vec d) = closedCell d := by
    ext y
    rw [mem_cellAt, sub_zero]
  have htr : ∀ a : Vec d, ∫ x in cellAt a, h x = ∫ y in closedCell d, h (a + y) := by
    intro a
    rw [← hQ]
    have hm : ∀ b : Vec d, MeasurableSet (cellAt b) := fun b =>
      (isClosed_set_pi fun _ _ => isClosed_Icc).measurableSet
    rw [← integral_indicator (hm a), ← integral_indicator (hm 0),
      ← integral_add_left_eq_self _ a]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have e : a + y ∈ cellAt a ↔ y ∈ cellAt (0 : Vec d) := by
      rw [mem_cellAt, mem_cellAt, add_sub_cancel_left, sub_zero]
    by_cases hy : y ∈ cellAt (0 : Vec d)
    · change (cellAt a).indicator h (a + y) = (cellAt 0).indicator (fun y => h (a + y)) y
      rw [indicator_of_mem (e.2 hy), indicator_of_mem hy]
    · change (cellAt a).indicator h (a + y) = (cellAt 0).indicator (fun y => h (a + y)) y
      rw [indicator_of_notMem (mt e.1 hy), indicator_of_notMem hy]
  have hint : ∀ w ∈ N, IntegrableOn (fun y => h (intVec w + y)) (closedCell d) := by
    intro w _
    rw [← hQ]
    exact integrableOn_cellAt (hc.comp (continuous_const.add continuous_id)) 0
  simp only [htr]
  rw [← integral_finsetSum _ hint]
  have hs : IntegrableOn (fun y => ∑ w ∈ N, h (intVec w + y)) (closedCell d) :=
    integrable_finsetSum _ hint
  have hv : volume (closedCell d) = 1 := by rw [← hQ, volume_cellAt]
  have hm : MeasurableSet (closedCell d) := by
    rw [← hQ]
    exact (isClosed_set_pi fun _ _ => isClosed_Icc).measurableSet
  have : IsProbabilityMeasure (volume.restrict (closedCell d)) :=
    ⟨by rw [Measure.restrict_apply_univ, hv]⟩
  refine (setIntegral_mono_on hs (integrable_const B) hm fun y hy => ?_).trans_eq ?_
  · have h1 := hle y hy
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => h0 _] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hB).1 h1
  · rw [integral_const, probReal_univ, one_smul]

/-- The integrals of `cellDeriv` over the cells of `N`, from a bound for each derivative. -/
theorem sum_cellDeriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : Finset (Fin d → ℤ)) (f : Vec d → E)
    (hc : ∀ m ≤ d + 1, ∀ I : Fin m → Fin d, Continuous (coordDeriv L I f)) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ m ≤ d + 1, ∀ I : Fin m → Fin d, ∀ y ∈ closedCell d,
      ∑ w ∈ N, ENNReal.ofReal (‖coordDeriv L I f (intVec w + y)‖ ^ 2) ≤ ENNReal.ofReal B) :
    ∑ w ∈ N, cellDeriv L f (intVec w) ≤
      (∑ m : Fin (d + 2), ∑ _I : Fin m → Fin d, (1 : ℝ)) * B := by
  unfold cellDeriv
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [one_mul]
  have hm : (m : ℕ) ≤ d + 1 := by omega
  exact sum_cellIntegral_le N ((hc m hm I).norm.pow 2) (fun _ => sq_nonneg _) hB (hle m hm I)

end HDHC.H10
