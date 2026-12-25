module

public import HDHC.Defs.Three.FirstSize
public import HDHC.Defs.Compact.Oscillation
public import HDHC.Proofs.Three.EllipsoidExit.Geometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Counting for the change of a test under a redrawing of layers

Helper for node AC19c. A cell is near a removed layer for a fraction `C / l` of the phases, and the
lattice points of a rotated box are at most its volume.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H5

variable {d : ℕ}

/-- The cell lies on a layer that the grid of side `l` with the phase `a` removes. -/
def Removed (l : ℕ) (a z : Fin d → ℤ) : Prop := ∃ i, (z i - a i) % (l : ℤ) = l - 1

/-- A cell that is on no removed layer lies in an interior. -/
theorem exists_mem_gridInterior {l : ℕ} (hl : 1 ≤ l) {a z : Fin d → ℤ} (h : ¬Removed l a z) :
    ∃ j, z ∈ gridInterior l a j := by
  refine ⟨fun i => (z i - a i) / (l : ℤ), fun i => ?_⟩
  have hl0 : (0 : ℤ) < l := by exact_mod_cast hl
  have h1 := Int.emod_nonneg (z i - a i) hl0.ne'
  have h2 := Int.emod_lt_of_pos (z i - a i) hl0
  have h3 := Int.mul_ediv_add_emod (z i - a i) l
  have h4 : (z i - a i) % (l : ℤ) ≠ l - 1 := fun h5 => h ⟨i, h5⟩
  dsimp only
  omega

/-- Arrays with the same grid data agree off the removed layers. -/
theorem eq_of_gridData {S : Type*} {l : ℕ} (hl : 1 ≤ l) {a z : Fin d → ℤ} {x x' : Sample d S}
    (h : gridData l a x = gridData l a x') (hz : ¬Removed l a z) : x z = x' z := by
  obtain ⟨j, hj⟩ := exists_mem_gridInterior hl hz
  exact congrFun (congrFun h j) ⟨z, hj⟩

open Classical in
/-- The phases that remove a given cell are a fraction at most `d / l`. -/
theorem card_removed_le {l : ℕ} (z : Fin d → ℤ) :
    (Finset.univ.filter fun a : Fin d → Fin l => Removed l (fun i => ((a i : ℕ) : ℤ)) z).card ≤
      d * l ^ (d - 1) := by
  have h1 : (Finset.univ.filter fun a : Fin d → Fin l =>
        Removed l (fun i => ((a i : ℕ) : ℤ)) z) ⊆
      Finset.univ.biUnion fun i => Finset.univ.filter fun a : Fin d → Fin l =>
        (z i - ((a i : ℕ) : ℤ)) % (l : ℤ) = l - 1 := by
    intro a ha
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 ha).2
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (l ^ (d - 1)) fun i _ => ?_).trans_eq (by simp)
  have h2 : (Finset.univ : Finset ({j : Fin d // j ≠ i} → Fin l)).card = l ^ (d - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rw [← h2]
  refine Finset.card_le_card_of_injOn (fun a j => a j.1) (fun _ _ => Finset.mem_univ _) ?_
  intro a ha b hb hab
  funext j
  by_cases hj : j = i
  swap
  · exact congrFun hab ⟨j, hj⟩
  subst hj
  have ha' := (Finset.mem_filter.1 ha).2
  have hb' := (Finset.mem_filter.1 hb).2
  have h3 : ((a j : ℕ) : ℤ) ≡ ((b j : ℕ) : ℤ) [ZMOD (l : ℤ)] := by
    have h4 : z j - ((a j : ℕ) : ℤ) ≡ z j - ((b j : ℕ) : ℤ) [ZMOD (l : ℤ)] :=
      ha'.trans hb'.symm
    have h6 := (Int.ModEq.refl (n := (l : ℤ)) (z j)).sub h4
    rwa [sub_sub_cancel, sub_sub_cancel] at h6
  have h5 := h3.eq
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (a j).isLt),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (b j).isLt)] at h5
  exact Fin.ext (by exact_mod_cast h5)

open Classical in
/-- The phases for which a box of radius `k` meets a removed layer. -/
theorem card_removed_box_le {l k : ℕ} (z : Fin d → ℤ) :
    (Finset.univ.filter fun a : Fin d → Fin l =>
        ∃ w ∈ latticeBox k z, Removed l (fun i => ((a i : ℕ) : ℤ)) w).card ≤
      (latticeBox k z).card * (d * l ^ (d - 1)) := by
  have h1 : (Finset.univ.filter fun a : Fin d → Fin l =>
        ∃ w ∈ latticeBox k z, Removed l (fun i => ((a i : ℕ) : ℤ)) w) ⊆
      (latticeBox k z).biUnion fun w => Finset.univ.filter fun a : Fin d → Fin l =>
        Removed l (fun i => ((a i : ℕ) : ℤ)) w := by
    intro a ha
    obtain ⟨w, hw, h⟩ := (Finset.mem_filter.1 ha).2
    exact Finset.mem_biUnion.2 ⟨w, hw, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (d * l ^ (d - 1)) fun w _ => card_removed_le w).trans_eq ?_
  rw [smul_eq_mul]

/-- The lattice points of a box in an orthonormal frame are at most its volume. -/
theorem card_frame_le {O : Mat d} (hO : Oᵀ * O = 1) (x₀ : Vec d) {R : Fin d → ℝ}
    (hR : ∀ i, 0 ≤ R i) (Z : Finset (Fin d → ℤ))
    (hZ : ∀ z ∈ Z, ∀ i, |(Oᵀ *ᵥ (intVec z - x₀)) i| ≤ R i) :
    (Z.card : ℝ) ≤ ∏ i, (2 * (R i + d)) := by
  have hOO : O * Oᵀ = 1 := mul_eq_one_comm.1 hO
  set C : (Fin d → ℤ) → Set (Vec d) := fun z =>
    Set.univ.pi fun i => Set.Ico (z i : ℝ) ((z i : ℝ) + 1) with hC
  set B : Set (Vec d) := Set.univ.pi fun i => Set.Icc (-(R i + d)) (R i + d) with hB
  have hCm : ∀ z, MeasurableSet (C z) := fun z =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hdisj : (Z : Set (Fin d → ℤ)).PairwiseDisjoint C := by
    intro a _ b _ hab
    refine Set.disjoint_left.2 fun y ha hb => hab (funext fun i => ?_)
    have h1 := ha i (Set.mem_univ i)
    have h2 := hb i (Set.mem_univ i)
    have h3 : (a i : ℝ) < b i + 1 := h1.1.trans_lt h2.2
    have h4 : (b i : ℝ) < a i + 1 := h2.1.trans_lt h1.2
    have h5 : a i < b i + 1 := by exact_mod_cast h3
    have h6 : b i < a i + 1 := by exact_mod_cast h4
    omega
  have hsub : (⋃ z ∈ Z, C z) ⊆
      (fun y => y + -x₀) ⁻¹' (Matrix.toLin' (Oᵀ) ⁻¹' B) := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 hy
    intro i _
    rw [Matrix.toLin'_apply]
    have h1 : (Oᵀ *ᵥ (y + -x₀)) i =
        (Oᵀ *ᵥ (intVec z - x₀)) i + (Oᵀ *ᵥ (y - intVec z)) i := by
      rw [show y + -x₀ = (intVec z - x₀) + (y - intVec z) by abel, mulVec_add, Pi.add_apply]
    have h2 : |(Oᵀ *ᵥ (y - intVec z)) i| ≤ d := by
      have h3 : vecNormSq (y - intVec z) ≤ d * 1 ^ 2 := by
        refine H4.vecNormSq_le_of_abs_le fun j => ?_
        have h := hyz j (Set.mem_univ j)
        change |y j - (z j : ℝ)| ≤ 1
        rw [abs_of_nonneg (by linarith [h.1])]
        linarith [h.2]
      have h4 : vecNormSq (Oᵀ *ᵥ (y - intVec z)) ≤ (d : ℝ) ^ 2 := by
        rw [H4.vecNormSq_mulVec_of_orthogonal (by rwa [transpose_transpose])]
        rw [one_pow, mul_one] at h3
        refine h3.trans ?_
        exact_mod_cast Nat.le_self_pow two_ne_zero d
      exact H4.abs_le_of_vecNormSq_le (Nat.cast_nonneg d) h4 i
    have h5 := abs_le.1 (hZ z hz i)
    have h6 := abs_le.1 h2
    rw [h1]
    constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
  have hvC : ∀ z, volume (C z) = 1 := fun z => by
    rw [hC, Real.volume_pi_Ico]
    simp
  have hdet : |LinearMap.det (Matrix.toLin' (Oᵀ))| = 1 := by
    have h1 : (Oᵀ).det * (Oᵀ).det = 1 := by
      have h := congrArg Matrix.det hOO
      rwa [det_mul, det_one, ← det_transpose O] at h
    have h2 := congrArg abs h1
    rw [abs_mul, abs_one] at h2
    rw [LinearMap.det_toLin']
    nlinarith only [h2, abs_nonneg (Oᵀ).det]
  have hdet0 : LinearMap.det (Matrix.toLin' (Oᵀ)) ≠ 0 := fun h => by
    rw [h, abs_zero] at hdet
    exact zero_ne_one hdet
  have h1 : volume (⋃ z ∈ Z, C z) = (Z.card : ℝ≥0∞) := by
    rw [measure_biUnion_finset hdisj fun z _ => hCm z]
    simp [hvC]
  have h2 : volume ((fun y => y + -x₀) ⁻¹' (Matrix.toLin' (Oᵀ) ⁻¹' B)) =
      ENNReal.ofReal (∏ i, (2 * (R i + d))) := by
    have h0 : ∀ i, 0 ≤ 2 * (R i + d) := fun i => by
      have := hR i
      positivity
    rw [measure_preimage_add_right, Measure.addHaar_preimage_linearMap _ hdet0, abs_inv, hdet,
      inv_one, ENNReal.ofReal_one, one_mul, hB, Set.pi_univ_Icc, Real.volume_Icc_pi,
      ENNReal.ofReal_prod_of_nonneg fun i _ => h0 i]
    exact Finset.prod_congr rfl fun i _ => by
      congr 1
      ring
  have h3 := (measure_mono hsub).trans_eq h2
  rw [h1, ← ENNReal.ofReal_natCast] at h3
  refine (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun i _ => ?_)).1 h3
  have := hR i
  positivity

end HDHC.H5
