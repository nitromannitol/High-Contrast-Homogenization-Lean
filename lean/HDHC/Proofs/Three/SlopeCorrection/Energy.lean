module

public import HDHC.Defs.Three.Change
public import HDHC.Proofs.Three.EllipsoidChange.Regions
public import HDHC.Proofs.Compact.RadiusCovering.Geometry
import HDHC.Proofs.Compact.StartSet.Samplewise
import HDHC.Proofs.Compact.TrialPrice
import HDHC.Proofs.Walk.IterationLimit.Cells

/-!
# The regions of the estimates and the loaded energy

Helpers for `SlopeCorrection.Stmt`: the cells that the estimates and the corrections use lie in an
enlargement of `D`, and the loaded energy of such cells is at most `d + 2` times the source energy
on a larger enlargement.
-/

public section

open MeasureTheory Matrix HDHC.CompactK2
open scoped ENNReal

namespace HDHC.H11

variable {d n : ℕ}

theorem sourceEnergy_ge {U t : ℝ} (ht : 0 ≤ t) {A : (Fin d → ℤ) → CellMap d n}
    {m v f : Contact d n → ℝ} {l k : (Fin d → ℤ) → Terminal d n → ℝ} {p : Vec d}
    (hm : ∀ y, 0 ≤ m y) (z : Fin d → ℤ) :
    cellE A z v + unitPrice U (A z)ᵀ (l z) (k z) + t * faceSum z (fun y => m y * f y ^ 2) ≤
      sourceEnergy U t A m v f l k p z := by
  have h1 : 0 ≤ t⁻¹ * faceSum z (fun y => m y * (v y - vecDot p y.point) ^ 2) :=
    mul_nonneg (inv_nonneg.2 ht) (Finset.sum_nonneg fun s _ => mul_nonneg (hm _) (sq_nonneg _))
  have h2 : 0 ≤ t⁻¹ * vecNormSq p := mul_nonneg (inv_nonneg.2 ht) (vecNormSq_nonneg _)
  have e : sourceEnergy U t A m v f l k p z =
      cellE A z v + unitPrice U (A z)ᵀ (l z) (k z) + t * faceSum z (fun y => m y * f y ^ 2) +
        t⁻¹ * faceSum z (fun y => m y * (v y - vecDot p y.point) ^ 2) + t⁻¹ * vecNormSq p := rfl
  rw [e]
  generalize cellE A z v + unitPrice U (A z)ᵀ (l z) (k z) +
    t * faceSum z (fun y => m y * f y ^ 2) = X
  generalize t⁻¹ * faceSum z (fun y => m y * (v y - vecDot p y.point) ^ 2) = Y at h1 ⊢
  generalize t⁻¹ * vecNormSq p = W at h2 ⊢
  linarith

/-- The loaded energy of a region whose cells and their neighbors lie in `D'`. -/
theorem loadedEnergy_le {U t : ℝ} (ht : 0 ≤ t) {A : (Fin d → ℤ) → CellMap d n}
    {m v f : Contact d n → ℝ} {l k : (Fin d → ℤ) → Terminal d n → ℝ} {p : Vec d}
    (hm : ∀ y, 0 ≤ m y) (hnet : ∀ z, IsNetwork (A z)) (hirr : ∀ z, IsIrreducible (A z)ᵀ)
    (hnetT : ∀ z, IsNetwork (A z)ᵀ) (hk : ∀ z, IsZeroTotal (k z)) {O : Set (Vec d)}
    {D' : Set (Fin d → ℤ)} (h0 : cellsMeeting O ⊆ D')
    (h1 : ∀ z ∈ cellsMeeting O, ∀ i : Fin d, z - Pi.single i 1 ∈ D') {P : ℝ≥0∞}
    (hP : ∑' z : D', ENNReal.ofReal (sourceEnergy U t A m v f l k p z) ≤ P) :
    loadedEnergy U t A m v f l k O ≤ ((d + 2 : ℕ) : ℝ≥0∞) * P := by
  obtain ⟨s, hs⟩ : ∃ s : (Fin d → ℤ) → ℝ≥0∞,
      ∀ z, s z = ENNReal.ofReal (sourceEnergy U t A m v f l k p z) := ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Contact d n → ℝ, ∀ y, g y = m y * f y ^ 2 := ⟨_, fun _ => rfl⟩
  have hg0 : ∀ y, 0 ≤ g y := fun y => by
    rw [hg]
    exact mul_nonneg (hm y) (sq_nonneg _)
  have hfs : ∀ z, 0 ≤ faceSum z g := fun z => Finset.sum_nonneg fun _ _ => hg0 _
  have hu : ∀ z, 0 ≤ unitPrice U (A z)ᵀ (l z) (k z) := fun z =>
    unitPrice_nonneg (hnetT z) (hirr z) U (l z) (hk z)
  have hE : ∀ z, 0 ≤ cellE A z v := fun z => (hnet z).energy_nonneg _
  have hge : ∀ z, cellE A z v + unitPrice U (A z)ᵀ (l z) (k z) + t * faceSum z g ≤
      sourceEnergy U t A m v f l k p z := fun z => by
    rw [show g = fun y => m y * f y ^ 2 from funext hg]
    exact sourceEnergy_ge ht hm z
  have hB : ∀ z, ENNReal.ofReal (cellE A z v + unitPrice U (A z)ᵀ (l z) (k z) +
      t * ∑ a, m (glue z a) * f (glue z a) ^ 2) ≤
      s z + (s z + ∑ i : Fin d, s (z - Pi.single i 1)) := by
    intro z
    have e : (∑ a, m (glue z a) * f (glue z a) ^ 2) = ∑ a, g (glue z a) :=
      Finset.sum_congr rfl fun a _ => (hg _).symm
    rw [e]
    have hsum : t * ∑ a, g (glue z a) ≤
        t * faceSum z g + ∑ i : Fin d, t * faceSum (z - Pi.single i 1) g := by
      rw [← Finset.mul_sum, ← mul_add]
      exact mul_le_mul_of_nonneg_left (K7.sum_glue_le g hg0 z) ht
    have h2 : ∀ z', ENNReal.ofReal (t * faceSum z' g) ≤ s z' := fun z' => by
      rw [hs]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hge z'))
      exact le_add_of_nonneg_left (add_nonneg (hE z') (hu z'))
    have h3 : ENNReal.ofReal (cellE A z v + unitPrice U (A z)ᵀ (l z) (k z)) ≤ s z := by
      rw [hs]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hge z))
      exact le_add_of_nonneg_right (mul_nonneg ht (hfs z))
    refine (ENNReal.ofReal_le_ofReal (add_le_add le_rfl hsum)).trans ?_
    refine ENNReal.ofReal_add_le.trans (add_le_add h3 ?_)
    refine ENNReal.ofReal_add_le.trans (add_le_add (h2 z) ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg ht (hfs _)]
    exact Finset.sum_le_sum fun i _ => h2 _
  have hmono : loadedEnergy U t A m v f l k O ≤
      ∑' z : cellsMeeting O, (s z.1 + (s z.1 + ∑ i : Fin d, s (z.1 - Pi.single i 1))) :=
    ENNReal.tsum_le_tsum (α := cellsMeeting O)
      (g := fun z => s z.1 + (s z.1 + ∑ i : Fin d, s (z.1 - Pi.single i 1))) fun z => hB z.1
  refine hmono.trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_add, Summable.tsum_finsetSum fun i _ => ENNReal.summable]
  have hP' : ∑' z : D', s z ≤ P := le_of_eq_of_le (tsum_congr fun z => hs z) hP
  have hsub : ∑' z : cellsMeeting O, s z ≤ P := (ENNReal.tsum_mono_subtype s h0).trans hP'
  have hshift : ∀ i : Fin d, ∑' z : cellsMeeting O, s (z.1 - Pi.single i 1) ≤ P := by
    intro i
    refine le_trans ?_ hP'
    refine ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun z : cellsMeeting O => (⟨z.1 - Pi.single i 1, h1 z.1 z.2 i⟩ : D'))
      (fun a b hab => ?_) fun z => s z.1
    exact Subtype.ext (sub_left_injective (Subtype.ext_iff.1 hab))
  refine (add_le_add hsub (add_le_add hsub
    (Finset.sum_le_sum fun i _ => hshift i))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ## Regions -/

theorem sub_single_mem_latticeBox (z : Fin d → ℤ) (i : Fin d) :
    z - Pi.single i 1 ∈ latticeBox 1 z := by
  rw [latticeBox, Finset.mem_Icc]
  have h : ∀ j, (0 : ℤ) ≤ (Pi.single i 1 : Fin d → ℤ) j ∧
      (Pi.single i 1 : Fin d → ℤ) j ≤ 1 := by
    intro j
    rw [Pi.single_apply]
    split_ifs <;> omega
  constructor <;> intro j <;> have := h j <;> simp only [Pi.sub_apply, Nat.cast_one] <;> omega

/-- Cells that meet points near `z₁ ∈ D`, in the coordinates of `L`. -/
theorem mem_enlargeCells_of_eLen {L : Mat d} (hL : L.det ≠ 0) {D : Set (Fin d → ℤ)} {a : ℝ}
    (ha : 0 < a) {z z₁ : Fin d → ℤ} (hz₁ : z₁ ∈ D) {y : Vec d} (hy : y ∈ closedCell d)
    (h : eLen (L⁻¹ *ᵥ (intVec z + y - intVec z₁)) < a) : z ∈ enlargeCells (a • L) D :=
  EllChange.mem_enlargeCells.2 ⟨z₁, hz₁, y, hy, (mem_ellipsoid_smul_iff hL ha _ _).2 h⟩

end HDHC.H11
