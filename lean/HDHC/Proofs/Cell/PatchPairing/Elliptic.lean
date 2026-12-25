module

public import HDHC.Defs.Cell.Contacts
public import HDHC.Defs.Cell.SanityTrace
public import HDHC.Proofs.Foundation.PairMatrixSwap
public import HDHC.Proofs.Foundation.ResponsePartition

/-!
# Ellipticity on a box

Helpers for (3.5)-(3.7): a coefficient field of `CoeffSpace` is elliptic on every box, the energy of
the pairs `(g, A g)` and `(g, -Aᵀ g)`, and the integrability of the products that occur.
-/

public section

open MeasureTheory Matrix

namespace HDHC.C6

variable {d : ℕ}

/-- A field of the coefficient space is elliptic on every box. -/
theorem isEllipticOn_coeff (a : CoeffSpace d) (O : Box d) : IsEllipticOn O.toSet a.field := by
  refine ⟨fun i j => ?_, ?_⟩
  · exact ((continuous_id.matrix_elem i j).comp_aestronglyMeasurable
      a.1.aestronglyMeasurable).restrict
  · obtain ⟨R, hR⟩ := (O.isCompact_closedSet.isBounded.subset
      O.toSet_subset_closedSet).subset_ball_lt 0 (0 : Vec d)
    obtain ⟨lam, Lam, _, _, h⟩ := a.2 R hR.1
    refine ⟨lam, Lam, ?_⟩
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem O.measurableSet_toSet] with x hx hxO
    exact hx (hR.2 hxO)

theorem isEllipticMatrix_transpose {lam Lam : ℝ} {A : Mat d} (h : IsEllipticMatrix lam Lam A) :
    IsEllipticMatrix lam Lam Aᵀ := by
  have key : ∀ (B : Mat d) (ξ : Vec d), vecDot ξ (matVecMul Bᵀ ξ) = vecDot ξ (matVecMul B ξ) := by
    intro B ξ
    rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, vecDot_eq_dotProduct, matVecMul_eq_mulVec,
      mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  refine ⟨h.1, h.2.1, fun ξ => ?_, fun ξ => ?_⟩
  · rw [key]; exact h.2.2.1 ξ
  · rw [← transpose_nonsing_inv, key]; exact h.2.2.2 ξ

theorem isEllipticOn_transpose {U : Set (Vec d)} {a : CoeffField d} (h : IsEllipticOn U a) :
    IsEllipticOn U fun x => (a x)ᵀ := by
  obtain ⟨hm, lam, Lam, hb⟩ := h
  exact ⟨fun i j => hm j i, lam, Lam, hb.mono fun _ hx => isEllipticMatrix_transpose hx⟩

theorem pos_of_elliptic {lam Lam : ℝ} {A : Mat d} (h : IsEllipticMatrix lam Lam A) {ξ : Vec d}
    (hξ : ξ ≠ 0) : 0 < vecDot ξ (matVecMul A ξ) := by
  refine lt_of_lt_of_le (mul_pos h.1 ?_) (h.2.2.1 ξ)
  exact lt_of_le_of_ne (vecNormSq_nonneg _) fun e => hξ (vecNormSq_eq_zero.1 e.symm)

/-! ## The symmetric part -/

theorem symm_add_skew (A : Mat d) (g : Vec d) :
    matVecMul A g = matVecMul (symmPart A) g + matVecMul (skewPart A) g := by
  funext i
  simp only [matVecMul, symmPart, skewPart, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem symm_sub_skew (A : Mat d) (g : Vec d) :
    matVecMul Aᵀ g = matVecMul (symmPart A) g - matVecMul (skewPart A) g := by
  funext i
  simp only [matVecMul, symmPart, skewPart, Pi.sub_apply, ← Finset.sum_sub_distrib,
    transpose_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem vecDot_symmPart (A : Mat d) (g : Vec d) :
    vecDot g (matVecMul (symmPart A) g) = vecDot g (matVecMul A g) := by
  have h : vecDot g (matVecMul (skewPart A) g) = 0 := by
    refine vecDot_skew ?_ g
    ext i j
    simp only [transpose_apply, Matrix.neg_apply, skewPart]
    ring
  have e : vecDot g (matVecMul A g) = vecDot g (matVecMul (symmPart A) g) +
      vecDot g (matVecMul (skewPart A) g) := by
    rw [symm_add_skew A g]
    simp only [vecDot_eq_dotProduct, dotProduct_add]
  rw [e, h, add_zero]

theorem isUnit_det_symmPart {A : Mat d} (hA : ∀ ξ : Vec d, ξ ≠ 0 → 0 < vecDot ξ (matVecMul A ξ)) :
    IsUnit (symmPart A).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  by_contra hne
  have h0 : matVecMul (symmPart A) (x - y) = 0 := by
    rw [matVecMul_eq_mulVec, mulVec_sub, sub_eq_zero]; exact hxy
  have h1 := hA (x - y) (sub_ne_zero.2 hne)
  rw [← vecDot_symmPart, h0] at h1
  simp [vecDot] at h1

theorem symm_inv_cancel {A : Mat d} (hA : ∀ ξ : Vec d, ξ ≠ 0 → 0 < vecDot ξ (matVecMul A ξ))
    (y : Vec d) : matVecMul (symmPart A) (matVecMul (symmPart A)⁻¹ y) = y ∧
      matVecMul (symmPart A)⁻¹ (matVecMul (symmPart A) y) = y := by
  have h := isUnit_det_symmPart hA
  simp only [matVecMul_eq_mulVec, mulVec_mulVec]
  rw [mul_nonsing_inv _ h, nonsing_inv_mul _ h]
  simp

theorem pairEnergy_nonneg {A : Mat d} (hA : ∀ ξ : Vec d, ξ ≠ 0 → 0 < vecDot ξ (matVecMul A ξ))
    (X : BlockVec d) : 0 ≤ pairEnergy A X := by
  have h0 : ∀ ξ : Vec d, 0 ≤ vecDot ξ (matVecMul (symmPart A) ξ) := by
    intro ξ
    rw [vecDot_symmPart]
    by_cases h : ξ = 0
    · simp [h, vecDot]
    · exact (hA ξ h).le
  refine add_nonneg (h0 _) ?_
  set y := X.2 - matVecMul (skewPart A) X.1
  have h1 := h0 (matVecMul (symmPart A)⁻¹ y)
  rw [(symm_inv_cancel hA y).1] at h1
  have : vecDot (matVecMul (symmPart A)⁻¹ y) y = vecDot y (matVecMul (symmPart A)⁻¹ y) :=
    dotProduct_comm _ _
  rwa [this] at h1

/-- The energy of `(g, j)` with `j - k g = ± s g` is `2 g · A g`. -/
private theorem pairEnergy_of_sq {A : Mat d}
    (hA : ∀ ξ : Vec d, ξ ≠ 0 → 0 < vecDot ξ (matVecMul A ξ)) {g j : Vec d}
    (h : j - matVecMul (skewPart A) g = matVecMul (symmPart A) g ∨
      j - matVecMul (skewPart A) g = -matVecMul (symmPart A) g) :
    pairEnergy A (g, j) = 2 * vecDot g (matVecMul A g) := by
  have key : vecDot (matVecMul (symmPart A) g)
      (matVecMul (symmPart A)⁻¹ (matVecMul (symmPart A) g)) = vecDot g (matVecMul A g) := by
    rw [(symm_inv_cancel hA g).2, ← vecDot_symmPart]
    exact dotProduct_comm _ _
  have key' : vecDot (-matVecMul (symmPart A) g)
      (matVecMul (symmPart A)⁻¹ (-matVecMul (symmPart A) g)) = vecDot g (matVecMul A g) := by
    rw [← key]
    simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec, mulVec_neg, neg_dotProduct,
      dotProduct_neg, neg_neg]
  unfold pairEnergy
  simp only
  rw [vecDot_symmPart, two_mul]
  congr 1
  rcases h with h | h
  · rw [h, key]
  · rw [h, key']

theorem pairEnergy_flux {A : Mat d} (hA : ∀ ξ : Vec d, ξ ≠ 0 → 0 < vecDot ξ (matVecMul A ξ))
    (g : Vec d) : pairEnergy A (g, matVecMul A g) = 2 * vecDot g (matVecMul A g) :=
  pairEnergy_of_sq hA (Or.inl (by rw [symm_add_skew A g, add_sub_cancel_right]))

theorem pairEnergy_coflux {A : Mat d} (hA : ∀ ξ : Vec d, ξ ≠ 0 → 0 < vecDot ξ (matVecMul A ξ))
    (g : Vec d) : pairEnergy A (g, -matVecMul Aᵀ g) = 2 * vecDot g (matVecMul A g) :=
  pairEnergy_of_sq hA (Or.inr (by rw [symm_sub_skew A g]; abel))

/-- `|X · 𝕁 Y| ≤ |X|_𝓜 |Y|_𝓜`. -/
theorem abs_swap_le {A : Mat d} (hA : ∀ ξ : Vec d, ξ ≠ 0 → 0 < vecDot ξ (matVecMul A ξ))
    (X Y : BlockVec d) :
    |blockVecDot X (swapPair Y)| ≤ √(pairEnergy A X) * √(pairEnergy A Y) := by
  have h := (PairMatrixSwap.proof d A hA X Y).2.2.2.2.2
  rw [← Real.sqrt_mul (pairEnergy_nonneg hA X)]
  exact Real.abs_le_sqrt h

/-! ## Integrability -/

/-- The product of a bounded field and a field in `L²` is in `L²`. -/
theorem memLp_flux {U : Set (Vec d)} {a : CoeffField d} (ha : IsEllipticOn U a)
    {g : Vec d → Vec d} (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U)) (i : Fin d) :
    MemLp (fun x => matVecMul (a x) (g x) i) 2 (volume.restrict U) := by
  obtain ⟨hm, lam, Lam, hb⟩ := ha
  refine memLp_finsetSum _ fun j _ => ?_
  have htop : MemLp (fun x => a x i j) ⊤ (volume.restrict U) :=
    memLp_top_of_bound (hm i j) |Lam| (hb.mono fun x hx =>
      (hx.abs_entry_le i j).trans (le_abs_self _))
  exact MemLp.fun_mul (r := 2) htop (hg j)

theorem integrable_vecDot {μ : Measure (Vec d)} {f g : Vec d → Vec d}
    (hf : ∀ i, MemLp (fun x => f x i) 2 μ) (hg : ∀ i, MemLp (fun x => g x i) 2 μ) :
    Integrable (fun x => vecDot (f x) (g x)) μ :=
  integrable_finsetSum _ fun i _ => (hf i).integrable_mul (hg i)

/-- The energy of a pair in `L²` is integrable on a box inside a cube. -/
theorem integrableOn_pairEnergy (a : CoeffSpace d) (Q : Cube d) (hQ : 0 < Q.side)
    {U : Set (Vec d)} (hU : MeasurableSet U) (hUQ : U ⊆ Q.toSet) {g F : Vec d → Vec d}
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U))
    (hF : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict U)) :
    IntegrableOn (fun x => pairEnergy (a.field x) (g x, F x)) U := by
  have ext : ∀ G : Vec d → Vec d, (∀ i, MemLp (fun x => G x i) 2 (volume.restrict U)) →
      MemLp (U.indicator G) 2 (volume.restrict Q.toSet) := by
    intro G hG
    refine (memLp_indicator_iff_restrict hU).2 ?_
    rw [Measure.restrict_restrict_of_subset hUQ]
    exact MemLp.of_eval hG
  have h := (ResponsePartition.integrableOn_energy a Q hQ 0 (ext g hg) (ext F hF)).mono_set hUQ
  refine h.congr_fun (fun x hx => ?_) hU
  simp [Set.indicator_of_mem hx]

end HDHC.C6
